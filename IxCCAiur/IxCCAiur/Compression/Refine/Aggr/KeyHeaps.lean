import IxCCAiur.Compression.Refine.Aggr.KeyScope
import Aiur.Generic.Refinement.Obs

/-! The inputs of every recorded call retain the cells of the caller's
input heap. Apply this invariant to the two typed key pointers that the
aggregation entry reads before it invokes the controller. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

section
variable {K : Type}

def Preserves (h t : Heap K) (cs : List (Call K)) : Prop :=
  Heap.Extends h t ∧ ∀ c ∈ cs, Heap.Extends h c.heap

theorem Preserves.append {h m t : Heap K} {l r : List (Call K)}
    (hl : Preserves h m l) (hr : Preserves m t r) : Preserves h t (l ++ r) := by
  refine ⟨hl.1.trans hr.1, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hl.2 c hc
  · exact hl.1.trans (hr.2 c hc)

variable [Field K] [DecidableEq K]

private theorem preserves_calls {world : World K} {name : String} {args : List (SourceValue K)}
    {h t : Heap K} {cs : List (Call K)} {r : SourceValue K}
    (observed : ObsFn world name args h r t cs) : Preserves h t cs := by
  induction observed using ObsFn.rec
    (motive_1 := fun _ _ _ h _ t cs _ => Preserves h t cs)
    (motive_2 := fun _ _ _ h _ t cs _ => Preserves h t cs)
    (motive_4 := fun _ _ _ h _ _ t cs _ => Preserves h t cs)
    (motive_5 := fun _ _ _ h _ _ t cs _ => Preserves h t cs) with
  | literal | var | nil => exact ⟨Heap.Extends.refl _, fun _ h => nomatch h⟩
  | block _ ih
  | blockExit _ ih
  | global _ _ _ ih
  | tuple _ ih
  | array _ ih
  | «repeat» _ ih
  | index _ _ ih
  | slice _ _ ih
  | builtin _ _ ih
  | update _ _ ih
  | record _ ih
  | member _ _ ih
  | construct _ ih
  | constructAs _ ih
  | project _ _ ih
  | load _ _ ih
  | hint _ _ ih
  | neg _ _ ih
  | intro _ _ ih
  | returned _ _ ih
  | exit _ ih
  | exitPayload _ ih
  | fromBlock _ _ ih
  | fromGlobal _ _ _ ih
  | fromTuple _ ih
  | fromArray _ ih
  | fromRepeat _ ih
  | fromIndex _ ih
  | fromSlice _ ih
  | fromBuiltin _ ih
  | fromUpdate _ ih
  | fromRecord _ ih
  | fromMember _ ih
  | fromConstruct _ ih
  | fromConstructAs _ ih
  | fromProject _ ih
  | fromLetValue _ ih
  | fromStore _ ih
  | fromLoad _ ih
  | fromHint _ ih
  | fromNeg _ ih
  | binaryLeft _ ih
  | fromCall _ ih
  | fromMatchValue _ ih
  | head _ ih => exact ih
  | store _ ih => exact ⟨ih.1.trans (Heap.Extends.snoc _ _), ih.2⟩
  | letValue _ _ _ ih₁ ih₂
  | binary _ _ _ ih₁ ih₂
  | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂
  | letBody _ _ _ ih₁ ih₂
  | binaryRight _ _ ih₁ ih₂
  | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ => exact ih₁.append ih₂
  | call _ _ ih₁ ih₂ =>
    apply ih₁.append
    refine ⟨ih₂.1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Heap.Extends.refl _
    · exact ih₂.2 c hc

theorem extends_at_call {world : World K} {name : String} {args : List (SourceValue K)}
    {h t : Heap K} {cs : List (Call K)} {r : SourceValue K}
    (ob : ObsFn world name args h r t cs) : ∀ c ∈ cs, Heap.Extends h c.heap :=
  (preserves_calls ob).2

end

open MultiStark (F)
open B2M16 (Addr64 RepAddr64)

variable {v a : SourceValue F} {dV dA : Addr64} {h t : Heap F}
  {name : String} {args : List (SourceValue F)} {cs : List (Call F)}
  {r : SourceValue F} {world : World F} {R : RepIface}

theorem keys_of_observation (hv : RepAddr64 h dV v) (ha : RepAddr64 h dA a)
    (ob : ObsFn world name args h r t cs) : KeysAt v a dV dA cs :=
  fun c mem _ => ⟨hv.mono (extends_at_call ob c mem), ha.mono (extends_at_call ob c mem)⟩

theorem ScopedGood.realize (good : ScopedGood R v a cs)
    (hv : RepAddr64 h dV v) (ha : RepAddr64 h dA a) (ob : ObsFn world name args h r t cs) :
    Good R dV dA cs :=
  good dV dA (keys_of_observation hv ha ob)

theorem ScopedGood.realizeCall (good : ScopedGood R v a (⟨name, args, h⟩ :: cs))
    (hv : RepAddr64 h dV v) (ha : RepAddr64 h dA a) (ob : ObsFn world name args h r t cs) :
    Good R dV dA (⟨name, args, h⟩ :: cs) := by
  apply good
  intro c mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact fun _ => ⟨hv, ha⟩
  · exact keys_of_observation hv ha ob c mem

end Refine.Aggr
