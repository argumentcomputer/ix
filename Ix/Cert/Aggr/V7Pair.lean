import Ix.Cert.Aggr.V7PairSource
import Ix.Cert.Aggr.V7PairRows
import Ix.Cert.Aggr.V7PairJoin

/-! Full-width public bindings in both binary join controllers. Each child
claim is read from the heap at its own numbered invocation. The left and right
digests returned by those invocations feed the two preimage loads, in order. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)

def pairName (structural : Bool) :=
  if structural then "AggregationV7::aggr_pair_structural" else "AggregationV7::aggr_pair"

/-- The two slots are followed by the two child loads, then the output hash
comparison on the very stream parsed as the output CheckEnv. -/
def TwoSlots (s : Checked) (structural : Bool) (vmAddr selfAddr : Val) (vi ai : Nat)
    (allowed out : Digest16) (h h' : Heap F) (lk rk : F) (left right : List F) : Prop :=
  ∃ d e m n,
    SlotRow s 0 lk vmAddr selfAddr vi ai allowed h d m left ∧
    SlotRow s 1 rk vmAddr selfAddr vi ai allowed m e n right ∧
    PairJoin s structural d e out n h'

theorem pairSlots {s : Checked} {vmAddr selfAddr r : Val} {vi ai : Nat}
    {allowed out : Digest16} {h h' : Heap F} {cs calls : Calls} {structural : Bool}
    {lk rk : F} {left right : List F}
    (checked : checkFns s.src Pair.program = true)
    (rows : pairRows calls = some (left, right)) (sub : cs.Sublist calls)
    (ob : ObsFn (W s) (pairName structural)
      [.field lk, .field rk, vmAddr, selfAddr, natV vi, natV ai, digestValue allowed,
        digestValue out] h r h' cs) :
    r = .tuple [] ∧ TwoSlots s structural vmAddr selfAddr vi ai allowed out h h' lk rk left right := by
  cases structural
  case' false =>
    cases PairObs.«AggregationV7::aggr_pair».obs checked ob
    rename_i c0 c1 l0 p0 l1 p1 _ _ read hash pack eq parsed
      ctxLR ctxLO axioms ls rs la ra os oa disL disR union diff ret heap trace
  case' true =>
    cases PairObs.«AggregationV7::aggr_pair_structural».obs checked ob
    rename_i c0 c1 l0 p0 l1 p1 _ _ read hash pack eq parsed
      ctxLR ctxLO axioms distinct isZero node same isOne la ra oa diff ret heap trace
  all_goals
    subst h'
    rw [eq] at pack
    obtain ⟨first, second⟩ := pairSlotRows rows (by
      apply List.Sublist.trans _ sub
      rw [trace]
      apply List.Sublist.cons
      apply List.Sublist.append_left
      apply List.Sublist.cons
      exact List.sublist_append_left _ _) c0 c1
    refine ⟨ret, _, _, _, _, first, second,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, ⟨_, l0⟩, ⟨_, p0⟩⟩, ⟨_, _, ⟨_, l1⟩, ⟨_, p1⟩⟩,
      ⟨_, _, _, _, _, _, _, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, pack⟩, ⟨_, parsed⟩⟩,
      ⟨_, _, ctxLR⟩, ⟨_, _, ctxLO⟩, ⟨_, _, axioms⟩, ?_⟩
  case false =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, ls⟩, ⟨_, rs⟩, ⟨_, la⟩, ⟨_, ra⟩, ⟨_, os⟩, ⟨_, oa⟩,
      ⟨_, _, disL⟩, ⟨_, _, disR⟩, ⟨_, _, union⟩, ⟨_, _, diff⟩⟩
  case true =>
    rw [isZero] at distinct
    rw [isOne] at same
    exact ⟨_, _, _, _, _, _, _, _, _, _,
      ⟨_, distinct⟩, ⟨_, node⟩, ⟨_, same⟩, ⟨_, la⟩, ⟨_, ra⟩, ⟨_, oa⟩, ⟨_, _, diff⟩⟩

end Ix.Cert.Aggr.V7Child
