import Ix.Cert.Aggr.V7ChildDigest

/-! # Exact claim layout for the production v7 child decoder

The public verifier determines a short row. A separate ROM proof derives
the same length bound for generic bounded traces without a public row.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16 claimFp aggrClaimFp)
open IxVM.Refinement (digestValue)
open Obs

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

private theorem exactLength {n : Nat} (small : n ≤ 34)
    (short : xs.length < _root_.MultiStark.modulus)
    (heq : (xs.length : F) = (n : F)) : xs.length = n := by
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt short, ZMod.val_natCast_of_lt
    (lt_of_le_of_lt small (by decide : 34 < _root_.MultiStark.modulus))] at hval
  exact hval

private theorem digestWords {start : Nat} (enough : start + 16 ≤ xs.length) :
    List.ofFn (digestAt xs start) = (xs.drop start).take 16 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]; omega
  · intro i hi _
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    simp only [digestAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : start + i < xs.length), Option.getD_some]

private theorem header {idx : Nat} (len : 2 ≤ xs.length)
    (channel : xs.getD 0 0 = 1) (entry : xs.getD 1 0 = (idx : F)) :
    xs = (1 : F) :: (idx : F) :: xs.drop 2 := by
  match xs with
  | [] | [_] => simp at len
  | x :: y :: rest =>
    change x = 1 at channel
    change y = (idx : F) at entry
    rw [channel, entry]
    rfl

/-- Both ABI branches, with the channel, entry and every digest word in the actual order. -/
def ChildClaim (kind : F) (verifyIdx aggrIdx : Nat) (allowed out : Digest16) (row : List F) : Prop :=
  (kind = 0 ∧ row = claimFp verifyIdx out) ∨
    (kind = 1 ∧ row = aggrClaimFp aggrIdx allowed out)

/-- A successful v7 decoder call on a canonical row checks one of the two exact
public messages. The returned output is the full digest and every limb fits in a u32. -/
theorem checkedChildOfLength {kind : F} {verifyIdx aggrIdx : Nat} {allowed : Digest16}
    (rep : Row h xs v) (bound : xs.length < _root_.MultiStark.modulus)
    (ob : ObsFn (W s) "AggregationV7::aggr_checked_child_digest"
      [.field kind, v, natV verifyIdx, natV aggrIdx, digestValue allowed] h r h' cs) :
    h' = h ∧ ∃ out : Digest16, r = digestValue out ∧ (∀ i, (out i).val < 2^32) ∧
      ChildClaim kind verifyIdx aggrIdx allowed out xs := by
  rcases «AggregationV7::aggr_checked_child_digest».obs ob with
      ⟨_, _, _, _, _, _, _, _, _, _, chan, hc, hk, len, hl, entry, he, read, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, chan, hc, _, hk, len, hl, entry, he,
        readAllowed, compare, read, rfl⟩
  · obtain ⟨rfl, rfl⟩ := claimField (i := 0) (by decide) rep chan
    obtain ⟨rfl, rfl⟩ := rowLength rep len
    obtain ⟨rfl, rfl⟩ := claimField (i := 1) (by decide) rep entry
    obtain ⟨rfl, rfl, u32⟩ := claimDigest (i := 2) (by decide) rep read
    have n := exactLength (n := 18) (by decide) bound (Value.field.inj hl)
    refine ⟨rfl, _, rfl, u32, Or.inl ⟨Value.field.inj hk, ?_⟩⟩
    unfold claimFp
    rw [digestWords (by omega), List.take_of_length_le (by simp [n])]
    exact header (by omega) (Value.field.inj hc) (Value.field.inj he)
  · obtain ⟨rfl, rfl⟩ := claimField (i := 0) (by decide) rep chan
    obtain ⟨rfl, rfl⟩ := rowLength rep len
    obtain ⟨rfl, rfl⟩ := claimField (i := 1) (by decide) rep entry
    obtain ⟨rfl, rfl, _⟩ := claimDigest (i := 2) (by decide) rep readAllowed
    obtain ⟨rfl, _, rfl⟩ := assertDigest compare
    obtain ⟨rfl, rfl, u32⟩ := claimDigest (i := 18) (by decide) rep read
    have n := exactLength (n := 34) (by decide) bound (Value.field.inj hl)
    refine ⟨rfl, _, rfl, u32, Or.inr ⟨Value.field.inj hk, ?_⟩⟩
    unfold aggrClaimFp
    rw [digestWords (by omega), digestWords (by omega),
      List.take_of_length_le (l := xs.drop 18) (by simp [n])]
    rw [show xs.drop 18 = (xs.drop 2).drop 16 by rw [List.drop_drop], List.take_append_drop]
    exact header (by omega) (Value.field.inj hc) (Value.field.inj he)

end Ix.Cert.Aggr.V7Child
