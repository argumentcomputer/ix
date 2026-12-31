import Ix.Cert.Aggr.V7ChildWrap

/-! Recover each decoder's row in a multi-child trace. Different calls may
carry different rows. Each read is bounded and checked against the actual
heap, including the type, canonical bytes and terminating list cell. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)
open Obs

private def unpackWord : Val → Option F
  | .tuple [.field a, .field b, .field c, .field d, .field e, .field f, .field g, .field i] =>
    some (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))))
  | _ => none

private def scan (h : Heap F) : Nat → Val → Option (List F)
  | 0, _ => none
  | n + 1, v => do
    match (loadValue h v).toOption with
    | some (.construct _ "Nil" []) => return []
    | some (.construct _ "Cons" [w, rest]) => return (← unpackWord w) :: (← scan h n rest)
    | _ => none

/-- At most 34 words and a terminating Nil. Re-encoding rules out alternate
representations of a field element, even when they have the same residue. -/
def decoderWords (h : Heap F) (v : Val) : Option (List F) := do
  let xs ← scan h 35 v
  guard (xs.length ≤ 34)
  guard (checkRow h xs v)
  return xs

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

theorem decoderWords_sound (ok : decoderWords h v = some xs) :
    Row h xs v ∧ xs.length < _root_.MultiStark.modulus := by
  cases hs : scan h 35 v with
  | none => simp [decoderWords, hs] at ok
  | some ys =>
    by_cases n : ys.length ≤ 34
    · cases row : checkRow h ys v with
      | false => simp [decoderWords, hs, n, row, guard] at ok
      | true =>
        simp [decoderWords, hs, n, row, guard] at ok
        subst xs
        exact ⟨checkRow_iff.mp row, n.trans_lt (by decide)⟩
    · simp [decoderWords, hs, n, guard] at ok

/-- Check every child digest decoder in the observations. The controller
proof supplies membership of the particular calls at the required slots. -/
def canonicalDecoders (cs : Calls) : Bool :=
  cs.any (fun c => c.name == decoder) &&
  cs.all fun c =>
    if c.name == decoder then
      match c.args with
      | [_, claim, _, _, _] => (decoderWords c.heap claim).isSome
      | _ => false
    else true

theorem canonicalDecoders.read {kind claim vi ai allowed : Val}
    (ok : canonicalDecoders cs = true)
    (mem : (⟨decoder, [kind, claim, vi, ai, allowed], h⟩ : Call F) ∈ cs) :
    ∃ words, decoderWords h claim = some words := by
  simp only [canonicalDecoders, Bool.and_eq_true] at ok
  have hr := List.all_eq_true.mp ok.2 _ mem
  exact Option.isSome_iff_exists.mp (by simpa using hr)

private theorem decoderKind {k claim vi ai allowed : Val}
    (ob : ObsFn (W s) decoder [k, claim, vi, ai, allowed] h r h' cs) :
    ∃ kind, k = .field kind := by
  unfold decoder at ob
  rcases «AggregationV7::aggr_checked_child_digest».obs ob with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩
  · exact ⟨_, hk⟩
  · exact ⟨_, hk⟩

private theorem dispatchKind {k slot vmVk selfVk vi ai allowed : Val}
    (ob : ObsFn (W s) dispatch [k, slot, vmVk, selfVk, vi, ai, allowed] h r h' cs) :
    ∃ kind, k = .field kind := by
  unfold dispatch at ob
  rcases variants s with branch | branch
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, checked, _⟩ :=
      DynamicObs.«AggregationV7::aggr_child_check_env_digest».obs branch ob
    exact decoderKind checked
  · obtain ⟨_, _, _, _, _, checked, _⟩ :=
      FixedObs.«AggregationV7::aggr_child_check_env_digest».obs branch ob
    exact decoderKind checked

/-- The proof at this exact slot succeeded on a singleton batch. Its actual
row is the required claim and the decoder returned precisely its output digest. -/
def BoundSlot (s : Checked) (slot : F) (vmVk selfVk : Val) (vi ai : Nat)
    (allowed : Digest16) (h : Heap F) (k result : Val) (last : Heap F) : Prop :=
  ∃ kind rows claim words out, k = .field kind ∧
    ChildVerification s kind vmVk selfVk h rows last slot ∧ SoleRow last rows claim ∧
    decoderWords last claim = some words ∧ ChildClaim kind vi ai allowed out words ∧
    result = digestValue out ∧ ∀ i, (out i).val < 2^32

theorem boundSlot {k vmVk selfVk : Val} {slot : F} {vi ai : Nat} {allowed : Digest16}
    {calls : Calls} (canon : canonicalDecoders calls = true) (sub : ∀ c ∈ cs, c ∈ calls)
    (child : ObsFn (W s) dispatch [k, .field slot, vmVk, selfVk, natV vi, natV ai, digestValue allowed]
      h r h' cs) :
    BoundSlot s slot vmVk selfVk vi ai allowed h k r h' := by
  obtain ⟨kind, rfl⟩ := dispatchKind child
  obtain ⟨rows, claim, mid, reads, verified, one, checked, called, _⟩ := observedChild child
  obtain ⟨words, read⟩ := canonicalDecoders.read canon (sub _ called)
  obtain ⟨rep, small⟩ := decoderWords_sound read
  obtain ⟨rfl, out, eq, fits, typed⟩ := checkedChildOfLength rep small checked
  exact ⟨kind, rows, claim, words, out, rfl, verified, one, read, typed, eq, fits⟩

end Ix.Cert.Aggr.V7Child
