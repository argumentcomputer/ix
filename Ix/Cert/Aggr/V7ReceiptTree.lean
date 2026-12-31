import Ix.Cert.Aggr.V7PairEntry
import Ix.Cert.Aggr.V7QuadChildren
import Ix.Cert.Aggr.V7WrapDispatch

/-! # Ordered v7 wrapper and join receipts

These checks are for a supplied execution witness. Every receipt is checked
with the installed verifier and its host public bytes. The root may use a
separate hiding key. Each descendant must be transparent. The caller still
has to supply the source evaluations associated with the observations.

This covers wraps and binary and four-way joins. It does not reconstruct a
witness from a terminal proof or implement a new route for accepting one.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (digestValue packDigest)

/-- Data for one public aggregation entry. The post-state and calls must
come from a single successful execution at this statement. -/
structure EntryReceipt where
  statement : ByteArray
  envelope : ByteArray
  heap : Heap F
  calls : Calls

def EntryReceipt.observed (r : EntryReceipt) (s : Checked) (k : WrapKeys) : Prop :=
  ObsFn (W s) _root_.MultiStark.aggregateV7Entry
    [digestValue (packDigest (Address.b2m16 k.allowed)),
     digestValue (packDigest (Address.b2m16 r.statement))] [] (.tuple []) r.heap r.calls

/-- Positions in this tree are the slot numbers used in the actual calls.
No lookup or deduplication by digest is involved. -/
inductive ReceiptTree where
  | leaf (claim : Ix.Claim) (env : ByteArray)
  | wrap (r : EntryReceipt) (child : ReceiptTree)
  | pair (r : EntryReceipt) (left right : ReceiptTree)
  | quad (r : EntryReceipt) (a b c d : ReceiptTree)

namespace ReceiptTree

def output : ReceiptTree → PairChild
  | .leaf c env => .leaf c env
  | .wrap r _ | .pair r _ _ | .quad r _ _ _ _ => .recursive r.statement r.envelope

def children : ReceiptTree → List ReceiptTree
  | .leaf .. => []
  | .wrap _ t => [t]
  | .pair _ a b => [a, b]
  | .quad _ a b c d => [a, b, c, d]

/-- Follow an ordered list of slot numbers. An out-of-range step fails. -/
def atPath (t : ReceiptTree) : List Nat → Option ReceiptTree
  | [] => some t
  | i :: p => t.children[i]?.bind (fun child => child.atPath p)

/-- Every occurrence of a VM receipt is kept, including repeated children. -/
def leaves : ReceiptTree → List (Ix.Claim × ByteArray)
  | .leaf c env => [(c, env)]
  | .wrap _ t => t.leaves
  | .pair _ a b => a.leaves ++ b.leaves
  | .quad _ a b c d => a.leaves ++ b.leaves ++ c.leaves ++ d.leaves

theorem hasLeaf (t : ReceiptTree) : t.leaves ≠ [] := by
  induction t <;> simp_all [leaves]

/-- The verification key for hiding is used only for the terminal invocation.
In particular, the allowed blob always names the transparent self key. -/
def verifyHere (k : WrapKeys) (zkKey : ByteArray) (zk : Bool) (t : ReceiptTree) : Except String Unit :=
  v7Backend.verifyV7Envelope zk (if zk then zkKey else t.output.key k)
    (t.output.wire k) t.output.envelope

/-- Check the actual call arguments and canonical decoder rows. A leaf of
this witness tree has to be a transparent child of an aggregation circuit. -/
def matchesCalls (k : WrapKeys) (zk : Bool) : ReceiptTree → Bool
  | .leaf .. => !zk
  | .wrap r t =>
    wrapIdentity k (t.output.kind.code : F) r.statement r.calls &&
    carriesBody r.calls t.output.envelope
  | .pair r a b =>
    pairIdentity k r.calls && carriesPairBodies r.calls a.output.envelope b.output.envelope
  | .quad r a b c d =>
    quadIdentity k r.calls && carriesQuadBodies r.calls a.output.envelope b.output.envelope
      c.output.envelope d.output.envelope

/-- Verify the full input of each receipt, with positional correspondence
at every parent. This function cannot attest the source evaluations. -/
def checkReceipts (k : WrapKeys) (zkKey : ByteArray) (zk : Bool) (t : ReceiptTree) : Bool :=
  t.matchesCalls k zk && (t.verifyHere k zkKey zk).isOk &&
  match t with
  | .leaf .. => true
  | .wrap _ x => x.checkReceipts k zkKey false
  | .pair _ a b => a.checkReceipts k zkKey false && b.checkReceipts k zkKey false
  | .quad _ a b c d => a.checkReceipts k zkKey false && b.checkReceipts k zkKey false &&
    c.checkReceipts k zkKey false && d.checkReceipts k zkKey false

/-- Execution evidence, separate from proof receipt and row checks.
The VM premise is indexed by the actual leaf envelope, never by a
caller-selected digest. -/
def Executions (s : Checked) (k : WrapKeys) (vm : ByteArray → Prop) : ReceiptTree → Prop
  | .leaf _ env => vm env
  | .wrap r x => r.observed s k ∧ x.Executions s k vm
  | .pair r a b => r.observed s k ∧ a.Executions s k vm ∧ b.Executions s k vm
  | .quad r a b c d => r.observed s k ∧ a.Executions s k vm ∧ b.Executions s k vm ∧
      c.Executions s k vm ∧ d.Executions s k vm

variable {s : Checked} {k : WrapKeys} {zkKey : ByteArray} {zk : Bool}
  {vm : ByteArray → Prop} {t x : ReceiptTree}

theorem checkedHere (ok : t.checkReceipts k zkKey zk = true) :
    t.matchesCalls k zk = true ∧ t.verifyHere k zkKey zk = .ok () := by
  rw [checkReceipts.eq_def] at ok
  obtain ⟨link, passed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  refine ⟨link, ?_⟩
  cases h : t.verifyHere k zkKey zk with
  | ok u => rfl
  | error _ => rw [h] at passed; contradiction

theorem transparent (ok : t.checkReceipts k zkKey false = true) :
    v7Backend.verifyV7Envelope false (t.output.key k) (t.output.wire k) t.output.envelope = .ok () :=
  (checkedHere ok).2

/-- A verified child remains verified without any assumption about the
source execution. -/
theorem child_checked {i : Nat} (ok : t.checkReceipts k zkKey zk = true)
    (child : t.children[i]? = some x) : x.checkReceipts k zkKey false = true := by
  have member := List.mem_of_getElem? child
  cases t <;> simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals
    rw [checkReceipts.eq_def] at ok
    simp only [Bool.and_eq_true] at ok
  · subst x; exact ok.2
  · rcases member with rfl | rfl
    · exact ok.2.1
    · exact ok.2.2
  · rcases member with rfl | rfl | rfl | rfl
    · exact ok.2.1.1.1
    · exact ok.2.1.1.2
    · exact ok.2.1.2
    · exact ok.2.2

private theorem child_executed {i : Nat} (runs : t.Executions s k vm)
    (child : t.children[i]? = some x) : x.Executions s k vm := by
  have member := List.mem_of_getElem? child
  cases t <;> simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rw [Executions] at runs
  · subst x; exact runs.2
  · rcases member with rfl | rfl
    · exact runs.2.1
    · exact runs.2.2
  · rcases member with rfl | rfl | rfl | rfl
    · exact runs.2.1
    · exact runs.2.2.1
    · exact runs.2.2.2.1
    · exact runs.2.2.2.2

theorem descend {i : Nat} (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k vm) (child : t.children[i]? = some x) :
    x.checkReceipts k zkKey false = true ∧ x.Executions s k vm :=
  ⟨child_checked ok child, child_executed runs child⟩

private theorem follow {P : ReceiptTree → Bool → Prop}
    (step : ∀ {u v : ReceiptTree} {mode : Bool} {i : Nat},
      P u mode → u.children[i]? = some v → P v false)
    (base : P t zk) {path : List Nat} (found : t.atPath path = some x) :
    P x (path.isEmpty && zk) := by
  induction path generalizing t zk with
  | nil =>
    simp only [atPath, Option.some.injEq] at found
    subst x
    exact base
  | cons i p ih =>
    rw [atPath] at found
    cases h : t.children[i]? with
    | none => simp [h] at found
    | some child =>
      rw [h, Option.bind_some] at found
      simpa using ih (step base h) found

/-- The envelope checks alone determine the mode at every position. -/
theorem receipt_at (ok : t.checkReceipts k zkKey zk = true)
    {path : List Nat} (found : t.atPath path = some x) :
    x.checkReceipts k zkKey (path.isEmpty && zk) = true :=
  follow (P := fun u b => u.checkReceipts k zkKey b = true) child_checked ok found

/-- Only the empty path can select the terminal hiding key. -/
theorem atPath_checked (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k vm) {path : List Nat} (found : t.atPath path = some x) :
    x.checkReceipts k zkKey (path.isEmpty && zk) = true ∧ x.Executions s k vm :=
  follow (P := fun u b => u.checkReceipts k zkKey b = true ∧ u.Executions s k vm)
    (fun both => descend both.1 both.2) ⟨ok, runs⟩ found

end ReceiptTree
end Ix.Cert.Aggr.V7Child
