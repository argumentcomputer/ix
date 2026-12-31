import Ix.Cert.Aggr.V7ReceiptTree

/-! # Slot binding throughout an observed v7 receipt tree

Each result refers to the actual post-state and decoder records of the
selected occurrence. The root statement need not equal the joint input
statements. A wrapper alone preserves the address across that edge.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Ix.Cert.Aggr.V7Child.ReceiptTree

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (aggrClaimFp claimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

variable {s : Checked} {k : WrapKeys} {zkKey : ByteArray} {zk : Bool}
  {run : ByteArray → Prop} {t x : ReceiptTree}

/-- Verify all three families of controller bodies against this source. -/
def checkSource (s : Checked) : Bool :=
  checkFns s.src PairDispatch.program && checkFns s.src Pair.program && checkFns s.src Quad.program

def RootRow (k : WrapKeys) (zk : Bool) (r : EntryReceipt) : Prop :=
  ∃ row, bodyClaims zk (r.envelope.extract 141 r.envelope.size) = some #[row] ∧
    row.size = 34 ∧ row.toList.map baseToFp =
      aggrClaimFp k.aggrIdx.val (packDigest (Address.b2m16 k.allowed))
        (packDigest (Address.b2m16 r.statement))

private theorem rootRow {r : EntryReceipt}
    (ok : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope = .ok ()) :
    RootRow k zk r := by
  obtain ⟨row, body, eq, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root ok
  exact ⟨row, body, by simpa [aggrClaimFp] using congrArg List.length eq, eq⟩

/-- Local results from the actual dispatch, verifier and preimage checks.
A successful join certifies distinct numbered slots even when two rows
are equal. No equality between unrelated proof byte strings is required. -/
def Bound (s : Checked) (k : WrapKeys) (zk : Bool) : ReceiptTree → Prop
  | .leaf c env =>
    zk = false ∧ ∃ row, bodyClaims false (env.extract 141 env.size) = some #[row] ∧
      row.size = 18 ∧ row.toList.map baseToFp =
        claimFp k.vmIdx.val (packDigest (Address.b2m16 (Ix.Claim.ser c)))
  | .wrap r child =>
    RootRow k zk r ∧
    (∃ mid, ShapeRead s child.output.kind.code mid) ∧
    ObservedWrap s k (child.output.kind.code : F) child.output.envelope r.statement ∧
    Address.b2m16 child.output.statement = Address.b2m16 r.statement
  | .pair r a b =>
    RootRow k zk r ∧
    ∃ mode mid v w, ShapeRead s (pairShape mode a.output.kind b.output.kind) mid ∧
      loadValue mid v = .ok (keyCell k.vmKey) ∧ loadValue mid w = .ok (keyCell k.selfKey) ∧
      PairInputs s k mode v w mid r.heap a.output b.output
        (packDigest (Address.b2m16 r.statement))
  | .quad r a b c d =>
    RootRow k zk r ∧
    ∃ mode mid v w, ShapeRead s (quadShape mode) mid ∧
      loadValue mid v = .ok (keyCell k.vmKey) ∧ loadValue mid w = .ok (keyCell k.selfKey) ∧
      QuadInputs s k v w mid a.output b.output c.output d.output
        (packDigest (Address.b2m16 r.statement))

private theorem wrapLink {r : EntryReceipt} {child : PairChild}
    (dispatch : checkFns s.src PairDispatch.program = true)
    (ob : r.observed s k)
    (link : wrapIdentity k (child.kind.code : F) r.statement r.calls = true)
    (rows : carriesBody r.calls child.envelope = true)
    (childOk : v7Backend.verifyV7Envelope false (child.key k) (child.wire k) child.envelope = .ok ())
    (parent : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope = .ok ()) :
    (∃ mid, ShapeRead s child.kind.code mid) ∧
    ObservedWrap s k (child.kind.code : F) child.envelope r.statement ∧
    Address.b2m16 child.statement = Address.b2m16 r.statement := by
  obtain ⟨shape, wraps⟩ := wrapDispatch dispatch ob link rows
  refine ⟨?_, wraps, ?_⟩
  · cases child <;> simpa [PairChild.kind, _root_.Aggr.ChildKind.code] using shape
  · obtain ⟨_, _, _, _, _, _, _, _, wire, exec⟩ := wraps
    cases child with
    | leaf claim env =>
      exact (leafWrap (zk := zk) (zkKey := zkKey) (claim := claim)
        (childEnv := env) childOk parent wire exec).1
    | recursive statement env =>
      exact (recursiveWrap (zk := zk) (zkKey := zkKey) (childAllowed := k.allowed)
        (childStatement := statement) (childEnv := env) childOk parent wire exec).2.1

/-- Every node's result follows from its executed verifier and the
observation of its own public entry. -/
theorem boundHere (source : checkSource s = true) (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k run) : Bound s k zk t := by
  simp only [checkSource, Bool.and_eq_true] at source
  obtain ⟨links, accepted⟩ := checkedHere ok
  rw [checkReceipts.eq_def] at ok
  have childrenOk := (Bool.and_eq_true_iff.mp ok).2
  cases t with
  | leaf c env =>
    have hz : zk = false := by simpa [matchesCalls] using links
    subst zk
    obtain ⟨row, body, layout, _⟩ :=
      Ix.Cert.IxVMBridge.V7Envelope.leaf (idx := k.vmIdx.val) (claim := c) (env := env)
        (vk := k.vmKey) (zk := false) accepted
    exact ⟨rfl, row, body, by simpa [claimFp] using congrArg List.length layout, layout⟩
  | wrap r child =>
    simp only [matchesCalls, Bool.and_eq_true] at links
    rw [Executions] at runs
    change child.checkReceipts k zkKey false = true at childrenOk
    exact ⟨rootRow (zkKey := zkKey) accepted, wrapLink (zk := zk) (zkKey := zkKey)
      (child := child.output) source.1.1 runs.1 links.1 links.2 (transparent childrenOk) accepted⟩
  | pair r a b =>
    simp only [matchesCalls, Bool.and_eq_true] at links
    rw [Executions] at runs
    change (a.checkReceipts k zkKey false && b.checkReceipts k zkKey false) = true at childrenOk
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp childrenOk
    obtain ⟨mode, _, mid, v, w, _, _, shape, vm, self, slots⟩ :=
      verifiedPair (zk := zk) (zkKey := zkKey) (left := a.output) (right := b.output)
        (statement := r.statement) (env := r.envelope) source.1.1 source.1.2 runs.1 links.1
        links.2 (transparent left) (transparent right) accepted
    exact ⟨rootRow (zkKey := zkKey) accepted, mode, mid, v, w, shape, vm, self, slots⟩
  | quad r a b c d =>
    simp only [matchesCalls, Bool.and_eq_true] at links
    rw [Executions] at runs
    change (a.checkReceipts k zkKey false && b.checkReceipts k zkKey false &&
      c.checkReceipts k zkKey false && d.checkReceipts k zkKey false) = true at childrenOk
    simp only [Bool.and_eq_true] at childrenOk
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := childrenOk
    obtain ⟨mode, _, mid, v, w, _, _, shape, vm, self, slots⟩ :=
      verifiedQuadChildren (zk := zk) (zkKey := zkKey) (a := a.output) (b := b.output)
        (c := c.output) (d := d.output) (statement := r.statement) (env := r.envelope)
        source.1.1 source.2 runs.1 links.1 links.2
        (transparent ha) (transparent hb) (transparent hc) (transparent hd) accepted
    exact ⟨rootRow (zkKey := zkKey) accepted, mode, mid, v, w, shape, vm, self, slots⟩

theorem boundAt (source : checkSource s = true) (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k run) {p : List Nat} (found : t.atPath p = some x) :
    Bound s k (p.isEmpty && zk) x := by
  obtain ⟨passed, ran⟩ := atPath_checked ok runs found
  exact boundHere source passed ran

/-- A second successful check of a proof at any path has to use the
same mode and identical serialized public input, including every row
boundary. The argument uses the decoded body, not injectivity of a
digest of a flattened sequence. -/
theorem wire_at {p : List Nat} (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k run) (found : t.atPath p = some x)
    {mode : Bool} {key wire : ByteArray}
    (other : v7Backend.verifyV7Envelope mode key wire x.output.envelope = .ok ()) :
    (p.isEmpty && zk) = mode ∧ x.output.wire k = wire := by
  have first := (checkedHere (atPath_checked ok runs found).1).2
  unfold verifyHere at first
  obtain rfl := acceptedMode first other
  exact ⟨rfl, Ix.Cert.IxVMBridge.V7Envelope.accepted_wire_unique first other⟩

/-- Every VM occurrence is transparent, with the same key and input
as the host verifier and the supplied execution evidence. -/
theorem leaf_checked {claim : Ix.Claim} {env : ByteArray}
    (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k run) {p : List Nat} (found : t.atPath p = some (.leaf claim env)) :
    v7Backend.verifyV7Envelope false k.vmKey
      (Ix.Cli.FormalAiur.ixvmClaimsBytes k.vmIdx.val claim) env = .ok () ∧ run env := by
  obtain ⟨passed, ran⟩ := atPath_checked ok runs found
  have mode : (p.isEmpty && zk) = false := by
    simpa only [matchesCalls, Bool.not_eq_true'] using (checkedHere passed).1
  rw [mode] at passed
  rw [Executions] at ran
  have verified := transparent passed
  rw [output, PairChild.key, PairChild.wire, PairChild.envelope] at verified
  exact ⟨verified, ran⟩

/-- The ordered leaf traversal never adds a leaf outside the checked
tree. No decidable equality on whole claims or receipts is needed. -/
theorem leaf_path {claim : Ix.Claim} {env : ByteArray} (mem : (claim, env) ∈ t.leaves) :
    ∃ p, t.atPath p = some (.leaf claim env) := by
  induction t with
  | leaf c e =>
    simp only [leaves, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    exact ⟨[], rfl⟩
  | wrap r child ih =>
    obtain ⟨p, atP⟩ := ih mem
    exact ⟨0 :: p, atP⟩
  | pair r a b ia ib =>
    rcases List.mem_append.mp mem with ha | hb
    · obtain ⟨p, atP⟩ := ia ha
      exact ⟨0 :: p, atP⟩
    · obtain ⟨p, atP⟩ := ib hb
      exact ⟨1 :: p, atP⟩
  | quad r a b c d ia ib ic id =>
    simp only [leaves, List.mem_append] at mem
    rcases mem with ((ha | hb) | hc) | hd
    · obtain ⟨p, atP⟩ := ia ha
      exact ⟨0 :: p, atP⟩
    · obtain ⟨p, atP⟩ := ib hb
      exact ⟨1 :: p, atP⟩
    · obtain ⟨p, atP⟩ := ic hc
      exact ⟨2 :: p, atP⟩
    · obtain ⟨p, atP⟩ := id hd
      exact ⟨3 :: p, atP⟩

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.boundHere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundHere

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundAt

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.leaf_path' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_path

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wire_at

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.leaf_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_checked

end Ix.Cert.Aggr.V7Child.ReceiptTree
