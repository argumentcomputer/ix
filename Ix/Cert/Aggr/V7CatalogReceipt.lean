import Ix.Cert.Aggr.V7CatalogInputs
import Ix.Cert.Aggr.V7VerifiedChild

/-! # Public inputs of cross-binding and catalog joins

The observed entry determines the shape. The two recursive envelopes
and the terminal envelope are checked on the caller's actual statements.
Later semantic steps still need interpretations of those statements.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Aggr.V7Child.CatalogReceipt

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

def childOk (k : WrapKeys) (x : PairChild) : Prop :=
  v7Backend.verifyV7Envelope false (x.key k) (x.wire k) x.envelope = .ok ()

def rootOk (k : WrapKeys) (zkKey : ByteArray) (zk : Bool) (r : EntryReceipt) : Prop :=
  v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
    (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope = .ok ()

/-- A terminal step, with both children in controller order. The control
path records the child inputs and actual output parse and comparisons.
The supplied child proofs must be independently accepted. -/
structure Observed (s : Checked) (k : WrapKeys) (zkKey : ByteArray) (zk : Bool)
    (r : EntryReceipt) (l b : PairChild) (catalog : Bool) : Prop where
  entry : r.observed s k
  left : childOk k l
  right : childOk k b
  terminal : rootOk k zkKey zk r
  rootRow : ReceiptTree.RootRow k zk r
  kinds : l.kind = .aggr ∧ b.kind = .aggr
  path : ∃ vm self mid, ShapeRead s (catalogShape catalog) mid ∧
    loadValue mid vm = .ok (keyCell k.vmKey) ∧
    loadValue mid self = .ok (keyCell k.selfKey) ∧
    CatalogInputs s k catalog vm self mid r.heap l b (packDigest (Address.b2m16 r.statement))

variable {s : Checked} {k : WrapKeys} {zkKey : ByteArray} {zk catalog : Bool}
    {r : EntryReceipt} {l b : PairChild}

theorem selected
    (dispatch : checkFns s.src PairDispatch.program = true)
    (body : checkFns s.src Catalog.program = true)
    (entry : r.observed s k)
    (identity : catalogIdentity k r.calls = true)
    (rows : carriesPairBodies r.calls l.envelope b.envelope = true)
    (left : childOk k l) (right : childOk k b)
    (terminal : rootOk k zkKey zk r) :
    ∃ mode, Observed s k zkKey zk r l b mode := by
  obtain ⟨row, kl, kb, mode, path⟩ := verifiedCatalogInputs (s := s) (k := k)
    (left := l) (right := b) (r := r) (zk := zk) (zkKey := zkKey)
    dispatch body entry identity rows left right terminal
  exact ⟨mode, entry, left, right, terminal, row, ⟨kl, kb⟩, path⟩

/-- Construct the two verified child objects from their corresponding
envelopes. Neither a header assumption nor a second verifier is used. -/
theorem child_wires (h : Observed s k zkKey zk r l b catalog) :
    ∃ a d : VerifiedChildProofV7 InstalledChild,
      a.vkBytes = k.selfKey ∧ d.vkBytes = k.selfKey ∧
      a.claimsBytes = aggrClaimsBytes k.allowed k.aggrIdx.val l.statement ∧
      d.claimsBytes = aggrClaimsBytes k.allowed k.aggrIdx.val b.statement ∧
      a.allowZk = false ∧ d.allowZk = false := by
  refine ⟨l.verified k h.left, b.verified k h.right, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · have recL := h.kinds.1
    cases l <;> simp [PairChild.kind] at recL
    rfl
  · have recR := h.kinds.2
    cases b <;> simp [PairChild.kind] at recR
    rfl
  · have recL := h.kinds.1
    cases l <;> simp [PairChild.kind] at recL
    rfl
  · have recR := h.kinds.2
    cases b <;> simp [PairChild.kind] at recR
    rfl

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogReceipt.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogReceipt.child_wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms child_wires

end Ix.Cert.Aggr.V7Child.CatalogReceipt
