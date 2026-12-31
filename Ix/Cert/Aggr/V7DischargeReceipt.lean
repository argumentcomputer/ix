import Ix.Cert.Aggr.V7DischargeDispatch
import Ix.Cert.Aggr.V7DischargeInputs
import Ix.Cert.Aggr.V7ReceiptLinks

/-! # Terminal binding discharge with two ordered v7 children

The first supplied child must state the check under an assumed binding.
The second proof is verified with the VM key on the corresponding binding
claim. The aggregate states the same check with the assumption discharged.
These concrete public bytes are checked separately from the preimage and
parser calls observed in the aggregation circuit.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Aggr.V7Child.BindingDischarge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (aggrClaimFp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue)

/-- All fields that must stay fixed across the discharge. -/
structure Subject where
  spec : Address
  binding : Address
  axioms : Option Address
  root : Address
  assumptions : Option Address

def Subject.checkEnv (a : Subject) (assumed : Bool) : Ix.Claim :=
  .checkEnv ⟨a.spec, a.binding, a.axioms, assumed, false⟩ a.root a.assumptions

def Subject.role (a : Subject) : Ix.Claim := .binding a.spec a.binding

private def proper : Option Address → Bool
  | none => true
  | some a => a.hash.size == 64

def Subject.wellFormed (a : Subject) : Bool :=
  a.spec.hash.size == 64 && a.binding.hash.size == 64 && proper a.axioms &&
    a.root.hash.size == 64 && proper a.assumptions

private theorem proper_size {o : Option Address} (h : proper o = true) :
    ∀ a, o = some a → a.hash.size = 64 := by
  cases o <;> simp_all [proper]

theorem well_formed {a : Subject} (ok : a.wellFormed = true) :
    a.role.WF ∧ ∀ assumed, (a.checkEnv assumed).WF := by
  simp only [Subject.wellFormed, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨spec, binding⟩, ax⟩, root⟩, asm⟩ := ok
  exact ⟨⟨spec, binding⟩, fun _ =>
    ⟨⟨spec, binding, proper_size ax⟩, fun h => by contradiction, root, proper_size asm⟩⟩

def matchesStatements (a : Subject) (before after : ByteArray) : Bool :=
  a.wellFormed && decide (before = (a.checkEnv true).ser) && decide (after = (a.checkEnv false).ser)

def Statements (a : Subject) (before after : ByteArray) : Prop :=
  before = (a.checkEnv true).ser ∧ after = (a.checkEnv false).ser ∧
  Ix.Claim.de before = .ok (a.checkEnv true) ∧
  Ix.Claim.de after = .ok (a.checkEnv false) ∧
  Ix.Claim.de a.role.ser = .ok (.binding a.spec a.binding) ∧
  Ix.Claim.validatorOf (a.checkEnv true) = 4 ∧ Ix.Claim.validatorOf (a.checkEnv false) = 3 ∧
  before ≠ after

theorem canonical {a : Subject} {before after : ByteArray}
    (matchOk : matchesStatements a before after = true) : Statements a before after := by
  simp only [matchesStatements, Bool.and_eq_true, decide_eq_true_eq] at matchOk
  obtain ⟨⟨ok, rfl⟩, rfl⟩ := matchOk
  obtain ⟨role, typed⟩ := well_formed ok
  have old := Ix.Claim.de_ser _ (typed true)
  have new := Ix.Claim.de_ser _ (typed false)
  refine ⟨rfl, rfl, old, new, Ix.Claim.de_ser _ role, rfl, rfl, ?_⟩
  intro same
  have eq := Except.ok.inj (old.symm.trans ((congrArg Ix.Claim.de same).trans new))
  have bad := congrArg Ix.Claim.validatorOf eq
  exact (by decide : (4 : UInt8) ≠ 3) bad

variable {a : Subject} {s : Checked} {k : WrapKeys} {zk : Bool} {zkKey : ByteArray}
  {left : ReceiptTree} {rhs : ByteArray} {r : EntryReceipt}

/-- Compare the selected controller with the kind and output of these
receipts even when the execution evidence is checked separately. -/
def matchesController (left : PairChild) (r : EntryReceipt) : Bool :=
  r.calls.any fun c =>
    c.name == "AggregationV7::aggr_discharge_binding" &&
      match c.args with
      | [kind, _, _, _, _, _, out] =>
        kind == natV left.kind.code &&
        out == digestValue (packDigest (Address.b2m16 r.statement))
      | _ => false

/-- Extra evidence for the terminal operation. The verifier checks the
received left tree and the binding envelope independently. Only the
outer proof may be hiding. This check creates no CLI acceptance route. -/
def check (k : WrapKeys) (zkKey : ByteArray) (zk : Bool) (a : Subject)
    (left : ReceiptTree) (rhs : ByteArray) (r : EntryReceipt) : Bool :=
  matchesStatements a left.output.statement r.statement &&
  dischargeIdentity k r.calls && matchesController left.output r &&
  carriesPairBodies r.calls left.output.envelope rhs &&
  left.checkReceipts k zkKey false &&
  (ReceiptTree.leaf a.role rhs).checkReceipts k zkKey false &&
  (v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
    (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope).isOk

def checkSource (s : Checked) : Bool :=
  ReceiptTree.checkSource s && checkFns s.src Discharge.program

theorem verified (ok : check k zkKey zk a left rhs r = true) :
    Statements a left.output.statement r.statement ∧
    left.checkReceipts k zkKey false = true ∧
    (ReceiptTree.leaf a.role rhs).checkReceipts k zkKey false = true ∧
    v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope = .ok () ∧
    dischargeIdentity k r.calls = true ∧ carriesPairBodies r.calls left.output.envelope rhs = true := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨claims, kind⟩, _⟩, slots⟩, l⟩, b⟩, terminal⟩ := ok
  refine ⟨canonical claims, l, b, ?_, kind, slots⟩
  cases eq : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope with
  | ok => rfl
  | error => rw [eq] at terminal; contradiction

/-- The public entry chose the correct discharge controller and used the
right slot for the binding receipt. The load and parser observations concern
the same two public digests. This result does not identify the loaded
preimages with the supplied claims from digest equality alone. -/
def Observed (s : Checked) (k : WrapKeys) (zk : Bool) (a : Subject)
    (left : ReceiptTree) (rhs : ByteArray) (r : EntryReceipt) : Prop :=
  Statements a left.output.statement r.statement ∧
  ReceiptTree.RootRow k zk r ∧
  ∃ vm self mid, ShapeRead s (_root_.Aggr.dischargeShapeCode left.output.kind) mid ∧
    loadValue mid vm = .ok (keyCell k.vmKey) ∧
    loadValue mid self = .ok (keyCell k.selfKey) ∧
    DischargeInputs s k vm self mid r.heap left.output (.leaf a.role rhs)
      (packDigest (Address.b2m16 r.statement))

private theorem root_row
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) r.envelope = .ok ()) :
    ReceiptTree.RootRow k zk r := by
  obtain ⟨row, body, eq, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root terminal
  exact ⟨row, body, by simpa [aggrClaimFp] using congrArg List.length eq, eq⟩

private theorem ordered {l b : PairChild}
    (dispatch : checkFns s.src PairDispatch.program = true)
    (main : checkFns s.src Discharge.program = true)
    (entry : r.observed s k)
    (select : dischargeIdentity k r.calls = true)
    (compare : carriesPairBodies r.calls l.envelope b.envelope = true)
    (hl : v7Backend.verifyV7Envelope false (l.key k) (l.wire k) l.envelope = .ok ())
    (hb : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ()) :
    ∃ vm self mid, ShapeRead s (_root_.Aggr.dischargeShapeCode l.kind) mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧
      loadValue mid self = .ok (keyCell k.selfKey) ∧
      DischargeInputs s k vm self mid r.heap l b (packDigest (Address.b2m16 r.statement)) := by
  obtain ⟨kind, vm, self, mid, cs, shape, vmKey, selfKey, sub, controller⟩ :=
    dischargeDispatch (s := s) (k := k) (statement := r.statement) dispatch entry select
  obtain ⟨which, _, inputs⟩ :=
    dischargeInputs (s := s) (k := k) (vm := vm) (self := self) (kind := kind)
      (out := packDigest (Address.b2m16 r.statement)) (left := l) (right := b)
      main hl hb compare sub controller
  rw [which] at shape
  exact ⟨vm, self, mid, shape, vmKey, selfKey, inputs⟩

theorem observed (source : checkSource s = true)
    (entry : r.observed s k) (ok : check k zkKey zk a left rhs r = true) :
    Observed s k zk a left rhs r := by
  obtain ⟨claims, leftOk, bindingOk, terminal, select, compare⟩ := verified ok
  have source' : ReceiptTree.checkSource s = true ∧ checkFns s.src Discharge.program = true :=
    Bool.and_eq_true_iff.mp source
  have dispatch := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source'.1).1).1
  have hl := ReceiptTree.transparent leftOk
  have hb := ReceiptTree.transparent bindingOk
  simp only [ReceiptTree.output] at hb
  have final := root_row (k := k) (zk := zk) (r := r) (zkKey := zkKey) terminal
  have pair := ordered (s := s) (k := k) (r := r) (l := left.output) (b := .leaf a.role rhs)
    dispatch source'.2 entry select compare hl hb
  exact ⟨claims, final, pair⟩

private def sample : Subject := ⟨Address.zero, Address.zero, none, Address.zero, none⟩
#guard matchesStatements sample (sample.checkEnv true).ser (sample.checkEnv false).ser
#guard !(matchesStatements sample (sample.checkEnv false).ser (sample.checkEnv true).ser)
#guard !(matchesStatements sample (sample.checkEnv true).ser (sample.checkEnv true).ser)
#guard !(matchesStatements sample sample.role.ser (sample.checkEnv false).ser)
#guard !({ sample with binding := ⟨ByteArray.empty⟩ } : Subject).wellFormed

/-- info: 'Ix.Cert.Aggr.V7Child.BindingDischarge.well_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms well_formed

/-- info: 'Ix.Cert.Aggr.V7Child.BindingDischarge.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical

/-- info: 'Ix.Cert.Aggr.V7Child.BindingDischarge.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified

/-- info: 'Ix.Cert.Aggr.V7Child.BindingDischarge.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observed

end Ix.Cert.Aggr.V7Child.BindingDischarge
