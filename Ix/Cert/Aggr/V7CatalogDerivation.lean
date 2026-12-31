import Ix.Cert.Aggr.V7CatalogReceipt
import Ix.Cert.Aggr.V7DischargeReceipt

/-! # Catalog joins and binding discharge in the 21-shape model

The two proof objects in each construction come from the installed
verifier on the supplied envelopes. The semantic statement bindings
for their exact wires and the child derivations are explicit inputs.
The root's wire interpretation is separate from verifier acceptance.
The unions below are logical unions of the interpreted sets, without
a claim that a Merkle preimage can be recovered from the root.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Aggr.V7Child.CatalogDerivation

open _root_.Aggr
open Ix.DynamicLink
open Cryptix.CertiFRI.P3 (Fp5Model)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)

abbrev Statement :=
  AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry

abbrev Members := (Address × (Address → Prop) × (Address → Prop)) → Prop

/-- The class case and validated binding case are admissible. An assumed
binding is never a catalog member. -/
inductive Part where
  | member (mode : ValidatorMode Address) (discharged : mode.isBindingDischarged = true)
      (subjects axioms : Address → Prop)
  | catalog (members : Members)

def Part.statement : Part → Statement
  | .member m _ S Ax => .checkEnv m S (fun _ => False) Ax (fun _ => False) (fun _ => False)
  | .catalog members => .catalogStmt members

def Part.members : Part → Members
  | .member m _ S Ax => fun p => p = (m.bindingOf, S, Ax)
  | .catalog members => members

private theorem Part.side (p : Part) :
    (∃ mode S Ax, p.statement =
      .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
        mode.isBindingDischarged = true ∧ ∀ m, p.members m ↔ m = (mode.bindingOf, S, Ax)) ∨
    p.statement = .catalogStmt p.members := by
  cases p with
  | member m h S Ax => exact .inl ⟨m, S, Ax, rfl, h, fun _ => Iff.rfl⟩
  | catalog _ => exact .inr rfl

variable {s : Checked} {k : WrapKeys} {zkKey : ByteArray} {zk : Bool}
    {r : EntryReceipt} {l b : PairChild} {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}

/-- The same leaf rule required by the existing aggregation soundness theorem. -/
def LeafStep (sem : AggrSemantics Address Address EvalAssumption Address Fp5Model
    DynamicLinkStatement LinkedCircuitEntry)
    (Valid : Address → (Address → Prop) → Address → Prop) : Prop :=
  ∀ role Ax (leaf : HashAcyclicity.OrderedLeaf Address),
    (∀ x, leaf.S x → sem.Checked role Ax (fun _ => False) (fun _ => False) x) →
    (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
    (∀ a, leaf.A a → Valid role Ax a) → ∀ x, leaf.S x → Valid role Ax x

/-- The verified terminal envelope, its interpretation and the two
ordered child wires are all preserved by the constructed derivation. -/
def Joined (bind : ClaimsBindingV7) (sem : AggrSemantics Address Address EvalAssumption
    Address Fp5Model DynamicLinkStatement LinkedCircuitEntry)
    (batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop)
    (k : WrapKeys) (zkKey : ByteArray) (zk : Bool) (r : EntryReceipt)
    (l b : PairChild) (shape : Nat) (stmt : Statement) : Prop :=
  CatalogReceipt.rootOk k zkKey zk r ∧
  bind.stmtClaimsBind (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement) stmt ∧
  ∃ t : AcceptedAggrTreeV7 InstalledChild bind sem batchClaim stmt,
    t.rootShape?.map AggrShapeV7.code = some shape ∧
    (t.childProofs.take 2).map (fun v => (v.vkBytes, v.claimsBytes)) =
      [(l.key k, l.wire k), (b.key k, b.wire k)] ∧ t.dynamicLinkDischarges = 0

/-- Shape 16 works for two members, nested catalogs or a mix of the two.
The result covers every member in either input, including overlaps. -/
theorem catalog
    (obs : CatalogReceipt.Observed s k zkKey zk r l b true)
    (a d : Part)
    (ha : bind.stmtClaimsBind (l.wire k) a.statement)
    (hd : bind.stmtClaimsBind (b.wire k) d.statement)
    (ta : AcceptedAggrTreeV7 InstalledChild bind sem batchClaim a.statement)
    (td : AcceptedAggrTreeV7 InstalledChild bind sem batchClaim d.statement)
    (target : bind.stmtClaimsBind (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement)
      (.catalogStmt (fun m => a.members m ∨ d.members m)))
    (rule : LeafStep sem Valid) :
    Joined bind sem batchClaim k zkKey zk r l b (catalogShape true)
      (.catalogStmt (fun m => a.members m ∨ d.members m)) ∧
    (∀ role S Ax, a.members (role, S, Ax) ∨ d.members (role, S, Ax) →
      ∀ x, S x → Valid role Ax x) := by
  let tree := AcceptedAggrTreeV7.catalogJoin (membersL := a.members) (membersR := d.members)
    (membersOut := fun m => a.members m ∨ d.members m)
    (l.verified k obs.left) (b.verified k obs.right) ha hd ta td a.side d.side (fun _ => Iff.rfl)
  obtain ⟨holds, none⟩ := acceptedAggrTreeV7_catalog_sound (sem := sem) (Valid := Valid) rule tree
  exact ⟨⟨obs.terminal, target, tree, rfl, rfl, none⟩, holds⟩

/-- Shape 15 takes the union of both subject sets and both axiom sets.
The class relation for each binding remains an explicit premise. -/
theorem cross
    (obs : CatalogReceipt.Observed s k zkKey zk r l b false)
    {modeL modeR : ValidatorMode Address} {klass : Address}
    {SL SR AxL AxR : Address → Prop}
    (dl : modeL.isBindingDischarged = true) (dr : modeR.isBindingDischarged = true)
    (cl : modeL = .literalClass klass ∨ sem.LiteralClassOf modeL.bindingOf klass)
    (cr : modeR = .literalClass klass ∨ sem.LiteralClassOf modeR.bindingOf klass)
    (hl : bind.stmtClaimsBind (l.wire k) ((Part.member modeL dl SL AxL).statement))
    (hr : bind.stmtClaimsBind (b.wire k) ((Part.member modeR dr SR AxR).statement))
    (tl : AcceptedAggrTreeV7 InstalledChild bind sem batchClaim (Part.member modeL dl SL AxL).statement)
    (tr : AcceptedAggrTreeV7 InstalledChild bind sem batchClaim (Part.member modeR dr SR AxR).statement)
    (target : bind.stmtClaimsBind (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement)
      (.checkEnv (.literalClass klass) (fun x => SL x ∨ SR x) (fun _ => False)
        (fun x => AxL x ∨ AxR x) (fun _ => False) (fun _ => False)))
    (rule : LeafStep sem Valid) :
    Joined bind sem batchClaim k zkKey zk r l b (catalogShape false)
      (.checkEnv (.literalClass klass) (fun x => SL x ∨ SR x) (fun _ => False)
        (fun x => AxL x ∨ AxR x) (fun _ => False) (fun _ => False)) ∧
    (∀ x, SL x ∨ SR x → Valid klass (fun y => AxL y ∨ AxR y) x) := by
  let tree := AcceptedAggrTreeV7.crossBinding
    (modeL := modeL) (modeR := modeR) (SL := SL) (SR := SR) (AxL := AxL) (AxR := AxR)
    (Sout := fun x => SL x ∨ SR x) (AxOut := fun x => AxL x ∨ AxR x)
    (l.verified k obs.left) (b.verified k obs.right) hl hr tl tr dl dr cl cr
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  obtain ⟨holds, none⟩ := acceptedAggrTreeV7_checkEnv_sound (sem := sem) (Valid := Valid) rule rfl tree
  exact ⟨⟨obs.terminal, target, tree, rfl, rfl, none⟩, holds⟩

/-- The CheckEnv child in slot zero may be a VM receipt or a recursive
receipt. The binding derivation always uses the VM envelope actually
verified in slot one. The semantic binding validity and statement
interpretations must be supplied for this exact binding and both wires. -/
theorem discharge {a : BindingDischarge.Subject} {t : ReceiptTree} {rhs : ByteArray}
    (source : BindingDischarge.checkSource s = true)
    (checked : BindingDischarge.check k zkKey zk a t rhs r = true)
    (entry : r.observed s k)
    {S Ax : Address → Prop}
    (left : bind.stmtClaimsBind (t.output.wire k)
      (.checkEnv (.assumedBinding a.binding) S (fun _ => False) Ax (fun _ => False) (fun _ => False)))
    (right : bind.stmtClaimsBind ((PairChild.leaf a.role rhs).wire k) (.bindingStmt a.binding))
    (child : AcceptedAggrTreeV7 InstalledChild bind sem batchClaim
      (.checkEnv (.assumedBinding a.binding) S (fun _ => False) Ax (fun _ => False) (fun _ => False)))
    (valid : sem.BindingValid a.binding)
    (target : bind.stmtClaimsBind (aggrClaimsBytes k.allowed k.aggrIdx.val r.statement)
      (.checkEnv (.validated a.binding) S (fun _ => False) Ax (fun _ => False) (fun _ => False)))
    (rule : LeafStep sem Valid) :
    BindingDischarge.Observed s k zk a t rhs r ∧
    Joined bind sem batchClaim k zkKey zk r t.output (.leaf a.role rhs)
      (dischargeShapeCode t.output.kind)
      (.checkEnv (.validated a.binding) S (fun _ => False) Ax (fun _ => False) (fun _ => False)) ∧
    (∀ x, S x → Valid a.binding Ax x) := by
  obtain ⟨_, lOk, bOk, terminal, _⟩ := BindingDischarge.verified checked
  have hb := ReceiptTree.transparent bOk
  simp only [ReceiptTree.output] at hb
  let lProof := t.output.verified k (ReceiptTree.transparent lOk)
  let bProof := (PairChild.leaf a.role rhs).verified k hb
  let bTree := AcceptedAggrTreeV7.bindingLeaf (batchClaim := batchClaim) (sem := sem)
    (bind := bind) bProof right valid
  let tree := AcceptedAggrTreeV7.dischargeBinding (t.output.kind == .aggr)
    lProof bProof left right child bTree
  obtain ⟨holds, none⟩ := acceptedAggrTreeV7_checkEnv_sound (sem := sem) (Valid := Valid) rule rfl tree
  refine ⟨BindingDischarge.observed source entry checked, ⟨terminal, target, tree, ?_, rfl, none⟩, holds⟩
  unfold tree
  cases t.output.kind <;> rfl

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catalog

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogDerivation.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cross

/-- info: 'Ix.Cert.Aggr.V7Child.CatalogDerivation.discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discharge

end Ix.Cert.Aggr.V7Child.CatalogDerivation
