import Ix.Cert.Aggr.V7Pair
import Ix.Cert.Aggr.V7ChildChain

/-! Relate the ordered public rows read in the v7 pair to the preambles
of separately verified child envelopes. Neither the parent proof alone
nor matching row bytes identifies the entire child proof byte string. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind)
open Ix.Cert.IxVMBridge (Digest16 claimFp aggrClaimFp aggrClaimFp_layout)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest digestValue)

inductive PairChild where
  | leaf (claim : Ix.Claim) (envelope : ByteArray)
  | recursive (statement envelope : ByteArray)

namespace PairChild

def kind : PairChild → ChildKind
  | .leaf .. => .ixvm
  | .recursive .. => .aggr

def envelope : PairChild → ByteArray
  | .leaf _ env | .recursive _ env => env

def statement : PairChild → ByteArray
  | .leaf claim _ => Ix.Claim.ser claim
  | .recursive bytes _ => bytes

def key (k : WrapKeys) : PairChild → ByteArray
  | .leaf .. => k.vmKey
  | .recursive .. => k.selfKey

def wire (k : WrapKeys) : PairChild → ByteArray
  | .leaf claim _ => Ix.Cli.FormalAiur.ixvmClaimsBytes k.vmIdx.val claim
  | .recursive bytes _ =>
    Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed k.aggrIdx.val bytes

def digest (c : PairChild) := packDigest (Address.b2m16 c.statement)

theorem accepted {k : WrapKeys} {c : PairChild}
    (ok : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ()) :
    ∃ row, bodyClaims false (c.envelope.extract 141 c.envelope.size) = some #[row] ∧
      ChildClaim (c.kind.code : F) k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) c.digest (row.toList.map baseToFp) := by
  cases c with
  | leaf claim env =>
    obtain ⟨row, rb, rw, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.leaf
      (idx := k.vmIdx.val) (claim := claim) ok
    exact ⟨row, rb, Or.inl ⟨by simp [kind, ChildKind.code], rw⟩⟩
  | recursive bytes env =>
    obtain ⟨row, rb, rw, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root
      (idx := k.aggrIdx.val) (allowed := k.allowed) (statement := bytes) ok
    exact ⟨row, rb, Or.inr ⟨by simp [kind, ChildKind.code], rw⟩⟩

end PairChild

/-- The rows are compared one for one in trace order. Both child envelopes
use the transparent decoder, even when the terminal root is hiding. -/
def carriesPairBodies (calls : Calls) (left right : ByteArray) : Bool :=
  match bodyClaims false (left.extract 141 left.size), bodyClaims false (right.extract 141 right.size) with
  | some ls, some rs =>
    match ls.toList, rs.toList with
    | [l], [r] => pairRows calls == some (l.toList.map baseToFp, r.toList.map baseToFp)
    | _, _ => false
  | _, _ => false

/-- The exact row determines the role and all sixteen output words.
In particular, no two differently typed children can share a v7 row. -/
theorem childClaim_unique {vi ai : Nat} {a x y : Digest16} {l r : ChildKind} {words : List F}
    (left : ChildClaim (l.code : F) vi ai a x words)
    (right : ChildClaim (r.code : F) vi ai a y words) : l = r ∧ x = y := by
  have index : (l.code : F) = (r.code : F) → l = r := by
    cases l <;> cases r <;> simp [ChildKind.code]
  rcases left with ⟨lk, hl⟩ | ⟨lk, hl⟩ <;> rcases right with ⟨rk, hr⟩ | ⟨rk, hr⟩
  · exact ⟨index (lk.trans rk.symm), List.ofFn_injective (List.cons.inj
      (List.cons.inj (hl.symm.trans hr)).2).2⟩
  · have n := congrArg List.length (hl.symm.trans hr)
    simp [claimFp, aggrClaimFp] at n
  · have n := congrArg List.length (hl.symm.trans hr)
    simp [claimFp, aggrClaimFp] at n
  · have eq := congrArg (fun ws => List.drop 18 ws) (hl.symm.trans hr)
    exact ⟨index (lk.trans rk.symm), List.ofFn_injective
      ((aggrClaimFp_layout ai _ _).2.2.symm.trans (eq.trans (aggrClaimFp_layout ai _ _).2.2))⟩

private theorem bindChild {s : Checked} {k : WrapKeys} {vm self d : Val} {slot : F}
    {h h' : Heap F} {kind : ChildKind} {child : PairChild} {words : List F}
    (slotOk : SlotRow s slot (kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h d h' words)
    (claim : ChildClaim (child.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) child.digest words) :
    kind = child.kind ∧ d = digestValue child.digest := by
  obtain ⟨_, _, _, _, _, _, typed, eq, _⟩ := slotOk
  obtain ⟨same, digestEq⟩ := childClaim_unique typed claim
  exact ⟨same, eq.trans (congrArg digestValue digestEq)⟩

/-- Typed, independently accepted children uniquely determine the two
ordered preimage-load arguments of the observed pair. -/
def PairInputs (s : Checked) (k : WrapKeys) (mode : Bool) (vm self : Val) (h h' : Heap F)
    (left right : PairChild) (out : Digest16) : Prop :=
  ∃ l r m n p q,
    bodyClaims false (left.envelope.extract 141 left.envelope.size) = some #[l] ∧
    bodyClaims false (right.envelope.extract 141 right.envelope.size) = some #[r] ∧
    SlotRow s 0 (left.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h (digestValue left.digest) m (l.toList.map baseToFp) ∧
    SlotRow s 1 (right.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) m (digestValue right.digest) n (r.toList.map baseToFp) ∧
    loadCheckEnv s (digestValue left.digest) n p ∧ loadCheckEnv s (digestValue right.digest) p q ∧
    outputChecked s out q ∧ PairJoin s mode (digestValue left.digest) (digestValue right.digest) out n h'

private theorem acceptedPairRows {k : WrapKeys} {left right : PairChild} {calls : Calls}
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (wire : carriesPairBodies calls left.envelope right.envelope = true) :
    ∃ l r,
      bodyClaims false (left.envelope.extract 141 left.envelope.size) = some #[l] ∧
      bodyClaims false (right.envelope.extract 141 right.envelope.size) = some #[r] ∧
      ChildClaim (left.kind.code : F) k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) left.digest (l.toList.map baseToFp) ∧
      ChildClaim (right.kind.code : F) k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) right.digest (r.toList.map baseToFp) ∧
      pairRows calls = some (l.toList.map baseToFp, r.toList.map baseToFp) := by
  obtain ⟨l, hl, claimL⟩ := PairChild.accepted leftOk
  obtain ⟨r, hr, claimR⟩ := PairChild.accepted rightOk
  have rows : pairRows calls = some (l.toList.map baseToFp, r.toList.map baseToFp) := by
    unfold carriesPairBodies at wire
    rw [hl, hr] at wire
    exact eq_of_beq wire
  exact ⟨l, r, hl, hr, claimL, claimR, rows⟩

/-- On a given trace, any two independently verified pairs matching the
decoder calls have the same child roles and full addresses in the same
order. This does not identify arbitrary preimages or proof bytes. -/
theorem pairChildrenBinding {k : WrapKeys} {left right left' right' : PairChild} {calls : Calls}
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (wire : carriesPairBodies calls left.envelope right.envelope = true)
    (leftOk' : v7Backend.verifyV7Envelope false (left'.key k) (left'.wire k) left'.envelope = .ok ())
    (rightOk' : v7Backend.verifyV7Envelope false (right'.key k) (right'.wire k) right'.envelope = .ok ())
    (wire' : carriesPairBodies calls left'.envelope right'.envelope = true) :
    left.kind = left'.kind ∧ right.kind = right'.kind ∧
    Address.b2m16 left.statement = Address.b2m16 left'.statement ∧
    Address.b2m16 right.statement = Address.b2m16 right'.statement := by
  obtain ⟨_, _, _, _, cl, cr, rows⟩ := acceptedPairRows leftOk rightOk wire
  obtain ⟨_, _, _, _, cl', cr', rows'⟩ := acceptedPairRows leftOk' rightOk' wire'
  obtain ⟨sameL, sameR⟩ := Prod.mk.inj (Option.some.inj (rows.symm.trans rows'))
  rw [← sameL] at cl'
  rw [← sameR] at cr'
  obtain ⟨kl, dl⟩ := childClaim_unique cl cl'
  obtain ⟨kr, dr⟩ := childClaim_unique cr cr'
  exact ⟨kl, kr,
    IxVM.Refinement.packDigest_inj (Address.b2m16Pure_size _) (Address.b2m16Pure_size _) dl,
    IxVM.Refinement.packDigest_inj (Address.b2m16Pure_size _) (Address.b2m16Pure_size _) dr⟩

theorem pairInputs {s : Checked} {k : WrapKeys} {vm self r : Val}
    {h h' : Heap F} {cs calls : Calls} {mode : Bool} {lk rk : ChildKind}
    {left right : PairChild} {out : Digest16}
    (checked : checkFns s.src Pair.program = true)
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (wire : carriesPairBodies calls left.envelope right.envelope = true)
    (sub : cs.Sublist calls)
    (ob : ObsFn (W s) (pairName mode)
      [natV lk.code, natV rk.code, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)), digestValue out] h r h' cs) :
    lk = left.kind ∧ rk = right.kind ∧ PairInputs s k mode vm self h h' left right out := by
  obtain ⟨l, r, hl, hr, claimL, claimR, rows⟩ := acceptedPairRows leftOk rightOk wire
  obtain ⟨_, d, e, m, n, sl, sr, joined⟩ := pairSlots checked rows sub ob
  obtain ⟨rfl, rfl⟩ := bindChild sl claimL
  obtain ⟨rfl, rfl⟩ := bindChild sr claimR
  obtain ⟨p, q, loadL, loadR, output⟩ := joined.loads
  exact ⟨rfl, rfl, l, r, m, n, p, q, hl, hr, sl, sr, loadL, loadR, output, joined⟩

end Ix.Cert.Aggr.V7Child
