import Ix.Cert.Aggr.V7QuadDispatch
import Ix.Cert.Aggr.V7QuadOrdered

/-! Four independently verified transparent child envelopes at the actual
v7 quad entry. The source observation and row correspondence are explicit
premises. These results neither extract an execution from root acceptance
nor identify an entire proof byte string from its public row. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16 aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue)

/-- Each kind returned by the controller's kind read and each digest
returned by a numbered slot is identified by its own verified child.
The four subsequent loads use those exact commitments, in order. -/
def QuadInputs (s : Checked) (k : WrapKeys) (vm self : Val) (h : Heap F)
    (a b c d : PairChild) (out : Digest16) : Prop :=
  ∃ k0 k1 k2 k3 d0 d1 d2 d3 m0 m1 m2 m3 m4 m5 m6 m7 m8 reads,
    ObsFn (W s) "AggregationV7::aggr_read_quad_kinds" [] h (.tuple [k0,k1,k2,k3]) m0 reads ∧
    QuadChildSlot s k 0 vm self m0 k0 d0 m1 a ∧
    QuadChildSlot s k 1 vm self m1 k1 d1 m2 b ∧
    QuadChildSlot s k 2 vm self m2 k2 d2 m3 c ∧
    QuadChildSlot s k 3 vm self m3 k3 d3 m4 d ∧
    loadCheckEnv s (digestValue a.digest) m4 m5 ∧
    loadCheckEnv s (digestValue b.digest) m5 m6 ∧
    loadCheckEnv s (digestValue c.digest) m6 m7 ∧
    loadCheckEnv s (digestValue d.digest) m7 m8 ∧ outputChecked s out m8

/-- Recover the ordered slots and all four child preimage arguments
from either quad controller, retaining the public output hash comparison. -/
theorem quadInputs {s : Checked} {k : WrapKeys} {vm self r : Val} {structural : Bool}
    {out : Digest16} {h h' : Heap F} {cs calls : Calls} {a b c d : PairChild}
    (checked : checkFns s.src Quad.program = true)
    (okA : v7Backend.verifyV7Envelope false (a.key k) (a.wire k) a.envelope = .ok ())
    (okB : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (okC : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ())
    (okD : v7Backend.verifyV7Envelope false (d.key k) (d.wire k) d.envelope = .ok ())
    (wire : carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true)
    (sub : cs.Sublist calls)
    (ob : ObsFn (W s) (quadName structural)
      [vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
       digestValue (packDigest (Address.b2m16 k.allowed)), digestValue out] h r h' cs) :
    r = .tuple [] ∧ QuadInputs s k vm self h a b c d out := by
  cases structural
  case' false =>
    cases QuadObs.«AggregationV7::aggr_quad_v7».obs checked ob
    rename_i kinds c0 c1 c2 c3 l0 p0 l1 p1 l2 p2 l3 p3 _ _ read hash pack eq parsed
      _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ ret _ trace
  case' true =>
    cases QuadObs.«AggregationV7::aggr_quad_structural_v7».obs checked ob
    rename_i kinds c0 c1 c2 c3 l0 p0 l1 p1 l2 p2 l3 p3 _ _ read hash pack eq parsed
      _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ ret _ trace
  all_goals
    rw [eq] at pack
    obtain ⟨first, second, third, fourth⟩ := quadSlotRows okA okB okC okD wire (by
      apply List.Sublist.trans _ sub
      rw [trace]
      apply List.Sublist.cons
      apply List.Sublist.trans _ (List.sublist_append_right _ _)
      apply List.Sublist.cons
      apply List.Sublist.append_left
      apply List.Sublist.cons
      apply List.Sublist.append_left
      apply List.Sublist.cons
      apply List.Sublist.append_left
      apply List.Sublist.cons
      exact List.sublist_append_left _ _) c0 c1 c2 c3
    rw [first.2.1] at l0
    rw [second.2.1] at l1
    rw [third.2.1] at l2
    rw [fourth.2.1] at l3
    exact ⟨ret, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kinds,
      first, second, third, fourth, ⟨_, _, _, _, _, l0, p0⟩, ⟨_, _, _, _, _, l1, p1⟩,
      ⟨_, _, _, _, _, l2, p2⟩, ⟨_, _, _, _, _, l3, p3⟩,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, read, hash, pack, parsed⟩⟩

/-- The observed entry is either shape 19 or shape 20. It loaded the
two actual key addresses, called all four child slots, and compared the
packed output commitment used by the verified root. The hiding flag is
independent of whether the observed join was flat or structural. -/
theorem verifiedQuadChildren {s : Checked} {k : WrapKeys} {a b c d : PairChild}
    {zk : Bool} {zkKey statement env : ByteArray} {h : Heap F} {calls : Calls}
    (dispatchChecked : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Quad.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : quadIdentity k calls = true)
    (wire : carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true)
    (okA : v7Backend.verifyV7Envelope false (a.key k) (a.wire k) a.envelope = .ok ())
    (okB : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (okC : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ())
    (okD : v7Backend.verifyV7Envelope false (d.key k) (d.wire k) d.envelope = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val statement) env = .ok ()) :
    ∃ mode row mid vmAddr selfAddr,
      bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp = aggrClaimFp k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) ∧
      ShapeRead s (quadShape mode) mid ∧
      loadValue mid vmAddr = .ok (keyCell k.vmKey) ∧
      loadValue mid selfAddr = .ok (keyCell k.selfKey) ∧
      QuadInputs s k vmAddr selfAddr mid a b c d (packDigest (Address.b2m16 statement)) := by
  obtain ⟨row, body, words, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root rootOk
  obtain ⟨mode, vm, self, mid, _, shape, hv, ha, sub, run⟩ :=
    quadDispatch dispatchChecked entry identity
  exact ⟨mode, row, mid, vm, self, body, words, shape, hv, ha,
    (quadInputs checked okA okB okC okD wire sub run).2⟩

end Ix.Cert.Aggr.V7Child
