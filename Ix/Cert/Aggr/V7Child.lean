import Ix.Cert.Aggr.V7ChildWrap
import Ix.Cert.IxVMBridge.V7Envelope

/-! # Binding observed v7 wrapper calls to separately verified child and root bodies

The allowed blob always names the transparent self key. Only the root verification can
select a separate ZK key. The child and root statements here are independent. An accepted root does not supply
a child proof or an observed execution. The executable `carriesBody` check identifies
the accepted child's body at the actual decoder call in the supplied wrapper trace.
The theorems then equate full B2M16 addresses without a hash injectivity assumption.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (claimFp aggrClaimFp aggrClaimFp_layout)
open Ix.Cert.IxVMBridge.V7Envelope
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest packDigest_inj)

variable {s : Checked} {h h' : Heap F} {cs : Calls} {r vmAddr selfAddr : Val}

/-- Children of the aggregation circuit use the transparent v7 batch format.
The installed envelope decoder must find exactly one matching row. -/
def carriesBody (cs : Calls) (env : ByteArray) : Bool :=
  match bodyClaims false (env.extract 141 env.size) with
  | some rows =>
    match rows.toList with
    | [row] => carriesRow cs (row.toList.map baseToFp)
    | _ => false
  | none => false

private theorem carriesBody_row {env : ByteArray} {row}
    (body : bodyClaims false (env.extract 141 env.size) = some #[row])
    (ok : carriesBody cs env = true) : carriesRow cs (row.toList.map baseToFp) = true := by
  unfold carriesBody at ok
  rw [body] at ok
  exact ok

private theorem address_eq {x y : ByteArray}
    (hwords : List.ofFn (packDigest (Address.b2m16 x)) =
      List.ofFn (packDigest (Address.b2m16 y))) : Address.b2m16 x = Address.b2m16 y :=
  packDigest_inj (Address.b2m16Pure_size _) (Address.b2m16Pure_size _)
    (List.ofFn_injective hwords)

variable {zk : Bool} {vmKey selfKey zkKey childEnv rootEnv statement : ByteArray} {vmIdx aggrIdx : Nat}

/-- Shape 0. The child's statement and the wrapper's statement may have unrelated bytes.
The actual successful v7 wrap forces the complete output commitment to agree. -/
theorem leafWrap {claim : Ix.Claim}
    (childOk : v7Backend.verifyV7Envelope false vmKey
      (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) childEnv = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else selfKey)
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes
        (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = .ok ())
    (wire : carriesBody cs childEnv = true)
    (ob : ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx
        (packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx)))
        (packDigest (Address.b2m16 statement))) h r h' cs) :
    Address.b2m16 (Ix.Claim.ser claim) = Address.b2m16 statement ∧
      ∃ l p, bodyClaims false (childEnv.extract 141 childEnv.size) = some #[l] ∧
        bodyClaims zk (rootEnv.extract 141 rootEnv.size) = some #[p] ∧
        l.size = 18 ∧ p.size = 34 ∧
        (l.toList.map baseToFp).drop 2 = (p.toList.map baseToFp).drop 18 := by
  obtain ⟨l, hl, el, _⟩ := leaf childOk
  obtain ⟨p, hp, ep, _⟩ := root rootOk
  have small : (l.toList.map baseToFp).length < _root_.MultiStark.modulus := by
    rw [el]
    simp only [claimFp, List.length_cons, List.length_ofFn]
    decide
  obtain ⟨_, shape, _⟩ := wrapOfLength small (carriesBody_row hl wire) ob
  rcases shape with ⟨_, same⟩ | ⟨bad, _⟩
  · refine ⟨address_eq ?_, l, p, hl, hp, ?_, ?_, ?_⟩
    · exact List.cons.inj (List.cons.inj (el.symm.trans same)).2 |>.2
    · simpa [claimFp] using congrArg List.length el
    · simpa [aggrClaimFp] using congrArg List.length ep
    · rw [same, ep, (aggrClaimFp_layout _ _ _).2.2]
      rfl
  · exact (zero_ne_one bad).elim

/-- Observing a successful shape-1 wrap of a verified child already identifies
both digests. No parent acceptance is needed to transport this row. -/
theorem recursiveObservation {childAllowed childStatement : ByteArray}
    (childOk : v7Backend.verifyV7Envelope false selfKey
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes childAllowed aggrIdx childStatement)
      childEnv = .ok ())
    (wire : carriesBody cs childEnv = true)
    (ob : ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs 1 vmAddr selfAddr vmIdx aggrIdx
        (packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx)))
        (packDigest (Address.b2m16 statement))) h r h' cs) :
    Address.b2m16 childAllowed = Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) ∧
    Address.b2m16 childStatement = Address.b2m16 statement ∧
      ∃ c, bodyClaims false (childEnv.extract 141 childEnv.size) = some #[c] ∧
        c.size = 34 ∧ c.toList.map baseToFp =
          aggrClaimFp aggrIdx
            (packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx)))
            (packDigest (Address.b2m16 statement)) := by
  obtain ⟨c, hc, ec, _⟩ := root childOk
  have small : (c.toList.map baseToFp).length < _root_.MultiStark.modulus := by
    rw [ec, (aggrClaimFp_layout _ _ _).1]
    decide
  obtain ⟨_, shape, _⟩ := wrapOfLength small (carriesBody_row hc wire) ob
  rcases shape with ⟨bad, _⟩ | ⟨_, same⟩
  · exact (one_ne_zero bad).elim
  · have eq := ec.symm.trans same
    refine ⟨address_eq ?_, address_eq ?_, c, hc, ?_, same⟩
    · exact (aggrClaimFp_layout aggrIdx _ _).2.1.symm.trans
        ((congrArg (fun ws => (ws.drop 2).take 16) eq).trans (aggrClaimFp_layout aggrIdx _ _).2.1)
    · exact (aggrClaimFp_layout aggrIdx _ _).2.2.symm.trans
        ((congrArg (fun ws => ws.drop 18) eq).trans (aggrClaimFp_layout aggrIdx _ _).2.2)
    · simpa [aggrClaimFp] using congrArg List.length ec

/-- Shape 1. An observed accepted wrap binds both full digests, even though the
child's expected allowed blob and statement were supplied independently. -/
theorem recursiveWrap {childAllowed childStatement : ByteArray}
    (childOk : v7Backend.verifyV7Envelope false selfKey
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes childAllowed aggrIdx childStatement)
      childEnv = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else selfKey)
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes
        (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = .ok ())
    (wire : carriesBody cs childEnv = true)
    (ob : ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs 1 vmAddr selfAddr vmIdx aggrIdx
        (packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx)))
        (packDigest (Address.b2m16 statement))) h r h' cs) :
    Address.b2m16 childAllowed = Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) ∧
    Address.b2m16 childStatement = Address.b2m16 statement ∧
      ∃ c p, bodyClaims false (childEnv.extract 141 childEnv.size) = some #[c] ∧
        bodyClaims zk (rootEnv.extract 141 rootEnv.size) = some #[p] ∧
        c.size = 34 ∧ p.size = 34 ∧ c.toList.map baseToFp = p.toList.map baseToFp := by
  obtain ⟨identity, digest, c, hc, size, row⟩ := recursiveObservation childOk wire ob
  obtain ⟨p, hp, ep, _⟩ := root rootOk
  refine ⟨identity, digest, c, p, hc, hp, size, ?_, row.trans ep.symm⟩
  simpa [aggrClaimFp] using congrArg List.length ep

end Ix.Cert.Aggr.V7Child
