import Ix.Cert.Aggr.V7PairDispatch
import Ix.Cert.Aggr.V7PairChildren

/-! All binary flat and structural joins at the public v7 aggregation entry.
A public entry observation, including its two ordered decoder rows, is
explicit. Verification of the root alone does not supply that witness. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue)

/-- The two actual slot reads agree with the respective verified children.
The observed shape byte is the host shape code for those exact kinds and
the public entry uses both full-width commitments of the verified
root row. The final context and tree checks consume the parser outputs. The mode of the join comes from the execution, independently
of whether the terminal envelope is transparent or hiding. -/
theorem verifiedPair {s : Checked} {k : WrapKeys} {left right : PairChild}
    {zk : Bool} {zkKey statement env : ByteArray} {h : Heap F} {calls : Calls}
    (dispatchChecked : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Pair.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : pairIdentity k calls = true)
    (wire : carriesPairBodies calls left.envelope right.envelope = true)
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val statement) env = .ok ()) :
    ∃ mode row mid vmAddr selfAddr,
      bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp = aggrClaimFp k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) ∧
      ShapeRead s (pairShape mode left.kind right.kind) mid ∧
      loadValue mid vmAddr = .ok (keyCell k.vmKey) ∧
      loadValue mid selfAddr = .ok (keyCell k.selfKey) ∧
      PairInputs s k mode vmAddr selfAddr mid h left right (packDigest (Address.b2m16 statement)) := by
  obtain ⟨row, body, words, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root rootOk
  obtain ⟨mode, lk, rk, v, a, mid, _, shape, hv, ha, sub, run⟩ :=
    pairDispatch dispatchChecked entry identity
  obtain ⟨rfl, rfl, inputs⟩ := pairInputs checked leftOk rightOk wire sub run
  exact ⟨mode, row, mid, v, a, body, words, shape, hv, ha, inputs⟩

end Ix.Cert.Aggr.V7Child
