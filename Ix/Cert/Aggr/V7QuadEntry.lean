import Ix.Cert.Aggr.V7Quad
import Ix.Cert.Aggr.V7ChildChain

/-! Connect a verified quad output to the observed public entry and all four
child checks. The verifier does not extract the observed execution. -/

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

def quadArgs (k : WrapKeys) (vmAddr selfAddr : Val) (statement : ByteArray) : List Val :=
  [vmAddr, selfAddr, natV k.vmIdx.val, natV k.aggrIdx.val,
    digestValue (packDigest (Address.b2m16 k.allowed)), digestValue (packDigest (Address.b2m16 statement))]

def matchesQuad (k : WrapKeys) (structural : Bool) (statement : ByteArray) (c : Call F) : Bool :=
  c.name == quadName structural &&
    match c.args with
    | vmAddr :: selfAddr :: _ =>
      c.args == quadArgs k vmAddr selfAddr statement &&
      pointsToKey c.heap vmAddr k.vmKey && pointsToKey c.heap selfAddr k.selfKey
    | _ => false

private theorem match_ok {k : WrapKeys} {mode : Bool} {statement : ByteArray} {c : Call F}
    (matchCall : matchesQuad k mode statement c = true) :
    ∃ vmAddr selfAddr, c.name = quadName mode ∧ c.args = quadArgs k vmAddr selfAddr statement ∧
      loadValue c.heap vmAddr = .ok (keyCell k.vmKey) ∧
      loadValue c.heap selfAddr = .ok (keyCell k.selfKey) := by
  simp only [matchesQuad, Bool.and_eq_true, beq_iff_eq] at matchCall
  obtain ⟨name, ok⟩ := matchCall
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨_, _, name, ok.1.1, pointsToKey_ok ok.1.2, pointsToKey_ok ok.2⟩
  · contradiction

/-- In a matching observed execution of the public entry, all four slots
supply singleton, full-width public rows. The output digest argument used
by this call is exactly the one in the independently verified envelope.
This does not infer the execution or the set semantics from root acceptance. -/
theorem verifiedQuad {s : Checked} {k : WrapKeys} {zk structural : Bool}
    {zkKey statement env : ByteArray} {h : Heap F} {calls : Calls}
    (checked : checkFns s.src Quad.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (controller : calls.any (matchesQuad k structural statement) = true)
    (canon : canonicalDecoders calls = true)
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val statement) env = .ok ()) :
    ∃ row mid vmAddr selfAddr,
      bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp = aggrClaimFp k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) ∧
      loadValue mid vmAddr = .ok (keyCell k.vmKey) ∧
      loadValue mid selfAddr = .ok (keyCell k.selfKey) ∧
      FourSlots s vmAddr selfAddr k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) mid := by
  obtain ⟨row, body, words, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.root rootOk
  obtain ⟨c, mem, selected⟩ := List.any_eq_true.mp controller
  obtain ⟨v, a, name, args, hv, ha⟩ := match_ok selected
  obtain ⟨_, _, _, ob, sub⟩ := entry.call_observed mem
  rw [name, args] at ob
  exact ⟨row, c.heap, v, a, body, words, hv, ha, (quadSlots checked canon sub ob).2⟩

end Ix.Cert.Aggr.V7Child
