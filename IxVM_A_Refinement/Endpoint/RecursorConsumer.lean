import Ix.Cert.IxVMBridge.EndToEnd
import IxVM_A_Refinement.Endpoint.ConsistencyCorollary
import IxCK.Kernel.Audit.Axioms

/-! # Recursor fidelity for the two-run STARK consumer

`ixvm_two_run_soundness_end_to_end` bounds the event that both proofs are
accepted and `Consumer2` fails. The same observed runs in `Consumer2`
determine the recursors of the claimed environment.
-/

namespace Ix.Cert.IxVMBridge

open Aiur.Generic.SourceSemantics (ObsFn)
open IxVM.Refinement (digestValue verifyClaim View packDigest)
open IxVM.Refinement.Endpoint
open IxVM.Consistency

theorem Consumer2.recursorFidelity {dA dB : Digest8} (h : Consumer2 dA dB) :
    ∃ valueB heapB callsB valueA heapA callsA,
      ObsFn IxVM_A.source.world verifyClaim [digestValue dB] [] valueB heapB callsB ∧
      ObsFn IxVM_A.source.world verifyClaim [digestValue dA] [] valueA heapA callsA ∧
      ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
        packDigest (Address.blake3Pure bytesB) = dB →
        ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
          packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
          ∀ ctx, cA.context? = some ctx → ctx.binding = a →
            ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
              GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                ComposedWith.{0} (fun t R envT =>
                  RecursorFidelity.{0} callsA callsB t R envT seeds) callsB a := by
  obtain ⟨vb, hb, cb, runB, va, ha, ca, runA, composed⟩ := h
  refine ⟨vb, hb, cb, va, ha, ca, runB, runA, ?_⟩
  intro bytesB spec a deB dgB bytesA cA deA dgA scope ctx hctx bind V seeds hs hashed
  rcases composed.selfHashed deB dgB deA dgA scope hctx bind hs hashed with
    collision | ⟨tb, t, R, envT, image, admitted, bound, loaded, shape, consistent⟩
  · exact .inl collision
  exact .inr ⟨tb, t, R, envT, image, admitted, bound, loaded, shape,
    recursorFidelity_of_consistent (roles_nodup_of_admitBinding admitted) loaded shape consistent⟩

end Ix.Cert.IxVMBridge

#guard_kernel_axioms Ix.Cert.IxVMBridge.Consumer2.recursorFidelity [propext, Classical.choice, Quot.sound]
