import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.ProgramBridge.Tiling2Run.Request

namespace Ix.Cert.ProgramBridge

open Aiur.Tiling
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact

/-- The template accepted by pin-time replay has the bus codes and root keys needed by
`tiling2EncodeClaims_eq_requestClaimRows` for the authenticated program entry. -/
theorem claimSpecMatches_of_checkRequestTemplate (S : Periodic.Sharded Fp) (idOf : String → Nat)
    (entry : String) (payload : Nat) (spec : Tiling2ClaimSpec)
    (h : Tiling2Layout.checkRequestTemplate S (idOf entry) payload spec.shardWidth
      spec.requestTemplate = true) : Tiling2ClaimSpecMatches S idOf entry payload spec := by
  unfold Tiling2Layout.checkRequestTemplate at h
  obtain ⟨hs, hr⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hw, hm⟩ := of_decide_eq_true hs
  refine ⟨hw, hm, ?_, ?_⟩
  · intro one
    cases hb : S.buses.lookup ((Bridge.CALL : Fp), (idOf entry : Fp)) with
    | none => simp [one, hb] at hr
    | some pair =>
      obtain ⟨code, lane⟩ := pair
      exact ⟨code, lane, rfl, by simpa [one, hb] using hr⟩
  · intro many c hc
    simp only [many, ↓reduceIte, decide_eq_true_eq] at hr
    exact hr ⟨c,hc⟩

end Ix.Cert.ProgramBridge
