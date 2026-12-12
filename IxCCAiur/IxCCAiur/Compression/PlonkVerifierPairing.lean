import IxCCAiur.Compression.PlonkVerifier
import IxCCAiur.Compression.KzgPairingSpec

/-!
# The verifier's pairing check in the tower field

`pairingProductIsOne` accepts only when the Miller-loop value `f` is a canonical `𝔽_p¹²` element
with `fp12Pow … f ((p^12 − 1)/r) = 1`. Through the ring model `fp12ToZMod` of
`KzgPairingSpec` this is the field equation `f^((p^12 − 1)/r) = 1` in
`𝔽_p[u]/(u² + 1)[v]/(v³ − (9 + u))[w]/(w² − v)`, i.e. the reduced pairing product is `1`.
-/

namespace IxCCAiur.Compression.PlonkVerifier

open KzgWire (G1Point)
open PairingPure (G2Point millerLoop2 bn254PairingParams bn254AteLoopDigits)
open KzgPairingSpec (fp12ToZMod fp12Pow_hom fp12ToZMod_one)

theorem finalExpExponent_lt : finalExpExponent < 2 ^ finalExpBits := by
  unfold finalExpExponent finalExpBits
  decide +kernel

theorem pairingProductIsOne_sound {P0 P1 : G1Point} {Q0 Q1 : G2Point}
    (h : pairingProductIsOne P0 Q0 P1 Q1 = true) :
    fp12ToZMod PlonkTranscript.bn254P 9
        (millerLoop2 bn254PairingParams bn254AteLoopDigits P0 Q0 P1 Q1) ^ finalExpExponent = 1 := by
  simp only [pairingProductIsOne, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← fp12Pow_hom (by decide) 9 finalExpBits finalExpExponent_lt h.1, h.2, fp12ToZMod_one]

/-- On acceptance, the pairing equation of `VerifierEquations` holds in the tower field. -/
theorem verifyCore_pairing {vk : Vk} {trusted : Vector UInt8 32} {pub : List Fr} {pf : Pf}
    {checkLin : Bool} (h : verifyCore vk trusted pub pf checkLin = true) :
    ∃ linCom folded : Pt,
      ptWire linCom = msm (linTermsC vk pub pf) ∧
      ptWire folded = msm (foldTermsC vk pub pf linCom) ∧
      let u := randomC vk pub pf linCom folded
      let fe := foldEval (PlonkTranscript.kzgClaimed (transcript vk pub pf) (linC vk pub pf))
        (gammaKzgC vk pub pf linCom)
      fp12ToZMod PlonkTranscript.bn254P 9
          (millerLoop2 bn254PairingParams bn254AteLoopDigits
            (msm (lhsTerms vk pf folded fe u (zetaC vk pub pf))) vk.g2
            (KzgWire.g1Neg KzgWire.bn254CurveParams (msm (rhsTerms pf u))) vk.tauG2) ^
        finalExpExponent = 1 := by
  obtain ⟨linCom, folded, h1, h2, -, h4⟩ := (verifyCore_sound h).accept
  exact ⟨linCom, folded, h1, h2, pairingProductIsOne_sound h4⟩

end IxCCAiur.Compression.PlonkVerifier
