import Ix.Cert.Whir.SingleDigestWhirLayers

/-! # Records for the production transparent and hiding outer AIR

The full result is replayed, including the opening root and, in the
hiding case, every field of the extra mask constructed from the GKR and
sumcheck results. These bounds follow the configured layer schedule.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

open Cryptix.CertiWHIR.Hop4Air

private def firstProgram (p : WhirParams) (pub : ByteArray) (root : Digest64) :
    Program (2 + extBudget) (fun G => sampleChallengeExt5With (whir G)
      ((initAirChallengerWith (whir G) p pub).observeDigest64 root)) :=
  ((seededProgram (p.encodeSeedHeader ++ pub)).map fun t => t.observeDigest64 root).draw

/-- Include the final observed slice even though the verifier discards
its challenger state before returning. -/
private def terminalSliceProgram (t : V7Challenger) (xs : Array GoldilocksExt5)
    {α : Type} (v : α) :
    Program 1 (fun _ => v) :=
  (taggedProgram t .whirSumcheck
    (xs.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)).map fun _ => v

private def shifts (next : Nat) :=
  polyCost + (extBudget + (extBudget + (extBudget + (extBudget + (extBudget + (extBudget + next))))))

def airCost (p : WhirParams) : Nat :=
  let n := p.logNumRows
  let hi := n - 2
  let tail := hi * polyCost + shifts (n * polyCost + 1)
  let draws := hi * extBudget + (extBudget + (extBudget + (extBudget + tail)))
  (2 + extBudget) + (extBudget + (layersCost (n + 2) + draws))

def airProgram (phase : Array PhaseEntry) (p : WhirParams)
    (pub : ByteArray) (entries : Array SignedPubEntry) (data : ByteArray) :
    Program (airCost p) (fun G =>
      verifyWhirVerAirSectionTransparentWith (whir G) phase p pub entries data) := by
  unfold verifyWhirVerAirSectionTransparentWith verifyAirSectionTransparentWithSpec airCost
  apply Program.guard
  apply Program.read
  rintro ⟨mode, c₀⟩
  apply Program.guard
  apply Program.read
  rintro ⟨c₁, root⟩
  apply Program.bind (firstProgram p pub root)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.read
  intro ratio
  apply Program.bind (layersProgram _ _ _ _)
  intro result
  apply Program.guard
  apply Program.bind
  · apply Program.rounds
    intro _ _ _
    apply Program.bind (m := 0) (drawProgram _)
    intro _
    exact Program.const _ _
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind
  · apply Program.rounds
    intro _ _ _
    apply Program.bind (m := 0) (polyProgram _ _ _ _)
    intro _
    exact Program.const _ _
  intro _
  apply Program.read
  intro bank
  apply Program.read
  intro row
  apply Program.read
  intro shifted
  apply Program.read
  intro tau
  apply Program.read
  intro lookup
  apply Program.read
  intro leaves
  apply Program.guard
  unfold shifts
  apply Program.bind (sliceDrawProgram _ _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (n := p.logNumRows * polyCost) (m := 1)
  · apply Program.rounds
    intro _ _ _
    apply Program.bind (m := 0) (polyProgram _ _ _ _)
    intro _
    exact Program.const _ _
  rintro ⟨tEnd, _, _, _⟩
  apply Program.read
  rintro ⟨_, targets⟩
  dsimp only
  exact terminalSliceProgram tEnd targets _

theorem air (H : Oracle) (phase : Array PhaseEntry) (p : WhirParams)
    (pub : ByteArray) (entries : Array SignedPubEntry) (data : ByteArray) :
    Recorded H (airCost p) (fun G =>
      verifyWhirVerAirSectionTransparentWith (whir G) phase p pub entries data) :=
  (airProgram phase p pub entries data).recorded H

def airZkCost (p : WhirParams) : Nat :=
  let n := p.logNumRows
  let hi := n - 2
  let shifted := (1 + n * polyCost) + (polyCost + (polyCost + 1))
  let tail := (1 + hi * polyCost) + (polyCost + shifts shifted)
  let draws := hi * extBudget + (extBudget + (extBudget + (extBudget + tail)))
  (2 + extBudget) + (extBudget + (layersZkCost (n + 2) + draws))

def airZkProgram (phase : Array PhaseEntry) (p : WhirParams)
    (layout : Hop4ZkMaskLayout) (pub : ByteArray) (entries : Array SignedPubEntry)
    (data : ByteArray) :
    Program (airZkCost p) (fun G =>
      verifyWhirVerAirSectionZkWith (whir G) phase p layout pub entries data) := by
  unfold verifyWhirVerAirSectionZkWith verifyAirSectionZkWithSpec airZkCost
  apply Program.guard
  apply Program.read
  rintro ⟨mode, c₀⟩
  apply Program.guard
  apply Program.read
  rintro ⟨c₁, root⟩
  apply Program.bind (firstProgram p pub root)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.read
  intro ratio
  apply Program.bind (layersZkProgram _ _ _ _ _)
  intro result
  apply Program.guard
  apply Program.bind
  · apply Program.rounds
    intro _ _ _
    apply Program.bind (m := 0) (drawProgram _)
    intro _
    exact Program.const _ _
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.read
  intro offsetAir
  apply Program.bind
  · apply Program.starting
    · apply Program.fst
      apply taggedProgram
    intro _ _
    apply Program.bind (m := 0) (polyProgram _ _ _ _)
    intro _
    exact Program.const _ _
  intro _
  apply Program.bind (polyProgram _ _ _ _)
  intro _
  apply Program.guard
  apply Program.read
  intro bank
  apply Program.read
  intro row
  apply Program.read
  intro shifted
  apply Program.read
  intro tau
  apply Program.read
  intro lookup
  apply Program.read
  intro leaves
  unfold shifts
  apply Program.bind (sliceDrawProgram _ _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.bind (drawProgram _)
  intro _
  apply Program.read
  intro offsetSh
  apply Program.bind
  · apply Program.starting
    · apply Program.fst
      apply taggedProgram
    intro _ _
    apply Program.bind (m := 0) (polyProgram _ _ _ _)
    intro _
    exact Program.const _ _
  intro _
  apply Program.bind (polyProgram _ _ _ _)
  intro _
  apply Program.guard
  apply Program.read
  intro targets
  apply Program.read
  intro weights
  apply Program.read
  intro raw
  apply Program.bind (sliceDrawProgram _ _)
  rintro ⟨tEnd, eta⟩
  apply Program.read
  rintro ⟨_, dots⟩
  dsimp only
  exact terminalSliceProgram tEnd dots _

theorem air_zk (H : Oracle) (phase : Array PhaseEntry) (p : WhirParams)
    (layout : Hop4ZkMaskLayout) (pub : ByteArray) (entries : Array SignedPubEntry)
    (data : ByteArray) :
    Recorded H (airZkCost p) (fun G =>
      verifyWhirVerAirSectionZkWith (whir G) phase p layout pub entries data) :=
  (airZkProgram phase p layout pub entries data).recorded H

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.air' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms air

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.air_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms air_zk

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
