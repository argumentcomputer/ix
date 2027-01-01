import Ix.Cert.Whir.SingleDigestWhirSteps

/-! # A finite record of the shared WHIR core at the executed schedule

The Merkle path budget uses the query count of the same round that drew
the indices. The terminal sumcheck follows the full loop. Both modes
share this code, with the original ZK mask and salt handling.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

private def queryCount (p : WhirParams) (i : Nat) : Nat := p.queries[i]?.getD 0

private theorem counts (p : WhirParams) (i : Nat) (hi : i < p.numRounds) :
    p.queries[i]? = some (queryCount p i) := by
  have bound : i < p.queries.length := hi
  simp only [queryCount, List.getElem?_eq_getElem bound, Option.getD_some]

def roundCost (p : WhirParams) (i : Nat) : Nat :=
  let count := queryCount p i
  let openRows := openingCost (p.roundLeaves i) count
  p.foldingFactor * (1 + extBudget) +
    (if i + 1 == p.numRounds then (1 + 2) + (indexCost count + openRows)
     else oodCost p.oodSamples + (2 + (indexCost count + (openRows + extBudget))))

def coreCost (p : WhirParams) : Nat :=
  ((List.range p.numRounds).map (roundCost p)).sum + p.logFinalPolyLen * (1 + extBudget)

private def indexBind {β : Type} {m : Nat} (t : V7Challenger) (height count : Nat)
    {g : Oracle → V7Challenger × Array Nat → Option β}
    (next : ∀ v, v.2.size = count → Program m (fun G => g G v)) :
    Program (indexCost count + m)
      (fun G => sampleQueryIndicesWith (whir G) t height count >>= g G) := by
  refine (indicesProgram t height count).bindChecked (fun v => v.2.size = count) ?_ next
  rintro G ⟨u, qs⟩ sample
  obtain ⟨_, size, _⟩ := sampleQueryIndicesWith_extract sample
  exact size

def coreProgram (p : WhirParams) (cur : TwoCursor) (ch : V7Challenger)
    (point : Array GoldilocksExt5) (claim : GoldilocksExt5) (root : Digest64)
    (gamma : GoldilocksExt5) (oods : Array (GoldilocksExt5 × GoldilocksExt5))
    (mix : GoldilocksExt5) (rho : Option GoldilocksExt5) :
    Program (coreCost p) (fun G => verifyWhirCoreWith (whir G) p cur ch point claim
      root gamma oods mix rho) := by
  unfold verifyWhirCoreWith coreCost
  apply Program.map (g := Option.isSome)
  apply Program.bind
  · simp only [range_zero_forIn_eq_list]
    apply Program.loop
    rintro i mem ⟨c, t, cl, rt, folds, glued, residual⟩
    apply Program.readEq (counts p i (List.mem_range.mp mem))
    unfold roundCost
    apply Program.bind (sumcheckProgram c t cl p.foldingFactor)
    rintro ⟨c₁, t₁, cl₁, alphas⟩
    by_cases last : (i + 1 == p.numRounds) = true
    · simp only [last, ↓reduceIte]
      apply Program.read
      rintro ⟨c', vals, bytes⟩
      have power := Program.step (g := fun G v => checkRoundPowWith (whir G) c' v p.queryPowBits)
        (taggedProgram t₁ .whirSumcheck bytes) (fun t => powProgram c' t _)
      apply Program.bind power
      rintro ⟨c₄, t₄⟩
      apply indexBind t₄ (p.roundLeaves i) (queryCount p i)
      rintro ⟨t₅, qs⟩ size
      dsimp only at size
      apply Program.bind (n := openingCost _ _) (m := 0)
      · rw [← size]
        apply openingProgram
      · intro _
        exact Program.const _ _
    · simp only [last]
      apply Program.read
      rintro ⟨c₂, newRoot⟩
      apply Program.bind (oodProgram c₂ (t₁.observeDigest64 newRoot) p.oodSamples)
      rintro ⟨c₃, t₃, nextOod⟩
      apply Program.bind (powProgram c₃ t₃ p.queryPowBits)
      rintro ⟨c₄, t₄⟩
      apply indexBind t₄ (p.roundLeaves i) (queryCount p i)
      rintro ⟨t₅, qs⟩ size
      dsimp only at size
      apply Program.bind
      · rw [← size]
        apply openingProgram
      · rintro ⟨c₅, payloads⟩
        apply Program.read
        intro folded
        apply Program.bind (m := 0) (drawProgram t₅)
        intro _
        exact Program.const _ _
  · rintro ⟨c, t, cl, rt, folds, glued, residual⟩
    apply Program.bind (m := 0) (sumcheckProgram c t cl p.logFinalPolyLen)
    intro _
    exact Program.const _ _

theorem core (H : Oracle) (p : WhirParams) (cur : TwoCursor) (ch : V7Challenger)
    (point : Array GoldilocksExt5) (claim : GoldilocksExt5) (root : Digest64)
    (gamma : GoldilocksExt5) (oods : Array (GoldilocksExt5 × GoldilocksExt5))
    (mix : GoldilocksExt5) (rho : Option GoldilocksExt5) :
    Recorded H (coreCost p) (fun G => verifyWhirCoreWith (whir G) p cur ch point claim
      root gamma oods mix rho) :=
  (coreProgram p cur ch point claim root gamma oods mix rho).recorded H

variable {H : Oracle} {n : Nat} {f : Oracle → V7Challenger}

def Program.draw (a : Program n f) :
    Program (n + extBudget) (fun G => sampleChallengeExt5With (whir G) (f G)) :=
  Program.step (g := fun G t => sampleChallengeExt5With (whir G) t) a drawProgram

def Program.tagged (a : Program n f) (d : Blake2bDomain) (payload : ByteArray) :
    Program (n + 1) (fun G => observeTaggedWith (whir G) (f G) d payload) :=
  Program.step (g := fun G t => observeTaggedWith (whir G) t d payload) a
    (fun t => taggedProgram t d payload)

theorem Recorded.draw (a : Recorded H n f) :
    Recorded H (n + extBudget) (fun G => sampleChallengeExt5With (whir G) (f G)) :=
  Recorded.step (g := fun G t => sampleChallengeExt5With (whir G) t) a (WHIR.draw H _)

theorem Recorded.tagged (a : Recorded H n f) (d : Blake2bDomain) (payload : ByteArray) :
    Recorded H (n + 1) (fun G => observeTaggedWith (whir G) (f G) d payload) :=
  Recorded.step (g := fun G t => observeTaggedWith (whir G) t d payload) a
    (WHIR.tagged H _ d payload)

def seedProgram (bytes : ByteArray) :
    Program 1 (fun G => chInitWith (whir G) bytes .whirAbsorb .whirSqueeze) :=
  (hashProgram .whirAbsorb (pushDigest64 (pushU64LE ByteArray.empty 0)
    V7Challenger.zeroDigest ++ bytes)).map fun d =>
      ({ absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze, state := d, round := 0,
         pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 } : V7Challenger)

theorem seed (H : Oracle) (bytes : ByteArray) :
    Recorded H 1 (fun G => chInitWith (whir G) bytes .whirAbsorb .whirSqueeze) :=
  (seedProgram bytes).recorded H

def seededProgram (bytes : ByteArray) :
    Program 2 (fun G => chInitWith (whir G)
      (pushDigest64 ByteArray.empty ((whir G).hashBytes .whirTranscriptInit bytes))
        .whirAbsorb .whirSqueeze) :=
  Program.step (g := fun G d => chInitWith (whir G) (pushDigest64 ByteArray.empty d)
    .whirAbsorb .whirSqueeze) (hashProgram .whirTranscriptInit bytes) (fun d => seedProgram (pushDigest64 ByteArray.empty d))

theorem seeded (H : Oracle) (bytes : ByteArray) :
    Recorded H 2 (fun G => chInitWith (whir G)
      (pushDigest64 ByteArray.empty ((whir G).hashBytes .whirTranscriptInit bytes))
        .whirAbsorb .whirSqueeze) :=
  (seededProgram bytes).recorded H

def startProgram (p : WhirParams) (point targets : Array GoldilocksExt5)
    (root : Digest64) :
    Program 2 (fun G => (initWhirChallengerMultiWith (whir G) p point targets).observeDigest64
      root) := by
  let bs := point.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) p.encodeSeedHeader
  exact (seededProgram (targets.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs)).map
    fun t => t.observeDigest64 root

theorem start (H : Oracle) (p : WhirParams) (point targets : Array GoldilocksExt5)
    (root : Digest64) :
    Recorded H 2 (fun G => (initWhirChallengerMultiWith (whir G) p point targets).observeDigest64
      root) :=
  (startProgram p point targets root).recorded H

def transparentCost (p : WhirParams) :=
  (2 + extBudget) + (oodCost p.oodSamples + (extBudget + coreCost p))

def transparentProgram (p : WhirParams) (point targets : Array GoldilocksExt5)
    (proof : ByteArray) :
    Program (transparentCost p)
      (fun G => verifyTransparentMultiWith (whir G) p point targets proof) := by
  unfold verifyTransparentMultiWith transparentCost
  apply Program.map (g := Option.isSome)
  by_cases bad : (p.mode != .transparent || !p.shapeValid ||
      point.size != p.logNumRows || targets.size != p.numCols) = true
  · simp only [bad, ↓reduceIte]
    exact Program.const _ _
  simp only [bad]
  apply Program.read
  rintro ⟨mode, c₀⟩
  by_cases wrong : (mode != .transparent) = true
  · simp only [wrong, ↓reduceIte]
    exact Program.const _ _
  simp only [wrong]
  apply Program.read
  rintro ⟨c₁, root⟩
  apply Program.bind (startProgram p point targets root).draw
  rintro ⟨t₂, gamma⟩
  apply Program.read
  intro target
  apply Program.bind (oodProgram c₁ t₂ p.oodSamples)
  rintro ⟨c₂, t₃, oods⟩
  apply Program.bind (drawProgram t₃)
  rintro ⟨t₄, mix⟩
  apply Program.read
  intro claim
  exact (coreProgram p c₂ t₄ point claim root gamma oods mix none).map fun passed =>
    if !passed then failure else some ()

theorem transparent (H : Oracle) (p : WhirParams) (point targets : Array GoldilocksExt5)
    (proof : ByteArray) :
    Recorded H (transparentCost p)
      (fun G => verifyTransparentMultiWith (whir G) p point targets proof) :=
  (transparentProgram p point targets proof).recorded H

def weightedCost (p : WhirParams) :=
  let q := p.zkExtParams
  (6 + extBudget) + (extBudget + (extBudget + (oodCost q.oodSamples +
    (extBudget + coreCost q))))

/-- The hiding verifier inlines its round loop. It observes the mask
target, coordinate, dot products and mask evaluation in the order used
by the production callback, with the accepted extra mask. -/
def weightedProgram (p : WhirParams) (point targets : Array GoldilocksExt5)
    (em : ExtraMaskOpening) (proof : ByteArray) :
    Program (weightedCost p) (fun G =>
      verifyWhirZkWithWeightWith (whir G) p point targets (some em) proof) := by
  unfold verifyWhirZkWithWeightWith weightedCost
  by_cases bad : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      point.size != p.logNumRows || targets.size != p.numCols) = true
  · simp only [bad, ↓reduceIte]
    exact Program.const _ _
  simp only [bad]
  apply Program.read
  rintro ⟨mode, c₀⟩
  by_cases wrong : (mode != .zk) = true
  · simp only [wrong, ↓reduceIte]
    exact Program.const _ _
  simp only [wrong]
  apply Program.read
  rintro ⟨c₁, root⟩
  apply Program.read
  rintro ⟨c₂, target⟩
  by_cases invalid : (em.rDots.size != p.numCols ||
      decide (em.msbWeights.size > 2 ^ p.logNumRows)) = true
  · simp only [invalid, ↓reduceIte]
    exact Program.const _ _
  simp only [invalid]
  apply Program.read
  intro coord
  have t₀ := startProgram p point targets root
  have t₁ := t₀.tagged .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty target)
  have t₂ := t₁.tagged .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
  have t₃ := t₂.tagged .whirSumcheck
    (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
  have t₄ := t₃.tagged .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
  apply Program.bind t₄.draw
  rintro ⟨t₅, rho⟩
  apply Program.bind (drawProgram t₅)
  rintro ⟨t₆, gamma⟩
  apply Program.bind (drawProgram t₆)
  rintro ⟨t₇, beta⟩
  apply Program.read
  intro targetClaim
  apply Program.read
  intro maskClaim
  apply Program.bind (oodProgram c₂ t₇ p.zkExtParams.oodSamples)
  rintro ⟨c₃, t₈, oods⟩
  apply Program.bind (drawProgram t₈)
  rintro ⟨t₉, mix⟩
  apply Program.read
  intro initial
  unfold coreCost
  apply Program.bind
  · simp only [range_zero_forIn_eq_list]
    apply Program.loop
    rintro i mem ⟨cl, c, t, rt, folds, glued, residual⟩
    apply Program.readEq (counts p.zkExtParams i (List.mem_range.mp mem))
    unfold roundCost
    apply Program.bind (sumcheckProgram c t cl p.zkExtParams.foldingFactor)
    rintro ⟨c₁, t₁, cl₁, alphas⟩
    by_cases last : (i + 1 == p.zkExtParams.numRounds) = true
    · simp only [last, ↓reduceIte]
      apply Program.read
      rintro ⟨c', vals, bytes⟩
      have power := Program.step
        (g := fun G v => checkRoundPowWith (whir G) c' v p.zkExtParams.queryPowBits)
        (taggedProgram t₁ .whirSumcheck bytes) (fun t => powProgram c' t _)
      apply Program.bind power
      rintro ⟨c₄, t₄⟩
      apply indexBind t₄ (p.zkExtParams.roundLeaves i) (queryCount p.zkExtParams i)
      rintro ⟨t₅, qs⟩ size
      dsimp only at size
      apply Program.bind (n := openingCost _ _) (m := 0)
      · rw [← size]
        apply openingProgram
      · intro _
        exact Program.const _ _
    · simp only [last]
      apply Program.read
      rintro ⟨c₂, newRoot⟩
      apply Program.bind (oodProgram c₂ (t₁.observeDigest64 newRoot) p.zkExtParams.oodSamples)
      rintro ⟨c₃, t₃, nextOod⟩
      apply Program.bind (powProgram c₃ t₃ p.zkExtParams.queryPowBits)
      rintro ⟨c₄, t₄⟩
      apply indexBind t₄ (p.zkExtParams.roundLeaves i) (queryCount p.zkExtParams i)
      rintro ⟨t₅, qs⟩ size
      dsimp only at size
      apply Program.bind
      · rw [← size]
        apply openingProgram
      · rintro ⟨c₅, payloads⟩
        apply Program.read
        intro folded
        apply Program.bind (m := 0) (drawProgram t₅)
        intro _
        exact Program.const _ _
  · rintro ⟨cl, c, t, rt, folds, glued, residual⟩
    apply Program.bind (m := 0) (sumcheckProgram c t cl p.zkExtParams.logFinalPolyLen)
    intro _
    exact Program.const _ _

theorem weighted (H : Oracle) (p : WhirParams) (point targets : Array GoldilocksExt5)
    (em : ExtraMaskOpening) (proof : ByteArray) :
    Recorded H (weightedCost p) (fun G =>
      verifyWhirZkWithWeightWith (whir G) p point targets (some em) proof) :=
  (weightedProgram p point targets em proof).recorded H

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms core

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
