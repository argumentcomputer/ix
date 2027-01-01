import Ix.Cert.Whir.SingleDigestWhirProgram

/-! # Deterministic single-digest records for executed WHIR steps

Concatenate the records on the path selected by each preceding result.
An agreeing table replays that same path. Each entry contains one digest.
These statements apply to each table separately, without a distribution
or a claim about the probability of a verifier error.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

open private extJob run_ext bound_ext word_bound flushJob run_flush
  from Ix.Cert.Whir.SingleDigestChallenger

def hashProgram (d : Blake2bDomain) (msg : ByteArray) :
    Program 1 (fun G => (whir G).hashBytes d msg) :=
  ⟨.queryBind (query d msg) .pure, fun _ => OracleComp.queryBound_pure _ _, fun _ => rfl⟩

theorem hash (H : Oracle) (d : Blake2bDomain) (msg : ByteArray) :
    Recorded H 1 (fun G => (whir G).hashBytes d msg) :=
  (hashProgram d msg).recorded H

def taggedProgram (t : V7Challenger) (d : Blake2bDomain) (msg : ByteArray) :
    Program 1 (fun G => observeTaggedWith (whir G) t d msg) :=
  (hashProgram d msg).map t.observeDigest64

theorem tagged (H : Oracle) (t : V7Challenger) (d : Blake2bDomain) (msg : ByteArray) :
    Recorded H 1 (fun G => observeTaggedWith (whir G) t d msg) :=
  (taggedProgram t d msg).recorded H

private def takeDraw (p : V7Challenger × Option GoldilocksExt5) :
    Option (V7Challenger × GoldilocksExt5) :=
  match p with
  | (u, some x) => some (u, x)
  | (_, none) => none

private theorem run_draw (t : V7Challenger) (G : Oracle) :
    ((extJob t).bind fun p => OracleComp.pure (takeDraw p)).run G =
      sampleChallengeExt5With (whir G) t := by
  rw [OracleComp.run_bind, run_ext, OracleComp.run_pure, sampleChallengeExt5With, sampleFuel]
  generalize chSampleExt5AuxWith (whir G) 64 t = p
  rcases p with ⟨u, _ | x⟩ <;> rfl

def drawProgram (t : V7Challenger) :
    Program extBudget (fun G => sampleChallengeExt5With (whir G) t) :=
  ⟨(extJob t).bind fun p => OracleComp.pure (takeDraw p),
   (bound_ext t).bind (m := 0) (fun _ => OracleComp.queryBound_pure _ _), run_draw t⟩

theorem draw (H : Oracle) (t : V7Challenger) :
    Recorded H extBudget (fun G => sampleChallengeExt5With (whir G) t) :=
  (drawProgram t).recorded H

def flushProgram (t : V7Challenger) :
    Program 1 (fun G => chFlushWith (whir G) t) := by
  apply Program.fromJob (flushJob t) (run_flush t)
  unfold flushJob
  split
  · exact OracleComp.queryBound_pure _ _
  · exact fun _ => OracleComp.queryBound_pure _ _

theorem flush (H : Oracle) (t : V7Challenger) :
    Recorded H 1 (fun G => chFlushWith (whir G) t) :=
  (flushProgram t).recorded H

def powProgram (c : TwoCursor) (t : V7Challenger) (bits : Nat) :
    Program 2 (fun G => checkRoundPowWith (whir G) c t bits) := by
  have aux (x : Goldilocks) :
      Program (1 + 1) (fun G => powDigestWith (whir G) t x) := by
    unfold powDigestWith
    let msg := fun u : V7Challenger => pushDigest64 (pushU64LE ByteArray.empty x.val) u.state
    exact Program.step (g := fun G (u : V7Challenger) =>
      (u, (whir G).hashBytes .whirPow (msg u))) (flushProgram t)
      (fun u => (hashProgram .whirPow (msg u)).map fun d => (u, d))
  unfold checkRoundPowWith
  by_cases zero : bits == 0
  · simp only [zero, ↓reduceIte]
    exact Program.const _ _
  · simp only [zero]
    apply Program.read
    rintro ⟨c', x⟩
    exact (aux x).map fun p =>
      if !(checkPowDigest bits p.2) then none else some (c', p.1.observeDigest64 p.2)

theorem pow (H : Oracle) (c : TwoCursor) (t : V7Challenger) (bits : Nat) :
    Recorded H 2 (fun G => checkRoundPowWith (whir G) c t bits) :=
  (powProgram c t bits).recorded H

def openingCost (height count : Nat) : Nat := 2 * (count * (3 * height + 1))

private def pathsProgram (domain : Blake2bDomain) (root : Digest64)
    (height : Nat) (indices : Array Nat) (rows : Array (Array (Array ByteArray)))
    (proof : PrunedPaths Digest64) :
    Program (openingCost height indices.size) (fun G =>
      (prunedMmcs (whirMerkleHasherWith (whir G) domain)).verifyMultiBatch root
        #[{ width := 1, logHeight := height }] indices rows proof) := by
  let dims : Array Dimensions := #[{ width := 1, logHeight := height }]
  let encode := fun row : Array ByteArray => row.getD 0 ByteArray.empty
  have r := Program.fromJob _ (run_pruned domain .whirNode encode root dims indices rows proof)
    (bound_pruned _ _ _ _ _ _ _ _)
  have same : budget dims indices = openingCost height indices.size := by
    simp [budget, dims, Merkle.maxLogHeight, openingCost]
  rw [same] at r
  exact r

/-- Replay the executed two-cursor parser, including duplicate indices,
payloads, optional leaf salts and the actual missing siblings. -/
def openingProgram (c : TwoCursor) (root : Digest64) (height : Nat) (qs : Array Nat)
    (payloadBytes saltBytes : Nat) (domain : Blake2bDomain) :
    Program (openingCost height qs.size) (fun G =>
      readAndVerifyPrunedOpeningWith (whir G) c root height qs payloadBytes saltBytes domain) := by
  unfold readAndVerifyPrunedOpeningWith
  by_cases empty : qs.isEmpty
  · simp only [empty, ↓reduceIte]
    exact Program.const _ _
  simp only [empty]
  by_cases out : (!qs.all (· < 2 ^ height)) = true
  · simp only [out, ↓reduceIte]
    exact Program.const _ _
  simp only [out]
  apply Program.read
  rintro ⟨cur, leaves, payloads⟩
  apply Program.read
  rintro ⟨cur', siblings⟩
  apply Program.read
  rintro ⟨rows, result⟩
  exact (pathsProgram domain root height qs rows ⟨siblings⟩).map fun b =>
    if b then some (cur', result) else none

theorem opening (H : Oracle) (c : TwoCursor) (root : Digest64) (height : Nat) (qs : Array Nat)
    (payloadBytes saltBytes : Nat) (domain : Blake2bDomain) :
    Recorded H (openingCost height qs.size) (fun G =>
      readAndVerifyPrunedOpeningWith (whir G) c root height qs payloadBytes saltBytes domain) :=
  (openingProgram c root height qs payloadBytes saltBytes domain).recorded H

def taggedDrawProgram (t : V7Challenger) (d : Blake2bDomain) (msg : ByteArray) :
    Program (1 + extBudget) (fun G => sampleChallengeExt5With (whir G)
      (observeTaggedWith (whir G) t d msg)) :=
  Program.step (g := fun G t' => sampleChallengeExt5With (whir G) t')
    (taggedProgram t d msg) drawProgram

theorem tagged_draw (H : Oracle) (t : V7Challenger) (d : Blake2bDomain) (msg : ByteArray) :
    Recorded H (1 + extBudget) (fun G => sampleChallengeExt5With (whir G)
      (observeTaggedWith (whir G) t d msg)) :=
  (taggedDrawProgram t d msg).recorded H

def oodCost (count : Nat) := count * extBudget + count * 1

def oodProgram (c : TwoCursor) (t : V7Challenger) (count : Nat) :
    Program (oodCost count) (fun G => readOodSamplesWith (whir G) c t count) := by
  unfold oodCost readOodSamplesWith
  apply Program.bind
  · apply Program.rounds
    rintro _ _ ⟨u, points⟩
    apply Program.bind (m := 0) (drawProgram u)
    intro _
    exact Program.const _ _
  · rintro ⟨v, points⟩
    apply Program.bind (n := count * 1) (m := 0)
    · apply Program.rounds
      rintro i _ ⟨cur, u, out⟩
      apply Program.read
      rintro ⟨cur', val⟩
      exact (taggedProgram u .whirOod (GoldilocksExt5.pushBytes ByteArray.empty val)).map fun w =>
        some (ForInStep.yield (cur', w, out.push (points[i]!, val)))
    · intro _
      exact Program.const _ _

theorem ood (H : Oracle) (c : TwoCursor) (t : V7Challenger) (count : Nat) :
    Recorded H (oodCost count) (fun G => readOodSamplesWith (whir G) c t count) :=
  (oodProgram c t count).recorded H

def sumcheckProgram (c : TwoCursor) (t : V7Challenger) (cl : GoldilocksExt5)
    (count : Nat) :
    Program (count * (1 + extBudget))
      (fun G => runSumcheckRoundsWith (whir G) c t cl count) := by
  unfold runSumcheckRoundsWith
  apply Program.bind (n := count * (1 + extBudget)) (m := 0)
  · apply Program.rounds
    rintro _ _ ⟨cur, ch, claim, alphas⟩
    apply Program.read
    rintro ⟨c₁, v₀⟩
    apply Program.read
    rintro ⟨c₂, v₂⟩
    by_cases bad : (!sumcheckCheckDeg2 claim v₀ (sumcheckRecoverC1 claim v₀ v₂) v₂) = true
    · simp only [bad, ↓reduceIte]
      exact Program.const _ _
    simp only [bad]
    apply Program.bind (m := 0) (taggedDrawProgram ch .whirSumcheck (encodeSumcheckRound v₀ v₂))
    intro _
    exact Program.const _ _
  · intro _
    exact Program.const _ _

theorem sumcheck (H : Oracle) (c : TwoCursor) (t : V7Challenger) (cl : GoldilocksExt5)
    (count : Nat) :
    Recorded H (count * (1 + extBudget))
      (fun G => runSumcheckRoundsWith (whir G) c t cl count) :=
  (sumcheckProgram c t cl count).recorded H

private def words (mask : UInt64) : List Nat → V7Challenger × Array Nat →
    Job (V7Challenger × Array Nat)
  | [], s => .pure s
  | _ :: rest, s => (wordJob s.1).bind fun p => words mask rest (p.1, s.2.push (p.2 &&& mask).toNat)

private theorem run_words (mask : UInt64) (is : List Nat) (s : V7Challenger × Array Nat)
    (H : Oracle) :
    (words mask is s).run H = is.foldl (fun u _ =>
      let p := chSampleU64With (whir H) u.1
      (p.1, u.2.push (p.2 &&& mask).toNat)) s := by
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih => rw [words, OracleComp.run_bind, run_word, List.foldl_cons, ih]

private theorem bound_words (mask : UInt64) (is : List Nat) (s : V7Challenger × Array Nat) :
    (words mask is s).QueryBound (wordBudget s.1 is.length) := by
  induction is generalizing s with
  | nil => exact OracleComp.queryBound_pure _ _
  | cons i rest ih =>
    rw [words, List.length_cons]
    apply word_bound
    intro p
    exact ih _

def indexCost (count : Nat) := (count + 7) / 8 + 1

/-- Query indices use whole words from the counter cache, with at most
one pending absorb and one fresh squeeze per group of eight indices. -/
def indicesProgram (t : V7Challenger) (height count : Nat) :
    Program (indexCost count) (fun G => sampleQueryIndicesWith (whir G) t height count) := by
  unfold sampleQueryIndicesWith
  by_cases bad : height ≥ 64
  · simp only [bad, ↓reduceIte]
    exact Program.const _ _
  simp only [bad, ↓reduceIte]
  let mask : UInt64 := if height == 0 then 0 else (1 <<< height.toUInt64) - 1
  let s : V7Challenger × Array Nat := (t, Array.mkEmpty count)
  have bound := bound_words mask (List.range count) s
  have cap : wordBudget s.1 (List.range count).length ≤ indexCost count := by
    unfold wordBudget indexCost
    rw [List.length_range]
    split <;> omega
  have recd := Program.fromJob _ (run_words mask (List.range count) s) (bound.mono cap)
  let step := fun G (_ : Nat) (u : V7Challenger × Array Nat) =>
    let p := chSampleU64With (whir G) u.1
    (p.1, u.2.push (p.2 &&& mask).toNat)
  change Program _ (fun G => some ((forIn (m := Id) [0:count] s
    (fun i u => pure (ForInStep.yield (step G i u)))).run))
  simp only [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl]
  exact recd.map some

theorem indices (H : Oracle) (t : V7Challenger) (height count : Nat) :
    Recorded H (indexCost count) (fun G => sampleQueryIndicesWith (whir G) t height count) :=
  (indicesProgram t height count).recorded H

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms opening

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pow

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.ood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ood

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumcheck

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indices

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
