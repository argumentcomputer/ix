import Ix.Cert.MultiStark.V7PureVerifierSound.KeyDecode
import Ix.Cert.MultiStark.V7PureVerifierSound.Preamble
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedInnerMulti
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound

/-! # Executed Transparent `v7` Verifier Guards & Multi-Arity QROM-Q1 128-Bit PQ Soundness (`Ix.Cert.MultiStark.V7PureVerifierSound.QromSound`)

Certifies:
1. Exact 3-way contractive `CDHZ25` branch classification (`meetsCdhz25FloorFri_cases`),
2. Executed transparent `v7` (`F9 00`) verifier guards (`verifyProtocolV7Bytes_sound_guards`),
3. Unconditional discharge of all five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds
   (`decodeV7Key_implies_qrom_bounds`, `decodeV7Key_v7BatchBounds_implies_qrom_bounds`), and
4. Multi-arity `RbrSound` and QROM-Q1 128-bit PQ composition
   (`decodeV7Key_rbrSound_multi`, `v7BatchBounds_rbrSound_multi`,
   `verifyProtocolV7Bytes_qrom128_multi_conditional`,
   `verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`).
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.V7PureVerifierSound

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Qrom
open Cryptix.Merkle.Blake2b8Way
open MultiStark.V7.PureVerifierV7

/-! ## Contractive `CDHZ25` Branch Classification & Transparent `v7` Verifier Guards -/

/-- Exact 3-way contractive `CDHZ25` branch classification of `meetsCdhz25FloorFri 0 fri = true`. -/
theorem meetsCdhz25FloorFri_cases {fri : FriParams} (h : meetsCdhz25FloorFri 0 fri = true) :
    fri.commitPowBits = 0 ∧
    fri.queryPowBits = 28 ∧
    fri.logFinalPolyLen = 8 ∧
    (fri.maxLogArity = 3 ∨ fri.maxLogArity = 4) ∧
    1 < fri.maxLogArity ∧
    ((fri.logBlowup = 3 ∧ 187 ≤ fri.numQueries) ∨
     (fri.logBlowup = 4 ∧ 142 ≤ fri.numQueries) ∨
     (fri = v7Ep1Q136MultiFriParams)) := by
  unfold meetsCdhz25FloorFri at h
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hcpow, hqpow⟩, hbranch⟩ := h
  rcases hbranch with (⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩ | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩) | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩
  · refine ⟨hcpow, hqpow, hlfp, hmla, by rcases hmla with h3 | h4 <;> omega, Or.inl ⟨hlb, hq⟩⟩
  · refine ⟨hcpow, hqpow, hlfp, hmla, by rcases hmla with h3 | h4 <;> omega, Or.inr (Or.inl ⟨hlb, hq⟩)⟩
  · refine ⟨hcpow, hqpow, hlfp, Or.inl hmla, by omega, Or.inr (Or.inr ?_)⟩
    cases fri
    simp only [v7Ep1Q136MultiFriParams] at *
    subst hlb hlfp hmla hq hcpow hqpow
    rfl

/-- **Executed Transparent `v7` Verifier Guard Theorem (`verifyProtocolV7Bytes_sound_guards`):**
From `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true`, extracts EVERY
key, preamble, claim-binding, PoW, and pinned STARK check executed by the shipped verifier,
including `Cryptix.CertiFRI.Stark.verifyBatchPinned true v7InputMmcs v7FriMmcs ... = true`. -/
theorem verifyProtocolV7Bytes_sound_guards {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    ∃ (k : DecodedV7Key) (expected : Array (Array Goldilocks))
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
      V7PureVerifier.decodeV7Key vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      decodeV7ProofBytes proofBytes = some pb ∧
      -- Key guards
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
      1 < k.sys.fri.maxLogArity ∧
      k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup false ∧
      Admissible.fixedOk k.sys = true ∧
      admissibleHeightOkV7 false 0 k.sys = true ∧
      Admissible.mainWidthOk k.sys = true ∧
      Admissible.lookupsPlainOk k.sys = true ∧
      k.sys.admissible = true ∧
      pinningOkV7 false k.sys = true ∧
      V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      (∀ c ∈ k.sys.circuits,
        c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true) ∧
      (∃ circuits : Array KeyCircuit,
        ∃ hcsz : circuits.size = k.sys.circuits.size,
        ∀ i (hi : i < circuits.size),
          (k.sys.circuits[i]'(hcsz ▸ hi)).graph = (circuits[i]'hi).graph ∧
          v7KeyCircuitValidated k.sys.fri.logBlowup false (circuits[i]'hi)) ∧
      -- Preamble guards
      V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS ∧
      pb.batch.proofs.size = pb.batch.preamble.headers.size ∧
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      checkClosurePairsV7 (V7PureVerifier.ixV7RomPolicy.romWidths k.sys.circuits)
        pb.batch.preamble.headers.size pb.batch.preamble.messages = true ∧
      Admissible.preambleRows (fun c => max 1 (V7PureVerifier.ixV7RomPolicy.circuitRowWeight c)) k.sys pb.batch.preamble ≤
        MAX_BATCH_ROWS ∧
      (∀ hdr ∈ pb.batch.preamble.headers, v7ShardLinearTensorCapOk false 0 k.sys hdr = true) ∧
      -- Claim binding & canonical PoW
      pb.batch.preamble.headers.foldl (fun acc hdr => acc ++ hdr.claims) #[] = expected ∧
      (pb.batch.proofs.all fun p =>
        (k.sys.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0)) &&
        (k.sys.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)) = true ∧
      -- Executed multi-arity pinned batch STARK verifier acceptance
      (∃ (σ : Type) (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64) (init : σ),
        Cryptix.CertiFRI.Stark.verifyBatchPinned true v7InputMmcs v7FriMmcs chal init k.sys pb = true) := by
  unfold V7PureVerifier.verifyProtocolV7Bytes verifyProtocolV7BytesWith at hacc
  split at hacc; · cases hacc
  rename_i hle
  cases hvk : decodeV7KeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
  | none => simp [hvk] at hacc
  | some k =>
    cases hcl : decodeClaims claimsBytes with
    | none => simp [hvk, hcl] at hacc
    | some expected =>
      simp only [hvk, hcl] at hacc
      have hkey := decodeV7KeyWith_sound_guards hvk
      have hmla : 1 < k.sys.fri.maxLogArity := (meetsCdhz25FloorFri_cases hkey.2.1).2.2.2.2.1
      cases hpb : decodeV7ProofBytes proofBytes with
      | none =>
        have h' : (match decodeV7ProofBytes proofBytes with | some _ => _ | none => false) = true := hacc
        rw [hpb] at h'
        cases h'
      | some pb =>
        have h' :
          (match decodeV7ProofBytes proofBytes with
           | some pb =>
             v7BatchPreambleOkWith V7PureVerifier.ixV7RomPolicy false 0 0 k.sys pb
               && decide (pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = expected)
               && (pb.batch.proofs.all fun p =>
                    (k.sys.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0))
                      && (k.sys.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0))
               && verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs _ _ k.sys pb
           | none => false) = true := hacc
        rw [hpb] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨⟨⟨hpre, hclaimsEq⟩, hpow⟩, hbatch⟩ := h'
        have hpreG := v7BatchPreambleOkWith_sound hpre
        have hmaEq : decide (1 < k.sys.fri.maxLogArity) = true := decide_eq_true hmla
        rw [hmaEq] at hbatch
        obtain ⟨circuits, hcsz, hcAll⟩ := hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨Nat.le_of_not_lt hle, k, expected, pb, hvk, rfl, rfl,
          hkey.2.1, hkey.2.2.1, hmla, hkey.2.2.2.1,
          hkey.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ⟨circuits, hcsz, fun i hi => ⟨(hcAll i hi).1, (hcAll i hi).2.2.2.2.2.2.2⟩⟩,
          hpre, hpreG.1, hpreG.2.1, hpreG.2.2.1,
          hpreG.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.2.1,
          fun hdr hmem => (hpreG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hdr hmem).2.2.2.1,
          hclaimsEq, hpow, _, _, _, hbatch⟩

/-! ## 5. Multi-Arity QROM-Q1 128-Bit PQ Soundness Bridge (`GoldilocksExt5JohnsonPinnedInnerMulti`) -/

set_option exponentiation.threshold 512 in
/-- Exact arithmetic certification of `V7_ROUND_BUDGET = ⌊3 * p^5 / (4 * 2^261)⌋`. -/
theorem v7_round_budget_le_261 :
    4 * 2 ^ 261 * V7_ROUND_BUDGET ≤ 3 * Goldilocks.order ^ 5 := by
  unfold V7_ROUND_BUDGET Goldilocks.order
  decide

/-- Canonical `Bounds` corresponding to `pinningOkV7` for a decoded transparent `v7` key.
Hardcodes `claims := 1` and `len := max V7_MIN_MESSAGE_LEN maxLk`; for concrete verified batches
(including multi-claim shards `h.claims.size > 1` or long claims `c.size > lenB`), use
`v7BatchBounds` instead. -/
def v7CanonicalBounds (sys : System Goldilocks Digest64) : Bounds :=
  let maxLk := sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0
  let lenB := max V7_MIN_MESSAGE_LEN maxLk
  let rowsB := min (V7_ROUND_BUDGET / v7Pairs sys.fri.logBlowup) MAX_BATCH_ROWS
  let maxItems := min (V7_ROUND_BUDGET / (2 * lenB)) (Goldilocks.order - 1)
  { shards := V7_ADMISSION_SHARDS
    claims := 1
    messages := 2 * MAX_CLOSURE_PAIRS
    len := lenB
    rows := rowsB
    lookupRows := maxItems - V7_FIXED_ITEMS }

private def v7CapNodeDeg (cap dcol₂ dsel₂ : Nat) (degs : Array Nat) (node : Node Goldilocks) : Nat :=
  match node with
  | .const _ | .pub _ => 0
  | .var _ => min cap dcol₂
  | .isFirstRow | .isLastRow => min cap dsel₂
  | .isTransition => min cap 1
  | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
  | .mul a b => min cap (degs.getD a 0 + degs.getD b 0)
  | .neg a => degs.getD a 0

/-- Uncapped `Admissible.sweepDeg dcol₁ dsel₁ nodes` is pointwise bounded by capped `sweepDegCappedV7`
whenever `dcol₁ ≤ dcol₂`, `dsel₁ ≤ dsel₂`, and no element of the capped sweep hits `cap`! -/
private theorem sweepDeg_le_capped (cap dcol₁ dsel₁ dcol₂ dsel₂ : Nat)
    (hdcol : dcol₁ ≤ dcol₂) (hdsel : dsel₁ ≤ dsel₂) (nodes : Array (Node Goldilocks)) :
    let uncapped := Admissible.sweepDeg dcol₁ dsel₁ nodes
    let capped := (nodes.toList.foldl (fun degs node =>
      let d := match node with
        | .const _ | .pub _ => 0
        | .var _ => min cap dcol₂
        | .isFirstRow | .isLastRow => min cap dsel₂
        | .isTransition => min cap 1
        | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
        | .mul a b => min cap (degs.getD a 0 + degs.getD b 0)
        | .neg a => degs.getD a 0
      degs.push d) #[])
    capped.foldl max 0 < cap →
    uncapped.size = capped.size ∧
    ∀ i, uncapped.getD i 0 ≤ capped.getD i 0 := by
  have hgo : ∀ (l : List (Node Goldilocks)) (b1 b2 : Array Nat),
      b1.size = b2.size →
      (∀ i, b1.getD i 0 ≤ b2.getD i 0) →
      (l.foldl (fun degs node => degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) b2).foldl max 0 < cap →
      (l.foldl (fun buf node => buf.push (Admissible.nodeDeg dcol₁ dsel₁ buf node)) b1).size =
        (l.foldl (fun degs node => degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) b2).size ∧
      ∀ i, (l.foldl (fun buf node => buf.push (Admissible.nodeDeg dcol₁ dsel₁ buf node)) b1).getD i 0 ≤
        (l.foldl (fun degs node => degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) b2).getD i 0 := by
    intro l
    induction l with
    | nil => intro b1 b2 hsz hle _; exact ⟨hsz, hle⟩
    | cons nd tl ih =>
      intro b1 b2 hsz hle hlt
      simp only [List.foldl_cons] at hlt ⊢
      let d2 := v7CapNodeDeg cap dcol₂ dsel₂ b2 nd
      have hd2Lt : d2 < cap := by
        have hpushMono : ∀ (xs : List (Node Goldilocks)) (acc : Array Nat) (idx : Nat) (hidx : idx < acc.size),
            acc[idx]'hidx ≤ (xs.foldl (fun degs node =>
              degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) acc).foldl max 0 := by
          intro xs
          induction xs with
          | nil => intro acc idx hidx; exact array_foldl_max_ge_elem acc idx hidx
          | cons y ys ihy =>
            intro acc idx hidx
            simp only [List.foldl_cons]
            have h1 := ihy (acc.push (v7CapNodeDeg cap dcol₂ dsel₂ acc y)) idx (by simp [Array.size_push]; omega)
            rw [Array.getElem_push_lt hidx] at h1
            exact h1
        have hleMax := hpushMono tl (b2.push d2) b2.size (by simp [Array.size_push])
        rw [Array.getElem_push_eq] at hleMax
        exact lt_of_le_of_lt hleMax hlt
      have hdLe : Admissible.nodeDeg dcol₁ dsel₁ b1 nd ≤ d2 := by
        cases nd with
        | const _ => simp [Admissible.nodeDeg, d2, v7CapNodeDeg]
        | pub _ => simp [Admissible.nodeDeg, d2, v7CapNodeDeg]
        | var _ => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | isFirstRow => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | isLastRow => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | isTransition => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | add a b =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg]
          exact max_le_max (hle a) (hle b)
        | sub a b =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg]
          exact max_le_max (hle a) (hle b)
        | mul a b =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢
          have h1 := hle a; have h2 := hle b; omega
        | neg a =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg]
          exact hle a
      refine ih (b1.push (Admissible.nodeDeg dcol₁ dsel₁ b1 nd)) (b2.push d2)
        (by simp [Array.size_push, hsz]) (fun i => ?_) hlt
      by_cases hi : i < b1.size
      · have hi2 : i < b2.size := hsz ▸ hi
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi,
          Array.getElem?_push_lt hi2, Option.getD_some]
        have := hle i
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
          Array.getElem?_eq_getElem hi2, Option.getD_some] at this
        exact this
      · by_cases heq : i = b1.size
        · subst heq
          have h1 : (b1.push (Admissible.nodeDeg dcol₁ dsel₁ b1 nd)).getD b1.size 0 =
              Admissible.nodeDeg dcol₁ dsel₁ b1 nd := by
            simp [Array.getD_eq_getD_getElem?]
          have h2 : (b2.push d2).getD b1.size 0 = d2 := by
            rw [hsz]; simp [Array.getD_eq_getD_getElem?]
          rw [h1, h2]
          exact hdLe
        · have hge1 : (b1.push (Admissible.nodeDeg dcol₁ dsel₁ b1 nd)).size ≤ i := by
            simp [Array.size_push]; omega
          have hge2 : (b2.push d2).size ≤ i := by simp [Array.size_push]; omega
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge1,
            Array.getElem?_eq_none hge2, Option.getD_none, Nat.le_refl]
  unfold Admissible.sweepDeg
  rw [← Array.foldl_toList]
  exact hgo nodes.toList #[] #[] rfl (fun _ => Nat.le_refl 0)

/-- `pinningOkV7 false k.sys = true` (from `decodeV7Key vkBytes = some k`) unconditionally
discharges ALL five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds (`hC`, `hZ`, `hβ`,
`hγ`, `hpin`) for `B := v7CanonicalBounds k.sys` — for BOTH `L = 14, C(14,2) = 91` (`lb = 4`)
AND `L = 10, C(10,2) = 45` (`lb = 3`)! -/
theorem decodeV7Key_implies_qrom_bounds {vkBytes : ByteArray} {k : DecodedV7Key}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k) :
    let sys := k.sys
    let B := v7CanonicalBounds sys
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 := by
  have hg := decodeV7KeyWith_sound_guards hvk
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hlb34 : k.sys.fri.logBlowup = 3 ∨ k.sys.fri.logBlowup = 4 := by
    rcases hcdhz.2.2.2.2.2 with ⟨h3, _⟩ | ⟨h4, _⟩ | h136
    · exact Or.inl h3
    · exact Or.inr h4
    · rw [h136]; exact Or.inr rfl
  have hL14 : v7ListSize k.sys.fri.logBlowup = 14 := by
    unfold v7ListSize V7_MAX_LIST_SIZE
    rcases hlb34 with h3 | h4
    · simp [h3]
    · simp [h4]
  have hP91 : v7Pairs k.sys.fri.logBlowup = 91 := by
    unfold v7Pairs V7_MAX_PINNED_PAIRS
    rcases hlb34 with h3 | h4
    · simp [h3]
    · simp [h4]
  have hmaxEq : k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup false := hg.2.2.2.1
  have hmaxPos : 0 < v7MaxLogDegree k.sys.fri.logBlowup false := by rw [← hmaxEq]; exact hg.2.2.2.2.1
  have hpin := hg.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold pinningOkV7 at hpin
  dsimp only at hpin
  rw [hL14, hP91] at hpin
  have hnotBad : (14 < 2 || 91 == 0 || v7MaxLogDegree k.sys.fri.logBlowup false == 0) = false := by
    have hne : v7MaxLogDegree k.sys.fri.logBlowup false ≠ 0 := by omega
    simp [beq_false_of_ne hne]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpin
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hC_bud⟩, hZ_bud⟩, hR_bud⟩, hβ_bud⟩, hγ_bud⟩, _⟩, _⟩ := hpin
  -- 1. `constraintBound k.sys 5` equals `k.sys.circuits.foldl (fun acc c => max acc c.constraintCount) 0`
  obtain ⟨circuits, hcsz, hcAll⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hccEq : ∀ i (hi : i < k.sys.circuits.size),
      (k.sys.circuits[i]'hi).constraintCount =
        (k.sys.circuits[i]'hi).graph.zeros.size +
          lookupGroups (k.sys.circuits[i]'hi).graph.lookups.size (k.sys.circuits[i]'hi).lookupGroupSize * 5 := by
    intro i hi
    have hi' : i < circuits.size := by omega
    obtain ⟨hgr, _, _, _, hlg, hcc, _, _⟩ := hcAll i hi'
    rw [hcc, hgr, hlg]
    unfold KeyCircuit.lookupGroups lookupGroups
    dsimp only
    have h1 : 1 ≤ max (circuits[i]'hi').lookupGroupSize 1 := Nat.le_max_right _ _
    have heq : (circuits[i]'hi').graph.lookups.size + max (circuits[i]'hi').lookupGroupSize 1 - 1 =
        (circuits[i]'hi').graph.lookups.size + (max (circuits[i]'hi').lookupGroupSize 1 - 1) := by omega
    rw [heq]
  have hCB_eq : constraintBound k.sys 5 =
      k.sys.circuits.foldl (fun acc c => max acc c.constraintCount) 0 := by
    rw [← Admissible.constraintBound_eq]
    unfold Admissible.constraintBound
    rw [array_foldl_max_eq]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, Array.getElem_toList]
      exact (hccEq i (by simpa using hi1)).symm
  -- 2. `zetaBound k.sys ≤ zb` (using `sweepDeg_le_capped`)
  have hzbLe : zetaBound k.sys ≤
      k.sys.circuits.foldl (fun acc c => max acc (
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax
        let dsel := nMax - 1
        let factors := max c.lookupGroupSize 1 + 1
        let maxNode := (c.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        let folded := factors * max maxNode boundary
        max folded (nMax * c.quotientDegree + dcol))) 0 := by
    rw [← Admissible.zetaBound_eq]
    unfold Admissible.zetaBound
    rw [array_foldl_max_eq]
    -- Show each circuit's `zetaDegree` over `k ≤ maxLogDegree` is ≤ `zetaDegreeV7 false c (2 ^ maxLogDeg)`
    have hfoldr_le : ∀ {α : Type} (l : List α) (f g : α → Nat),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
      intro _ l f g hfg
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le_max (hfg a List.mem_cons_self) (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))
    refine hfoldr_le k.sys.circuits.toList _ _ fun c hc => ?_
    have hcZLe : (let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max c.lookupGroupSize 1 + 1
        let maxNode := (c.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * c.quotientDegree + dcol)) ≤ V7_ROUND_BUDGET := by
      have hcapEq : ∀ (nodes : Array (Node Goldilocks)) (dcol dsel : Nat),
          (nodes.toList.foldl (fun degs node =>
            let d := match node with
              | .const _ | .pub _ => 0
              | .var _ => min (V7_ROUND_BUDGET + 1) dcol
              | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
              | .isTransition => min (V7_ROUND_BUDGET + 1) 1
              | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
              | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
              | .neg a => degs.getD a 0
            degs.push d) #[]) =
          (Id.run do
            let mut degs : Array Nat := Array.mkEmpty nodes.size
            for node in nodes do
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs := degs.push d
            return degs) := by
        intro nodes dcol dsel
        have hmk : (Array.mkEmpty nodes.size : Array Nat) = #[] := rfl
        rw [hmk]
        simp only [Id.run, ← Array.forIn_toList]
        generalize nodes.toList = nl
        have hfl : ∀ (l : List (Node Goldilocks)) (acc : Array Nat),
            l.foldl (fun degs node =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs.push d) acc =
            (forIn (m := Id) l acc fun node degs =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              pure (ForInStep.yield (degs.push d))).run := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons a tl ih => intro acc; simp only [List.foldl_cons, List.forIn_cons, Id.run_bind, Id.run_pure]; exact ih _
        exact hfl nl #[]
      have hmemFold : ∀ (f : Circuit Goldilocks → Nat),
          f c ≤ k.sys.circuits.foldl (fun acc x => max acc (f x)) 0 := by
        intro f
        rw [array_foldl_max_eq]
        clear hZ_bud
        generalize k.sys.circuits.toList = cs at hc ⊢
        induction cs with
        | nil => cases hc
        | cons a tl ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hc with rfl | htl
          · exact Nat.le_max_left _ _
          · exact (ih htl).trans (Nat.le_max_right _ _)
      have h1 := hmemFold (fun x =>
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max x.lookupGroupSize 1 + 1
        let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))
      have hZ_bud' : 14 * (k.sys.circuits.foldl (fun acc x => max acc (
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max x.lookupGroupSize 1 + 1
        let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0) ≤ V7_ROUND_BUDGET := by
        have hfoldEq : k.sys.circuits.foldl (fun acc x => max acc (
            let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
            let dcol := nMax; let dsel := nMax - 1
            let factors := max x.lookupGroupSize 1 + 1
            let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs.push d) #[]).foldl max 0
            let boundary := max dcol (dsel + 0)
            max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 =
          k.sys.circuits.foldl (fun acc x => max acc (
            let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
            let dcol := nMax; let dsel := nMax - 1
            let factors := max x.lookupGroupSize 1 + 1
            let maxNode := (Id.run do
              let mut degs : Array Nat := Array.mkEmpty x.graph.nodes.size
              for node in x.graph.nodes do
                let d := match node with
                  | .const _ | .pub _ => 0
                  | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                  | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                  | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                  | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                  | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                  | .neg a => degs.getD a 0
                degs := degs.push d
              return degs).foldl max 0
            let boundary := max dcol (dsel + 0)
            max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 := by
          congr 1; funext acc x; dsimp only; rw [hcapEq]
        rw [hfoldEq]
        have hZ_bud_pub : 14 * (k.sys.circuits.foldl (fun acc x => max acc (
            let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
            let dcol := nMax; let dsel := nMax - 1
            let factors := max x.lookupGroupSize 1 + 1
            let maxNode := (Id.run do
              let mut degs : Array Nat := Array.mkEmpty x.graph.nodes.size
              for node in x.graph.nodes do
                let d := match node with
                  | .const _ | .pub _ => 0
                  | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                  | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                  | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                  | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                  | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                  | .neg a => degs.getD a 0
                degs := degs.push d
              return degs).foldl max 0
            let boundary := max dcol (dsel + 0)
            max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0) +
          8 * k.sys.circuits.size * 2 ^ (v7MaxLogDegree k.sys.fri.logBlowup false + k.sys.fri.logBlowup) ≤
          V7_ROUND_BUDGET := hZ_bud
        omega
      omega
    have hmaxNodeLt : (c.graph.nodes.toList.foldl (fun degs node =>
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let d := match node with
          | .const _ | .pub _ => 0
          | .var _ => min (V7_ROUND_BUDGET + 1) nMax
          | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) (nMax - 1)
          | .isTransition => min (V7_ROUND_BUDGET + 1) 1
          | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
          | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
          | .neg a => degs.getD a 0
        degs.push d) #[]).foldl max 0 < V7_ROUND_BUDGET + 1 := by
      let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
      let maxNode := (c.graph.nodes.toList.foldl (fun degs node =>
        let d := match node with
          | .const _ | .pub _ => 0
          | .var _ => min (V7_ROUND_BUDGET + 1) nMax
          | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) (nMax - 1)
          | .isTransition => min (V7_ROUND_BUDGET + 1) 1
          | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
          | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
          | .neg a => degs.getD a 0
        degs.push d) #[]).foldl max 0
      let boundary := max nMax (nMax - 1 + 0)
      have hfac2 : 2 ≤ max c.lookupGroupSize 1 + 1 := by omega
      have h1 : (max c.lookupGroupSize 1 + 1) * max maxNode boundary ≤ V7_ROUND_BUDGET :=
        (Nat.le_max_left _ _).trans hcZLe
      have h2 : maxNode ≤ (max c.lookupGroupSize 1 + 1) * max maxNode boundary :=
        (Nat.le_max_left maxNode boundary).trans (Nat.le_mul_of_pos_left _ (by omega))
      exact Nat.lt_succ_of_le (h2.trans h1)
    -- Show every `j ∈ List.range (k.sys.maxLogDegree + 1)` has `zetaDegree c (2^j) (2^j) ≤ ...`
    have hrangeLe : ∀ (l : List Nat) (M : Nat), (∀ j ∈ l, Admissible.zetaDegree c (2 ^ j) (2 ^ j) ≤ M) →
        (l.map fun j => Admissible.zetaDegree c (2 ^ j) (2 ^ j)).foldr max 0 ≤ M := by
      intro l M hall
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hall a List.mem_cons_self) (ih fun x hx => hall x (List.mem_cons_of_mem a hx))
    refine hrangeLe _ _ fun j hj => ?_
    rw [List.mem_range, hmaxEq] at hj
    have hpowLe : 2 ^ j ≤ 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false :=
      Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨hszEq, hptLe⟩ := sweepDeg_le_capped (V7_ROUND_BUDGET + 1) (2 ^ j) (2 ^ j - 1)
      (2 ^ v7MaxLogDegree k.sys.fri.logBlowup false)
      (2 ^ v7MaxLogDegree k.sys.fri.logBlowup false - 1)
      hpowLe (by omega) c.graph.nodes hmaxNodeLt
    have hmaxUncapped : Admissible.maxNodeDeg (2 ^ j) (2 ^ j - 1) c.graph.nodes ≤
        (c.graph.nodes.toList.foldl (fun degs node =>
          let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) nMax
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) (nMax - 1)
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0 := by
      unfold Admissible.maxNodeDeg
      have hleAll : ∀ (arr1 arr2 : Array Nat),
          arr1.size = arr2.size → (∀ i, arr1.getD i 0 ≤ arr2.getD i 0) →
          arr1.foldl max 0 ≤ arr2.foldl max 0 := by
        intro a1 a2 hsz hpt
        change a1.foldl (fun acc x => max acc (id x)) 0 ≤ a2.foldl max 0
        rw [array_foldl_max_eq id a1]
        have hgo : ∀ (l : List Nat), (∀ x ∈ l, x ≤ a2.foldl max 0) →
            (l.map id).foldr max 0 ≤ a2.foldl max 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, id_eq, List.foldr_cons]
            exact max_le (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
        refine hgo a1.toList fun x hx => ?_
        obtain ⟨idx, hidx, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
        have h1 := hpt idx
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some] at h1
        exact h1.trans (array_foldl_max_ge_getD a2 idx)
      exact hleAll _ _ hszEq hptLe
    unfold Admissible.zetaDegree
    refine max_le_max ?_ ?_
    · exact Nat.mul_le_mul_left _ (max_le_max hmaxUncapped (max_le_max hpowLe (by omega)))
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ hpowLe) hpowLe
  -- 3. `cosetBound`, `rowItemBound`, `lenBound`, `B.rows` parity
  have hcosetEq : cosetBound k.sys =
      8 * k.sys.circuits.size * 2 ^ (v7MaxLogDegree k.sys.fri.logBlowup false + k.sys.fri.logBlowup) := by
    rw [← Admissible.cosetBound_eq]
    unfold Admissible.cosetBound
    rw [hmaxEq]
  have hrowItemEq : rowItemBound (v7CanonicalBounds k.sys) =
      V7_FIXED_ITEMS + (min (V7_ROUND_BUDGET / (2 * max V7_MIN_MESSAGE_LEN
        (k.sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)))
        (Goldilocks.order - 1) - V7_FIXED_ITEMS) := by
    unfold rowItemBound v7CanonicalBounds V7_FIXED_ITEMS
    dsimp only
    omega
  have hlenEq : lenBound k.sys (v7CanonicalBounds k.sys) =
      max V7_MIN_MESSAGE_LEN
        (k.sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0) := by
    unfold lenBound v7CanonicalBounds
    dsimp only
    have hmaxLkEq :
        (k.sys.circuits.toList.map fun c =>
          (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0 =
        k.sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0 := by
      have hnest : ∀ (l : List (Circuit Goldilocks)) (init : Nat),
          l.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) init =
          max init ((l.map fun c => (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0) := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons a tl ih =>
          intro init
          simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
          rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
          omega
      rw [← Array.foldl_toList, hnest]
      simp
    rw [hmaxLkEq]
    omega
  have hrowsEq : (v7CanonicalBounds k.sys).rows = min (V7_ROUND_BUDGET / 91) MAX_BATCH_ROWS := by
    unfold v7CanonicalBounds
    rw [hP91]
  -- Combine with `v7_round_budget_le_261`
  have hmulBud : ∀ x : Nat, x ≤ V7_ROUND_BUDGET → 4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5 :=
    fun x hx => (Nat.mul_le_mul_left _ hx).trans v7_round_budget_le_261
  have hZ14 : 14 * zetaBound k.sys + cosetBound k.sys ≤ V7_ROUND_BUDGET := by
    have hcapEq2 : ∀ (nodes : Array (Node Goldilocks)) (dcol dsel : Nat),
        (nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]) =
        (Id.run do
          let mut degs : Array Nat := Array.mkEmpty nodes.size
          for node in nodes do
            let d := match node with
              | .const _ | .pub _ => 0
              | .var _ => min (V7_ROUND_BUDGET + 1) dcol
              | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
              | .isTransition => min (V7_ROUND_BUDGET + 1) 1
              | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
              | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
              | .neg a => degs.getD a 0
            degs := degs.push d
          return degs) := by
      intro nodes dcol dsel
      have hmk : (Array.mkEmpty nodes.size : Array Nat) = #[] := rfl
      rw [hmk]
      simp only [Id.run, ← Array.forIn_toList]
      generalize nodes.toList = nl
      induction nl with
      | nil => rfl
      | cons a tl ih =>
        have hstep : ∀ (l : List (Node Goldilocks)) (acc : Array Nat),
            l.foldl (fun degs node =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs.push d) acc =
            (forIn (m := Id) l acc fun node degs =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              pure (ForInStep.yield (degs.push d))).run := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons hd rest ihr =>
            intro acc
            simp only [List.foldl_cons, List.forIn_cons, Id.run_bind, Id.run_pure]
            exact ihr _
        exact hstep (a :: tl) #[]
    have hZ_bud' : 14 * (k.sys.circuits.foldl (fun acc x => max acc (
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max x.lookupGroupSize 1 + 1
        let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0) +
        cosetBound k.sys ≤ V7_ROUND_BUDGET := by
      rw [hcosetEq]
      have hfoldEq : k.sys.circuits.foldl (fun acc x => max acc (
          let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
          let dcol := nMax; let dsel := nMax - 1
          let factors := max x.lookupGroupSize 1 + 1
          let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
            let d := match node with
              | .const _ | .pub _ => 0
              | .var _ => min (V7_ROUND_BUDGET + 1) dcol
              | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
              | .isTransition => min (V7_ROUND_BUDGET + 1) 1
              | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
              | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
              | .neg a => degs.getD a 0
            degs.push d) #[]).foldl max 0
          let boundary := max dcol (dsel + 0)
          max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 =
        k.sys.circuits.foldl (fun acc x => max acc (
          let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
          let dcol := nMax; let dsel := nMax - 1
          let factors := max x.lookupGroupSize 1 + 1
          let maxNode := (Id.run do
            let mut degs : Array Nat := Array.mkEmpty x.graph.nodes.size
            for node in x.graph.nodes do
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs := degs.push d
            return degs).foldl max 0
          let boundary := max dcol (dsel + 0)
          max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 := by
        congr 1; funext acc x; dsimp only; rw [hcapEq2]
      rw [hfoldEq]
      exact hZ_bud
    have h14 := Nat.mul_le_mul_left 14 hzbLe
    exact (Nat.add_le_add_right h14 (cosetBound k.sys)).trans hZ_bud'
  have hC14 : 14 * (constraintBound k.sys 5 - 1) ≤ V7_ROUND_BUDGET := by
    rw [hCB_eq]; exact hC_bud
  have hβ : 2 * rowItemBound (v7CanonicalBounds k.sys) ≤ V7_ROUND_BUDGET := by
    rw [hrowItemEq]; exact hβ_bud
  have hγ : 2 * rowItemBound (v7CanonicalBounds k.sys) * lenBound k.sys (v7CanonicalBounds k.sys) ≤
      V7_ROUND_BUDGET := by
    rw [hrowItemEq, hlenEq]; exact hγ_bud
  have hR91 : 91 * (v7CanonicalBounds k.sys).rows ≤ V7_ROUND_BUDGET := by
    rw [hrowsEq]; exact hR_bud
  exact ⟨hmulBud _ hC14, hmulBud _ hZ14, hmulBud _ hβ, hmulBud _ hγ, hmulBud _ hR91,
    hmulBud _ (by omega), hmulBud _ (by omega), hmulBud _ (by omega)⟩

/-- All five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds (`hC`, `hZ`, `hβ`, `hγ`, `hpin`)
for `B := v7BatchBounds k.sys pb.batch.preamble`, discharged from `decodeV7Key vkBytes = some k`,
`v7BatchPreambleOkWith policy false 0 0 k.sys pb = true`, and the rectangular item-length budget
`2 * rowItemBound B * lenBound k.sys B ≤ V7_ROUND_BUDGET`.
Note: `hC`, `hZ`, and `hpin` hold unconditionally from `(hvk, hpre)`; the rectangular budget
`hRectBudget` is automatically discharged for all single-shard batches
(`v7BatchBounds_rectBudget_of_single_shard`), all uniform-claim-count multi-shard batches
(`v7BatchBounds_rectBudget_of_uniform_claims`), and all canonical `≤ 1`-claim batches
(`v7BatchBounds_rectBudget_of_canonical_claims`). -/
theorem decodeV7Key_v7BatchBounds_implies_qrom_bounds {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hRectBudget : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET) :
    let sys := k.sys
    let B := v7BatchBounds sys pb.batch.preamble
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 := by
  have hcan := decodeV7Key_implies_qrom_bounds hvk
  have hpg := v7BatchPreambleOkWith_sound hpre
  have hrowsLe : (v7BatchBounds k.sys pb.batch.preamble).rows ≤ (v7CanonicalBounds k.sys).rows := by
    unfold v7BatchBounds v7CanonicalBounds
    exact hpg.2.2.2.2.2.2.2.2.2.2.2.1
  have hlenPos : 1 ≤ lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) := by
    rw [lenBound_v7BatchBounds_eq]
    unfold V7_MIN_MESSAGE_LEN
    omega
  have hβBud : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET :=
    (Nat.le_mul_of_pos_right _ hlenPos).trans hRectBudget
  have hmulBud : ∀ x : Nat, x ≤ V7_ROUND_BUDGET → 4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5 :=
    fun x hx => (Nat.mul_le_mul_left _ hx).trans v7_round_budget_le_261
  exact ⟨hcan.1, hcan.2.1, hmulBud _ hβBud, hmulBud _ hRectBudget,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 91 hrowsLe)).trans hcan.2.2.2.2.1,
    hcan.2.2.2.2.2.1, hcan.2.2.2.2.2.2.1,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 45 hrowsLe)).trans hcan.2.2.2.2.2.2.2⟩

/-- Exact multi-arity pinned-batch doomed predicate selected by `sys.fri.logBlowup`:
`sdoomedPinnedMultiV7InnerLb3` (`θ = 401/1024, L = 10`) for `lb = 3` and
`sdoomedPinnedMultiV7Lb4` (= `sdoomedPinnedMultiV7Ep1`, `θ = 287/1024, L = 14`) for `lb = 4`. -/
def v7SdoomedForSys {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds) :
    (i : ℕ) →
    Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
      (fun _ => UTensorAns Fp5Model fslots slots width) i → Prop :=
  if sys.fri.logBlowup = 3 then
    sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width) sys V B
  else
    sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width) sys V B

/-- **Unconditional Multi-Arity IOP `RbrSound` (`(3/4)/2^261`) for ANY Key Accepted by
`V7PureVerifier.decodeV7Key` (Key-Only `v7CanonicalBounds`):**
dispatches across all 3 contractive `CDHZ25` branches directly to
`rbrSound_sdoomedPinnedMulti_v7_inner_lb3`, `rbrSound_sdoomedPinnedMulti_v7_inner_lb4`, and
`rbrSound_sdoomedPinnedMulti_v7_ep1_q136`. -/
theorem decodeV7Key_rbrSound_multi {fslots slots width : ℕ}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7CanonicalBounds k.sys))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hg := decodeV7KeyWith_sound_guards hvk
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hqrom := decodeV7Key_implies_qrom_bounds hvk
  obtain ⟨hcpow, hqpow, hlfp, hmla, hmlaGt1, hbranch⟩ := hcdhz
  have hcap : 0 < k.sys.fri.maxLogArity := by omega
  have hcommit : k.sys.fri.commitPowBits ≤ width := by omega
  have hquery : k.sys.fri.queryPowBits ≤ width := by omega
  rcases hbranch with ⟨hbl3, hq187⟩ | ⟨hbl4, hq142⟩ | hep1
  · unfold v7SdoomedForSys
    simp only [hbl3, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 25 := by rw [hg.2.2.2.1, hbl3]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb3 k.sys V (v7CanonicalBounds k.sys)
      hbl3 (by omega) hqpow hdeg hcap hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by omega, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hbl4]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb4 k.sys V (v7CanonicalBounds k.sys)
      hbl4 (by omega) (by omega) hqpow hdeg hcap hqrom.1 hqrom.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by rw [hep1]; decide, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hep1]; decide
    have hsl137 : 137 ≤ slots := by rw [hep1] at hslots; exact hslots
    exact rbrSound_sdoomedPinnedMulti_v7_ep1_q136 k.sys V (v7CanonicalBounds k.sys)
      hep1 hdeg hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
      hfslots hsl137 hwidth r

/-- **Multi-Arity IOP `RbrSound` (`(3/4)/2^261`) for Per-Batch `v7BatchBounds k.sys pb.batch.preamble`:**
binds the IOP state function directly to the actual verified batch `pb` (covering multi-claim
shards and long claims via `v7BatchPreambleOkWith_within_v7BatchBounds`). -/
theorem v7BatchBounds_rbrSound_multi {P : Type} {policy : V7RomPolicy} {fslots slots width : ℕ}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hRectBudget : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET)
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7BatchBounds k.sys pb.batch.preamble))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hg := decodeV7KeyWith_sound_guards hvk
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hqrom := decodeV7Key_v7BatchBounds_implies_qrom_bounds hvk hpre hRectBudget
  obtain ⟨hcpow, hqpow, hlfp, hmla, hmlaGt1, hbranch⟩ := hcdhz
  have hcap : 0 < k.sys.fri.maxLogArity := by omega
  have hcommit : k.sys.fri.commitPowBits ≤ width := by omega
  have hquery : k.sys.fri.queryPowBits ≤ width := by omega
  rcases hbranch with ⟨hbl3, hq187⟩ | ⟨hbl4, hq142⟩ | hep1
  · unfold v7SdoomedForSys
    simp only [hbl3, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 25 := by rw [hg.2.2.2.1, hbl3]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb3 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
      hbl3 (by omega) hqpow hdeg hcap hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by omega, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hbl4]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb4 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
      hbl4 (by omega) (by omega) hqpow hdeg hcap hqrom.1 hqrom.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by rw [hep1]; decide, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hep1]; decide
    have hsl137 : 137 ≤ slots := by rw [hep1] at hslots; exact hslots
    exact rbrSound_sdoomedPinnedMulti_v7_ep1_q136 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
      hep1 hdeg hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
      hfslots hsl137 hwidth r

/-- **Executed Transparent `v7` Multi-Arity 128-Bit PQ QROM-Q1 Composition
(`verifyProtocolV7Bytes_qrom128_multi_conditional`):**
Directly links an accepted `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true`
verifying key `k` and actual decoded batch `pb` (`decodeV7ProofBytes proofBytes = some pb`) via
per-batch bounds `B := v7BatchBounds k.sys pb.batch.preamble` (certifying both `PreOk k.sys B
pb.batch.preamble` and `RowBudgetOk k.sys B pb.batch.preamble`, including multi-claim shards
`h.claims.size > 1` and long claims `c.size > lenKey`) to the exact multi-arity
(`mla ∈ {3, 4}, lfp = 8`) 128-bit PQ QROM-Q1 theorems in
`CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedInnerMulti`:
- `lb = 3, mla ∈ {3, 4}, lfp = 8, q ≥ 187, maxLogDegree = 25` → `qrom_soundness_v7_inner_lb3_multi_128`,
- `lb = 4, mla ∈ {3, 4}, lfp = 8, q ≥ 142, maxLogDegree = 23` → `qrom_soundness_v7_inner_lb4_multi_128`,
- `lb = 4, mla = 3, lfp = 8, q = 136, maxLogDegree = 23` → `qrom_soundness_v7_ep1_q136_128`.

**Honest scope:**
- `hRectBudget` (`2 * rowItemBound B * lenBound k.sys B ≤ V7_ROUND_BUDGET`) is discharged
  automatically for all single-shard batches (`v7BatchBounds_rectBudget_of_single_shard`), all
  uniform-claim-count multi-shard batches (`v7BatchBounds_rectBudget_of_uniform_claims`), and all
  canonical `≤ 1`-claim batches (`v7BatchBounds_rectBudget_of_canonical_claims`); for general
  heterogeneous multi-shard batches, `v7BatchPreambleOkWith` checks `totalClaims` rather than
  `shards * maxShardClaims`, so `hRectBudget` is exposed explicitly rather than assumed away.
- The byte-to-IOP compressed-oracle bridge `(decodeChal, extractChal, hExtract, obs, hObs, hForge)`
  remains an explicit conditional interface connecting the concrete `BLAKE2b-512` byte-level
  verifier event `Forge` to the idealized compressed-oracle flip/collision event on `v7SdoomedForSys`. -/
theorem verifyProtocolV7Bytes_qrom128_multi_conditional
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7Key} (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7InputMmcs.MultiProof v7FriMmcs.MultiProof}
    (hpb : decodeV7ProofBytes proofBytes = some pb)
    (hRectBudget : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET)
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    let B := v7BatchBounds k.sys pb.batch.preamble
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    PreOk k.sys B pb.batch.preamble ∧
    RowBudgetOk k.sys B pb.batch.preamble ∧
    ((k.sys.fri.logBlowup = 3 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 187 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 25) ∨
     (k.sys.fri.logBlowup = 4 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 142 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 23) ∨
     (k.sys.fri = v7Ep1Q136MultiFriParams ∧ k.sys.maxLogDegree = 23)) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  have hguards := verifyProtocolV7Bytes_sound_guards hacc
  obtain ⟨hszLe, k', _, pb', hvk', _, hpb', _, _, _, _, _, _, _, _, _, _, _, _, _, hpre', _⟩ := hguards
  rw [hvk] at hvk'
  injection hvk' with hkEq
  subst hkEq
  rw [hpb] at hpb'
  injection hpb' with hpbEq
  subst hpbEq
  have hg := decodeV7KeyWith_sound_guards hvk
  have hwithin := v7BatchPreambleOkWith_within_v7BatchBounds hg.2.2.2.1 hpre'
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hqrom := decodeV7Key_v7BatchBounds_implies_qrom_bounds hvk hpre' hRectBudget
  obtain ⟨hcpow, hqpow, hlfp, hmla, hmlaGt1, hbranch⟩ := hcdhz
  have hcap : 0 < k.sys.fri.maxLogArity := by omega
  have hcommit : k.sys.fri.commitPowBits ≤ width := by omega
  have hquery : k.sys.fri.queryPowBits ≤ width := by omega
  rcases hbranch with ⟨hbl3, hq187⟩ | ⟨hbl4, hq142⟩ | hep1
  · have hdegEq : k.sys.maxLogDegree = 25 := by rw [hg.2.2.2.1, hbl3]; rfl
    have hForge' : ∀ s, Forge s →
        DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2 := by
      intro s hs
      have hf := hForge s hs
      unfold v7SdoomedForSys at hf
      simpa only [hbl3, ↓reduceIte] using hf
    exact ⟨hszLe, hwithin.1, hwithin.2.1, Or.inl ⟨hbl3, hmla, hlfp, hq187, hdegEq⟩,
      qrom_soundness_v7_inner_lb3_multi_128 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl3 (by omega) hqpow (by omega) hcap
        hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge',
      qrom_soundness_v7_inner_lb3_multi_128_sub_one k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl3 (by omega) hqpow (by omega) hcap
        hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge'⟩
  · have hdegEq : k.sys.maxLogDegree = 23 := by rw [hg.2.2.2.1, hbl4]; rfl
    have hForge' : ∀ s, Forge s →
        DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2 := by
      intro s hs
      have hf := hForge s hs
      unfold v7SdoomedForSys at hf
      simpa only [show k.sys.fri.logBlowup ≠ 3 by omega, ↓reduceIte] using hf
    exact ⟨hszLe, hwithin.1, hwithin.2.1, Or.inr (Or.inl ⟨hbl4, hmla, hlfp, hq142, hdegEq⟩),
      qrom_soundness_v7_inner_lb4_multi_128 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl4 (by omega) (by omega) hqpow (by omega) hcap
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge',
      qrom_soundness_v7_inner_lb4_multi_128_sub_one k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl4 (by omega) (by omega) hqpow (by omega) hcap
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge'⟩
  · have hdegEq : k.sys.maxLogDegree = 23 := by rw [hg.2.2.2.1, hep1]; rfl
    have hsl137 : 137 ≤ slots := by rw [hep1] at hslots; exact hslots
    have hForge' : ∀ s, Forge s →
        DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
          k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2 := by
      intro s hs
      have hf := hForge s hs
      unfold v7SdoomedForSys at hf
      simpa only [show k.sys.fri.logBlowup ≠ 3 by rw [hep1]; decide, ↓reduceIte] using hf
    exact ⟨hszLe, hwithin.1, hwithin.2.1, Or.inr (Or.inr ⟨hep1, hdegEq⟩),
      qrom_soundness_v7_ep1_q136_128 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hep1 (by omega)
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hsl137 hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge',
      qrom_soundness_v7_ep1_q136_128_sub_one k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hep1 (by omega)
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hsl137 hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge'⟩

/-- **Unconditional Executed Transparent `v7` Multi-Arity 128-Bit PQ QROM-Q1 Composition
(`verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`):**
Identical to `verifyProtocolV7Bytes_qrom128_multi_conditional` WITHOUT the `hRectBudget`
hypothesis — discharged unconditionally for EVERY accepted batch (including arbitrary
heterogeneous multi-shard claim shapes) via `v7BatchPreambleOkWith_rectBudget`! -/
theorem verifyProtocolV7Bytes_qrom128_multi_conditional_uncond
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7Key} (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7InputMmcs.MultiProof v7FriMmcs.MultiProof}
    (hpb : decodeV7ProofBytes proofBytes = some pb)
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    let B := v7BatchBounds k.sys pb.batch.preamble
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    PreOk k.sys B pb.batch.preamble ∧
    RowBudgetOk k.sys B pb.batch.preamble ∧
    ((k.sys.fri.logBlowup = 3 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 187 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 25) ∨
     (k.sys.fri.logBlowup = 4 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 142 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 23) ∨
     (k.sys.fri = v7Ep1Q136MultiFriParams ∧ k.sys.maxLogDegree = 23)) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  have hguards := verifyProtocolV7Bytes_sound_guards hacc
  obtain ⟨_, k', _, pb', hvk', _, hpb', _, _, _, _, _, _, _, _, _, _, _, _, _, hpre', _⟩ := hguards
  rw [hvk] at hvk'
  injection hvk' with hkEq
  subst hkEq
  rw [hpb] at hpb'
  injection hpb' with hpbEq
  subst hpbEq
  exact verifyProtocolV7Bytes_qrom128_multi_conditional hacc hvk hpb
    (v7BatchPreambleOkWith_rectBudget hpre') V hfslots hslots hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

end Ix.Cert.MultiStark.V7PureVerifierSound
