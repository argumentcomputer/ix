import Ix.Cert.Whir.SingleDigestFootprint

/-! # Direct v7 challenger calls on a single digest table

Replay both direct v7 batch initializers, the counter sampler and the
lookup and main challenges using the verifier's full messages. An
eight-word block is queried only when the buffered words run out. The
bounds include rejected samples and exhaustion. These are deterministic
execution facts for every digest table.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain V7Challenger pushDigest64 pushU64LE digest64Words)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR (chFlushWith chSqueezeBlockWith chSampleU64With
  chSampleBaseAuxWith chSampleExt5AuxWith)
open _root_.MultiStark.V7.PureVerifierV7
open private V7ChState V7ChState.mk V7ChState.inner V7ChState.ok
  BatchHashes BatchHashes.mk BatchHashes.init BatchHashes.sampleExt BatchHashes.sampleBits
  v7Challenger v7BatchInit from MultiStark.Modules.V7.PureVerifierV7
open private Direct.batch Direct.sampleBits from Ix.Cert.Whir.SingleDigestDirect

abbrev State := V7ChState
abbrev Obs := Observation Goldilocks GoldilocksExt5 Digest64

def observe (s : State) (o : Obs) := (Direct.challenger concrete).observe s o
def observeAll (s : State) (xs : List Obs) := (Direct.challenger concrete).observeAll s xs
def stateOk (s : State) := V7ChState.ok s

theorem observe_eq (H : Oracle) (s : State) (o : Obs) :
    (Direct.challenger H).observe s o = observe s o := rfl

theorem observeAll_eq (H : Oracle) (s : State) (xs : List Obs) :
    (Direct.challenger H).observeAll s xs = observeAll s xs := by
  unfold observeAll Challenger.observeAll
  exact congrArg (fun f => xs.foldl f s)
    (show (Direct.challenger H).observe = (Direct.challenger concrete).observe from rfl)

theorem ok_eq (H : Oracle) (s : State) : (Direct.challenger H).ok s = stateOk s := rfl

private def flushJob (c : V7Challenger) : Job V7Challenger :=
  if c.pending.size == 0 then .pure c
  else
    let i := c.round + 1
    let msg := pushDigest64 (pushU64LE ByteArray.empty i) c.state ++ c.pending
    .queryBind (query c.absorbDomain msg) fun next =>
      .pure { c with state := next, round := i, pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }

private theorem run_flush (c : V7Challenger) (H : Oracle) :
    (flushJob c).run H = chFlushWith (whir H) c := by
  unfold flushJob chFlushWith
  split <;> rfl

private theorem flush_twice (H : Oracle) (c : V7Challenger) :
    chFlushWith (whir H) (chFlushWith (whir H) c) = chFlushWith (whir H) c := by
  generalize before : chFlushWith (whir H) c = u
  have empty : u.pending.size = 0 := by
    rw [← before, chFlushWith]
    split
    · rename_i h
      exact beq_iff_eq.mp h
    · rfl
  simp only [chFlushWith, empty, beq_self_eq_true, ↓reduceIte]

private def popJob (c : V7Challenger) : Job (V7Challenger × UInt64) :=
  if h : c.outPos < c.outWords.size then
    .pure ({ c with outPos := c.outPos + 1 }, c.outWords[c.outPos])
  else
    let msg := pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr
    .queryBind (query c.squeezeDomain msg) fun d =>
      let ws := digest64Words d
      .pure ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := ws, outPos := 1 }, ws.getD 0 0)

def wordJob (c : V7Challenger) := (flushJob c).bind popJob

theorem run_word (c : V7Challenger) (H : Oracle) :
    (wordJob c).run H = chSampleU64With (whir H) c := by
  rw [wordJob, OracleComp.run_bind, run_flush, chSampleU64With]
  simp only [popJob, chSqueezeBlockWith, flush_twice]
  split <;> rfl

private def baseJob : Nat → V7Challenger → Job (V7Challenger × Option Goldilocks)
  | 0, c => .pure (c, none)
  | n+1, c =>
    (wordJob c).bind fun p =>
      match Goldilocks.ofCanonical? p.2 with
      | none => baseJob n p.1
      | some x => .pure (p.1, some x)

private theorem run_base (n : Nat) (c : V7Challenger) (H : Oracle) :
    (baseJob n c).run H = chSampleBaseAuxWith (whir H) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [baseJob, OracleComp.run_bind, run_word, chSampleBaseAuxWith]
    cases h : chSampleU64With (whir H) c with
    | mk next w =>
      dsimp only
      cases Goldilocks.ofCanonical? w <;> simp only [ih, OracleComp.run_pure]

/-- With a clean state, charge only the eight-word blocks missing after
using every cached word. A pending absorb discards the cache. -/
def wordBudget (c : V7Challenger) (n : Nat) : Nat :=
  if c.pending.size == 0 then (n - (c.outWords.size - c.outPos) + 7) / 8
  else (n + 7) / 8 + 1

private theorem wordBudget_mono (c : V7Challenger) {n m : Nat} (le : n ≤ m) :
    wordBudget c n ≤ wordBudget c m := by
  unfold wordBudget
  split <;> omega

private theorem pop_bound {α : Type} (c : V7Challenger) (empty : c.pending.size = 0)
    (n : Nat) (k : V7Challenger × UInt64 → Job α)
    (rest : ∀ p, (k p).QueryBound (wordBudget p.1 n)) :
    ((popJob c).bind k).QueryBound ((n+1 - (c.outWords.size - c.outPos) + 7) / 8) := by
  unfold popJob
  split
  · rw [OracleComp.pure_bind]
    apply (rest _).mono
    simp only [wordBudget, empty, beq_self_eq_true, ↓reduceIte]
    omega
  · rw [OracleComp.queryBind_bind]
    rw [show (n+1 - (c.outWords.size - c.outPos) + 7) / 8 = n / 8 + 1 by omega]
    intro d
    dsimp only [OracleComp.pure_bind]
    apply (rest _).mono
    have size : (digest64Words d).size = 8 := rfl
    simp only [wordBudget, empty, beq_self_eq_true, ↓reduceIte, size]
    omega

private theorem word_bound {α : Type} (c : V7Challenger)
    (n : Nat) (k : V7Challenger × UInt64 → Job α)
    (rest : ∀ p, (k p).QueryBound (wordBudget p.1 n)) :
    ((wordJob c).bind k).QueryBound (wordBudget c (n+1)) := by
  rw [wordJob, OracleComp.bind_assoc]
  unfold flushJob wordBudget
  split
  · rename_i empty
    exact pop_bound c (beq_iff_eq.mp empty) n k rest
  · rw [OracleComp.queryBind_bind]
    intro d
    dsimp only [OracleComp.pure_bind]
    exact pop_bound _ rfl n k rest

private theorem base_bound {α : Type} (fuel n : Nat) (c : V7Challenger)
    (k : V7Challenger × Option Goldilocks → Job α)
    (rest : ∀ p, (k p).QueryBound (wordBudget p.1 n)) :
    ((baseJob fuel c).bind k).QueryBound (wordBudget c (fuel+n)) := by
  induction fuel generalizing c with
  | zero =>
    rw [Nat.zero_add, baseJob, OracleComp.pure_bind]
    exact rest _
  | succ fuel ih =>
    rw [Nat.succ_add, baseJob, OracleComp.bind_assoc]
    apply word_bound
    intro p
    split
    · exact ih _
    · rw [OracleComp.pure_bind]
      exact (rest _).mono (wordBudget_mono _ (Nat.le_add_left _ _))

private def extJob (c : V7Challenger) : Job (V7Challenger × Option GoldilocksExt5) :=
  (baseJob 64 c).bind fun x0 =>
  (baseJob 64 x0.1).bind fun x1 =>
  (baseJob 64 x1.1).bind fun x2 =>
  (baseJob 64 x2.1).bind fun x3 =>
  (baseJob 64 x3.1).bind fun x4 =>
  .pure (match x0.2, x1.2, x2.2, x3.2, x4.2 with
    | some a, some b, some c, some d, some e => (x4.1, some ⟨a, b, c, d, e⟩)
    | _, _, _, _, _ => (x4.1, none))

private theorem run_ext (c : V7Challenger) (H : Oracle) :
    (extJob c).run H = chSampleExt5AuxWith (whir H) 64 c := by
  simp only [extJob, OracleComp.run_bind, OracleComp.run_pure, run_base, chSampleExt5AuxWith]
  rfl

/-- Five coordinates with at most 64 attempts each use at most forty
counter blocks plus one absorb, including on exhaustion. -/
def extBudget : Nat := 41

private theorem bound_ext (c : V7Challenger) : (extJob c).QueryBound extBudget := by
  have cap : wordBudget c (64 + (64 + (64 + (64 + (64 + 0))))) ≤ extBudget := by
    unfold wordBudget extBudget
    split <;> omega
  apply OracleComp.QueryBound.mono _ cap
  unfold extJob
  apply base_bound 64 (64 + (64 + (64 + (64 + 0))))
  intro a
  apply base_bound 64 (64 + (64 + (64 + 0)))
  intro b
  apply base_bound 64 (64 + (64 + 0))
  intro d
  apply base_bound 64 (64 + 0)
  intro e
  apply base_bound 64 0
  intro f
  exact OracleComp.queryBound_pure _ _

def sampleExtJob (s : State) : Job (GoldilocksExt5 × State) :=
  if !stateOk s then .pure (0, s)
  else (extJob (V7ChState.inner s)).bind fun p =>
    .pure (match p with
      | (c, some e) => (e, V7ChState.mk c true)
      | (c, none) => (0, V7ChState.mk c false))

theorem run_sampleExt (s : State) (H : Oracle) :
    (sampleExtJob s).run H = (Direct.challenger H).sampleExt s := by
  unfold sampleExtJob stateOk
  simp only [Direct.challenger, v7Challenger, Direct.batch]
  split
  · rfl
  · rw [OracleComp.run_bind, run_ext, OracleComp.run_pure]
    generalize chSampleExt5AuxWith (whir H) 64 (V7ChState.inner s) = p
    rcases p with ⟨c, _ | e⟩ <;> rfl

theorem bound_sampleExt (s : State) : (sampleExtJob s).QueryBound extBudget := by
  unfold sampleExtJob
  split
  · exact OracleComp.queryBound_pure _ _
  · exact OracleComp.QueryBound.bind (m := 0) (bound_ext _) (fun _ => OracleComp.queryBound_pure _ _)

def sampleBitsJob (s : State) (bits : Nat) : Job (Nat × State) :=
  if !stateOk s then .pure (0, s)
  else (wordJob (V7ChState.inner s)).bind fun p =>
    let w := if bits == 0 then (0 : UInt64) else p.2 &&& ((1 <<< bits.toUInt64) - 1)
    .pure (w.toNat, V7ChState.mk p.1 true)

theorem run_sampleBits (s : State) (bits : Nat) (H : Oracle) :
    (sampleBitsJob s bits).run H = (Direct.challenger H).sampleBits s bits := by
  unfold sampleBitsJob stateOk
  simp only [Direct.challenger, v7Challenger, Direct.batch, Direct.sampleBits]
  split
  · rfl
  · rw [OracleComp.run_bind, run_word]
    split <;> rfl

theorem bound_sampleBits (s : State) (bits : Nat) :
    (sampleBitsJob s bits).QueryBound 2 := by
  unfold sampleBitsJob
  split
  · exact OracleComp.queryBound_pure _ _
  · have cap : wordBudget (V7ChState.inner s) 1 ≤ 2 := by
      unfold wordBudget
      split <;> omega
    apply OracleComp.QueryBound.mono _ cap
    apply word_bound _ 0
    intro p
    exact OracleComp.queryBound_pure _ _

/-- A valid zero-difficulty witness is accepted without sampling. The
bit-sampling API itself consumes a word even at zero bits. -/
def checkWitnessJob (s : State) (bits : Nat) (witness : Goldilocks) : Job (Bool × State) :=
  if !stateOk s then .pure (false, s)
  else if bits = 0 then .pure (true, s)
  else
    (sampleBitsJob (observe s (.base witness)) bits).bind fun p =>
      .pure (stateOk p.2 && (p.1 == 0), p.2)

theorem run_checkWitness (s : State) (bits : Nat) (witness : Goldilocks) (H : Oracle) :
    (checkWitnessJob s bits witness).run H = (Direct.challenger H).checkWitness s bits witness := by
  by_cases bad : (!stateOk s) = true
  · simp only [checkWitnessJob, Challenger.checkWitness, ok_eq, bad, ↓reduceIte, OracleComp.run_pure]
  · by_cases zero : bits = 0
    · simp only [checkWitnessJob, Challenger.checkWitness, ok_eq, bad, zero, Bool.false_eq_true,
        ↓reduceIte, OracleComp.run_pure]
    · simp only [checkWitnessJob, Challenger.checkWitness, ok_eq, observe_eq, bad, zero,
        Bool.false_eq_true, ↓reduceIte, OracleComp.run_bind, run_sampleBits, OracleComp.run_pure]

theorem bound_checkWitness (s : State) (bits : Nat) (witness : Goldilocks) :
    (checkWitnessJob s bits witness).QueryBound 2 := by
  unfold checkWitnessJob
  split
  · exact OracleComp.queryBound_pure _ _
  · split
    · exact OracleComp.queryBound_pure _ _
    · exact OracleComp.QueryBound.bind (m := 0) (bound_sampleBits _ _)
        (fun _ => OracleComp.queryBound_pure _ _)

/-- Batch initialization hashes the seed with its zero counter and zero
digest. Observing the transcript parameters and key leaves the next absorb pending. -/
private def initJob (seed : ByteArray) (vk : Digest64) (absorb squeeze : Blake2bDomain) :
    Job State :=
  let msg := pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++ seed
  .queryBind (query absorb msg) fun d =>
    let initial : V7Challenger :=
      { absorbDomain := absorb, squeezeDomain := squeeze, state := d, round := 0,
        pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }
    .pure (observeAll (V7ChState.mk initial true) [observeNat 5, observeNat 1, observeNat 3,
      .digest vk])

private theorem run_init (seed : ByteArray) (vk : Digest64) (absorb squeeze : Blake2bDomain)
    (H : Oracle) : (initJob seed vk absorb squeeze).run H =
    v7BatchInit (Direct.batch H) seed vk absorb squeeze := by
  unfold v7BatchInit
  rw [← show Direct.challenger H = v7Challenger (Direct.batch H) from rfl, observeAll_eq]
  rfl

def beginBatchJob (k : DecodedV7Key) : Job State :=
  initJob k.seed k.vkDigest64 .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch

def beginZkBatchJob (k : DecodedV7ZkKey) : Job State :=
  initJob k.seed k.vkDigest64 .v7ZkTranscriptAbsorbBatch .v7ZkTranscriptSqueezeBatch

theorem run_beginBatch (k : DecodedV7Key) (H : Oracle) :
    (beginBatchJob k).run H = Direct.beginBatch H k :=
  run_init _ _ _ _ H

theorem run_beginZkBatch (k : DecodedV7ZkKey) (H : Oracle) :
    (beginZkBatchJob k).run H = Direct.beginZkBatch H k :=
  run_init _ _ _ _ H

theorem bound_beginBatch (k : DecodedV7Key) : (beginBatchJob k).QueryBound 1 :=
  fun _ => OracleComp.queryBound_pure _ _

theorem bound_beginZkBatch (k : DecodedV7ZkKey) : (beginZkBatchJob k).QueryBound 1 :=
  fun _ => OracleComp.queryBound_pure _ _

def lookupJob (s : State) : Job (GoldilocksExt5 × GoldilocksExt5 × State) :=
  (sampleExtJob s).bind fun beta =>
  (sampleExtJob (observe beta.2 (.ext beta.1))).bind fun gamma =>
  .pure (beta.1, gamma.1, observe gamma.2 (.ext gamma.1))

theorem run_lookup (s : State) (H : Oracle) :
    (lookupJob s).run H = lookupChallenges (Direct.challenger H) s := by
  simp only [lookupJob, lookupChallenges, OracleComp.run_bind, run_sampleExt,
    OracleComp.run_pure, observe_eq]

theorem bound_lookup (s : State) : (lookupJob s).QueryBound (2 * extBudget) := by
  rw [two_mul]
  refine OracleComp.QueryBound.bind (bound_sampleExt _) fun _ => ?_
  exact OracleComp.QueryBound.bind (m := 0) (bound_sampleExt _) (fun _ => OracleComp.queryBound_pure _ _)

variable {P Q : Type}

def mainJob (s : State) (proof : Proof Goldilocks GoldilocksExt5 Digest64 P Q) :
    Job (Challenges State GoldilocksExt5) :=
  (sampleExtJob (observeAll s (secondMessage proof))).bind fun alpha =>
  (sampleExtJob (observe alpha.2 (.digest proof.quotientCommit))).bind fun zeta =>
  .pure ⟨alpha.1, zeta.1, zeta.2⟩

theorem run_main (s : State) (proof : Proof Goldilocks GoldilocksExt5 Digest64 P Q) (H : Oracle) :
    (mainJob s proof).run H = mainChallenges (Direct.challenger H) s proof := by
  simp only [mainJob, mainChallenges, OracleComp.run_bind, run_sampleExt,
    OracleComp.run_pure, observe_eq, observeAll_eq]

theorem bound_main (s : State) (proof : Proof Goldilocks GoldilocksExt5 Digest64 P Q) :
    (mainJob s proof).QueryBound (2 * extBudget) := by
  rw [two_mul]
  refine OracleComp.QueryBound.bind (bound_sampleExt _) fun _ => ?_
  exact OracleComp.QueryBound.bind (m := 0) (bound_sampleExt _) (fun _ => OracleComp.queryBound_pure _ _)

/-- A single 64-bit draw costs no query on cache hit, one on refill and two
when the transcript must first absorb pending observations. -/
theorem word_footprint (c : V7Challenger) (H : Oracle) :
    let log := calls H (wordJob c)
    Covers H (fun G => chSampleU64With (whir G) c) log ∧
      log.length = wordBudget c 1 := by
  refine ⟨covers H _ (run_word c), ?_⟩
  simp only [wordJob, calls_bind, flushJob, wordBudget]
  split
  · simp only [calls, OracleComp.run_pure, popJob]
    by_cases cached : c.outPos < c.outWords.size <;>
      simp only [cached, ↓reduceDIte, calls, List.length_append, List.length_nil, List.length_cons] <;>
      omega
  · rfl

theorem sampleExt_footprint (s : State) (H : Oracle) :
    let log := calls H (sampleExtJob s)
    Covers H (fun G => (Direct.challenger G).sampleExt s) log ∧ log.length ≤ extBudget :=
  ⟨covers H _ (run_sampleExt s), length_le (bound_sampleExt s)⟩

theorem sampleBits_footprint (s : State) (bits : Nat) (H : Oracle) :
    let log := calls H (sampleBitsJob s bits)
    Covers H (fun G => (Direct.challenger G).sampleBits s bits) log ∧ log.length ≤ 2 :=
  ⟨covers H _ (run_sampleBits s bits), length_le (bound_sampleBits s bits)⟩

theorem checkWitness_footprint (s : State) (bits : Nat) (witness : Goldilocks) (H : Oracle) :
    let log := calls H (checkWitnessJob s bits witness)
    Covers H (fun G => (Direct.challenger G).checkWitness s bits witness) log ∧ log.length ≤ 2 :=
  ⟨covers H _ (run_checkWitness s bits witness), length_le (bound_checkWitness s bits witness)⟩

/-- Fail closed before checking even a zero-difficulty witness. A failed
sampler never causes a new oracle call in any of the three entry points. -/
theorem failed_state (s : State) (bits : Nat) (witness : Goldilocks) (H : Oracle)
    (bad : stateOk s = false) :
    (Direct.challenger H).sampleExt s = (0, s) ∧
    (Direct.challenger H).sampleBits s bits = (0, s) ∧
    (Direct.challenger H).checkWitness s bits witness = (false, s) ∧
    calls H (sampleExtJob s) = [] ∧ calls H (sampleBitsJob s bits) = [] ∧
    calls H (checkWitnessJob s bits witness) = [] := by
  rw [← run_sampleExt, ← run_sampleBits, ← run_checkWitness]
  simp only [sampleExtJob, sampleBitsJob, checkWitnessJob, bad, Bool.not_false, ↓reduceIte,
    OracleComp.run_pure, calls, and_self]

theorem zero_difficulty (s : State) (witness : Goldilocks) (H : Oracle)
    (ok : stateOk s = true) :
    (Direct.challenger H).checkWitness s 0 witness = (true, s) ∧
    calls H (checkWitnessJob s 0 witness) = [] := by
  rw [← run_checkWitness]
  simp only [checkWitnessJob, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    OracleComp.run_pure, calls, and_self]

/-- A healthy state with no pending input and exactly `n` unused squeeze words. -/
def Buffered (s : State) (n : Nat) : Prop :=
  stateOk s = true ∧ (V7ChState.inner s).pending.size = 0 ∧
  (V7ChState.inner s).outWords.size - (V7ChState.inner s).outPos = n

private theorem observed_base (s : State) (x : Goldilocks) (ok : stateOk s = true) :
    observe s (.base x) = V7ChState.mk ((V7ChState.inner s).observeBase x) true := by
  unfold stateOk at ok
  simp only [observe, Direct.challenger, v7Challenger, ok, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]

private theorem pending_base (c : V7Challenger) (x : Goldilocks) :
    ((c.observeBase x).pending.size == 0) = false := by
  have size : (x.pushBytes ByteArray.empty).size = 8 := rfl
  simp only [V7Challenger.observeBase, V7Challenger.observeBytes, ByteArray.size_append, size]
  exact beq_false_of_ne (by omega)

/-- Any positive difficulty, including 28, forces exactly one absorb of
the witness and one fresh squeeze. Even if the witness does not pass, seven
words of this squeeze remain available to the sampler. -/
theorem positive_difficulty_buffered (s : State) (bits : Nat) (witness : Goldilocks) (H : Oracle)
    (ok : stateOk s = true) (nz : bits ≠ 0) :
    (calls H (checkWitnessJob s bits witness)).length = 2 ∧
    Buffered ((Direct.challenger H).checkWitness s bits witness).2 7 := by
  rw [← run_checkWitness]
  simp only [checkWitnessJob, ok, nz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    observed_base s witness ok]
  simp only [sampleBitsJob, stateOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    wordJob, flushJob, pending_base]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem positive_difficulty (s : State) (bits : Nat) (witness : Goldilocks) (H : Oracle)
    (ok : stateOk s = true) (nz : bits ≠ 0) :
    (calls H (checkWitnessJob s bits witness)).length = 2 :=
  (positive_difficulty_buffered s bits witness H ok nz).1

/-- Without intervening observations each call spends one word, including
a zero-width index. Refill only when the cache is empty. -/
theorem buffered_step (s : State) (bits n : Nat) (H : Oracle) (buf : Buffered s n) :
    let q := (calls H (sampleBitsJob s bits)).length
    q = (if n = 0 then 1 else 0) ∧
    Buffered ((Direct.challenger H).sampleBits s bits).2 (n + 8 * q - 1) := by
  obtain ⟨ok, empty, size⟩ := buf
  rw [← run_sampleBits]
  simp only [sampleBitsJob, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, wordJob, flushJob,
    empty, beq_self_eq_true, OracleComp.pure_bind, popJob]
  by_cases h : (V7ChState.inner s).outPos < (V7ChState.inner s).outWords.size
  · have nz : n ≠ 0 := by omega
    simp only [h, ↓reduceDIte, nz, ↓reduceIte, OracleComp.pure_bind, calls, List.length_nil,
      OracleComp.run_pure]
    refine ⟨trivial, rfl, empty, ?_⟩
    dsimp only
    omega
  · have z : n = 0 := by omega
    simp only [h, ↓reduceDIte, z, ↓reduceIte]
    exact ⟨rfl, rfl, empty, rfl⟩

theorem beginBatch_footprint (k : DecodedV7Key) (H : Oracle) :
    let log := calls H (beginBatchJob k)
    let x := query .v7TranscriptAbsorbBatch
      (pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++ k.seed)
    Covers H (fun G => Direct.beginBatch G k) log ∧ log = [(x, H x)] :=
  ⟨covers H _ (run_beginBatch k), rfl⟩

theorem beginZkBatch_footprint (k : DecodedV7ZkKey) (H : Oracle) :
    let log := calls H (beginZkBatchJob k)
    let x := query .v7ZkTranscriptAbsorbBatch
      (pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++ k.seed)
    Covers H (fun G => Direct.beginZkBatch G k) log ∧ log = [(x, H x)] :=
  ⟨covers H _ (run_beginZkBatch k), rfl⟩

theorem lookup_footprint (s : State) (H : Oracle) :
    let log := calls H (lookupJob s)
    Covers H (fun G => lookupChallenges (Direct.challenger G) s) log ∧ log.length ≤ 82 :=
  ⟨covers H _ (run_lookup s), length_le (bound_lookup s)⟩

theorem main_footprint (s : State) (proof : Proof Goldilocks GoldilocksExt5 Digest64 P Q)
    (H : Oracle) :
    let log := calls H (mainJob s proof)
    Covers H (fun G => mainChallenges (Direct.challenger G) s proof) log ∧ log.length ≤ 82 :=
  ⟨covers H _ (run_main s proof), length_le (bound_main s proof)⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.word_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms word_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.sampleExt_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleExt_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.sampleBits_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBits_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.checkWitness_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkWitness_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.failed_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms failed_state

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.zero_difficulty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_difficulty

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.beginBatch_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms beginBatch_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.beginZkBatch_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms beginZkBatch_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.lookup_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookup_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.main_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.positive_difficulty_buffered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_difficulty_buffered

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.positive_difficulty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_difficulty

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.buffered_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buffered_step

end Ix.Cert.Whir.SingleDigest.Footprint
