import Ix.Cert.Whir.SingleDigestReplay
import Ix.Cert.Whir.SingleDigestChallenger

/-! # Replay of a successful pinned batch from its actual challenge and opening results

One initial transcript fixes z₀, β, γ and the state at the start of the
shard loop. Each shard then determines its own main challenges and calls
the multi-arity opening verifier. All other checks are independent of
the oracle once the decoded key, proof and those results are fixed.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64 prunedMmcs)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.Merkle.Blake2b8Way (baseRowBytes ext5RowBytes saltedBaseRowBytes saltedExt5RowBytes)
open Ix.Cert.MultiStark.V7PureVerifier (ixV7RomPolicy)
open Ix.Cert.MultiStark.V7PureVerifierSound (meetsCdhz25FloorFri_cases)
open Direct (TransparentBatch HiddenBatch TransparentPath HiddenPath)
open _root_.MultiStark.V7.PureVerifierV7
open private BatchHashes BatchHashes.base BatchHashes.ext BatchHashes.zkBase BatchHashes.zkExt
  V7ChState v7Challenger verifyBatchPinnedZk openingClaimsPinnedZk
  verifyProtocolV7DecodedWith verifyProtocolV7ZkDecodedWith
  from MultiStark.Modules.V7.PureVerifierV7

open private Direct.batch from Ix.Cert.Whir.SingleDigestDirect

namespace Batch

abbrev Prefix := (GoldilocksExt5 × V7ChState) × (GoldilocksExt5 × GoldilocksExt5 × V7ChState)
abbrev Result := Challenges V7ChState GoldilocksExt5 × Bool

private def first {P : Type} (hs : BatchHashes) (init : V7ChState)
    (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Prefix :=
  let chal := v7Challenger hs
  let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
  (z0, lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned)))

private def plainStep (hs : BatchHashes) (k : DecodedV7Key)
    (ctx : Prefix) (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath) : Result :=
  let chal := v7Challenger hs
  let ch := mainChallenges chal (chal.observe ctx.2.2.2 (observeNat i)) proof
  let claims := openingClaimsPinned k.sys proof ch.zeta ctx.1.1 pins
  (ch, verifyClaimsFromTensorMultiArity (prunedMmcs (BatchHashes.base hs))
    (prunedMmcs (BatchHashes.ext hs)) chal ch.state k.sys.fri claims proof.openingProof)

private def hiddenStep (hs : BatchHashes) (k : DecodedV7ZkKey)
    (ctx : Prefix) (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath) : Result :=
  let chal := v7Challenger hs
  let ch := mainChallenges chal (chal.observe ctx.2.2.2 (observeNat i)) proof
  let claims := openingClaimsPinnedZk k.sys proof ch.zeta ctx.1.1 pins
  (ch, verifyClaimsFromTensorMultiArity (hidingMmcs (prunedMmcs (BatchHashes.zkBase hs)))
    (hidingMmcs (prunedMmcs (BatchHashes.zkExt hs))) chal
      ch.state k.sys.fri claims proof.openingProof)

variable {a b : BatchHashes} {s t : V7ChState}

private theorem plain_recheck {k : DecodedV7Key} {pb : TransparentBatch}
    (start : first a s k.sys pb = first b t k.sys pb)
    (steps : ∀ pair i, (pair, i) ∈
        (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        plainStep a k (first b t k.sys pb) (pb.pinned.getD i #[]) i pair.2 =
        plainStep b k (first b t k.sys pb) (pb.pinned.getD i #[]) i pair.2)
    (verified : verifyBatchPinned true (prunedMmcs (BatchHashes.base b))
      (prunedMmcs (BatchHashes.ext b)) (v7Challenger b) t k.sys pb = true) :
    verifyBatchPinned true (prunedMmcs (BatchHashes.base a))
      (prunedMmcs (BatchHashes.ext a)) (v7Challenger a) s k.sys pb = true := by
  simp only [first] at start
  obtain ⟨z, lc⟩ := Prod.mk.inj start
  simp only [verifyBatchPinned, Bool.and_eq_true] at verified ⊢
  rw [lc, z]
  refine ⟨verified.1, ⟨verified.2.1.1, List.all_eq_true.mpr ?_⟩, verified.2.2⟩
  rintro ⟨pair, i⟩ occurs
  have step := steps pair i occurs
  simp only [plainStep, first] at step
  obtain ⟨ch, check⟩ := Prod.mk.inj step
  simp only [shardOkPinned, checkAfterChallengesPinned, ↓reduceIte]
  erw [check, ch]
  exact List.all_eq_true.mp verified.2.1.2 (pair, i) occurs

private theorem hidden_recheck {k : DecodedV7ZkKey} {pb : HiddenBatch}
    (start : first a s k.sys pb = first b t k.sys pb)
    (steps : ∀ pair i, (pair, i) ∈
        (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        hiddenStep a k (first b t k.sys pb) (pb.pinned.getD i #[]) i pair.2 =
        hiddenStep b k (first b t k.sys pb) (pb.pinned.getD i #[]) i pair.2)
    (verified : verifyBatchPinnedZk b true k.hidingParams t k.sys pb = true) :
    verifyBatchPinnedZk a true k.hidingParams s k.sys pb = true := by
  simp only [first] at start
  obtain ⟨z, lc⟩ := Prod.mk.inj start
  simp only [verifyBatchPinnedZk, Bool.and_eq_true, ↓reduceIte] at verified ⊢
  rw [lc, z]
  refine ⟨verified.1, verified.2.1, ⟨verified.2.2.1.1, List.all_eq_true.mpr ?_⟩, verified.2.2.2⟩
  rintro ⟨pair, i⟩ occurs
  have step := steps pair i occurs
  simp only [hiddenStep, first] at step
  obtain ⟨ch, check⟩ := Prod.mk.inj step
  dsimp only
  erw [check, ch]
  exact List.all_eq_true.mp verified.2.2.1.2 (pair, i) occurs

/-- The checked direct challenger, with its bounded rejection sampler. -/
def sampling : Sampling State where
  chal := Direct.challenger
  observe := observe
  observeAll := observeAll
  ext := sampleExtJob
  bits := sampleBitsJob
  witness := checkWitnessJob
  extBudget := extBudget
  observe_eq := observe_eq
  observeAll_eq := observeAll_eq
  run_ext := run_sampleExt
  run_bits := run_sampleBits
  run_witness := run_checkWitness
  bound_ext := bound_sampleExt
  bound_bits := bound_sampleBits
  bound_witness := bound_checkWitness

variable {P : Type}

def prefixJob (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Job Prefix :=
  init.bind fun start =>
    (sampleExtJob (observeAll start (batchFirstMessage sys pb.batch.preamble))).bind fun z0 =>
      (lookupJob (observeAll z0.2 (pinnedMessage pb.pinned))).bind fun lc =>
        .pure (z0, lc)

private theorem run_prefix (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (H : Oracle) :
    (prefixJob init sys pb).run H = first (Direct.batch H) (init.run H) sys pb := by
  simp only [prefixJob, OracleComp.run_bind, run_sampleExt, run_lookup, OracleComp.run_pure]
  unfold first
  rw [← show Direct.challenger H = v7Challenger (Direct.batch H) from rfl]
  simp only [observeAll_eq]

def plainJob (k : DecodedV7Key) (ctx : Prefix) (pins : Array (Array GoldilocksExt5))
    (i : Nat) (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath) :
    Job Result :=
  (mainJob (observe ctx.2.2.2 (observeNat i)) proof).bind fun ch =>
    let claims := openingClaimsPinned k.sys proof ch.zeta ctx.1.1 pins
    (claimsJob sampling (transparent baseRowBytes) (transparent ext5RowBytes)
      ch.state k.sys.fri claims proof.openingProof).bind fun ok =>
        .pure (ch, ok)

def hiddenJob (k : DecodedV7ZkKey) (ctx : Prefix) (pins : Array (Array GoldilocksExt5))
    (i : Nat) (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath) :
    Job Result :=
  (mainJob (observe ctx.2.2.2 (observeNat i)) proof).bind fun ch =>
    let claims := openingClaimsPinnedZk k.sys proof ch.zeta ctx.1.1 pins
    (claimsJob sampling (salted saltedBaseRowBytes) (salted saltedExt5RowBytes)
      ch.state k.sys.fri claims proof.openingProof).bind fun ok =>
        .pure (ch, ok)

private theorem run_plain (k : DecodedV7Key) (ctx : Prefix) (pins : Array (Array GoldilocksExt5))
    (i : Nat) (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath)
    (H : Oracle) : (plainJob k ctx pins i proof).run H =
      plainStep (Direct.batch H) k ctx pins i proof := by
  simp only [plainJob, OracleComp.run_bind, run_main, run_claims, OracleComp.run_pure]
  unfold plainStep
  simp only [← show Direct.challenger H = v7Challenger (Direct.batch H) from rfl, observe_eq]
  rfl

private theorem run_hidden (k : DecodedV7ZkKey) (ctx : Prefix) (pins : Array (Array GoldilocksExt5))
    (i : Nat) (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath)
    (H : Oracle) : (hiddenJob k ctx pins i proof).run H =
      hiddenStep (Direct.batch H) k ctx pins i proof := by
  simp only [hiddenJob, OracleComp.run_bind, run_main, run_claims, OracleComp.run_pure]
  unfold hiddenStep
  simp only [← show Direct.challenger H = v7Challenger (Direct.batch H) from rfl, observe_eq]
  rfl

abbrev Step (P : Type) := Prefix → Array (Array GoldilocksExt5) → Nat →
  Proof Goldilocks GoldilocksExt5 Digest64 P P → Job Result

/-- Follow the shared draws once, then the verifier's zipped shard loop
in order. Successful batches visit every iteration and each opening check. -/
def records (H : Oracle) (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (step : Step P) : List Entry :=
  let head := prefixJob init sys pb
  let shards := (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx
  calls H head ++ shards.flatMap fun (pair, i) =>
    calls H (step (head.run H) (pb.pinned.getD i #[]) i pair.2)

private theorem records_valid (H : Oracle) (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (step : Step P) :
    Agrees H (records H init sys pb step) := by
  intro e he
  rcases List.mem_append.mp he with firstCall | shardCall
  · exact valid H _ e firstCall
  · obtain ⟨⟨pair,i⟩, _, call⟩ := List.mem_flatMap.mp shardCall
    exact valid H _ e call

private theorem records_replay {H G : Oracle} {init : Job State} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P} {step : Step P}
    (h : Agrees G (records H init sys pb step)) :
    first (Direct.batch G) (init.run G) sys pb = first (Direct.batch H) (init.run H) sys pb ∧
    ∀ pair i, (pair, i) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
      let ctx := first (Direct.batch H) (init.run H) sys pb
      let job := step ctx (pb.pinned.getD i #[]) i pair.2
      job.run G = job.run H := by
  constructor
  · rw [← run_prefix, ← run_prefix]
    exact (replay _ fun e he => h e (List.mem_append_left _ he)).1
  · intro pair i occurs
    dsimp only
    rw [← run_prefix]
    refine (replay _ fun e he => h e (List.mem_append_right _ ?_)).1
    exact List.mem_flatMap.mpr ⟨(pair, i), occurs, he⟩

private theorem plain_preserved {H G : Oracle} {k : DecodedV7Key} {pb : TransparentBatch}
    (h : Agrees G (records H (beginBatchJob k) k.sys pb (plainJob k)))
    (ok : verifyBatchPinned true (Direct.inputMmcs H) (Direct.friMmcs H)
      (Direct.challenger H) (Direct.beginBatch H k) k.sys pb = true) :
    verifyBatchPinned true (Direct.inputMmcs G) (Direct.friMmcs G)
      (Direct.challenger G) (Direct.beginBatch G k) k.sys pb = true := by
  obtain ⟨head, steps⟩ := records_replay h
  rw [run_beginBatch, run_beginBatch] at head
  refine plain_recheck (k := k) head ?_ ok
  intro pair i occurs
  have result := steps pair i occurs
  dsimp only at result
  rw [run_beginBatch, run_plain, run_plain] at result
  exact result

private theorem hidden_preserved {H G : Oracle} {k : DecodedV7ZkKey} {pb : HiddenBatch}
    (h : Agrees G (records H (beginZkBatchJob k) k.sys pb (hiddenJob k)))
    (ok : verifyBatchPinnedZk (Direct.batch H) true k.hidingParams
      (Direct.beginZkBatch H k) k.sys pb = true) :
    verifyBatchPinnedZk (Direct.batch G) true k.hidingParams
      (Direct.beginZkBatch G k) k.sys pb = true := by
  obtain ⟨head, steps⟩ := records_replay h
  rw [run_beginZkBatch, run_beginZkBatch] at head
  refine hidden_recheck (k := k) head ?_ ok
  intro pair i occurs
  have result := steps pair i occurs
  dsimp only at result
  erw [run_beginZkBatch, run_hidden, run_hidden] at result
  exact result

end Batch

/-- Actual body calls on a successful transparent run. -/
def checkCalls (H : Oracle) (k : DecodedV7Key) (body : ByteArray) : List Entry :=
  match decodeV7ProofBytes body with
  | none => []
  | some pb => Batch.records H (beginBatchJob k) k.sys pb (Batch.plainJob k)

/-- Actual body calls on a successful hiding run. -/
def checkZkCalls (H : Oracle) (k : DecodedV7ZkKey) (body : ByteArray) : List Entry :=
  match decodeV7ZkProofBytes body with
  | none => []
  | some pb => Batch.records H (beginZkBatchJob k) k.sys pb (Batch.hiddenJob k)

variable {H : Oracle} {rows : Array (Array Goldilocks)} {body : ByteArray}

/-- An accepted F9 00 envelope supplies both premises by Direct.accepted_floor
and Direct.accepted. The replay covers all challenge and opening queries. -/
theorem covers_check {k : DecodedV7Key}
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true)
    (ok : Direct.check H k rows body = true) :
    Covers H (fun G => Direct.check G k rows body) (checkCalls H k body) := by
  have multi := decide_eq_true (meetsCdhz25FloorFri_cases floor).2.2.2.2.1
  unfold checkCalls
  cases read : decodeV7ProofBytes body with
  | none =>
    unfold Direct.check verifyProtocolV7DecodedWith at ok
    erw [read] at ok
    cases ok
  | some pb =>
    refine ⟨Batch.records_valid _ _ _ _ _, ?_⟩
    intro G agree
    dsimp only
    rw [ok]
    unfold Direct.check verifyProtocolV7DecodedWith at ok ⊢
    erw [read] at ok ⊢
    simp only [multi, Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, Batch.plain_preserved (k := k) (pb := pb) agree ok.2⟩

/-- The same guarantee for the actual F9 02 batch, including all salt
lookups and both hiding commitment hashers. -/
theorem covers_checkZk {k : DecodedV7ZkKey}
    (floor : meetsCdhz25FloorFri 0 k.sys.fri = true)
    (ok : Direct.checkZk H k rows body = true) :
    Covers H (fun G => Direct.checkZk G k rows body) (checkZkCalls H k body) := by
  have multi := decide_eq_true (meetsCdhz25FloorFri_cases floor).2.2.2.2.1
  unfold checkZkCalls
  cases read : decodeV7ZkProofBytes body with
  | none =>
    unfold Direct.checkZk verifyProtocolV7ZkDecodedWith at ok
    rw [read] at ok
    cases ok
  | some pb =>
    refine ⟨Batch.records_valid _ _ _ _ _, ?_⟩
    intro G agree
    dsimp only
    rw [ok]
    unfold Direct.checkZk verifyProtocolV7ZkDecodedWith at ok ⊢
    rw [read] at ok ⊢
    simp only [multi, Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, Batch.hidden_preserved (k := k) (pb := pb) agree ok.2⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.covers_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covers_check

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.covers_checkZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covers_checkZk

end Footprint
end Ix.Cert.Whir.SingleDigest
