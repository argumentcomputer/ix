import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight

set_option autoImplicit false

/-! # Two accepted batches in one experiment

A statement about two proofs (a `binding` proof and a typing proof, `IxVM.Consistency.ComposedSpec`)
needs both to be accepted in one run of the random-oracle experiment. CertiFRI's soundness
theorems bound one verification: the experiment `byteExperiment verifyM (keyedAdversary k sys T
adv) attempt` generates the key from the fixed traces `T`, runs the adversary on its bytes, then
runs the verifier once on `attempt` of the adversary's output.

The two-batch experiment (`twoBatchExperiment`) generates the key, runs the adversary, verifies
its first batch (`outB`), then verifies its second batch (`outA`), all against one oracle. Both
verifications are of the bytes of the generated key `keyWith k d`.

`prob_twoBatch_le` bounds the probability that either verification accepts a batch whose decoded
preamble fails a statement `S`, given CertiFRI's single-verification bound `ε` for every
adversary:

* the second verification is the single verification of the adversary that verifies the first
  batch itself (`advThenVerify`), with `N_V` more queries and transcript load at most
  `N_V · (S + 1)` more;
* the first verification is a prefix of the experiment: the event that it accepts after the
  whole experiment implies the event that it accepts after the prefix, because every oracle that
  agrees with the final log agrees with the log of the prefix (`prob_bind_le_prob`).

So the probability is at most `ε Q W + ε (Q + N_V) (W + N_V (S + 1))`.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)

/-- The root the key bytes `vk` commit to: the first root of the commitment of the decoded key,
`default` if there is none. -/
def rootOfKeyBytes (vk : ByteArray) : Digest :=
  match decodeKey vk with
  | some k => match k.preprocessedCommit with
    | some cs => cs.getD 0 default
    | none => default
  | none => default

theorem rootOfKeyBytes_keyWith {k : Key}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k d)) = some (keyWith k d)) (d : Digest) :
    rootOfKeyBytes (encodeKey (keyWith k d)) = d := by
  unfold rootOfKeyBytes
  rw [hdec d]
  simp [keyWith]

/-- The adversary `adv` followed by the verification `verifyM` of its batch `bat a` for the key
bytes it received. -/
def advThenVerify {A : Type} (verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool)
    (adv : ByteArray → OracleComp ByteAns A) (bat : A → Wire.PinnedBatch) (vk : ByteArray) :
    OracleComp ByteAns (A × Bool) :=
  (adv vk).bind fun a => (verifyM (rootOfKeyBytes vk, bat a)).bind fun b => .pure (a, b)

/-- **The two-batch experiment**: generate the key from `T`, run `adv` on its bytes, verify the
batch of `outB`, then verify the batch of `outA`, for the generated key. Its outcome is
`((d, (a, bB)), bA)`: the generated root, the adversary's output and the two verdicts. -/
noncomputable def twoBatchExperiment {A : Type}
    (verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool) (k : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (adv : ByteArray → OracleComp ByteAns A)
    (outB outA : A → ByteArray × ByteArray × ByteArray) :
    OracleComp ByteAns ((Digest × (A × Bool)) × Bool) :=
  byteExperiment verifyM
    (keyedAdversary k sys T (advThenVerify verifyM adv fun a => pinnedBatchOf (outB a).2.2))
    fun p => (p.1, pinnedBatchOf (outA p.2.1).2.2)

/-- The two-batch experiment is the single experiment for `outB` followed by the verification of
the batch of `outA`. -/
theorem twoBatchExperiment_eq {A : Type}
    (verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool) {k : Key}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (adv : ByteArray → OracleComp ByteAns A)
    (outB outA : A → ByteArray × ByteArray × ByteArray) :
    twoBatchExperiment verifyM k sys T adv outB outA =
      (byteExperiment verifyM (keyedAdversary k sys T adv)
          fun p => (p.1, pinnedBatchOf (outB p.2).2.2)).bind fun r =>
        (verifyM (r.1.1, pinnedBatchOf (outA r.1.2).2.2)).bind fun b =>
          .pure ((r.1.1, (r.1.2, r.2)), b) := by
  simp only [twoBatchExperiment, byteExperiment, keyedAdversary, advThenVerify, OracleComp.bind_assoc,
    OracleComp.pure_bind, rootOfKeyBytes_keyWith hdec]

/-- **Two verifications, one experiment.** Let `ε Q W` bound, for every adversary with at most
`Q` queries and transcript load at most `W` on every key, the probability that the single
verification accepts the generated key with the adversary's output while the decoded preamble
fails `S`. In the two-batch experiment, the probability that the first or the second
verification accepts while the preamble of its batch fails `S` is at most
`ε Q W + ε (Q + N_V) (W + N_V · (S + 1))`, `N_V` the query bound of the verifier. -/
theorem prob_twoBatch_le {A : Type}
    {verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool} {NV S₀ : ℕ}
    (hNV : ∀ a, (verifyM a).QueryBound NV)
    {k : Key} (hdec : ∀ d, decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (V : (DomainSep.KeyedInput → Digest) → ByteArray → ByteArray → ByteArray → ByteArray → Bool)
    (Stmt : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest → Prop) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ (A' : Type) (adv' : ByteArray → OracleComp ByteAns A') (Q W : ℕ),
      (∀ vk, (adv' vk).QueryBound Q) →
      (∀ vk, (adv' vk).QueryCost (transcriptLoad .v6Batch (S₀ + 1)) W) →
      ∀ output : A' → ByteArray × ByteArray × ByteArray,
        prob (fun out l =>
            (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
              V G (encodeKey (keyWith k out.1.1)) (output out.1.2).1 (output out.1.2).2.1
                (output out.1.2).2.2 = true) ∧
            ¬ Stmt (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
          (byteExperiment verifyM (keyedAdversary k sys T adv')
            fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤ ε Q W)
    (adv : ByteArray → OracleComp ByteAns A) {Q W : ℕ}
    (hQ : ∀ vk, (adv vk).QueryBound Q)
    (hW : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (S₀ + 1)) W)
    (outB outA : A → ByteArray × ByteArray × ByteArray) :
    prob (fun out l =>
        ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            V G (encodeKey (keyWith k out.1.1)) (outB out.1.2.1).1 (outB out.1.2.1).2.1
              (outB out.1.2.1).2.2 = true) ∧
          ¬ Stmt (pinnedBatchOf (outB out.1.2.1).2.2).batch.preamble) ∨
        ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            V G (encodeKey (keyWith k out.1.1)) (outA out.1.2.1).1 (outA out.1.2.1).2.1
              (outA out.1.2.1).2.2 = true) ∧
          ¬ Stmt (pinnedBatchOf (outA out.1.2.1).2.2).batch.preamble))
      (twoBatchExperiment verifyM k sys T adv outB outA) [] ≤
      ε Q W + ε (Q + NV) (W + NV * (S₀ + 1)) := by
  refine (prob_or_le _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [twoBatchExperiment_eq verifyM hdec sys T adv outB outA]
    refine (prob_bind_le_prob ?_).trans (hε A adv Q W hQ hW outB)
    intro r l' b l'' _ hg hE
    obtain ⟨⟨G, hG, hV⟩, hS⟩ := hE
    obtain ⟨b', l₁, hv, hpure⟩ := outcome_bind.mp hg
    obtain ⟨rfl, rfl⟩ := hpure
    refine ⟨⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hv.prefix), hV⟩, hS⟩
  · have hQ' : ∀ vk, (advThenVerify verifyM adv (fun a => pinnedBatchOf (outB a).2.2) vk).QueryBound
        (Q + NV) := fun vk =>
      (hQ vk).bind fun a => ((hNV _).bind fun _ => queryBound_pure _ 0).mono (by omega)
    have hW' : ∀ vk, (advThenVerify verifyM adv (fun a => pinnedBatchOf (outB a).2.2) vk).QueryCost
        (transcriptLoad .v6Batch (S₀ + 1)) (W + NV * (S₀ + 1)) := fun vk =>
      (hW vk).bind fun a =>
        ((((hNV _).queryCost (transcriptLoad_le .v6Batch (S₀ + 1))).bind
          fun _ => queryCost_pure _ 0).mono (by omega))
    exact hε (A × Bool) (advThenVerify verifyM adv fun a => pinnedBatchOf (outB a).2.2)
      (Q + NV) (W + NV * (S₀ + 1)) hQ' hW' (fun p => outA p.1)

end Ix.Cert.IxVMBridge
