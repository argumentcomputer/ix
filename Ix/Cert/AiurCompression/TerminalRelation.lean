import Aiur.Plonk.Scs
import Ix.Cert.AiurCompression.StatementBinding
import Ix.Cert.Crypto.Extraction

/-! # The shipped terminal contract: self-contained `verify_v1` over `ix-aiur-scs-v1` PLONK

The native terminal (`crates/proof-compression/src/aiur_backend/stages/terminal.rs`) proves the
Aiur entry `CompressFinalNarrow::verify_v1` (default) or `CompressFinal::verify_v1` and refuses
every circuit with deferred outputs (`scs.outputs != 0`) and both accumulator entries. Those
entries take two field arguments and return `()`: the BN254 pairing of the folded KZG
accumulator is checked inside the circuit (`BN254Pairing::check_chunks`), so the PLONK
statement consists of exactly two public inputs and nothing else.

The verifier (`l3_verifier.rs`, `verify_l3_proof_from_root_claims`; on chain
`IxL3PlonkVerifier.sol`) recomputes the 32-byte terminal statement digest `S` from pinned keys
and the claim, splits it as `stmt_low = u128::from_le_bytes(S[0..16])`,
`stmt_high = u128::from_le_bytes(S[16..32])` (`derive_l3_public_limbs`), and runs the native
PLONK + BSB22 verifier (`plonk/native/verifier.rs`) on `[stmt_low, stmt_high]` against a
verifying key pinned by SHA-256.

This module states that contract:

* `terminalPublicLimbs S` is the Rust split, and `terminalPublicLimbs_eq_packU32WordsToLimbs`
  shows it equals the limb packing used by the stage programs (`packU32WordsToLimbs` of the
  little-endian `u32` words of `S`); `StatementPolicy.terminalDigest` is `S` as a function of
  the statement policy, root key pin and root claims, and its limbs are
  `StatementPolicy.terminalLimbs`.
* `AiurScsTerminalSpec` is the shipped circuit shape (two publics, no output wires, one of the
  two `verify_v1` entries).
* `terminalKsSpec` is the PLONK + BSB22 argument for that circuit as a `KsSpec`: the statement
  is `S`, the verifier is the native verifier run on `terminalPublics S`, and the relation is
  satisfaction of the SCS with the BSB22 challenge wire equal to the hash-to-field of the
  committed values. `PlonkBsb22KnowledgeSound` is the named heuristic assumption that this
  argument, with its concrete SHA-256 transcript, is knowledge sound against an adversary
  class.
* `aiur_scs_terminal_binds_statement` (deterministic): a satisfying assignment carries the two
  limbs of `S` on wires `0` and `1`, and the limbs determine `S`.
* `aiur_scs_terminal_sound` (probabilistic): under `PlonkBsb22KnowledgeSound` for an adversary
  class `𝒜` and error `ε`, an accepted terminal proof for `S` comes with a satisfying
  assignment whose public wires are the limbs of `S`, except with probability `ε`.

The deferred-output model (`OuterRelation.lean`, `aiur_scs_outer_sound`) is kept for the
modules that still depend on it; it describes a contract the shipped code refuses.
-/

namespace Ix.Cert.AiurCompression

open Ix.Cert.Compression.Foreign
open Ix.Cert.Crypto

/-! ## The public statement split -/

/-- `u128::from_le_bytes(bs[off .. off + n])` for `n ≤ 16`, with missing bytes read as zero. -/
def leBytesNat (bs : List UInt8) (off n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, (bs.getD (off + i) 0).toNat * 256 ^ i

/-- `derive_l3_public_limbs` (`l3_verifier.rs`): the two little-endian 128-bit halves of the
32-byte terminal statement digest. -/
def terminalPublicLimbs (S : Vector UInt8 32) : Nat × Nat :=
  (leBytesNat S.toList 0 16, leBytesNat S.toList 16 16)

/-- The two terminal public inputs as scalar-field elements (`derive_l3_public_inputs_for`). -/
def terminalPublics (S : Vector UInt8 32) : List BN254Fr :=
  [((terminalPublicLimbs S).1 : BN254Fr), ((terminalPublicLimbs S).2 : BN254Fr)]

theorem terminalPublicLimbs_eq_packU32WordsToLimbs (S : Vector UInt8 32) :
    terminalPublicLimbs S = packU32WordsToLimbs (packBytes32ToU32Words S.toList) := by
  simp only [terminalPublicLimbs, leBytesNat, packU32WordsToLimbs, packBytes32ToU32Words,
    pack4U32ToU128, u32leOf4, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range, Nat.reduceLT, Option.map_some,
    Option.getD_some, Prod.mk.injEq]
  constructor <;> ring

theorem leBytesNat_lt (bs : List UInt8) (off : Nat) : ∀ n, leBytesNat bs off n < 2 ^ (8 * n)
  | 0 => by simp [leBytesNat]
  | n + 1 => by
    have ih := leBytesNat_lt bs off n
    have hb := (bs.getD (off + n) 0).toNat_lt
    simp only [leBytesNat, Finset.sum_range_succ] at ih ⊢
    have h256 : (256 : Nat) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
    rw [h256]
    have hpos : 0 < 2 ^ (8 * n) := by positivity
    have : (bs.getD (off + n) 0).toNat * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ (by omega)
    calc _ < 2 ^ (8 * n) + 255 * 2 ^ (8 * n) := by omega
      _ = 2 ^ (8 * (n + 1)) := by rw [show 8 * (n + 1) = 8 * n + 8 by ring, pow_add]; ring

theorem terminalPublicLimbs_lt (S : Vector UInt8 32) :
    (terminalPublicLimbs S).1 < 2 ^ 128 ∧ (terminalPublicLimbs S).2 < 2 ^ 128 :=
  ⟨leBytesNat_lt _ _ 16, leBytesNat_lt _ _ 16⟩

private theorem vector32_eq_of_toList_eq' {v₁ v₂ : Vector UInt8 32} (h : v₁.toList = v₂.toList) :
    v₁ = v₂ :=
  Vector.ext fun i hi => by
    have := congrArg (fun l => l[i]?) h
    simpa [Vector.getElem?_toList, hi] using this

/-- The split is injective: the two public limbs determine the 32-byte digest. -/
theorem terminalPublicLimbs_injective {S₁ S₂ : Vector UInt8 32}
    (h : terminalPublicLimbs S₁ = terminalPublicLimbs S₂) : S₁ = S₂ := by
  rw [terminalPublicLimbs_eq_packU32WordsToLimbs, terminalPublicLimbs_eq_packU32WordsToLimbs] at h
  have hw := packU32WordsToLimbs_injective (packBytes32ToU32Words_length _)
    (packBytes32ToU32Words_lt _) (packBytes32ToU32Words_length _) (packBytes32ToU32Words_lt _) h
  exact vector32_eq_of_toList_eq' (packBytes32ToU32Words_injective (by simp) (by simp) hw)

/-- The public inputs as scalars determine the digest (both limbs are below `2^128 < r`). -/
theorem terminalPublics_injective {S₁ S₂ : Vector UInt8 32}
    (h : terminalPublics S₁ = terminalPublics S₂) : S₁ = S₂ := by
  simp only [terminalPublics, List.cons.injEq, and_true] at h
  obtain ⟨hl, hh⟩ := limbs_embed_bn254_injective (terminalPublicLimbs_lt S₁).1
    (terminalPublicLimbs_lt S₁).2 (terminalPublicLimbs_lt S₂).1 (terminalPublicLimbs_lt S₂).2 h.1 h.2
  exact terminalPublicLimbs_injective (Prod.ext hl hh)

/-- The terminal statement digest `S` for a statement policy, root key pin and root claims:
`WrapPolicy::statement_for` in the two-layer policy, the root statement in the single-layer one. -/
def StatementPolicy.terminalDigest : StatementPolicy → Vector UInt8 32 → List UInt8 → Vector UInt8 32
  | .twoLayerWrap wp, pin, rootClaimsBytes => wp.glStatementDigest (rootStatementWords pin rootClaimsBytes)
  | .singleLayerDirect, pin, rootClaimsBytes => rootStatementDigest pin rootClaimsBytes

theorem StatementPolicy.terminalStatementWords_eq_digest (pol : StatementPolicy)
    (pin : Vector UInt8 32) (rootClaimsBytes : List UInt8) :
    pol.terminalStatementWords pin rootClaimsBytes =
      packBytes32ToU32Words (pol.terminalDigest pin rootClaimsBytes).toList := by
  cases pol <;> rfl

/-- The Rust public-input split of `S` is the pair of limbs the stage programs receive. -/
theorem StatementPolicy.terminalPublicLimbs_digest (pol : StatementPolicy)
    (pin : Vector UInt8 32) (rootClaimsBytes : List UInt8) :
    terminalPublicLimbs (pol.terminalDigest pin rootClaimsBytes) =
      pol.terminalLimbs pin rootClaimsBytes := by
  rw [terminalPublicLimbs_eq_packU32WordsToLimbs, StatementPolicy.terminalLimbs,
    StatementPolicy.terminalStatementWords_eq_digest]

/-! ## The shipped circuit and its verifying key -/

/-- Entry names the native terminal accepts (`final_program.rs`: `NARROW_ENTRY`, `ENTRY`). -/
def shippedTerminalEntries : List String :=
  ["CompressFinalNarrow::verify_v1", "CompressFinal::verify_v1"]

/-- The shipped terminal circuit: an `ix-aiur-scs-v1` SCS for one of the two self-contained
`verify_v1` entries, with exactly the two statement limbs public and no output wires. -/
structure AiurScsTerminalSpec where
  scs : Aiur.Plonk.Scs BN254Fr
  entry : String
  entry_shipped : entry ∈ shippedTerminalEntries
  publics_eq_two : scs.publics = 2
  /-- Output wires of the SCS file (`ScsFile::outputs`). -/
  outputs : List Nat
  outputs_nil : outputs = []

/-- Pinned verifying key of the terminal: its bytes (`verifying-key.bin`) and the SHA-256 pin
the verifier compares them against (`terminal_vk_sha256`). -/
structure AiurScsTerminalKey (sha256 : List UInt8 → List UInt8) where
  spec : AiurScsTerminalSpec
  vkBytes : List UInt8
  vkSha256Pin : List UInt8
  vk_pin_ok : sha256 vkBytes = vkSha256Pin

/-! ## Deterministic content of a satisfying assignment -/

/-- **Statement binding of the shipped terminal.** A wire assignment satisfying the terminal SCS
on `terminalPublics S` carries the two limbs of `S` on wires `0` and `1`; and the public inputs
determine `S`, so assignments for two statements with equal public wires have equal statements. -/
theorem aiur_scs_terminal_binds_statement (spec : AiurScsTerminalSpec) {S : Vector UInt8 32}
    {w : Nat → BN254Fr} {H : List BN254Fr → BN254Fr}
    (hSat : spec.scs.Satisfied w (terminalPublics S) H) :
    w 0 = ((terminalPublicLimbs S).1 : BN254Fr) ∧
    w 1 = ((terminalPublicLimbs S).2 : BN254Fr) ∧
    ∀ {S' : Vector UInt8 32}, terminalPublics S' = [w 0, w 1] → S' = S := by
  have h0 : w 0 = ((terminalPublicLimbs S).1 : BN254Fr) :=
    hSat.1 0 (Nat.zero_lt_succ 1) (by rw [spec.publics_eq_two]; decide)
  have h1 : w 1 = ((terminalPublicLimbs S).2 : BN254Fr) :=
    hSat.1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) (by rw [spec.publics_eq_two]; decide)
  refine ⟨h0, h1, fun hS' => terminalPublics_injective ?_⟩
  rw [hS', h0, h1]; rfl

/-- A satisfying assignment for `S` is not one for any other statement. -/
theorem aiur_scs_terminal_rejects_other_statement (spec : AiurScsTerminalSpec)
    {S S' : Vector UInt8 32} (hne : S ≠ S') {w : Nat → BN254Fr} {H : List BN254Fr → BN254Fr}
    (hSat : spec.scs.Satisfied w (terminalPublics S) H) :
    ¬ spec.scs.Satisfied w (terminalPublics S') H := by
  intro hSat'
  obtain ⟨h0, h1, _⟩ := aiur_scs_terminal_binds_statement spec hSat
  obtain ⟨h0', h1', _⟩ := aiur_scs_terminal_binds_statement spec hSat'
  exact hne (terminalPublics_injective (by simp only [terminalPublics]; rw [← h0, ← h1, h0', h1']))

/-- For a statement chain, the public limbs of the terminal statement are the limbs every
stage program receives (`StatementPolicy.terminalLimbs`). -/
theorem aiur_scs_terminal_binds_chain (spec : AiurScsTerminalSpec) (pol : StatementPolicy)
    (pin : Vector UInt8 32) (rootClaimsBytes : List UInt8)
    {w : Nat → BN254Fr} {H : List BN254Fr → BN254Fr}
    (hSat : spec.scs.Satisfied w (terminalPublics (pol.terminalDigest pin rootClaimsBytes)) H) :
    w 0 = ((pol.terminalLimbs pin rootClaimsBytes).1 : BN254Fr) ∧
    w 1 = ((pol.terminalLimbs pin rootClaimsBytes).2 : BN254Fr) := by
  obtain ⟨h0, h1, _⟩ := aiur_scs_terminal_binds_statement spec hSat
  rw [StatementPolicy.terminalPublicLimbs_digest] at h0 h1
  exact ⟨h0, h1⟩

/-! ## The named knowledge-soundness assumption for the terminal argument

Probability is over a finite sample space `Ω` that fixes the KZG trapdoor of the setup; the
adversary sees the setup `Srs` (the published powers of `τ` in `G1` up to the degree the
terminal uses and `[1]₂, [τ]₂`). The verifier evaluates the concrete SHA-256 of the deployed
code, so no oracle table enters the experiment. -/

/-- Parameters of the terminal argument in a sample space `Ω`:
* `setting`: what the adversary sees (the setup);
* `Rep`: the algebraic representations accompanying a proof (for each `G1` element of the
  proof, its coefficient vector over the published `G1` powers);
* `repValid ω o`: the representations are correct for the setup of `ω`;
* `plonkVerify ω vkBytes publics proof`: the native verifier (`verify_native_bytes`) with its
  concrete SHA-256 transcript, run with the pinned key bytes against the setup of `ω`;
* `bsb22 ω`: the BSB22 commitment challenge as a function of the committed wire values. -/
structure TerminalArgument (Ω : Type) where
  setting : Setting Ω
  Rep : Type
  repValid : Ω → Vector UInt8 32 × List UInt8 × Rep → Prop
  plonkVerify : Ω → List UInt8 → List BN254Fr → List UInt8 → Prop
  bsb22 : Ω → List BN254Fr → BN254Fr

/-- The terminal PLONK + BSB22 argument as a knowledge-soundness game: statements are terminal
digests `S`, proofs are native proof bytes, witnesses are wire assignments, and the relation is
satisfaction of the pinned SCS on `terminalPublics S`. -/
def terminalKsSpec {Ω : Type} {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω) : KsSpec Ω where
  setting := arg.setting
  Stmt := Vector UInt8 32
  Proof := List UInt8
  Rep := arg.Rep
  Wit := Nat → BN254Fr
  verify ω S proof := arg.plonkVerify ω key.vkBytes (terminalPublics S) proof
  repValid := arg.repValid
  rel ω S w := key.spec.scs.Satisfied w (terminalPublics S) (arg.bsb22 ω)

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): knowledge
soundness of the terminal PLONK + BSB22 argument.**

For the pinned SCS `key.spec.scs`, its verifying key `key.vkBytes` (computed from the SCS on the
setup by trusted key generation) and the native verifier with its concrete SHA-256 transcript:
every algebraic adversary in the class `𝒜` has an extractor such that the probability that the
verifier accepts its proof for a statement `S` while the extracted wire assignment does not
satisfy the SCS on `terminalPublics S` is at most `ε`.

The class `𝒜` is abstract (intended reading: running time at most `t`) and `ε` is a fixed real.
Setting: algebraic group model over the BN254 `G1` setup of the degree the terminal circuit
uses, and a setup produced by a ceremony with at least one honest contributor. The PLONK
analysis (Gabizon–Williamson–Ciobotaru, with the AGM analysis of KZG) bounds the error by the
`q`-DLOG advantage plus a polynomial-identity term `(t + 1) · n / r` for an `n`-gate circuit
when SHA-256 is idealised; for the deployed SHA-256 that figure is a heuristic estimate. -/
def PlonkBsb22KnowledgeSound {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω)
    (𝒜 : (terminalKsSpec key arg).Adv → Prop) (ε : ℝ) : Prop :=
  KnowledgeSoundAgainst (terminalKsSpec key arg) 𝒜 ε

/-- **Terminal soundness for the shipped contract (`aiur_scs_terminal_sound`).** Under
`PlonkBsb22KnowledgeSound` for the class `𝒜` and error `ε`, for every algebraic adversary in
`𝒜`, the probability that the terminal verifier accepts its proof for a statement `S` while
there is no wire assignment that satisfies the pinned SCS with wires `0` and `1` equal to the
two limbs of `S` is at most `ε`. -/
theorem aiur_scs_terminal_sound {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    {𝒜 : (terminalKsSpec key arg).Adv → Prop} {ε : ℝ}
    (hKS : PlonkBsb22KnowledgeSound key arg 𝒜 ε)
    (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlg : ∀ ω, arg.repValid ω (A.output ω)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes (terminalPublics (A.output ω).1) (A.output ω).2.1 ∧
      ¬ ∃ w : Nat → BN254Fr,
        key.spec.scs.Satisfied w (terminalPublics (A.output ω).1) (arg.bsb22 ω) ∧
        w 0 = ((terminalPublicLimbs (A.output ω).1).1 : BN254Fr) ∧
        w 1 = ((terminalPublicLimbs (A.output ω).1).2 : BN254Fr)) ≤ ε :=
  KnowledgeSoundAgainst.consequence (K := terminalKsSpec key arg) hKS A hA hAlg _ fun _ w hw =>
    ⟨w, hw, (aiur_scs_terminal_binds_statement key.spec hw).1,
      (aiur_scs_terminal_binds_statement key.spec hw).2.1⟩

/-- Non-vacuity: `PlonkBsb22KnowledgeSound` holds with error `1` for every class. -/
theorem plonkBsb22KnowledgeSound_one {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω)
    (𝒜 : (terminalKsSpec key arg).Adv → Prop) : PlonkBsb22KnowledgeSound key arg 𝒜 1 :=
  knowledgeSoundAgainst_one _ (fun _ => 0) 𝒜

/-- Non-vacuity: `PlonkBsb22KnowledgeSound` holds with error `0` for the honest provers. -/
theorem plonkBsb22KnowledgeSound_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) :
    PlonkBsb22KnowledgeSound key arg (terminalKsSpec key arg).HonestAdversary 0 :=
  knowledgeSoundAgainst_honest _

/-- Refutability: if an algebraic adversary gets the verifier to accept, on every sample point,
a statement for which no assignment satisfies the SCS, then `PlonkBsb22KnowledgeSound` fails
for the class of all adversaries and every error below `1`. -/
theorem not_plonkBsb22KnowledgeSound_of_false_accept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep))
    (hAlg : ∀ ω, arg.repValid ω (A.output ω))
    (hacc : ∀ ω, arg.plonkVerify ω key.vkBytes (terminalPublics (A.output ω).1) (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ key.spec.scs.Satisfied w (terminalPublics (A.output ω).1) (arg.bsb22 ω))
    {ε : ℝ} (hε : ε < 1) : ¬ PlonkBsb22KnowledgeSound key arg (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept (terminalKsSpec key arg) A hAlg hacc hnw hε

end Ix.Cert.AiurCompression
