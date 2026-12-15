import Ix.Cert.AiurCompression.TerminalRelation
import Ix.Cert.Crypto.KzgAgm
import Ix.Cert.Compression.Bls12381.Field

/-! # Per-endpoint security statements for the pairing endpoints

Each statement has the named assumptions as hypotheses and an explicit bound as conclusion
(see `docs/legacy-pairing.md` and `docs/stark-parameters.md`):

* BN254 (default; Aztec Ignition setup): about 100 bits, limited by the number field sieve in
  the pairing target group (exTNFS); Cheon's attack on the 100.8 M published powers gives about
  113.5 bits and Pollard rho in `G1` about 126.6 bits.
* BLS12-381 (Filecoin `challenge_19` setup, no release key): about 113.4 bits, limited by
  Cheon's attack (largest usable divisor `2^6 · 3 · 11 · 125527` of `r − 1`); the field sieve
  gives about 126 bits.

These levels are cryptanalytic estimates, not theorems; they enter only through the error
functions of the named assumptions. `levelError b t = t / 2^b` is the advantage of a time-`t`
attacker against a problem at `b` bits.

* `bn254_terminal_endpoint_sound`: for the shipped terminal (`verify_v1`, two public limbs of
  the statement digest `S`), under the heuristic assumption `PlonkBsb22KnowledgeSound` for an
  adversary class `𝒜` with the error estimate `levelError 100 t + (t + 1)·n / r`, an algebraic
  adversary in `𝒜` makes the verifier accept a statement `S` for which no satisfying
  assignment of the pinned SCS carries the limbs of `S` with probability at most that error.
  `bn254_terminal_sz_term_le` bounds the second term by `2^{-160}` for `n ≤ 2^28` gates and
  `t ≤ 2^64`, so the first term dominates.
* `bn254_kzg_endpoint_binding` and `bls12381_kzg_endpoint_binding`: KZG evaluation binding of
  the setup in the algebraic group model, proved (`Ix.Cert.Crypto.KzgAgm`), with error the
  `q`-DLOG advantage at 100 and 113 bits respectively.
-/

namespace Ix.Cert.AiurCompression.EndpointSecurity

open Ix.Cert.Compression.Foreign
open Ix.Cert.Crypto
open Ix.Cert.Crypto.KzgAgm

/-- Advantage of a time-`t` attacker against a problem with `b` bits of security. -/
noncomputable def levelError (b t : ℕ) : ℝ := (t : ℝ) / 2 ^ b

/-- Heuristic error estimate for the BN254 terminal argument against adversaries of running
time `t`: the setup assumption at 100 bits plus the PLONK polynomial-identity term for `n`
gates, with `t` hash evaluations in place of oracle queries. It is the value the error of
`PlonkBsb22KnowledgeSound` would have if SHA-256 behaved as a random oracle; it is not a
consequence of any model the deployed verifier satisfies. -/
noncomputable def bn254TerminalHeuristicError (n t : ℕ) : ℝ :=
  levelError 100 t + ((t : ℝ) + 1) * (n : ℝ) / (bn254FrModulus : ℝ)

/-- **BN254 terminal endpoint.** Under `PlonkBsb22KnowledgeSound` for the class `𝒜` and the
error `bn254TerminalHeuristicError n t`, an algebraic adversary in `𝒜` gets the verifier to
accept a statement `S` for which no satisfying assignment carries the limbs of `S` with
probability at most `t / 2^100 + (t + 1) · n / r`. -/
theorem bn254_terminal_endpoint_sound {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    {𝒜 : (terminalKsSpec key arg).Adv → Prop} {n t : ℕ}
    (hKS : PlonkBsb22KnowledgeSound key arg 𝒜 (bn254TerminalHeuristicError n t))
    (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlg : ∀ ω, arg.repValid ω (A.output ω)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes (terminalPublics (A.output ω).1) (A.output ω).2.1 ∧
      ¬ ∃ w : Nat → BN254Fr,
        key.spec.scs.Satisfied w (terminalPublics (A.output ω).1) (arg.bsb22 ω) ∧
        w 0 = ((terminalPublicLimbs (A.output ω).1).1 : BN254Fr) ∧
        w 1 = ((terminalPublicLimbs (A.output ω).1).2 : BN254Fr)) ≤
      (t : ℝ) / 2 ^ 100 + ((t : ℝ) + 1) * (n : ℝ) / (bn254FrModulus : ℝ) :=
  aiur_scs_terminal_sound hKS A hA hAlg

/-- The polynomial-identity term of the heuristic estimate is negligible at the terminal's
size: at most `2^{-160}` for `n ≤ 2^28` gates and `q ≤ 2^64` hash evaluations. -/
theorem bn254_terminal_sz_term_le {n q : ℕ} (hn : n ≤ 2 ^ 28) (hq : q ≤ 2 ^ 64) :
    ((q : ℝ) + 1) * (n : ℝ) / (bn254FrModulus : ℝ) ≤ 1 / 2 ^ 160 := by
  have hr : (2 : ℝ) ^ 253 ≤ (bn254FrModulus : ℝ) := by
    have : (2 : ℕ) ^ 253 ≤ bn254FrModulus := by decide
    exact_mod_cast this
  have hq' : (q : ℝ) + 1 ≤ 2 ^ 65 := by
    have : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
    linarith [show (2 : ℝ) ^ 64 + 1 ≤ 2 ^ 65 by norm_num]
  have hn' : (n : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hn
  have hrpos : (0 : ℝ) < bn254FrModulus := lt_of_lt_of_le (by positivity) hr
  rw [div_le_div_iff₀ hrpos (by positivity)]
  calc ((q : ℝ) + 1) * n * 2 ^ 160 ≤ 2 ^ 65 * 2 ^ 28 * 2 ^ 160 := by
        gcongr
    _ = 1 * 2 ^ 253 := by norm_num
    _ ≤ 1 * bn254FrModulus := by gcongr

/-- **BN254 setup: KZG evaluation binding at 100 bits.** Under `q`-DLOG at 100 bits for the
Ignition setup (`QDlogHard` with error `levelError 100`), an algebraic adversary whose
reduction runs in time `t'` breaks evaluation binding with probability at most `t' / 2^100`. -/
theorem bn254_kzg_endpoint_binding {Ω : Type} [Fintype Ω] {S : Setting Ω}
    {P : PairingSetting BN254Fr} {D : ℕ} (K : KzgSetting S P D)
    {Budget : ℕ → (S.SRS → OracleComp S.Q S.R BN254Fr) → Prop}
    (hard : QDlogHard K Budget (levelError 100)) (A : Adversary S (KzgOpening BN254Fr D)) {t' : ℕ}
    (hB : Budget t' (kzgReduction K.srs_eq A).run) :
    prob (K.BindingWin A) ≤ (t' : ℝ) / 2 ^ 100 :=
  kzg_agm_binding_qdlog K hard A hB

/-- **BLS12-381 setup: KZG evaluation binding at 113 bits** (Cheon on the Filecoin setup). -/
theorem bls12381_kzg_endpoint_binding {Ω : Type} [Fintype Ω] {S : Setting Ω}
    {P : PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
    (K : KzgSetting S P D)
    {Budget : ℕ → (S.SRS → OracleComp S.Q S.R Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Prop}
    (hard : QDlogHard K Budget (levelError 113))
    (A : Adversary S (KzgOpening Ix.Cert.Compression.Bls12381.Field.BLS12381Fr D)) {t' : ℕ}
    (hB : Budget t' (kzgReduction K.srs_eq A).run) :
    prob (K.BindingWin A) ≤ (t' : ℝ) / 2 ^ 113 :=
  kzg_agm_binding_qdlog K hard A hB

end Ix.Cert.AiurCompression.EndpointSecurity
