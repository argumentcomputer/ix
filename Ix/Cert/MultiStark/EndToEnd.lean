import Ix.Cert.MultiStark.Blake3Parity
import Ix.Cert.MultiStark.DynamicRom
import Ix.Cert.MultiStark.PlanBridge

/-! # Multi-STARK Formal Soundness Components

Assembles the five independently proved formal soundness components of the Multi-STARK
certification stack alongside the Mathlib-free executable verifier
(`Ix.Cert.MultiStark.{Preamble, Verifier}`):

1. **Field Model & BLAKE3 Parity (`FieldModel`, `Blake3Parity`):** Concrete Goldilocks
   (`p = 2^64 - 2^32 + 1`) cubic-extension (`K = Fp[X] / (X^3 - X - 1)`) `Exec.FieldModel`,
   `WellFormed`, and byte-for-byte parity of `Cryptix.CertiFRI.P3.Blake3` (plain, keyed, and all 11
   `Blake3Domain` `derive_key` modes, separated Merkle hashers, salted rows, and challenger word
   sampling) against `Blake3.Pure`. (The in-circuit Aiur `StarkHash::b3_dk_*` gadgets are proved
   against keyed BLAKE3 in `Ix.Cert.MultiStarkSource.Blake3Keyed*`.)
2. **Dynamic ROM (`DynamicRom`):** Shape-independent `DynChal`, exact uniform dynamic-height
   projection `fractionLE_projectQueryIndex`, dynamic Merkle `Settles`, adaptive batch ROM
   soundness `soundness_dynamic_rom`, and per-round `FractionLE` bounds (including
   `fractionLE_logup_pair_or_zero_denom` covering disabled/padding zero-denominator events).
3. **Pruned MMCS Soundness (`PrunedSoundness`):** Unconditional ROM unique-decoding soundness of
   Plonky3's pruned MMCS (`Cryptix.CertiFRI.P3.prunedMmcs`) via `soundness_pruned_uniqueDecoding`
   and base-field polynomial descent `basePoly_of_eval_c1_c2_zero`.
4. **Small-Height Decoding & AIR Soundness (`SmallHeight`, `AirSoundness`):** Tight off-domain
   decoding at all trace heights including `ℓ = 0, 1` (`DecodeMarginOff`,
   `decodeMarginOff_blowup2_all_heights`), trace-domain selectors `isFirst`/`isLast`/`isTrans`,
   and Horner constraint batching `card_horner_bad_le`.
5. **LogUp & Plan Bridge (`LogUpSoundness`, `PlanBridge`):** Linear LogUp soundness including
   zero-denominator exclusion (`card_logup_pair_bad_or_zero_denom_le`), sharded `MEMSEG = 16`
   interval uniqueness → `Aiur.WidthROM.Valid` (including vectorized ROM
   `vectorized_rom_widthROM_valid`), and field-level LogUp balance → integer
   `Aiur.Optimized.Grouping.Plan.checkMemo`. (The handwritten-`IxVM` composition bridge
   `ixvm_circuit_sound_of_extracted_trace` lives in `Ix.Cert.MultiStark.IxVMABridge`.)

## Scope of This Component-Assembly Module
The standalone `goldilocks_pruned_fri_soundness` theorem below instantiates CertiFRI's earlier
Horner-batched, binary-folding `Fri.verify` model (`freeChallenger`) over an abstract digest type
`D`. Full byte-level classical ROM (`124`-bit single-proof / `123`-bit two-run) and concrete
ideal-sponge standard-QRO (`~61.7`-bit full-cap / `64.0`-bit `≤ 2^23`) soundness theorems for the
shipped tensor-batched (`FriBatching::Tensor`), cubic-extension (`Fp^3`), 32-byte
`BLAKE3 derive_key` Protocol `v6` verifiers (`Pinned.verifyBatchBytesPinned` and compact outer
`OuterCompact.outerAccepts{,Strict}`) are proved separately in `Ix.Cert.MultiStark.PinnedSoundness`,
`Ix.Cert.MultiStark.{OuterSound, OuterZkSound, OuterCompiledSound}`,
`Ix.Cert.ProgramBridge.OuterTiling2Sound`, and `Ix.Cert.Security.SecurityAudit`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.MultiStark

/-- **Goldilocks Pruned-MMCS Concrete FRI Soundness Instantiation (`Fp^3`):**
Instantiates `soundness_pruned_uniqueDecoding` at the concrete Goldilocks
cubic-extension `goldilocksFieldModel` (`p = 2^64 - 2^32 + 1`, `K = Fp[X]/(X^3 - X - 1)`),
eliminating all abstract field-model hypotheses. -/
theorem goldilocks_pruned_fri_soundness
    (params : Cryptix.CertiFRI.FriParams) (shape : Cryptix.CertiFRI.Fri.ClaimShape)
    (hlog : Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ params.logBlowup ≤ 1) {εmax : ℝ}
    (hα : ((Cryptix.CertiFRI.Fri.claimRefs params.logBlowup shape).length : ℝ) *
        ((1 + δ) * (2 : ℝ) ^ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape) /
        Fintype.card K ≤ εmax)
    (hβ : ((1 + δ) * (2 : ℝ) ^ Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape) /
        Fintype.card K / 2 ^ params.commitPowBits ≤ εmax)
    (hq : (1 - δ) ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax)
    {D : Type} [DecidableEq D] [Inhabited D] [Fintype D]
    {A : Type*}
    {adv : Cryptix.CertiFRI.Oracle.OracleComp
      (Cryptix.CertiFRI.Exec.OracleAnswer (D := D) goldilocksFieldModel params shape
        (goldilocksWellFormed params shape hlog)) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PrunedAttempt Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 D) :
    Cryptix.CertiFRI.Oracle.OracleComp.prob (fun res l =>
        (∃ f : ∀ x, Cryptix.CertiFRI.Exec.OracleAnswer (D := D) goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog) x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            acceptsPruned goldilocksFieldModel params shape
              (goldilocksWellFormed params shape hlog) f (attempt res.1) = true) ∧
        Cryptix.CertiFRI.PcsRbr.ClaimsFail
          (Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog)).ldt
          (Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog)).shift (1 - δ)
          ((Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog)).claims
            (Cryptix.CertiFRI.Exec.view goldilocksFieldModel params shape
              (Cryptix.CertiFRI.Fri.firstMessage (attempt res.1).commitments
                (attempt res.1).points (attempt res.1).values))
            (Cryptix.CertiFRI.Oracle.committedRow l)))
      (experimentPruned goldilocksFieldModel params shape
        (goldilocksWellFormed params shape hlog) adv attempt) [] ≤
      (Q + ((Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
          (goldilocksWellFormed params shape hlog)).rounds + 2) +
          2 * (Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog)).verifierQueries) * εmax +
        ((max ((Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog)).batches +
            (Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
              (goldilocksWellFormed params shape hlog)).rounds) 3 + 3 : ℕ) : ℝ) *
          (Q + ((Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
            (goldilocksWellFormed params shape hlog)).rounds + 2) +
            2 * (Cryptix.CertiFRI.Exec.modelParams goldilocksFieldModel params shape
              (goldilocksWellFormed params shape hlog)).verifierQueries) ^ 2 /
          (4 * Fintype.card D) :=
  soundness_pruned_uniqueDecoding goldilocksFieldModel params shape
    (goldilocksWellFormed params shape hlog) hheight hδ hrate hα hβ hq hadv attempt

end Ix.Cert.MultiStark
