import IxCCAiur.IxVM.CompiledDriverBridge
import IxCCAiur.Frontend.CompiledEndToEnd
import Ix.Cert.Release05.SecurityAudit

/-! # Post-Quantum Standard-QRO E2E Soundness & `no-False` for Compiled IxVM

Connects CertiFRI's concrete standard-QRO soundness stack (`CertiFri.Qrom`,
`Ix.Cert.Release05.SecurityAudit`) to the compiler-driver-certified IxVM verification
pipeline (`IxCCAiur.IxVM.CompiledDriverBridge`, `--params-entry` 8-scalar-field ABI,
`strictOk = true`) with **ZERO custom axioms**, **ZERO `balanceKeyOk`**, **ZERO `statementOk`**,
and **ZERO open `hDepth` / `hbud` / `hentries` / `hEntryTransfer` / `ModelAdviceRemapsAddr`**.

## Key Components & Honest Scope

1. **Statement Bridge (`PlainWitness` → `FieldWitnessPlain`):**
   - `fieldWitnessPlain_of_plainWitness`, `batchStatementHoldsFieldPlainBase_of_plainBase`,
     and `batchStatementHoldsFieldPlainBase_of_base` convert CertiFRI's integer-balanced
     plain witness (`PlainWitness` / `BatchStatementHoldsBase.plainBase`) into the
     field-balanced form consumed by `Ix.Cert.ProgramBridge` and `CompiledChain`
     (`BatchStatementHoldsFieldPlainBase`).

2. **Non-Vacuous Post-Quantum Standard-QRO for Grouped/Aiur Keys (`BatchStatementHoldsFieldBase`):**
   - `Ix.Cert.Release05.SecurityAudit` proves `innerV6_keyOk_fixedKeygenBase_stdQro61_5` and
     `ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` targeting `BatchStatementHoldsBase`, which
     requires `balanceKeyOk` and `statementOk`. As documented in `Ix.Cert.MultiStark.PinnedVerifier`,
     grouped Aiur/IxVM keys legitimately fail `balanceKeyOk` (they pass `Pinned.keyOk`,
     `Pinned.keyedBaseOk`, and `Pinned.keyedPlainOk` instead).
   - Section 2 proves `stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond`,
     `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5`, and
     `ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond` binding `BatchStatementHoldsFieldBase`
     (fixed-trace agreement `w = fixedInterp`, `senderBound_of_not_circCFail`, field `Balanced`,
     and base-field `TuplesBase`) with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**.
   - Via `BatchStatementHoldsFieldBase.plainBase` and
     `CompiledChain.compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap`, this yields
     non-vacuous E2E `IxVMCompiledConclusion`, `IxVMTwoRunConclusion`, and `VSet.{u}`
     `no-False` headlines on real driver-certified `--params-entry` keys.

3. **Security Levels & Explicit Scope Boundaries:**
   - **Full-Cap Unconditional (`~61.5` bits single-run / `~61.0` bits two-run):**
     Discharged directly from `Pinned.keyOk key = true` (zero `BatchLogDegLE` restriction up to
     full-cap `sys.maxLogDegree`) using `B := (Pinned.aiurProfile key).bounds`, yielding
     `≤ (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^123)` (`< 1`) for single-run and
     `≤ (7 / 4) * ((Q + Nv + 2 * NT)^2 / 2^123)` (`= (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^122)`)
     for two-run when `(Q + Nv + 2 * NT)^2 ≤ 2^123`.
   - **Tightened `ixvm-2p23` (`64.0` bits single-run / `~63.5` bits two-run):**
     For an explicit batch bound `B : BatchBounds` passing `IxVm2p23_4096ShShape sys B`
     (up to `4,096` shards, compatible with full-cap `sys.maxLogDegree = 30`, plus runtime
     `BatchLogDegLE 23` and `batchRowsOkWithCap rowCap`), yielding
     `≤ (7 / 8) * ((Q + Nv + 2 * NT) / 2^64)^2` (`< 1`) for single-run and
     `≤ (7 / 4) * ((Q + Nv + 2 * NT) / 2^64)^2` for two-run when `Q + Nv + 2 * NT ≤ 2^64`.
     (Note: `B` cannot be instantiated to `(Pinned.aiurProfile key).bounds` for 64.0b because
     `rowsBudget ≈ 1.38e18` exceeds the `133`-bit pinning ceiling `8.38e12` of
     `IxVm2p23_4096ShShape`, whereas `QromAcceptedBatchWithCap` still enforces runtime
     `rowCap ≤ 2^39`.)
   - **Cryptographic Model:** Inherited directly from `Ix.Cert.Release05.SecurityAudit` /
     `FixedKeygenQrom`: concrete finite ideal-sponge + Merkle standard QRO
     (`PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width` with unitary XOR/add
     oracle `permOracleV pinnedOpY`) under pre-adversary honest classical keygen
     `d_H := pinnedFixedRootH s₀ sys T B.toBounds H` (`≤ NT := fixedRootQueries starkModel sys T`
     classical hash queries before adversary query `0`). Runtime key pinning certifies
     `key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]` against BLAKE3, while the
     QROM bound itself is over ideal-sponge + Merkle queries (not byte-level BLAKE3 QROM). Two-run
     theorems apply the Born-rule union bound (`measProb_le_add_of_imp`) to a single `Q`-query
     quantum measurement yielding `(attemptB, attemptA)`.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace Refine.H3.CompiledIxVMQrom

universe w u

/-! ## Section 1: Statement Bridge (`PlainWitness` / `BatchStatementHoldsPlainBase` → `FieldWitnessPlain`) -/

section StatementBridge

open CertiFri CertiFri.Stark CertiFri.Stark.Model CertiFri.Exec.Stark CertiFri.Fri Polynomial

private theorem sum_filter_eq_sum_finset {M α : Type*} [AddCommMonoid M]
    (s : Finset α) (P : α → Prop) [DecidablePred P] [DecidableEq α]
    (l : List (M × α)) (hl : ∀ it ∈ l, it.2 ∈ s) :
    ((l.filter fun it => decide (P it.2)).map Prod.fst).sum =
      ∑ m ∈ s, if P m then ((l.filter fun it => decide (it.2 = m)).map Prod.fst).sum else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x.2 ∈ s := hl x List.mem_cons_self
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    have hsum_single :
        (∑ m ∈ s, if P m then (if decide (x.2 = m) then x.1 else 0) else 0) =
          if P x.2 then x.1 else 0 := by
      have hcongr : ∀ m ∈ s,
          (if P m then (if decide (x.2 = m) then x.1 else 0) else 0) =
            if m = x.2 then (if P x.2 then x.1 else 0) else 0 := by
        intro m _
        by_cases hm : m = x.2
        · subst hm; simp
        · have hm' : x.2 ≠ m := fun h => hm h.symm
          simp [hm, hm']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' s x.2]
      simp [hx]
    have hstep : ∀ m ∈ s,
        (if P m then (((x :: xs).filter fun it => decide (it.2 = m)).map Prod.fst).sum else 0) =
          (if P m then (if decide (x.2 = m) then x.1 else 0) else 0) +
            (if P m then ((xs.filter fun it => decide (it.2 = m)).map Prod.fst).sum else 0) := by
      intro m _
      rw [List.filter_cons]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum_single, ← ih']
    rw [List.filter_cons]
    by_cases hxP : P x.2 <;> simp [hxP]

/-- **Witness Bridge (`PlainWitness` → `FieldWitnessPlain`)**: any stage-1 witness satisfying
`PlainWitness` (integer sender lift `S` within `balanceWeight`, receiver table `R` matching `sum`
over each message, and integer balance `IntBalancedBy id (S ++ R)`) satisfies `FieldWitnessPlain`
(`messagesUnitOk → IntLift` and fingerprint `Balanced`). -/
theorem fieldWitnessPlain_of_plainWitness
    {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K]
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {B : BatchBounds} {pre : BatchPreamble F D} {w : Selection (K := K) sys}
    (hw : PlainWitness M sys T B pre w) :
    FieldWitnessPlain M sys T B pre w := by
  classical
  obtain ⟨hdeg, hfix, hzero, S, R, hS, hW, hR, hsum, _, hint, _⟩ := hw
  refine ⟨hdeg, hfix, hzero, fun _ => ⟨S, hS, hW⟩, ?_⟩
  set tl := batchItemsJT M sys (keyRecv sys) pre w
  let s : Finset (List K) := ((S ++ R).map Prod.snd).toFinset
  have hmS : ∀ it ∈ S, it.2 ∈ s := fun it hit =>
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_left R hit))
  have hmR : ∀ it ∈ R, it.2 ∈ s := fun it hit =>
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right S hit))
  have hmSR : ∀ it ∈ S ++ R, it.2 ∈ s := fun it hit =>
    List.mem_toFinset.mpr (List.mem_map_of_mem hit)
  have hmRecv : ∀ it ∈ receiversOf tl, it.2 ∈ s := fun it hit => by
    have hmem : it.2 ∈ R.map Prod.snd := by
      rw [hR]
      exact List.mem_map_of_mem hit
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
    rw [← hreq]
    exact hmR r hr
  have hbal_sr : FieldBalancedBy fpPoly (sendersOf tl ++ receiversOf tl) := by
    intro p
    have hSR_zero :
        (((S ++ R).filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum = 0 := by
      rw [sum_filter_eq_sum_finset s (fun m => fpPoly m = p) (S ++ R) hmSR]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs
      · simpa only [netBy] using
          (sum_filter_decide_congr (fun it : ℤ × List K => it.2 = m) (S ++ R) Prod.fst
            _ _).trans (hint m)
      · rfl
    have hsplit :
        ((S.filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum +
          ((R.filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum = 0 := by
      rwa [List.filter_append, List.map_append, List.sum_append] at hSR_zero
    have hcast :
        ((((S.filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum : ℤ) : K) +
          ((((R.filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum : ℤ) : K) = 0 := by
      rw [← Int.cast_add, hsplit, Int.cast_zero]
    have hS_eq :
        (((sendersOf tl).filter fun it => fpPoly it.2 = p).map Prod.fst).sum =
          ((((S.filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum : ℤ) : K) := by
      rw [sum_filter_decide_congr (fun it : K × List K => fpPoly it.2 = p)
        (sendersOf tl) Prod.fst _ (fun _ => Classical.propDecidable _), ← hS]
      exact (cast_netBy fpPoly S p).trans
        (congrArg (Int.cast : ℤ → K)
          (sum_filter_decide_congr (fun it : ℤ × List K => fpPoly it.2 = p) S Prod.fst _ _))
    have hR_eq :
        (((receiversOf tl).filter fun it => fpPoly it.2 = p).map Prod.fst).sum =
          ((((R.filter fun it => decide (fpPoly it.2 = p)).map Prod.fst).sum : ℤ) : K) := by
      have h1 := sum_filter_eq_sum_finset s (fun m => fpPoly m = p) (receiversOf tl) hmRecv
      have h2 := sum_filter_eq_sum_finset s (fun m => fpPoly m = p) R hmR
      rw [sum_filter_decide_congr (fun it : K × List K => fpPoly it.2 = p)
        (receiversOf tl) Prod.fst _ _, h1, h2, Int.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [sum_filter_decide_congr (fun it : ℤ × List K => it.2 = m) R Prod.fst
          _ (fun _ => Classical.propDecidable _)]
        exact (sum_filter_decide_congr (fun it : K × List K => it.2 = m)
          (receiversOf tl) Prod.fst _ _).trans (hsum m).symm
      · exact (Int.cast_zero (R := K)).symm
    have hcat :
        (((sendersOf tl ++ receiversOf tl).filter fun it => fpPoly it.2 = p).map
            Prod.fst).sum =
          (((sendersOf tl).filter fun it => fpPoly it.2 = p).map Prod.fst).sum +
            (((receiversOf tl).filter fun it => fpPoly it.2 = p).map Prod.fst).sum := by
      rw [List.filter_append, List.map_append, List.sum_append]
    exact (sum_filter_decide_congr (fun it : K × List K => fpPoly it.2 = p)
      (sendersOf tl ++ receiversOf tl) Prod.fst _ (fun _ => inferInstance)).trans
      (by rw [hcat, hS_eq, hR_eq]; exact hcast)
  have hbal_tl := hbal_sr.perm (perm_senders_append_receivers tl)
  rw [map_snd_batchItemsJT] at hbal_tl
  intro p
  exact (sum_filter_decide_congr (fun it : K × List K => fpPoly it.2 = p)
    (batchItemsJ M sys pre w) Prod.fst _ _).trans (hbal_tl p)

/-- **Plain-Base Statement Bridge (`BatchStatementHoldsPlainBase` →
`BatchStatementHoldsFieldPlainBase`)**. -/
theorem batchStatementHoldsFieldPlainBase_of_plainBase
    {F EF D K R : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [CommRing R] {ι : F → R}
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsPlainBase M sys T ι B pre) :
    BatchStatementHoldsFieldPlainBase M sys T ι B pre :=
  let ⟨w, t, hw, ht⟩ := h
  ⟨w, t, fieldWitnessPlain_of_plainWitness hw, ht⟩

/-- **Integer-Base Statement Bridge (`BatchStatementHoldsBase` →
`BatchStatementHoldsFieldPlainBase`)** via `BatchStatementHoldsBase.plainBase`. -/
theorem batchStatementHoldsFieldPlainBase_of_base
    {F EF D K R : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [CommRing R] {ι : F → R} {φ : R →+* K}
    {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHoldsBase M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    BatchStatementHoldsFieldPlainBase M sys T ι B pre :=
  batchStatementHoldsFieldPlainBase_of_plainBase
    (BatchStatementHoldsBase.plainBase hφ hι h hplainC hT hheights htwo)

end StatementBridge

/-! ## Section 2: Pre-Adversary Honest Classical Keygen Standard-QRO for `FieldBase` -/

section FixedKeygenFieldBaseQrom

open CertiFri CertiFri.P3 CertiFri.P3.Pruned CertiFri.P3.GoldilocksExt3 CertiFri.Qrom
open CertiFri.Stark CertiFri.Stark.Model CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Fri CertiFri.PcsRbr
open CertiFri.P3.Pruned CertiFri.P3.KeyChecked CertiFri.Audit05Qrom64
open Ix.Cert.Release05

/-- **Generic Concrete Pre-Adversary Honest Classical Keygen Standard-QRO Theorem yielding
`BatchStatementHoldsFieldBase`** with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**
(replacing `intBalanced_batchItemsJ_of_checks` with `senderBound_of_not_circCFail` so grouped
Aiur/IxVM keys remain non-vacuous). -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        CertiFri.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepMax := pinnedSpongeMaxSteps B.toBounds 32
  set chunkMax := pinnedSpongeChunkMax sys B.toBounds 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let keygenComp : OracleComp (fun _ : PinnedSpongeQuery sys B.toBounds =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery rootCompSponge
  have hNT_qb : keygenComp.QueryBound NT :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkg_run : ∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      keygenComp.run H = pinnedFixedRootH s₀ sys T B.toBounds H := fun H => by
    dsimp only [keygenComp, rootCompSponge, pinnedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sys T (pinnedSpongeOracle sys B.toBounds H)]
  let verCompSponge : Digest →
      (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun d a =>
      rootCompSponge.bind fun _ =>
        batchComp s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity (attempt d a)
  let verComp : Digest →
      (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : PinnedSpongeQuery sys B.toBounds =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun d a => bridge.compileComp encQuery (verCompSponge d a)
  have hVerQb : ∀ d a, (verComp d a).QueryBound (Nv + NT) := fun d a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity (attempt d a)).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity
        (attempt d a)).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (PinnedSpongeQuery sys B.toBounds) := by
    by_contra h
    have hemp : (Finset.univ : Finset (PinnedSpongeQuery sys B.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let x0 : PinnedSpongeQuery sys B.toBounds := Classical.arbitrary _
  let BadDB : (PinnedSpongeQuery sys B.toBounds → Option (PinnedSpongeAns fslots slots width)) →
      Prop :=
    DbHasSpongeBad bridge s₀ stepMax (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepMax (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbrSound_collapseDoomed h0 (hstep_doomedAll hkeyed h0 hstepFam) stepMax
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [CertiFri.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_co))
        (PinnedSpongeQuery sys B.toBounds) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT + Q + (Nv + NT) = Q + Nv + 2 * NT := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (d : Digest)
      (a : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))
      (H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width)
      (D : PinnedSpongeQuery sys B.toBounds → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (PinnedSpongeQuery sys B.toBounds))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      d = keygenComp.run H →
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp d a)) →
      (∀ (k : Fin (Nv + NT)) (x : PinnedSpongeQuery sys B.toBounds), trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : PinnedSpongeQuery sys B.toBounds), trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro d a H D trX trY hd_eq ⟨haccH, hcov, hPatt, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set pa := attempt d a
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp d a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb d a) H (trYFun pinnedY0 trY) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdomH : CompInDomain encQuery (verCompSponge d a) (pinnedSpongeOracle sys B.toBounds H) := by
      rw [compInDomain_bind]
      refine ⟨compInDomain_merkleRootComp_fixedMats starkModel sys T 3 (Nat.le_max_left ..) _, ?_⟩
      exact compInDomain_batchComp_of_accepts s₀ starkModel sys' B.toBounds multiArity hcap hfixed
        (pinnedSpongeOracle sys B.toBounds H) pa haccH hcov
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hXH hXD hdomH
    obtain ⟨l', _, hlu, _, hgood⟩ := goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam)
      s₀ stepMax D hnoBad
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD (pinnedSpongeOracle sys B.toBounds H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v hqv => by
      simp [f_D, ← hlu q, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v := fun q v hqv =>
      hfD q v (by rw [hlu q]; exact hlD q v hqv)
    obtain ⟨r_out, l₁, hroot_ver, hbatch_ver⟩ := outcome_bind.mp hout_ver
    have hl₁_H : ∀ q v, l₁.dlookup q = some v → pinnedSpongeOracle sys B.toBounds H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hbatch_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      rw [hd_eq, hkg_run H, pinnedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have haccD : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
        hcap hfixed hmainW hbatch_ver hlH hlfD hcov haccH
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hbatch_ver.prefix))
    have hbatchD : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa)
        l' ((verComp d a).run H) l' :=
      outcome_of_dlookup_subset hbatch_ver (fun q v hqv => by rw [hlu q]; exact hlD q v hqv)
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepMax l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hgood_pin : GoodLogSponge
        (sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d)) s₀ stepMax l' := by
      have heqFam : doomedFam d =
          sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d) :=
        funext fun msgs => funext fun chals => propext (hDom d msgs chals)
      exact heqFam ▸ hgood_d
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts haccD hcov
    have hpre : PreOk sys B.toBounds pa.batch.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have hviol := verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ starkModel sys' θ B.toBounds
      multiArity hcap (V d) (Pd d) (hPd d) hplain Fp3Model.two_ne_zero
      hfixed hheightOk hmainW hθρ hθ1 hgood_pin hfD pa hbatchD haccD hcov
      (fun hpr => hdecV d pa hcov hPatt hpr) (hshardV d)
    refine hviol fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
    have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
      (by rw [batchPinnedPrunedSpongeAccepts] at haccD; exact haccD)
    refine ⟨w, ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
      ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
      senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
        (fun q hq => (hpairs q hq).2), hbal⟩,
      fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
    · exact Polynomial.natDegree_le_iff_degree_le.mpr
        (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
    · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
      exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
        (heights_of_accepts haccD hhdr) hθ hp hfix (hpairs q hq).1 i hi
  have hmain := stdQro_preKeygen_compressedOracle_bound keygenComp default NT hNT_qb verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun d a H =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
        (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
      P_att (attempt d a) ∧
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
    BadDB hImp hBad
  have hEqSum :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (keygenComp.run H))
            multiArity (pinnedSpongeOracle sys B.toBounds H) (attempt (keygenComp.run H) a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (keygenComp.run H)) B.toBounds
            (attempt (keygenComp.run H) a) ∧
          P_att (attempt (keygenComp.run H) a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt (keygenComp.run H) a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [hkg_run H]
  rw [hEqSum]
  exact hmain

private theorem measProb_drop_true_fieldBase_qrom {S : Type*} [Fintype S] {A B C : S → Prop}
    [DecidablePred fun s => A s ∧ B s ∧ C s]
    [DecidablePred fun s => A s ∧ B s ∧ True ∧ C s] (ψ : QState S) :
    measProb (fun s => A s ∧ B s ∧ C s) ψ =
      measProb (fun s => A s ∧ B s ∧ True ∧ C s) ψ := by
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : A s ∧ B s ∧ C s
  · simp [proj, h]
  · simp [proj, h]

private theorem stdQroFull_fixedKeygenFieldBase_core_qrom
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (θ : ℝ)
    (B : BatchBounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : 32 ≤ fslots)
    (hstep : ∀ d : Digest, PinPcsStep (pinPcs (fslots := fslots) (slots := slots) (width := width)
      multiArity starkModel (sys.withFixedCommit d) θ) ((3 / 4 : ℝ) / 2 ^ 128))
    (hε : ∀ d i, roundErrP starkModel (sys.withFixedCommit d) B.toBounds L ((3 / 4 : ℝ) / 2 ^ 128) i
      ≤ (3 / 4 : ℝ) / 2 ^ 128)
    (hT : fixedTraceOk sys T = true)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs multiArity starkModel (sys.withFixedCommit d) θ
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond
    s₀ sys T θ B multiArity hcap
    (sdoomedPinnedFam starkModel sys θ B.toBounds N Pd)
    (keyedFamily_sdoomedPinnedL starkModel sys θ B.toBounds N Pd)
    (fun d => batchVariant (sys.withFixedCommit d) B.toBounds N)
    Pd (fun _ _ _ h => h) (fun _ _ _ => Iff.rfl) (fun _ => True)
    (fun d a _ _ hpre => batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
      (sys := sys.withFixedCommit d)
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
      (Fp3Model.natCast_inj_le hNp) hpre)
    (fun d γ i proof hi => batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
      (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    hplain hmainW hfixed hheightOk hθ0 hθ1 hgap (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (by positivity) hθ0 hθ1 hgap hL hfslots (hstep d)
        hlen m hd).mono_right (hε d msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  have heq :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          True ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_congr rfl fun H _ => measProb_drop_true_fieldBase_qrom _
  rw [heq]
  refine hmain.trans_eq ?_
  ring

section InnerFieldBaseQrom

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **`61.5`-bit checked full-cap standard-QRO soundness yielding `BatchStatementHoldsFieldBase`**
with ZERO `balanceKeyOk` and ZERO `statementOk`. -/
theorem stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  refine (stdQroFull_fixedKeygenFieldBase_core_qrom s₀ sys T (569 / 1024) B false
    (fun h => absurd h Bool.false_ne_true)
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk hN hNp (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5)
    (by rw [hbl]; norm_num) hfslots
    (fun d => pinPcsStep_bin (by positivity) hfslots hslots hwidth hcommit hquery
      (fun v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs))
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin)
    hT hAdvU hψ0 Q Nv hNv attempt).trans ?_
  exact fullCap_qrom_bound_61_5_fixed hQ (card_pinnedSpongeAns_ge fslots slots width)

/-- **Full-cap `61.5`-bit pre-adversary honest classical keygen standard-QRO soundness for ANY
inner `v6` key passing `Ix.Cert.MultiStark.Pinned.keyOk`** yielding `BatchStatementHoldsFieldBase`
with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**. -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)
          (runWithOracle H
            (advU (pinnedFixedRootH s₀ sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked s₀ sys T
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hT hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) `61.5`-bit corollary for `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5`. -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_sub_one
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)] :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)
          (runWithOracle H
            (advU (pinnedFixedRootH s₀ sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  lt_of_le_of_lt
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys T hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
    (sub_one_of_61_5_fixed hQ)

/-- **Tightened `64.0`-bit unconditional pre-adversary honest classical keygen standard-QRO
soundness for inner `v6` binary-arity yielding `BatchStatementHoldsFieldBase`** (`BatchLogDegLE 23`,
`θ = 553/1024`, `L = 7`, `Q + Nv + 2 * NT ≤ 2^64`), with **ZERO `balanceKeyOk`** and
**ZERO `statementOk`**. -/
theorem stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hmainW := Admissible.mainWidthOk_sound hmainOk
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) :=
    ⟨by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hbl]; norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond
    s₀ sys T (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (keyedFamily_sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (fun d => maxLogDegVariant (sys.withFixedCommit d) B.toBounds (Admissible.boundsMax sys B) 23)
    (fun d => pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
    (fun d msgs chals h => sdoomedPinnedL_pinPcsBin_of_pinPcsBinH (sys.withFixedCommit d)
      B.toBounds (Admissible.boundsMax sys B) (553 / 1024) hbl hpreH hk msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr (fun h => absurd hdeg h))
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hbl hqn hqpow hfslots hslots hwidth
          hcommit hquery) hlen m hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  exact hmain.trans (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Concrete `ixvm-2p23` (4,096 shards, `BatchLogDegLE 23`) `64.0`-bit pre-adversary honest
classical keygen standard-QRO soundness binding `BatchStatementHoldsFieldBase`** with
**ZERO `balanceKeyOk`** and **ZERO `statementOk`**. -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked s₀ sys T B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hT hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) `64.0`-bit corollary for
`ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond`. -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  lt_of_le_of_lt
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys T B hshape hT
      hfslots hslots hcommit hquery hwidth hAdvU hψ0 hQ hNv attempt)
    (sub_one_of_64_fixed hQ)

end InnerFieldBaseQrom

end FixedKeygenFieldBaseQrom

/-! ## Section 3: QROM Acceptance Policy & Compiled IxVM Conclusion Bridge -/

section QromCompiledBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.P3.Pruned CertiFri.P3.GoldilocksExt3 CertiFri.Qrom
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.Stark (System BatchBounds Profile)
open CertiFri.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.Wire (DigestWords)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open Ix.Cert.Release05

/-- Standard-QRO acceptance predicate for a compiled IxVM pinned batch under explicit
verifier-enforced row cap `rowCap ≤ 2^39`: combines CertiFRI's ideal-sponge + Merkle pinned
batch verifier, `BatchCoveredPinned`, Aiur's `MEMSEG = 16` closure-pair message policy
(`Pinned.messagesOk`), and Aiur's weighted row cap (`Pinned.batchRowsOkWithCap rowCap`). -/
def QromAcceptedBatchWithCap {fslots slots width : ℕ}
    (rowCap : Nat) (s₀ : Digest) (key : Key)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width)
    (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
    (pinnedSpongeOracle sys B.toBounds H) pa = true ∧
  BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
  Pinned.messagesOk key pa.batch.preamble.headers.size pa.batch.preamble.messages = true ∧
  Pinned.batchRowsOkWithCap rowCap key pa.batch.preamble = true

/-- Default Goldilocks-ceiling (`rowCap = 2^39`) standard-QRO acceptance predicate. -/
abbrev QromAcceptedBatch {fslots slots width : ℕ}
    (s₀ : Digest) (key : Key)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width)
    (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  QromAcceptedBatchWithCap (2 ^ 39) s₀ key sys B H d pa

/-- Lift an accepted QROM pinned batch satisfying `BatchStatementHoldsFieldBase` directly into
the unified non-vacuous compiled IxVM conclusion `IxVMCompiledConclusion V d8` via
`BatchStatementHoldsFieldBase.plainBase` and
`CompiledChain.compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap`. -/
theorem compiledIxVMConclusion_of_qrom_fieldBase_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap fslots slots width : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest8 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    (hfixed : sys.FixedOk)
    (hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {s₀ d : Digest} {B : BatchBounds}
    {H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchWithCap rowCap s₀ key sys B H d pa)
    (hlk : CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63)
    {d8 : Digest8}
    (hc : batchClaimsFp pa.batch.preamble = [claimFp entryIdx d8])
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    IxVMCompiledConclusion V d8 := by
  obtain ⟨hacc, _, hmsg, hrows⟩ := hQacc
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdr, hm⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdr q.2.2 hm
  have htwo' := twoAdic_of_verifyBatchPinned (sys := sys.withFixedCommit d) hfixed
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have htwo : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  have hFPB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pa.batch.preamble :=
    BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
      Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainC hT hheights htwo
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProg hUnit hFPB
    hmsg hrows hheights htwo hlk hc

private theorem strictOk_parts_qrom {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

private theorem compiledIxVMKeyPin_facts_of_checks_qrom
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hfacts, hclaimLen, himported⟩

private theorem programLink_of_cert_exact_qrom
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest8 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

private theorem verifiedIxVMProgramBoundedArgsWithCap_cast_qrom {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest8 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem constraintsPlainOk_of_keyedPlainOk_qrom
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toPinnedSystem = some sys)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false) :
    CertiFri.Stark.Admissible.constraintsPlainOk sys = true := by
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedPlainOk, hfam] at hplain
  exact hplain

private theorem lookupRows_lt_of_aiurProfile_qrom
    {key : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hbs : Pinned.pinnedBuild key = some sys)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) (Pinned.aiurProfile key).bounds.toBounds pa) :
    CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ (Pinned.aiurProfile key).bounds.lookupRows at hlk
  rw [Pinned.aiurProfile_bounds hbs] at hlk
  have hlt := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
  exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) hlt

private theorem lookupRows_lt_of_ixVm2p23_qrom
    {sys : System Goldilocks Digest} {B : BatchBounds} {d : Digest}
    (hshape : IxVm2p23_4096ShShape sys B)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) :
    CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ B.lookupRows at hlk
  have hitem := hshape.hrowItem
  dsimp only [CertiFri.Exec.Stark.rowItemBound, CertiFri.Stark.BatchBounds.toBounds] at hitem
  omega

private theorem avg_measProb_mono {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q H)]
    {ψ : (X → Y) → QState S}
    (hPQ : ∀ H a, P H a → Q H a) {b : ℝ}
    (hb : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) ≤ b) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b :=
  le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun H _ => measProb_mono (hPQ H) (ψ H)) (by positivity)) hb

private theorem avg_measProb_le_add {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q R : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q H)] [∀ H, DecidablePred (R H)]
    {ψ : (X → Y) → QState S}
    (hPQR : ∀ H a, P H a → Q H a ∨ R H a) {b1 b2 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (R H) (ψ H) ≤ b2) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b1 + b2 := by
  have hsum : ∑ H, measProb (P H) (ψ H) ≤
      ∑ H, measProb (Q H) (ψ H) + ∑ H, measProb (R H) (ψ H) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun H _ => measProb_le_add_of_imp (hPQR H) (ψ H)
  calc (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H)
      ≤ (1 / (Fintype.card (X → Y) : ℝ)) *
          (∑ H, measProb (Q H) (ψ H) + ∑ H, measProb (R H) (ψ H)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) +
          (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (R H) (ψ H) := by ring
    _ ≤ b1 + b2 := add_le_add hb1 hb2

/-! ## Section 4: Driver-Certified Full-Cap `61.5`-Bit & Tightened `64.0`-Bit Single-Run &
`no-False` QROM Headlines -/

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO Single-Run Compiled IxVM Soundness
(`strictOk = true`, `--params-entry` 8-field ABI, parametric `rowCap ≤ 2^39`):**
Zero `balanceKeyOk`, zero `statementOk`, zero `BatchLogDegLE`, zero `hDepth`, zero `hbud`. -/
theorem compiled_ixvm_driver_single_run_qrom61_5_strict_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
          ∃ d8 : Digest8,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            ¬ IxVMCompiledConclusion V d8)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ d8 : Digest8,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              ¬ IxVMCompiledConclusion V d8)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  have hGate := (strictOk_parts_qrom hStrict).1
  have hPtrEq := (strictOk_parts_qrom hStrict).2
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_of_checks_qrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_qrom hb hex hk hsys (rootFactsFields8_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields8_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert hPtrEq hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_qrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts.1, hfacts.2.1, hfacts.2.2, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  have hq := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    hkey hsys hT hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt
  refine avg_measProb_mono (fun H a hE => ?_) hq
  obtain ⟨hQacc, d8, hcl, hnot⟩ := hE
  refine ⟨hQacc.1, hQacc.2.1, fun hFB => hnot ?_⟩
  exact compiledIxVMConclusion_of_qrom_fieldBase_withCap V L hProgL hLUnit hfixedOk hplainC hT
    hQacc (lookupRows_lt_of_aiurProfile_qrom hbs hQacc.2.1) hcl hFB

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO Single-Run Compiled IxVM Soundness
(`rowCap = 2^39`, `strictOk = true`, `--params-entry` 8-field ABI).** -/
theorem compiled_ixvm_driver_single_run_qrom61_5_strict (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
          ∃ d8 : Digest8,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            ¬ IxVMCompiledConclusion V d8)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            ∃ d8 : Digest8,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              ¬ IxVMCompiledConclusion V d8)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_single_run_qrom61_5_strict_withCap V hFrontDrv hLinkDrv hStrict
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `Check` `no-False` Headline (`VSet.{u}`,
parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom61_5_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, d8, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, d8, hcl, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `Check` `no-False` Headline (`VSet.{u}`,
`rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap hΩ hFrontDrv hLinkDrv hStrict
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `CheckEnv` `no-False` Headline (`VSet.{u}`,
parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom61_5_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, d8, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, d8, hcl, fun hConc =>
    hNot (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `CheckEnv` `no-False` Headline (`VSet.{u}`,
`rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap hΩ hFrontDrv hLinkDrv hStrict
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO Single-Run Compiled IxVM
Soundness (`BatchLogDegLE 23`, `IxVm2p23_4096ShShape`, `strictOk = true`, `--params-entry`
8-field ABI, parametric `rowCap ≤ 2^39`):**
Zero `balanceKeyOk`, zero `statementOk`, zero `sys.maxLogDegree ≤ 23` restriction, zero `hDepth`. -/
theorem compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ∃ d8 : Digest8,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            ¬ IxVMCompiledConclusion V d8)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ d8 : Digest8,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              ¬ IxVMCompiledConclusion V d8)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  have hGate := (strictOk_parts_qrom hStrict).1
  have hPtrEq := (strictOk_parts_qrom hStrict).2
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_of_checks_qrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_qrom hb hex hk hsys (rootFactsFields8_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields8_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert hPtrEq hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_qrom hsys hcommit hplain hfixed
  obtain ⟨_, _, _, hcpow, hadm, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts.1, hfacts.2.1, hfacts.2.2, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  have hq := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    B hshape hT hfslots hslots (hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQ hNv attempt
  refine avg_measProb_mono (fun H a hE => ?_) hq
  obtain ⟨hQacc, hdeg, d8, hcl, hnot⟩ := hE
  refine ⟨hQacc.1, hQacc.2.1, hdeg, fun hFB => hnot ?_⟩
  exact compiledIxVMConclusion_of_qrom_fieldBase_withCap V L hProgL hLUnit hfixedOk hplainC hT
    hQacc (lookupRows_lt_of_ixVm2p23_qrom hshape hQacc.2.1) hcl hFB

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO Single-Run Compiled IxVM
Soundness (`rowCap = 2^39`, `strictOk = true`, `--params-entry` 8-field ABI).** -/
theorem compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict
    (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ∃ d8 : Digest8,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            ¬ IxVMCompiledConclusion V d8)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ d8 : Digest8,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              ¬ IxVMCompiledConclusion V d8)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap V hFrontDrv hLinkDrv hStrict
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `Check` `no-False` Headline
(`VSet.{u}`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, hdeg, d8, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, hdeg, d8, hcl, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `Check` `no-False` Headline
(`VSet.{u}`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap hΩ hFrontDrv hLinkDrv
    hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `CheckEnv` `no-False` Headline
(`VSet.{u}`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, hdeg, d8, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, hdeg, d8, hcl, fun hConc =>
    hNot (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `CheckEnv` `no-False` Headline
(`VSet.{u}`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attempt : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
            IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d8 : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d8] ∧
              IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap hΩ hFrontDrv hLinkDrv
    hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hshape hDepthCap hHfuel

/-! ## Section 5: Post-Quantum Standard-QRO Two-Run (`Binding + Check` & `Binding + CheckEnv`)
Headlines (`ModulesArtifact` + Born-Rule Union Bound) -/

private theorem driver_two_run_qrom61_5_core (V : Type w) [Ix.Kernel.SetTheory V]
    (Rel : Digest8 → Digest8 → Prop)
    (hRel : ∀ {dB dA : Digest8},
      IxVMCompiledConclusion V dB → IxVMCompiledConclusion V dA → Rel dA dB)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            ¬ Rel dA dB)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            ∃ dB dA : Digest8,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ Rel dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  have hGate := (strictOk_parts_qrom hStrict).1
  have hPtrEq := (strictOk_parts_qrom hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_of_checks_qrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_qrom hb hex hk hsys (rootFactsFields8_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields8_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert hPtrEq hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_qrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hMod, hfacts.1, hfacts.2.1, hfacts.2.2, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  let B := (Pinned.aiurProfile key).bounds
  have hB := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys T
    hkey hsys hT hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys T
    hkey hsys hT hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptA
  refine (avg_measProb_le_add (fun H a hE => ?_) hB hA).trans_eq (by ring)
  obtain ⟨hQB, hQA, dB, dA, hclB, hclA, hnot⟩ := hE
  by_contra hcon
  rw [not_or] at hcon
  have hFBB : BatchStatementHoldsFieldBase starkModel sys T B
      (attemptB (pinnedFixedRootH s₀ sys T B.toBounds H) a).batch.preamble := by
    by_contra hnb
    exact hcon.1 ⟨hQB.1, hQB.2.1, hnb⟩
  have hFBA : BatchStatementHoldsFieldBase starkModel sys T B
      (attemptA (pinnedFixedRootH s₀ sys T B.toBounds H) a).batch.preamble := by
    by_contra hna
    exact hcon.2 ⟨hQA.1, hQA.2.1, hna⟩
  have cB := compiledIxVMConclusion_of_qrom_fieldBase_withCap V L hProgL hLUnit hfixedOk hplainC hT
    hQB (lookupRows_lt_of_aiurProfile_qrom hbs hQB.2.1) hclB hFBB
  have cA := compiledIxVMConclusion_of_qrom_fieldBase_withCap V L hProgL hLUnit hfixedOk hplainC hT
    hQA (lookupRows_lt_of_aiurProfile_qrom hbs hQA.2.1) hclA hFBA
  exact hnot (hRel cB cA)

private theorem driver_two_run_qrom64_core (V : Type w) [Ix.Kernel.SetTheory V]
    (Rel : Digest8 → Digest8 → Prop)
    (hRel : ∀ {dB dA : Digest8},
      IxVMCompiledConclusion V dB → IxVMCompiledConclusion V dA → Rel dA dB)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            ¬ Rel dA dB)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ dB dA : Digest8,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ Rel dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  have hGate := (strictOk_parts_qrom hStrict).1
  have hPtrEq := (strictOk_parts_qrom hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_of_checks_qrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_qrom hb hex hk hsys (rootFactsFields8_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields8_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert hPtrEq hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_qrom hsys hcommit hplain hfixed
  obtain ⟨_, _, _, hcpow, hadm, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hMod, hfacts.1, hfacts.2.1, hfacts.2.2, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  have hB := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys T B hshape hT
    hfslots hslots (hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQ hNv attemptB
  have hA := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys T B hshape hT
    hfslots hslots (hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQ hNv attemptA
  refine (avg_measProb_le_add (fun H a hE => ?_) hB hA).trans_eq (by ring)
  obtain ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, hnot⟩ := hE
  by_contra hcon
  rw [not_or] at hcon
  have hFBB : BatchStatementHoldsFieldBase starkModel sys T B
      (attemptB (pinnedFixedRootH s₀ sys T B.toBounds H) a).batch.preamble := by
    by_contra hnb
    exact hcon.1 ⟨hQB.1, hQB.2.1, hdegB, hnb⟩
  have hFBA : BatchStatementHoldsFieldBase starkModel sys T B
      (attemptA (pinnedFixedRootH s₀ sys T B.toBounds H) a).batch.preamble := by
    by_contra hna
    exact hcon.2 ⟨hQA.1, hQA.2.1, hdegA, hna⟩
  have cB := compiledIxVMConclusion_of_qrom_fieldBase_withCap V L hProgL hLUnit hfixedOk hplainC hT
    hQB (lookupRows_lt_of_ixVm2p23_qrom hshape hQB.2.1) hclB hFBB
  have cA := compiledIxVMConclusion_of_qrom_fieldBase_withCap V L hProgL hLUnit hfixedOk hplainC hT
    hQA (lookupRows_lt_of_ixVm2p23_qrom hshape hQA.2.1) hclA hFBA
  exact hnot (hRel cB cA)

/-- **Driver-Certified Full-Cap Two-Run (`~61.0b`) Standard-QRO Compiled IxVM Soundness
(`ModulesArtifact` + `IxVMTwoRunConclusion`, `strictOk = true`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_qrom61_5_strict_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            ¬ IxVMTwoRunConclusion V dA dB)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            ∃ dB dA : Digest8,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  driver_two_run_qrom61_5_core V (IxVMTwoRunConclusion V)
    (fun hB hA => ixvmTwoRunConclusion_of_conclusions V hB hA)
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
    hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap Two-Run (`~61.0b`) Standard-QRO Compiled IxVM Soundness
(`ModulesArtifact` + `IxVMTwoRunConclusion`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_qrom61_5_strict (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            ¬ IxVMTwoRunConclusion V dA dB)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
            ∃ dB dA : Digest8,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_two_run_qrom61_5_strict_withCap V hFrontDrv hLinkDrv hStrict
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hDepthCap hHfuel

/-- **Driver-Certified Full-Cap Two-Run `Binding + Check` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hfacts, hcl, himp, hbound⟩ :=
    driver_two_run_qrom61_5_core.{u + 1} Ix.Kernel.VSet.{u}
      (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
      (fun hB hA => ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Driver-Certified Full-Cap Two-Run `Binding + Check` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
    hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap Two-Run `Binding + CheckEnv` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hfacts, hcl, himp, hbound⟩ :=
    driver_two_run_qrom61_5_core.{u + 1} Ix.Kernel.VSet.{u}
      (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
      (fun hB hA => ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Driver-Certified Full-Cap Two-Run `Binding + CheckEnv` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
    hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run (`~63.5b`) Standard-QRO Compiled
IxVM Soundness (`ModulesArtifact` + `IxVMTwoRunConclusion`, `BatchLogDegLE 23`,
`IxVm2p23_4096ShShape`, `strictOk = true`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            ¬ IxVMTwoRunConclusion V dA dB)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ dB dA : Digest8,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  driver_two_run_qrom64_core V (IxVMTwoRunConclusion V)
    (fun hB hA => ixvmTwoRunConclusion_of_conclusions V hB hA)
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
    hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run (`~63.5b`) Standard-QRO Compiled
IxVM Soundness (`ModulesArtifact` + `IxVMTwoRunConclusion`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict
    (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            ¬ IxVMTwoRunConclusion V dA dB)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ dB dA : Digest8,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap V hFrontDrv hLinkDrv hStrict
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT
    hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + Check` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hfacts, hcl, himp, hbound⟩ :=
    driver_two_run_qrom64_core.{u + 1} Ix.Kernel.VSet.{u}
      (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
      (fun hB hA => ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, hdegB, hdegA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + Check` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
    hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + CheckEnv` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hfacts, hcl, himp, hbound⟩ :=
    driver_two_run_qrom64_core.{u + 1} Ix.Kernel.VSet.{u}
      (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
      (fun hB hA => ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
      hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, hdegB, hdegA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + CheckEnv` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q Nv : ℕ}
      (_hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
      (_hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
      (attemptB attemptA : Digest →
        PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
          QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
          BatchLogDegLE 23 (attemptB d a) ∧
          BatchLogDegLE 23 (attemptA d a) ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
            batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧
            QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧
            BatchLogDegLE 23 (attemptB d a) ∧
            BatchLogDegLE 23 (attemptA d a) ∧
            ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                  dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey
    hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

end QromCompiledBridge

/-! ## Section 5B: Single-Shared-Quantum-Oracle Multi-Circuit Standard-QRO Engine & Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled `IxVM` E2E Headlines -/

section SharedMultiCircuitQrom

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.P3.Pruned CertiFri.P3.GoldilocksExt3 CertiFri.Qrom
open CertiFri.Stark CertiFri.Stark.Model CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Fri CertiFri.PcsRbr
open CertiFri.P3.KeyChecked CertiFri.Audit05Qrom64
open CertiFri.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks certifiedCutoverChecks_implies_hyps
   activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap
   verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendConcl_of_fieldPlainBase_bounded_withCap
   frontendIxVMComposedConclusion_of_conclusions)
open Ix.Cert.Release05

/-- Shared finite ideal-sponge + Merkle query domain covering arbitrary dominating bounds
`(stepMax, chunkMax, rowMax)`. -/
abbrev SharedSpongeQuery (stepMax chunkMax rowMax : ℕ) : Type :=
  BoundedSpongeQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax

/-- Shared concrete ideal-sponge + Merkle oracle induced by
`H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width`. -/
noncomputable abbrev sharedSpongeOracle {fslots slots width : ℕ} (stepMax chunkMax rowMax : ℕ)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
  concreteSpongeOracle Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax H

/-- Honest classical pre-adversary fixed-trace commitment root under the shared concrete
ideal-sponge + Merkle oracle `H`. -/
noncomputable def sharedFixedRootH {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (stepMax chunkMax rowMax : ℕ)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    Digest :=
  Merkle.root
    (inputHasher starkModel.toFieldModel
      (hasherOf (spongeToFS s₀ (sharedSpongeOracle stepMax chunkMax rowMax H))))
    (fixedMatsF starkModel sys T)

/-- Joint two-circuit sponge step bound dominating both `(sysF, BF)` and `(sysV, BV)`. -/
def twoCircuitStepMax (BF BV : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps BF.toBounds 32) (pinnedSpongeMaxSteps BV.toBounds 32)

/-- Joint two-circuit sponge chunk bound dominating both `(sysF, BF)` and `(sysV, BV)`. -/
def twoCircuitChunkMax (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sysF BF.toBounds 3 32) (pinnedSpongeChunkMax sysV BV.toBounds 3 32)

/-- Joint two-circuit Merkle row-width bound dominating both `sysF` and `sysV`. -/
def twoCircuitRowMax (sysF sysV : System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sysF 3 3) (pinnedSpongeRowMax sysV 3 3)

/-- Unified finite ideal-sponge + Merkle query domain shared by two distinct pinned STARK circuits
`(sysF, BF)` and `(sysV, BV)`. -/
abbrev TwoCircuitSpongeQuery (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds) : Type :=
  SharedSpongeQuery (twoCircuitStepMax BF BV)
    (twoCircuitChunkMax sysF BF sysV BV)
    (twoCircuitRowMax sysF sysV)

private theorem inSpongeQueryBound_mono {s₁ s₂ c₁ c₂ r₁ r₂ : ℕ}
    (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂)
    {q : _} :
    InSpongeQueryBound (F := Goldilocks) (EF := GoldilocksExt3) (D_dig := Digest) (K := Fp3Model)
      s₁ c₁ r₁ q →
    InSpongeQueryBound (F := Goldilocks) (EF := GoldilocksExt3) (D_dig := Digest) (K := Fp3Model)
      s₂ c₂ r₂ q := by
  cases q with
  | chal i prev m =>
    intro ⟨hi, hlen⟩
    exact ⟨Nat.lt_of_lt_of_le hi hs, hlen.trans hc⟩
  | other hq =>
    cases hq with
    | rows xs => intro hsz; exact hsz.trans hr
    | node _ _ => intro _; trivial

private theorem compInDomain_concreteEncQuery_mono {fslots slots width : ℕ}
    {s₁ s₂ c₁ c₂ r₁ r₂ : ℕ} (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂)
    {α : Type*}
    {c : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) α}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q} :
    CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model s₁ c₁ r₁) c f →
    CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model s₂ c₂ r₂) c f := by
  induction c with
  | pure _ => intro _; trivial
  | queryBind q k ih =>
    intro ⟨hq, hk⟩
    refine ⟨?_, ih (f q) hk⟩
    unfold concreteEncQuery at hq ⊢
    split_ifs at hq with h1
    · have h2 := inSpongeQueryBound_mono hs hc hr h1
      simp [h2]
    · simp at hq

private theorem measProb_congr_pred {S : Type*} [Fintype S]
    {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]
    {ψ₁ ψ₂ : QState S} (hPQ : ∀ s, P s ↔ Q s) (hψ : ψ₁ = ψ₂) :
    measProb P ψ₁ = measProb Q ψ₂ := by
  subst hψ
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s
  · simp [proj, hP, (hPQ s).mp hP]
  · simp [proj, hP, mt (hPQ s).mpr hP]

/-- **Dominating-Domain & Multi-Keygen Pre-Adversary Honest Classical Keygen Standard-QRO Theorem
yielding `BatchStatementHoldsFieldBase`** with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**:
generalizes `stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond` to ANY finite query
domain `SharedSpongeQuery stepMax chunkMax rowMax` dominating `(sys, B)` and ANY `NT_all`-query
pre-adversary honest classical keygen `keygenComp : OracleComp ... D_out` whose projection `projD`
equals `sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H` — enabling true single-shared-oracle
two-circuit QROM composition! -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        CertiFri.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        P_att (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          P_att (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepOwn := pinnedSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        batchComp s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
          (attempt dout a)
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempt dout a)).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempt dout a)).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbrSound_collapseDoomed h0 (hstep_doomedAll hkeyed h0 hstepFam) stepOwn
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [CertiFri.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (Nv + NT) = Q + Nv + NT + NT_all := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds (attempt dout a) ∧
        P_att (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨haccH, hcov, hPatt, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set pa := attempt dout a
    set d := projD dout
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdomH : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      rw [compInDomain_bind]
      refine ⟨compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _, ?_⟩
      exact compInDomain_concreteEncQuery_mono hstepMax hchunkMax hrowMax
        (compInDomain_batchComp_of_accepts s₀ starkModel sys' B.toBounds multiArity hcap hfixed
          (sharedSpongeOracle stepMax chunkMax rowMax H) pa haccH hcov)
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hXH hXD hdomH
    obtain ⟨l', _, hlu, _, hgood⟩ := goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam)
      s₀ stepOwn D hnoBad
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v hqv => by
      simp [f_D, ← hlu q, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v := fun q v hqv =>
      hfD q v (by rw [hlu q]; exact hlD q v hqv)
    obtain ⟨r_out, l₁, hroot_ver, hbatch_ver⟩ := outcome_bind.mp hout_ver
    have hl₁_H : ∀ q v, l₁.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hbatch_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      change r_out = projD dout
      rw [hd_eq, hkg_proj H, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have haccD : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
        hcap hfixed hmainW hbatch_ver hlH hlfD hcov haccH
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hbatch_ver.prefix))
    have hbatchD : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa)
        l' ((verComp dout a).run H) l' :=
      outcome_of_dlookup_subset hbatch_ver (fun q v hqv => by rw [hlu q]; exact hlD q v hqv)
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hgood_pin : GoodLogSponge
        (sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d)) s₀ stepOwn l' := by
      have heqFam : doomedFam d =
          sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d) :=
        funext fun msgs => funext fun chals => propext (hDom d msgs chals)
      exact heqFam ▸ hgood_d
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts haccD hcov
    have hpre : PreOk sys B.toBounds pa.batch.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have hviol := verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ starkModel sys' θ B.toBounds
      multiArity hcap (V d) (Pd d) (hPd d) hplain Fp3Model.two_ne_zero
      hfixed hheightOk hmainW hθρ hθ1 hgood_pin hfD pa hbatchD haccD hcov
      (fun hpr => hdecV d pa hcov hPatt hpr) (hshardV d)
    refine hviol fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
    have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
      (by rw [batchPinnedPrunedSpongeAccepts] at haccD; exact haccD)
    refine ⟨w, ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
      ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
      senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
        (fun q hq => (hpairs q hq).2), hbal⟩,
      fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
    · exact Polynomial.natDegree_le_iff_degree_le.mpr
        (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
    · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
      exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
        (heights_of_accepts haccD hhdr) hθ hp hfix (hpairs q hq).1 i hi
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds (attempt dout a) ∧
      P_att (attempt dout a) ∧
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
    BadDB hImp hBad

/-- Full-cap `61.5`-bit shared-oracle multi-keygen standard-QRO soundness for any inner `v6` key
passing `Pinned.keyOk`, yielding `BatchStatementHoldsFieldBase` with ZERO `balanceKeyOk` and
ZERO `statementOk`. -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hkey : Pinned.keyOk key = true) (hsys : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps (Pinned.aiurProfile key).bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys (Pinned.aiurProfile key).bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : (Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Pinned.aiurProfile key).bounds.toBounds (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T
            (Pinned.aiurProfile key).bounds (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Pinned.aiurProfile key).bounds.toBounds (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T
              (Pinned.aiurProfile key).bounds (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro NT
  let B := (Pinned.aiurProfile key).bounds
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs false starkModel (sys.withFixedCommit d) (569 / 1024)
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
    s₀ sys T (569 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFam starkModel sys (569 / 1024) B.toBounds _ Pd)
    (keyedFamily_sdoomedPinnedL starkModel sys (569 / 1024) B.toBounds _ Pd)
    (fun d => batchVariant (sys.withFixedCommit d) B.toBounds _)
    Pd (fun _ _ _ h => h) (fun _ _ _ => Iff.rfl) (fun _ => True)
    (fun d a _ _ hpre => batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
      (sys := sys.withFixedCommit d)
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
      (Fp3Model.natCast_inj_le hNp) hpre)
    (fun d γ i proof hi => batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
      (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (L := 5) (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (569 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num)
        (show ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) < (5 : ℕ) + 1 by
          change ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (5 : ℕ) + 1
          rw [hbl]; norm_num)
        hfslots
        (pinPcsStep_bin (by positivity) hfslots hslots hwidth (hcpow.trans hwidth)
          (show (sys.withFixedCommit d).fri.queryPowBits ≤ width by
            change sys.fri.queryPowBits ≤ width; omega)
          (fun v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs))
        hlen m hd).mono_right
        (roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  have heq :
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d)
              (Pinned.aiurProfile key).bounds.toBounds (attempt dout a) ∧
            ¬ BatchStatementHoldsFieldBase starkModel sys T
                (Pinned.aiurProfile key).bounds (attempt dout a).batch.preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
            True ∧
            ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => ?_) rfl
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [heq]
  have hQ' : ((Q + NT_aux) + Nv + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + Nv + 2 * NT = Q + Nv + 2 * NT + NT_aux := by omega
    rw [this]; exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT)
    hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + Nv + NT + (NT + NT_aux) = (Q + NT_aux) + Nv + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  calc 32 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
        96 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
      = 24 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by ring
    _ ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + (Nv : ℝ) + 2 * (NT : ℝ)) ^ 2) / (2 : ℝ) ^ 123) := harith
    _ = (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by push_cast; ring

/-- Tightened `64.0`-bit `ixvm-2p23` shared-oracle multi-keygen standard-QRO soundness yielding
`BatchStatementHoldsFieldBase` with ZERO `balanceKeyOk` and ZERO `statementOk`. -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
        BatchLogDegLE 23 (attempt dout a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt dout a) ∧
          BatchLogDegLE 23 (attempt dout a) ∧
          ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt dout a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hshape.hadm
  have hmainW := Admissible.mainWidthOk_sound hshape.hmainOk
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) :=
    ⟨by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hshape.hlogBlowup]; norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
    s₀ sys T (553 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (keyedFamily_sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (fun d => maxLogDegVariant (sys.withFixedCommit d) B.toBounds (Admissible.boundsMax sys B) 23)
    (fun d => pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
    (fun d msgs chals h => sdoomedPinnedL_pinPcsBin_of_pinPcsBinH (sys.withFixedCommit d)
      B.toBounds (Admissible.boundsMax sys B) (553 / 1024) hshape.hlogBlowup hpreH hk msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hshape.hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr (fun h => absurd hdeg h))
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hshape.hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hshape.hlogBlowup]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hshape.hlogBlowup]; norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hshape.hlogBlowup hshape.hnumQueries
          hshape.hqueryPow hfslots hslots hwidth hcommit hquery) hlen m hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  have hQ' : (Q + NT_aux) + Nv + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + Nv + NT + (NT + NT_aux) = (Q + NT_aux) + Nv + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast; ring

/-- Standard-QRO acceptance predicate against a shared dominating oracle
`SharedSpongeQuery stepMax chunkMax rowMax` under verifier-enforced `rowCap ≤ 2^39`. -/
def QromAcceptedBatchSharedWithCap {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (rowCap : Nat) (s₀ : Digest) (key : Key)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
    (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
  BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
  Pinned.messagesOk key pa.batch.preamble.headers.size pa.batch.preamble.messages = true ∧
  Pinned.batchRowsOkWithCap rowCap key pa.batch.preamble = true

/-- Default Goldilocks-ceiling (`rowCap = 2^39`) shared-QRO acceptance predicate. -/
abbrev QromAcceptedBatchShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (s₀ : Digest) (key : Key)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax (2 ^ 39) s₀ key sys B H d pa

/-- Lift a shared-QRO accepted compiled-IxVM batch satisfying `BatchStatementHoldsFieldBase`
into `IxVMCompiledConclusion V d8`. -/
theorem compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {stepMax chunkMax rowMax rowCap fslots slots width : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest8 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    (hfixed : sys.FixedOk)
    (hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {s₀ d : Digest} {B : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCap s₀ key sys B H d pa)
    (hlk : CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63)
    {d8 : Digest8}
    (hc : batchClaimsFp pa.batch.preamble = [claimFp entryIdx d8])
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    IxVMCompiledConclusion V d8 := by
  obtain ⟨hacc, _, hmsg, hrows⟩ := hQacc
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdr, hm⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdr q.2.2 hm
  have htwo' := twoAdic_of_verifyBatchPinned (sys := sys.withFixedCommit d) hfixed
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have htwo : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  have hFPB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pa.batch.preamble :=
    BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
      Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainC hT hheights htwo
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProg hUnit hFPB
    hmsg hrows hheights htwo hlk hc

/-- Lift a shared-QRO accepted compiled-Frontend (`verifyElabIxonLitePure`) batch satisfying
`BatchStatementHoldsFieldBase` into `CompiledElabIxonLiteConclusion d8`. -/
theorem compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap
    {stepMax chunkMax rowMax rowCap fslots slots width : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest8 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    (hfixed : sys.FixedOk)
    (hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {s₀ d : Digest} {B : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCap s₀ key sys B H d pa)
    (hlk : CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63)
    {d8 : Digest8}
    (hc : batchClaimsFp pa.batch.preamble = [claimFp entryIdx d8])
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    CompiledElabIxonLiteConclusion d8 := by
  obtain ⟨hacc, _, hmsg, hrows⟩ := hQacc
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdr, hm⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdr q.2.2 hm
  have htwo' := twoAdic_of_verifyBatchPinned (sys := sys.withFixedCommit d) hfixed
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have htwo : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  have hFPB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pa.batch.preamble :=
    BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
      Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainC hT hheights htwo
  exact frontendConcl_of_fieldPlainBase_bounded_withCap
    (fun p _ hOk hv => ⟨p, hOk, hv, IxCCAiur.Frontend.Semantics.verifyElabIxonLitePure_sound hv⟩)
    L hProg hUnit hFPB hmsg hrows hheights htwo hlk hc

private theorem verifiedFrontendProgramBoundedArgsWithCap_cast_qrom {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest8 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₂) :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem two_circuit_shared_qrom61_5_combine
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (keyF keyV : Key)
    (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks)
    (hkeyF : Pinned.keyOk keyF = true) (hsysF : keyF.toPinnedSystem = some sysF)
    (hTF : fixedTraceOk sysF TF = true)
    (hkeyV : Pinned.keyOk keyV = true) (hsysV : keyV.toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hfslots : 32 ≤ fslots)
    (hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
          sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
          sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q NvF NvV : ℕ}
    (hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
    (hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
    (hNvF : (Pinned.aiurProfile keyF).bounds.toBounds.shards *
      shardQueriesPinnedSponge sysF (Pinned.aiurProfile keyF).bounds.toBounds 32 ≤ NvF)
    (hNvV : (Pinned.aiurProfile keyV).bounds.toBounds.shards *
      shardQueriesPinnedSponge sysV (Pinned.aiurProfile keyV).bounds.toBounds 32 ≤ NvV)
    (attemptF attemptV : Digest × Digest →
      TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (PBad : (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop)
    [∀ H, DecidablePred (PBad H)]
    (hImp : ∀ H a, PBad H a →
      let BF := (Pinned.aiurProfile keyF).bounds
      let BV := (Pinned.aiurProfile keyV).bounds
      let stepMax := twoCircuitStepMax BF BV
      let chunkMax := twoCircuitChunkMax sysF BF sysV BV
      let rowMax := twoCircuitRowMax sysF sysV
      let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
      let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
      let ds := (dF_H, dV_H)
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysF.withFixedCommit dF_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptF ds a) = true ∧
        BatchCoveredPinned (sysF.withFixedCommit dF_H) BF.toBounds (attemptF ds a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble) ∨
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit dV_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptV ds a) = true ∧
        BatchCoveredPinned (sysV.withFixedCommit dV_H) BV.toBounds (attemptV ds a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptV ds a).batch.preamble)) :
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro BF BV stepMax chunkMax rowMax NTF NTV
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let kgF : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysF TF))
  let kgV : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysV TV))
  let kgPair : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
    kgF.bind fun dF => kgV.bind fun dV => .pure (dF, dV)
  have hkgF_qb : kgF.QueryBound NTF :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgV_qb : kgV.QueryBound NTV :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgPair_qbF : kgPair.QueryBound (NTF + NTV) :=
    (hkgF_qb.bind fun _ => hkgV_qb.bind fun _ => queryBound_pure _ 0).mono (by omega)
  have hkgPair_qbV : kgPair.QueryBound (NTV + NTF) := hkgPair_qbF.mono (by omega)
  have hkgF_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgF.run H = sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgF, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysF TF (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgV_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgV.run H = sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgV, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysV TV (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgPair_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgPair.run H = (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                      sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) := fun H => by
    simp [kgPair, OracleComp.run_bind, OracleComp.run_pure, hkgF_run H, hkgV_run H]
  have hslotsF : sysF.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots
  have hslotsV : sysV.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots
  have hBoundF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ keyF sysF TF hkeyF hsysF hTF
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    kgPair (default, default) Prod.fst NTV hkgPair_qbF
    (fun H => congrArg Prod.fst (hkgPair_run H))
    hfslots hslotsF hwidth hAdvU hψ0 hQF hNvF attemptF
  have hBoundV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ keyV sysV TV hkeyV hsysV hTV
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    kgPair (default, default) Prod.snd NTF hkgPair_qbV
    (fun H => congrArg Prod.snd (hkgPair_run H))
    hfslots hslotsV hwidth hAdvU hψ0 hQV hNvV attemptV
  have hSumEq :
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H (advU (kgPair.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred (fun _ => Iff.rfl) (by rw [hkgPair_run H])
  rw [hSumEq]
  refine avg_measProb_le_add (fun H a hE => ?_) hBoundF hBoundV
  have hOr := hImp H a hE
  rw [hkgPair_run H]
  exact hOr

private theorem two_circuit_shared_qrom64_combine
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds)
    (hshapeF : IxVm2p23_4096ShShape sysF BF) (hTF : fixedTraceOk sysF TF = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV) (hTV : fixedTraceOk sysV TV = true)
    (hfslots : 32 ≤ fslots)
    (hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
    (hcommitF : sysF.fri.commitPowBits ≤ width) (hcommitV : sysV.fri.commitPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q NvF NvV : ℕ}
    (hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
    (hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
    (hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
    (hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (attemptF attemptV : Digest × Digest →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (PBad : (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) → Prop)
    [∀ H, DecidablePred (PBad H)]
    (hImp : ∀ H a, PBad H a →
      let stepMax := twoCircuitStepMax BF BV
      let chunkMax := twoCircuitChunkMax sysF BF sysV BV
      let rowMax := twoCircuitRowMax sysF sysV
      let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
      let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
      let ds := (dF_H, dV_H)
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysF.withFixedCommit dF_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptF ds a) = true ∧
        BatchCoveredPinned (sysF.withFixedCommit dF_H) BF.toBounds (attemptF ds a) ∧
        BatchLogDegLE 23 (attemptF ds a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble) ∨
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit dV_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptV ds a) = true ∧
        BatchCoveredPinned (sysV.withFixedCommit dV_H) BV.toBounds (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptV ds a).batch.preamble)) :
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro stepMax chunkMax rowMax NTF NTV
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let kgF : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysF TF))
  let kgV : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysV TV))
  let kgPair : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
    kgF.bind fun dF => kgV.bind fun dV => .pure (dF, dV)
  have hkgF_qb : kgF.QueryBound NTF :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgV_qb : kgV.QueryBound NTV :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgPair_qbF : kgPair.QueryBound (NTF + NTV) :=
    (hkgF_qb.bind fun _ => hkgV_qb.bind fun _ => queryBound_pure _ 0).mono (by omega)
  have hkgPair_qbV : kgPair.QueryBound (NTV + NTF) := hkgPair_qbF.mono (by omega)
  have hkgF_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgF.run H = sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgF, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysF TF (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgV_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgV.run H = sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgV, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysV TV (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgPair_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgPair.run H = (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                      sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) := fun H => by
    simp [kgPair, OracleComp.run_bind, OracleComp.run_pure, hkgF_run H, hkgV_run H]
  have hslotsF : sysF.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots
  have hslotsV : sysV.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots
  have hBoundF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sysF TF BF hshapeF hTF
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    kgPair (default, default) Prod.fst NTV hkgPair_qbF
    (fun H => congrArg Prod.fst (hkgPair_run H))
    hfslots hslotsF hcommitF (hshapeF.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hBoundV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sysV TV BV hshapeV hTV
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    kgPair (default, default) Prod.snd NTF hkgPair_qbV
    (fun H => congrArg Prod.snd (hkgPair_run H))
    hfslots hslotsV hcommitV (hshapeV.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hSumEq :
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H (advU (kgPair.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred (fun _ => Iff.rfl) (by rw [hkgPair_run H])
  rw [hSumEq]
  refine avg_measProb_le_add (fun H a hE => ?_) hBoundF hBoundV
  have hOr := hImp H a hE
  rw [hkgPair_run H]
  exact hOr

/-- **Post-Quantum Single-Shared-Quantum-Oracle Full-Cap (`~61.0b`) Frontend
(`verifyElabIxonLitePure`) → `IxonLite` → Driver-Certified Compiled `IxVM` → `VSet.{u}` & `no-False`
E2E Soundness Headline (Parametric `rowCapF, rowCapV ≤ 2^39`, `strictOk = true`):**
In ONE single shared standard-QRO experiment over `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width`:
1. Honest classical pre-adversary keygen computes `(dF_H, dV_H)` against `H` (`NTF + NTV` queries)
   before adversary query `0`;
2. A single `Q`-query quantum adversary `advU (dF_H, dV_H)` interacts quantumly with `H` via
   `permOracleV pinnedOpY` and outputs `(attemptF, attemptV)`;
3. The uniform-average Born-rule probability that BOTH batches are accepted while their claims
   `(dF, dV)` fail `FrontendIxVMComposedConclusion hΩ dF dV` (elaborated `IxonLiteEnv`, concrete
   `VSet.{u}` `Model` + `Consistent env`, pure 3-way run-hashed `no-False`, and exact `IxonLite`
   constant agreement + `¬ IsRefFalseConst`) is bounded by
   `(7/8) * ((Q + NvF + 2*NTF + NTV)^2 / 2^123) + (7/8) * ((Q + NvV + 2*NTV + NTF)^2 / 2^123)`.
ZERO `balanceKeyOk`, ZERO `statementOk`, ZERO `BatchLogDegLE`, ZERO `hDepth`. -/
theorem compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    -- Compiled Frontend (`verifyElabIxonLitePure`)
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    -- Driver-Certified Compiled IxVM (`strictOk = true`)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ dF dV : Digest8,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV)],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ dF dV : Digest8,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hGateV := (strictOk_parts_qrom hStrictV).1
  have hPtrEqV := (strictOk_parts_qrom hStrictV).2
  have hCutV := certifiedCutoverChecks_implies_hyps lV fuelEraseMinV false rootIdxV (some frV) hGateV
  obtain ⟨_, _, _, selV, hfindV, hnameV⟩ := hCutV.aliasSelected
  have hentriesV : lV.prepared.entries = [lV.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrvV ⟨selV, hfindV, hnameV⟩
  have hModV : Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) :=
    ⟨certV.toModulesArtifact lV.prepared hentriesV⟩
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hrootV' := hrootV
  rw [callableIndexFast_eq] at hrootV'
  have hfactsF := compiledIxVMKeyPin_facts_of_checks_qrom hsysF hdecF hfixedF hpinF
  have hfactsV := compiledIxVMKeyPin_facts_of_checks_qrom hsysV hdecV hfixedV hpinV
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_qrom hbF hexF hkF hsysF (rootFactsFields8_of_checks hrootF')
  obtain ⟨hcommitV, LV, hLresV, hLcertV⟩ :=
    programLink_of_cert_exact_qrom hbV hexV hkV hsysV (rootFactsFields8_of_checks hrootV')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields8_of_checks_result hrootF')
  have hLUnitV : LV.result = .tuple [] := hLresV.trans (rootFactsFields8_of_checks_result hrootV')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgramBoundedArgsWithCap_cast_qrom hLcertF hProgF0
  have hProgV0 : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrvV hLinkDrvV hGateV hBindV hRunTransV
        c23V hBindFidsV)
      certV hPtrEqV hDepthCapV hHfuelV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry LV.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcertV hProgV0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_qrom hsysF hcommitF hplainF hfixedF
  have hplainCV := constraintsPlainOk_of_keyedPlainOk_qrom hsysV hcommitV hplainV hfixedV
  obtain ⟨_, _, sysF', hsysF', hbsF, -, hadmF, _, _⟩ := Pinned.keyOk_checks hkeyF
  rw [hsysF] at hsysF'; cases hsysF'
  obtain ⟨_, _, sysV', hsysV', hbsV, -, hadmV, _, _⟩ := Pinned.keyOk_checks hkeyV
  rw [hsysV] at hsysV'; cases hsysV'
  have hfixedOkF : sysF.FixedOk := (CertiFri.Stark.System.admissible_sound hadmF).1
  have hfixedOkV : sysV.FixedOk := (CertiFri.Stark.System.admissible_sound hadmV).1
  refine ⟨hModV, hfactsF.1, hfactsF.2.1, hfactsF.2.2, hfactsV.1, hfactsV.2.1, hfactsV.2.2,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptV _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  refine two_circuit_shared_qrom61_5_combine s₀ keyF keyV sysF sysV TF TV
    hkeyF hsysF hTF hkeyV hsysV hTV hfslots hslots hwidth hAdvU hψ0 hQF hQV hNvF hNvV
    attemptF attemptV _ fun H a hE => ?_
  obtain ⟨hQF_acc, hQV_acc, dF, dV, hclF, hclV, hnot⟩ := hE
  by_contra hcon
  rw [not_or] at hcon
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let ds := (sharedFixedRootH s₀ sysF TF (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H)
  have hFBF : BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble := by
    by_contra hnf
    exact hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBV : BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptV ds a).batch.preamble := by
    by_contra hnv
    exact hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hConclF := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap LF hProgF hLUnitF
    hfixedOkF hplainCF hTF hQF_acc (lookupRows_lt_of_aiurProfile_qrom hbsF hQF_acc.2.1) hclF hFBF
  have hConclV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    LV hProgV hLUnitV hfixedOkV hplainCV hTV hQV_acc
    (lookupRows_lt_of_aiurProfile_qrom hbsV hQV_acc.2.1) hclV hFBV
  exact hnot (frontendIxVMComposedConclusion_of_conclusions hΩ hConclF hConclV)

/-- **Post-Quantum Single-Shared-Quantum-Oracle Full-Cap (`~61.0b`) Frontend → `IxonLite` →
Compiled `IxVM` → `VSet.{u}` & `no-False` Headline (Default `rowCapF = rowCapV = 2^39`).** -/
theorem compiled_frontend_ixon_lite_ixvm_qrom61_5_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ dF dV : Digest8,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV)],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ dF dV : Digest8,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap hΩ
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV

/-- **Post-Quantum Single-Shared-Quantum-Oracle Tightened `ixvm-2p23` (`~63.5b`) Frontend
(`verifyElabIxonLitePure`) → `IxonLite` → Driver-Certified Compiled `IxVM` → `VSet.{u}` & `no-False`
E2E Soundness Headline (Parametric `rowCapF, rowCapV ≤ 2^39`, `strictOk = true`):**
Single shared standard-QRO experiment over `TwoCircuitSpongeQuery sysF BF sysV BV` with
`IxVm2p23_4096ShShape` on both Frontend and Compiled `IxVM` plus runtime `BatchLogDegLE 23`,
bounding the uniform-average Born-rule failure probability of `FrontendIxVMComposedConclusion hΩ dF dV`
by `(7/8) * ((Q + NvF + 2*NTF + NTV) / 2^64)^2 + (7/8) * ((Q + NvV + 2*NTV + NTF) / 2^64)^2`. -/
theorem compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    -- Compiled Frontend (`verifyElabIxonLitePure`)
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    -- Driver-Certified Compiled IxVM (`strictOk = true`)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ dF dV : Digest8,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV)],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ dF dV : Digest8,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hGateV := (strictOk_parts_qrom hStrictV).1
  have hPtrEqV := (strictOk_parts_qrom hStrictV).2
  have hCutV := certifiedCutoverChecks_implies_hyps lV fuelEraseMinV false rootIdxV (some frV) hGateV
  obtain ⟨_, _, _, selV, hfindV, hnameV⟩ := hCutV.aliasSelected
  have hentriesV : lV.prepared.entries = [lV.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrvV ⟨selV, hfindV, hnameV⟩
  have hModV : Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) :=
    ⟨certV.toModulesArtifact lV.prepared hentriesV⟩
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hrootV' := hrootV
  rw [callableIndexFast_eq] at hrootV'
  have hfactsF := compiledIxVMKeyPin_facts_of_checks_qrom hsysF hdecF hfixedF hpinF
  have hfactsV := compiledIxVMKeyPin_facts_of_checks_qrom hsysV hdecV hfixedV hpinV
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_qrom hbF hexF hkF hsysF (rootFactsFields8_of_checks hrootF')
  obtain ⟨hcommitV, LV, hLresV, hLcertV⟩ :=
    programLink_of_cert_exact_qrom hbV hexV hkV hsysV (rootFactsFields8_of_checks hrootV')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields8_of_checks_result hrootF')
  have hLUnitV : LV.result = .tuple [] := hLresV.trans (rootFactsFields8_of_checks_result hrootV')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgramBoundedArgsWithCap_cast_qrom hLcertF hProgF0
  have hProgV0 : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrvV hLinkDrvV hGateV hBindV hRunTransV
        c23V hBindFidsV)
      certV hPtrEqV hDepthCapV hHfuelV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry LV.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcertV hProgV0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_qrom hsysF hcommitF hplainF hfixedF
  have hplainCV := constraintsPlainOk_of_keyedPlainOk_qrom hsysV hcommitV hplainV hfixedV
  obtain ⟨_, _, _, hcpowF, hadmF, _, _⟩ := keyOk_to_innerV6_checked hkeyF hsysF
  obtain ⟨_, _, _, hcpowV, hadmV, _, _⟩ := keyOk_to_innerV6_checked hkeyV hsysV
  have hfixedOkF : sysF.FixedOk := (CertiFri.Stark.System.admissible_sound hadmF).1
  have hfixedOkV : sysV.FixedOk := (CertiFri.Stark.System.admissible_sound hadmV).1
  refine ⟨hModV, hfactsF.1, hfactsF.2.1, hfactsF.2.2, hfactsV.1, hfactsV.2.1, hfactsV.2.2,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptV _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  refine two_circuit_shared_qrom64_combine s₀ sysF sysV TF TV
    BF BV hshapeF hTF hshapeV hTV hfslots hslots (hcpowF.trans hwidth) (hcpowV.trans hwidth) hwidth
    hAdvU hψ0 hQF hQV hNvF hNvV attemptF attemptV _ fun H a hE => ?_
  obtain ⟨hQF_acc, hQV_acc, hdegF, hdegV, dF, dV, hclF, hclV, hnot⟩ := hE
  by_contra hcon
  rw [not_or] at hcon
  let ds := (sharedFixedRootH s₀ sysF TF (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H)
  have hFBF : BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble := by
    by_contra hnf
    exact hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hdegF, hnf⟩
  have hFBV : BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptV ds a).batch.preamble := by
    by_contra hnv
    exact hcon.2 ⟨hQV_acc.1, hQV_acc.2.1, hdegV, hnv⟩
  have hConclF := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap LF hProgF hLUnitF
    hfixedOkF hplainCF hTF hQF_acc (lookupRows_lt_of_ixVm2p23_qrom hshapeF hQF_acc.2.1) hclF hFBF
  have hConclV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    LV hProgV hLUnitV hfixedOkV hplainCV hTV hQV_acc
    (lookupRows_lt_of_ixVm2p23_qrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hnot (frontendIxVMComposedConclusion_of_conclusions hΩ hConclF hConclV)

/-- **Post-Quantum Single-Shared-Quantum-Oracle Tightened `ixvm-2p23` (`~63.5b`) Frontend →
`IxonLite` → Compiled `IxVM` → `VSet.{u}` & `no-False` Headline (Default `rowCapF = rowCapV = 2^39`).** -/
theorem compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ dF dV : Digest8,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV)],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ dF dV : Digest8,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap hΩ
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV


/-! ### Section 5B.2: Single-Shared-Quantum-Oracle Two-Attempt Same-Circuit Compressed-Oracle Engine
and Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled `IxVM` Two-Run (`Binding + Check` /
`Binding + CheckEnv`) `no-False` Headlines (`~61.10b` full-cap clearing `2^{-61}` & `~63.60b`
`ixvm-2p23` clearing `2^{-63.5}`) -/

open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.Wire (DigestWords)

/-- **Two-Attempt Same-Circuit Dominating-Domain Multi-Keygen Standard-QRO Theorem:**
Executes ONE compressed-oracle bad-DB reduction against `rootCompSponge >> batchComp attempt1 >>
batchComp attempt2` (`QueryBound (2 * Nv + NT)`) on a single circuit `(sys, T, B)`, eliminating the
extra factor-of-2 union-bound loss across two accepted proofs (`attempt1`, `attempt2`) on `sys`!
Yields `BatchStatementHoldsFieldBase` for BOTH `attempt1` and `attempt2` simultaneously at the
exact single-circuit compressed-oracle error rate with `Nv ← 2 * Nv`. -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        CertiFri.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt1 attempt2 : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt1 dout a) ∧
        P_att (attempt1 dout a) ∧
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt2 dout a) ∧
        P_att (attempt2 dout a) ∧
        (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
         ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble))] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt1 dout a) ∧
          P_att (attempt1 dout a) ∧
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt2 dout a) ∧
          P_att (attempt2 dout a) ∧
          (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
           ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble))
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + 2 * Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + 2 * Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((2 * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepOwn := pinnedSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        (batchComp s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
          (attempt1 dout a)).bind fun _ =>
          batchComp s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
            (attempt2 dout a)
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (2 * Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempt1 dout a)).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempt1 dout a)).mono hNv
    have h3 : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempt2 dout a)).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempt2 dout a)).mono hNv
    exact queryBound_compileComp bridge encQuery
      ((h1.bind fun _ => h2.bind fun _ => h3).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbrSound_collapseDoomed h0 (hstep_doomedAll hkeyed h0 hstepFam) stepOwn
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [CertiFri.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (2 * Nv + NT))) ≤
        32 * ((Q + 2 * Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + 2 * Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (2 * Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (2 * Nv + NT) = Q + 2 * Nv + NT + NT_all := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (2 * Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (2 * Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds (attempt1 dout a) ∧
        P_att (attempt1 dout a) ∧
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds (attempt2 dout a) ∧
        P_att (attempt2 dout a) ∧
        (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
         ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble)) →
      (∀ k : Fin (2 * Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (2 * Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (2 * Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq
      ⟨hacc1H, hcov1, hPatt1, hacc2H, hcov2, hPatt2, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set pa1 := attempt1 dout a
    set pa2 := attempt2 dout a
    set d := projD dout
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < 2 * Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdomH : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      rw [compInDomain_bind]
      refine ⟨compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _, ?_⟩
      rw [compInDomain_bind]
      refine ⟨compInDomain_concreteEncQuery_mono hstepMax hchunkMax hrowMax
          (compInDomain_batchComp_of_accepts s₀ starkModel sys' B.toBounds multiArity hcap hfixed
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa1 hacc1H hcov1),
        compInDomain_concreteEncQuery_mono hstepMax hchunkMax hrowMax
          (compInDomain_batchComp_of_accepts s₀ starkModel sys' B.toBounds multiArity hcap hfixed
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa2 hacc2H hcov2)⟩
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hXH hXD hdomH
    obtain ⟨l', _, hlu, _, hgood⟩ := goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam)
      s₀ stepOwn D hnoBad
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v hqv => by
      simp [f_D, ← hlu q, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v := fun q v hqv =>
      hfD q v (by rw [hlu q]; exact hlD q v hqv)
    obtain ⟨r_out, l₁, hroot_ver, hrest_ver⟩ := outcome_bind.mp hout_ver
    obtain ⟨b₁, l₂, hbatch1_ver, hbatch2_ver⟩ := outcome_bind.mp hrest_ver
    have hl₁_ver : l₁ <+: l_ver := hbatch1_ver.prefix.trans hbatch2_ver.prefix
    have hl₁_H : ∀ q v, l₁.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hl₁_ver)
    have hl₂_H : ∀ q v, l₂.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hbatch2_ver.prefix)
    have hl₂_fD : ∀ q v, l₂.dlookup q = some v → f_D q = v :=
      fun q v hqv => hlfD q v (dlookup_of_prefix hqv hbatch2_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      change r_out = projD dout
      rw [hd_eq, hkg_proj H, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hl₁_ver))
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hgood_pin : GoodLogSponge
        (sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d)) s₀ stepOwn l' := by
      have heqFam : doomedFam d =
          sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d) :=
        funext fun msgs => funext fun chals => propext (hDom d msgs chals)
      exact heqFam ▸ hgood_d
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hExtract : ∀ (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest) {res : Bool},
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true →
        BatchCoveredPinned sys' B.toBounds pa →
        P_att pa →
        Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa) l' res l' →
        BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble := by
      intro pa res haccD hcov hPatt hbatchD
      have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts haccD hcov
      have hpre : PreOk sys B.toBounds pa.batch.preamble :=
        ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
          (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
          (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
      have hviol := verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ starkModel sys' θ B.toBounds
        multiArity hcap (V d) (Pd d) (hPd d) hplain Fp3Model.two_ne_zero
        hfixed hheightOk hmainW hθρ hθ1 hgood_pin hfD pa hbatchD haccD hcov
        (fun hpr => hdecV d pa hcov hPatt hpr) (hshardV d)
      by_contra hnotPa
      refine hviol fun ⟨w, hpairs, _, hbal⟩ => hnotPa ?_
      have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
        (by rw [batchPinnedPrunedSpongeAccepts] at haccD; exact haccD)
      refine ⟨w, ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
        ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
        senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
          (fun q hq => (hpairs q hq).2), hbal⟩,
        fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
      · exact Polynomial.natDegree_le_iff_degree_le.mpr
          (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
      · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
        exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
          (heights_of_accepts haccD hhdr) hθ hp hfix (hpairs q hq).1 i hi
    rcases hnot with hnot1 | hnot2
    · have hacc1D : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa1 = true :=
        batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
          hcap hfixed hmainW hbatch1_ver hl₂_H hl₂_fD hcov1 hacc1H
      have hbatch1D : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa1) l' b₁ l' :=
        outcome_of_dlookup_subset hbatch1_ver (fun q v hqv => by
          rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hbatch2_ver.prefix))
      exact hnot1 (hExtract pa1 hacc1D hcov1 hPatt1 hbatch1D)
    · have hacc2D : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa2 = true :=
        batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
          hcap hfixed hmainW hbatch2_ver hlH hlfD hcov2 hacc2H
      have hbatch2D : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa2)
          l' ((verComp dout a).run H) l' :=
        outcome_of_dlookup_subset hbatch2_ver (fun q v hqv => by rw [hlu q]; exact hlD q v hqv)
      exact hnot2 (hExtract pa2 hacc2D hcov2 hPatt2 hbatch2D)
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (2 * Nv + NT)
    (fun dout a H =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds (attempt1 dout a) ∧
      P_att (attempt1 dout a) ∧
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds (attempt2 dout a) ∧
      P_att (attempt2 dout a) ∧
      (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
       ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble))
    BadDB hImp hBad

/-- Full-cap `61.5`-bit shared-oracle multi-keygen **two-attempt same-circuit** standard-QRO
soundness for any inner `v6` key passing `Pinned.keyOk`, yielding `BatchStatementHoldsFieldBase`
for BOTH `attempt1` and `attempt2` at the exact single-circuit `(7/8)` coefficient (zero factor-of-2
union-bound loss!). -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hkey : Pinned.keyOk key = true) (hsys : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps (Pinned.aiurProfile key).bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys (Pinned.aiurProfile key).bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + 2 * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : (Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt1 attempt2 : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Pinned.aiurProfile key).bounds.toBounds (attempt1 dout a) ∧
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Pinned.aiurProfile key).bounds.toBounds (attempt2 dout a) ∧
        (¬ BatchStatementHoldsFieldBase starkModel sys T
            (Pinned.aiurProfile key).bounds (attempt1 dout a).batch.preamble ∨
         ¬ BatchStatementHoldsFieldBase starkModel sys T
            (Pinned.aiurProfile key).bounds (attempt2 dout a).batch.preamble))] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Pinned.aiurProfile key).bounds.toBounds (attempt1 dout a) ∧
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Pinned.aiurProfile key).bounds.toBounds (attempt2 dout a) ∧
          (¬ BatchStatementHoldsFieldBase starkModel sys T
              (Pinned.aiurProfile key).bounds (attempt1 dout a).batch.preamble ∨
           ¬ BatchStatementHoldsFieldBase starkModel sys T
              (Pinned.aiurProfile key).bounds (attempt2 dout a).batch.preamble))
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + 2 * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro NT
  let B := (Pinned.aiurProfile key).bounds
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs false starkModel (sys.withFixedCommit d) (569 / 1024)
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux
    s₀ sys T (569 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFam starkModel sys (569 / 1024) B.toBounds _ Pd)
    (keyedFamily_sdoomedPinnedL starkModel sys (569 / 1024) B.toBounds _ Pd)
    (fun d => batchVariant (sys.withFixedCommit d) B.toBounds _)
    Pd (fun _ _ _ h => h) (fun _ _ _ => Iff.rfl) (fun _ => True)
    (fun d a _ _ hpre => batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
      (sys := sys.withFixedCommit d)
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
      (Fp3Model.natCast_inj_le hNp) hpre)
    (fun d γ i proof hi => batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
      (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) (Admissible.mainWidthOk_sound hmainOk)
    hfixed hheightOk (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (L := 5) (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (569 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num)
        (show ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) < (5 : ℕ) + 1 by
          change ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (5 : ℕ) + 1
          rw [hbl]; norm_num)
        hfslots
        (pinPcsStep_bin (by positivity) hfslots hslots hwidth (hcpow.trans hwidth)
          (show (sys.withFixedCommit d).fri.queryPowBits ≤ width by
            change sys.fri.queryPowBits ≤ width; omega)
          (fun v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs))
        hlen m hd).mono_right
        (roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt1 attempt2
  have heq :
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d)
              (Pinned.aiurProfile key).bounds.toBounds (attempt1 dout a) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d)
              (Pinned.aiurProfile key).bounds.toBounds (attempt2 dout a) ∧
            (¬ BatchStatementHoldsFieldBase starkModel sys T
                (Pinned.aiurProfile key).bounds (attempt1 dout a).batch.preamble ∨
             ¬ BatchStatementHoldsFieldBase starkModel sys T
                (Pinned.aiurProfile key).bounds (attempt2 dout a).batch.preamble))
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt1 dout a) ∧
            True ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt2 dout a) ∧
            True ∧
            (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
             ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble))
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => ?_) rfl
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, trivial, h3, h4, trivial, h5⟩,
      fun ⟨h1, h2, _, h3, h4, _, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
  rw [heq]
  have hQ' : ((Q + NT_aux) + (2 * Nv) + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + (2 * Nv) + 2 * NT = Q + 2 * Nv + 2 * NT + NT_aux := by omega
    rw [this]; exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := 2 * Nv) (NT := NT)
    hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + 2 * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (2 * Nv) + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  calc 32 * (((Q + NT_aux) + (2 * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
        96 * (((Q + NT_aux) + (2 * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((2 * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
      = 24 * (((Q + NT_aux) + (2 * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + (2 * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((2 * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by ring
    _ ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + ((2 * Nv : ℕ) : ℝ) + 2 * (NT : ℝ)) ^ 2) / (2 : ℝ) ^ 123) := harith
    _ = (7 / 8 : ℝ) * (((Q + 2 * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by push_cast; ring

/-- Tightened `64.0`-bit `ixvm-2p23` shared-oracle multi-keygen **two-attempt same-circuit**
standard-QRO soundness yielding `BatchStatementHoldsFieldBase` for BOTH `attempt1` and `attempt2`
at the exact single-circuit `(7/8)` coefficient (zero factor-of-2 union-bound loss!). -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hstepMax : pinnedSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + 2 * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt1 attempt2 : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt1 dout a) ∧
        BatchLogDegLE 23 (attempt1 dout a) ∧
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt2 dout a) ∧
        BatchLogDegLE 23 (attempt2 dout a) ∧
        (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
         ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble))] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt1 dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt1 dout a) ∧
          BatchLogDegLE 23 (attempt1 dout a) ∧
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt2 dout a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt2 dout a) ∧
          BatchLogDegLE 23 (attempt2 dout a) ∧
          (¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt1 dout a).batch.preamble ∨
           ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt2 dout a).batch.preamble))
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + 2 * Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hshape.hadm
  have hmainW := Admissible.mainWidthOk_sound hshape.hmainOk
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) :=
    ⟨by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hshape.hlogBlowup]; norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux
    s₀ sys T (553 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (keyedFamily_sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (fun d => maxLogDegVariant (sys.withFixedCommit d) B.toBounds (Admissible.boundsMax sys B) 23)
    (fun d => pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
    (fun d msgs chals h => sdoomedPinnedL_pinPcsBin_of_pinPcsBinH (sys.withFixedCommit d)
      B.toBounds (Admissible.boundsMax sys B) (553 / 1024) hshape.hlogBlowup hpreH hk msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hshape.hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr (fun h => absurd hdeg h))
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hshape.hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hshape.hlogBlowup]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hshape.hlogBlowup]; norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hshape.hlogBlowup hshape.hnumQueries
          hshape.hqueryPow hfslots hslots hwidth hcommit hquery) hlen m hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt1 attempt2
  have hQ' : (Q + NT_aux) + (2 * Nv) + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := 2 * Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + 2 * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (2 * Nv) + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast; ring

private theorem qrom61_two_term_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
      (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 61) ^ 2) := by
  have hm_a : a ≤ max a b := le_max_left a b
  have hm_b : b ≤ max a b := le_max_right a b
  have ha2 : a ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith) hm_a
  have hb2 : b ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith) hm_b
  have hstep :
      (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha2 (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb2 (by positivity)) (by norm_num))
  refine hstep.trans_eq ?_
  ring

private theorem qrom63_5_two_term_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
      (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 127) := by
  have hm_a : a ≤ max a b := le_max_left a b
  have hm_b : b ≤ max a b := le_max_right a b
  have ha2 : (a / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith) (div_le_div_of_nonneg_right hm_a (by positivity))
  have hb2 : (b / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith) (div_le_div_of_nonneg_right hm_b (by positivity))
  have hstep :
      (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) +
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left ha2 (by norm_num))
      (mul_le_mul_of_nonneg_left hb2 (by norm_num))
  refine hstep.trans_eq ?_
  ring

private theorem two_circuit_three_attempt_qrom61_combine
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (keyF keyV : Key)
    (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks)
    (hkeyF : Pinned.keyOk keyF = true) (hsysF : keyF.toPinnedSystem = some sysF)
    (hTF : fixedTraceOk sysF TF = true)
    (hkeyV : Pinned.keyOk keyV = true) (hsysV : keyV.toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hfslots : 32 ≤ fslots)
    (hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
          sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
          sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q NvF NvV : ℕ}
    (hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
    (hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
      fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
    (hNvF : (Pinned.aiurProfile keyF).bounds.toBounds.shards *
      shardQueriesPinnedSponge sysF (Pinned.aiurProfile keyF).bounds.toBounds 32 ≤ NvF)
    (hNvV : (Pinned.aiurProfile keyV).bounds.toBounds.shards *
      shardQueriesPinnedSponge sysV (Pinned.aiurProfile keyV).bounds.toBounds 32 ≤ NvV)
    (attemptF attemptB attemptA : Digest × Digest →
      TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (PBad : (TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF (Pinned.aiurProfile keyF).bounds
        sysV (Pinned.aiurProfile keyV).bounds ×
        (PinnedSpongeAns fslots slots width × W_aux) → Prop)
    [∀ H, DecidablePred (PBad H)]
    (hImp : ∀ H a, PBad H a →
      let BF := (Pinned.aiurProfile keyF).bounds
      let BV := (Pinned.aiurProfile keyV).bounds
      let stepMax := twoCircuitStepMax BF BV
      let chunkMax := twoCircuitChunkMax sysF BF sysV BV
      let rowMax := twoCircuitRowMax sysF sysV
      let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
      let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
      let ds := (dF_H, dV_H)
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysF.withFixedCommit dF_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptF ds a) = true ∧
        BatchCoveredPinned (sysF.withFixedCommit dF_H) BF.toBounds (attemptF ds a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble) ∨
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit dV_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptB ds a) = true ∧
        BatchCoveredPinned (sysV.withFixedCommit dV_H) BV.toBounds (attemptB ds a) ∧
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit dV_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptA ds a) = true ∧
        BatchCoveredPinned (sysV.withFixedCommit dV_H) BV.toBounds (attemptA ds a) ∧
        (¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptB ds a).batch.preamble ∨
         ¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptA ds a).batch.preamble))) :
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
    let p :=
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q)
    p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
    p ≤ (7 / 8 : ℝ) * ((M / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  intro BF BV stepMax chunkMax rowMax NTF NTV M p
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let kgF : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysF TF))
  let kgV : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysV TV))
  let kgPair : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
    kgF.bind fun dF => kgV.bind fun dV => .pure (dF, dV)
  have hkgF_qb : kgF.QueryBound NTF :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgV_qb : kgV.QueryBound NTV :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgPair_qbF : kgPair.QueryBound (NTF + NTV) :=
    (hkgF_qb.bind fun _ => hkgV_qb.bind fun _ => queryBound_pure _ 0).mono (by omega)
  have hkgPair_qbV : kgPair.QueryBound (NTV + NTF) := hkgPair_qbF.mono (by omega)
  have hkgF_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgF.run H = sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgF, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysF TF (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgV_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgV.run H = sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgV, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysV TV (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgPair_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgPair.run H = (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                      sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) := fun H => by
    simp [kgPair, OracleComp.run_bind, OracleComp.run_pure, hkgF_run H, hkgV_run H]
  have hslotsF : sysF.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots
  have hslotsV : sysV.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots
  have hBoundF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ keyF sysF TF hkeyF hsysF hTF
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    kgPair (default, default) Prod.fst NTV hkgPair_qbF
    (fun H => congrArg Prod.fst (hkgPair_run H))
    hfslots hslotsF hwidth hAdvU hψ0 hQF hNvF attemptF
  have hBoundV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ keyV sysV TV hkeyV hsysV hTV
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    kgPair (default, default) Prod.snd NTF hkgPair_qbV
    (fun H => congrArg Prod.snd (hkgPair_run H))
    hfslots hslotsV hwidth hAdvU hψ0 hQV hNvV attemptB attemptA
  have hSumEq :
      p =
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H (advU (kgPair.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    dsimp only [p]
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred (fun _ => Iff.rfl) (by rw [hkgPair_run H])
  have hExact :
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    rw [hSumEq]
    refine avg_measProb_le_add (fun H a hE => ?_) hBoundF hBoundV
    have hOr := hImp H a hE
    rw [hkgPair_run H]
    exact hOr
  exact ⟨hExact, hExact.trans (qrom61_two_term_le_max (by positivity) (by positivity))⟩

private theorem two_circuit_three_attempt_qrom63_5_combine
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds)
    (hshapeF : IxVm2p23_4096ShShape sysF BF) (hTF : fixedTraceOk sysF TF = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV) (hTV : fixedTraceOk sysV TV = true)
    (hfslots : 32 ≤ fslots)
    (hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
    (hcommitF : sysF.fri.commitPowBits ≤ width) (hcommitV : sysV.fri.commitPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q NvF NvV : ℕ}
    (hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
    (hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
      fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
    (hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
    (hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (attemptF attemptB attemptA : Digest × Digest →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (PBad : (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) → Prop)
    [∀ H, DecidablePred (PBad H)]
    (hImp : ∀ H a, PBad H a →
      let stepMax := twoCircuitStepMax BF BV
      let chunkMax := twoCircuitChunkMax sysF BF sysV BV
      let rowMax := twoCircuitRowMax sysF sysV
      let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
      let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
      let ds := (dF_H, dV_H)
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysF.withFixedCommit dF_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptF ds a) = true ∧
        BatchCoveredPinned (sysF.withFixedCommit dF_H) BF.toBounds (attemptF ds a) ∧
        BatchLogDegLE 23 (attemptF ds a) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble) ∨
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit dV_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptB ds a) = true ∧
        BatchCoveredPinned (sysV.withFixedCommit dV_H) BV.toBounds (attemptB ds a) ∧
        BatchLogDegLE 23 (attemptB ds a) ∧
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit dV_H) false
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attemptA ds a) = true ∧
        BatchCoveredPinned (sysV.withFixedCommit dV_H) BV.toBounds (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        (¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptB ds a).batch.preamble ∨
         ¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptA ds a).batch.preamble))) :
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
    let p :=
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q)
    p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) ∧
    p ≤ (7 / 8 : ℝ) * (M ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  intro stepMax chunkMax rowMax NTF NTV M p
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let kgF : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysF TF))
  let kgV : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery (merkleRootComp spongeIface (fixedMats starkModel sysV TV))
  let kgPair : OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
    kgF.bind fun dF => kgV.bind fun dV => .pure (dF, dV)
  have hkgF_qb : kgF.QueryBound NTF :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgV_qb : kgV.QueryBound NTV :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkgPair_qbF : kgPair.QueryBound (NTF + NTV) :=
    (hkgF_qb.bind fun _ => hkgV_qb.bind fun _ => queryBound_pure _ 0).mono (by omega)
  have hkgPair_qbV : kgPair.QueryBound (NTV + NTF) := hkgPair_qbF.mono (by omega)
  have hkgF_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgF.run H = sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgF, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysF TF (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgV_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgV.run H = sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H := fun H => by
    dsimp only [kgV, sharedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sysV TV (sharedSpongeOracle stepMax chunkMax rowMax H)]
  have hkgPair_run : ∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
      kgPair.run H = (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                      sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) := fun H => by
    simp [kgPair, OracleComp.run_bind, OracleComp.run_pure, hkgF_run H, hkgV_run H]
  have hslotsF : sysF.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots
  have hslotsV : sysV.fri.numQueries + 1 ≤ slots :=
    le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots
  have hBoundF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sysF TF BF hshapeF hTF
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    kgPair (default, default) Prod.fst NTV hkgPair_qbF
    (fun H => congrArg Prod.fst (hkgPair_run H))
    hfslots hslotsF hcommitF (hshapeF.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hBoundV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sysV TV BV hshapeV hTV
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    kgPair (default, default) Prod.snd NTF hkgPair_qbV
    (fun H => congrArg Prod.snd (hkgPair_run H))
    hfslots hslotsV hcommitV (hshapeV.hqueryPow ▸ by omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hSumEq :
      p =
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H (advU (kgPair.run H)) (permOracleV pinnedOpY) ψ0 Q) := by
    dsimp only [p]
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred (fun _ => Iff.rfl) (by rw [hkgPair_run H])
  have hExact :
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) := by
    rw [hSumEq]
    refine avg_measProb_le_add (fun H a hE => ?_) hBoundF hBoundV
    have hOr := hImp H a hE
    rw [hkgPair_run H]
    exact hOr
  exact ⟨hExact, hExact.trans (qrom63_5_two_term_le_max (by positivity) (by positivity))⟩

private theorem frontend_ixvm_two_run_qrom61_core
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {entryIdxF entryIdxV : Nat}
    (BadPreamble : BatchPreamble Goldilocks Digest → BatchPreamble Goldilocks Digest →
      BatchPreamble Goldilocks Digest → Prop)
    (hBadPreamble : ∀ preF preB preA, BadPreamble preF preB preA →
      ∃ dF dB dA : Digest8,
        batchClaimsFp preF = [claimFp entryIdxF dF] ∧
        batchClaimsFp preB = [claimFp entryIdxV dB] ∧
        batchClaimsFp preA = [claimFp entryIdxV dA] ∧
        ¬ (CompiledElabIxonLiteConclusion dF ∧
           @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dB ∧
           @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA))
    {rowCapF rowCapV : Nat}
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BadPreamble (attemptF ds a).batch.preamble (attemptB ds a).batch.preamble
            (attemptA ds a).batch.preamble)],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
                (attemptF ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BadPreamble (attemptF ds a).batch.preamble (attemptB ds a).batch.preamble
                (attemptA ds a).batch.preamble)
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / 2 ^ 123) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / 2 ^ 123) ∧
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hGateV := (strictOk_parts_qrom hStrictV).1
  have hPtrEqV := (strictOk_parts_qrom hStrictV).2
  have hCutV := certifiedCutoverChecks_implies_hyps lV fuelEraseMinV false rootIdxV (some frV) hGateV
  obtain ⟨_, _, _, selV, hfindV, hnameV⟩ := hCutV.aliasSelected
  have hentriesV : lV.prepared.entries = [lV.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrvV ⟨selV, hfindV, hnameV⟩
  have hModV : Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) :=
    ⟨certV.toModulesArtifact lV.prepared hentriesV⟩
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hrootV' := hrootV
  rw [callableIndexFast_eq] at hrootV'
  have hfactsF := compiledIxVMKeyPin_facts_of_checks_qrom hsysF hdecF hfixedF hpinF
  have hfactsV := compiledIxVMKeyPin_facts_of_checks_qrom hsysV hdecV hfixedV hpinV
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_qrom hbF hexF hkF hsysF (rootFactsFields8_of_checks hrootF')
  obtain ⟨hcommitV, LV, hLresV, hLcertV⟩ :=
    programLink_of_cert_exact_qrom hbV hexV hkV hsysV (rootFactsFields8_of_checks hrootV')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields8_of_checks_result hrootF')
  have hLUnitV : LV.result = .tuple [] := hLresV.trans (rootFactsFields8_of_checks_result hrootV')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgramBoundedArgsWithCap_cast_qrom hLcertF hProgF0
  have hProgV0 : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrvV hLinkDrvV hGateV hBindV hRunTransV
        c23V hBindFidsV)
      certV hPtrEqV hDepthCapV hHfuelV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry LV.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcertV hProgV0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_qrom hsysF hcommitF hplainF hfixedF
  have hplainCV := constraintsPlainOk_of_keyedPlainOk_qrom hsysV hcommitV hplainV hfixedV
  obtain ⟨_, _, sysF', hsysF', hbsF, -, hadmF, _, _⟩ := Pinned.keyOk_checks hkeyF
  rw [hsysF] at hsysF'; cases hsysF'
  obtain ⟨_, _, sysV', hsysV', hbsV, -, hadmV, _, _⟩ := Pinned.keyOk_checks hkeyV
  rw [hsysV] at hsysV'; cases hsysV'
  have hfixedOkF : sysF.FixedOk := (CertiFri.Stark.System.admissible_sound hadmF).1
  have hfixedOkV : sysV.FixedOk := (CertiFri.Stark.System.admissible_sound hadmV).1
  refine ⟨hModV, hfactsF.1, hfactsF.2.1, hfactsF.2.2, hfactsV.1, hfactsV.2.1, hfactsV.2.2,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptB attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  refine two_circuit_three_attempt_qrom61_combine s₀ keyF keyV sysF sysV TF TV
    hkeyF hsysF hTF hkeyV hsysV hTV hfslots hslots hwidth hAdvU hψ0 hQF hQV hNvF hNvV
    attemptF attemptB attemptA _ fun H a hE => ?_
  obtain ⟨hQF_acc, hQB_acc, hQA_acc, hBadP⟩ := hE
  obtain ⟨dF, dB, dA, hclF, hclB, hclA, hnot⟩ := hBadPreamble _ _ _ hBadP
  by_contra hcon
  rw [not_or] at hcon
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let ds := (sharedFixedRootH s₀ sysF TF (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H)
  have hFBF : BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble := by
    by_contra hnf
    exact hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBB : BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptB ds a).batch.preamble := by
    by_contra hnb
    exact hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
  have hFBA : BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptA ds a).batch.preamble := by
    by_contra hna
    exact hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
  have hConclF := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap LF hProgF hLUnitF
    hfixedOkF hplainCF hTF hQF_acc (lookupRows_lt_of_aiurProfile_qrom hbsF hQF_acc.2.1) hclF hFBF
  have hConclB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    LV hProgV hLUnitV hfixedOkV hplainCV hTV hQB_acc
    (lookupRows_lt_of_aiurProfile_qrom hbsV hQB_acc.2.1) hclB hFBB
  have hConclA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    LV hProgV hLUnitV hfixedOkV hplainCV hTV hQA_acc
    (lookupRows_lt_of_aiurProfile_qrom hbsV hQA_acc.2.1) hclA hFBA
  exact hnot ⟨hConclF, hConclB, hConclA⟩

private theorem frontend_ixvm_two_run_qrom63_5_core
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {entryIdxF entryIdxV : Nat}
    (BadPreamble : BatchPreamble Goldilocks Digest → BatchPreamble Goldilocks Digest →
      BatchPreamble Goldilocks Digest → Prop)
    (hBadPreamble : ∀ preF preB preA, BadPreamble preF preB preA →
      ∃ dF dB dA : Digest8,
        batchClaimsFp preF = [claimFp entryIdxF dF] ∧
        batchClaimsFp preB = [claimFp entryIdxV dB] ∧
        batchClaimsFp preA = [claimFp entryIdxV dA] ∧
        ¬ (CompiledElabIxonLiteConclusion dF ∧
           @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dB ∧
           @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA))
    {rowCapF rowCapV : Nat}
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          BadPreamble (attemptF ds a).batch.preamble (attemptB ds a).batch.preamble
            (attemptA ds a).batch.preamble)],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
                (attemptF ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptF ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              BadPreamble (attemptF ds a).batch.preamble (attemptB ds a).batch.preamble
                (attemptA ds a).batch.preamble)
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hGateV := (strictOk_parts_qrom hStrictV).1
  have hPtrEqV := (strictOk_parts_qrom hStrictV).2
  have hCutV := certifiedCutoverChecks_implies_hyps lV fuelEraseMinV false rootIdxV (some frV) hGateV
  obtain ⟨_, _, _, selV, hfindV, hnameV⟩ := hCutV.aliasSelected
  have hentriesV : lV.prepared.entries = [lV.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrvV ⟨selV, hfindV, hnameV⟩
  have hModV : Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) :=
    ⟨certV.toModulesArtifact lV.prepared hentriesV⟩
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hrootV' := hrootV
  rw [callableIndexFast_eq] at hrootV'
  have hfactsF := compiledIxVMKeyPin_facts_of_checks_qrom hsysF hdecF hfixedF hpinF
  have hfactsV := compiledIxVMKeyPin_facts_of_checks_qrom hsysV hdecV hfixedV hpinV
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_qrom hbF hexF hkF hsysF (rootFactsFields8_of_checks hrootF')
  obtain ⟨hcommitV, LV, hLresV, hLcertV⟩ :=
    programLink_of_cert_exact_qrom hbV hexV hkV hsysV (rootFactsFields8_of_checks hrootV')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields8_of_checks_result hrootF')
  have hLUnitV : LV.result = .tuple [] := hLresV.trans (rootFactsFields8_of_checks_result hrootV')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgramBoundedArgsWithCap_cast_qrom hLcertF hProgF0
  have hProgV0 : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrvV hLinkDrvV hGateV hBindV hRunTransV
        c23V hBindFidsV)
      certV hPtrEqV hDepthCapV hHfuelV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCapV lV.prepared.environment.source
      lV.entry LV.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcertV hProgV0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_qrom hsysF hcommitF hplainF hfixedF
  have hplainCV := constraintsPlainOk_of_keyedPlainOk_qrom hsysV hcommitV hplainV hfixedV
  obtain ⟨_, _, _, hcpowF, hadmF, _, _⟩ := keyOk_to_innerV6_checked hkeyF hsysF
  obtain ⟨_, _, _, hcpowV, hadmV, _, _⟩ := keyOk_to_innerV6_checked hkeyV hsysV
  have hfixedOkF : sysF.FixedOk := (CertiFri.Stark.System.admissible_sound hadmF).1
  have hfixedOkV : sysV.FixedOk := (CertiFri.Stark.System.admissible_sound hadmV).1
  refine ⟨hModV, hfactsF.1, hfactsF.2.1, hfactsF.2.2, hfactsV.1, hfactsV.2.1, hfactsV.2.2,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptB attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  refine two_circuit_three_attempt_qrom63_5_combine s₀ sysF sysV TF TV
    BF BV hshapeF hTF hshapeV hTV hfslots hslots (hcpowF.trans hwidth) (hcpowV.trans hwidth) hwidth
    hAdvU hψ0 hQF hQV hNvF hNvV attemptF attemptB attemptA _ fun H a hE => ?_
  obtain ⟨hQF_acc, hQB_acc, hQA_acc, hdegF, hdegB, hdegA, hBadP⟩ := hE
  obtain ⟨dF, dB, dA, hclF, hclB, hclA, hnot⟩ := hBadPreamble _ _ _ hBadP
  by_contra hcon
  rw [not_or] at hcon
  let ds := (sharedFixedRootH s₀ sysF TF (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H)
  have hFBF : BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble := by
    by_contra hnf
    exact hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hdegF, hnf⟩
  have hFBB : BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptB ds a).batch.preamble := by
    by_contra hnb
    exact hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hdegB, hQA_acc.1, hQA_acc.2.1, hdegA, Or.inl hnb⟩
  have hFBA : BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptA ds a).batch.preamble := by
    by_contra hna
    exact hcon.2 ⟨hQB_acc.1, hQB_acc.2.1, hdegB, hQA_acc.1, hQA_acc.2.1, hdegA, Or.inr hna⟩
  have hConclF := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap LF hProgF hLUnitF
    hfixedOkF hplainCF hTF hQF_acc (lookupRows_lt_of_ixVm2p23_qrom hshapeF hQF_acc.2.1) hclF hFBF
  have hConclB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    LV hProgV hLUnitV hfixedOkV hplainCV hTV hQB_acc
    (lookupRows_lt_of_ixVm2p23_qrom hshapeV hQB_acc.2.1) hclB hFBB
  have hConclA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    LV hProgV hLUnitV hfixedOkV hplainCV hTV hQA_acc
    (lookupRows_lt_of_ixVm2p23_qrom hshapeV hQA_acc.2.1) hclA hFBA
  exact hnot ⟨hConclF, hConclB, hConclA⟩

/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + check` `no-False` Headline (`~61.10b` full-cap, clearing `2^{-61}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `Check` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / 2 ^ 123) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / 2 ^ 123) ∧
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) :=
  frontend_ixvm_two_run_qrom61_core hΩ
    (fun preF preB preA =>
      ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
        (rt : WRoleTable) (falseAddr : DigestWords),
        batchClaimsFp preF = [claimFp entryIdxF dF] ∧
        batchClaimsFp preB = [claimFp entryIdxV dB] ∧
        batchClaimsFp preA = [claimFp entryIdxV dA] ∧
        IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
        ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
           @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
           @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
             dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
    (fun _ _ _ ⟨dF, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
        rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨dF, dB, dA, hclF, hclB, hclA, fun ⟨hF, hB, hA⟩ => by
        let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
        have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
        exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
          ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + check` `no-False` Headline (`~61.10b` full-cap, clearing `2^{-61}`, default `rowCapF = rowCapV = 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `Check` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / 2 ^ 123) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / 2 ^ 123) ∧
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) :=
  compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap hΩ
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + checkEnv` `no-False` Headline (`~61.10b` full-cap, clearing `2^{-61}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `CheckEnv` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckEnvCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / 2 ^ 123) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / 2 ^ 123) ∧
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) :=
  frontend_ixvm_two_run_qrom61_core hΩ
    (fun preF preB preA =>
      ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
        (rt : WRoleTable) (falseAddr : DigestWords),
        batchClaimsFp preF = [claimFp entryIdxF dF] ∧
        batchClaimsFp preB = [claimFp entryIdxV dB] ∧
        batchClaimsFp preA = [claimFp entryIdxV dA] ∧
        IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
        ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
           @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
           @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
             dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
    (fun _ _ _ ⟨dF, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
        rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨dF, dB, dA, hclF, hclB, hclA, fun ⟨hF, hB, hA⟩ => by
        let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
        have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
        exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
          ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + checkEnv` `no-False` Headline (`~61.10b` full-cap, clearing `2^{-61}`, default `rowCapF = rowCapV = 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `CheckEnv` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckEnvCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / 2 ^ 123) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) ^ 2) / 2 ^ 123) ∧
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) :=
  compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap hΩ
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + check` `no-False` Headline (`~63.60b` tightened `ixvm-2p23`, clearing `2^{-63.5}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `Check` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptF ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) :=
  frontend_ixvm_two_run_qrom63_5_core hΩ
    (fun preF preB preA =>
      ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
        (rt : WRoleTable) (falseAddr : DigestWords),
        batchClaimsFp preF = [claimFp entryIdxF dF] ∧
        batchClaimsFp preB = [claimFp entryIdxV dB] ∧
        batchClaimsFp preA = [claimFp entryIdxV dA] ∧
        IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
        ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
           @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
           @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
             dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
    (fun _ _ _ ⟨dF, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
        rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨dF, dB, dA, hclF, hclB, hclA, fun ⟨hF, hB, hA⟩ => by
        let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
        have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
        exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
          ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + check` `no-False` Headline (`~63.60b` tightened `ixvm-2p23`, clearing `2^{-63.5}`, default `rowCapF = rowCapV = 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `Check` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptF ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) :=
  compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap hΩ
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + checkEnv` `no-False` Headline (`~63.60b` tightened `ixvm-2p23`, clearing `2^{-63.5}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `CheckEnv` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckEnvCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          rowCapV)
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptF ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) :=
  frontend_ixvm_two_run_qrom63_5_core hΩ
    (fun preF preB preA =>
      ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
        (rt : WRoleTable) (falseAddr : DigestWords),
        batchClaimsFp preF = [claimFp entryIdxF dF] ∧
        batchClaimsFp preB = [claimFp entryIdxV dB] ∧
        batchClaimsFp preA = [claimFp entryIdxV dA] ∧
        IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
        ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
           @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
           @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
             dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
    (fun _ _ _ ⟨dF, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
        rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨dF, dB, dA, hclF, hclB, hclA, fun ⟨hF, hB, hA⟩ => by
        let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
        have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
        exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
          ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV


/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + checkEnv` `no-False` Headline (`~63.60b` tightened `ixvm-2p23`, clearing `2^{-63.5}`, default `rowCapF = rowCapV = 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `CheckEnv` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckEnvCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hDepthCapF :
      groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
    {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
    {frontOptsV : FrontOptions} {frV : Front}
    (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
    {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
    {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
    {deadFieldEraseV partialEvalTargetedV : Bool} {lV : TypedLinked}
    (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
      false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
      false partialEvalTargetedV true true = .ok lV)
    (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)).strictOk = true)
    {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
    (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
    (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
        [encVerifyParams transCIdsV p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlopeV bindSlackV maxDepthV : Nat}
    (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
      lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
    (hBindFidsV : c23V.bindings23.map Prod.fst = lV.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields8B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hDepthCapV :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
    (hHfuelV :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlopeV bindSlackV
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
          (2 ^ 39))
        0 = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysF TF ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptF attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let M : ℝ := max (Q + NvF + 2 * NTF + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTF : ℝ)
      let p :=
        (1 / (Fintype.card
            (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let ds := (dF_H, dV_H)
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧
              QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptF ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                   @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) :=
  compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap hΩ
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF hDepthCapF hHfuelF
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV

end SharedMultiCircuitQrom

/-! ## Section 6: Axiom Locks (`#guard_msgs #print axioms`) -/

section AxiomLocks

/-- info: 'Refine.H3.CompiledIxVMQrom.fieldWitnessPlain_of_plainWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.fieldWitnessPlain_of_plainWitness

/-- info: 'Refine.H3.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_plainBase

/-- info: 'Refine.H3.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_base

/-- info: 'Refine.H3.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond

/-- info: 'Refine.H3.CompiledIxVMQrom.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked

/-- info: 'Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5

/-- info: 'Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_sub_one

/-- info: 'Refine.H3.CompiledIxVMQrom.stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked

/-- info: 'Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond

/-- info: 'Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond_sub_one

/-- info: 'Refine.H3.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_fieldBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_fieldBase_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict


/-- info: 'Refine.H3.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux

/-- info: 'Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.H3.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux

/-- info: 'Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two

/-- info: 'Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict

end AxiomLocks

end Refine.H3.CompiledIxVMQrom
