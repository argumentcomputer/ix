import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedSound
import IxCCAiur.IxVM.CompiledDriverBridge
import IxCCAiur.Frontend.CompiledEndToEnd
import Ix.Cert.Security.SecurityAudit

/-! # Post-Quantum Standard-QRO E2E Soundness & `no-False` for Compiled IxVM

Connects CertiFRI's concrete standard-QRO soundness stack (`Cryptix.CertiFRI.Qrom`,
`Ix.Cert.Security.SecurityAudit`) to the compiler-driver-certified IxVM verification
pipeline (`IxCCAiur.IxVM.CompiledDriverBridge`, `--params-entry` 16-scalar-field ABI,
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
   - `Ix.Cert.Security.SecurityAudit` proves `innerV6_keyOk_fixedKeygenBase_stdQro61_5` and
     `ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` targeting `BatchStatementHoldsBase`, which
     requires `balanceKeyOk` and `statementOk`. As documented in `Ix.Cert.MultiStark.PinnedVerifier`,
     grouped Aiur/IxVM keys legitimately fail `balanceKeyOk` (they pass `Pinned.keyOk`,
     `Pinned.keyedBaseOk`, and `Pinned.keyedPlainOk` instead).
   - Section 2 proves the unified multi-attempt dominating-domain standard-QRO core and
     instantiates `stdQro_verifyBatchPinned_fixedKeygenFieldBase_{concrete_uncond,dom_aux,dom_two_aux}`,
     `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5{,_sub_one,_shared,_shared_two}`, and
     `ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_{uncond,uncond_sub_one,shared,shared_two}`
     binding `BatchStatementHoldsFieldBase` (fixed-trace agreement `w = fixedInterp`,
     `senderBound_of_not_circCFail`, field `Balanced`, and base-field `TuplesBase`) with
     **ZERO `balanceKeyOk`** and **ZERO `statementOk`**.
   - Via `BatchStatementHoldsFieldBase.plainBase` and
     `CompiledChain.compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap`, this yields
     non-vacuous E2E `IxVMCompiledConclusion`, `IxVMTwoRunConclusion`, `FrontendIxVMComposedConclusion`,
     and `VSet.{u}` `no-False` headlines on real driver-certified `--params-entry` keys.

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
   - **Cryptographic Model:** Inherited directly from `Ix.Cert.Security.SecurityAudit` /
     `FixedKeygenQrom`: concrete finite ideal-sponge + Merkle standard QRO with unitary XOR/add
     oracle `permOracleV pinnedOpY` under pre-adversary honest classical keygen.
   - **Single-Shot / Explicit-Attempt QROM Scope (`IX-8`):** Every theorem in this file is a
     single-shot or explicit-multi-attempt standard-QRO statement: every proof whose semantic
     conclusion is extracted (`attempt`, `attemptB`/`attemptA`, `attemptF`) is explicitly output
     by the quantum adversary and verified against the shared oracle. No recursive QROM
     extraction or quantum rewinding of hidden subtrees is claimed here.
   - **Shipped Per-Chip (`IxVM-C`) QROM Lifting (`_fused_stream_fromExport_perChip`):** Section 4B
     lifts the shipped fused + stream-eliminated per-chip driver pipeline (`buildFromExportPerChip`,
     `formalKeyOfCertPerChip`, `checkCompiledIxVMKeyPinPerChip`, `CertifiedIxVMLinkedBelowStream`)
     to full-cap (`61.5b` / `61.0b`) and tightened `ixvm-2p23` (`64.0b` / `63.5b`) standard-QRO
     single-run, two-run, and `VSet.{u}` `no-False` capstones.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

universe w u

/-! ## Section 1: Statement Bridge (`PlainWitness` / `BatchStatementHoldsPlainBase` → `FieldWitnessPlain`) -/

section StatementBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Polynomial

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

/-! ## Section 2: Unified Pre-Adversary Honest Classical Keygen Standard-QRO for `FieldBase` -/

section FixedKeygenFieldBaseQrom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3.KeyChecked Cryptix.CertiFRI.Audit05Qrom64
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark
open Ix.Cert.Security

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

private noncomputable def sharedKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) Digest :=
  (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax).compileComp
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (merkleRootComp spongeIface (fixedMats starkModel sys T))

private theorem queryBound_sharedKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (sharedKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys T).QueryBound (fixedRootQueries starkModel sys T) :=
  queryBound_compileComp _ _ (queryBound_merkleRootComp spongeIface _)

private theorem run_sharedKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (sharedKeygenComp stepMax chunkMax rowMax sys T).run H =
      sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
  dsimp only [sharedKeygenComp, sharedFixedRootH]
  rw [run_compileComp_eq _ _ H, run_merkleRootComp_eq,
    ← root_inputHasher_fixedMatsF s₀ starkModel sys T (sharedSpongeOracle stepMax chunkMax rowMax H)]

private noncomputable def batchCompList {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool) :
    List (PAttemptPruned Goldilocks GoldilocksExt3 Digest) →
    OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Unit
  | [] => .pure ()
  | pa :: rest =>
    (batchComp s₀ starkModel sys B multiArity pa).bind fun _ =>
      batchCompList s₀ sys B multiArity rest

private theorem queryBound_batchCompList {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool)
    {Nv : ℕ} (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (pas : List (PAttemptPruned Goldilocks GoldilocksExt3 Digest)) :
    (batchCompList (fslots := fslots) (slots := slots) (width := width)
      s₀ sys B multiArity pas).QueryBound (pas.length * Nv) := by
  induction pas with
  | nil => simp [batchCompList]
  | cons pa rest ih =>
    have hpa : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel sys B multiArity pa).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel sys B multiArity pa).mono hNv
    exact (hpa.bind fun _ => ih).mono (by simp [Nat.succ_mul]; omega)

private theorem compInDomain_batchCompList {fslots slots width stepMax chunkMax rowMax : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool)
    (hstepMax : pinnedSpongeMaxSteps B 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax sys B 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity) (hfixed : sys.FixedOk)
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pas : List (PAttemptPruned Goldilocks GoldilocksExt3 Digest)}
    (hpas : ∀ pa ∈ pas,
      batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity f pa = true ∧
      BatchCoveredPinned sys B pa) :
    CompInDomain
      (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
      (batchCompList s₀ sys B multiArity pas) f := by
  induction pas with
  | nil => trivial
  | cons pa rest ih =>
    rw [batchCompList, compInDomain_bind]
    have hhd := hpas pa List.mem_cons_self
    refine ⟨compInDomain_concreteEncQuery_mono hstepMax hchunkMax hrowMax
        (compInDomain_batchComp_of_accepts s₀ starkModel sys B multiArity hcap hfixed f pa
          hhd.1 hhd.2),
      ih fun pa' hmem => hpas pa' (List.mem_cons_of_mem pa hmem)⟩

private theorem outcome_batchCompList_mem {fslots slots width : ℕ}
    {s₀ : Digest} {sys : System Goldilocks Digest} {B : Bounds} {multiArity : Bool}
    {pas : List (PAttemptPruned Goldilocks GoldilocksExt3 Digest)}
    {l₀ l_end : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {out : Unit}
    (hout : Outcome (batchCompList s₀ sys B multiArity pas) l₀ out l_end)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest} (hmem : pa ∈ pas) :
    ∃ l_a l_b b, l_b <+: l_end ∧
      Outcome (batchComp s₀ starkModel sys B multiArity pa) l_a b l_b := by
  induction pas generalizing l₀ with
  | nil => cases hmem
  | cons hd tl ih =>
    obtain ⟨b, l_mid, hhd, htl⟩ := outcome_bind.mp hout
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨l₀, l_mid, b, htl.prefix, hhd⟩
    · exact ih htl hmem'

/-- Unified `m`-attempt dominating-domain & multi-keygen pre-adversary honest classical keygen
standard-QRO master theorem yielding `BatchStatementHoldsFieldBase` with ZERO `balanceKeyOk`
and ZERO `statementOk`. Instantiated at `m = 1` (`concrete_uncond`, `dom_aux`) and `m = 2`
(`dom_two_aux`). -/
private theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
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
        Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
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
    (Q Nv m : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          P_att pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            P_att pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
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
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Unit :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        batchCompList s₀ (sys.withFixedCommit (projD dout)) B.toBounds multiArity (attempts dout a)
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Unit :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (m * Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchCompList (fslots := fslots) (slots := slots) (width := width)
        s₀ (sys.withFixedCommit (projD dout)) B.toBounds multiArity
        (attempts dout a)).QueryBound (m * Nv) :=
      hlen dout a ▸ queryBound_batchCompList s₀ (sys.withFixedCommit (projD dout)) B.toBounds
        multiArity hNv (attempts dout a)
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
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (m * Nv + NT))) ≤
        32 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + m * Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (m * Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (m * Nv + NT) = Q + m * Nv + NT + NT_all := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (m * Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (m * Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      ((∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds pa ∧
          P_att pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) →
      (∀ k : Fin (m * Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (m * Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (m * Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨hAll, pa, hpaMem, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < m * Nv + NT, ∀ x,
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
      exact compInDomain_batchCompList s₀ sys' B.toBounds multiArity
        hstepMax hchunkMax hrowMax hcap hfixed
        (fun pa' hmem => ⟨(hAll pa' hmem).1, (hAll pa' hmem).2.1⟩)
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
    obtain ⟨r_out, l₁, hroot_ver, hlist_ver⟩ := outcome_bind.mp hout_ver
    have hl₁_H : ∀ q v, l₁.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hlist_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      change r_out = projD dout
      rw [hd_eq, hkg_proj H, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hlist_ver.prefix))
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
    obtain ⟨haccH, hcov, hPatt⟩ := hAll pa hpaMem
    obtain ⟨l_a, l_b, b_pa, hlb_pref, hbatch_ver⟩ := outcome_batchCompList_mem hlist_ver hpaMem
    have hlb_H : ∀ q v, l_b.dlookup q = some v →
        sharedSpongeOracle stepMax chunkMax rowMax H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hlb_pref)
    have hlb_fD : ∀ q v, l_b.dlookup q = some v → f_D q = v :=
      fun q v hqv => hlfD q v (dlookup_of_prefix hqv hlb_pref)
    have haccD : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
        hcap hfixed hmainW hbatch_ver hlb_H hlb_fD hcov haccH
    have hbatchD : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa) l' b_pa l' :=
      outcome_of_dlookup_subset hbatch_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hlb_pref))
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
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (m * Nv + NT)
    (fun dout a H =>
      (∀ pa ∈ attempts dout a,
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout)) multiArity
          (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
        BatchCoveredPinned (sys.withFixedCommit (projD dout)) B.toBounds pa ∧
        P_att pa) ∧
      ∃ pa ∈ attempts dout a,
        ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
    BadDB hImp hBad

section SharedDomAux

variable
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
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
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

include hstepMax hchunkMax hrowMax d0 hNT_all hkg_proj hcap hkeyed hPd hDom hdecV hshardV
  hplain hmainW hfixed hheightOk hθ0 hθ1 hgap h0 hstepFam hT hAdvU hψ0 hNv

/-- **Dominating-Domain & Multi-Keygen Pre-Adversary Honest Classical Keygen Standard-QRO Theorem
yielding `BatchStatementHoldsFieldBase`** with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**. -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux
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
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    s₀ sys T θ B multiArity hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_all hNT_all hkg_proj hcap
    doomedFam hkeyed V Pd hPd hDom P_att hdecV hshardV
    hplain hmainW hfixed hheightOk hθ0 hθ1 hgap h0 hstepFam hT
    hAdvU hψ0 Q Nv 1 hNv (fun dout a => [attempt dout a]) (fun _ _ => rfl)
  simp only [one_mul] at hmain
  refine (le_of_eq ?_).trans hmain
  congr 1
  refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => ?_) rfl
  simp [and_assoc]

/-- **Two-Attempt Same-Circuit Dominating-Domain Multi-Keygen Standard-QRO Theorem:**
Executes ONE compressed-oracle bad-DB reduction against `rootCompSponge >> batchComp attempt1 >>
batchComp attempt2` (`QueryBound (2 * Nv + NT)`) on a single circuit `(sys, T, B)`, eliminating the
extra factor-of-2 union-bound loss across two accepted proofs (`attempt1`, `attempt2`) on `sys`. -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux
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
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    s₀ sys T θ B multiArity hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_all hNT_all hkg_proj hcap
    doomedFam hkeyed V Pd hPd hDom P_att hdecV hshardV
    hplain hmainW hfixed hheightOk hθ0 hθ1 hgap h0 hstepFam hT
    hAdvU hψ0 Q Nv 2 hNv (fun dout a => [attempt1 dout a, attempt2 dout a]) (fun _ _ => rfl)
  refine (le_of_eq ?_).trans hmain
  congr 1
  refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, and_assoc]

end SharedDomAux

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
        Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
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
  set stepMax := pinnedSpongeMaxSteps B.toBounds 32
  set chunkMax := pinnedSpongeChunkMax sys B.toBounds 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  let kg := sharedKeygenComp (fslots := fslots) (slots := slots) (width := width)
    stepMax chunkMax rowMax sys T
  have hkg_run : ∀ H, kg.run H = pinnedFixedRootH s₀ sys T B.toBounds H :=
    run_sharedKeygenComp s₀ stepMax chunkMax rowMax sys T
  have horacle : ∀ H,
      sharedSpongeOracle (fslots := fslots) (slots := slots) (width := width)
        stepMax chunkMax rowMax H = pinnedSpongeOracle sys B.toBounds H := fun _ => rfl
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sys T θ B multiArity le_rfl le_rfl le_rfl
    kg default id (fixedRootQueries starkModel sys T)
    (queryBound_sharedKeygenComp stepMax chunkMax rowMax sys T) hkg_run hcap
    doomedFam hkeyed V Pd hPd hDom P_att hdecV hshardV
    hplain hmainW hfixed hheightOk hθ0 hθ1 hgap h0 hstepFam hT
    hAdvU hψ0 Q Nv 1 hNv (fun d a => [attempt d a]) (fun _ _ => rfl)
  simp only [one_mul] at hmain
  have hq : Q + Nv + fixedRootQueries starkModel sys T + fixedRootQueries starkModel sys T =
      Q + Nv + 2 * fixedRootQueries starkModel sys T := by omega
  refine ((le_of_eq ?_).trans hmain).trans_eq ?_
  · congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred (fun a => by
        dsimp only [id]
        rw [hkg_run H, horacle H]
        simp only [List.mem_singleton, forall_eq, exists_eq_left, and_assoc]) (by rw [hkg_run H])
  · simp only [hq]

/-- Unified `61.5`-bit `m`-attempt dominating-domain standard-QRO core for checked full-cap keys. -/
private theorem stdQro61_5_fixedKeygenFieldBase_dom_list_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : (Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          True) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            True) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  intro NT
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  set Pd : ∀ d : Digest, PinPcsState starkModel (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs false starkModel (sys.withFixedCommit d) (569 / 1024)
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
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
    (fun d msgs chals hlen hd m_msg =>
      (fractionLE_sdoomedPinnedL (Pd := Pd d) (L := 5) (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (569 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num)
        (show ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup) < (5 : ℕ) + 1 by
          change ((569 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
            ((569 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (5 : ℕ) + 1
          rw [hbl]; norm_num)
        hfslots
        (pinPcsStep_bin (by positivity) hfslots hslots hwidth hcommit hquery
          (fun v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs))
        hlen m_msg hd).mono_right
        (roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin msgs.length))
    hT hAdvU hψ0 Q Nv m hNv attempts hlen
  have hQ' : ((Q + NT_aux) + (m * Nv) + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + (m * Nv) + 2 * NT = Q + m * Nv + 2 * NT + NT_aux := by omega
    rw [this]; exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := m * Nv) (NT := NT)
    hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + m * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (m * Nv) + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  calc 32 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
        96 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
      = 24 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + (m * Nv) + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((m * Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by ring
    _ ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + ((m * Nv : ℕ) : ℝ) + 2 * (NT : ℝ)) ^ 2) / (2 : ℝ) ^ 123) := harith
    _ = (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by push_cast; ring

/-- Unified `64.0`-bit `m`-attempt dominating-domain standard-QRO core for `BatchLogDegLE 23` keys. -/
private theorem stdQro64_fixedKeygenFieldBase_dom_list_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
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
    {Q Nv : ℕ} (m : ℕ)
    (hQ : Q + m * Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempts : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      List (PAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (hlen : ∀ dout a, (attempts dout a).length = m)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        (∀ pa ∈ attempts dout a,
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
          BatchLogDegLE 23 pa) ∧
        ∃ pa ∈ attempts dout a,
          ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          (∀ pa ∈ attempts dout a,
            batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
              (sharedSpongeOracle stepMax chunkMax rowMax H) pa = true ∧
            BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa ∧
            BatchLogDegLE 23 pa) ∧
          ∃ pa ∈ attempts dout a,
            ¬ BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + m * Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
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
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux
    s₀ sys T (553 / 1024) B false hstepMax hchunkMax hrowMax
    keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
    (fun h => absurd h Bool.false_ne_true)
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
    (fun d msgs chals hlen hd m_msg =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hbl hqn hqpow hfslots hslots hwidth
          hcommit hquery) hlen m_msg hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv m hNv attempts hlen
  have hQ' : (Q + NT_aux) + (m * Nv) + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := m * Nv) (NT := NT)
    le_rfl hQ' (card_pinnedSpongeAns_ge fslots slots width)
  have hnat : Q + m * Nv + NT + (NT + NT_aux) = (Q + NT_aux) + (m * Nv) + 2 * NT := by omega
  refine hmain.trans ?_
  rw [hnat]
  refine harith.trans_eq ?_
  push_cast; ring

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
  classical
  set stepMax := pinnedSpongeMaxSteps B.toBounds 32
  set chunkMax := pinnedSpongeChunkMax sys B.toBounds 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  let kg := sharedKeygenComp (fslots := fslots) (slots := slots) (width := width)
    stepMax chunkMax rowMax sys T
  have hkg_run : ∀ H, kg.run H = pinnedFixedRootH s₀ sys T B.toBounds H :=
    run_sharedKeygenComp s₀ stepMax chunkMax rowMax sys T
  have horacle : ∀ H,
      sharedSpongeOracle (fslots := fslots) (slots := slots) (width := width)
        stepMax chunkMax rowMax H = pinnedSpongeOracle sys B.toBounds H := fun _ => rfl
  have hmain := stdQro61_5_fixedKeygenFieldBase_dom_list_core
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sys T B hbl hqn hqpow hadm hpinOk hmainOk hT le_rfl le_rfl le_rfl
    kg default id 0 (by simpa using queryBound_sharedKeygenComp stepMax chunkMax rowMax sys T)
    hkg_run hfslots hslots hcommit hquery hwidth hAdvU hψ0 1 (by simpa using hQ) hNv
    (fun d a => [attempt d a]) (fun _ _ => rfl)
  refine ((le_of_eq ?_).trans hmain).trans_eq (by push_cast; ring)
  congr 1
  refine Finset.sum_congr rfl fun H _ =>
    measProb_congr_pred (fun a => by
      dsimp only [id]
      rw [hkg_run H, horacle H]
      simp only [List.mem_singleton, forall_eq, exists_eq_left, and_true, and_assoc])
      (by rw [hkg_run H])

section InnerV6StdQro61_5

variable
  (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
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
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)]

include hkey hsys hT hfslots hslots hwidth hAdvU hψ0 hQ hNv

/-- **Full-cap `61.5`-bit pre-adversary honest classical keygen standard-QRO soundness for ANY
inner `v6` key passing `Ix.Cert.MultiStark.Pinned.keyOk`** yielding `BatchStatementHoldsFieldBase`
with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**. -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 :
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

set_option maxRecDepth 8192 in
/-- Strict sub-unit (`< 1`) `61.5`-bit corollary for `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5`. -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_sub_one :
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

end InnerV6StdQro61_5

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
  classical
  set stepMax := pinnedSpongeMaxSteps B.toBounds 32
  set chunkMax := pinnedSpongeChunkMax sys B.toBounds 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  let kg := sharedKeygenComp (fslots := fslots) (slots := slots) (width := width)
    stepMax chunkMax rowMax sys T
  have hkg_run : ∀ H, kg.run H = pinnedFixedRootH s₀ sys T B.toBounds H :=
    run_sharedKeygenComp s₀ stepMax chunkMax rowMax sys T
  have horacle : ∀ H,
      sharedSpongeOracle (fslots := fslots) (slots := slots) (width := width)
        stepMax chunkMax rowMax H = pinnedSpongeOracle sys B.toBounds H := fun _ => rfl
  have hmain := stdQro64_fixedKeygenFieldBase_dom_list_core
    (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)
    s₀ sys T B hbl hqn hqpow hadm hmainOk hT hpreH hk hC hZ hβ hγ hpin hNp le_rfl le_rfl le_rfl
    kg default id 0 (by simpa using queryBound_sharedKeygenComp stepMax chunkMax rowMax sys T)
    hkg_run hfslots hslots hcommit hquery hwidth hAdvU hψ0 1 (by simpa using hQ) hNv
    (fun d a => [attempt d a]) (fun _ _ => rfl)
  refine ((le_of_eq ?_).trans hmain).trans_eq (by push_cast; ring)
  congr 1
  refine Finset.sum_congr rfl fun H _ =>
    measProb_congr_pred (fun a => by
      dsimp only [id]
      rw [hkg_run H, horacle H]
      simp only [List.mem_singleton, forall_eq, exists_eq_left, and_assoc])
      (by rw [hkg_run H])

section IxVm2p23StdQro64

variable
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
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble)]

include hshape hT hfslots hslots hcommit hquery hwidth hAdvU hψ0 hQ hNv

/-- **Concrete `ixvm-2p23` (4,096 shards, `BatchLogDegLE 23`) `64.0`-bit pre-adversary honest
classical keygen standard-QRO soundness binding `BatchStatementHoldsFieldBase`** with
**ZERO `balanceKeyOk`** and **ZERO `statementOk`**. -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond :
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

set_option maxRecDepth 8192 in
/-- Strict sub-unit (`< 1`) `64.0`-bit corollary for
`ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond`. -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond_sub_one :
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

end IxVm2p23StdQro64

end InnerFieldBaseQrom

section InnerV6Shared

variable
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

include hkey hsys hT hstepMax hchunkMax hrowMax d0 hNT_all hkg_proj hfslots hslots hwidth hAdvU hψ0

/-- Full-cap `61.5`-bit shared-oracle multi-keygen standard-QRO soundness for any inner `v6` key
passing `Pinned.keyOk`, yielding `BatchStatementHoldsFieldBase` with ZERO `balanceKeyOk` and
ZERO `statementOk`. -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared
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
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  have hmain := stdQro61_5_fixedKeygenFieldBase_dom_list_core
    s₀ sys T (Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk hT
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
    hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 1
    (by simpa using hQ) hNv (fun dout a => [attempt dout a]) (fun _ _ => rfl)
  refine ((le_of_eq ?_).trans hmain).trans_eq (by push_cast; ring)
  congr 1
  refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => by simp [and_assoc]) rfl

/-- Full-cap `61.5`-bit shared-oracle multi-keygen **two-attempt same-circuit** standard-QRO
soundness for any inner `v6` key passing `Pinned.keyOk`, yielding `BatchStatementHoldsFieldBase`
for BOTH `attempt1` and `attempt2` at the exact single-circuit `(7/8)` coefficient (zero factor-of-2
union-bound loss!). -/
theorem innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two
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
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  have hmain := stdQro61_5_fixedKeygenFieldBase_dom_list_core
    s₀ sys T (Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk hT
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
    hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 2
    hQ hNv (fun dout a => [attempt1 dout a, attempt2 dout a]) (fun _ _ => rfl)
  refine ((le_of_eq ?_).trans hmain).trans_eq (by push_cast; ring)
  congr 1
  refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, and_true, and_assoc]

end InnerV6Shared

section IxVm2p23Shared

variable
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

include hshape hT hstepMax hchunkMax hrowMax d0 hNT_all hkg_proj hfslots hslots hcommit hquery
  hwidth hAdvU hψ0

/-- Tightened `64.0`-bit `ixvm-2p23` shared-oracle multi-keygen standard-QRO soundness yielding
`BatchStatementHoldsFieldBase` with ZERO `balanceKeyOk` and ZERO `statementOk`. -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared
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
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  have hmain := stdQro64_fixedKeygenFieldBase_dom_list_core
    s₀ sys T B hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hT hpreH hk hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 1 (by simpa using hQ) hNv (fun dout a => [attempt dout a]) (fun _ _ => rfl)
  refine ((le_of_eq ?_).trans hmain).trans_eq (by push_cast; ring)
  congr 1
  refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => by simp [and_assoc]) rfl

/-- Tightened `64.0`-bit `ixvm-2p23` shared-oracle multi-keygen **two-attempt same-circuit**
standard-QRO soundness yielding `BatchStatementHoldsFieldBase` for BOTH `attempt1` and `attempt2`
at the exact single-circuit `(7/8)` coefficient (zero factor-of-2 union-bound loss!). -/
theorem ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two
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
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  have hmain := stdQro64_fixedKeygenFieldBase_dom_list_core
    s₀ sys T B hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hT hpreH hk hC hZ hβ hγ hpin hshape.hNp hstepMax hchunkMax hrowMax
    keygenComp d0 projD NT_aux hNT_all hkg_proj hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 2 hQ hNv (fun dout a => [attempt1 dout a, attempt2 dout a]) (fun _ _ => rfl)
  refine ((le_of_eq ?_).trans hmain).trans_eq (by push_cast; ring)
  congr 1
  refine Finset.sum_congr rfl fun H _ => measProb_congr_pred (fun a => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, and_assoc]

end IxVm2p23Shared

end FixedKeygenFieldBaseQrom

/-! ## Section 3: QROM Acceptance Policies, Conclusion Lifts & Setup-Agnostic Combinators -/

section QromCompiledBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchBounds Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   certifiedCutoverChecks_fusedStream_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.Wire (Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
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
open Ix.Cert.Security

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

private theorem fieldPlainBase_of_spongeAccepts_fieldBase
    {fslots slots width : Nat}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {s₀ d : Digest} {B : BatchBounds}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hfixed : sys.FixedOk)
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false f pa = true)
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    (∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pa.batch.preamble := by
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
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  exact ⟨hheights, htwo, BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainC hT hheights htwo⟩

/-- Lift an accepted QROM pinned batch satisfying `BatchStatementHoldsFieldBase` directly into
the unified non-vacuous compiled IxVM conclusion `IxVMCompiledConclusion V d16` via
`BatchStatementHoldsFieldBase.plainBase` and
`CompiledChain.compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap`. -/
theorem compiledIxVMConclusion_of_qrom_fieldBase_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap fslots slots width : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    (hfixed : sys.FixedOk)
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {s₀ d : Digest} {B : BatchBounds}
    {H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchWithCap rowCap s₀ key sys B H d pa)
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63)
    {d16 : Digest16}
    (hc : batchClaimsFp pa.batch.preamble = [claimFp entryIdx d16])
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    IxVMCompiledConclusion V d16 := by
  obtain ⟨hacc, _, hmsg, hrows⟩ := hQacc
  obtain ⟨hheights, htwo, hFPB⟩ := fieldPlainBase_of_spongeAccepts_fieldBase hfixed hplainC hT hacc hFB
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProg hUnit hFPB
    hmsg hrows hheights htwo hlk hc

/-- Lift a shared-QRO accepted compiled-IxVM batch satisfying `BatchStatementHoldsFieldBase`
into `IxVMCompiledConclusion V d16`. -/
theorem compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {stepMax chunkMax rowMax rowCap fslots slots width : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    (hfixed : sys.FixedOk)
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {s₀ d : Digest} {B : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCap s₀ key sys B H d pa)
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63)
    {d16 : Digest16}
    (hc : batchClaimsFp pa.batch.preamble = [claimFp entryIdx d16])
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    IxVMCompiledConclusion V d16 := by
  obtain ⟨hacc, _, hmsg, hrows⟩ := hQacc
  obtain ⟨hheights, htwo, hFPB⟩ := fieldPlainBase_of_spongeAccepts_fieldBase hfixed hplainC hT hacc hFB
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProg hUnit hFPB
    hmsg hrows hheights htwo hlk hc

/-- Lift a shared-QRO accepted compiled-Frontend (`verifyElabIxonLitePure`) batch satisfying
`BatchStatementHoldsFieldBase` into `CompiledElabIxonLiteConclusion d16`. -/
theorem compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap
    {stepMax chunkMax rowMax rowCap fslots slots width : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    (hfixed : sys.FixedOk)
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {s₀ d : Digest} {B : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hQacc : QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCap s₀ key sys B H d pa)
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63)
    {d16 : Digest16}
    (hc : batchClaimsFp pa.batch.preamble = [claimFp entryIdx d16])
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    CompiledElabIxonLiteConclusion d16 := by
  obtain ⟨hacc, _, hmsg, hrows⟩ := hQacc
  obtain ⟨hheights, htwo, hFPB⟩ := fieldPlainBase_of_spongeAccepts_fieldBase hfixed hplainC hT hacc hFB
  exact frontendConcl_of_fieldPlainBase_bounded_withCap
    (fun p _ hOk hv => ⟨p, hOk, hv, IxCCAiur.Frontend.Semantics.verifyElabIxonLitePure_sound hv⟩)
    L hProg hUnit hFPB hmsg hrows hheights htwo hlk hc

private theorem strictOk_parts_qrom {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true :=
  strictOk_parts_opt_cdb hStrict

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
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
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
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem verifiedFrontendProgramBoundedArgsWithCap_cast_qrom {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₂) :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem constraintsPlainOk_of_keyedPlainOk_qrom
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toPinnedSystem = some sys)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false) :
    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true := by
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
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ (Pinned.aiurProfile key).bounds.lookupRows at hlk
  rw [Pinned.aiurProfile_bounds hbs] at hlk
  have hlt := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
  exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) hlt

private theorem lookupRows_lt_of_ixVm2p23_qrom
    {sys : System Goldilocks Digest} {B : BatchBounds} {d : Digest}
    (hshape : IxVm2p23_4096ShShape sys B)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ B.lookupRows at hlk
  have hitem := hshape.hrowItem
  dsimp only [Cryptix.CertiFRI.Exec.Stark.rowItemBound, Cryptix.CertiFRI.Stark.BatchBounds.toBounds] at hitem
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

/-- Bundled driver-certified compiled IxVM setup extracted once per headline proof. -/
private structure DriverIxVMQromSetup
    (rowCap : Nat) (l : TypedLinked)
    {id : String → Except String Nat}
    (cert : CompiledCertOf l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray)
    (PinFacts : Prop := IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest) where
  hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)
  hPinFacts : PinFacts
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key)
  hImported : (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    false true = true
  L : ProgramLink l.prepared.environment.source l.entry key sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    entryIdx (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry L.cert
  hUnit : L.result = .tuple []
  hfixedOk : sys.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true
  hbs : Pinned.pinnedBuild key = some sys
  hcpow : sys.fri.commitPowBits ≤ 32

private theorem exists_driverIxVMQromSetup
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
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
        0 constFold = true) :
    Nonempty (DriverIxVMQromSetup rowCap l cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest) := by
  have hGate := (strictOk_parts_qrom hStrict).1
  have hPtrEq := (strictOk_parts_qrom hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_of_checks_qrom hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_qrom hb hex hk hsys (rootFactsFields16_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  have hProgC : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold
      (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23
        hBindFids)
      cert (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq) hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_qrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  obtain ⟨_, _, _, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  exact ⟨{
    hMod := hMod
    hPinFacts := hfacts.1
    hClaimLen := hfacts.2.1
    hImported := hfacts.2.2
    L := L
    hProgL := hProgL
    hUnit := hLUnit
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
    hplainC := hplainC
    hbs := hbs
    hcpow := hcpow }⟩

private theorem exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true) :
    Nonempty (DriverIxVMQromSetup rowCap l pc.cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
      (IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
        pinnedPkgDigest pinnedVkDigest)) := by
  have hElim : l.byteListElimFired = true :=
    (IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨pc.cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_formalKey_exact_fromExport_perChip hb hk hsys
      (rootFactsFields16_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    ((IxCC.AiurBackend.StreamBindings.guardedLinked_of_check hLinked).sound
      hCut hClock.1 hClock.2.1 hClock.2.2)
  have hProgC : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry pc.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast_qrom hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_qrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  obtain ⟨_, _, _, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  exact ⟨{
    hMod := hMod
    hPinFacts := hfacts
    hClaimLen := hclaimLen
    hImported := himported
    L := L
    hProgL := hProgL
    hUnit := hLUnit
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
    hplainC := hplainC
    hbs := hbs
    hcpow := hcpow }⟩

/-- Bundled compiled Frontend (`verifyElabIxonLitePure`) setup extracted once per headline proof. -/
private structure FrontendQromSetup
    (rowCapF : Nat) {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray) where
  hPinFacts : IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF)
  hImported : (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
    false true = true
  LF : ProgramLink cF.linked.prepared.environment.source cF.publicEntry keyF sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
    entryIdxF (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
    cF.linked.prepared.environment.source cF.publicEntry
    (fun d => (List.ofFn d).map .field) LF.cert
  hUnit : LF.result = .tuple []
  hfixedOk : sysF.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysF = true
  hbs : Pinned.pinnedBuild keyF = some sysF
  hcpow : sysF.fri.commitPowBits ≤ 32

private theorem exists_frontendQromSetup
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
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
    (hrootF : rootChecksFields16B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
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
        0 = true) :
    Nonempty (FrontendQromSetup rowCapF cF certF exF entryIdxF keyF sysF
      packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF) := by
  have hrootF' := hrootF
  rw [callableIndexFast_eq] at hrootF'
  have hfactsF := compiledIxVMKeyPin_facts_of_checks_qrom hsysF hdecF hfixedF hpinF
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_qrom hbF hexF hkF hsysF (rootFactsFields16_of_checks hrootF')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields16_of_checks_result hrootF')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) LF.cert :=
    verifiedFrontendProgramBoundedArgsWithCap_cast_qrom hLcertF hProgF0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_qrom hsysF hcommitF hplainF hfixedF
  obtain ⟨_, _, sysF', hsysF', hbsF, -, hadmF, _, _⟩ := Pinned.keyOk_checks hkeyF
  rw [hsysF] at hsysF'
  cases hsysF'
  obtain ⟨_, _, _, hcpowF, _, _, _⟩ := keyOk_to_innerV6_checked hkeyF hsysF
  exact ⟨{
    hPinFacts := hfactsF.1
    hClaimLen := hfactsF.2.1
    hImported := hfactsF.2.2
    LF := LF
    hProgF := hProgF
    hUnit := hLUnitF
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmF).1
    hplainC := hplainCF
    hbs := hbsF
    hcpow := hcpowF }⟩

/-- Setup-agnostic single-run driver QROM soundness reduction (shared by `61.5b` and `64.0b`). -/
private theorem driver_single_run_qrom_of_setup (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap fslots slots width : Nat} {W_aux : Type} [Fintype W_aux]
    {l : TypedLinked} {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    {PinFacts : Prop}
    (S : DriverIxVMQromSetup rowCap l cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest PinFacts)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (s₀ : Digest)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hlk : ∀ (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest),
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa →
      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
        pa.batch.preamble + 1 < 2 ^ 63)
    {Event QBad : (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (Event H)] [∀ H, DecidablePred (QBad H)]
    {bound : ℝ}
    (hQrom : (1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (QBad H)
        (runWithOracle H
          (advU (pinnedFixedRootH s₀ sys
            (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
            B.toBounds H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bound)
    (hQBad : ∀ H a,
      let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      let d := pinnedFixedRootH s₀ sys T B.toBounds H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
        (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true →
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) →
      P_att (attempt d a) →
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt d a).batch.preamble →
      QBad H a)
    (hEvent : ∀ H a, Event H a →
      let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      let d := pinnedFixedRootH s₀ sys T B.toBounds H
      QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
      P_att (attempt d a) ∧
      ∃ d16 : Digest16,
        batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
        ¬ IxVMCompiledConclusion V d16) :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (Event H)
        (runWithOracle H
          (advU (pinnedFixedRootH s₀ sys
            (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
            B.toBounds H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bound := by
  refine avg_measProb_mono (fun H a hE => ?_) hQrom
  obtain ⟨hQacc, hPatt, d16, hcl, hnot⟩ := hEvent H a hE
  exact hQBad H a hQacc.1 hQacc.2.1 hPatt fun hFB =>
    hnot (compiledIxVMConclusion_of_qrom_fieldBase_withCap V S.L S.hProgL S.hUnit S.hfixedOk
      S.hplainC hT hQacc (hlk _ _ hQacc.2.1) hcl hFB)

/-- Setup-agnostic two-run driver QROM soundness reduction (shared by `61.5b` and `64.0b`). -/
private theorem driver_two_run_qrom_of_setup (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap fslots slots width : Nat} {W_aux : Type} [Fintype W_aux]
    {l : TypedLinked} {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    {PinFacts : Prop}
    (S : DriverIxVMQromSetup rowCap l cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest PinFacts)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (s₀ : Digest)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    (attemptB attemptA : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (Rel : Digest16 → Digest16 → Prop)
    (hRel : ∀ {dB dA : Digest16},
      IxVMCompiledConclusion V dB → IxVMCompiledConclusion V dA → Rel dA dB)
    (hlk : ∀ (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest),
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa →
      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
        pa.batch.preamble + 1 < 2 ^ 63)
    {Event QBadB QBadA : (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (Event H)] [∀ H, DecidablePred (QBadB H)] [∀ H, DecidablePred (QBadA H)]
    {bound : ℝ}
    (hQromB : (1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (QBadB H)
        (runWithOracle H
          (advU (pinnedFixedRootH s₀ sys
            (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
            B.toBounds H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bound)
    (hQromA : (1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (QBadA H)
        (runWithOracle H
          (advU (pinnedFixedRootH s₀ sys
            (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
            B.toBounds H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bound)
    (hQBadB : ∀ H a,
      let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      let d := pinnedFixedRootH s₀ sys T B.toBounds H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
        (pinnedSpongeOracle sys B.toBounds H) (attemptB d a) = true →
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attemptB d a) →
      P_att (attemptB d a) →
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attemptB d a).batch.preamble →
      QBadB H a)
    (hQBadA : ∀ H a,
      let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      let d := pinnedFixedRootH s₀ sys T B.toBounds H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
        (pinnedSpongeOracle sys B.toBounds H) (attemptA d a) = true →
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attemptA d a) →
      P_att (attemptA d a) →
      ¬ BatchStatementHoldsFieldBase starkModel sys T B (attemptA d a).batch.preamble →
      QBadA H a)
    (hEvent : ∀ H a, Event H a →
      let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      let d := pinnedFixedRootH s₀ sys T B.toBounds H
      QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧
      QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧
      P_att (attemptB d a) ∧
      P_att (attemptA d a) ∧
      ∃ dB dA : Digest16,
        batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
        batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
        ¬ Rel dA dB) :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (Event H)
        (runWithOracle H
          (advU (pinnedFixedRootH s₀ sys
            (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
            B.toBounds H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bound + bound := by
  classical
  refine avg_measProb_le_add (fun H a hE => ?_) hQromB hQromA
  obtain ⟨hQB, hQA, hPattB, hPattA, dB, dA, hclB, hclA, hnot⟩ := hEvent H a hE
  by_contra hcon
  rw [not_or] at hcon
  let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  let d := pinnedFixedRootH s₀ sys T B.toBounds H
  have hFBB : BatchStatementHoldsFieldBase starkModel sys T B (attemptB d a).batch.preamble := by
    by_contra hnb
    exact hcon.1 (hQBadB H a hQB.1 hQB.2.1 hPattB hnb)
  have hFBA : BatchStatementHoldsFieldBase starkModel sys T B (attemptA d a).batch.preamble := by
    by_contra hna
    exact hcon.2 (hQBadA H a hQA.1 hQA.2.1 hPattA hna)
  have cB := compiledIxVMConclusion_of_qrom_fieldBase_withCap V S.L S.hProgL S.hUnit S.hfixedOk
    S.hplainC hT hQB (hlk _ _ hQB.2.1) hclB hFBB
  have cA := compiledIxVMConclusion_of_qrom_fieldBase_withCap V S.L S.hProgL S.hUnit S.hfixedOk
    S.hplainC hT hQA (hlk _ _ hQA.2.1) hclA hFBA
  exact hnot (hRel cB cA)

/-- Joint classical pre-adversary keygen oracle computation returning `(dF_H, dV_H)` over the
unified two-circuit sponge domain `TwoCircuitSpongeQuery sysF BF sysV BV`. -/
private noncomputable def twoCircuitKeygenPair {fslots slots width : ℕ}
    (sysF sysV : System Goldilocks Digest) (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds) :
    OracleComp (fun _ : TwoCircuitSpongeQuery sysF BF sysV BV =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (sharedKeygenComp (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
    (twoCircuitRowMax sysF sysV) sysF TF).bind fun dF =>
    (sharedKeygenComp (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
      (twoCircuitRowMax sysF sysV) sysV TV).bind fun dV =>
      .pure (dF, dV)

private theorem queryBound_twoCircuitKeygenPair_left {fslots slots width : ℕ}
    (sysF sysV : System Goldilocks Digest) (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds) :
    (twoCircuitKeygenPair (fslots := fslots) (slots := slots) (width := width)
      sysF sysV TF TV BF BV).QueryBound
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV) :=
  ((queryBound_sharedKeygenComp _ _ _ sysF TF).bind fun _ =>
    (queryBound_sharedKeygenComp _ _ _ sysV TV).bind fun _ =>
      queryBound_pure _ 0).mono (by omega)

private theorem queryBound_twoCircuitKeygenPair_right {fslots slots width : ℕ}
    (sysF sysV : System Goldilocks Digest) (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds) :
    (twoCircuitKeygenPair (fslots := fslots) (slots := slots) (width := width)
      sysF sysV TF TV BF BV).QueryBound
      (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysF TF) :=
  (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV).mono (by omega)

private theorem run_twoCircuitKeygenPair {fslots slots width : ℕ}
    (s₀ : Digest) (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds)
    (H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) :
    (twoCircuitKeygenPair sysF sysV TF TV BF BV).run H =
      (sharedFixedRootH s₀ sysF TF (twoCircuitStepMax BF BV)
        (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H,
       sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BF BV)
        (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H) := by
  simp [twoCircuitKeygenPair, OracleComp.run_bind, OracleComp.run_pure, run_sharedKeygenComp s₀]

/-- Unified single-shared-oracle two-circuit Born-rule combiner replacing all four
`two_circuit_{shared,three_attempt}_qrom*_combine` helpers. -/
private theorem two_circuit_kgPair_combine
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks) (BF BV : BatchBounds)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    {PBad PF PV : (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (PF H)] [∀ H, DecidablePred (PV H)]
    {bF bV : ℝ}
    (hBoundF : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (PF H)
        (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bF)
    (hBoundV : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (PV H)
        (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H))
          (permOracleV pinnedOpY) ψ0 Q) ≤ bV)
    (hImp : ∀ H a, PBad H a → PF H a ∨ PV H a) :
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        measProb (PBad H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ bF + bV := by
  intro stepMax chunkMax rowMax
  have hSumEq :
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (PBad H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF (twoCircuitStepMax BF BV)
                  (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H,
                sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BF BV)
                  (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV) H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (PBad H)
          (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      measProb_congr_pred (fun _ => Iff.rfl) (by rw [run_twoCircuitKeygenPair s₀])
  rw [hSumEq]
  exact avg_measProb_le_add hImp hBoundF hBoundV

/-- Setup-agnostic single-run Frontend + Compiled IxVM shared-QRO reduction
(shared by `61.5b` and `64.0b`). -/
private theorem frontend_ixvm_single_qrom_of_setups
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV fslots slots width : Nat} {W_aux : Type} [Fintype W_aux]
    {frontF : Front} {idxF : Nat}
    {cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (SF : FrontendQromSetup rowCapF cF certF exF entryIdxF keyF sysF
      packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    {lV : TypedLinked} {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (SV : DriverIxVMQromSetup rowCapV lV certV exV entryIdxV keyV sysV
      packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (s₀ : Digest)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    (attemptF attemptV : Digest × Digest →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (P_attF P_attV : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hlkF : ∀ (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest),
      BatchCoveredPinned (sysF.withFixedCommit d) BF.toBounds pa →
      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sysF
        pa.batch.preamble + 1 < 2 ^ 63)
    (hlkV : ∀ (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest),
      BatchCoveredPinned (sysV.withFixedCommit d) BV.toBounds pa →
      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sysV
        pa.batch.preamble + 1 < 2 ^ 63)
    {Event PF PV : (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (Event H)] [∀ H, DecidablePred (PF H)] [∀ H, DecidablePred (PV H)]
    {bF bV : ℝ}
    (hBoundF : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (PF H)
        (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV
          (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
          (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
          BF BV).run H)) (permOracleV pinnedOpY) ψ0 Q) ≤ bF)
    (hBoundV : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (PV H)
        (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV
          (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
          (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
          BF BV).run H)) (permOracleV pinnedOpY) ψ0 Q) ≤ bV)
    (hPF : ∀ H a,
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      let ds := (twoCircuitKeygenPair sysF sysV TF TV BF BV).run H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sysF.withFixedCommit ds.1) false
        (sharedSpongeOracle (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
          (twoCircuitRowMax sysF sysV) H) (attemptF ds a) = true →
      BatchCoveredPinned (sysF.withFixedCommit ds.1) BF.toBounds (attemptF ds a) →
      P_attF (attemptF ds a) →
      ¬ BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble →
      PF H a)
    (hPV : ∀ H a,
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      let ds := (twoCircuitKeygenPair sysF sysV TF TV BF BV).run H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit ds.2) false
        (sharedSpongeOracle (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
          (twoCircuitRowMax sysF sysV) H) (attemptV ds a) = true →
      BatchCoveredPinned (sysV.withFixedCommit ds.2) BV.toBounds (attemptV ds a) →
      P_attV (attemptV ds a) →
      ¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptV ds a).batch.preamble →
      PV H a)
    (hEvent : ∀ H a, Event H a →
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      let stepMax := twoCircuitStepMax BF BV
      let chunkMax := twoCircuitChunkMax sysF BF sysV BV
      let rowMax := twoCircuitRowMax sysF sysV
      let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
      let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
      let ds := (dF_H, dV_H)
      QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
        (attemptF ds a) ∧
      QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
        (attemptV ds a) ∧
      P_attF (attemptF ds a) ∧
      P_attV (attemptV ds a) ∧
      ∃ dF dV : Digest16,
        batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
        batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
        ¬ FrontendIxVMComposedConclusion hΩ dF dV) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
        measProb (Event H)
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤ bF + bV := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  refine two_circuit_kgPair_combine s₀ sysF sysV TF TV BF BV hBoundF hBoundV fun H a hE => ?_
  obtain ⟨hQF_acc, hQV_acc, hPattF, hPattV, dF, dV, hclF, hclV, hnot⟩ := hEvent H a hE
  have hrun := run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H
  have hQF' : QromAcceptedBatchSharedWithCap (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV)
      rowCapF s₀ keyF sysF BF H ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H).1
      (attemptF ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a) := by
    simpa only [hrun] using hQF_acc
  have hQV' : QromAcceptedBatchSharedWithCap (twoCircuitStepMax BF BV)
      (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV)
      rowCapV s₀ keyV sysV BV H ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H).2
      (attemptV ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a) := by
    simpa only [hrun] using hQV_acc
  by_contra hcon
  rw [not_or] at hcon
  have hFBF : BatchStatementHoldsFieldBase starkModel sysF TF BF
      (attemptF ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a).batch.preamble := by
    by_contra hnf
    exact hcon.1 (hPF H a hQF'.1 hQF'.2.1 (by rw [hrun]; exact hPattF) hnf)
  have hFBV : BatchStatementHoldsFieldBase starkModel sysV TV BV
      (attemptV ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a).batch.preamble := by
    by_contra hnv
    exact hcon.2 (hPV H a hQV'.1 hQV'.2.1 (by rw [hrun]; exact hPattV) hnv)
  have hConclF := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF' (hlkF _ _ hQF'.2.1)
    (by rw [hrun]; exact hclF) hFBF
  have hConclV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV' (hlkV _ _ hQV'.2.1)
    (by rw [hrun]; exact hclV) hFBV
  exact hnot (frontendIxVMComposedConclusion_of_conclusions hΩ hConclF hConclV)

/-- Setup-agnostic three-attempt Frontend + Two-Run Compiled IxVM shared-QRO reduction
(shared by `61b` and `63.5b` × `check` and `checkEnv`). -/
private theorem frontend_ixvm_two_run_qrom_of_setups
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV fslots slots width : Nat} {W_aux : Type} [Fintype W_aux]
    {frontF : Front} {idxF : Nat}
    {cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest} {BF : BatchBounds}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (SF : FrontendQromSetup rowCapF cF certF exF entryIdxF keyF sysF
      packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    {lV : TypedLinked} {idV : String → Except String Nat}
    {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest} {BV : BatchBounds}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (SV : DriverIxVMQromSetup rowCapV lV certV exV entryIdxV keyV sysV
      packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (s₀ : Digest)
    {advU : Digest × Digest → ℕ →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    {ψ0 : QState (TwoCircuitSpongeQuery sysF BF sysV BV ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    {Q : ℕ}
    (attemptF attemptB attemptA : Digest × Digest →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (P_attF P_attV : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hlkF : ∀ (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest),
      BatchCoveredPinned (sysF.withFixedCommit d) BF.toBounds pa →
      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sysF
        pa.batch.preamble + 1 < 2 ^ 63)
    (hlkV : ∀ (d : Digest) (pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest),
      BatchCoveredPinned (sysV.withFixedCommit d) BV.toBounds pa →
      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sysV
        pa.batch.preamble + 1 < 2 ^ 63)
    {Event PF PV : (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) →
      TwoCircuitSpongeQuery sysF BF sysV BV × (PinnedSpongeAns fslots slots width × W_aux) → Prop}
    [∀ H, DecidablePred (Event H)] [∀ H, DecidablePred (PF H)] [∀ H, DecidablePred (PV H)]
    {bF bV bMax : ℝ}
    (hBoundF : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (PF H)
        (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV
          (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
          (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
          BF BV).run H)) (permOracleV pinnedOpY) ψ0 Q) ≤ bF)
    (hBoundV : (1 / (Fintype.card
        (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H, measProb (PV H)
        (runWithOracle H (advU ((twoCircuitKeygenPair sysF sysV
          (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
          (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
          BF BV).run H)) (permOracleV pinnedOpY) ψ0 Q) ≤ bV)
    (hMax : bF + bV ≤ bMax)
    (hPF : ∀ H a,
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      let ds := (twoCircuitKeygenPair sysF sysV TF TV BF BV).run H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sysF.withFixedCommit ds.1) false
        (sharedSpongeOracle (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
          (twoCircuitRowMax sysF sysV) H) (attemptF ds a) = true →
      BatchCoveredPinned (sysF.withFixedCommit ds.1) BF.toBounds (attemptF ds a) →
      P_attF (attemptF ds a) →
      ¬ BatchStatementHoldsFieldBase starkModel sysF TF BF (attemptF ds a).batch.preamble →
      PF H a)
    (hPV : ∀ H a,
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      let ds := (twoCircuitKeygenPair sysF sysV TF TV BF BV).run H
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit ds.2) false
        (sharedSpongeOracle (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
          (twoCircuitRowMax sysF sysV) H) (attemptB ds a) = true →
      BatchCoveredPinned (sysV.withFixedCommit ds.2) BV.toBounds (attemptB ds a) →
      P_attV (attemptB ds a) →
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sysV.withFixedCommit ds.2) false
        (sharedSpongeOracle (twoCircuitStepMax BF BV) (twoCircuitChunkMax sysF BF sysV BV)
          (twoCircuitRowMax sysF sysV) H) (attemptA ds a) = true →
      BatchCoveredPinned (sysV.withFixedCommit ds.2) BV.toBounds (attemptA ds a) →
      P_attV (attemptA ds a) →
      (¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptB ds a).batch.preamble ∨
       ¬ BatchStatementHoldsFieldBase starkModel sysV TV BV (attemptA ds a).batch.preamble) →
      PV H a)
    (hEvent : ∀ H a, Event H a →
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      let stepMax := twoCircuitStepMax BF BV
      let chunkMax := twoCircuitChunkMax sysF BF sysV BV
      let rowMax := twoCircuitRowMax sysF sysV
      let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
      let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
      let ds := (dF_H, dV_H)
      QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
        (attemptF ds a) ∧
      QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
        (attemptB ds a) ∧
      QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
        (attemptA ds a) ∧
      P_attF (attemptF ds a) ∧
      P_attV (attemptB ds a) ∧
      P_attV (attemptA ds a) ∧
      ∃ dF dB dA : Digest16,
        batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
        batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
        batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
        ¬ (CompiledElabIxonLiteConclusion dF ∧
           @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dB ∧
           @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
             (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA)) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BF BV
    let chunkMax := twoCircuitChunkMax sysF BF sysV BV
    let rowMax := twoCircuitRowMax sysF sysV
    let p :=
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysF BF sysV BV → PinnedSpongeAns fslots slots width,
          measProb (Event H)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q)
    p ≤ bF + bV ∧ p ≤ bMax := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hExact := two_circuit_kgPair_combine s₀ sysF sysV TF TV BF BV hBoundF hBoundV fun H a hE => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hPattF, hPattB, hPattA, dF, dB, dA,
      hclF, hclB, hclA, hnot⟩ := hEvent H a hE
    have hrun := run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H
    have hQF' : QromAcceptedBatchSharedWithCap (twoCircuitStepMax BF BV)
        (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV)
        rowCapF s₀ keyF sysF BF H ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H).1
        (attemptF ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a) := by
      simpa only [hrun] using hQF_acc
    have hQB' : QromAcceptedBatchSharedWithCap (twoCircuitStepMax BF BV)
        (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV)
        rowCapV s₀ keyV sysV BV H ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H).2
        (attemptB ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a) := by
      simpa only [hrun] using hQB_acc
    have hQA' : QromAcceptedBatchSharedWithCap (twoCircuitStepMax BF BV)
        (twoCircuitChunkMax sysF BF sysV BV) (twoCircuitRowMax sysF sysV)
        rowCapV s₀ keyV sysV BV H ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H).2
        (attemptA ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a) := by
      simpa only [hrun] using hQA_acc
    by_contra hcon
    rw [not_or] at hcon
    have hFBF : BatchStatementHoldsFieldBase starkModel sysF TF BF
        (attemptF ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a).batch.preamble := by
      by_contra hnf
      exact hcon.1 (hPF H a hQF'.1 hQF'.2.1 (by rw [hrun]; exact hPattF) hnf)
    have hFBB : BatchStatementHoldsFieldBase starkModel sysV TV BV
        (attemptB ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a).batch.preamble := by
      by_contra hnb
      exact hcon.2 (hPV H a hQB'.1 hQB'.2.1 (by rw [hrun]; exact hPattB)
        hQA'.1 hQA'.2.1 (by rw [hrun]; exact hPattA) (Or.inl hnb))
    have hFBA : BatchStatementHoldsFieldBase starkModel sysV TV BV
        (attemptA ((twoCircuitKeygenPair sysF sysV TF TV BF BV).run H) a).batch.preamble := by
      by_contra hna
      exact hcon.2 (hPV H a hQB'.1 hQB'.2.1 (by rw [hrun]; exact hPattB)
        hQA'.1 hQA'.2.1 (by rw [hrun]; exact hPattA) (Or.inr hna))
    have hConclF := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF' (hlkF _ _ hQF'.2.1)
      (by rw [hrun]; exact hclF) hFBF
    have hConclB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB' (hlkV _ _ hQB'.2.1)
      (by rw [hrun]; exact hclB) hFBB
    have hConclA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap.{u + 1} Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA' (hlkV _ _ hQA'.2.1)
      (by rw [hrun]; exact hclA) hFBA
    exact hnot ⟨hConclF, hConclB, hConclA⟩
  exact ⟨hExact, hExact.trans hMax⟩

/-! ## Section 4: Driver-Certified Full-Cap (`61.5b` / `61.0b`) & Tightened `ixvm-2p23` (`64.0b` / `63.5b`)
Single-Run, Two-Run & `no-False` QROM Headlines -/

section DriverVWithCap

variable
  (V : Type w) [Ix.Kernel.SetTheory V]
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groups : List (String × List String)}
  {id : String → Except String Nat}
  {cert : CompiledCertOf l.prepared.environment.source l.entry id}
  {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
  {key : Key} {sys : System Goldilocks Digest}

section Qrom61_5

variable
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO Single-Run Compiled IxVM Soundness
(`strictOk = true`, `--params-entry` 16-field ABI, parametric `rowCap ≤ 2^39`):**
Zero `balanceKeyOk`, zero `statementOk`, zero `BatchLogDegLE`, zero `hDepth`, zero `hbud`. -/
theorem compiled_ixvm_driver_single_run_qrom61_5_strict_withCap :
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
          ∃ d16 : Digest16,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            ¬ IxVMCompiledConclusion V d16)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ d16 : Digest16,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              ¬ IxVMCompiledConclusion V d16)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  exact driver_single_run_qrom_of_setup V S hT s₀ attempt (fun _ => True)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom S.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQacc, hEx⟩ => ⟨hQacc, trivial, hEx⟩)

/-- **Driver-Certified Full-Cap Two-Run (`~61.0b`) Standard-QRO Compiled IxVM Soundness
(`ModulesArtifact` + `IxVMTwoRunConclusion`, `strictOk = true`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_qrom61_5_strict_withCap :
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
          ∃ dB dA : Digest16,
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
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup V S hT s₀ attemptB attemptA (fun _ => True)
    (IxVMTwoRunConclusion V) (fun hB hA => ixvmTwoRunConclusion_of_conclusions V hB hA)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom S.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQB, hQA, hEx⟩ => ⟨hQB, hQA, trivial, trivial, hEx⟩)).trans_eq (by ring)

end Qrom61_5

section Qrom64

variable
  {B : BatchBounds}
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO Single-Run Compiled IxVM
Soundness (`BatchLogDegLE 23`, `IxVm2p23_4096ShShape`, `strictOk = true`, `--params-entry`
16-field ABI, parametric `rowCap ≤ 2^39`):**
Zero `balanceKeyOk`, zero `statementOk`, zero `sys.maxLogDegree ≤ 23` restriction, zero `hDepth`. -/
theorem compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap :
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
          ∃ d16 : Digest16,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            ¬ IxVMCompiledConclusion V d16)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ d16 : Digest16,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              ¬ IxVMCompiledConclusion V d16)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  exact driver_single_run_qrom_of_setup V S hT s₀ attempt (BatchLogDegLE 23)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshape hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attempt)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h => h)

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run (`~63.5b`) Standard-QRO Compiled
IxVM Soundness (`ModulesArtifact` + `IxVMTwoRunConclusion`, `BatchLogDegLE 23`,
`IxVm2p23_4096ShShape`, `strictOk = true`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap :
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
          ∃ dB dA : Digest16,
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
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup V S hT s₀ attemptB attemptA (BatchLogDegLE 23)
    (IxVMTwoRunConclusion V) (fun hB hA => ixvmTwoRunConclusion_of_conclusions V hB hA)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshape hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptB)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h => h)).trans_eq (by ring)

end Qrom64

end DriverVWithCap

section DriverVStrict

variable
  (V : Type w) [Ix.Kernel.SetTheory V]
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groups : List (String × List String)}
  {id : String → Except String Nat}
  {cert : CompiledCertOf l.prepared.environment.source l.entry id}
  {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
  {key : Key} {sys : System Goldilocks Digest}

section Qrom61_5

variable
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO Single-Run Compiled IxVM Soundness
(`rowCap = 2^39`, `strictOk = true`, `--params-entry` 16-field ABI).** -/
theorem compiled_ixvm_driver_single_run_qrom61_5_strict :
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
          ∃ d16 : Digest16,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            ¬ IxVMCompiledConclusion V d16)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            ∃ d16 : Digest16,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              ¬ IxVMCompiledConclusion V d16)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_single_run_qrom61_5_strict_withCap V
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap Two-Run (`~61.0b`) Standard-QRO Compiled IxVM Soundness
(`ModulesArtifact` + `IxVMTwoRunConclusion`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_qrom61_5_strict :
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
          ∃ dB dA : Digest16,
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
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_two_run_qrom61_5_strict_withCap V
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

end Qrom61_5

section Qrom64

variable
  {B : BatchBounds}
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO Single-Run Compiled IxVM
Soundness (`rowCap = 2^39`, `strictOk = true`, `--params-entry` 16-field ABI).** -/
theorem compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict :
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
          ∃ d16 : Digest16,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            ¬ IxVMCompiledConclusion V d16)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ d16 : Digest16,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              ¬ IxVMCompiledConclusion V d16)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap V
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run (`~63.5b`) Standard-QRO Compiled
IxVM Soundness (`ModulesArtifact` + `IxVMTwoRunConclusion`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict :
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
          ∃ dB dA : Digest16,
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
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap V
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

end Qrom64

end DriverVStrict

section DriverVSetWithCap

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groups : List (String × List String)}
  {id : String → Except String Nat}
  {cert : CompiledCertOf l.prepared.environment.source l.entry id}
  {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
  {key : Key} {sys : System Goldilocks Digest}

section Qrom61_5

variable
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `Check` `no-False` Headline (`VSet.{u}`,
parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom61_5_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `CheckEnv` `no-False` Headline (`VSet.{u}`,
parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom61_5_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Full-Cap Two-Run `Binding + Check` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    compiled_ixvm_driver_two_run_qrom61_5_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Driver-Certified Full-Cap Two-Run `Binding + CheckEnv` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
  obtain ⟨S⟩ := exists_driverIxVMQromSetup
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup.{u + 1} Ix.Kernel.VSet.{u} S hT s₀ attemptB attemptA
    (fun _ => True)
    (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
    (fun hB hA => ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom S.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQB, hQA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
        hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQB, hQA, trivial, trivial, dB, dA, hclB, hclA, fun hTwo =>
        hNot ⟨hTwo, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)).trans_eq
    (by ring)

end Qrom61_5

section Qrom64

variable
  {B : BatchBounds}
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `Check` `no-False` Headline
(`VSet.{u}`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, hdeg, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, hdeg, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `CheckEnv` `no-False` Headline
(`VSet.{u}`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, hdeg, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, hdeg, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + Check` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, hdegB, hdegA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + CheckEnv` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, parametric `rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
  obtain ⟨S⟩ := exists_driverIxVMQromSetup
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup.{u + 1} Ix.Kernel.VSet.{u} S hT s₀ attemptB attemptA
    (BatchLogDegLE 23)
    (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
    (fun hB hA => ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshape hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptB)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ ⟨hQB, hQA, hdegB, hdegA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
        rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, fun hTwo =>
        hNot ⟨hTwo, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)).trans_eq
    (by ring)

end Qrom64

end DriverVSetWithCap

section DriverVSetStrict

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groups : List (String × List String)}
  {id : String → Except String Nat}
  {cert : CompiledCertOf l.prepared.environment.source l.entry id}
  {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
  {key : Key} {sys : System Goldilocks Digest}

section Qrom61_5

variable
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `Check` `no-False` Headline (`VSet.{u}`,
`rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap `61.5`-Bit Standard-QRO `CheckEnv` `no-False` Headline (`VSet.{u}`,
`rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap Two-Run `Binding + Check` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Driver-Certified Full-Cap Two-Run `Binding + CheckEnv` `no-False` Headline (`VSet.{u}` +
`ModulesArtifact`, `~61.0b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

end Qrom61_5

section Qrom64

variable
  {B : BatchBounds}
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
  (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
  (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B cert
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
      0 constFold = true)

include hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `Check` `no-False` Headline
(`VSet.{u}`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO `CheckEnv` `no-False` Headline
(`VSet.{u}`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict :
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap hΩ
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + Check` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Driver-Certified Tightened `64.0`-Bit `ixvm-2p23` Two-Run `Binding + CheckEnv` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict :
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hb hex hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

end Qrom64

end DriverVSetStrict

/-! ### Section 4B: Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Standard-QRO Headlines
(`buildFromExportPerChip`, `formalKeyOfCertPerChip`, `checkCompiledIxVMKeyPinPerChip`,
`CertifiedIxVMLinkedBelowStream`) -/

section DriverVWithCapPerChip

variable
  (V : Type w) [Ix.Kernel.SetTheory V]
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    true false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true true profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
  (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
  {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
  {pCfg : PerChipConfig}
  {id : String → Except String Nat}
  {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
  {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}

section Qrom61_5PerChip

variable
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
  (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B pc.cert
    (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
  (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
    pinnedPkgDigest pinnedVkDigest = true)
  (hT : fixedTraceOk sys
    (FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)

include hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hb hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Shipped Per-Chip Fused + Stream-Eliminated Full-Cap `61.5`-Bit Standard-QRO Single-Run
Compiled `IxVM-C` Soundness (`buildFromExportPerChip`, `CertifiedIxVMLinkedBelowStream`,
parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_single_run_qrom61_5_withCap_fused_stream_fromExport_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ d16 : Digest16,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            ¬ IxVMCompiledConclusion V d16)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ d16 : Digest16,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              ¬ IxVMCompiledConclusion V d16)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hb hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  exact driver_single_run_qrom_of_setup V S hT s₀ attempt (fun _ => True)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom S.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQacc, hEx⟩ => ⟨hQacc, trivial, hEx⟩)

/-- **Shipped Per-Chip Fused + Stream-Eliminated Full-Cap Two-Run (`~61.0b`) Standard-QRO
Compiled `IxVM-C` Soundness (`ModulesArtifact` + `IxVMTwoRunConclusion`, `buildFromExportPerChip`,
parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_two_run_qrom61_5_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ dB dA : Digest16,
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
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hb hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup V S hT s₀ attemptB attemptA (fun _ => True)
    (IxVMTwoRunConclusion V) (fun hB hA => ixvmTwoRunConclusion_of_conclusions V hB hA)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom S.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQB, hQA, hEx⟩ => ⟨hQB, hQA, trivial, trivial, hEx⟩)).trans_eq (by ring)

end Qrom61_5PerChip

section Qrom64PerChip

variable
  {B : BatchBounds}
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
  (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B pc.cert
    (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
  (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
    pinnedPkgDigest pinnedVkDigest = true)
  (hT : fixedTraceOk sys
    (FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
  (hshape : IxVm2p23_4096ShShape sys B)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)

include hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hb hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Shipped Per-Chip Fused + Stream-Eliminated Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO
Single-Run Compiled `IxVM-C` Soundness (`buildFromExportPerChip`, `CertifiedIxVMLinkedBelowStream`,
parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_single_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ d16 : Digest16,
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            ¬ IxVMCompiledConclusion V d16)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ d16 : Digest16,
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              ¬ IxVMCompiledConclusion V d16)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hb hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots hwidth
    W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  exact driver_single_run_qrom_of_setup V S hT s₀ attempt (BatchLogDegLE 23)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshape hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attempt)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ ⟨hQacc, hdeg, hEx⟩ => ⟨hQacc, hdeg, hEx⟩)

/-- **Shipped Per-Chip Fused + Stream-Eliminated Tightened `64.0`-Bit `ixvm-2p23` Two-Run (`~63.5b`)
Standard-QRO Compiled `IxVM-C` Soundness (`ModulesArtifact` + `IxVMTwoRunConclusion`,
`buildFromExportPerChip`, parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_two_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ dB dA : Digest16,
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
            ∃ dB dA : Digest16,
              batchClaimsFp (attemptB d a).batch.preamble = [claimFp entryIdx dB] ∧
              batchClaimsFp (attemptA d a).batch.preamble = [claimFp entryIdx dA] ∧
              ¬ IxVMTwoRunConclusion V dA dB)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 4 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨S⟩ := exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hb hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup V S hT s₀ attemptB attemptA (BatchLogDegLE 23)
    (IxVMTwoRunConclusion V) (fun hB hA => ixvmTwoRunConclusion_of_conclusions V hB hA)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshape hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptB)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ ⟨hQB, hQA, hdegB, hdegA, hEx⟩ => ⟨hQB, hQA, hdegB, hdegA, hEx⟩)).trans_eq (by ring)

end Qrom64PerChip

end DriverVWithCapPerChip

section DriverVSetWithCapPerChip

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    true false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true true profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
  (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
  {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
  {pCfg : PerChipConfig}
  {id : String → Except String Nat}
  {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
  {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}

section Qrom61_5PerChip

variable
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
  (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B pc.cert
    (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
  (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
    pinnedPkgDigest pinnedVkDigest = true)
  (hT : fixedTraceOk sys
    (FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)

include hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hb hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel

/-- **Shipped Per-Chip Fused + Stream-Eliminated Full-Cap `61.5`-Bit Standard-QRO `Check` `no-False`
Headline (`VSet.{u}`, `buildFromExportPerChip`, parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom61_5_withCap_fused_stream_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Full-Cap `61.5`-Bit Standard-QRO `CheckEnv`
`no-False` Headline (`VSet.{u}`, `buildFromExportPerChip`, parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom61_5_withCap_fused_stream_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Full-Cap Two-Run `Binding + Check` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~61.0b`, `buildFromExportPerChip`, `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    compiled_ixvm_driver_two_run_qrom61_5_withCap_fused_stream_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hplain hfixed hroot hpin hT hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Full-Cap Two-Run `Binding + CheckEnv` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `~61.0b`, `buildFromExportPerChip`, `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    let B := (Pinned.aiurProfile key).bounds
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
  obtain ⟨S⟩ := exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hb hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup.{u + 1} Ix.Kernel.VSet.{u} S hT s₀ attemptB attemptA
    (fun _ => True)
    (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
    (fun hB hA => ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom S.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5 s₀ key sys _ hkey hsys hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQB, hQA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
        hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQB, hQA, trivial, trivial, dB, dA, hclB, hclA, fun hTwo =>
        hNot ⟨hTwo, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)).trans_eq
    (by ring)

end Qrom61_5PerChip

section Qrom64PerChip

variable
  {B : BatchBounds}
  {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
  (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
  (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
  (hsys : key.toPinnedSystem = some sys)
  (hdec : decodeKey vkBytes = some key)
  (hkey : Pinned.keyOk key = true)
  (hplain : Pinned.keyedPlainOk key = true)
  (hfixed : Pinned.noFixedOk key = false)
  (hroot : rootChecksFields16B pc.cert
    (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
  (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
    pinnedPkgDigest pinnedVkDigest = true)
  (hT : fixedTraceOk sys
    (FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
  (hshape : IxVm2p23_4096ShShape sys B)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)

include hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hb hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel

/-- **Shipped Per-Chip Fused + Stream-Eliminated Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO
`Check` `no-False` Headline (`VSet.{u}`, `buildFromExportPerChip`, parametric `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, hdeg, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, hdeg, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Tightened `64.0`-Bit `ixvm-2p23` Standard-QRO
`CheckEnv` `no-False` Headline (`VSet.{u}`, `buildFromExportPerChip`, `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
            IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)],
      let NT := fixedRootQueries starkModel sys T
      (1 / (Fintype.card
          (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := pinnedFixedRootH s₀ sys T B.toBounds H
            QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attempt d a) ∧
            BatchLogDegLE 23 (attempt d a) ∧
            ∃ (d16 : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attempt d a).batch.preamble = [claimFp entryIdx d16] ∧
              IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)
            (runWithOracle H
              (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, hbound⟩ :=
    compiled_ixvm_driver_single_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q Nv hQ hNv attempt _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
  obtain ⟨hQacc, hdeg, d16, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hcl, hFalse, hNot⟩ := hE
  exact ⟨hQacc, hdeg, d16, hcl, fun hConc =>
    hNot (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Tightened `64.0`-Bit `ixvm-2p23` Two-Run
`Binding + Check` `no-False` Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`,
`buildFromExportPerChip`, `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
    compiled_ixvm_driver_two_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hplain hfixed hroot hpin hT hshape hDepthCap hHfuel
  refine ⟨hMod, hfacts, hcl, himp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU
    hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine avg_measProb_mono (fun H a hE => ?_)
    (hbound s₀ hfslots hslots hwidth hAdvU hψ0 hQ hNv attemptB attemptA)
  obtain ⟨hQB, hQA, hdegB, hdegA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Tightened `64.0`-Bit `ixvm-2p23` Two-Run
`Binding + CheckEnv` `no-False` Headline (`VSet.{u}` + `ModulesArtifact`, `~63.5b`,
`buildFromExportPerChip`, `rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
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
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
  obtain ⟨S⟩ := exists_driverIxVMQromSetup_fused_stream_fromExport_perChip
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hb hk hsys hdec hkey hplain hfixed hroot hpin hDepthCap hHfuel
  refine ⟨S.hMod, S.hPinFacts, S.hClaimLen, S.hImported, fun s₀ fslots slots width hfslots hslots
    hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv attemptB attemptA _ => ?_⟩
  refine (driver_two_run_qrom_of_setup.{u + 1} Ix.Kernel.VSet.{u} S hT s₀ attemptB attemptA
    (BatchLogDegLE 23)
    (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ))
    (fun hB hA => ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshape hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptB)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond s₀ sys _ B hshape hT
      hfslots hslots (S.hcpow.trans hwidth) (hshape.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQ hNv attemptA)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ ⟨hQB, hQA, hdegB, hdegA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
        rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQB, hQA, hdegB, hdegA, dB, dA, hclB, hclA, fun hTwo =>
        hNot ⟨hTwo, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)).trans_eq
    (by ring)

end Qrom64PerChip

end DriverVSetWithCapPerChip

/-! ## Section 5: Single-Shared-Quantum-Oracle Multi-Circuit Standard-QRO Frontend (`verifyElabIxonLitePure`) →
`IxonLite` → Compiled `IxVM` E2E Headlines -/

section FrontendIxVMWithCap

variable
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

section Qrom61

variable
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF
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
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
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
  (hrootV : rootChecksFields16B certV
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
      0 constFoldV = true)

include hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV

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
theorem compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap :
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
          ∃ dF dV : Digest16,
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
            ∃ dF dV : Digest16,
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
  obtain ⟨SF⟩ := exists_frontendQromSetup
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMQromSetup
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptV _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  exact frontend_ixvm_single_qrom_of_setups hΩ SF hTF SV hTV s₀ attemptF attemptV
    (fun _ => True) (fun _ => True)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom SF.hbs hcov)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom SV.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.fst _
      (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.fst (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots) hwidth
      hAdvU hψ0 hQF hNvF attemptF)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
      (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.snd _
      (queryBound_twoCircuitKeygenPair_right sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.snd (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots) hwidth
      hAdvU hψ0 hQV hNvV attemptV)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ ⟨hQF_acc, hQV_acc, hEx⟩ => ⟨hQF_acc, hQV_acc, trivial, trivial, hEx⟩)

/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + check` `no-False` Headline (`~61.10b` full-cap, clearing `2^{-61}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `Check` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) := by
  classical
  obtain ⟨SF⟩ := exists_frontendQromSetup
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMQromSetup
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptB attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  exact frontend_ixvm_two_run_qrom_of_setups hΩ SF hTF SV hTV s₀ attemptF attemptB attemptA
    (fun _ => True) (fun _ => True)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom SF.hbs hcov)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom SV.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.fst _
      (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.fst (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots) hwidth
      hAdvU hψ0 hQF hNvF attemptF)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
      (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.snd _
      (queryBound_twoCircuitKeygenPair_right sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.snd (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots) hwidth
      hAdvU hψ0 hQV hNvV attemptB attemptA)
    (qrom61_two_term_le_max (by positivity) (by positivity))
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 h4 _ h5 => ⟨h1, h2, h3, h4, h5⟩)
    (fun _ _ ⟨hQF_acc, hQB_acc, hQA_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
        refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQF_acc, hQB_acc, hQA_acc, trivial, trivial, trivial, dF, dB, dA, hclF, hclB, hclA,
        fun ⟨hF, hB, hA⟩ => by
          let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
          have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
          exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
            ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)

/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + checkEnv` `no-False` Headline (`~61.10b` full-cap, clearing `2^{-61}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `CheckEnv` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckEnvCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
      p ≤ (7 / 8 : ℝ) * ((M / 2 ^ 61) ^ 2) := by
  classical
  obtain ⟨SF⟩ := exists_frontendQromSetup
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMQromSetup
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptB attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  exact frontend_ixvm_two_run_qrom_of_setups hΩ SF hTF SV hTV s₀ attemptF attemptB attemptA
    (fun _ => True) (fun _ => True)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom SF.hbs hcov)
    (fun _ _ hcov => lookupRows_lt_of_aiurProfile_qrom SV.hbs hcov)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.fst _
      (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.fst (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots) hwidth
      hAdvU hψ0 hQF hNvF attemptF)
    (innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
      (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.snd _
      (queryBound_twoCircuitKeygenPair_right sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.snd (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots) hwidth
      hAdvU hψ0 hQV hNvV attemptB attemptA)
    (qrom61_two_term_le_max (by positivity) (by positivity))
    (fun _ _ h1 h2 _ h3 => ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 _ h3 h4 _ h5 => ⟨h1, h2, h3, h4, h5⟩)
    (fun _ _ ⟨hQF_acc, hQB_acc, hQA_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
        refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQF_acc, hQB_acc, hQA_acc, trivial, trivial, trivial, dF, dB, dA, hclF, hclB, hclA,
        fun ⟨hF, hB, hA⟩ => by
          let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
          have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
          exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
            ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)

end Qrom61

section Qrom64

variable
  {BF : BatchBounds}
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF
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
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {BV : BatchBounds}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B certV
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
      0 constFoldV = true)

include hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF
  hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV

/-- **Post-Quantum Single-Shared-Quantum-Oracle Tightened `ixvm-2p23` (`~63.5b`) Frontend
(`verifyElabIxonLitePure`) → `IxonLite` → Driver-Certified Compiled `IxVM` → `VSet.{u}` & `no-False`
E2E Soundness Headline (Parametric `rowCapF, rowCapV ≤ 2^39`, `strictOk = true`):**
Single shared standard-QRO experiment over `TwoCircuitSpongeQuery sysF BF sysV BV` with
`IxVm2p23_4096ShShape` on both Frontend and Compiled `IxVM` plus runtime `BatchLogDegLE 23`,
bounding the uniform-average Born-rule failure probability of `FrontendIxVMComposedConclusion hΩ dF dV`
by `(7/8) * ((Q + NvF + 2*NTF + NTV) / 2^64)^2 + (7/8) * ((Q + NvV + 2*NTV + NTF) / 2^64)^2`. -/
theorem compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap :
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
          ∃ dF dV : Digest16,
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
            ∃ dF dV : Digest16,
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
  obtain ⟨SF⟩ := exists_frontendQromSetup
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMQromSetup
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptV _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  exact frontend_ixvm_single_qrom_of_setups hΩ SF hTF SV hTV s₀ attemptF attemptV
    (BatchLogDegLE 23) (BatchLogDegLE 23)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshapeF hcov)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshapeV hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.fst _
      (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.fst (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots)
      (SF.hcpow.trans hwidth) (hshapeF.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQF hNvF attemptF)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
      (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.snd _
      (queryBound_twoCircuitKeygenPair_right sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.snd (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots)
      (SV.hcpow.trans hwidth) (hshapeV.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQV hNvV attemptV)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h => h)

/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + check` `no-False` Headline (`~63.60b` tightened `ixvm-2p23`, clearing `2^{-63.5}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `Check` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) := by
  classical
  obtain ⟨SF⟩ := exists_frontendQromSetup
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMQromSetup
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptB attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  exact frontend_ixvm_two_run_qrom_of_setups hΩ SF hTF SV hTV s₀ attemptF attemptB attemptA
    (BatchLogDegLE 23) (BatchLogDegLE 23)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshapeF hcov)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshapeV hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.fst _
      (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.fst (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots)
      (SF.hcpow.trans hwidth) (hshapeF.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQF hNvF attemptF)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
      (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.snd _
      (queryBound_twoCircuitKeygenPair_right sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.snd (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots)
      (SV.hcpow.trans hwidth) (hshapeV.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQV hNvV attemptB attemptA)
    (qrom63_5_two_term_le_max (by positivity) (by positivity))
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 h5 h6 h7 => ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    (fun _ _ ⟨hQF_acc, hQB_acc, hQA_acc, hdegF, hdegB, hdegA, dF, dB, dA, refClaimB, refClaimT,
        refRoleBytes, refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQF_acc, hQB_acc, hQA_acc, hdegF, hdegB, hdegA, dF, dB, dA, hclF, hclB, hclA,
        fun ⟨hF, hB, hA⟩ => by
          let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
          have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
          exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
            ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)

/-- **Post-Quantum Single-Shared-Quantum-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` →
Compiled `IxVM` Two-Run `Binding + checkEnv` `no-False` Headline (`~63.60b` tightened `ixvm-2p23`, clearing `2^{-63.5}`, parametric `rowCapF, rowCapV ≤ 2^39`,
`strictOk = true`):**
Under ONE shared ideal-sponge + Merkle standard QRO `H : TwoCircuitSpongeQuery sysF BF sysV BV →
PinnedSpongeAns fslots slots width` with joint pre-adversary classical keygen `(dF_H, dV_H)`,
NO `Q`-query quantum adversary can output an accepted Frontend proof `attemptF` together with an
accepted Compiled `IxVM` `Binding` proof `attemptB` and `CheckEnv` proof `attemptA` targeting a
`False`-typed constant under `rt` without either colliding on BLAKE3 (`IxVMNoFalseBindingAndCheckEnvCollision`) or breaking
the single-circuit two-attempt compressed-oracle QRO bound (zero factor-of-2 loss on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
      p ≤ (7 / 8 : ℝ) * (M ^ 2 / 2 ^ 127) := by
  classical
  obtain ⟨SF⟩ := exists_frontendQromSetup
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMQromSetup
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q NvF NvV
      hQF hQV hNvF hNvV attemptF attemptB attemptA _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  exact frontend_ixvm_two_run_qrom_of_setups hΩ SF hTF SV hTV s₀ attemptF attemptB attemptA
    (BatchLogDegLE 23) (BatchLogDegLE 23)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshapeF hcov)
    (fun _ _ hcov => lookupRows_lt_of_ixVm2p23_qrom hshapeV hcov)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.fst _
      (queryBound_twoCircuitKeygenPair_left sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.fst (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots)
      (SF.hcpow.trans hwidth) (hshapeF.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQF hNvF attemptF)
    (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
      (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (twoCircuitKeygenPair sysF sysV TF TV BF BV) (default, default) Prod.snd _
      (queryBound_twoCircuitKeygenPair_right sysF sysV TF TV BF BV)
      (fun H => congrArg Prod.snd (run_twoCircuitKeygenPair s₀ sysF sysV TF TV BF BV H))
      hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots)
      (SV.hcpow.trans hwidth) (hshapeV.hqueryPow ▸ by omega) hwidth
      hAdvU hψ0 hQV hNvV attemptB attemptA)
    (qrom63_5_two_term_le_max (by positivity) (by positivity))
    (fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
    (fun _ _ h1 h2 h3 h4 h5 h6 h7 => ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    (fun _ _ ⟨hQF_acc, hQB_acc, hQA_acc, hdegF, hdegB, hdegA, dF, dB, dA, refClaimB, refClaimT,
        refRoleBytes, refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ =>
      ⟨hQF_acc, hQB_acc, hQA_acc, hdegF, hdegB, hdegA, dF, dB, dA, hclF, hclB, hclA,
        fun ⟨hF, hB, hA⟩ => by
          let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
          have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} hB hA
          exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hA, hTwo,
            ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩)

end Qrom64

end FrontendIxVMWithCap

section FrontendIxVMStrict

variable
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

section Qrom61

variable
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF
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
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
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
  (hrootV : rootChecksFields16B certV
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
      0 constFoldV = true)

include hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV

/-- **Post-Quantum Single-Shared-Quantum-Oracle Full-Cap (`~61.0b`) Frontend → `IxonLite` →
Compiled `IxVM` → `VSet.{u}` & `no-False` Headline (Default `rowCapF = rowCapV = 2^39`).** -/
theorem compiled_frontend_ixon_lite_ixvm_qrom61_5_strict :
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
          ∃ dF dV : Digest16,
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
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap
    hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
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
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
  compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap
    hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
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
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
  compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
    hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hDepthCapV hHfuelV

end Qrom61

section Qrom64

variable
  {BF : BatchBounds}
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF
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
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {BV : BatchBounds}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B certV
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
      0 constFoldV = true)

include hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF
  hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV

/-- **Post-Quantum Single-Shared-Quantum-Oracle Tightened `ixvm-2p23` (`~63.5b`) Frontend →
`IxonLite` → Compiled `IxVM` → `VSet.{u}` & `no-False` Headline (Default `rowCapF = rowCapV = 2^39`).** -/
theorem compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict :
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
          ∃ dF dV : Digest16,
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
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF : ℝ) / 2 ^ 64) ^ 2) :=
  compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap
    hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF
    hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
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
theorem compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
  compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF
    hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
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
theorem compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict :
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
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
              ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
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
  compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hTF hshapeF
    hDepthCapF hHfuelF hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hTV hshapeV hDepthCapV hHfuelV

end Qrom64

end FrontendIxVMStrict

end QromCompiledBridge

/-! ## Section 6: Axiom Locks (`#guard_msgs #print axioms`) -/

section AxiomLocks

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.fieldWitnessPlain_of_plainWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.fieldWitnessPlain_of_plainWitness

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_plainBase

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.batchStatementHoldsFieldPlainBase_of_base

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_concrete_uncond

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldBase_uncond_checked

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_uncond_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_fieldBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_fieldBase_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict


/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_aux

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_two_aux

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom61_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom61_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_check_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

end AxiomLocks

end Refine.EndToEnd.CompiledIxVMQrom
