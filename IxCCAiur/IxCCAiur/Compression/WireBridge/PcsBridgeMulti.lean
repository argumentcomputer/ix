import IxCCAiur.Compression.WireBridge.ShapeChecksMulti
import IxCCAiur.Compression.WireBridge.PcsTranscriptMulti
import IxCCAiur.Compression.WireBridge.PcsQueriesMulti

/-! # Multi-arity opening proof of a shard from the mirror's PCS check (`WireBridge.PcsBridgeMulti`)

Generalizes `WireBridge.PcsBridge` from binary folding (`maxLogArity = 1`) with a constant final
polynomial (`logFinalPolyLen = 0`) to variable-arity folding (`1 ≤ maxLogArity ≤ 3`) and an
arbitrary final polynomial length `2 ^ logFinalPolyLen`, targeting CertiFRI's
`verifyClaimsFromTensorMultiArity` along the canonical schedule
`scheduleOfShape params (claimShape claims)`:

* **The arity** (`multiArity_eq_true`, `multiArity_iff`,
  `verifyClaimsFromTensor_dispatch_of_multiArity`): `(aiurProfile k).multiArity` is `true`
  exactly when `1 < m.params.maxLogArity` (in particular `maxLogArity ∈ {2, 3}`). When
  `m.params.maxLogArity = 1`, `verifyClaimsFromTensor_eq_multiArity` equates the binary and
  multi-arity verifiers for every `logFinalPolyLen`, so a single `verifyClaimsFromTensorMultiArity`
  result covers all `1 ≤ m.params.maxLogArity ≤ 3` uniformly.
* **The decomposition** (`PcsRunMulti`, `verifyWithTensorMulti_of_pcsRunMulti`,
  `verifyClaimsFromTensorMultiArity_of_parts`): `verifyClaimsFromTensorMultiArity` decomposes into
  `widthsUniform`, `Fri.shapeOkMultiArity` at `scheduleOfShape params (claimShape claims)`, and
  the checks of `verifyWithTensorMulti` at `pcsChallengesMulti`. Query index count and range hold
  for every challenger run (`pcsChallengesMulti_indices`).
* **The proof's shape and `PcsArgs` entry** (`shardCanonicalScheduleOk`,
  `shardMirrorShapeOkMulti`, `verifyClaimsFromTensorMultiArity_of_pcsArgs`,
  `friShapeOkMultiArity_of_mirror`, `verifyClaimsFromTensorMultiArity_of_mirror`): reuses
  `friShapeOkMultiArity_of_pcsArgs` directly, keeping every theorem parametric in
  `canonicalScheduleOk = true` (which follows from `mirrorShapeOkMulti` via
  `canonicalScheduleOk_of_mirrorShapeOkMulti`).
* **One shard and the batch** (`pcs_of_checks_multi`, `pcs_of_checks_any`, `ShardChecksMultiQ`,
  `BatchChecksMultiQ`, `batchObligations_of_checks_multi`,
  `verifyBatchBytesPinned_of_checks_multi`, `verifyBatchBytesPinnedQ_of_checks_multi`): mirrors
  `PcsBridge.lean` for both `verifyShardWithFloor 1` and `verifyRootBytesWithFloor 1`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The arity -/

/-- With `1 < maxLogArity` (in particular `maxLogArity ∈ {2, 3}`), the Aiur profile uses the
multi-arity FRI verifier. -/
theorem multiArity_eq_true {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hgt : 1 < m.params.maxLogArity) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity = true := by
  have h : 1 < k.params.maxLogArity := hrel.1.2.2.2.1 ▸ hgt
  show decide (1 < k.params.toFriParams.maxLogArity) = true
  simp [KeyParams.toFriParams, h]

/-- The Aiur profile enables multi-arity folding if and only if `1 < m.params.maxLogArity`. -/
theorem multiArity_iff {m : SysKey} {k : Key} (hrel : SysKeyRel m k) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity = true ↔ 1 < m.params.maxLogArity := by
  have h : k.params.maxLogArity = m.params.maxLogArity := hrel.1.2.2.2.1.symm
  show decide (1 < k.params.toFriParams.maxLogArity) = true ↔ 1 < m.params.maxLogArity
  simp [KeyParams.toFriParams, h]

/-- Unified dispatch for all `1 ≤ m.params.maxLogArity` (covering `maxLogArity ∈ {1, 2, 3}` and
every `logFinalPolyLen`): `verifyClaimsFromTensorMultiArity` closes the PCS branch selected by
`(aiurProfile k).multiArity`. -/
theorem verifyClaimsFromTensor_dispatch_of_multiArity {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    (hma1 : 1 ≤ m.params.maxLogArity) {s : Cryptix.CertiFRI.P3.ChallengerState} {claims : PcsClaims}
    {proof : PcsProof}
    (hm : verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri
      claims proof = true) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          proof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims proof)
      = true := by
  by_cases hgt : 1 < m.params.maxLogArity
  · rw [multiArity_eq_true hrel hgt]
    exact hm
  · have h1 : m.params.maxLogArity = 1 := by omega
    have hsys1 : sys.fri.maxLogArity = 1 := by
      rw [toPinnedSystem_fri hs]
      exact hrel.1.2.2.2.1.symm.trans h1
    rw [multiArity_eq_false hrel h1]
    exact (verifyClaimsFromTensor_eq_multiArity hsys1 (by decide) v6InputMmcs v6FriMmcs
      challenger3V6Batch s claims proof).trans hm

/-! ## The decomposition -/

/-- **The checks of `verifyWithTensorMulti`** at `pcsChallengesMulti` under the canonical schedule
`scheduleOfShape params (claimShape claims)`, other than the count and range of the query indices
(`pcsChallengesMulti_indices`): the proof-of-work checks, the input commitments, every query's
multi-arity checks (`pcsResultsMulti`), and the multi-arity commit-phase commitments
(`commitChecksMulti`). -/
structure PcsRunMulti (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop where
  powOk : (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims))
    proof).powOk = true
  input : inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
    proof.inputOpenings
    (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims)) proof).indices
    = true
  queries : (pcsResultsMulti params claims (scheduleOfShape params (claimShape claims)) proof
    (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims)) proof)).all
      (·.ok) = true
  commits : commitChecksMulti v6FriMmcs params.numQueries
    (logMaxHeight params.logBlowup (claimShape claims))
    (scheduleOfShape params (claimShape claims))
    proof.commitPhaseCommits proof.commitPhaseOpenings
    (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims)) proof).indices
    ((pcsResultsMulti params claims (scheduleOfShape params (claimShape claims)) proof
      (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims)) proof)).map
        (·.rows)) = true

/-- **`verifyWithTensorMulti` from `PcsRunMulti`**, discharging the query-index count and domain
bound via `pcsChallengesMulti_indices`. -/
theorem verifyWithTensorMulti_of_pcsRunMulti {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hr : PcsRunMulti s params claims proof) :
    verifyWithTensorMulti v6InputMmcs v6FriMmcs params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof
      (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims)) proof)
      = true := by
  set arities := scheduleOfShape params (claimShape claims)
  set ch := pcsChallengesMulti s params claims arities proof
  have hlt : (List.range params.numQueries).all (fun t =>
      decide (ch.indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims))) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true ((pcsChallengesMulti_indices s params claims arities proof).2 t
      (List.mem_range.mp ht))
  have hn : (ch.indices.size == params.numQueries) = true :=
    beq_iff_eq.mpr (pcsChallengesMulti_indices s params claims arities proof).1
  show (ch.powOk
    && (ch.indices.size == params.numQueries)
    && (List.range params.numQueries).all (fun t =>
      decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims)))
    && inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
      proof.inputOpenings ch.indices
    && (pcsResultsMulti params claims arities proof ch).all (·.ok)
    && commitChecksMulti v6FriMmcs params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((pcsResultsMulti params claims arities proof ch).map (·.rows))) = true
  rw [hr.powOk, hn, hlt, hr.input, hr.queries, hr.commits]
  rfl

/-- **`verifyClaimsFromTensorMultiArity`, conjunct by conjunct.** -/
theorem verifyClaimsFromTensorMultiArity_of_parts {s : Cryptix.CertiFRI.P3.ChallengerState}
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hw : widthsUniform claims = true)
    (hs : Fri.shapeOkMultiArity (F := Goldilocks)
      (scheduleOfShape params (claimShape claims)) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof = true)
    (hr : PcsRunMulti s params claims proof) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s params claims proof
      = true := by
  show (widthsUniform claims && (Fri.shapeOkMultiArity (F := Goldilocks)
      (scheduleOfShape params (claimShape claims)) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof &&
    verifyWithTensorMulti v6InputMmcs v6FriMmcs params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof
      (pcsChallengesMulti s params claims (scheduleOfShape params (claimShape claims)) proof)))
    = true
  rw [hw, hs, verifyWithTensorMulti_of_pcsRunMulti hr]
  rfl

/-! ## Multi-arity shape helpers and `PcsArgs` entry -/

/-- The canonical-schedule check of the shard `p` under the key `m`. -/
def shardCanonicalScheduleOk (m : SysKey) (p : StarkWire.ShardProof) : Bool :=
  canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen m.params.maxLogArity
    p.openingProof

/-- The multi-arity shape checks of the mirror's PCS inputs for the shard `p` under the key `m`, at
the widths of its active circuits. -/
def shardMirrorShapeOkMulti (m : SysKey) (p : StarkWire.ShardProof) : Bool :=
  mirrorShapeOkMulti (keyMainWidths (selectActiveCircuits m.circuits p.active).circuits)
    (keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits)
    (keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits)
    (keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices)
    p.logDegrees m.params.logBlowup m.params.logFinalPolyLen m.params.maxLogArity p.openingProof

/-- `mirrorShapeOkMulti` carries `canonicalScheduleOk`. -/
theorem canonicalScheduleOk_of_mirrorShapeOkMulti {wS1 wS2 wQ wP logDegrees : NatList}
    {logBlowup logFinalPolyLen maxLogArity : Nat} {opening : StarkWire.FriProof}
    (h : mirrorShapeOkMulti wS1 wS2 wQ wP logDegrees logBlowup logFinalPolyLen maxLogArity opening
      = true) :
    canonicalScheduleOkProof logDegrees logBlowup logFinalPolyLen maxLogArity opening = true :=
  ((foldScheduleOkMulti_spec _ _ _ _ _).mp
    ((mirrorShapeOkMulti_spec _ _ _ _ _ _ _ _ _).mp h).2.2.2).2.2.2

/-- `shardMirrorShapeOkMulti` implies `shardCanonicalScheduleOk`. -/
theorem shardCanonicalScheduleOk_of_mirrorShapeOkMulti {m : SysKey} {p : StarkWire.ShardProof}
    (h : shardMirrorShapeOkMulti m p = true) :
    shardCanonicalScheduleOk m p = true :=
  canonicalScheduleOk_of_mirrorShapeOkMulti h

/-- The claims' log-degrees are the mirror's whenever `claimsShapeOk` holds and the log-degree
lists match. -/
theorem shapeDegrees_of_claimsShapeOk_of_eq {logDegrees : NatList} {logDegreesArr : Array Nat}
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hLD : natListToList logDegrees = logDegreesArr.toList)
    (hcl : claimsShapeOk params logDegreesArr claims proof = true) :
    ShapeDegrees logDegrees (claimShape claims) := by
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨-, hdeg1⟩, hdeg2⟩ := hcl
  constructor
  · intro x hx
    rw [hLD]
    exact of_decide_eq_true (List.all_eq_true.mp hdeg1 x hx)
  · intro d hd'
    rw [hLD] at hd'
    obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg2 d hd')
    exact ⟨x, hx, beq_iff_eq.mp hxd⟩

/-- **`verifyClaimsFromTensorMultiArity` directly from an accepted `PcsArgs` run**, parametric in
`canonicalScheduleOk = true`, `claimsShapeOk = true`, and `PcsRunMulti`. -/
theorem verifyClaimsFromTensorMultiArity_of_pcsArgs {a : PcsArgs} (hacc : a.Accepts)
    (hnq0 : 0 < a.numQueries) (hma1 : 1 ≤ a.maxLogArity)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams} {logDegreesArr : Array Nat}
    {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hLD : natListToList a.logDegrees = logDegreesArr.toList)
    (hcl : claimsShapeOk params logDegreesArr claims proof = true)
    (hrun : PcsRunMulti s params claims proof) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s params claims proof
      = true := by
  have hw : widthsUniform claims = true := by
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl
    exact hcl.1.1.1.1.1.1.1.1
  exact verifyClaimsFromTensorMultiArity_of_parts hw
    (friShapeOkMultiArity_of_pcsArgs hacc hnq0 hma1 hc hF hlb hfp hma hnq hLD hcl) hrun

/-! ## `Fri.shapeOkMultiArity` and one shard -/

/-- **`Fri.shapeOkMultiArity` from an accepted shard**, parametric in `canonicalScheduleOk = true`
and `claimsShapeOk = true`. -/
theorem friShapeOkMultiArity_of_mirror {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true) :
    Fri.shapeOkMultiArity (F := Goldilocks) (scheduleOfShape sys.fri (claimShape claims)) sys.fri
      (claimShape claims) (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      P.openingProof = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok
    = 1 from hok)
  have hfri := toPinnedSystem_fri hs
  exact friShapeOkMultiArity_of_pcsArgs (a := shardPcsArgs m p input shard z0m pins)
    hsa.pcs_accepted.raw_accepted hsa.securityFloor.numQueries_pos hsa.maxLogArity_bounds.1 hc
    hP.2.2.2.2.2.2.1
    (by change sys.fri.logBlowup = m.params.logBlowup; rw [hfri, hrel.1.1]; rfl)
    (by change sys.fri.logFinalPolyLen = m.params.logFinalPolyLen; rw [hfri, hrel.1.2.2.1]; rfl)
    (by change sys.fri.maxLogArity = m.params.maxLogArity; rw [hfri, hrel.1.2.2.2.1]; rfl)
    (by change sys.fri.numQueries = m.params.numQueries; rw [hfri, hrel.1.2.2.2.2.1]; rfl)
    (lrel_eq hP.2.2.2.2.2.1) hcl

/-- **`verifyClaimsFromTensorMultiArity` for one shard from the mirror**, parametric in
`canonicalScheduleOk = true`, `claimsShapeOk = true`, and `PcsRunMulti`. -/
theorem verifyClaimsFromTensorMultiArity_of_mirror {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : PcsRunMulti s sys.fri claims P.openingProof) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
      P.openingProof = true := by
  have hw : widthsUniform claims = true := by
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl
    exact hcl.1.1.1.1.1.1.1.1
  exact verifyClaimsFromTensorMultiArity_of_parts hw
    (friShapeOkMultiArity_of_mirror hrel hs hok hP hc hcl) hrun

/-- **The PCS check of one shard from the mirror (uniform over `1 ≤ maxLogArity ≤ 3`).** For a
shard `verifyShardWithFloor 1` accepts, the PCS conjunct of `checkAfterChallengesPinned` holds at
state `s` given `canonicalScheduleOk`, `claimsShapeOk`, and `PcsRunMulti`. -/
theorem pcs_of_checks_multi {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : PcsRunMulti s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          P.openingProof) = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok
    = 1 from hok)
  exact verifyClaimsFromTensor_dispatch_of_multiArity hrel hs hsa.maxLogArity_bounds.1
    (verifyClaimsFromTensorMultiArity_of_mirror hrel hs hok hP hc hcl hrun)

/-- **Arity-dispatching shard PCS check**, routing `maxLogArity = 1` (`multiArity = false`) to
`pcs_of_checks` and `1 < maxLogArity ≤ 3` (`multiArity = true`) to `pcs_of_checks_multi`. -/
theorem pcs_of_checks_any {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims}
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hbin : m.params.maxLogArity = 1 →
      shardMirrorShapeOk m p = true ∧
      tensorCapOk sys.fri (claimShape claims) = true ∧
      PcsRun s sys.fri claims P.openingProof)
    (hmulti : 1 < m.params.maxLogArity →
      shardCanonicalScheduleOk m p = true ∧
      PcsRunMulti s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          P.openingProof) = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok
    = 1 from hok)
  by_cases hgt : 1 < m.params.maxLogArity
  · obtain ⟨hc, hrun⟩ := hmulti hgt
    exact pcs_of_checks_multi hrel hs hok hP hc hcl hrun
  · obtain ⟨hshape, htc, hrun⟩ := hbin (by have := hsa.maxLogArity_bounds.1; omega)
    exact pcs_of_checks hrel hs hok hP hshape htc hcl hrun

/-! ## The batch -/

/-- Multi-arity counterpart of `ShardChecksQ`: replaces `shardMirrorShapeOk` and `PcsRun` with
`canonicalScheduleOk` (derivable from `shardMirrorShapeOkMulti`) and `PcsRunMulti`. -/
structure ShardChecksMultiQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true
  canonicalSchedule : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
    m.params.maxLogArity p.openingProof = true
  claims : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA) P.openingProof = true
  run : PcsRunMulti
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).state
    sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof

/-- Multi-arity counterpart of `BatchChecksQ`: `ShardChecksMultiQ` for every shard. -/
structure BatchChecksMultiQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (lcOf (v6BatchInit k) sys a).1 (lcOf (v6BatchInit k) sys a).2.1
      (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardChecksMultiQ qlog m sys p P (a.pinned.getD i #[]) (zOf (v6BatchInit k) sys a).1
      (lcOf (v6BatchInit k) sys a).2.2 i

/-- `ShardChecksMultiQ` with the shipped shape check. -/
abbrev ShardChecksMulti := ShardChecksMultiQ Stark.quotientLog

/-- `BatchChecksMultiQ` with the shipped shape check. -/
abbrev BatchChecksMulti := BatchChecksMultiQ Stark.quotientLog

/-- `BatchChecksMultiQ` yields `BatchObligationsQ` for a batch the root verifier accepts,
covering all `1 ≤ maxLogArity ≤ 3` uniformly and remaining parametric in `canonicalScheduleOk`. -/
theorem batchObligations_of_checks_multi {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hc : BatchChecksMultiQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    BatchObligationsQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  refine ⟨hc.firstSize, hc.pinnedSize, hc.residual, fun i p P hp hP' => ?_⟩
  have hci := hc.shards i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact ⟨hci.bufSize, hci.prep, hci.shape, hci.zeta, hci.pinPoint, hci.tensorCap,
    pcs_of_checks_multi hrel hS hok hPrel hci.canonicalSchedule hci.claims hci.run⟩

/-- **The pinned byte-level verifier from the root verifier, with the multi-arity PCS check
reduced.** As `verifyBatchBytesPinned_of_checks`, with `BatchChecksMulti` in place of
`BatchChecks` (parametric in `canonicalScheduleOk = true`, covering `1 ≤ maxLogArity ≤ 3`). -/
theorem verifyBatchBytesPinned_of_checks_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksMulti k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true :=
  verifyBatchBytesPinned_of_obligations hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_checks_multi hacc hk hkey ha hS (hc a S ha hS)

/-- `verifyBatchBytesPinned_of_checks_multi` for `Pinned.verifyBatchBytesPinnedQ qlog`. -/
theorem verifyBatchBytesPinnedQ_of_checks_multi {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksMultiQ qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQ_of_obligations hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_checks_multi hacc hk hkey ha hS (hc a S ha hS)

end WireBridge
