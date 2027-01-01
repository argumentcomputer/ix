import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.TransEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ZkEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHop

/-!
# Anti-Vacuity Witnesses (`OuterCompact64Shape` / `OuterZkCompact64Shape` / 2-Hop Pinned Chains)
# & Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Shipped-Outer Standard-QRO Capstones
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom.AntiVacuityAndPerChip`)

Submodule 7 of `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`:
- Section 5B (`AntiVacuity64`): kernel-checked unconditional anti-vacuity witnesses for all 6
  `(zk, preset)` `OuterCompact64Shape` / `OuterZkCompact64Shape` combinations, capped verifier
  over-cap rejection controls, and 2-hop pinned-prefix → terminal unpinned/ZK VK chains;
- Section 5C (`ShippedOuterQromPerChip`): shipped per-chip fused + stream-eliminated (`IxVM-C`)
  Standard-QRO capstones (`_withCap_fused_stream_fromExport_perChip`) across single-hop transparent,
  single-hop `--stark-zk`, heterogeneous multi-hop, 4-hop, 8-hop, pinned-prefix, and explicit
  `CheckEnv` `no-False` in `VSet.{u}`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMShippedOuterQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.P3.KeyChecked
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom
open Refine.EndToEnd.CompiledIxVMFullQrom
open Refine.EndToEnd.CompressWrapMultiHopE2E hiding ShippedOuterProgram
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

universe u

/-! ## Section 5B: Kernel-Checked Anti-Vacuity Witnesses (`OuterCompact64Shape`,
`OuterZkCompact64Shape`, Capped Verifier Rejection Controls, & `Nonempty ShippedQromHop64`)

Proves unconditionally (zero hypotheses) that concrete decoded wire keys (`Key.toSystem = some sys`
with `sys.maxLogDegree = 27`, and `ZkKey.toSystem = some sys` with `sys.maxLogDegree = 26`) inhabit
`OuterCompact64Shape` and `OuterZkCompact64Shape` across ALL 6 `(zk, preset)` combinations
(`balanced`, `fast`, `ultraZk`/`ultra`), that the runtime-capped verifiers strictly reject proofs
whose active trace `log_degree` exceeds the per-preset cap, and that ANY `ShippedQromHop61_5`
satisfying the capped shape inhabits `ShippedQromHop64` across all 4 constructors
(`Nonempty ShippedQromHop64`). -/

section AntiVacuity64

private def nonvacuousOuterKeyCircuit : KeyCircuit where
  mainWidth := 1
  preprocessedWidth := 1
  preprocessedHeight := 16
  maxConstraintDegree := 1
  lookupGroupSize := 1
  lookupPrefixLen := 1
  graph := { nodes := #[.const (Goldilocks.ofNat 0)], zeros := #[0], lookups := #[] }

private def nonvacuousOuterKeyParams (fri : FriParams) : KeyParams where
  logBlowup := fri.logBlowup
  capHeight := 0
  logFinalPolyLen := fri.logFinalPolyLen
  maxLogArity := fri.maxLogArity
  numQueries := fri.numQueries
  commitPowBits := fri.commitPowBits
  queryPowBits := fri.queryPowBits
  stage1Pinning := false

private def nonvacuousOuterKey (fri : FriParams) : Key where
  vkDigest := vkDigestOf #[nonvacuousOuterKeyCircuit] #[0]
  params := nonvacuousOuterKeyParams fri
  circuits := #[nonvacuousOuterKeyCircuit]
  preprocessedCommit := some #[default]
  preprocessedIndices := #[some 0]

private def nonvacuousOuterZkKey (fri : FriParams) : ZkKey where
  key := { nonvacuousOuterKey fri with
    vkDigest := vkDigestOfZk #[nonvacuousOuterKeyCircuit] #[0] }
  randomizerWidth := 4
  minLogDegree := minZkLogDegree fri.numQueries 3 fri.maxLogArity

private def nonvacuousOuterFixedTrace : FixedTrace Goldilocks :=
  #[Array.replicate 16 #[Goldilocks.ofNat 0]]

private def nonvacuousOuterProfile (zk : Bool) (fri : FriParams) : Profile where
  fri := fri
  bounds := outerBounds
  listSize := 8
  zk := zk
  rejectInactivePreprocessed := true

private def nonvacuousOuterSystem (fri : FriParams) (maxLogDeg : ℕ) : System Goldilocks Digest where
  circuits := #[nonvacuousOuterKeyCircuit.toCircuit]
  preprocessedCommit := some default
  preprocessedIndices := #[some 0]
  fri := fri
  maxLogDegree := maxLogDeg

private theorem nat_log2_two_pow_av (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => rw [Nat.log2_def]; simp
  | succ k ih =>
    rw [Nat.log2_def]
    have hge : 2 ^ (k + 1) ≥ 2 := by
      have := Nat.one_le_two_pow (n := k)
      rw [Nat.pow_succ]; omega
    simp only [hge, ↓reduceIte]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]

private theorem nat_log2_16_av : Nat.log2 16 = 4 :=
  nat_log2_two_pow_av 4

private theorem nonvacuousOuterKeyCircuit_wireOk :
    nonvacuousOuterKeyCircuit.wireOk = true := by
  simp [KeyCircuit.wireOk, nonvacuousOuterKeyCircuit, Cryptix.CertiFRI.P3.Wire.nodeWireOk]

private theorem nonvacuousOuterKey_wireOk (fri : FriParams)
    (h1 : fri.logBlowup < 65536) (h2 : fri.logFinalPolyLen < 65536)
    (h3 : fri.maxLogArity < 65536) (h4 : fri.numQueries < 65536)
    (h5 : fri.commitPowBits < 65536) (h6 : fri.queryPowBits < 65536) :
    (nonvacuousOuterKey fri).wireOk = true := by
  simp [Key.wireOk, KeyParams.wireOk, nonvacuousOuterKey, nonvacuousOuterKeyParams,
    nonvacuousOuterKeyCircuit_wireOk, h1, h2, h3, h4, h5, h6]

private theorem nonvacuousOuterZkKey_wireOk (fri : FriParams)
    (h1 : fri.logBlowup < 65536) (h2 : fri.logFinalPolyLen < 65536)
    (h3 : fri.maxLogArity < 65536) (h4 : fri.numQueries < 65536)
    (h5 : fri.commitPowBits < 65536) (h6 : fri.queryPowBits < 65536) :
    (nonvacuousOuterZkKey fri).key.wireOk = true := by
  simp [Key.wireOk, KeyParams.wireOk, nonvacuousOuterZkKey, nonvacuousOuterKey,
    nonvacuousOuterKeyParams, nonvacuousOuterKeyCircuit_wireOk, h1, h2, h3, h4, h5, h6]

private theorem nonvacuousOuterKey_toSystem (fri : FriParams) :
    (nonvacuousOuterKey fri).toSystem =
      some (nonvacuousOuterSystem fri (31 - fri.logBlowup)) := by
  simp [Key.toSystem, Key.buildSystem, KeyParams.toFriParams, nonvacuousOuterKey,
    nonvacuousOuterKeyParams, nonvacuousOuterSystem, Cryptix.CertiFRI.P3.Wire.unpinnedMaxLogLdeHeight]

private theorem nonvacuousOuterZkKey_toSystem (fri : FriParams) :
    (nonvacuousOuterZkKey fri).toSystem =
      some (nonvacuousOuterSystem fri (30 - fri.logBlowup)) := by
  simp [ZkKey.toSystem, Key.buildSystem, KeyParams.toFriParams, nonvacuousOuterZkKey,
    nonvacuousOuterKey, nonvacuousOuterKeyParams, nonvacuousOuterSystem,
    Cryptix.CertiFRI.P3.Wire.twoAdicity]

private theorem nonvacuousOuterKeyCircuit_validate :
    KeyCircuit.validate 4 nonvacuousOuterKeyCircuit = some 0 := by
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hqf : ∀ k, nonvacuousOuterKeyCircuit.graph.quotientFitsAt 1 1 k = true := by
    intro k
    simp [nonvacuousOuterKeyCircuit, Graph.quotientFitsAt, Admissible.sweepDeg,
      Admissible.nodeDeg, lookupGroups, Model.lookupGroupFits]
    have := Nat.two_pow_pos k; omega
  unfold KeyCircuit.validate
  simp [nonvacuousOuterKeyCircuit, Cryptix.CertiFRI.P3.Wire.recomputeDegrees?, KeyCircuit.nodeBoundsOk,
    KeyCircuit.contextsOk, KeyCircuit.lookupDegree, KeyCircuit.quotientDegree,
    Graph.quotientFits, Cryptix.CertiFRI.P3.Wire.maxLookupGroup, Cryptix.CertiFRI.P3.Wire.twoAdicity, hnp1]
  intro k _
  simpa [nonvacuousOuterKeyCircuit] using hqf k

private theorem nonvacuousOuterKey_trailerOk (fri : FriParams) (hlb : fri.logBlowup = 4) :
    (nonvacuousOuterKey fri).trailerOk = true := by
  unfold Key.trailerOk
  simp [nonvacuousOuterKey, nonvacuousOuterKeyParams, nonvacuousOuterKeyCircuit, hlb, nat_log2_16_av]

private theorem nonvacuousOuterZkKey_trailerOk (fri : FriParams) (hlb : fri.logBlowup = 4) :
    (nonvacuousOuterZkKey fri).trailerOk = true := by
  unfold ZkKey.trailerOk Key.trailerOk
  simp [nonvacuousOuterZkKey, nonvacuousOuterKey, nonvacuousOuterKeyParams,
    nonvacuousOuterKeyCircuit, hlb, nat_log2_16_av]

private theorem nonvacuousOuterFixedTrace_ok (fri : FriParams) (m : ℕ) (hlb : fri.logBlowup = 4) :
    fixedTraceOk (nonvacuousOuterSystem fri m) nonvacuousOuterFixedTrace = true := by
  unfold fixedTraceOk
  simp [nonvacuousOuterSystem, nonvacuousOuterFixedTrace, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, hlb, nat_log2_16_av]
  refine ⟨by decide, fun i _ => ?_⟩
  simp [Cryptix.CertiFRI.Exec.Stark.fixedRows]

private theorem nonvacuousOuterFixedTrace_okZk (fri : FriParams) (m : ℕ) (hlb : fri.logBlowup = 4) :
    fixedTraceOkZk (nonvacuousOuterSystem fri m) nonvacuousOuterFixedTrace = true := by
  unfold fixedTraceOkZk Cryptix.CertiFRI.Exec.Stark.fixedTraceOk System.zkFixedView
  simp [nonvacuousOuterSystem, nonvacuousOuterFixedTrace, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, Cryptix.CertiFRI.Exec.Stark.fixedRows, hlb, nat_log2_16_av]
  refine ⟨by decide, ?_⟩
  change (Array.replicate 16 #[Goldilocks.ofNat 0]).all (fun a => a.size == 1) = true
  rw [Array.all_eq_true]
  intro i hi
  simp

private theorem minZkLogDegree_le_12_av {q a : ℕ} (hq : q ≤ 200) (ha : a ≤ 3) :
    minZkLogDegree q 3 a ≤ 12 := by
  unfold minZkLogDegree
  have hle : q * 2 ^ max a 1 + 2 * 3 ≤ 2 ^ 12 := by
    have : 2 ^ max a 1 ≤ 8 := by
      have : max a 1 ≤ 3 := by omega
      calc 2 ^ max a 1 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) this
        _ = 8 := by norm_num
    nlinarith
  have hnp : (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo ≤ 2 ^ 12 :=
    Nat.nextPowerOfTwo_le hle ⟨12, rfl⟩
  have hlt : (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo < 2 ^ 13 := by omega
  have hne : (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo ≠ 0 := by
    have := Nat.le_nextPowerOfTwo (q * 2 ^ max a 1 + 2 * 3)
    omega
  have hlog : Nat.log2 (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo < 13 :=
    (Nat.log2_lt hne).mpr hlt
  omega

private theorem nonvacuousOuterZkKey_paramsOk (fri : FriParams)
    (hlb : fri.logBlowup = 4) (hq : fri.numQueries ≤ 200) (ha : fri.maxLogArity ≤ 3) :
    (nonvacuousOuterZkKey fri).paramsOk = true := by
  have hmin : minZkLogDegree fri.numQueries 3 fri.maxLogArity ≤ 12 :=
    minZkLogDegree_le_12_av hq ha
  unfold ZkKey.paramsOk
  simp only [nonvacuousOuterZkKey, nonvacuousOuterKey, nonvacuousOuterKeyParams,
    Cryptix.CertiFRI.P3.Wire.twoAdicity, hlb, Bool.not_false, Bool.true_and, beq_self_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide, by omega⟩

private theorem nonvacuousOuterKey_check_aux (fri : FriParams)
    (hlb : fri.logBlowup = 4) (hok : (nonvacuousOuterKeyParams fri).ok = true) :
    (nonvacuousOuterKey fri).check = true := by
  unfold Key.check
  have hmap : (nonvacuousOuterKey fri).circuits.mapM
      (KeyCircuit.validate (nonvacuousOuterKey fri).params.logBlowup) = some #[0] := by
    simp [nonvacuousOuterKey, nonvacuousOuterKeyParams, hlb, nonvacuousOuterKeyCircuit_validate]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨hok, ?_, nonvacuousOuterKey_trailerOk fri hlb⟩
  change (vkDigestOf #[nonvacuousOuterKeyCircuit] #[0] ==
    vkDigestOf #[nonvacuousOuterKeyCircuit] #[0]) = true
  exact beq_self_eq_true _

private theorem nonvacuousOuterZkKey_check_aux (fri : FriParams)
    (hlb : fri.logBlowup = 4) (hq : fri.numQueries ≤ 200) (ha : fri.maxLogArity ≤ 3)
    (hok : (nonvacuousOuterKeyParams fri).ok = true) :
    (nonvacuousOuterZkKey fri).check = true := by
  unfold ZkKey.check
  have hmap : (nonvacuousOuterZkKey fri).key.circuits.mapM
      (KeyCircuit.validate (nonvacuousOuterZkKey fri).key.params.logBlowup) = some #[0] := by
    simp [nonvacuousOuterZkKey, nonvacuousOuterKey, nonvacuousOuterKeyParams, hlb,
      nonvacuousOuterKeyCircuit_validate]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨⟨nonvacuousOuterZkKey_paramsOk fri hlb hq ha, hok⟩, ?_,
    nonvacuousOuterZkKey_trailerOk fri hlb⟩
  change (vkDigestOfZk #[nonvacuousOuterKeyCircuit] #[0] ==
    vkDigestOfZk #[nonvacuousOuterKeyCircuit] #[0]) = true
  exact beq_self_eq_true _

private theorem nonvacuous_boundsLE (fri : FriParams) (cap : ℕ) (hcap : cap ≤ 64) :
    BoundsLE (systemWithMaxLogDegree (nonvacuousOuterSystem fri 27) cap)
      outerBounds.toBounds 64 := by
  refine ⟨?_, hcap, ?_, ?_, ?_, ?_⟩ <;>
    simp [systemWithMaxLogDegree, nonvacuousOuterSystem, outerBounds, BatchBounds.toBounds]

private theorem nonvacuous_boundsLE_zk (fri : FriParams) (cap : ℕ) (hcap : cap ≤ 64) :
    BoundsLE (systemWithMaxLogDegree (nonvacuousOuterSystem fri 26) cap)
      outerBounds.toBounds 64 := by
  refine ⟨?_, hcap, ?_, ?_, ?_, ?_⟩ <;>
    simp [systemWithMaxLogDegree, nonvacuousOuterSystem, outerBounds, BatchBounds.toBounds]

private theorem nonvacuousOuterSystem_admissible (fri : FriParams) (m cap : ℕ) (hcap4 : 4 ≤ cap) :
    (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap).admissible = true := by
  unfold System.admissible Admissible.fixedOk Admissible.heightOk Admissible.lookupsPlainOk
  simp [systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, Admissible.circuitLookupsPlainOk, nat_log2_16_av, hcap4]

private theorem nonvacuousOuterSystem_constraintsPlainOk (fri : FriParams) (m : ℕ) :
    Admissible.constraintsPlainOk (nonvacuousOuterSystem fri m) = true := by
  unfold Admissible.constraintsPlainOk
  simp [nonvacuousOuterSystem, nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit,
    Admissible.circuitZerosPlainOk, Admissible.plainPrefixLen]
  unfold Admissible.plainPrefixLen.go
  simp [Admissible.nodeIsPlain]
  unfold Admissible.plainPrefixLen.go
  simp

private theorem foldr_max_le_of_forall_av {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => exact Nat.zero_le M
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem nonvacuousOuterSystem_itemBound (fri : FriParams) (m cap : ℕ) :
    itemBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap)
      outerBounds.toBounds = 4 := by
  simp [itemBound, systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, outerBounds, BatchBounds.toBounds]

private theorem nonvacuousOuterSystem_lenBound (fri : FriParams) (m cap : ℕ) :
    lenBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap)
      outerBounds.toBounds = 64 := by
  simp [lenBound, systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, outerBounds, BatchBounds.toBounds]

private theorem nonvacuousOuterSystem_constraintBound (fri : FriParams) (m cap : ℕ) :
    constraintBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) 3 = 4 := by
  simp [constraintBound, systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, lookupGroups]

private theorem nonvacuousOuterSystem_zetaBound_le (fri : FriParams) (m cap : ℕ) :
    zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ (cap + 2) := by
  unfold zetaBound
  simp only [systemWithMaxLogDegree, nonvacuousOuterSystem, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, Nat.max_zero]
  refine foldr_max_le_of_forall_av fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  have hkle : k ≤ cap := by
    have := List.mem_range.mp hk
    omega
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hmax : ∀ d1 d2, Model.maxNodeDeg d1 d2 #[Node.const (Goldilocks.ofNat 0)] = 0 := by
    intro d1 d2
    unfold Model.maxNodeDeg Model.sweepDeg
    rw [← Array.foldl_toList]
    simp [Model.nodeDeg]
  simp [Circuit.zetaDegree, nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit,
    Circuit.quotientDegree, hmax, hnp1]
  have hpow : 2 ^ k ≤ 2 ^ cap := Nat.pow_le_pow_right (by omega) hkle
  have : 2 ^ (cap + 2) = 4 * 2 ^ cap := by ring
  omega

private theorem nonvacuousOuterSystem_zetaBoundZkMasked_le (fri : FriParams) (m cap : ℕ) :
    zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ (cap + 3) := by
  unfold zetaBoundZkMasked System.hidingView
  simp only [systemWithMaxLogDegree, nonvacuousOuterSystem, Array.toList_map, List.map_cons,
    List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
  refine foldr_max_le_of_forall_av fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  have hkle : k ≤ cap := by
    have := List.mem_range.mp hk
    omega
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hnp2 : (2 : ℕ).nextPowerOfTwo = 2 := Nat.nextPowerOfTwo_eq_self ⟨1, rfl⟩
  have hmax : ∀ d1 d2, Model.maxNodeDeg d1 d2 #[Node.const (Goldilocks.ofNat 0)] = 0 := by
    intro d1 d2
    unfold Model.maxNodeDeg Model.sweepDeg
    rw [← Array.foldl_toList]
    simp [Model.nodeDeg]
  simp [zetaDegreeMasked, Circuit.hidingView, nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit,
    Circuit.quotientDegree, Circuit.zkQuotientDegree, Circuit.zkSlices, hmax, hnp1, hnp2]
  have hpow : 2 ^ k ≤ 2 ^ cap := Nat.pow_le_pow_right (by omega) hkle
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have : 2 ^ (cap + 3) = 8 * 2 ^ cap := by ring
  omega

private theorem nonvacuousOuterSystem_cosetBound (fri : FriParams) (m cap : ℕ)
    (hlb : fri.logBlowup = 4) :
    cosetBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) = 8 * 2 ^ (cap + 4) := by
  simp [cosetBound, systemWithMaxLogDegree, nonvacuousOuterSystem, hlb]

private theorem nonvacuousOuterSystem_cosetBoundZk (fri : FriParams) (m cap : ℕ)
    (hlb : fri.logBlowup = 4) :
    cosetBoundZk (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) =
      16 * 2 ^ (cap + 5) := by
  simp [cosetBoundZk, systemWithMaxLogDegree, nonvacuousOuterSystem, hlb]

private theorem nonvacuousOuterSystem_numBounds (fri : FriParams) (m cap L : ℕ)
    (hlb : fri.logBlowup = 4) (hcap24 : cap ≤ 24) (hL18 : L ≤ 18) :
    let s := systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap
    let B := outerBounds.toBounds
    64 < Goldilocks.order ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B * lenBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (constraintBound s 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * zetaBound s + cosetBound s) ≤ 3 * Goldilocks.order ^ 3 := by
  dsimp only
  rw [nonvacuousOuterSystem_itemBound, nonvacuousOuterSystem_lenBound,
    nonvacuousOuterSystem_constraintBound, nonvacuousOuterSystem_cosetBound fri m cap hlb]
  have hz : zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ 26 :=
    (nonvacuousOuterSystem_zetaBound_le fri m cap).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : 2 ^ (cap + 4) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  rw [hord]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have h1 : L * (2 * 4) ≤ 18 * 8 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4)) ≤ 4 * 2 ^ 133 * (18 * 8) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (2 * 4 * 64) ≤ 18 * 512 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4 * 64)) ≤ 4 * 2 ^ 133 * (18 * 512) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (4 - 1) ≤ 18 * 3 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (4 - 1)) ≤ 4 * 2 ^ 133 * (18 * 3) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
        8 * 2 ^ (cap + 4) ≤ 18 * 2 ^ 26 + 8 * 2 ^ 28 := by nlinarith
    have h2 : 4 * 2 ^ 133 *
        (L * zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
          8 * 2 ^ (cap + 4)) ≤
        4 * 2 ^ 133 * (18 * 2 ^ 26 + 8 * 2 ^ 28) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)

private theorem nonvacuousOuterSystem_numBoundsZk (fri : FriParams) (m cap L : ℕ)
    (hlb : fri.logBlowup = 4) (hcap24 : cap ≤ 24) (hL18 : L ≤ 18) :
    let s := systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap
    let B := outerBounds.toBounds
    64 < Goldilocks.order ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B * lenBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (constraintBound s 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * zetaBoundZkMasked s + cosetBoundZk s) ≤ 3 * Goldilocks.order ^ 3 := by
  dsimp only
  rw [nonvacuousOuterSystem_itemBound, nonvacuousOuterSystem_lenBound,
    nonvacuousOuterSystem_constraintBound, nonvacuousOuterSystem_cosetBoundZk fri m cap hlb]
  have hz : zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ 27 :=
    (nonvacuousOuterSystem_zetaBoundZkMasked_le fri m cap).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : 2 ^ (cap + 5) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  rw [hord]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have h1 : L * (2 * 4) ≤ 18 * 8 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4)) ≤ 4 * 2 ^ 133 * (18 * 8) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (2 * 4 * 64) ≤ 18 * 512 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4 * 64)) ≤ 4 * 2 ^ 133 * (18 * 512) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (4 - 1) ≤ 18 * 3 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (4 - 1)) ≤ 4 * 2 ^ 133 * (18 * 3) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
        16 * 2 ^ (cap + 5) ≤ 18 * 2 ^ 27 + 16 * 2 ^ 29 := by nlinarith
    have h2 : 4 * 2 ^ 133 *
        (L * zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
          16 * 2 ^ (cap + 5)) ≤
        4 * 2 ^ 133 * (18 * 2 ^ 27 + 16 * 2 ^ 29) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)

/-- **Unconditional anti-vacuity witness (transparent `balanced`, `sys.maxLogDegree = 27`, cap `22`):**
constructs a concrete wire key `k : Key` satisfying BOTH `k.toSystem = some sys` (`maxLogDegree = 27`)
AND `OuterCompact64Shape sys P` (plus `wireOk`, `check`, `preprocessedCommit`, `fixedTraceOk`,
`rejectInactivePreprocessed = true`, and `outerCompact64Cap false sys.fri = 22`). -/
theorem nonvacuous_outerCompact64Shape_balanced_of_toSystem :
    ∃ (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBBalanced ∧
      P.rejectInactivePreprocessed = true ∧
      k.wireOk = true ∧ k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 27 ∧ outerCompact64Cap false sys.fri = 22 ∧
      k.preprocessedCommit = some #[d₀] ∧ fixedTraceOk sys T = true ∧
      OuterCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile false FriParams.compact400KBBalanced,
    nonvacuousOuterKey FriParams.compact400KBBalanced,
    nonvacuousOuterSystem FriParams.compact400KBBalanced 27,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousOuterKey_check_aux FriParams.compact400KBBalanced rfl (by decide),
    nonvacuousOuterKey_toSystem FriParams.compact400KBBalanced,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_ok FriParams.compact400KBBalanced 27 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBounds FriParams.compact400KBBalanced 27 22 12 rfl (by omega) (by omega)
  exact OuterCompact64Shape.balanced rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBBalanced 27 22 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBBalanced 27) rfl
    (nonvacuous_boundsLE FriParams.compact400KBBalanced 22 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (transparent `fast`, `sys.maxLogDegree = 27`, cap `24`).** -/
theorem nonvacuous_outerCompact64Shape_fast_of_toSystem :
    ∃ (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBFast ∧
      P.rejectInactivePreprocessed = true ∧
      k.wireOk = true ∧ k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 27 ∧ outerCompact64Cap false sys.fri = 24 ∧
      k.preprocessedCommit = some #[d₀] ∧ fixedTraceOk sys T = true ∧
      OuterCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile false FriParams.compact400KBFast,
    nonvacuousOuterKey FriParams.compact400KBFast,
    nonvacuousOuterSystem FriParams.compact400KBFast 27,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterKey_wireOk FriParams.compact400KBFast
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousOuterKey_check_aux FriParams.compact400KBFast rfl (by decide),
    nonvacuousOuterKey_toSystem FriParams.compact400KBFast,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_ok FriParams.compact400KBFast 27 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBounds FriParams.compact400KBFast 27 24 9 rfl (by omega) (by omega)
  exact OuterCompact64Shape.fast rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBFast 27 24 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBFast 27) rfl
    (nonvacuous_boundsLE FriParams.compact400KBFast 24 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (transparent `ultraZk`, `sys.maxLogDegree = 27`, cap `19`).** -/
theorem nonvacuous_outerCompact64Shape_ultraZk_of_toSystem :
    ∃ (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.ultraCompact400KBZk ∧
      P.rejectInactivePreprocessed = true ∧
      k.wireOk = true ∧ k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 27 ∧ outerCompact64Cap false sys.fri = 19 ∧
      k.preprocessedCommit = some #[d₀] ∧ fixedTraceOk sys T = true ∧
      OuterCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile false FriParams.ultraCompact400KBZk,
    nonvacuousOuterKey FriParams.ultraCompact400KBZk,
    nonvacuousOuterSystem FriParams.ultraCompact400KBZk 27,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterKey_wireOk FriParams.ultraCompact400KBZk
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousOuterKey_check_aux FriParams.ultraCompact400KBZk rfl (by decide),
    nonvacuousOuterKey_toSystem FriParams.ultraCompact400KBZk,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_ok FriParams.ultraCompact400KBZk 27 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBounds FriParams.ultraCompact400KBZk 27 19 18 rfl (by omega) (by omega)
  exact OuterCompact64Shape.ultraZk rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.ultraCompact400KBZk 27 19 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.ultraCompact400KBZk 27) rfl
    (nonvacuous_boundsLE FriParams.ultraCompact400KBZk 19 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (hiding `--stark-zk` `balanced`, `sys.maxLogDegree = 26`,
cap `21`):** constructs a concrete wire key `k : ZkKey` satisfying BOTH `k.toSystem = some sys`
(`maxLogDegree = 26`) AND `OuterZkCompact64Shape sys P`. -/
theorem nonvacuous_outerZkCompact64Shape_balanced_of_toSystem :
    ∃ (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBBalanced ∧
      P.rejectInactivePreprocessed = true ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 26 ∧ outerCompact64Cap true sys.fri = 21 ∧
      k.key.preprocessedCommit = some #[d₀] ∧ fixedTraceOkZk sys T = true ∧
      OuterZkCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile true FriParams.compact400KBBalanced,
    nonvacuousOuterZkKey FriParams.compact400KBBalanced,
    nonvacuousOuterSystem FriParams.compact400KBBalanced 26,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterZkKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide,
    Nat.lt_of_le_of_lt (minZkLogDegree_le_12_av (by decide) (by decide)) (by decide),
    nonvacuousOuterZkKey_check_aux FriParams.compact400KBBalanced rfl (by decide) (by decide)
      (by decide),
    nonvacuousOuterZkKey_toSystem FriParams.compact400KBBalanced,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_okZk FriParams.compact400KBBalanced 26 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBoundsZk FriParams.compact400KBBalanced 26 21 12 rfl (by omega) (by omega)
  exact OuterZkCompact64Shape.balanced rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBBalanced 26 21 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBBalanced 26)
    (nonvacuous_boundsLE_zk FriParams.compact400KBBalanced 21 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (hiding `--stark-zk` `fast`, `sys.maxLogDegree = 26`,
cap `23`).** -/
theorem nonvacuous_outerZkCompact64Shape_fast_of_toSystem :
    ∃ (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBFast ∧
      P.rejectInactivePreprocessed = true ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 26 ∧ outerCompact64Cap true sys.fri = 23 ∧
      k.key.preprocessedCommit = some #[d₀] ∧ fixedTraceOkZk sys T = true ∧
      OuterZkCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile true FriParams.compact400KBFast,
    nonvacuousOuterZkKey FriParams.compact400KBFast,
    nonvacuousOuterSystem FriParams.compact400KBFast 26,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterZkKey_wireOk FriParams.compact400KBFast
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide,
    Nat.lt_of_le_of_lt (minZkLogDegree_le_12_av (by decide) (by decide)) (by decide),
    nonvacuousOuterZkKey_check_aux FriParams.compact400KBFast rfl (by decide) (by decide)
      (by decide),
    nonvacuousOuterZkKey_toSystem FriParams.compact400KBFast,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_okZk FriParams.compact400KBFast 26 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBoundsZk FriParams.compact400KBFast 26 23 9 rfl (by omega) (by omega)
  exact OuterZkCompact64Shape.fast rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBFast 26 23 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBFast 26)
    (nonvacuous_boundsLE_zk FriParams.compact400KBFast 23 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (hiding `--stark-zk` `ultra`, `sys.maxLogDegree = 26`,
cap `18`).** -/
theorem nonvacuous_outerZkCompact64Shape_ultra_of_toSystem :
    ∃ (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.ultraCompact400KBZk ∧
      P.rejectInactivePreprocessed = true ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 26 ∧ outerCompact64Cap true sys.fri = 18 ∧
      k.key.preprocessedCommit = some #[d₀] ∧ fixedTraceOkZk sys T = true ∧
      OuterZkCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile true FriParams.ultraCompact400KBZk,
    nonvacuousOuterZkKey FriParams.ultraCompact400KBZk,
    nonvacuousOuterSystem FriParams.ultraCompact400KBZk 26,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterZkKey_wireOk FriParams.ultraCompact400KBZk
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide,
    Nat.lt_of_le_of_lt (minZkLogDegree_le_12_av (by decide) (by decide)) (by decide),
    nonvacuousOuterZkKey_check_aux FriParams.ultraCompact400KBZk rfl (by decide) (by decide)
      (by decide),
    nonvacuousOuterZkKey_toSystem FriParams.ultraCompact400KBZk,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_okZk FriParams.ultraCompact400KBZk 26 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBoundsZk FriParams.ultraCompact400KBZk 26 18 18 rfl (by omega) (by omega)
  exact OuterZkCompact64Shape.ultra rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.ultraCompact400KBZk 26 18 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.ultraCompact400KBZk 26)
    (nonvacuous_boundsLE_zk FriParams.ultraCompact400KBZk 18 (by decide)) hNp hB hG hC hZ

/-- **Runtime-cap negative control (transparent):** `verifyCompactSingleSpongeAcceptsWithCap`
rejects fail-closed any proof whose decoded `logDegrees` contains an entry `> cap`. -/
theorem verifyCompactSingleSpongeAcceptsWithCap_rejects_over_cap {fslots slots width : ℕ}
    {cap : ℕ} {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {k : Key} {p : Wire.ShardProof} {d : ℕ}
    (hdec : decodeKey vkBytes = some k)
    (hp : decodeCompactV6 k.compactShape compactBytes = some p)
    (hd : d ∈ p.logDegrees) (hgt : cap < d) :
    verifyCompactSingleSpongeAcceptsWithCap cap P s₀ f vkBytes claimsBytes compactBytes = false := by
  unfold verifyCompactSingleSpongeAcceptsWithCap
  rw [hdec]
  dsimp only
  rw [hp]
  dsimp only
  have hfalse : p.logDegrees.all (fun x => decide (x ≤ cap)) = false := by
    cases hall : p.logDegrees.all (fun x => decide (x ≤ cap)) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
      have hle := of_decide_eq_true (Array.all_eq_true.mp hall i hi)
      omega
  simp [hfalse]

/-- **Runtime-cap negative control (hiding `--stark-zk`):** `verifyCompactZkSpongeAcceptsWithCap`
rejects fail-closed any proof whose decoded `logDegrees` contains an entry `> cap`. -/
theorem verifyCompactZkSpongeAcceptsWithCap_rejects_over_cap {fslots slots width : ℕ}
    {cap : ℕ} {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {k : ZkKey} {p : ZkShardProof} {d : ℕ}
    (hdec : decodeZkKey vkBytes = some k)
    (hp : decodeCompactV6Zk k.compactShape compactBytes = some p)
    (hd : d ∈ p.logDegrees) (hgt : cap < d) :
    verifyCompactZkSpongeAcceptsWithCap cap P s₀ f vkBytes claimsBytes compactBytes = false := by
  unfold verifyCompactZkSpongeAcceptsWithCap
  rw [hdec]
  dsimp only
  rw [hp]
  dsimp only
  have hfalse : p.logDegrees.all (fun x => decide (x ≤ cap)) = false := by
    cases hall : p.logDegrees.all (fun x => decide (x ≤ cap)) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
      have hle := of_decide_eq_true (Array.all_eq_true.mp hall i hi)
      omega
  simp [hfalse]

/-- **All-6-constructor `Nonempty ShippedQromHop64` lift from `ShippedQromHop61_5` (Finding 18B):**
any valid `61.5b` shipped outer hop (pinned intermediate Option C / Option B strict, transparent
terminal Option C / Option B strict, or hiding terminal Option C / Option B strict) whose system
satisfies its `64.0b` shape predicate directly inhabits `ShippedQromHop64`. -/
theorem nonempty_shippedQromHop64_of_61_5 (h : ShippedQromHop61_5)
    (hshape :
      match h with
      | .transparentSingle _ _ _ P _ _ _ _ sys ..
      | .transparentMixedStrict _ _ _ P _ _ _ _ _ sys .. => OuterCompact64Shape sys P
      | .zkSingle _ _ _ P _ _ _ sys ..
      | .zkMixedStrict _ _ _ P _ _ _ _ sys .. => OuterZkCompact64Shape sys P
      | .pinnedSingle _ _ _ P _ _ _ _ sys .. => Ep1V6Tiling2SingleShape sys P.bounds
      | .pinnedMixedStrict _ _ _ P _ _ _ _ _ sys .. => Ep1V6Tiling2MixedShape sys P.bounds) :
    Nonempty ShippedQromHop64 := by
  cases h with
  | transparentSingle op prep hm P pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, -⟩ := keyChecksOneShardImported_spec hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hks] at hks'; cases hks'
    exact ⟨ShippedQromHop64.transparentSingle op prep hm P k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hshape LO hsrc sel hfind hres hret⟩
  | transparentMixedStrict op prep hm P hrej pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, -⟩ := keyChecksOneShardImported_spec hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hks] at hks'; cases hks'
    exact ⟨ShippedQromHop64.transparentMixedStrict op prep hm P hrej k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hshape LO hsrc sel hfind hres hret⟩
  | zkSingle op prep hm P pre vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', H⟩ := Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
    have hd' := H.hdec; rw [hdec] at hd'; cases hd'
    have hs' := H.hks; rw [hks] at hs'; cases hs'
    exact ⟨ShippedQromHop64.zkSingle op prep hm P k sys T
      (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) H.hw H.hrw H.hml H.hck hks H.hroot H.hT hshape
      LO hsrc sel hfind hres hret⟩
  | zkMixedStrict op prep hm P hrej pre vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', H⟩ := Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
    have hd' := H.hdec; rw [hdec] at hd'; cases hd'
    have hs' := H.hks; rw [hks] at hs'; cases hs'
    exact ⟨ShippedQromHop64.zkMixedStrict op prep hm P hrej k sys T
      (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) H.hw H.hrw H.hml H.hck hks H.hroot H.hT hshape
      LO hsrc sel hfind hres hret⟩
  | pinnedSingle op prep hm P pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨hw, hck, hT, hroot, -, -, -, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact ⟨ShippedQromHop64.pinnedSingle op prep hm P k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hplain hshape LO hsrc sel hfind hres hret⟩
  | pinnedMixedStrict op prep hm P hrej pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨hw, hck, hT, hroot, -, -, -, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact ⟨ShippedQromHop64.pinnedMixedStrict op prep hm P hrej k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hplain hshape LO hsrc sel hfind hres hret⟩

private theorem nonvacuousPinnedSystem_ep1V6Tiling2SingleShape (c : Option Digest) :
    Ep1V6Tiling2SingleShape (nonvacuousPinnedSystem FriParams.compact400KBBalanced c)
      (nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8).bounds := by
  have hz := nonvacuousPinnedSystem_zetaBound_le FriParams.compact400KBBalanced rfl c
  exact {
    hfri := rfl
    hadm := nonvacuousPinnedSystem_admissible FriParams.compact400KBBalanced rfl c
    hmainOk := nonvacuousPinnedSystem_mainWidthOk FriParams.compact400KBBalanced c
    hpreH := fun ci => by
      rcases ci with _ | ci
      · simp [nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit, KeyCircuit.toCircuit, nat_log2_16_av]
      · simp [nonvacuousPinnedSystem, Array.getD]; decide
    hcircs := by simp [nonvacuousPinnedSystem]
    hmaxWidth := by
      have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
      simp [maxWidthBound, nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit,
        KeyCircuit.toCircuit, KeyCircuit.stage2Width, KeyCircuit.lookupGroups,
        Circuit.quotientDegree, hnp1]
    hconstraint := by
      simp [constraintBound, nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit,
        KeyCircuit.toCircuit, lookupGroups]
    hzeta := by
      have hz' : zetaBound (nonvacuousPinnedSystem FriParams.compact400KBBalanced c) ≤ 2 ^ 30 := hz
      exact hz'.trans (by norm_num)
    hcoset := by
      simp [cosetBound, nonvacuousPinnedSystem, FriParams.compact400KBBalanced]
    hrows := by
      simp [nonvacuousPinnedOuterProfile, outerBounds, BatchBounds.toBounds]
    hrowItem := by
      simp [rowItemBound, nonvacuousPinnedOuterProfile, outerBounds, BatchBounds.toBounds]
    hlen := by
      simp [lenBound, nonvacuousPinnedSystem, nonvacuousPinnedOuterProfile,
        outerBounds, BatchBounds.toBounds, nonvacuousCompactKeyCircuit, KeyCircuit.toCircuit]
    hNp := by
      simp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, nonvacuousPinnedSystem,
        nonvacuousPinnedOuterProfile, outerBounds, FriParams.compact400KBBalanced]
      decide
  }

private theorem nonvacuousPinnedSystem_ep1V6Tiling2MixedShape (c : Option Digest) :
    Ep1V6Tiling2MixedShape (nonvacuousPinnedSystem FriParams.compact400KBBalanced c)
      (nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8).bounds := by
  have h := nonvacuousPinnedSystem_ep1V6Tiling2SingleShape c
  exact {
    hfri := h.hfri
    hadm := h.hadm
    hmainOk := h.hmainOk
    hpreH := h.hpreH
    hcircs := h.hcircs.trans (by norm_num)
    hmaxWidth := h.hmaxWidth
    hconstraint := h.hconstraint
    hzeta := h.hzeta
    hcoset := h.hcoset.trans (by norm_num)
    hrows := h.hrows
    hrowItem := h.hrowItem
    hlen := h.hlen
    hNp := h.hNp
  }

private theorem keyChecksOneShardImported_of_parts
    (P : Profile) (pre : Preset) (kb : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (d : Digest)
    (hdec : decodeKey kb = some k)
    (hsys : k.toSystem = some sys)
    (hwire : k.wireOk = true)
    (hchk : k.check = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[d])
    (hfr : FixedKeygen.fixedRoot sys T = d)
    (hfri : pre.friOk P = true)
    (hsh : P.bounds.shards = 1)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pre.listBound P.bounds sys = true)
    (hplain : Admissible.constraintsPlainOk sys = true)
    (hzk : P.zk = false)
    (hpin : P.stage1Pinning = false)
    (hfriEq : sys.fri = P.fri) :
    P.keyChecksOneShardImported pre kb T false true = true := by
  unfold Profile.keyChecksOneShardImported
  rw [hdec]; dsimp only
  rw [hsys]; dsimp only
  have hos : KeyChecks.oneShardSysOk P pre sys false true = true := by
    unfold KeyChecks.oneShardSysOk
    simp [hfri, hsh, hadm, hnum, hplain]
  have hgt : KeyChecks.oneShardGateOk P sys = true := by
    unfold KeyChecks.oneShardGateOk
    simp [hzk, hpin, hfriEq]
  simp only [hwire, hchk, hT, hfr, hroot, hos, hgt, decide_true, Bool.and_self]

private theorem nonvacuousOuterKeyWith_keyChecksOneShard_balanced
    (d1 : Digest)
    (hd1 : FixedKeygen.fixedRoot (nonvacuousOuterSystem FriParams.compact400KBBalanced 27)
      nonvacuousOuterFixedTrace = d1) :
    let k1 : Key :=
      { nonvacuousOuterKey FriParams.compact400KBBalanced with
        preprocessedCommit := some #[d1] }
    let sys1 : System Goldilocks Digest :=
      { nonvacuousOuterSystem FriParams.compact400KBBalanced 27 with preprocessedCommit := some d1 }
    let kb1 := encodeKey k1
    let P1 := nonvacuousOuterProfile false FriParams.compact400KBBalanced
    decodeKey kb1 = some k1 ∧
    k1.toSystem = some sys1 ∧
    k1.toPinnedSystem = none ∧
    P1.keyChecksOneShardImported .balanced kb1 nonvacuousOuterFixedTrace false true = true := by
  intro k1 sys1 kb1 P1
  have hwire1 : k1.wireOk = true := by
    have hEq : ∀ (k : Key) (d : Digest),
        ({ k with preprocessedCommit := some #[d] } : Key).wireOk =
          ({ k with preprocessedCommit := some #[default] } : Key).wireOk := fun _ _ => by
      unfold Key.wireOk; rfl
    rw [show k1.wireOk = (nonvacuousOuterKey FriParams.compact400KBBalanced).wireOk from
      hEq (nonvacuousOuterKey FriParams.compact400KBBalanced) d1]
    exact nonvacuousOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hchk1 : k1.check = true := by
    have hEq : ∀ (k : Key) (d : Digest),
        ({ k with preprocessedCommit := some #[d] } : Key).check =
          ({ k with preprocessedCommit := some #[default] } : Key).check := fun _ _ => by
      unfold Key.check Key.trailerOk; rfl
    rw [show k1.check = (nonvacuousOuterKey FriParams.compact400KBBalanced).check from
      hEq (nonvacuousOuterKey FriParams.compact400KBBalanced) d1]
    exact nonvacuousOuterKey_check_aux FriParams.compact400KBBalanced rfl (by decide)
  have hdec1 : decodeKey kb1 = some k1 :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey k1 (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire1) hchk1
  have hsys1 : k1.toSystem = some sys1 := by
    simp [k1, sys1, Key.toSystem, Key.buildSystem, KeyParams.toFriParams, nonvacuousOuterKey,
      nonvacuousOuterKeyParams, nonvacuousOuterSystem, FriParams.compact400KBBalanced,
      Cryptix.CertiFRI.P3.Wire.unpinnedMaxLogLdeHeight]
  have hpin1 : k1.toPinnedSystem = none := by
    simp [k1, Key.toPinnedSystem, nonvacuousOuterKey, nonvacuousOuterKeyParams]
  have hT1 : KeyChecks.fixedTraceOk sys1 nonvacuousOuterFixedTrace = true := by
    have hT1' : fixedTraceOk sys1 nonvacuousOuterFixedTrace = true := by
      simpa [sys1, fixedTraceOk, nonvacuousOuterSystem] using
        nonvacuousOuterFixedTrace_ok FriParams.compact400KBBalanced 27 rfl
    exact hT1'
  have hadm1 : sys1.admissible = true := by
    have := nonvacuousOuterSystem_admissible FriParams.compact400KBBalanced 27 27 (by decide)
    simpa [sys1, systemWithMaxLogDegree, System.admissible, Admissible.fixedOk,
      Admissible.heightOk, Admissible.lookupsPlainOk, nonvacuousOuterSystem] using this
  have hplain1 : Admissible.constraintsPlainOk sys1 = true := by
    simpa [sys1, Admissible.constraintsPlainOk, nonvacuousOuterSystem] using
      nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBBalanced 27
  have hnum1 : Admissible.numericOk Goldilocks.order 3 8 P1.bounds sys1 = true := by
    have hz : Admissible.zetaBound sys1 ≤ 2 ^ 29 := by
      have hzb1 : ∀ (sys : System Goldilocks Digest) (c : Option Digest),
          Admissible.zetaBound { sys with preprocessedCommit := c } =
            Admissible.zetaBound sys := fun _ _ => by
        unfold Admissible.zetaBound; rfl
      have hzb2 : ∀ (sys : System Goldilocks Digest),
          Admissible.zetaBound (systemWithMaxLogDegree sys sys.maxLogDegree) =
            Admissible.zetaBound sys := fun _ => by
        unfold Admissible.zetaBound systemWithMaxLogDegree; rfl
      rw [show Admissible.zetaBound sys1 =
            Admissible.zetaBound (nonvacuousOuterSystem FriParams.compact400KBBalanced 27) from
          hzb1 _ (some d1)]
      rw [← hzb2 (nonvacuousOuterSystem FriParams.compact400KBBalanced 27)]
      exact nonvacuousOuterSystem_zetaBound_le FriParams.compact400KBBalanced 27 27
    have hitem : Admissible.itemBound sys1 P1.bounds = 4 := by
      simp [Admissible.itemBound, sys1, P1, nonvacuousOuterProfile, nonvacuousOuterSystem,
        nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit, outerBounds]
    have hlen : Admissible.lenBound sys1 P1.bounds = 64 := by
      simp [Admissible.lenBound, sys1, P1, nonvacuousOuterProfile, nonvacuousOuterSystem,
        nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit, outerBounds]
    have hcon : Admissible.constraintBound sys1 3 = 4 := by
      simp [Admissible.constraintBound, sys1, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
        KeyCircuit.toCircuit, KeyCircuit.constraintCount, KeyCircuit.lookupGroups, lookupGroups]
    have hcos : Admissible.cosetBound sys1 = 8 * 2 ^ 31 := by
      simp [Admissible.cosetBound, sys1, nonvacuousOuterSystem, FriParams.compact400KBBalanced]
    have hbmax : Admissible.boundsMax sys1 P1.bounds = 64 := by
      simp [Admissible.boundsMax, sys1, P1, nonvacuousOuterProfile, nonvacuousOuterSystem,
        outerBounds]
    have hsec : ∀ {x : ℕ}, x ≤ 2 ^ 35 →
        Admissible.securityOk Goldilocks.order 3 x = true := by
      intro x hx
      unfold Admissible.securityOk
      simp only [decide_eq_true_eq]
      have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
      rw [hord]
      exact (Nat.mul_le_mul_left _ hx).trans (by norm_num)
    unfold Admissible.numericOk
    rw [hitem, hlen, hcon, hcos, hbmax]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact hsec (by norm_num)
    · exact hsec (by omega)
    · exact hsec (by norm_num)
    · exact hsec (by norm_num)
    · simp only [decide_eq_true_eq]
      have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
      rw [hord]
      norm_num
  have hfrEq : ∀ (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (c : Option Digest),
      FixedKeygen.fixedRoot { sys with preprocessedCommit := c } T =
        FixedKeygen.fixedRoot sys T := fun _ _ _ => by
    unfold FixedKeygen.fixedRoot FixedKeygen.fixedRootWith FixedKeygen.fixedMats; rfl
  have hkc1 : P1.keyChecksOneShardImported .balanced kb1 nonvacuousOuterFixedTrace false true = true :=
    keyChecksOneShardImported_of_parts P1 .balanced kb1 k1 sys1 nonvacuousOuterFixedTrace d1
      hdec1 hsys1 hwire1 hchk1 hT1 rfl
      ((hfrEq (nonvacuousOuterSystem FriParams.compact400KBBalanced 27) nonvacuousOuterFixedTrace
        (some d1)).trans hd1)
      (by simp [Preset.friOk, P1, nonvacuousOuterProfile]) rfl hadm1 hnum1 hplain1 rfl rfl rfl
  exact ⟨hdec1, hsys1, hpin1, hkc1⟩

/-- **Unconditional `m = 1` (2-hop) `61.5b` non-vacuity inhabitation witness (Finding 18B):**
constructs concrete keys, profiles, systems, fixed traces, and BLAKE3 VK digests for a 2-hop
`61.5b` chain:
- Hop `0` (pinned intermediate): `stage1Pinning = true`, `toSystem = none`,
  `toPinnedSystem = some sys0`, `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`,
  `P0.keyChecksPinnedImported .balanced kb0 T0 false true = true`;
- Hop `1` (terminal unpinned): `stage1Pinning = false`, `toSystem = some sys1`,
  `P1.keyChecksOneShardImported .balanced kb1 T1 false true = true`;
- Explicit BLAKE3 VK-hash chaining: `(_root_.AddressV05.blake3Pure kb0).hash = vkDig 1`,
  `(vkDig 1).size = 32`. -/
theorem nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain :
    ∃ (P0 P1 : Profile) (kb0 kb1 : ByteArray) (k0 k1 : Key)
      (sys0 sys1 : System Goldilocks Digest) (T0 T1 : FixedTrace Goldilocks)
      (vkDig : Fin 2 → ByteArray),
      decodeKey kb0 = some k0 ∧
      k0.toSystem = none ∧
      k0.toPinnedSystem = some sys0 ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧
      Pinned.keyOk k0 = false ∧
      P0.keyChecksPinnedImported .balanced kb0 T0 false true = true ∧
      decodeKey kb1 = some k1 ∧
      k1.toSystem = some sys1 ∧
      k1.toPinnedSystem = none ∧
      P1.keyChecksOneShardImported .balanced kb1 T1 false true = true ∧
      (_root_.AddressV05.blake3Pure kb0).hash = vkDig 1 ∧
      (vkDig 1).size = 32 := by
  let kb0 := encodeKey (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced)
  let d0 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  let d1 := FixedKeygen.fixedRoot (nonvacuousOuterSystem FriParams.compact400KBBalanced 27)
    nonvacuousOuterFixedTrace
  let k1 : Key :=
    { nonvacuousOuterKey FriParams.compact400KBBalanced with
      preprocessedCommit := some #[d1] }
  let sys1 : System Goldilocks Digest :=
    { nonvacuousOuterSystem FriParams.compact400KBBalanced 27 with preprocessedCommit := some d1 }
  let kb1 := encodeKey k1
  let P1 := nonvacuousOuterProfile false FriParams.compact400KBBalanced
  let dig1 := (_root_.AddressV05.blake3Pure kb0).hash
  let vkDig : Fin 2 → ByteArray := ![dig1, dig1]
  have hwire0 : (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced).wireOk = true :=
    nonvacuousPinnedOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdec0 : decodeKey kb0 = some (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey _
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire0)
      (nonvacuousPinnedOuterKey_check FriParams.compact400KBBalanced rfl (by decide))
  obtain ⟨hdec1, hsys1, hpin1, hkc1⟩ := nonvacuousOuterKeyWith_keyChecksOneShard_balanced d1 rfl
  refine ⟨nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8, P1,
    kb0, kb1, nonvacuousPinnedOuterKey FriParams.compact400KBBalanced, k1,
    nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d0), sys1,
    nonvacuousCompactFixedTrace, nonvacuousOuterFixedTrace, vkDig,
    hdec0,
    nonvacuousPinnedOuterKey_toSystem_none FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_not_keyOk_balanced,
    nonvacuousPinnedOuterKey_keyChecksPinnedImported_balanced,
    hdec1, hsys1, hpin1, hkc1, rfl, Ix.Cert.MultiStarkRefinement.addressV05_blake3Pure_size kb0⟩

/-- **Unconditional `m = 1` (2-hop) `64.0b` non-vacuity inhabitation witness (Finding 18B):**
constructs concrete keys, profiles, systems, fixed traces, `64.0b` shape witnesses, and BLAKE3 VK
digests for a 2-hop `64.0b` chain:
- Hop `0` (pinned intermediate): `stage1Pinning = true`, `toSystem = none`,
  `toPinnedSystem = some sys0`, `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`,
  `Ep1V6Tiling2SingleShape sys0 P0.bounds` AND `Ep1V6Tiling2MixedShape sys0 P0.bounds`,
  `Admissible.constraintsPlainOk sys0 = true`, `fixedTraceOk sys0 T0 = true`;
- Hop `1` (terminal unpinned): `stage1Pinning = false`, `toSystem = some sys1`,
  `OuterCompact64Shape sys1 P1`, `fixedTraceOk sys1 T1 = true`;
- Explicit BLAKE3 VK-hash chaining: `(_root_.AddressV05.blake3Pure (encodeKey k0)).hash = vkDig 1`,
  `(vkDig 1).size = 32`. -/
theorem nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain :
    ∃ (P0 P1 : Profile) (k0 k1 : Key)
      (sys0 sys1 : System Goldilocks Digest) (T0 T1 : FixedTrace Goldilocks)
      (d0 d1 : Digest) (vkDig : Fin 2 → ByteArray),
      k0.wireOk = true ∧ k0.check = true ∧
      k0.toSystem = none ∧ k0.toPinnedSystem = some sys0 ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧ Pinned.keyOk k0 = false ∧
      k0.preprocessedCommit = some #[d0] ∧ fixedTraceOk sys0 T0 = true ∧
      Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys0 = true ∧
      Ep1V6Tiling2SingleShape sys0 P0.bounds ∧
      Ep1V6Tiling2MixedShape sys0 P0.bounds ∧
      k1.wireOk = true ∧ k1.check = true ∧
      k1.toSystem = some sys1 ∧ k1.toPinnedSystem = none ∧
      k1.preprocessedCommit = some #[d1] ∧ fixedTraceOk sys1 T1 = true ∧
      OuterCompact64Shape sys1 P1 ∧
      (_root_.AddressV05.blake3Pure (encodeKey k0)).hash = vkDig 1 ∧
      (vkDig 1).size = 32 := by
  obtain ⟨P1, k1, sys1, T1, d1, -, -, hw1, hck1, hks1, -, -, hroot1, hT1, hshape1⟩ :=
    nonvacuous_outerCompact64Shape_balanced_of_toSystem
  let d0 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  let k0 := nonvacuousPinnedOuterKey FriParams.compact400KBBalanced
  let dig1 := (_root_.AddressV05.blake3Pure (encodeKey k0)).hash
  let vkDig : Fin 2 → ByteArray := ![dig1, dig1]
  have htoPin1 : k1.toPinnedSystem = none := by
    unfold Key.toSystem at hks1
    cases hflag : k1.params.stage1Pinning with
    | false => simp [Key.toPinnedSystem, hflag]
    | true => simp [hflag] at hks1
  refine ⟨nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8, P1,
    k0, k1,
    nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d0), sys1,
    nonvacuousCompactFixedTrace, T1, d0, d1, vkDig,
    nonvacuousPinnedOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousPinnedOuterKey_check FriParams.compact400KBBalanced rfl (by decide),
    nonvacuousPinnedOuterKey_toSystem_none FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_not_keyOk_balanced,
    rfl,
    nonvacuousPinnedSystem_fixedTraceOk FriParams.compact400KBBalanced rfl (some d0),
    nonvacuousPinnedSystem_constraintsPlainOk FriParams.compact400KBBalanced (some d0),
    nonvacuousPinnedSystem_ep1V6Tiling2SingleShape (some d0),
    nonvacuousPinnedSystem_ep1V6Tiling2MixedShape (some d0),
    hw1, hck1, hks1, htoPin1, hroot1, hT1, hshape1, rfl,
    Ix.Cert.MultiStarkRefinement.addressV05_blake3Pure_size (encodeKey k0)⟩

/-- **`Nonempty` 2-hop `ShippedQromHop61_5` chain inhabitation constructor (Finding 18B):**
given any pinned intermediate `h0` (`h0.isPinned = true`) and any terminal unpinned/ZK `h1`
(`h1.isPinned = false`), constructs `hops : Fin 2 → ShippedQromHop61_5` and `vkDig : Fin 2 → ByteArray`
with `(hops 0).isPinned = true`, `(hops 1).isPinned = false`, and
`(_root_.AddressV05.blake3Pure (hops 0).vkBytes).hash = vkDig 1`. -/
theorem nonempty_shippedQrom61_5_2hop_pinnedPrefix_terminalUnpinned
    (h0 h1 : ShippedQromHop61_5) (hPin0 : h0.isPinned = true) (hUnp1 : h1.isPinned = false)
    (vk0 : ByteArray) :
    ∃ (hops : Fin 2 → ShippedQromHop61_5) (vkDig : Fin 2 → ByteArray),
      (∀ i : Fin 1, (hops i.castSucc).isPinned = true) ∧
      (hops (Fin.last 1)).isPinned = false ∧
      (∀ i : Fin 1, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) := by
  let hops : Fin 2 → ShippedQromHop61_5 := ![h0, h1]
  let vkDig : Fin 2 → ByteArray := ![vk0, (_root_.AddressV05.blake3Pure h0.vkBytes).hash]
  refine ⟨hops, vkDig, ?_, hUnp1, ?_⟩
  · intro i; fin_cases i; exact hPin0
  · intro i; fin_cases i; rfl

/-- **`Nonempty` 2-hop `ShippedQromHop64` chain inhabitation constructor (Finding 18B).** -/
theorem nonempty_shippedQrom64_2hop_pinnedPrefix_terminalUnpinned
    (h0 h1 : ShippedQromHop64) (hPin0 : h0.isPinned = true) (hUnp1 : h1.isPinned = false)
    (vk0 : ByteArray) :
    ∃ (hops : Fin 2 → ShippedQromHop64) (vkDig : Fin 2 → ByteArray),
      (∀ i : Fin 1, (hops i.castSucc).isPinned = true) ∧
      (hops (Fin.last 1)).isPinned = false ∧
      (∀ i : Fin 1, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) := by
  let hops : Fin 2 → ShippedQromHop64 := ![h0, h1]
  let vkDig : Fin 2 → ByteArray := ![vk0, (_root_.AddressV05.blake3Pure h0.vkBytes).hash]
  refine ⟨hops, vkDig, ?_, hUnp1, ?_⟩
  · intro i; fin_cases i; exact hPin0
  · intro i; fin_cases i; rfl

end AntiVacuity64


/-! ## Section 5C: Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Shipped-Outer Standard-QRO
    Capstones (`_withCap_fused_stream_fromExport_perChip`) -/

/-- Unified explicit-witness `(m + 1)`-hop heterogeneous tightened `64.0b`-per-term (`IxVm2p23` +
per-hop `OuterCompact64Shape`/`OuterZkCompact64Shape`) Standard-QRO conclusion for shipped per-chip
`IxVM-C` (`CompiledCertOfPerChip`, `IxVMKeyPinFactsPerChip`). -/
def MultiHopShipped64ConclusionPerChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop64) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := multiHopShipped64StepMax BV hops
  let chunkMax := multiHopShipped64ChunkMax sysV BV hops
  let rowMax := multiHopShipped64RowMax sysV hops
  IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : multiHopShipped64Fslots hops ≤ fslots)
    (_hslots : multiHopShipped64Slots sysV hops ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin (m + 1) → Digest) → ℕ →
      QState (MultiHopShipped64SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopShipped64SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopShipped64SpongeQuery sysV BV hops ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin (m + 1) → ℕ}
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin (m + 1), (hops j).rootQueries ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin (m + 1), Q + NvO j + 2 * (hops j).rootQueries +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin (m + 1), (hops j).verifierQueries ≤ NvO j)
    (attemptV : Digest × (Fin (m + 1) → Digest) →
      MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (outputO : Digest × (Fin (m + 1) → Digest) →
      MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin (m + 1) → ByteArray × ByteArray)
    [∀ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
          (outputO ds a j).1 (outputO ds a j).2) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopShipped64MirrorHolds hops (outputO ds a)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin (m + 1) => (hops j).rootQueries
    (1 / (Fintype.card
        (MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
            (outputO ds a j).1 (outputO ds a j).2) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopShipped64MirrorHolds hops (outputO ds a)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin (m + 1), NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin (m + 1),
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

section ShippedOuterQromPerChip

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true true profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true)
  (hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit)
  {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
  {pCfgV : PerChipConfig}
  {idV : String → Except String Nat}
  {pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV}
  {entryIdxV : Nat} {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = .ok ⟨idV, pcV⟩)
  (hkV : formalKeyOfCertPerChip pcV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCapV
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV)
  (hHfuelV :
    checkStaticHfuelParametric true rowCapV fuelEraseMinV
      pcV.cert.compiled.inlined.program.functions.length
      pcV.cert.compiled.inlined.maxExpandDepth
      bindSlopeV bindSlackV
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        rowCapV)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
  hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Shipped Per-Chip (`IxVM-C`) Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` +
`OuterCompact64Shape`) Transparent `OuterCompact` Option C (`SingleCircuit`) + `CompiledIxVM-C`
(`VSet.{u}`):** composes shipped per-chip `IxVM-C` (`BatchLogDegLE 23`) with ANY shipped 1-shard
transparent `OuterCompact` verifier (`balanced ≤ 22`, `fast ≤ 24`, `ultraZk ≤ 19`). -/
theorem compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest16,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hckO hksO hrootO
    hTO hshapeO (le_shippedOuter2StepMax_2 BV PO.bounds)
    (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds) (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_parts hwO hckO hksO hrootO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Shipped Per-Chip (`IxVM-C`) Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` +
`OuterZkCompact64Shape`) Hiding (`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`) +
`CompiledIxVM-C` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest16,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Shipped Per-Chip (`IxVM-C`) Master `(m + 1)`-Hop Heterogeneous Shipped Outer Standard-QRO
Theorem (Tightened `64.0b` `IxVm2p23` + per-hop `OuterCompact64Shape`/`OuterZkCompact64Shape`):**
composes shipped per-chip `IxVM-C` (`BatchLogDegLE 23`, `VSet.{u}`) with ANY `(m + 1)`-hop chain of
shipped transparent and/or hiding `--stark-zk` outer hops with an exact `(m + 2)`-term `64.0b`
Standard-QRO union bound. -/
theorem compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop64) :
    MultiHopShipped64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let sM := multiHopShipped64StepMax BV hops
  let cM := multiHopShipped64ChunkMax sysV BV hops
  let rM := multiHopShipped64RowMax sysV hops
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_multiHopShipped64StepMax_in BV hops) (le_multiHopShipped64ChunkMax_in sysV BV hops)
    (le_multiHopShipped64RowMax_in sysV hops)
    (innerHopsKeygenComp64 sM cM rM sysV TV hops) (default, fun _ => default) Prod.fst _
    (queryBound_innerHopsKeygenComp64_in sM cM rM sysV TV hops)
    (fun H => congrArg Prod.fst (run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := fun j : Fin (m + 1) =>
    (hops j).stdQro64_shared s₀
      (le_multiHopShipped64StepMax_hop BV hops j)
      (le_multiHopShipped64ChunkMax_hop sysV BV hops j)
      (le_multiHopShipped64RowMax_hop sysV hops j)
      (innerHopsKeygenComp64 sM cM rM sysV TV hops) (default, fun _ => default) (fun p => p.2 j) _
      (queryBound_innerHopsKeygenComp64_hop sM cM rM sysV TV hops j)
      (fun H => congrArg (fun p => p.2 j) (run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops H))
      ((le_multiHopShipped64Fslots_hop hops j).trans hfslots)
      ((le_multiHopShipped64Slots_hop sysV hops j).trans hslots)
      hwidth hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => outputO ds a j)
  refine avg_measProb_le_add_sum_fin_keygen (run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hV hO (fun H a hBad => by
    obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
    have hrun := run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops H
    by_contra hcon; rw [not_or] at hcon; push Not at hcon
    dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
    have hFBO : ∀ j : Fin (m + 1), (hops j).statementHolds
        (outputO (sharedFixedRootH s₀ sysV TV sM cM rM H,
          fun i => (hops i).sharedRootH s₀ sM cM rM H) a j).1
        (outputO (sharedFixedRootH s₀ sysV TV sM cM rM H,
          fun i => (hops i).sharedRootH s₀ sM cM rM H) a j).2 := fun j =>
      Classical.byContradiction fun hno => hcon.2 j ⟨hQO_acc j, hno⟩
    exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
      fun j => (hops j).to_compressWrapMirrorLenient (hQO_acc j) (hFBO j)⟩)

/-- **Shipped Per-Chip (`IxVM-C`) Production Pinned-Intermediate-Prefix (`m` hops) + Terminal
Unpinned/ZK Hop (`m + 1` total hops, tightened `64.0b` `IxVm2p23`):** explicitly enforces
`isPinned = true` on intermediate hops `0..m-1`, `isPinned = false` on the terminal hop `m`, AND
explicit BLAKE3 VK-hash chaining `(_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`. -/
theorem compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (pinnedPrefix : Fin m → ShippedQromHop64)
    (hPin : ∀ i : Fin m, (pinnedPrefix i).isPinned = true)
    (finalHop : ShippedQromHop64) (hFinalUnp : finalHop.isPinned = false)
    (vkDig : Fin (m + 1) → ByteArray)
    (hVkBind : ∀ i : Fin m, (_root_.AddressV05.blake3Pure (pinnedPrefix i).vkBytes).hash = vkDig i.succ) :
    let hops : Fin (m + 1) → ShippedQromHop64 := Fin.snoc pinnedPrefix finalHop
    (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
    (hops (Fin.last m)).isPinned = false ∧
    (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
    MultiHopShipped64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops :=
  ⟨fun i => by simp [Fin.snoc_castSucc, hPin i],
    by simp [Fin.snoc_last, hFinalUnp],
    fun i => by simp [Fin.snoc_castSucc, hVkBind i],
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV m (Fin.snoc pinnedPrefix finalHop)⟩

/-- **Shipped Per-Chip (`IxVM-C`) Concrete `compactFourHops = 4` (`3 + 1` hops) Heterogeneous
Shipped Outer QRO (`64.0b` `IxVm2p23`).** -/
theorem compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hops : Fin 4 → ShippedQromHop64) :
    MultiHopShipped64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV 3 hops :=
  compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV 3 hops

/-- **Shipped Per-Chip (`IxVM-C`) Concrete RC2 `maxAiurHops = 8` (`7 + 1` hops) Heterogeneous
Shipped Outer QRO (`64.0b` `IxVm2p23`).** -/
theorem compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hops : Fin 8 → ShippedQromHop64) :
    MultiHopShipped64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV 7 hops :=
  compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV 7 hops

/-- **Shipped Per-Chip (`IxVM-C`) `(m + 1)`-Hop Heterogeneous Shipped Outer Explicit `CheckEnv`
`no-False` (`VSet.{u}`, tightened `64.0b`-per-term `IxVm2p23`).** -/
theorem compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop64) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := multiHopShipped64StepMax BV hops
    let chunkMax := multiHopShipped64ChunkMax sysV BV hops
    let rowMax := multiHopShipped64RowMax sysV hops
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : multiHopShipped64Fslots hops ≤ fslots)
      (_hslots : multiHopShipped64Slots sysV hops ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × (Fin (m + 1) → Digest) → ℕ →
        QState (MultiHopShipped64SpongeQuery sysV BV hops ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (MultiHopShipped64SpongeQuery sysV BV hops ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
      {ψ0 : QState (MultiHopShipped64SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} {NvO : Fin (m + 1) → ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        ∑ j : Fin (m + 1), (hops j).rootQueries ≤ 2 ^ 64)
      (_hQO : ∀ j : Fin (m + 1), Q + NvO j + 2 * (hops j).rootQueries +
        (fixedRootQueries starkModel sysV TV +
          ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : ∀ j : Fin (m + 1), (hops j).verifierQueries ≤ NvO j)
      (attemptV : Digest × (Fin (m + 1) → Digest) →
        MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × (Fin (m + 1) → Digest) →
        MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin (m + 1) → ByteArray × ByteArray)
      [∀ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
            (outputO ds a j).1 (outputO ds a j).2) ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               MultiHopShipped64MirrorHolds hops (outputO ds a)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fun j : Fin (m + 1) => (hops j).rootQueries
      (1 / (Fintype.card
          (MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
            let ds := (dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
              (outputO ds a j).1 (outputO ds a j).2) ∧
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 MultiHopShipped64MirrorHolds hops (outputO ds a)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     fun j => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvV + 2 * NTV + ((∑ j : Fin (m + 1), NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
        ∑ j : Fin (m + 1),
          (7 / 8 : ℝ) *
            (((Q + NvO j + 2 * NTO j +
              ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV m hops
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  exact avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO)

end ShippedOuterQromPerChip


/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerCompact64Shape_balanced_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerCompact64Shape_balanced_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerCompact64Shape_fast_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerCompact64Shape_fast_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerCompact64Shape_ultraZk_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerCompact64Shape_ultraZk_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerZkCompact64Shape_balanced_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerZkCompact64Shape_balanced_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerZkCompact64Shape_fast_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerZkCompact64Shape_fast_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerZkCompact64Shape_ultra_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerZkCompact64Shape_ultra_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.verifyCompactSingleSpongeAcceptsWithCap_rejects_over_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactSingleSpongeAcceptsWithCap_rejects_over_cap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.verifyCompactZkSpongeAcceptsWithCap_rejects_over_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactZkSpongeAcceptsWithCap_rejects_over_cap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonempty_shippedQromHop64_of_61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedQromHop64_of_61_5

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonempty_shippedQrom61_5_2hop_pinnedPrefix_terminalUnpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedQrom61_5_2hop_pinnedPrefix_terminalUnpinned

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonempty_shippedQrom64_2hop_pinnedPrefix_terminalUnpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedQrom64_2hop_pinnedPrefix_terminalUnpinned

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
