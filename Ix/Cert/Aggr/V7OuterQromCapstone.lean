import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.MultiStark.V7PureVerifierSound
import Ix.Cert.Whir.BoundVerifierSound
import Ix.Cert.V7.Params
import MultiStark.FixedRootCircuit

set_option autoImplicit false

/-! # Executed Pure `v7` & Option D2 `CertiWHIR v2` QROM-128 / HVZK Capstones (`Ix.Cert.Aggr.V7OuterQromCapstone`)

Headline 0.6.0 executed-verifier capstones targeting the shipped pure-Lean zero-FFI verifiers
directly, with zero assumption laundering and honest separation of retired Protocol `v6` helpers:

1. **Static `FixedRootCircuit` Shape & Circuit-AST Compatibility (`fixedRootVkOk_true`, `fixedRootVkOk_specs`):**
   - Verifies in-kernel (`decide +kernel`, zero `native_decide`) that `FixedRootCircuit.fixedRootShape`
     matches the `4,096 × 2^16 = 2^28`-row, `16`-column slab, `Fp^5`, `64 B` digest, `64 B` `Salt64`,
     `qpow = 28` geometry AND binds to the `FixedRootAir` AST (`FixedRootCircuit.fixedRootShape_matches_circuitModule`).
   - **Honest scope:** static AST/shape compatibility ONLY — does NOT verify a STARK proof, authenticate
     a runtime VK commitment, or discharge `hRoot` (the circular `FixedRootProofWitness` /
     `hRoot_of_fixedRootProof` / `hRoot_zk_of_fixedRootProof` wrappers were removed).

2. **Executed Pure-Lean Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) Capstones:**
   - `verifyV7Envelope_qrom128_capstone`: targets `V7PureVerifier.verifyV7EnvelopeBytes false` directly,
     composing `verifyV7EnvelopeBytes_sound_guards`, `verifyProtocolV7Bytes_sound_guards`, and
     contractive multi-arity (`mla ∈ {3, 4}, lfp = 8`) 128-bit PQ QROM-Q1 soundness
     (`verifyProtocolV7Bytes_qrom128_multi_conditional`).
   - `verifyV7ZkEnvelope_hvzk_capstone`: targets `V7PureVerifier.verifyV7EnvelopeBytes true` directly,
     composing `verifyV7ZkEnvelopeBytes_sound_guards`, `verifyProtocolV7ZkBytes_sound_guards`, and
     genuine `Fp5Model + Salt64 (2^512) + Digest64` ROM HVZK (`V7ZkRomHvzkGuarantee`, zero retired
     `v6` `Fp^3 + Salt32` assumptions).

3. **Executed Option D2 `CertiWHIR v2` Bound Verifier Capstones (`F9 04` & `F9 05`):**
   - `verifyBoundWhirV2_transparent_qrom128_capstone`: targets `BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
     (`F9 04`), composing `verifyBoundWhirEnvelopeV2Bytes_transparent_sound`,
     `verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`, and
     `all_prodWhirVerConfigs_safe256_schedule_sound` (all 9 production schedules, zero `NoLeafAlias`).
   - `verifyBoundWhirV2_zk_qrom128_hvzk_capstone`: targets `BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
     (`F9 05`), composing `verifyBoundWhirEnvelopeV2Bytes_zk_sound`,
     `verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` (`m_4 = 23`, `Salt64`),
     `verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3`, and `V7ZkRomHvzkGuarantee`.

4. **Abstract Conditional Adaptive-Tree QROM Lifting Lemma (`verifyEp1ClaimTiling2_v7_qrom128_conditional`):**
   - Cleanly matches `RelativizedQrom.v7_adaptive_multihop_qrom_128` (zero dead collision/target
     binders, contrapositive `hval` polarity). Clearly documented as an abstract conditional lifting
     lemma, NOT an unconditional concrete verifier capstone.

5. **Retired Protocol `v6` (`Fp^3 + BLAKE3`) Companions (`legacyV6_verifyEp1ClaimTiling2_terminalSound_{transparent,zk}`):**
   - Honestly labeled as retired Protocol `v6` (`Fp^3 + BLAKE3`) classical ROM soundness (and
     `V6Fp3RomHvzkLegacyBundle` for `.zk`), with zero Protocol `v7` / QROM-128 mislabeling.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`; axioms strictly
`⊆ [propext, Classical.choice, Quot.sound]`. -/

namespace Ix.Cert.Aggr.RelativizedQrom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Zk
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.WhirVerTables
open Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.TraceExtract
open Cryptix.CertiWHIR.Exec.WhirVerSchedule Cryptix.CertiWHIR.Exec.WhirVerScheduleSound
open Ix.Cert.V7
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.OuterZkCompiled
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.V7PureVerifierSound
open Ix.Cert.Whir
open Ix.Cert.Whir.BoundVerifier
open Ix.Cert.Whir.BoundVerifierSound
open MultiStark.FixedRootCircuit
open MultiStark.V7.PureVerifierV7
open scoped BigOperators

/-! ## 1. Static `FixedRootCircuit` Shape & Circuit-AST Compatibility Bootstrap

**Honest scope:** `fixedRootVkOk` checks **static shape and circuit-AST compatibility ONLY**
(binding `MultiStark.FixedRootCircuit.fixedRootShape` to `MultiStark.FixedRootCircuit.circuitModule`
via `MultiStark.FixedRootCircuit.fixedRootShape_matches_circuitModule`, plus `CDHZ25` shard/query
geometry). It does **NOT** verify a STARK proof, authenticate a runtime verifying-key commitment
digest, or discharge `hRoot` by itself. -/

/-- Static shape, circuit-AST (`FixedRootCircuit.fixedRootShape_matches_circuitModule`), and
`CDHZ25` `4,096`-shard compatibility check for the `2^28`-row `FixedRootAir` circuit.
Checks static AST/shape compatibility ONLY — does NOT verify a STARK proof or discharge `hRoot`. -/
def fixedRootVkOk : Bool :=
  MultiStark.FixedRootCircuit.fixedRootVkOk &&
  validBatchShards .fp5 fixedRootNumShards &&
  meetsCdhz25Floor innerLb3Params &&
  decide (fixedRootTotalRows = 2 ^ 28)

/-- `< 1s` pure-kernel static shape + circuit-AST bootstrap (`decide +kernel`, zero `native_decide`).
Static AST/shape compatibility only (see `MultiStark.FixedRootCircuit.fixedRootShape_matches_circuitModule`). -/
theorem fixedRootVkOk_true : fixedRootVkOk = true := by decide +kernel

/-- Extract the exact static sharded geometry and circuit-AST binding facts from
`fixedRootVkOk = true` (static compatibility only; NOT STARK proof verification). -/
theorem fixedRootVkOk_specs (h : fixedRootVkOk = true) :
    fixedRootNumShards = 4096 ∧
    fixedRootShardRows = 2 ^ 16 ∧
    fixedRootTotalRows = 2 ^ 28 ∧
    fixedRootSlabCols = 16 ∧
    fixedRootZkSaltBytes = 64 ∧
    fixedRootCircuitMatchesShape circuitModule fixedRootShape = true ∧
    meetsCdhz25Floor innerLb3Params = true := by
  refine ⟨fixedRootNumShards_eq, by decide +kernel, fixedRootTotalRows_eq, rfl,
    fixedRootZkSaltBytes_eq, fixedRootShape_matches_circuitModule, ?_⟩
  simp only [fixedRootVkOk, Bool.and_eq_true] at h
  exact h.1.2

/-! ## 2. Executed Pure-Lean Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) Envelope Capstones -/

/-- **Headline Executed Transparent Protocol `v7` (`F9 00 00 06`) QROM-128 Capstone
(`verifyV7Envelope_qrom128_capstone`):**

Directly certifies the shipped zero-FFI pure-Lean transparent Protocol `v7` verifier
`V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ()`, composing:
1. `V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards`: exact `141`-byte `V7Header.decode`
   (`zk = false, extDegree = .fp5, saltBytes = 0`), `hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
   `hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`, FRI parameter parity, and executed
   `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true`;
2. `V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards`: key admissibility, Stage-1 pinning
   (`pinningOkV7 false k.sys = true`), ROM policy (`hasForbiddenMemseg = false`), `1 ≤ shards ≤ 4096`,
   and canonical shard-claim concatenation `= expected`;
3. `V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional`: contractive multi-arity
   (`mla ∈ {3, 4}, lfp = 8`) `CDHZ25` branch dispatch (`lb=3 q≥187`, `lb=4 q≥142`, or
   `v7Ep1Q136MultiFriParams`) and Zhandry compressed-oracle 128-bit PQ QROM-Q1 forgery bound
   `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2^128)^2 < 1` (parameterized cleanly on the
   byte-to-IOP compressed-oracle bridge `(decodeChal, extractChal, hExtract, obs, hObs, hForge)`). -/
theorem verifyV7Envelope_qrom128_capstone
    {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ())
    {k : DecodedV7Key} (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ j, alg.oracleU j = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7CanonicalBounds k.sys)) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    -- (1) Concrete envelope framing, VK/claim digest binding & executed verifier guards
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    (∃ (hdr : Ix.Cert.V7.V7Header) (expected : Array (Array Goldilocks))
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = false ∧
      hdr.extDegree = .fp5 ∧
      hdr.saltBytes = 0 ∧
      decodeClaims claimsBytes = some expected ∧
      decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb ∧
      hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes ∧
      hdr.claimDigest64.toBytes = MultiStark.V7.PureVerifierV7.v7ClaimDigest64 expected ∧
      hdr.params = friToV7Params k.sys.fri ∧
      k.sys.admissible = true ∧
      pinningOkV7 false k.sys = true ∧
      V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = expected ∧
      V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes
        (envelope.extract 141 envelope.size) = true) ∧
    -- (2) Contractive multi-arity (`mla ∈ {3, 4}, lfp = 8`) CDHZ25 branch classification
    ((k.sys.fri.logBlowup = 3 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 187 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 25) ∨
     (k.sys.fri.logBlowup = 4 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 142 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 23) ∨
     (k.sys.fri = v7Ep1Q136MultiFriParams ∧ k.sys.maxLogDegree = 23)) ∧
    -- (3) Zhandry compressed-oracle 128-bit PQ QROM-Q1 forgery bound
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hge, hle, hdr, k', expected, hdecHdr, hzkF, hext5, hsalt0, hvk', hcl', hvkEq, hclEq,
    hfriEq, hbody⟩ := verifyV7EnvelopeBytes_sound_guards hacc
  rw [hvk] at hvk'
  injection hvk' with hkEq
  subst hkEq
  obtain ⟨_, k2, expected2, pb, hvk2, hcl2, hpb, _, _, _, _, _, _, _, _, hadm, hpin, hnoForb,
    _, _, hpreOk, hshPos, hshLe, _, _, _, _, _, hclFold, _, _⟩ :=
    verifyProtocolV7Bytes_sound_guards hbody
  rw [hvk] at hvk2
  injection hvk2 with hk2Eq
  subst hk2Eq
  rw [hcl'] at hcl2
  injection hcl2 with hexpEq
  subst hexpEq
  obtain ⟨_, hbranch, hqLe, hqLt⟩ :=
    verifyProtocolV7Bytes_qrom128_multi_conditional hbody hvk V hfslots hslots hwidth r
      decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge
  exact ⟨hge, hle,
    ⟨hdr, expected, pb, hdecHdr, hzkF, hext5, hsalt0, hcl', hpb, hvkEq, hclEq, hfriEq,
      hadm, hpin, hnoForb, hpreOk, hshPos, hshLe, hclFold, hbody⟩,
    hbranch, hqLe, hqLt⟩

/-- **Headline Executed Hiding Protocol `v7-zk` (`F9 02 00 06`) Envelope & ROM HVZK Capstone
(`verifyV7ZkEnvelope_hvzk_capstone`):**

Unconditionally certifies the shipped zero-FFI pure-Lean hiding Protocol `v7-zk` verifier
`V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = .ok ()`, composing:
1. `V7PureVerifierSound.verifyV7ZkEnvelopeBytes_sound_guards`: exact `141`-byte `V7Header.decode`
   (`zk = true, extDegree = .fp5, fixedOuterShape = true, saltBytes = 64`),
   `hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
   `hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`, FRI parameter parity, and executed
   `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true`;
2. `V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards`: layout-9 ZK key guards
   (`8 ≤ randomizerWidth`, `minLogDegree ≤ v7MaxLogDegree`, `meetsCdhz25FloorFri 0`,
   `pinningOkV7 true`, `hasForbiddenMemseg = false`), `1 ≤ shards ≤ 4096`, and canonical
   shard-claim concatenation `= expected`;
3. `OuterZkCompiled.V7ZkRomHvzkGuarantee` (`v7ZkRomHvzkGuarantee_holds`): genuine `Fp5Model +
   Salt64 (2^512) + Digest64` Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK (`tvDist = 0` +
   `≤ 1 / 2^355` 64B-salt Merkle hiding), completely free of retired `v6` `Fp^3 + Salt32` theorems. -/
theorem verifyV7ZkEnvelope_hvzk_capstone
    {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = .ok ()) :
    -- (1) Concrete F9 02 envelope framing, layout-9 ZK key & executed verifier guards
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    (∃ (hdr : Ix.Cert.V7.V7Header) (k : DecodedV7ZkKey) (expected : Array (Array Goldilocks))
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs.MultiProof
        Cryptix.Merkle.Blake2b8Way.v7ZkFriMmcs.MultiProof),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = true ∧
      hdr.extDegree = .fp5 ∧
      hdr.fixedOuterShape = true ∧
      hdr.saltBytes = 64 ∧
      V7PureVerifier.decodeV7ZkKey vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      decodeV7ZkProofBytes (envelope.extract 141 envelope.size) = some pb ∧
      hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes ∧
      hdr.claimDigest64.toBytes = MultiStark.V7.PureVerifierV7.v7ClaimDigest64 expected ∧
      hdr.params = friToV7Params k.sys.fri ∧
      8 ≤ k.hidingParams.randomizerWidth ∧
      k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      pinningOkV7 true k.sys = true ∧
      V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      V7PureVerifier.v7BatchPreambleOk true k.hidingParams.minLogDegree
        k.hidingParams.randomizerWidth k.sys pb = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = expected ∧
      V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes
        (envelope.extract 141 envelope.size) = true) ∧
    -- (2) Genuine `Fp5Model + Salt64 (2^512) + Digest64` Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK
    V7ZkRomHvzkGuarantee := by
  obtain ⟨hge, hle, hdr, k, expected, hdecHdr, hzkT, hext5, hfix, hsalt64, hvk, hcl, hvkEq, hclEq,
    hfriEq, hbody⟩ := verifyV7ZkEnvelopeBytes_sound_guards hacc
  obtain ⟨_, k2, expected2, pb, hvk2, hcl2, hpb, _, hcdhz, _, _, hrandW, hminLe, _, _, _, _, _,
    hpin, hnoForb, _, _, hpreOk, hshPos, hshLe, _, _, _, _, _, hclFold, _, _, _⟩ :=
    verifyProtocolV7ZkBytes_sound_guards hbody
  rw [hvk] at hvk2
  injection hvk2 with hk2Eq
  subst hk2Eq
  rw [hcl] at hcl2
  injection hcl2 with hexpEq
  subst hexpEq
  exact ⟨hge, hle,
    ⟨hdr, k, expected, pb, hdecHdr, hzkT, hext5, hfix, hsalt64, hvk, hcl, hpb, hvkEq, hclEq,
      hfriEq, hrandW, hminLe, hcdhz, hpin, hnoForb, hpreOk, hshPos, hshLe, hclFold, hbody⟩,
    v7ZkRomHvzkGuarantee_holds⟩

/-! ## 3. Executed Option D2 `CertiWHIR v2` Bound Verifier Capstones (`F9 04` & `F9 05`) -/

private theorem decode_eq_of_verifyBoundWhirEnvelopeV2Bytes
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr) :
    Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode envelope true true = .ok hdr := by
  unfold verifyBoundWhirEnvelopeV2Bytes at hacc
  cases hr : verifyBoundWhirEnvelopeV2With defaultBoundHop4Backend
      expectedInnerVkDigest64 claimsBytes envelope true with
  | error e => simp [hr, bind, Except.bind] at hacc
  | ok res0 =>
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hacc
    subst hacc
    exact (verifyBoundWhirEnvelopeV2With_invariants hr).2.2.2.1

set_option maxRecDepth 2000 in
/-- **Headline Executed Transparent Option D2 `CertiWHIR v2` (`F9 04`) QROM-128 Capstone
(`verifyBoundWhirV2_transparent_qrom128_capstone`):**

Directly certifies the shipped zero-FFI pure-Lean transparent Option D2 bound verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
(`hdr.zk = false`), composing:
1. `BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound`: concrete wire & `< 500 KiB`
   size bounds, pinned Option 1A inner VK (`PinnedAggrV7Program`), canonical claim binding, compiled
   `WhirVerTables` schedule validity & `phaseTableWellFormed`, executed `verifyBoundHop4TransparentForWhirVerWith`,
   non-WHIR algebraic dominance (`< 2^-256`), Boundary 1 + Boundary 2A `safe256` reduction (zero
   `NoLeafAlias`), AND hash-only 128-bit PQ QROM-Q1 forgery bound `≤ ((Q + Nv) / 2^128)^2 < 1`;
2. `BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`: direct QROM-backend
   `Hop 4 → Hop 3` full extraction (`res.header = hdr` plus unpacked `Hop 3`
   `verifyBoundHop3TransparentForProgWith` + `verifyAirSectionTransparentWith` +
   `verifyTransparentMultiWith` acceptance outside WHIR forgery / AIR-GKR-DAG bad events);
3. `BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound`: all-9-config `safe256`
   production schedule validity, `phaseTableWellFormed`, and direct + bridged schedule soundness
   with ZERO `NoLeafAlias` hypothesis. -/
theorem verifyBoundWhirV2_transparent_qrom128_capstone
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkF : hdr.zk = false)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4QromCtxForHeader hdr evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
    let hop4Params := hop4WhirParamsForHeader hdr
    let cfg := prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
    let vkC := toCryptixDigest64 hdr.innerVkDigest64
    let clC := toCryptixDigest64 hdr.claimDigest64
    let h3C := toCryptixDigest64 hop3Vk
    let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
    -- (1) Concrete wire, pinned-VK, claim-binding, schedule & executed verifier guards
    whirHeaderV2Len ≤ envelope.size ∧
    envelope.size < whirMaxTransparentEnvelopeBytes ∧
    hdr.viaM24Bridge = false ∧
    (hdr.logN = whirProdLogN ∨ hdr.logN = whirProdM24LogN) ∧
    hdr.numCols = whirProdNumCols ∧
    hdr.saltBytes = 0 ∧
    (∃ prog : PinnedAggrV7Program,
      hdr.innerVkDigest64 = prog.vkDigest64 ∧ isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true) ∧
    (∃ clBytes,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Ix.Crypto.Blake2b512.Digest64.ofBytes? clBytes = some hdr.claimDigest64) ∧
    cfg.isValid = true ∧
    phaseTableWellFormed cfg.phaseTable ∧
    verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg hop4Params
      vkC clC h3C innerBody none = true ∧
    -- (2) Non-WHIR algebraic dominance (`< 2^-256`)
    hop4TransNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    -- (3) Boundary 1 + Boundary 2A `safe256` end-to-end reduction (ZERO `NoLeafAlias`)
    (∀ (D : WhirQromX → Option WhirQromY) (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig),
      DagEntriesSsa dag →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D) cfg hop4Params
        vkC clC h3C innerBody none = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
        WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
          (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirTransparentResult)
        (W : Fin (2 ^ (hop4Params.logNumRows - 2)) → MacroRow Goldilocks)
        (wit : AirSectionTransWitness (whirOracleOfDbFor 5 D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) hop4Params
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C none)
          (hop4WhirVerSignedPubEntriesOpt cfg vkC clC h3C none) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (hop4Params.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm cfg.phaseTable (hop4PubIoMap vkC clC h3C) cfg.memSize (steps + 1) tape = some true ∧
        (hop3Cfg.isValid = true →
          DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs →
          hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC = h3C ∧
          (ChStuckOnTape tape ∨
            ∃ hop3Env : ByteArray,
              verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
                (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC hop3Env = true)))) ∧
    -- (4) Direct QROM-backend `Hop 4 → Hop 3` full extraction (`verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`)
    (∀ (D : WhirQromX → Option WhirQromY) (res : VerifiedWhirV2Envelope),
      verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
        expectedInnerVkDigest64 claimsBytes envelope true = .ok res →
      res.header = hdr ∧
      ∀ (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig),
        DagEntriesSsa dag →
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).dagLen = dag.size →
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
        hop3Cfg.isValid = true →
        (∀ tape maxSteps,
          runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)).phaseTable
            (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64)
              (toCryptixDigest64 res.hop3VkDigest64))
            (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
          ¬ ChStuckOnTape tape) →
        (∀ tape maxSteps,
          Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs →
          runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)).phaseTable
            (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64)
              (toCryptixDigest64 res.hop3VkDigest64))
            (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
          DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
            (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) tape.dagRegs) →
        let ctxQ := hop4QromCtxForHeader res.header #[] #[]
        let cfgQ := prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)
        let vkQ := toCryptixDigest64 res.header.innerVkDigest64
        let clQ := toCryptixDigest64 res.header.claimDigest64
        let h3Q := toCryptixDigest64 res.hop3VkDigest64
        let h3P := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier)
        (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
          WhirForgeTransparentGen { ctxQ with evalPointArr := outer.zWhir, targetsArr := outer.targets }
            (fun _ : Unit => whirBody) ((), D)) ∨
        (∃ (outer : OuterAirTransparentResult)
          (W : Fin (2 ^ (ctxQ.p.logNumRows - 2)) → MacroRow Goldilocks)
          (wit : AirSectionTransWitness (whirOracleOfDbFor 5 D)
            evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfgQ.phaseTable) ctxQ.p
            (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkQ clQ h3Q none)
            (hop4WhirVerSignedPubEntriesOpt cfgQ vkQ clQ h3Q none) outer)
          (den0 : GoldilocksExt5)
          (chain : GkrTransChain 0 (gkrLayerSchedule (ctxQ.p.logNumRows + 2)).toList
            #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
          BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
        (hop3VkDigest64 h3P vkQ = h3Q ∧
          ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
            verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg h3P vkQ clQ hop3Env = true ∧
            unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
            verifyAirSectionTransparentWith blake2bWhirOracle h3P
              (hop3PubIoBytes vkQ clQ) (hop3SignedPubEntries hop3Cfg vkQ clQ) airSection = some outer ∧
            extractWhirRoot0 whirBody = some outer.root0 ∧
            Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle h3P
              outer.zWhir outer.targets whirBody = true)) ∧
    -- (5) Unified hash-only 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    -- (6) All-9-config `safe256` production schedule soundness (`all_prodWhirVerConfigs_safe256_schedule_sound`)
    (∀ (viaBridge : Bool) (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset),
      let c := prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)
      c.isValid = true ∧ phaseTableWellFormed c.phaseTable) := by
  have hs := verifyBoundWhirEnvelopeV2Bytes_transparent_sound hacc hzkF evalPointArr targetsArr
    hAdvU hψ0 hNv hN proofOf
  have hdecHdr := decode_eq_of_verifyBoundWhirEnvelopeV2Bytes hacc
  obtain ⟨hge, hlt, hbrF, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, htrAcc,
    hnonWhir, hb12, hqLe, hqLt⟩ := hs
  refine ⟨hge, hlt, hbrF, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, htrAcc,
    hnonWhir, hb12, ?_, hqLe, hqLt, all_prodWhirVerConfigs_safe256_schedule_sound.1⟩
  intro D res haccQ
  have hdecQ := (verifyBoundWhirEnvelopeV2With_invariants haccQ).2.2.2.1
  rw [hdecHdr] at hdecQ
  injection hdecQ with hhdrEq
  have hresHdr : res.header = hdr := hhdrEq.symm
  have hresZkF : res.header.zk = false := by rw [hresHdr]; exact hzkF
  exact ⟨hresHdr, fun dag hop3Cfg hSsa hLen hDig h3Val hNoStuck hDagSpec =>
    verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3 haccQ hresZkF
      dag hop3Cfg hSsa hLen hDig h3Val hNoStuck hDagSpec⟩

set_option maxRecDepth 2000 in
/-- **Headline Executed Hiding Option D2 `CertiWHIR v2` (`F9 05`) QROM-128 & HVZK Capstone
(`verifyBoundWhirV2_zk_qrom128_hvzk_capstone`):**

Directly certifies the shipped zero-FFI pure-Lean hiding Option D2 bound verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
(`hdr.zk = true`), composing:
1. `BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound`: concrete wire & `< 550 KiB`
   Option A `m_4 = 23` size/geometry guards (`hdr.logN = 23`, `hdr.numCols = 20`, `hdr.saltBytes = 64`),
   pinned Option 1A inner VK (`PinnedAggrV7Program`), canonical claim binding, compiled schedule
   validity & `phaseTableWellFormed`, executed `verifyBoundHop4ZkForWhirVerWith`, non-WHIR ZK
   algebraic dominance (`< 2^-256`), Boundary 1 + Boundary 2A `safe256` reduction covering BOTH
   direct (`Hop 4 → Hop 3`) and bridged (`Hop 4b → Hop 4a`) paths (zero `NoLeafAlias`), AND
   hash-only 128-bit PQ QROM-Q1 forgery bound `≤ ((Q + Nv) / 2^128)^2 < 1`;
2. `BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3`: direct QROM-backend
   2-hop bridged `Hop 4b ZK → Hop 4a m=24 Trans → Hop 3` reduction whenever `hdr.viaM24Bridge = true`
   (`res.header = hdr`, yielding `hop3VkDigest64`, `hop4aVkDigest64`, concrete `Hop 4a`, and `Hop 3`
   `verifyTransparentMulti` outside WHIR forgery / AIR-GKR-DAG bad events);
3. `BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`: exact full-view base-field +
   full-`2N` ZOOK MSB HVZK on the executed Option A `m_4 = 23` parameters (`tvDist = 0`,
   `1 / |Fp^5| ≤ 1 / 2^319`, `41 / |Fp^5| ≤ 1 / 2^314`, `64 B`-salt Merkle hiding `≤ 1 / 2^355`);
4. `OuterZkCompiled.V7ZkRomHvzkGuarantee` (`v7ZkRomHvzkGuarantee_holds`): genuine `Fp5Model +
   Salt64 (2^512) + Digest64` Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK. -/
theorem verifyBoundWhirV2_zk_qrom128_hvzk_capstone
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkGen (hop4QromCtxForHeader hdr evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
    let hop4aVk? :=
      if hdr.viaM24Bridge then some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk)
      else none
    let hop4Params := hop4WhirParamsForHeader hdr
    let cfg := prodWhirVerConfigFor hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier)
      (toCryptixHop4Preset hdr.preset)
    let vkC := toCryptixDigest64 hdr.innerVkDigest64
    let clC := toCryptixDigest64 hdr.claimDigest64
    let h3C := toCryptixDigest64 hop3Vk
    let h4aC? := hop4aVk?.map toCryptixDigest64
    let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
    -- (1) Concrete F9 05 wire, Option A `m_4 = 23` geometry, pinned VK, claim binding & executed verifier guards
    whirHeaderV2Len ≤ envelope.size ∧
    envelope.size < Ix.Cert.Whir.whirMaxEnvelopeBytes ∧
    hdr.logN = whirProdLogN ∧
    hdr.numCols = whirProdNumCols ∧
    hdr.saltBytes = whirZkSaltBytes ∧
    (∃ prog : PinnedAggrV7Program,
      hdr.innerVkDigest64 = prog.vkDigest64 ∧ isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true) ∧
    (∃ clBytes,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Ix.Crypto.Blake2b512.Digest64.ofBytes? clBytes = some hdr.claimDigest64) ∧
    cfg.isValid = true ∧
    phaseTableWellFormed cfg.phaseTable ∧
    verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle cfg hop4Params
      vkC clC h3C innerBody h4aC? = true ∧
    -- (2) Non-WHIR ZK algebraic dominance (`< 2^-256`)
    hop4ZkNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    -- (3) Boundary 1 + Boundary 2A `safe256` end-to-end reduction (direct & bridged, ZERO `NoLeafAlias`)
    (∀ (D : WhirQromX → Option WhirQromY) (dag : Array DagEntry),
      DagEntriesSsa dag →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg hop4Params
        vkC clC h3C innerBody h4aC? = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
        verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) hop4Params
          outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
        ¬ ExistsValidWhirZkWithWeightOpening D hop4Params (ctx.rcAt 0)
          outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (hop4Params.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor 5 D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) hop4Params
          (Hop4ZkMaskLayout.build hop4Params.logNumRows)
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C h4aC?)
          (hop4WhirVerSignedPubEntriesOpt cfg vkC clC h3C h4aC?) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (hop4Params.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain ∨
          ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm cfg.phaseTable (hop4PubIoMapOpt vkC clC h3C h4aC?) cfg.memSize (steps + 1) tape =
          some true ∧
        (hdr.viaM24Bridge = false →
          ∀ hop3Cfg : CoreProgramConfig, hop3Cfg.isValid = true →
            DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs →
            hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC = h3C ∧
            (ChStuckOnTape tape ∨
              ∃ hop3Env : ByteArray,
                verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
                  (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC hop3Env = true)) ∧
        (hdr.viaM24Bridge = true →
          BridgedHop4aDagSpec
            (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
            (hop4M24TransParams (toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs →
          hop4aVkDigest64 (toCryptixHop4Preset hdr.preset) vkC h3C =
            toCryptixDigest64 (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk) ∧
          (ChStuckOnTape tape ∨
            ∃ hop4aEnv : ByteArray,
              verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
                (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
                (hop4M24TransParams (toCryptixHop4Preset hdr.preset)) vkC clC h3C hop4aEnv = true)))) ∧
    -- (4) Direct QROM-backend 2-hop bridged `Hop 4b ZK → Hop 4a m=24 Trans → Hop 3` reduction
    (hdr.viaM24Bridge = true →
      ∀ (D : WhirQromX → Option WhirQromY) (res : VerifiedWhirV2Envelope),
        verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
          expectedInnerVkDigest64 claimsBytes envelope true = .ok res →
        res.header = hdr ∧
        ∀ (dag4b dag4a : Array DagEntry) (hop3Cfg : CoreProgramConfig),
          DagEntriesSsa dag4b →
          (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)).dagLen = dag4b.size →
          (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)).innerDagDigest64 = dagDigest64With blake2bWhirOracle dag4b →
          hop3Cfg.isValid = true →
          (∀ hop4aEnv : ByteArray,
            verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
              (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset))
              (hop4M24TransParams (toCryptixHop4Preset res.header.preset))
              (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64)
              (toCryptixDigest64 res.hop3VkDigest64) hop4aEnv = true →
            Nonempty (ChronWhirVerAirTrace
              (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
                (toCryptixDigest64 res.header.claimDigest64)
                (toCryptixDigest64 res.hop3VkDigest64))
              (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset)) dag4a)) →
          (∀ tape maxSteps,
            runWhirVerFsm (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset)).phaseTable
              (hop4PubIoMapOpt (toCryptixDigest64 res.header.innerVkDigest64)
                (toCryptixDigest64 res.header.claimDigest64)
                (toCryptixDigest64 res.hop3VkDigest64)
                (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
                  res.header.innerVkDigest64 res.hop3VkDigest64))))
              (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
            ¬ ChStuckOnTape tape) →
          (∀ tape maxSteps,
            runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset)).phaseTable
              (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
                (toCryptixDigest64 res.header.claimDigest64)
                (toCryptixDigest64 res.hop3VkDigest64))
              (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
            ¬ ChStuckOnTape tape) →
          (∀ tape maxSteps,
            Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs →
            runWhirVerFsm (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset)).phaseTable
              (hop4PubIoMapOpt (toCryptixDigest64 res.header.innerVkDigest64)
                (toCryptixDigest64 res.header.claimDigest64)
                (toCryptixDigest64 res.hop3VkDigest64)
                (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
                  res.header.innerVkDigest64 res.hop3VkDigest64))))
              (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
            BridgedHop4aDagSpec
              (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset))
              (hop4M24TransParams (toCryptixHop4Preset res.header.preset))
              (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64)
              (toCryptixDigest64 res.hop3VkDigest64) tape.dagRegs) →
          (∀ tape maxSteps,
            Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs →
            runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset)).phaseTable
              (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
                (toCryptixDigest64 res.header.claimDigest64)
                (toCryptixDigest64 res.hop3VkDigest64))
              (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
                (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
            DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
              (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64) tape.dagRegs) →
          let ctx4b := hop4QromCtxForHeader res.header #[] #[]
          let cfg4b := prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)
          let cfg4a := prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)
          let vkQ := toCryptixDigest64 res.header.innerVkDigest64
          let clQ := toCryptixDigest64 res.header.claimDigest64
          let h3Q := toCryptixDigest64 res.hop3VkDigest64
          let h4aQ := toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
            res.header.innerVkDigest64 res.hop3VkDigest64)
          let h3P := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier)
          let preC := toCryptixHop4Preset res.header.preset
          (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
            verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) ctx4b.p
              outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
            ¬ ExistsValidWhirZkWithWeightOpening D ctx4b.p (ctx4b.rcAt 0)
              outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
          (∃ (outer : OuterAirZkResult)
            (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
            (gMask : Nat → Fp5Model)
            (wit : AirSectionZkWitness (whirOracleOfDbFor 5 D)
              evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4b.phaseTable) ctx4b.p
              (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
              (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkQ clQ h3Q (some h4aQ))
              (hop4WhirVerSignedPubEntriesOpt cfg4b vkQ clQ h3Q (some h4aQ)) outer)
            (y0 vDen0 : GoldilocksExt5)
            (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
              #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
            BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain ∨
              ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag4b) ∨
          (hop3VkDigest64 h3P vkQ = h3Q ∧
            hop4aVkDigest64 preC vkQ h3Q = h4aQ ∧
            (∃ hop4aEnv : ByteArray,
              verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
                (hop4M24TransParams preC) vkQ clQ h3Q hop4aEnv = true) ∧
            ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
              Cryptix.CertiWHIR.verifyTransparentMulti h3P zWhir targets hop3Body = true)) ∧
    -- (5) Unified hash-only 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeZkGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    -- (6) Executed Option A `m_4 = 23` full-view ZOOK MSB HVZK (`verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`)
    (∀ {RestView : Type} [Fintype RestView]
      {N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (_hN : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 521 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 521, xs i ≠ 0)
      {xsHalf : Fin 260 → GoldilocksField} (_hxsH : Function.Injective xsHalf)
      (_hnzH : ∀ i : Fin 260, xsHalf i ≠ 0) (_hanti : ∀ i j : Fin 260, xsHalf i ≠ -xsHalf j)
      (wTarget : Fin (2 * 2 ^ 23) → Fp5Model)
      (_hwLo : ∀ j : Fin (2 * 2 ^ 23), 2 ^ 23 ≤ j.val → wTarget j = 0)
      (tW γ : Fp5Model)
      (_htW : tW = ∑ c : Fin 20, γ ^ c.val *
        ∑ a : Fin (2 ^ 23), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
      {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ)
      (rows : Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (SaltedMerkleAns (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true ∧
      tvDist
        (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
        (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 ∧
      ((41 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
      |realSaltedMerkleGame depth rows opened D -
        idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355) ∧
    -- (7) Genuine `Fp5Model + Salt64 (2^512) + Digest64` Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK
    V7ZkRomHvzkGuarantee := by
  have hs := verifyBoundWhirEnvelopeV2Bytes_zk_sound hacc hzkT evalPointArr targetsArr
    hAdvU hψ0 hNv hN proofOf
  have hdecHdr := decode_eq_of_verifyBoundWhirEnvelopeV2Bytes hacc
  obtain ⟨hge, hlt, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, hzkAcc,
    hnonWhir, hb12, hqLe, hqLt⟩ := hs
  refine ⟨hge, hlt, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, hzkAcc,
    hnonWhir, hb12, ?_, hqLe, hqLt, ?_, v7ZkRomHvzkGuarantee_holds⟩
  · intro hbrT D res haccQ
    have hdecQ := (verifyBoundWhirEnvelopeV2With_invariants haccQ).2.2.2.1
    rw [hdecHdr] at hdecQ
    injection hdecQ with hhdrEq
    have hresHdr : res.header = hdr := hhdrEq.symm
    have hresZkT : res.header.zk = true := by rw [hresHdr]; exact hzkT
    have hresBrT : res.header.viaM24Bridge = true := by rw [hresHdr]; exact hbrT
    exact ⟨hresHdr, fun dag4b dag4a hop3Cfg hSsa4b hLen4b hDig4b h3Val hExt4a hNoSt4b hNoSt4a hD4b hD4a =>
      verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3 haccQ hresZkT hresBrT
        dag4b dag4a hop3Cfg hSsa4b hLen4b hDig4b h3Val hExt4a hNoSt4b hNoSt4a hD4b hD4a⟩
  · intro _ _ _ _ _ _ _ _ _ hN_RO fs _ hxs hnz _ hxsH hnzH hanti wTarget hwLo tW γ htW _ hρ
      round1ToR depth rows opened D hD
    have hhv := verifyBoundWhirEnvelopeV2Bytes_zk_hvzk hacc hzkT hN_RO fs hxs hnz hxsH hnzH hanti
      wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
    exact ⟨hhv.2.2.1, hhv.2.2.2.1, hhv.2.2.2.2.1, hhv.2.2.2.2.2.1, hhv.2.2.2.2.2.2⟩

/-! ## 4. Abstract Conditional Adaptive-Tree QROM Lifting Lemma -/

/-- **Abstract Conditional Adaptive-Tree 128-Bit QROM-Q1 Lifting Lemma
(`verifyEp1ClaimTiling2_v7_qrom128_conditional`):**

Wraps `RelativizedQrom.v7_adaptive_multihop_qrom_128` directly with zero dead collision/target
binders and contrapositive `hval` polarity (`Accepts s → extractNode s.2 n = some w → ¬ ValidW w →
∃ i t, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧ ¬ doomed i t`).

**Honest scope:** abstract conditional adaptive-tree QROM lifting lemma parameterized by
`RbrSound`, `DynamicTreeResolveAccounted`, `hex`, and `hval` — NOT an unconditional concrete
byte-verifier soundness capstone. -/
theorem verifyEp1ClaimTiling2_v7_qrom128_conditional
    {Msg : Type} {Chal : ℕ → Type} [∀ i, Fintype (Chal i)]
    {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr)
    (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (P : Chal i → Prop) (e : ℝ),
      FractionLE P e → FractionLE (fun y => P (extractChal i y)) e)
    {VU : X → Y → QState W → QState W}
    (hVU : ∀ x u, IsUnitary (VU x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle VU)
    {Q : ℕ} (bq : V7VerifierQueryBudget)
    (hN : Q + bq.total ≤ 2 ^ 128)
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : COState (X × W) X Y → Node) (d : ℕ)
    (Accepts : COState (X × W) X Y → Prop)
    (hTreeAcc : ∀ s, Accepts s → DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d)
    (hex : ∀ D n, (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true)
    (hval : ∀ s, Accepts s → ∀ n w, extractNode s.2 n = some w → ¬ ValidW w →
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧
        DbSupports decodeChal extractChal s.2 t ∧ ¬ doomed i t)
    [DecidablePred (fun s : COState (X × W) X Y =>
      Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
        t.AllValid ValidW)] :
    measProb (fun s : COState (X × W) X Y =>
        Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
          t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb (fun s : COState (X × W) X Y =>
        Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
          t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) < 1 :=
  v7_adaptive_multihop_qrom_128
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract
    hVU alg hO bq hN
    extractNode childrenOf queriesOf ValidW rootOf d Accepts hTreeAcc hex hval

/-! ## 5. Retired Protocol `v6` (`Fp^3 + BLAKE3`) Explicit-Premise Terminal ROM Companions -/

/-- **Retired Protocol `v6` (`Fp^3 + BLAKE3`) Transparent Terminal ROM Companion
(`legacyV6_verifyEp1ClaimTiling2_terminalSound_transparent`):**

Explicit-premise classical 124-bit ROM soundness over the retired Protocol `v6` (`Fp^3 + BLAKE3`)
4-hop `lean-tiling2-v1` Mode `0x03` verifier `verifyEp1ClaimTiling2Profile` (with all open
`outerKeyCheckPinnedVk`/`decodeKey`/`toSystem`/`fixedTraceOk`/`fixedRoot` premises honestly exposed
at top level, and NO Protocol `v7` / QROM-128 claim). -/
theorem legacyV6_verifyEp1ClaimTiling2_terminalSound_transparent
    (p : Ep1Mode03Profile) (hp : p.isZk = false) (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile p bs = true)
    (vkBytes claimBytes compactBytes : ByteArray)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerKeyCheckPinnedVk p.tiling2PresetName vkBytes = true)
    (k : Key) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P, outerProfileStrict false p.tiling2PresetName = some P ∧
      P.verifyCompactSingleBytes vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      OuterSoundImportedBits124 P vkBytes k sys T := by
  obtain ⟨vk', cl', cp', hdec', -, -, -, hacc, -⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 p bs h
  rw [hdec] at hdec'
  injection hdec' with hpair
  cases hpair
  rw [hp] at hacc
  exact outerVerify_strict_sound_pinnedVk_bits_124 hacc hk hkey hsys hT hRoot

/-- **Retired Protocol `v6` (`Fp^3 + BLAKE3`) Hiding Terminal ROM + Legacy `Fp^3 + Salt32` HVZK Companion
(`legacyV6_verifyEp1ClaimTiling2_terminalSound_zk`):**

Explicit-premise classical 123.7-bit ROM soundness + `V6Fp3RomHvzkLegacyBundle` (`Fp^3 + Salt32`)
over the retired Protocol `v6` 4-hop `.zk` verifier `verifyEp1ClaimTiling2Profile .zk` (with all
open `outerZkKeyCheckPinnedVk`/`fixedTraceOkZk`/`fixedRootZk` premises honestly exposed at top level,
and NO Protocol `v7` / `V7ZkRomHvzkGuarantee` mislabeling). -/
theorem legacyV6_verifyEp1ClaimTiling2_terminalSound_zk
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile .zk bs = true)
    (vkBytes claimBytes compactBytes : ByteArray)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerZkKeyCheckPinnedVk Ep1Mode03Profile.zk.tiling2PresetName vkBytes = true)
    (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : decodeZkKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    V6Fp3RomHvzkLegacyBundle ∧
    ∃ P, outerProfileStrict true Ep1Mode03Profile.zk.tiling2PresetName = some P ∧
      P.verifyCompactZkBytes vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P vkBytes k sys T := by
  obtain ⟨vk', cl', cp', hdec', -, -, -, -, hterm⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 .zk bs h
  rw [hdec] at hdec'
  injection hdec' with hpair
  cases hpair
  exact ⟨hterm.2, hterm.1.1 hk k sys T hkey hsys hT hRoot⟩

/-! ## Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_transparent

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_zk

end Ix.Cert.Aggr.RelativizedQrom
