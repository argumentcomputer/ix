import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.MultiStark.V7PureVerifierSound
import Ix.Cert.Whir.BoundVerifierSound
import Ix.Cert.Whir.EnvelopeV2Pins
import Ix.Cert.V7.Params
import MultiStark.FixedRootCircuit

set_option autoImplicit false

/-! # Executed Pure `v7` & Option D2 `CertiWHIR v2` QROM-128 / HVZK Capstones (`Ix.Cert.Aggr.V7OuterQromCapstone`)

Headline 0.6.0 executed-verifier capstones targeting the shipped pure-Lean zero-FFI verifiers
directly, with zero assumption laundering, zero `¬ WhirVerDagPushOk` disjuncts, zero `hRectBudget`
hypotheses, zero obsolete `hwLo` HVZK hypotheses, and honest separation of retired Protocol `v6`
helpers and remaining Option D2 proof boundaries:

1. **Static `FixedRootCircuit` Shape & Circuit-AST Compatibility (`fixedRootVkOk_true`, `fixedRootVkOk_specs`):**
   - Verifies in-kernel (`decide +kernel`, zero `native_decide`) that `FixedRootCircuit.fixedRootShape`
     matches the `4,096 × 2^16 = 2^28`-row, `16`-column slab, `Fp^5`, `64 B` digest, `64 B` `Salt64`,
     `qpow = 28` geometry AND binds to the `FixedRootAir` AST (`FixedRootCircuit.fixedRootShape_matches_circuitModule`).
   - **Honest scope:** static AST/shape compatibility ONLY — does NOT verify a STARK proof, authenticate
     a runtime VK commitment, or discharge `hRoot` (the circular `FixedRootProofWitness` /
     `hRoot_of_fixedRootProof` / `hRoot_zk_of_fixedRootProof` wrappers were removed).

2. **Executed Pure-Lean Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) Capstones:**
   - `verifyV7Envelope_qrom128_capstone`: targets `V7PureVerifier.verifyV7EnvelopeBytes false` directly,
     composing `verifyV7EnvelopeBytes_sound_guards`, `verifyProtocolV7Bytes_sound_guards`,
     batch-derived bounds `v7BatchBounds k.sys pb.batch.preamble` (`PreOk` + `RowBudgetOk` covering
     multi-claim shards and long claims), and Wave F4b's **unconditional** contractive multi-arity
     (`mla ∈ {3, 4}, lfp = 8`) 128-bit PQ QROM-Q1 soundness
     (`verifyProtocolV7Bytes_qrom128_multi_conditional_uncond` — **ZERO `hRectBudget` hypothesis!**).
   - `verifyV7ZkEnvelope_hvzk_capstone`: targets `V7PureVerifier.verifyV7EnvelopeBytes true` directly,
     composing `verifyV7ZkEnvelopeBytes_sound_guards`, `verifyProtocolV7ZkBytes_sound_guards`
     (including `Stark.minZkLogDegree ≤ k.hidingParams.minLogDegree`), and genuine shipped
     unindexed-leaf `Fp5Model + Salt64 (2^512) + Digest64` ROM HVZK (`V7ZkRomHvzkGuarantee`, zero
     retired `v6` `Fp^3 + Salt32` or obsolete `hwLo` assumptions).

3. **Executed Option D2 `CertiWHIR v2` Bound Verifier Capstones (`F9 04` & `F9 05`):**
   - `verifyBoundWhirV2_transparent_qrom128_capstone`: targets `BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
     (`F9 04`), cleanly separating the concrete `blake2bWhirOracle` executed-bytes verdict from the
     idealized QROM `qromWhirVerHop4Backend D 5` extraction (`Hop 4 → Hop 3`, **ZERO `NoLeafAlias`**,
     **ZERO `¬ WhirVerDagPushOk`**, and **ZERO `hNoStuck`**), paired with `< 2^-256` non-WHIR
     dominance, the 128-bit PQ QROM-Q1 forgery bound, and all-9-config `safe256` + `checkDagPushSafe`
     production schedule soundness.
   - `verifyBoundWhirV2_zk_qrom128_hvzk_capstone`: targets `BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
     (`F9 05`), cleanly separating the concrete `blake2bWhirOracle` executed-bytes verdict from the
     idealized QROM `qromWhirVerHop4Backend D 5` extraction via Wave H3a's live `F9 05`
     `prod_hop4_m23_zk_qrom_128_end_to_end_soundness` (`WhirForgeZkWithWeightGen` under
     `runVerifierInQromGenWithWeight`, **ZERO `¬ WhirVerDagPushOk`**, direct `Hop 4 → Hop 3` and
     bridged `Hop 4b → Hop 4a`), plus an independent QROM-relativized `Hop 4a` (`m = 24` transparent)
     extraction & 128-bit PQ QROM-Q1 bound with its own explicit WHIR-forgery and bad-transcript
     disjuncts (**ZERO `¬ WhirVerDagPushOk`**, zero deterministic zero-error Hop-4a extraction
     assumption), Option A `m_4 = 23` `hwLo`-free unindexed-salt `verifyWhirZkWithWeightWith` HVZK
     (both `msbCoord ≠ 0` and `msbCoord = 0`), and `V7ZkRomHvzkGuarantee`.

4. **Abstract Conditional Adaptive-Tree QROM Lifting Lemma (`verifyEp1ClaimTiling2_v7_qrom128_conditional`):**
   - Cleanly matches `RelativizedQrom.v7_adaptive_multihop_qrom_128` (zero dead collision/target
     binders, contrapositive `hval` polarity). Clearly documented as an abstract conditional lifting
     lemma, NOT an unconditional concrete verifier capstone.

5. **Retired Protocol `v6` (`Fp^3 + BLAKE3`) Companions (`legacyV6_verifyEp1ClaimTiling2_terminalSound_{transparent,zk}`):**
   - Honestly labeled as retired Protocol `v6` (`Fp^3 + BLAKE3`) classical ROM soundness (and
     `V6Fp3RomHvzkLegacyBundle` for `.zk`), with zero Protocol `v7` / QROM-128 mislabeling.

### Honest Remaining Option D2 Proof Boundaries
- **`Hop3Rom` Phase 3 refinement:** proving the compiled `Hop 3` Micro-VM ROM accepts only valid
  inner `aggregation-v7*` `BatchVerifierV7` proofs (discharging `hProgSound` in
  `TraceExtract.hop3_qrom_end_to_end_soundness`) remains open.
- **Adaptive `ctx`:** the QROM forgery probability theorems quantify over fixed `(evalPointArr, targetsArr, em)`,
  whereas the outer AIR verifier extracts adaptive `(outer.zWhir, outer.targetsExt, outer.extraMask)`
  from the transcript.
- **`Hop 2.5` circuit refinement:** `BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest`
  proves exact bit-for-bit `u32`-word binding & digest injectivity from `innerClaimsBytes` into
  `narrowClaimsBytes` and `hdr.claimDigest64`; proving `FixedHopV7Full::verify_root` circuit-to-inner-`aggregation-v7-{a,c}`
  refinement remains open.
- **Computational hash collisions & concrete-vs-QROM gap:** `BadWhirVerDagHash` / `BadCoreRomHash`
  are quantified explicitly alongside algebraic `Fp^5` errors (`< 2^-256`), and concrete `blake2bWhirOracle`
  execution (`hacc`) is explicitly separated from the idealized compressed-oracle QROM experiment (`D`).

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
open Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.WhirZkWithWeight Cryptix.CertiWHIR.Qrom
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
2. `V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards` & `v7BatchPreambleOkWith_within_v7BatchBounds`:
   key admissibility, Stage-1 pinning (`pinningOkV7 false k.sys = true`), ROM policy
   (`hasForbiddenMemseg = false`), `1 ≤ shards ≤ 4096`, canonical shard-claim concatenation `= expected`,
   AND actual batch coverage `PreOk k.sys B pb.batch.preamble ∧ RowBudgetOk k.sys B pb.batch.preamble`
   under batch-derived bounds `B := v7BatchBounds k.sys pb.batch.preamble` (covering multi-claim shards
   `h.claims.size > 1` and long claims `c.size > lenKey`);
3. `V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`: **ZERO `hRectBudget`
   hypothesis** (rectangular item×len budget discharged unconditionally by
   `v7BatchPreambleOkWith_rectBudget`), contractive multi-arity (`mla ∈ {3, 4}, lfp = 8`) `CDHZ25`
   branch dispatch (`lb=3 q≥187`, `lb=4 q≥142`, or `v7Ep1Q136MultiFriParams`), and Zhandry
   compressed-oracle 128-bit PQ QROM-Q1 forgery bound
   `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2^128)^2 < 1`.

**Honest scope:**
- The byte-to-IOP compressed-oracle bridge `(decodeChal, extractChal, hExtract, obs, hObs, hForge)`
  is an explicit conditional interface connecting the concrete `BLAKE2b-512` verifier event `Forge`
  to the idealized compressed-oracle flip/collision event on `v7SdoomedForSys`. -/
theorem verifyV7Envelope_qrom128_capstone
    {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ())
    {k : DecodedV7Key} (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof
      Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof}
    (hpb : decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb)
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
        k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    let B := v7BatchBounds k.sys pb.batch.preamble
    -- (1) Concrete envelope framing, VK/claim digest binding, batch-bounds coverage & executed verifier guards
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    PreOk k.sys B pb.batch.preamble ∧
    RowBudgetOk k.sys B pb.batch.preamble ∧
    (∃ (hdr : Ix.Cert.V7.V7Header) (expected : Array (Array Goldilocks)),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = false ∧
      hdr.extDegree = .fp5 ∧
      hdr.saltBytes = 0 ∧
      decodeClaims claimsBytes = some expected ∧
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
  obtain ⟨_, k2, expected2, pb2, hvk2, hcl2, hpb2, _, _, _, _, _, _, _, _, hadm, hpin, hnoForb,
    _, _, hpreOk, hshPos, hshLe, _, _, _, _, _, hclFold, _, _⟩ :=
    verifyProtocolV7Bytes_sound_guards hbody
  rw [hvk] at hvk2
  injection hvk2 with hk2Eq
  subst hk2Eq
  rw [hcl'] at hcl2
  injection hcl2 with hexpEq
  subst hexpEq
  rw [hpb] at hpb2
  injection hpb2 with hpbEq
  subst hpbEq
  obtain ⟨_, hpreB, hrowB, hbranch, hqLe, hqLt⟩ :=
    verifyProtocolV7Bytes_qrom128_multi_conditional_uncond hbody hvk hpb V hfslots hslots
      hwidth r decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge
  exact ⟨hge, hle, hpreB, hrowB,
    ⟨hdr, expected, hdecHdr, hzkF, hext5, hsalt0, hcl', hvkEq, hclEq, hfriEq,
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
2. `V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards` & `decodeV7ZkKeyWith_sound_guards`:
   layout-9 ZK key guards (`8 ≤ randomizerWidth`, `Stark.minZkLogDegree ≤ minLogDegree ≤ v7MaxLogDegree`,
   `meetsCdhz25FloorFri 0`, `pinningOkV7 true`, `hasForbiddenMemseg = false`), `1 ≤ shards ≤ 4096`,
   and canonical shard-claim concatenation `= expected`;
3. `OuterZkCompiled.V7ZkRomHvzkGuarantee` (`v7ZkRomHvzkGuarantee_holds`): genuine shipped
   unindexed-leaf (`UnindexedSaltedAns`) `Fp5Model + Salt64 (2^512) + Digest64` Protocol `v7-zk`
   and live `hwLo`-free Option D2 `WHIR-ZK` (`verifyWhirZkWithWeightWith`) ROM HVZK, completely
   free of retired `v6` `Fp^3 + Salt32` or obsolete `hwLo` assumptions. -/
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
      Stark.minZkLogDegree k.sys.fri.numQueries 5 k.sys.fri.maxLogArity ≤ k.hidingParams.minLogDegree ∧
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
    -- (2) Genuine shipped unindexed-leaf `Fp5Model + Salt64 (2^512) + Digest64` Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK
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
  have hminGe := (decodeV7ZkKeyWith_sound_guards hvk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hge, hle,
    ⟨hdr, k, expected, pb, hdecHdr, hzkT, hext5, hfix, hsalt64, hvk, hcl, hpb, hvkEq, hclEq,
      hfriEq, hrandW, hminGe, hminLe, hcdhz, hpin, hnoForb, hpreOk, hshPos, hshLe, hclFold, hbody⟩,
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

/-- Exact Path I `m = 24` transparent `Hop 4a` QROM context matching
`hop4M24TransParams (toCryptixHop4Preset preset)`. -/
def hop4aM24QromCtxForPreset (preset : Ix.Cert.Whir.Hop4Preset)
    (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  match preset with
  | .v7J    => Cryptix.CertiWHIR.Qrom.hop4V7JM24TransCtx evalPointArr targetsArr
  | .cdhz25 => Cryptix.CertiWHIR.Qrom.hop4Cdhz25M24TransCtx evalPointArr targetsArr

private theorem hop4aM24QromCtxForPreset_p (preset : Ix.Cert.Whir.Hop4Preset)
    (e t : Array GoldilocksExt5) :
    (hop4aM24QromCtxForPreset preset e t).p = hop4M24TransParams (toCryptixHop4Preset preset) := by
  cases preset <;> rfl

private theorem hop4aM24QromCtxForPreset_numRounds (preset : Ix.Cert.Whir.Hop4Preset)
    (e t : Array GoldilocksExt5) :
    (hop4aM24QromCtxForPreset preset e t).numRounds = 5 := by
  cases preset <;> rfl

private theorem hop4aM24QromCtxForPreset_mode (preset : Ix.Cert.Whir.Hop4Preset)
    (e t : Array GoldilocksExt5) :
    (hop4aM24QromCtxForPreset preset e t).p.mode = .transparent := by
  cases preset <;> rfl

private theorem hop4aM24QromCtxForPreset_ok (preset : Ix.Cert.Whir.Hop4Preset)
    (e t : Array GoldilocksExt5) :
    (hop4aM24QromCtxForPreset preset e t).OK := by
  cases preset
  · exact Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM24TransCtx_ok e t
  · exact Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M24TransCtx_ok e t

private theorem hop4aM24QromCtxForPreset_logNumRows (preset : Ix.Cert.Whir.Hop4Preset)
    (e t : Array GoldilocksExt5) :
    (hop4aM24QromCtxForPreset preset e t).p.logNumRows = 24 := by
  cases preset <;> rfl

set_option maxRecDepth 2000 in
/-- **Headline Executed Transparent Option D2 `CertiWHIR v2` (`F9 04`) QROM-128 Capstone
(`verifyBoundWhirV2_transparent_qrom128_capstone`):**

Directly certifies the shipped zero-FFI pure-Lean transparent Option D2 bound verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
(`hdr.zk = false`), cleanly separating concrete `blake2bWhirOracle` execution from the idealized
QROM-oracle experiment:
1. **Concrete `blake2bWhirOracle` verdict (`hacc`):** wire & `< 512,000 B` size cap, geometry
   (`logN ∈ {23, 24}`, `numCols = 20`, `saltBytes = 0`, `viaM24Bridge = false`), pinned Option 1A
   inner VK (`PinnedAggrV7Program`), canonical claim binding, compiled `WhirVerTables` schedule
   validity & `phaseTableWellFormed`, and executed
   `verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle ... = true`;
2. **Non-WHIR algebraic dominance:** `hop4TransNonWhirError hop4Params.logNumRows < 2^-256`;
3. **Idealized QROM-oracle `Hop 4 → Hop 3` extraction (distinct from concrete `blake2bWhirOracle`
   `hacc`, ZERO `NoLeafAlias`, ZERO `¬ WhirVerDagPushOk`, ZERO `hNoStuck`):** for any QROM
   database `D` accepted by `verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` on the same
   inputs, certifies `res.header = hdr` AND (for any SSA DAG `dag` with `DagOutputsOutside dag 16 349`)
   either (i) `WhirForgeTransparentGen`, (ii) `BadWhirVerAirTransTranscript`, OR (iii) concrete
   `WhirVerAir` FSM execution (`DagSatisfied dag tape.dagRegs ∧ runWhirVerFsm ... = some true`) which
   under `hop3Cfg.isValid = true` and `DirectHop3DagSpec` certifies `hop3VkDigest64 = h3C` and either
   `ChStuckOnTape tape` or concrete unpacked `Hop 3` acceptance
   (`verifyBoundHop3TransparentForProgWith` + `unpackAirEnvelope` + `verifyAirSectionTransparentWith`
   + `extractWhirRoot0` + `verifyTransparentMultiWith`);
4. **Unified hash-only 128-bit PQ QROM-Q1 forgery bound:** `≤ ((Q + Nv) / 2^128)^2 < 1`;
5. **All-9-config `safe256` + `checkDagPushSafe` production schedule soundness.** -/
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
    let h3P := hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)
    let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
    -- (1) Concrete `blake2bWhirOracle` wire, pinned-VK, claim-binding, schedule & executed verifier guards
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
    -- (3) Idealized QROM-oracle `Hop 4 → Hop 3` extraction (distinct from concrete `hacc`, ZERO `¬ WhirVerDagPushOk`)
    (∀ (D : WhirQromX → Option WhirQromY) (res : VerifiedWhirV2Envelope),
      verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
        expectedInnerVkDigest64 claimsBytes envelope true = .ok res →
      res.header = hdr ∧
      ∀ (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig),
        DagEntriesSsa dag →
        DagOutputsOutside dag 16 349 →
        cfg.dagLen = dag.size →
        cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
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
          BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
        (∃ (tape : FsmTape) (steps : Nat),
          Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
          runWhirVerFsm cfg.phaseTable (hop4PubIoMap vkC clC h3C) cfg.memSize (steps + 1) tape = some true ∧
          (hop3Cfg.isValid = true →
            DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs →
            hop3VkDigest64 h3P vkC = h3C ∧
            (ChStuckOnTape tape ∨
              ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
                verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg h3P vkC clC hop3Env = true ∧
                unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
                verifyAirSectionTransparentWith blake2bWhirOracle h3P
                  (hop3PubIoBytes vkC clC) (hop3SignedPubEntries hop3Cfg vkC clC) airSection = some outer ∧
                extractWhirRoot0 whirBody = some outer.root0 ∧
                Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle h3P
                  outer.zWhir outer.targets whirBody = true)))) ∧
    -- (4) Unified hash-only 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    -- (5) All-9-config `safe256` + `checkDagPushSafe` production schedule soundness
    (∀ (viaBridge : Bool) (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset),
      let c := prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)
      c.isValid = true ∧ phaseTableWellFormed c.phaseTable ∧
      ∃ cert, checkDagPushSafe c.phaseTable c.memSize cert = true) := by
  have hs := verifyBoundWhirEnvelopeV2Bytes_transparent_sound hacc hzkF evalPointArr targetsArr
    hAdvU hψ0 hNv hN proofOf
  have hdecHdr := decode_eq_of_verifyBoundWhirEnvelopeV2Bytes hacc
  obtain ⟨hge, hlt, hbrF, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, htrAcc,
    hnonWhir, hb12, hqLe, hqLt⟩ := hs
  refine ⟨hge, hlt, hbrF, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, htrAcc,
    hnonWhir, ?_, hqLe, hqLt,
    fun vb t p => ⟨(all_prodWhirVerConfigs_safe256_schedule_sound.1 vb t p).1,
      (all_prodWhirVerConfigs_safe256_schedule_sound.1 vb t p).2,
      all_prodWhirVerConfigs_dagPushSafe vb t p⟩⟩
  intro D res haccQ
  obtain ⟨_, _, _, hdecQ, ⟨expectedVk, _, hvkEq, hh3Eq, hh4aEq, _, _⟩, _, _,
    ⟨_, hh4PEq, _, _, _, _⟩, _, hver⟩ := verifyBoundWhirEnvelopeV2With_invariants haccQ
  rw [hdecHdr] at hdecQ
  injection hdecQ with hhdrEq
  have hresHdr : res.header = hdr := hhdrEq.symm
  have hh3Eq' : res.hop3VkDigest64 = deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64 := by
    rw [hh3Eq, hresHdr, ← hvkEq, hresHdr]
  have hh4aNone : res.hop4aVkDigest64? = none := by
    rw [hh4aEq, hresHdr, hbrF]; rfl
  have hQromAcc : verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D)
      (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
      (hop4WhirParamsForHeader hdr)
      (toCryptixDigest64 hdr.innerVkDigest64)
      (toCryptixDigest64 hdr.claimDigest64)
      (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
      (envelope.extract whirHeaderV2Len envelope.size) none = true := by
    simpa only [hresHdr, hzkF, Bool.false_eq_true, ↓reduceIte, hh3Eq', hh4aNone, Option.map_none,
      qromWhirVerHop4Backend, Option.isSome_none, hh4PEq] using hver
  refine ⟨hresHdr, fun dag hop3Cfg hSsa hDagOut hLen hDig => ?_⟩
  rcases hb12 D dag hop3Cfg hSsa hDagOut hLen hDig hQromAcc with hForge | hBad | ⟨tape, steps, hdagSat, hrun, h3⟩
  · exact Or.inl hForge
  · exact Or.inr (Or.inl hBad)
  · right; right
    refine ⟨tape, steps, hdagSat, hrun, fun h3Val h3Dag => ?_⟩
    obtain ⟨h3Vk, h3StuckOrEnv⟩ := h3 h3Val h3Dag
    refine ⟨h3Vk, ?_⟩
    rcases h3StuckOrEnv with hStuck | ⟨hop3Env, h3Acc⟩
    · exact Or.inl hStuck
    · obtain ⟨_, _, _, _, airSection, whirBody, outer, hunp, hair, hroot, hwhir⟩ :=
        Cryptix.CertiWHIR.Exec.Hop3AirSound.verifyBoundHop3TransparentForProgWith_binds_root0_and_whir
          blake2bWhirOracle hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
          (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64) hop3Env h3Acc
      exact Or.inr ⟨hop3Env, airSection, whirBody, outer, h3Acc, hunp, hair, hroot, hwhir⟩

set_option maxRecDepth 2000 in
/-- **Headline Executed Hiding Option D2 `CertiWHIR v2` (`F9 05`) QROM-128 & HVZK Capstone
(`verifyBoundWhirV2_zk_qrom128_hvzk_capstone`):**

Directly certifies the shipped zero-FFI pure-Lean hiding Option D2 bound verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
(`hdr.zk = true`), cleanly separating concrete `blake2bWhirOracle` execution from the idealized
QROM-oracle experiments with ZERO deterministic zero-error Hop-4a extraction assumption, ZERO
`¬ WhirVerDagPushOk` disjuncts, and ZERO obsolete `hwLo` HVZK assumptions:
1. **Concrete `blake2bWhirOracle` verdict (`hacc`):** wire & `< 560,000 B` Option A `m_4 = 23`
   geometry guards (`hdr.logN = 23`, `hdr.numCols = 20`, `hdr.saltBytes = 64`), pinned Option 1A
   inner VK (`PinnedAggrV7Program`), canonical claim binding, compiled schedule validity &
   `phaseTableWellFormed`, and executed `verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle ... = true`;
2. **Outer Hop-4 / Hop-4b non-WHIR ZK algebraic dominance:** `hop4ZkNonWhirError < 2^-256`;
3. **Idealized QROM-oracle outer `Hop 4` / `Hop 4b` ZK extraction (distinct from concrete
   `blake2bWhirOracle` `hacc`, ZERO `NoLeafAlias`, ZERO `¬ WhirVerDagPushOk`, ZERO `hNoStuck`):**
   for any QROM database `D` accepted by `verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)`
   on the same inputs, certifies `res.header = hdr` and decomposes acceptance into live `F9 05`
   `WhirForgeZkWithWeightGen`, outer non-WHIR ZK `BadWhirVerAirZkTranscript`, OR concrete
   `WhirVerAir` FSM execution:
   - **Direct (`hdr.viaM24Bridge = false`):** yields `hop3VkDigest64 = h3C` and either
     `ChStuckOnTape tape` or concrete unpacked `Hop 3` acceptance;
   - **Bridged (`hdr.viaM24Bridge = true`):** yields `hop4aVkDigest64 = h4aC` and either
     `ChStuckOnTape tape` or a concrete `Hop 4a` `m = 24` transparent acceptance
     `verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle ... hop4aEnv = true`;
4. **Honest `Hop 4a` (`m = 24` transparent) QROM extraction when `hdr.viaM24Bridge = true`
   (ZERO zero-error extraction assumption, ZERO `¬ WhirVerDagPushOk`!):** proves `cfg4a.isValid = true`,
   `phaseTableWellFormed`, `checkDagPushSafe`, Hop-4a non-WHIR dominance `hop4TransNonWhirError 24 < 2^-256`,
   Hop-4a's own QROM-relativized `Hop 4a → Hop 3` extraction from
   `verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D4a)` with Hop-4a's own explicit
   `WhirForgeTransparentGen` and `BadWhirVerAirTransTranscript` disjuncts, AND Hop-4a's own unified
   hash-only 128-bit PQ QROM-Q1 forgery bound `≤ ((Q4a + Nv4a) / 2^128)^2 < 1`;
5. **Outer Hop-4 / Hop-4b live `F9 05` `WhirForgeZkWithWeightGen` 128-bit PQ QROM-Q1 forgery bound:**
   `≤ ((Q + Nv) / 2^128)^2 < 1` under `runVerifierInQromGenWithWeight`;
6. **Executed Option A `m_4 = 23` `hwLo`-free unindexed-salt `verifyWhirZkWithWeightWith` HVZK**
   (BOTH `msbCoord ≠ 0` via `verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` AND `msbCoord = 0` via
   `verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk`);
7. **Genuine shipped unindexed-leaf `Fp5Model + Salt64 (2^512) + Digest64` Protocol `v7-zk` &
   live `F9 05` Option D2 `WHIR-ZK` ROM HVZK (`V7ZkRomHvzkGuarantee`).** -/
theorem verifyBoundWhirV2_zk_qrom128_hvzk_capstone
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4QromCtxForHeader hdr evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
    let hop4aVk? :=
      if hdr.viaM24Bridge then some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk)
      else none
    let hop4Params := hop4WhirParamsForHeader hdr
    let cfg := prodWhirVerConfigFor hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier)
      (toCryptixHop4Preset hdr.preset)
    let cfg4a := prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier)
      (toCryptixHop4Preset hdr.preset)
    let vkC := toCryptixDigest64 hdr.innerVkDigest64
    let clC := toCryptixDigest64 hdr.claimDigest64
    let h3C := toCryptixDigest64 hop3Vk
    let h4aC? := hop4aVk?.map toCryptixDigest64
    let h3P := hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)
    let preC := toCryptixHop4Preset hdr.preset
    let p4a := hop4M24TransParams preC
    let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
    let ctx4a0 := hop4aM24QromCtxForPreset hdr.preset #[] #[]
    -- (1) Concrete `blake2bWhirOracle` F9 05 wire, Option A `m_4 = 23` geometry, pinned VK, claim binding & executed verifier guards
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
    -- (2) Outer Hop-4 / Hop-4b non-WHIR ZK algebraic dominance (`< 2^-256`)
    hop4ZkNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    -- (3) Idealized QROM-oracle outer `Hop 4` / `Hop 4b` ZK extraction (distinct from concrete `hacc`, ZERO `¬ WhirVerDagPushOk`)
    (∀ (D : WhirQromX → Option WhirQromY) (res : VerifiedWhirV2Envelope),
      verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
        expectedInnerVkDigest64 claimsBytes envelope true = .ok res →
      res.header = hdr ∧
      ∀ (dag : Array DagEntry),
        DagEntriesSsa dag →
        DagOutputsOutside dag 16 349 →
        cfg.dagLen = dag.size →
        cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
        (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
          WhirForgeZkWithWeightGen
            { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
            outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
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
          BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
        (∃ (tape : FsmTape) (steps : Nat),
          Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
          runWhirVerFsm cfg.phaseTable (hop4PubIoMapOpt vkC clC h3C h4aC?) cfg.memSize (steps + 1) tape =
            some true ∧
          (hdr.viaM24Bridge = false →
            ∀ hop3Cfg : CoreProgramConfig, hop3Cfg.isValid = true →
              DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs →
              hop3VkDigest64 h3P vkC = h3C ∧
              (ChStuckOnTape tape ∨
                ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
                  verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg h3P vkC clC hop3Env = true ∧
                  unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
                  verifyAirSectionTransparentWith blake2bWhirOracle h3P
                    (hop3PubIoBytes vkC clC) (hop3SignedPubEntries hop3Cfg vkC clC) airSection = some outer ∧
                  extractWhirRoot0 whirBody = some outer.root0 ∧
                  Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle h3P
                    outer.zWhir outer.targets whirBody = true)) ∧
          (hdr.viaM24Bridge = true →
            BridgedHop4aDagSpec cfg4a p4a vkC clC h3C tape.dagRegs →
            hop4aVkDigest64 preC vkC h3C =
              toCryptixDigest64 (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk) ∧
            (ChStuckOnTape tape ∨
              ∃ hop4aEnv : ByteArray,
                verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a p4a
                  vkC clC h3C hop4aEnv = true)))) ∧
    -- (4) Honest `Hop 4a` (`m = 24` transparent) QROM extraction & 128-bit PQ bound when `hdr.viaM24Bridge = true` (ZERO `¬ WhirVerDagPushOk`)
    (hdr.viaM24Bridge = true →
      cfg4a.isValid = true ∧
      phaseTableWellFormed cfg4a.phaseTable ∧
      hop4TransNonWhirError p4a.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
      (∀ (D4a : WhirQromX → Option WhirQromY) (dag4a : Array DagEntry)
        (hop3Cfg : CoreProgramConfig) (hop4aEnv : ByteArray),
        DagEntriesSsa dag4a →
        DagOutputsOutside dag4a 16 349 →
        cfg4a.dagLen = dag4a.size →
        cfg4a.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag4a →
        verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D4a) cfg4a p4a
          vkC clC h3C hop4aEnv none = true →
        (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
          WhirForgeTransparentGen { ctx4a0 with evalPointArr := outer.zWhir, targetsArr := outer.targets }
            (fun _ : Unit => whirBody) ((), D4a)) ∨
        (∃ (outer : OuterAirTransparentResult)
          (W : Fin (2 ^ (p4a.logNumRows - 2)) → MacroRow Goldilocks)
          (wit : AirSectionTransWitness (whirOracleOfDbFor 5 D4a)
            evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4a.phaseTable) p4a
            (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C none)
            (hop4WhirVerSignedPubEntriesOpt cfg4a vkC clC h3C none) outer)
          (den0 : GoldilocksExt5)
          (chain : GkrTransChain 0 (gkrLayerSchedule (p4a.logNumRows + 2)).toList
            #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
          BadWhirVerAirTransTranscript dag4a W wit den0 chain) ∨
        (∃ (tape4a : FsmTape) (steps4a : Nat),
          Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape4a.dagRegs ∧
          runWhirVerFsm cfg4a.phaseTable (hop4PubIoMap vkC clC h3C) cfg4a.memSize (steps4a + 1) tape4a =
            some true ∧
          (hop3Cfg.isValid = true →
            DirectHop3DagSpec hop3Cfg h3P vkC clC tape4a.dagRegs →
            hop3VkDigest64 h3P vkC = h3C ∧
            (ChStuckOnTape tape4a ∨
              ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
                verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg h3P vkC clC hop3Env = true ∧
                unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
                verifyAirSectionTransparentWith blake2bWhirOracle h3P
                  (hop3PubIoBytes vkC clC) (hop3SignedPubEntries hop3Cfg vkC clC) airSection = some outer ∧
                extractWhirRoot0 whirBody = some outer.root0 ∧
                Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle h3P
                  outer.zWhir outer.targets whirBody = true)))) ∧
      (∀ {W_aux4a : Type} [Fintype W_aux4a]
        (eval4a targets4a : Array GoldilocksExt5)
        {advU4a : ℕ → QState (WhirQromX × (WhirQromY × W_aux4a)) →
          QState (WhirQromX × (WhirQromY × W_aux4a))}
        (_hAdvU4a : ∀ k, IsUnitary (advU4a k))
        {ψ04a : QState (WhirQromX × (WhirQromY × W_aux4a))} (_hψ04a : IsUnitState ψ04a)
        {Q4a Nv4a : ℕ} (_hNv4a : whirVerifierQueryBound ≤ Nv4a) (_hN4a : Q4a + Nv4a ≤ 2 ^ 128)
        (proofOf4a : (WhirQromX × (WhirQromY × W_aux4a)) → ByteArray)
        [DecidablePred (WhirForgeTransparentGen (hop4aM24QromCtxForPreset hdr.preset eval4a targets4a)
          (fun s : VerState WhirQromX WhirQromY W_aux4a Nv4a => proofOf4a (verSavedAdv s)))],
        measProb
          (WhirForgeTransparentGen (hop4aM24QromCtxForPreset hdr.preset eval4a targets4a)
            (fun s : VerState WhirQromX WhirQromY W_aux4a Nv4a => proofOf4a (verSavedAdv s)))
          (runVerifierInQromGen (hop4aM24QromCtxForPreset hdr.preset eval4a targets4a)
            proofOf4a _hAdvU4a _hψ04a Q4a Nv4a) ≤
          ((Q4a + Nv4a : ℝ) / 2 ^ 128) ^ 2 ∧
        measProb
          (WhirForgeTransparentGen (hop4aM24QromCtxForPreset hdr.preset eval4a targets4a)
            (fun s : VerState WhirQromX WhirQromY W_aux4a Nv4a => proofOf4a (verSavedAdv s)))
          (runVerifierInQromGen (hop4aM24QromCtxForPreset hdr.preset eval4a targets4a)
            proofOf4a _hAdvU4a _hψ04a Q4a Nv4a) < (1 : ℝ))) ∧
    -- (5) Outer Hop-4 / Hop-4b live `F9 05` `WhirForgeZkWithWeightGen` 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    -- (6) Executed Option A `m_4 = 23` `hwLo`-free unindexed-salt `verifyWhirZkWithWeightWith` HVZK (`msbCoord ≠ 0` & `msbCoord = 0`)
    ((∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN_RO : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 520 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 520, xs i ≠ 0)
      {msbCoord : Fp5Model} (_hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ)
      (rows : Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
      hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true ∧
      (∀ evalPoint : Fin 23 → Fp5Model,
        SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR) = 0) ∧
      unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
              msbWeights γ ρ round1ToR)) ≤ 1 / (2 : ℝ) ^ 315 ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354) ∧
     (∀ {RestView : Type} [Fintype RestView]
      {S N_RO : ℕ} {Row Digest : Type}
      [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
      (hSb : S ≤ 2 ^ 11) (_hN_RO : N_RO ≤ 2 ^ 128)
      (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
      {xs : Fin 520 → GoldilocksField} (_hxs : Function.Injective xs) (_hnz : ∀ i : Fin 520, xs i ≠ 0)
      (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
      (targets : Fin 20 → Fp5Model)
      (_htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
      (γ : Fp5Model) {ρ : Fp5Model} (_hρ : ρ ≠ 0)
      (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
      (depth : ℕ)
      (rows : Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row)
      (opened : Finset (Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)))
      (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
          Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
        OracleComp (UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
      (_hD : ∀ v, (D v).QueryBound N_RO),
      let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
          round1ToR) = 0 ∧
      |realUnindexedMerkleGame depth rows opened D -
        idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354)) ∧
    -- (7) Genuine shipped unindexed-leaf `Fp5Model + Salt64 (2^512) + Digest64` Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK
    V7ZkRomHvzkGuarantee := by
  have hs := verifyBoundWhirEnvelopeV2Bytes_zk_sound hacc hzkT evalPointArr targetsArr em
    hAdvU hψ0 hNv hN proofOf
  have hdecHdr := decode_eq_of_verifyBoundWhirEnvelopeV2Bytes hacc
  obtain ⟨hge, hlt, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, hzkAcc,
    hnonWhir, hb12, hqLe, hqLt⟩ := hs
  refine ⟨hge, hlt, hlogN, hcols, hsalt, hpin, hcl, hcfgVal, hphWf, hzkAcc,
    hnonWhir, ?_, ?_, hqLe, hqLt, ⟨?_, ?_⟩, v7ZkRomHvzkGuarantee_holds⟩
  · intro D res haccQ
    obtain ⟨_, _, _, hdecQ, ⟨expectedVk, _, hvkEq, hh3Eq, hh4aEq, _, _⟩, _, _,
      ⟨_, hh4PEq, _, _, _, _⟩, _, hver⟩ := verifyBoundWhirEnvelopeV2With_invariants haccQ
    rw [hdecHdr] at hdecQ
    injection hdecQ with hhdrEq
    have hresHdr : res.header = hdr := hhdrEq.symm
    have hh3Eq' : res.hop3VkDigest64 = deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64 := by
      rw [hh3Eq, hresHdr, ← hvkEq, hresHdr]
    have hh4aEq' : res.hop4aVkDigest64? =
        (if hdr.viaM24Bridge then
           some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64
             (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
         else none) := by
      rw [hh4aEq, hresHdr, ← hvkEq, hresHdr, hh3Eq']
    have hQromAcc : verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D)
        (prodWhirVerConfigFor hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier)
          (toCryptixHop4Preset hdr.preset))
        (hop4WhirParamsForHeader hdr)
        (toCryptixDigest64 hdr.innerVkDigest64)
        (toCryptixDigest64 hdr.claimDigest64)
        (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
        (envelope.extract whirHeaderV2Len envelope.size)
        ((if hdr.viaM24Bridge then
            some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64
              (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
          else none).map toCryptixDigest64) = true := by
      have hver' := hver
      simp only [hresHdr, hzkT, ↓reduceIte, hh3Eq', hh4aEq', hh4PEq, qromWhirVerHop4Backend] at hver'
      cases hbr : hdr.viaM24Bridge <;>
        simpa only [hbr, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some,
          Option.isSome_none, Option.isSome_some] using hver'
    refine ⟨hresHdr, fun dag hSsa hDagOut hLen hDig => ?_⟩
    rcases hb12 D dag hSsa hDagOut hLen hDig hQromAcc with hForge | hBad | ⟨tape, steps, hdagSat, hrun, hDir, hBr⟩
    · exact Or.inl hForge
    · exact Or.inr (Or.inl hBad)
    · right; right
      refine ⟨tape, steps, hdagSat, hrun, ?_, hBr⟩
      intro hbrF hop3Cfg h3Val h3Dag
      obtain ⟨h3Vk, h3StuckOrEnv⟩ := hDir hbrF hop3Cfg h3Val h3Dag
      refine ⟨h3Vk, ?_⟩
      rcases h3StuckOrEnv with hStuck | ⟨hop3Env, h3Acc⟩
      · exact Or.inl hStuck
      · obtain ⟨_, _, _, _, airSection, whirBody, outer, hunp, hair, hroot, hwhir⟩ :=
          Cryptix.CertiWHIR.Exec.Hop3AirSound.verifyBoundHop3TransparentForProgWith_binds_root0_and_whir
            blake2bWhirOracle hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64) hop3Env h3Acc
        exact Or.inr ⟨hop3Env, airSection, whirBody, outer, h3Acc, hunp, hair, hroot, hwhir⟩
  · intro _hbrT
    have hcfg4aVal := prodWhirVerConfigFor_isValid false
      (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
    have hph4aWf := all_prodWhirVerConfigs_phaseTableWellFormed false hdr.hop3Tier hdr.preset
    have hlog4a : (hop4M24TransParams (toCryptixHop4Preset hdr.preset)).logNumRows = 24 := by
      cases hdr.preset <;> rfl
    have hnonWhir4a :
        hop4TransNonWhirError (hop4M24TransParams (toCryptixHop4Preset hdr.preset)).logNumRows <
          1 / ((2 : ℝ) ^ 128) ^ 2 := by
      rw [hlog4a]
      exact hop4TransNonWhirError_lt_two_neg_256 (by decide) (by decide)
    refine ⟨hcfg4aVal, hph4aWf, hnonWhir4a, ?_, ?_⟩
    · intro D4a dag4a hop3Cfg hop4aEnv hSsa4a hDagOut4a hLen4a hDig4a hQrom4a
      let ctx4a0 := hop4aM24QromCtxForPreset hdr.preset #[] #[]
      have hctx4aOk : ctx4a0.OK := hop4aM24QromCtxForPreset_ok hdr.preset #[] #[]
      have hctx4aP : ctx4a0.p = hop4M24TransParams (toCryptixHop4Preset hdr.preset) :=
        hop4aM24QromCtxForPreset_p hdr.preset #[] #[]
      have hctx4aR : ctx4a0.numRounds = 5 := hop4aM24QromCtxForPreset_numRounds hdr.preset #[] #[]
      have hm274a : ctx4a0.p.logNumRows ≤ 27 := by
        rw [hop4aM24QromCtxForPreset_logNumRows]; decide
      have hcast4a : ∀ (P : WhirParams) (R : Nat),
          P = ctx4a0.p → R = ctx4a0.numRounds →
          verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor R D4a)
            (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)) P
            (toCryptixDigest64 hdr.innerVkDigest64)
            (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
            hop4aEnv none = true →
          (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
            WhirForgeTransparentGen { ctx4a0 with evalPointArr := outer.zWhir, targetsArr := outer.targets }
              (fun _ : Unit => whirBody) ((), D4a)) ∨
          (∃ (outer : OuterAirTransparentResult)
            (W : Fin (2 ^ (P.logNumRows - 2)) → MacroRow Goldilocks)
            (wit : AirSectionTransWitness (whirOracleOfDbFor R D4a)
              evalWhirVerBankedAirResidual
              (evalWhirVer16LogupLeaves
                (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable)
              P
              (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt
                (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
                (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) none)
              (hop4WhirVerSignedPubEntriesOpt
                (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
                (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
                (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) none) outer)
            (den0 : GoldilocksExt5)
            (chain : GkrTransChain 0 (gkrLayerSchedule (P.logNumRows + 2)).toList
              #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
            BadWhirVerAirTransTranscript dag4a W wit den0 chain) ∨
          (∃ (tape4a : FsmTape) (steps4a : Nat),
            Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape4a.dagRegs ∧
            runWhirVerFsm
              (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable
              (hop4PubIoMap (toCryptixDigest64 hdr.innerVkDigest64)
                (toCryptixDigest64 hdr.claimDigest64)
                (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)))
              (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).memSize
              (steps4a + 1) tape4a = some true) := by
        rintro _ _ rfl rfl hqa
        rcases prod_hop4_transparent_qrom_end_to_end_soundness false
            (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
            hctx4aOk hm274a dag4a hSsa4a hDagOut4a hLen4a hDig4a hqa with hF | hB | hT
        · exact Or.inl hF
        · exact Or.inr (Or.inl hB)
        · rcases hT with ⟨T⟩
          obtain ⟨tape4a, steps4a, hdagSat4a, hrun4a⟩ := chron_whirVerAir_sound T
          exact Or.inr (Or.inr ⟨tape4a, steps4a, hdagSat4a, hrun4a⟩)
      rcases hcast4a (hop4M24TransParams (toCryptixHop4Preset hdr.preset)) 5
          hctx4aP.symm hctx4aR.symm hQrom4a with hF | hB | ⟨tape4a, steps4a, hdagSat4a, hrun4a⟩
      · exact Or.inl hF
      · exact Or.inr (Or.inl hB)
      · right; right
        refine ⟨tape4a, steps4a, hdagSat4a, hrun4a, fun h3Val h3Dag => ?_⟩
        obtain ⟨h3Vk, h3StuckOrEnv⟩ :=
          prodDirect_schedule_sound (toCryptixHop3Tier hdr.hop3Tier)
            (toCryptixHop4Preset hdr.preset) h3Val h3Dag hrun4a
        refine ⟨h3Vk, ?_⟩
        rcases h3StuckOrEnv with hStuck | ⟨hop3Env, h3Acc⟩
        · exact Or.inl hStuck
        · obtain ⟨_, _, _, _, airSection, whirBody, outer, hunp, hair, hroot, hwhir⟩ :=
            Cryptix.CertiWHIR.Exec.Hop3AirSound.verifyBoundHop3TransparentForProgWith_binds_root0_and_whir
              blake2bWhirOracle hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
              (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64) hop3Env h3Acc
          exact Or.inr ⟨hop3Env, airSection, whirBody, outer, h3Acc, hunp, hair, hroot, hwhir⟩
    · intro W_aux4a _ eval4a targets4a advU4a hAdvU4a ψ04a hψ04a Q4a Nv4a hNv4a hN4a proofOf4a _
      exact qrom_soundness_whir_gen_transparent_128
        (hop4aM24QromCtxForPreset_ok hdr.preset eval4a targets4a)
        (hop4aM24QromCtxForPreset_mode hdr.preset eval4a targets4a)
        hAdvU4a hψ04a hNv4a hN4a proofOf4a
  · intro _ _ _ _ _ _ _ _ _ _ hSb hN_RO fs _ hxs hnz _ hmsb msbWeights γ _ hρ
      round1ToR depth rows opened D hD
    have hhv := verifyBoundWhirEnvelopeV2Bytes_zk_hvzk hacc hzkT hSb hN_RO fs hxs hnz hmsb
      msbWeights γ hρ round1ToR depth rows opened D hD
    exact ⟨hhv.2.2.1, hhv.2.2.2.2.1, hhv.2.2.2.2.2.2.1, hhv.2.2.2.2.2.2.2.1, hhv.2.2.2.2.2.2.2.2⟩
  · intro _ _ _ _ _ _ _ _ _ _ hSb hN_RO fs _ hxs hnz wEval msbWeights targets htargets γ _ hρ
      round1ToR depth rows opened D hD
    have hhv := verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk hacc hzkT hSb hN_RO fs hxs hnz
      wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
    exact ⟨hhv.2.2.2.1, hhv.2.2.2.2⟩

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
