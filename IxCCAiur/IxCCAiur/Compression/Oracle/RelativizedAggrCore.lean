import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.Oracle.Wb.MirrorStrictG
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.RefG.AggrSliceG
import IxCCAiur.Compression.Oracle.RefG.TranscriptG
import IxCCAiur.Compression.WireBridge.ChildPolicy
import IxCCAiur.Compression.WireBridge.StrictGap
import IxCCAiur.Compression.Refine.EndToEnd.RelativizedAggrCapstone
import Ix.Cert.Aggr.RelativizedRomSetup
import CryptixProofs.CertiFRI.P3.ByteTranscript

/-! # Core Post-Setup Relativized-ROM Soundness for Oracle-Gated `ix_aggr^O` (`Oracle.RelativizedAggrCore`)

Proves `Ix.Cert.Aggr.RelativizedRomSetup.RelativizedAfter` against `twoKeySetup` and constructs
`Refine.EndToEnd.RelativizedAggrCapstone.RelativizedAggrObligation` together with 123-bit,
arbitrary-depth, depth-independent PCD soundness (with zero `ChildKnowledgeAfter` and zero
existential verifier witness) for the **oracle-gated Protocol `v6` (`Fp^3 + BLAKE3`)** aggregation
recursion system `MultiStark::ix_aggr^O` (`ObsFnGBridge.toOracleGateWorld` / `ObsFnV6 W G`), over
the concrete sequential verifier `Ix.Cert.Aggr.FixedCheckM.twoKeyEntryRecSystemWeakM`.

> **Scope boundary (oracle-gated `v6` circuits vs. concrete fixed-hash circuits):**
> This module covers oracle-gated Protocol `v6` (`Fp^3 + BLAKE3`) circuits whose in-circuit
> transcript, leaf-hash, and MMCS compression gates query the shared byte oracle `G`. It does
> **not** cover concrete fixed-hash (BLAKE3-instantiated) circuits: by
> `Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries`, no concrete fixed-hash circuit can
> unconditionally satisfy `InCircuitHashesAreOracleQueries` against a fresh random oracle.

The generic `ix_aggr^O` path is parameterized only by the static key-family checks and two
oracle-parametric callbacks (discharged externally for all `G : ByteOracleFn`):

1. `hChildWeak : ∀ G, RefineG.AggrSlice.ChildWeakBridgeG G` (child mirror acceptance to weak pinned
   verification under an arbitrary byte oracle `G`), and
2. `hAccepted : ∀ G, RefineG.AggrSlice.IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs)`
   (oracle-parametric `MultiStark::ix_aggr` vertical slice extracting `GoodG` and per-child sub-logs).

The fixed-key `aggregation-c^O` path reuses `WireBridgeG.MirrorStrict.fixedChild_pinnedWeak_of_acceptsG`,
`WireBridgeG.MirrorStrict.fixedChild_runG_pinned`, and
`Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_{fixedTrace,runGTrace}` for fixed-key IxVM
leaf children (needing neither `hChildWeak` nor `keyRowWeightsMirrorOk` on the IxVM key), and
`Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace` for recursive aggregation children.

## Honest Bad-Event Accounting & Remaining Heuristic

* **Sole remaining cryptographic heuristic:** replacing the three in-circuit Protocol `v6` oracle
  gates (`Transcript::ch_sample8`, `Pcs::leaf_hash_at`, `Mmcs::mmcs_compress`) of the oracle-gated
  program `kA^O` (`toOracleGateWorld MultiStarkSource.Aggregate.source`) with concrete keyed BLAKE3
  (`Cryptix.CertiFRI.P3.Encoding.keyedDigest`) in the shipped aggregation circuit `kA`.
* **Honest split of `OracleGateExtract` into deterministic extraction vs. probabilistic escape
  events:** the legacy `OracleGateExtract` bundles probabilistic escape conditions
  (`NoKeyCollision`, `AllowedBlobPins`, and `RefineG.Transcript.SampleBoundG G 64 cs`) inside a
  single deterministic hypothesis. To prevent probabilistic escape events from being hidden with
  zero failure probability charged, this module separates:
  - `OracleGateStructExtract`: purely deterministic AIR-to-`ObsFnV6` extraction + structural
    `FieldArgsBounded` + deterministic `< 2^40` / `entryClaimOk` / `claimLenOk` / `¬ ExternalCheck`
    bounds (`OracleGatedChildStructSideConds`);
  - `OracleGateBadEvents` / `OracleGateTraceBadEvents`: explicit probabilistic escape events
    (`¬ NoKeyCollision ∨ ¬ AllowedBlobPins ∨ ¬ SampleBoundG G 64 cs`);
  - `ixAggr_oracleGate_pcd_bits_123_explicit_badEvents` (and `_logged`): exposes
    `OracleGateBadEvents` explicitly in the event under `OracleGateStructExtract` alone; and
  - `ixAggr_oracleGate_pcd_bits_123_rom_charged` (and `_logged`): eliminates `OracleGateBadEvents`
    under explicit log coverage (`OracleGateBadEventsRomCovered`) and charges the adaptive byte-ROM
    rejection-sampling (`Q_tot^2 / 2^257`, via `sampleBoundG_not_of_covered_implies_hasTwoAllNonCan`
    and `prob_hasTwoAllNonCan_le_pow257`) and collision (`1 / 2^256 * Q_tot * (Q_tot - 1) / 2`, via
    `prob_digestCollision_le`) bounds directly on the right-hand side.
* **Explicit side conditions:** `RefineG.Transcript.SampleBoundG G 64 cs` (rejection-sampling fuel
  bound), the two-element plain-BLAKE3 collision escape `NoKeyCollision` on child key bytes against
  the setup-generated keys `setupVkA kA k` and `setupVkV kV k` (plus `AllowedBlobPins` binding the
  80-byte allowed blob to those two keys), `tensorKeyOk sys 3 = true` (discharging
  `programKeyBoundsOk` on the setup key family), `c.1.size < 2 ^ 40` and `c.2.2.size < 2 ^ 40`
  (challenger-buffer stream-size bounds for dynamic-key children), `¬ ExternalCheck cs i`
  (excluding external `aggr_dynamic_link` checks whose keys lie outside the two-key family),
  `keyHasUnsegmentedRom`, `keyRowWeightsMirrorOk` (for dynamic-key children), `entryClaimOk idxA c`
  on recursive aggregation children, `IsVmNode kA kV c` on IxVM leaves (discharged from distinct
  template encodings via `isVmNode_of_encodeKey_keyWith`), and `claimLenOk` on the child's single
  claim (e.g. `18` for aggregation and `10` for IxVM).
* **Oracle agreement via `Log.toFun`:** child completeness does not even require the parent witness's
  total oracle `G` to match `l` outside the child's logged trace; whenever the child trace is
  consistent with `G` and logged in `l` (`CallsLogged`), `l.toFun G` agrees with both `l` everywhere
  and `G` on every query made by the child verifier.

## Contents

1. **Key-family, ROS hook, and `Log.toFun` congruence helpers:** `KeyFamilyOk`, `pinnedRosAgreeHookG`,
   `isVmNode_of_encodeKey_keyWith`, `aggrNode_key_eq_setupVkA`, `oracle_eq_toFun_of_logged`, and
   `TracksQueries`-based congruence for `aggrVerifyChildBytesG`, `RunG`, `acceptsG`, and
   `verifyBatchWithFloorG`.
2. **Single-child acceptance and `OracleGatedChildExec` / `FixedAggrChildExec`:** per-child
   zero-fresh-query completeness into `twoKeyEntryRecSystemWeakM` for recursive aggregation children,
   generic IxVM leaves, and fixed-key IxVM leaves.
3. **Oracle-gated `ix_aggr^O` node relation, selector, and hint-gate bridge:**
   `OracleGatedChildSideConds`, `AllowedBlobPins`, `OracleGatedAggrWitness`, `oracleGatedAggrGood`,
   `oracleGatedAggrGoodLogged`, `OracleGatedGood`, `oracleGatedChildren`, `oracleGatedCalls`,
   `oracleGatedAggrRecSystem`, `obsFnWithHints_ixAggr_to_obsFnV6`, and
   `oracleGatedAggrGood_of_obsFnWithHints`.
4. **`RelativizedAfter`, `RelativizedAggrObligation`, and 123-bit PCD theorems:**
   `relativizedAfter_ixAggr_core`, `relativizedAfter_ixAggr_generic`,
   `relativizedAfter_ixAggr_generic_twoKeyEntry`, `relativizedAfter_ixAggr_generic_of_children`,
   `relativizedAfter_ixAggr_fixed`, `relativizedAfter_ixAggr_fixed_of_children`,
   `relativizedAfter_ixAggr_obligation`, `relativizedAfter_ixAggr_obligation_of_children`,
   `relativizedAfter_ixAggr_fixed_obligation`, `oracleGatedAggr_acceptedSound`,
   `ixAggr_oracleGate_pcd_bits_123`, `ixAggr_oracleGate_pcd_logged_bits_123`,
   `ixAggr_twoKeyEntry_pcd_bits_123`, `ixAggr_twoKeyEntry_pcd_logged_bits_123`, and direct capstone
   adapters `generic_aggr_capstone_of_oracleGate` / `fixed_aggr_capstone_of_oracleGate`.
5. **Non-vacuity witnesses and negative controls:** `oracleGate_aggr_realizable_forall_G` (realizing
   all three `v6` oracle gates for every `G : ByteOracleFn`, plus a depth-`d` post-setup
   `RelativizedAfter` chain `v6GateChainSystem` over the 256-bit `ByteAns` oracle with acceptance
   and `ValidTreeOracleConsistent` probability `1` and failure bound `1 / 2 ^ 256 < 1`),
   `setupBoundChain_nonvacuous`, `not_outcome_twoKeyEntry_{aggr,vm}_of_unlogged_query`,
   `not_relativizedAfter_of_unlogged_child_query`, `not_relativizedAfter_v6Gate_dropped_query`, and
   `not_relativized_v6GateChain`.

All declarations carry explicit binders (zero section `variable`s). Standard axioms only
(`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace Oracle.RelativizedAggrCore

open private two_le_countAllNonCan_of_two_entries from IxCCAiur.Compression.WireBridge.StrictGap

open Aiur (Value SourceValue Heap)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG RecursionEntryPure
open WireBridge (ofBytes keyRowWeightsMirrorOk keyRowWeightsMirrorOk_keyWith
  keyHasUnsegmentedRom_keyWith batchPolicyOk_keyWith keyOk_family)
open CallsLogBase
open Oracle.CallsLog
open Oracle.ObsFnGBridge
open Refine (FieldArgsBounded callBound)
open Refine.Aggr (RepIface childDec keyDigest ExternalCheck avcName
  readSystemName readClaimsName verifyBatchName loadSysName dynLinkName nextCall lastCall
  streamArg batchArg pinOf childAt checkIdx idxOf_spec wordsV wordsV_inj
  ofUInt8List_eq_ofBytes digestWordsEqNat_self WordsCanon)
open Refine.Aggr.B2M16 (allowedV64 allowedA64 b2m16Addr b2m16Prefix32 b2m16KeyDigest
  b2m16KeyDigest_canon b2m16Prefix32_of_addr_eq)
open RefineG.AggrSlice (ChildWeakBridgeG IxAggrGoodGOn GoodG CheckOkG ChildFactsG)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys)
open Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
  (isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode)
open Refine.EndToEnd.RelativizedAggrCapstone
  (RelativizedAggrObligation fixedWeakSelectorM genericWeakSelectorM
   fixed_aggr_relativizedAfter_of_obligation generic_aggr_relativizedAfter_of_obligation
   twoKeyEntryRecSystemWeakM_eq_gate)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound)
open Refine.Aggr.FixedTraversal (StaticPolicy)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec.Stark (FixedTrace fixedRootQueries)
open Cryptix.CertiFRI.Stark (Profile System)
open Cryptix.CertiFRI.P3 (Digest DomainSep Goldilocks GoldilocksExt3)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns outcome_byteMerkleRoot)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith)
open Cryptix.CertiFRI.P3.GoldilocksExt3 (starkModel)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)
open Ix.Cert.MultiStark.Pinned (aiurProfile proofMessagesBytes keyOk keyHasUnsegmentedRom
  batchPolicyOk aiurProfile_keyWith)
open Ix.Cert.MultiStark.KeyBounds (tensorKeyOk claimLenOk)
open Ix.Cert.MultiStark.FixedTables (programKeyBoundsOk)
open Ix.Cert.Aggr.Recursion
  (ByteNode RomVerifier RecSystem CallsLogged Accepts AcceptedSound accepts_of_outcome
   experiment nodeAt afterSetup LoadBounded outcome_eq_of_stays
   familyDigest familyAttempt queryBound_pairSetup)
open Ix.Cert.Aggr.RecursionPinned (twoKeySetup twoKeyGood familyIdx)
open Ix.Cert.Aggr.RecursionIx (IsAggrNode IsVmNode LeafHolds childChecks decodedChildren
  leafHolds_of_good checked_hyps)
open Ix.Cert.Aggr.RecursionDeployed (deployed_family)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk aggrEntryGate aggrEntryGate_eq_true_iff
  pruneLeaves pruneLeaves_of_leaf pruneLeaves_of_not_leaf)
open Ix.Cert.Aggr.RecursionPinnedTight (twoKeyLoad)
open Ix.Cert.Aggr.MultiStarkAggrPcd (twoKeyRecSystemWeak twoKeyTightErr_sum_bits_123_weak)
open Ix.Cert.Aggr.RelativizedRom
  (BadLog Relativized RelativizedValid OracleConsistent ValidTreeOracleConsistent
   ValidTreeCallsLogged)
open Ix.Cert.Aggr.FixedCheckM
  (computesByteVerifier_fixedCheckWeakM fixedCheckWeakM pinnedBatchCheckWeakM
   pinnedBatchCheckWeakQueries twoKeyVerifierWeakM twoKeyRecSystemWeakM
   twoKeyEntryRecSystemWeakM twoKeyWeakM_simKnowledgeSoundLoad outcome_twoKeySetup_roots
   familyDigest_encodeKey_keyWith pinnedBatchCheckWeakM_not_outcome_of_unlogged_query
   callsLogged_trans)
open Ix.Cert.Aggr.RelativizedRomSetup
  (RelativizedAfter experimentAfter experimentAfter_const outcome_experimentAfter
   resolveTreeAfter SimKnowledgeSoundDepAfterLoad simKnowledgeSoundDepAfterLoad_of_simLoad_const
   relativized_pcd_sound_afterSetup_of_sim_load
   relativized_pcd_sound_afterSetup_logged_of_sim_load
   twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
   twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123)

/-! ## Section 1: Key-Family, ROS Hook, and `Log.toFun` Congruence Helpers -/

/-- Universal weak-shape reduced-opening hook for `Oracle.CallsLog`, discharged directly from
`WireBridgeG.MirrorStrict.mirrorRosAgreeG_of_pinnedWith`. -/
theorem pinnedRosAgreeHookG (G : ByteOracleFn) : PinnedRosAgreeHookG G (fun _ => 0) :=
  fun hacc hpin hlb hlf hnq hn hsd hlay hz hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix =>
    WireBridgeG.MirrorStrict.mirrorRosAgreeG_of_pinnedWith G hacc hpin hlb hlf hnq hn hsd hlay
      hz hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix

/-- Two-key fixed-trace root setup over the `default`-committed template systems of `sysA` and
`sysV`. -/
noncomputable abbrev templateSetup (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    OracleComp ByteAns (Digest × Digest) :=
  twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV

/-- Concrete entry-gated weak two-key verifier over the `default`-committed template systems. -/
noncomputable abbrev templateVerifier (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (idxA : ℕ) : RomVerifier ByteAns ByteNode :=
  (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
    (aggrEntryGate kA kV idxA)

/-- Canonical wire encoding of the setup-generated aggregation verifying key at `k.1`. -/
noncomputable abbrev setupVkA (kA : Key) (k : Digest × Digest) : ByteArray :=
  encodeKey (keyWith kA k.1)

/-- Canonical wire encoding of the setup-generated IxVM verifying key at `k.2`. -/
noncomputable abbrev setupVkV (kV : Key) (k : Digest × Digest) : ByteArray :=
  encodeKey (keyWith kV k.2)

/-- Static key-level invariants for a deployed pinned verifying key `(vk, k, sys, T)`.
All fields automatically transfer across the entire commitment family `keyWith k d`. -/
structure KeyFamilyOk (vk : ByteArray) (k : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) : Prop where
  /-- Wire decoding of the deployed verifying key bytes. -/
  dec : decodeKey vk = some k
  /-- CertiFRI binary pinned imported key check against fixed trace `T`. -/
  chk : (aiurProfile k).keyChecksPinnedImported .binary vk T false true = true
  /-- Pinned AIR system built from `k`. -/
  sys_eq : k.toPinnedSystem = some sys
  /-- Ix pinned key admission and floor checks. -/
  key_ok : keyOk k = true
  /-- No unsegmented ROM circuits. -/
  unseg : keyHasUnsegmentedRom k = false
  /-- Tensor-challenge cap and maximum log-degree bound. -/
  tensor_ok : tensorKeyOk sys 3 = true

theorem KeyFamilyOk.decode_keyWith {vk : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (h : KeyFamilyOk vk k sys T) (d : Digest) :
    decodeKey (encodeKey (keyWith k d)) = some (keyWith k d) := by
  obtain ⟨sys', hs', -, -, -, -, -, hchk', hts⟩ := deployed_family h.dec h.chk
  cases Option.some.inj (hs'.symm.trans h.sys_eq)
  obtain ⟨hw, hck, -⟩ := checked_hyps hchk' hts
  exact Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d

theorem KeyFamilyOk.toPinnedSystem_keyWith {vk : ByteArray} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : KeyFamilyOk vk k sys T) (d : Digest) :
    (keyWith k d).toPinnedSystem = some ((sys.withFixedCommit default).withFixedCommit d) := by
  obtain ⟨sys', hs', -, -, -, -, -, hchk', hts⟩ := deployed_family h.dec h.chk
  cases Option.some.inj (hs'.symm.trans h.sys_eq)
  obtain ⟨-, -, hks, -⟩ := checked_hyps hchk' hts
  exact Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hks d

theorem KeyFamilyOk.keyOk_keyWith {vk : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (h : KeyFamilyOk vk k sys T) (d : Digest) :
    keyOk (keyWith k d) = true := by
  obtain ⟨sys', hs', -, hroot, -⟩ := deployed_family h.dec h.chk
  cases Option.some.inj (hs'.symm.trans h.sys_eq)
  exact keyOk_family hroot h.key_ok d

theorem KeyFamilyOk.aiurProfile_keyWith_eq {vk : ByteArray} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : KeyFamilyOk vk k sys T) (d : Digest) :
    aiurProfile (keyWith k d) = aiurProfile k := by
  have hs : k.toPinnedSystem = some sys := h.sys_eq
  unfold Key.toPinnedSystem at hs
  by_cases hp : k.params.stage1Pinning = true
  · simp only [hp, ↓reduceIte] at hs
    exact aiurProfile_keyWith hs d
  · simp [hp] at hs

theorem KeyFamilyOk.multiArity_false {vk : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (h : KeyFamilyOk vk k sys T) :
    (aiurProfile k).multiArity = false :=
  aiurProfile_multiArity_eq_false h.key_ok

theorem KeyFamilyOk.tensor_template {vk : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (h : KeyFamilyOk vk k sys T) :
    tensorKeyOk (sys.withFixedCommit default) 3 = true :=
  h.tensor_ok

theorem KeyFamilyOk.programKeyBoundsOk_keyWith {vk : ByteArray} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : KeyFamilyOk vk k sys T) (d : Digest) :
    programKeyBoundsOk (encodeKey (keyWith k d)) = true :=
  programKeyBoundsOk_encodeKey_keyWith h.decode_keyWith h.toPinnedSystem_keyWith
    h.tensor_template d

theorem claimLenOk_keyWith (k : Key) (d : Digest) (len : ℕ) :
    claimLenOk (keyWith k d) len = claimLenOk k len :=
  rfl

/-- Any node keyed to `encodeKey (keyWith kA d)` is in the aggregation family. -/
theorem isAggrNode_of_encodeKey_keyWith {kA kV : Key} {n : ByteNode} {d : Digest}
    (h : n.1 = encodeKey (keyWith kA d)) : IsAggrNode kA kV n := by
  have hex : ∃ e, n.1 = encodeKey (keyWith kA e) := ⟨d, h⟩
  unfold IsAggrNode familyIdx
  simp only [hex, ↓reduceIte]

/-- Any node keyed to `encodeKey (keyWith kV d)` lies in the IxVM family whenever the two template
families decode canonically and have distinct `default`-committed encodings. -/
theorem isVmNode_of_encodeKey_keyWith {kA kV : Key} {n : ByteNode} {d : Digest}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hne : (encodeKey (keyWith kA default)).data ≠ (encodeKey (keyWith kV default)).data)
    (h : n.1 = encodeKey (keyWith kV d)) : IsVmNode kA kV n := by
  have hnotA : ¬ ∃ e, n.1 = encodeKey (keyWith kA e) := by
    rintro ⟨e, he⟩
    have hkeq := congrArg decodeKey (he.symm.trans h)
    rw [hdecA e, hdecV d] at hkeq
    have hk' : keyWith kA e = keyWith kV d := Option.some.inj hkeq
    have hdef := congrArg (fun x => (encodeKey (keyWith x default)).data) hk'
    exact hne hdef
  have hexV : ∃ e, n.1 = encodeKey (keyWith kV e) := ⟨d, h⟩
  unfold IsVmNode familyIdx
  simp only [hnotA, hexV, ↓reduceIte]

/-- Extract template distinctness from `CompiledIxVMAggrChecks.checkKeys kA kV = true`. -/
theorem templateKeys_ne_of_checkKeys {kA kV : Key} (h : checkKeys kA kV = true) :
    (encodeKey (keyWith kA default)).data ≠ (encodeKey (keyWith kV default)).data := by
  simp only [checkKeys, Bool.and_eq_true, bne_iff_ne] at h
  exact h.2

private theorem outcome_bind_self {X : Type} {Y : X → Type} [DecidableEq X] {α β : Type}
    {c : OracleComp Y α} {k : α → OracleComp Y β} {l : Log Y} {b : β}
    (h : Outcome (c.bind k) l b l) :
    ∃ a : α, Outcome c l a l ∧ Outcome (k a) l b l := by
  obtain ⟨a, l₁, hc, hk⟩ := outcome_bind.mp h
  obtain ⟨t, ht⟩ := hc.prefix
  have hlen := hk.prefix.length_le
  rw [← ht, List.length_append] at hlen
  obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [List.append_nil] at ht
  subst ht
  exact ⟨a, hc, hk⟩

private theorem accepts_gate_inv {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    {V : RomVerifier Y Node} {g : Node → Bool} {l : Log Y} {n : Node}
    (h : Accepts (V.gate g) l n) : Accepts V l n ∧ g n = true := by
  obtain ⟨G, hG, hv⟩ := h
  simp only [RomVerifier.gate, Bool.and_eq_true] at hv
  exact ⟨⟨G, hG, hv.1⟩, hv.2⟩

/-- Any aggregation-family node accepted by `templateVerifier` after `templateSetup` carries the
exact setup-generated verifying key `setupVkA kA k`. -/
theorem aggrNode_key_eq_setupVkA {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    {k : Digest × Digest} {l₀ l : Log ByteAns} {n : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hAcc : Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n)
    (hA : IsAggrNode kA kV n) : n.1 = setupVkA kA k := by
  have hd : ∃ d, n.1 = encodeKey (keyWith kA d) := by
    unfold IsAggrNode familyIdx at hA
    by_cases hex : ∃ d, n.1 = encodeKey (keyWith kA d)
    · exact hex
    · simp only [hex, ↓reduceIte] at hA
      split at hA <;> cases hA
  obtain ⟨d, hnd⟩ := hd
  obtain ⟨⟨G, hG, hv⟩, -⟩ := accepts_gate_inv hAcc
  have hA' : familyIdx kA kV n = some true := hA
  simp only [twoKeyVerifierWeakM, Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyVerifierWeak,
    RomVerifier.dispatch, hA', Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyVerifiersWeak,
    Option.elim_some, Bool.cond_true, Ix.Cert.Aggr.MultiStarkAggrPcd.fixedNodeVerifierWeak,
    Bool.and_eq_true] at hv
  have hfc : fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA G
      (familyAttempt kA n) = true := hv.1
  simp only [fixedCheckWeakOf, Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOfWith,
    Bool.and_eq_true, beq_iff_eq] at hfc
  have hrootA := (outcome_byteMerkleRoot ((outcome_twoKeySetup_roots hsetup).1.replay hpre)).1 G hG
  have hfd : familyDigest kA n.1 = d := by rw [hnd, familyDigest_encodeKey_keyWith hdecA d]
  have hdeq : d = k.1 := by
    have hfc1 := hfc.1
    rw [hrootA] at hfc1
    exact hfd.symm.trans hfc1.symm
  rw [hnd, hdeq]

private theorem verifyBytesPinnedWeakOf_to_family {G : ByteOracleFn} {k : Key}
    {vk : ByteArray} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hkFam : KeyFamilyOk vk k sys T) {d : Digest} {c : ByteNode}
    (hvk : c.1 = encodeKey (keyWith k d))
    (hweak : WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :
    (aiurProfile k).verifyBytesPinnedWeakOf G c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true ∧
      batchPolicyOk k (proofMessagesBytes c.2.2) c.2.2 = true := by
  have hdk : decodeKey c.1 = some (keyWith k d) := by rw [hvk]; exact hkFam.decode_keyWith d
  have hv := WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf_to_profile hdk hweak
  have hp := WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf_to_batchPolicy hdk hweak
  rw [hkFam.aiurProfile_keyWith_eq d] at hv
  rw [batchPolicyOk_keyWith] at hp
  exact ⟨hv, hp⟩

/-- If `tr` is consistent with `G` and logged in `l`, then `G` and `l.toFun G` agree on every query
appearing in `tr`. -/
theorem oracle_eq_toFun_of_logged {G : ByteOracleFn} {tr : OracleTrace} {l : Log ByteAns}
    (hc : TraceConsistent G tr) (hlog : CallsLogged (oracleTraceToLog tr) l) :
    ∀ e ∈ tr, G e.1 = l.toFun G e.1 := by
  intro e he
  have hdl := dlookup_oracleTraceToLog_eq_some_of_mem hc he
  exact (Log.toFun_of_dlookup G (hlog e.1 (G e.1) hdl)).symm

/-- Congruence of `aggrVerifyChildBytesGWithLog` (both verdict and trace) when passing from `G` to
`l.toFun G` over a logged trace `tr`. -/
theorem aggrVerifyChildBytesG_congr_logged {G : ByteOracleFn} {tr : OracleTrace} {l : Log ByteAns}
    {kind : ℕ} {dV dA : Digest32Words} {kb cb pb : ByteList}
    (hc : TraceConsistent G tr) (hlog : CallsLogged (oracleTraceToLog tr) l)
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA kb cb pb).2, e ∈ tr) :
    aggrVerifyChildBytesGWithLog (l.toFun G) kind dV dA kb cb pb =
      aggrVerifyChildBytesGWithLog G kind dV dA kb cb pb ∧
    aggrVerifyChildBytesG (l.toFun G) kind dV dA kb cb pb =
      aggrVerifyChildBytesG G kind dV dA kb cb pb := by
  have htr := aggrVerifyChildBytesGWithLog_tracks kind dV dA kb cb pb
  have heq := (htr.agree fun e he => oracle_eq_toFun_of_logged hc hlog e (hsub e he)).symm
  refine ⟨heq, ?_⟩
  rw [← htr.val_eq (l.toFun G), ← htr.val_eq G, heq]

/-- Congruence of `runGTrace`, `FixedChild.RunG`, and `FixedChild.acceptsG` when passing from `G`
to `l.toFun G` over a logged trace `tr` covering `runGTrace G kb pb`. -/
theorem runG_congr_logged {G : ByteOracleFn} {tr : OracleTrace} {l : Log ByteAns}
    {kb cb pb : ByteArray}
    (hc : TraceConsistent G tr) (hlog : CallsLogged (oracleTraceToLog tr) l)
    (hsub : ∀ e ∈ runGTrace G kb pb, e ∈ tr) :
    runGTrace (l.toFun G) kb pb = runGTrace G kb pb ∧
    (WireBridgeG.FixedChild.RunG G kb cb pb →
      WireBridgeG.FixedChild.RunG (l.toFun G) kb cb pb) ∧
    (WireBridgeG.FixedChild.acceptsG G kb cb pb = true →
      WireBridgeG.FixedChild.acceptsG (l.toFun G) kb cb pb = true) := by
  set m := WireBridge.FixedChild.sys kb
  set mb := WireBridge.FixedChild.proof pb
  set G' := l.toFun G
  have htb := batchChallengesGWithLog_tracks m mb.headers mb.messages mb.pinned
  have hbeqLog : batchChallengesGWithLog G' m mb.headers mb.messages mb.pinned =
      batchChallengesGWithLog G m mb.headers mb.messages mb.pinned :=
    (htb.agree fun e he => oracle_eq_toFun_of_logged hc hlog e
      (hsub e (List.mem_append_left _ he))).symm
  have hbeq : batchChallengesG G' m mb.headers mb.messages mb.pinned =
      batchChallengesG G m mb.headers mb.messages mb.pinned := by
    rw [← htb.val_eq G', ← htb.val_eq G, hbeqLog]
  have hchEq : WireBridgeG.FixedChild.challengeG G' m mb =
      WireBridgeG.FixedChild.challengeG G m mb := hbeq
  have hinitEq : WireBridgeG.FixedChild.initialG G' m mb =
      WireBridgeG.FixedChild.initialG G m mb := by
    unfold WireBridgeG.FixedChild.initialG
    rw [hchEq]
  set bch := WireBridgeG.FixedChild.challengeG G m mb
  set mAcc := WireBridgeG.FixedChild.initialG G m mb
  have hts := verifyShardsWithFloorGWithLog_tracks 1 m mb.headers mb.proofs mb.pinned 0
    bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
  have hseqLog : verifyShardsWithFloorGWithLog G' 1 m mb.headers mb.proofs mb.pinned 0
      bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc =
      verifyShardsWithFloorGWithLog G 1 m mb.headers mb.proofs mb.pinned 0
      bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc :=
    (hts.agree fun e he => oracle_eq_toFun_of_logged hc hlog e
      (hsub e (List.mem_append_right _ he))).symm
  have hseq : verifyShardsWithFloorG G' 1 m mb.headers mb.proofs mb.pinned 0
      bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc =
      verifyShardsWithFloorG G 1 m mb.headers mb.proofs mb.pinned 0
      bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc := by
    rw [← hts.val_eq G', ← hts.val_eq G, hseqLog]
  have htotEq : WireBridgeG.FixedChild.totalG G' m mb =
      WireBridgeG.FixedChild.totalG G m mb := by
    unfold WireBridgeG.FixedChild.totalG
    rw [hchEq, hinitEq]
    exact hseq
  have hrunEq : runGTrace G' kb pb = runGTrace G kb pb := by
    unfold runGTrace
    dsimp only
    rw [show WireBridge.FixedChild.sys kb = m from rfl,
      show WireBridge.FixedChild.proof pb = mb from rfl, hchEq, hinitEq, hbeqLog, hseqLog]
  have hrunImp : WireBridgeG.FixedChild.RunG G kb cb pb →
      WireBridgeG.FixedChild.RunG G' kb cb pb := fun r =>
    ⟨r.keyRead, r.claimRead, r.batchRead, r.fit, r.nonempty, r.cap, r.count, r.budget, r.pairs,
      hchEq ▸ r.challenges, hinitEq ▸ r.messages, htotEq ▸ r.accepted, htotEq ▸ r.balanced,
      r.same, r.only, r.width⟩
  refine ⟨hrunEq, hrunImp, fun hacc => ?_⟩
  unfold WireBridgeG.FixedChild.acceptsG at hacc ⊢
  cases ht : WireBridge.FixedChild.tableFor kb with
  | none => simp [ht] at hacc
  | some tbl =>
    simp only [ht, WireBridgeG.FixedChild.checkEntryG_iff] at hacc ⊢
    exact ⟨hrunImp hacc.1, hacc.2⟩

/-- Congruence of `verifyBatchWithFloorGWithLog` when passing from `G` to `l.toFun G` over a logged
trace `tr`. -/
theorem verifyBatchWithFloorG_congr_logged {G : ByteOracleFn} {tr : OracleTrace} {l : Log ByteAns}
    {m : SysKey} {mb : StarkWire.BatchProof}
    (hc : TraceConsistent G tr) (hlog : CallsLogged (oracleTraceToLog tr) l)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 m mb).2, e ∈ tr) :
    verifyBatchWithFloorGWithLog (l.toFun G) 1 m mb = verifyBatchWithFloorGWithLog G 1 m mb ∧
    verifyBatchWithFloorG (l.toFun G) 1 m mb = verifyBatchWithFloorG G 1 m mb := by
  have htv := verifyBatchWithFloorGWithLog_tracks 1 m mb
  have heq := (htv.agree fun e he => oracle_eq_toFun_of_logged hc hlog e (hsub e he)).symm
  refine ⟨heq, ?_⟩
  rw [← htv.val_eq (l.toFun G), ← htv.val_eq G, heq]

/-- Two-element 64-byte `B2M16` collision-freeness predicate between two verifying-key byte
arrays. -/
def NoKeyCollision (x y : ByteArray) : Prop :=
  b2m16Addr x.data.toList = b2m16Addr y.data.toList → x = y

/-- Absence of a two-element 32-byte `B2M16` prefix collision gives `NoKeyCollision`. -/
theorem noKeyCollision_of_prefix32 {x y : ByteArray}
    (h : b2m16Prefix32 x.data.toList = b2m16Prefix32 y.data.toList → x = y) :
    NoKeyCollision x y :=
  fun ha => h (b2m16Prefix32_of_addr_eq ha)

/-- Word length of the single claim extracted from `cb` by `AggregatePure.aggrOnlyClaim`. -/
def childClaimLen (cb : ByteArray) : ℕ :=
  u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim

/-- Canonical core mirror oracle trace for child node `c` under oracle `G`. -/
def childTraceCore (G : ByteOracleFn) (c : ByteNode) : OracleTrace :=
  (verifyBatchBytesCoreGWithLog G 1
    (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2

theorem traceConsistent_childTraceCore (G : ByteOracleFn) (c : ByteNode) :
    TraceConsistent G (childTraceCore G c) :=
  (verifyBatchBytesCoreGWithLog_tracks 1 _ _ _).consistent G

theorem aggrVerifyChildBytesGWithLog_snd_eq_core {G : ByteOracleFn} {kind : ℕ}
    {dV dA : Digest32Words} {kb cb pb : ByteList}
    (hacc : aggrVerifyChildBytesG G kind dV dA kb cb pb = 1) :
    (aggrVerifyChildBytesGWithLog G kind dV dA kb cb pb).2 =
      (verifyBatchBytesCoreGWithLog G 1 kb cb pb).2 := by
  unfold aggrVerifyChildBytesG at hacc
  unfold aggrVerifyChildBytesGWithLog
  dsimp only at hacc ⊢
  simp only [beq_iff_eq] at hacc ⊢
  by_cases h0 :
      digestWordsEqNat (packDigest (blake3HashBytes kb)) (if kind = 0 then dV else dA) = 0
  · simp only [h0, ↓reduceIte] at hacc
    cases hacc
  · simp only [h0, ↓reduceIte]

theorem aggrVerifyChildBytesG_self_of_core {G : ByteOracleFn} {kind : ℕ} {c : ByteNode}
    (hcore : verifyBatchBytesCoreG G 1
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1) :
    aggrVerifyChildBytesG G kind (keyDigest c.1.data.toList) (keyDigest c.1.data.toList)
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1 := by
  unfold aggrVerifyChildBytesG
  dsimp only
  rw [ite_self, show packDigest (blake3HashBytes (ofBytes c.1.data.toList)) =
    keyDigest c.1.data.toList from rfl, digestWordsEqNat_self]
  exact hcore

theorem aggrVerifyChildBytesGWithLog_self_snd_eq (G : ByteOracleFn) (kind : ℕ) (c : ByteNode) :
    (aggrVerifyChildBytesGWithLog G kind (keyDigest c.1.data.toList) (keyDigest c.1.data.toList)
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2 =
      childTraceCore G c := by
  unfold aggrVerifyChildBytesGWithLog childTraceCore
  dsimp only
  rw [ite_self, show packDigest (blake3HashBytes (ofBytes c.1.data.toList)) =
    keyDigest c.1.data.toList from rfl, digestWordsEqNat_self]
  rfl

/-! ## Section 2: Single-Child Completeness and `OracleGatedChildExec` -/

/-- Zero-fresh-query completeness of `twoKeyEntryRecSystemWeakM` on a recursive aggregation child
verified by `aggrVerifyChildBytesG` against an arbitrary oracle `G`, given `ChildWeakBridgeG` and
`CallsLogged` on a `G`-consistent containing trace `tr`. -/
theorem accepts_aggr_of_child {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hChildWeak : ∀ G', ChildWeakBridgeG G')
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {tr : OracleTrace} {c : ByteNode}
    {kind : ℕ} {dV dA : Digest32Words}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvk : c.1 = setupVkA kA k) (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hacc : aggrVerifyChildBytesG G kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hcl : claimLenOk kA (childClaimLen c.2.1) = true)
    (hentry : entryClaimOk idxA c = true)
    (hcon : TraceConsistent G tr)
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  set G' := l.toFun G
  have hG' : ∀ x y, l.dlookup x = some y → G' x = y := fun _ _ h => Log.toFun_of_dlookup G h
  obtain ⟨htrEq, haccEq⟩ := aggrVerifyChildBytesG_congr_logged hcon hlogged hsub
  have hacc' : aggrVerifyChildBytesG G' kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1 :=
    haccEq.trans hacc
  have hsub' : ∀ e ∈ (aggrVerifyChildBytesGWithLog G' kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2,
      e ∈ tr := fun e he => hsub e (by rwa [htrEq] at he)
  have hdk : decodeKey c.1 = some (keyWith kA k.1) := by rw [hvk]; exact hkA.decode_keyWith k.1
  have hkey' : keyOk (keyWith kA k.1) = true := hkA.keyOk_keyWith k.1
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact hkA.programKeyBoundsOk_keyWith k.1
  have hrest := restDerivedBQG_weak_of_aggrChildG G' hdk hkey' hbounds hacc' hkb hpb
  have hweakB := hChildWeak G' ⟨kind, by simpa only [ofUInt8List_eq_ofBytes] using hacc'⟩
    hone rfl hdk hkey'
    (by rw [keyHasUnsegmentedRom_keyWith]; exact hkA.unseg)
    (by rw [keyRowWeightsMirrorOk_keyWith]; exact hwtA)
    hbounds (by rw [claimLenOk_keyWith]; exact hcl) hrest
  obtain ⟨hweak, hpol⟩ := verifyBytesPinnedWeakOf_to_family hkA hvk hweakB
  exact twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace G' hkA.decode_keyWith
    hkA.toPinnedSystem_keyWith hsetup hpre hvk hkey' hkA.tensor_template hkA.multiArity_false
    hkb hpb hacc' (pinnedRosAgreeHookG_toBatch (pinnedRosAgreeHookG G') _ _ _ _ _)
    hsub' hG' hlogged hweak hpol hentry

/-- Zero-fresh-query completeness of `twoKeyEntryRecSystemWeakM` on a dynamic-key IxVM leaf child
verified by `aggrVerifyChildBytesG` against an arbitrary oracle `G`. -/
theorem accepts_vm_of_child {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G', ChildWeakBridgeG G')
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {tr : OracleTrace} {c : ByteNode}
    {kind : ℕ} {dV dA : Digest32Words}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = setupVkV kV k)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hacc : aggrVerifyChildBytesG G kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hcl : claimLenOk kV (childClaimLen c.2.1) = true)
    (hcon : TraceConsistent G tr)
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  set G' := l.toFun G
  have hG' : ∀ x y, l.dlookup x = some y → G' x = y := fun _ _ h => Log.toFun_of_dlookup G h
  obtain ⟨htrEq, haccEq⟩ := aggrVerifyChildBytesG_congr_logged hcon hlogged hsub
  have hacc' : aggrVerifyChildBytesG G' kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1 :=
    haccEq.trans hacc
  have hsub' : ∀ e ∈ (aggrVerifyChildBytesGWithLog G' kind dV dA
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2,
      e ∈ tr := fun e he => hsub e (by rwa [htrEq] at he)
  have hdk : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hkV.decode_keyWith k.2
  have hkey' : keyOk (keyWith kV k.2) = true := hkV.keyOk_keyWith k.2
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact hkV.programKeyBoundsOk_keyWith k.2
  have hrest := restDerivedBQG_weak_of_aggrChildG G' hdk hkey' hbounds hacc' hkb hpb
  have hweakB := hChildWeak G' ⟨kind, by simpa only [ofUInt8List_eq_ofBytes] using hacc'⟩
    hone rfl hdk hkey'
    (by rw [keyHasUnsegmentedRom_keyWith]; exact hkV.unseg)
    (by rw [keyRowWeightsMirrorOk_keyWith]; exact hwtV)
    hbounds (by rw [claimLenOk_keyWith]; exact hcl) hrest
  obtain ⟨hweak, hpol⟩ := verifyBytesPinnedWeakOf_to_family hkV hvk hweakB
  exact twoKeyEntryRecSystemWeakM_accepts_vm_of_trace G' hkV.decode_keyWith
    hkV.toPinnedSystem_keyWith hsetup hpre hvm hvk hkey' hkV.tensor_template hkV.multiArity_false
    hkb hpb hacc' (pinnedRosAgreeHookG_toBatch (pinnedRosAgreeHookG G') _ _ _ _ _)
    hsub' hG' hlogged hweak hpol

/-- Zero-fresh-query completeness of `twoKeyEntryRecSystemWeakM` on a fixed-key IxVM leaf child
via `WireBridgeG.MirrorStrict.fixedChild_pinnedWeak_of_acceptsG` and
`Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace`. -/
theorem accepts_vm_of_fixedTrace {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkV : KeyFamilyOk vkV kV sysV TV)
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {tr : OracleTrace} {c : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = setupVkV kV k)
    (hck : WireBridge.FixedChild.checkKey c.1 = true)
    (hacc : WireBridgeG.FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).ok = 1)
    (hcon : TraceConsistent G tr)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  set G' := l.toFun G
  have hG' : ∀ x y, l.dlookup x = some y → G' x = y := fun _ _ h => Log.toFun_of_dlookup G h
  obtain ⟨hvtrEq, hvEq⟩ := verifyBatchWithFloorG_congr_logged hcon hlogged hsub
  obtain ⟨-, -, -, hbchSub, hshSub⟩ :=
    CallsLogBridge.verifyBatchWithFloorGWithLog_decomp G (by rw [hok]; decide)
  have hrunSub : ∀ e ∈ runGTrace G c.1 c.2.2, e ∈ tr := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact hsub e (hbchSub he)
    · exact hsub e (hshSub he)
  obtain ⟨-, -, haccImp⟩ := runG_congr_logged hcon hlogged hrunSub
  have hacc' := haccImp hacc
  have r' := WireBridgeG.FixedChild.runG_of_acceptsG hacc'
  have hok' : (verifyBatchWithFloorG G' 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).ok = 1 := by rw [hvEq]; exact hok
  have hweakB := WireBridgeG.MirrorStrict.fixedChild_pinnedWeak_of_acceptsG G' hck hacc'
  obtain ⟨hweak, hpol⟩ := verifyBytesPinnedWeakOf_to_family hkV hvk hweakB
  exact twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace G' hkV.decode_keyWith
    hkV.toPinnedSystem_keyWith hsetup hpre hvm hvk r' hok'
    (hkV.keyOk_keyWith k.2) hkV.tensor_template hkV.multiArity_false
    (pinnedRosAgreeHookG_toBatch (pinnedRosAgreeHookG G') _ _ _ _ _)
    (fun e he => hsub e (by rwa [hvtrEq] at he)) hG' hlogged hweak hpol

/-- Zero-fresh-query completeness of `twoKeyEntryRecSystemWeakM` on a fixed-key IxVM leaf child
directly from `runGTrace` (without requiring an outer `verifyBatchWithFloorG` wrapper). -/
theorem accepts_vm_of_fixedRunG {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkV : KeyFamilyOk vkV kV sysV TV)
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {tr : OracleTrace} {c : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = setupVkV kV k)
    (hck : WireBridge.FixedChild.checkKey c.1 = true)
    (hacc : WireBridgeG.FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true)
    (hcon : TraceConsistent G tr)
    (hsub : ∀ e ∈ runGTrace G c.1 c.2.2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  set G' := l.toFun G
  have hG' : ∀ x y, l.dlookup x = some y → G' x = y := fun _ _ h => Log.toFun_of_dlookup G h
  obtain ⟨hrunEq, -, haccImp⟩ := runG_congr_logged hcon hlogged hsub
  have hacc' := haccImp hacc
  have r' := WireBridgeG.FixedChild.runG_of_acceptsG hacc'
  have hweakB := WireBridgeG.MirrorStrict.fixedChild_pinnedWeak_of_acceptsG G' hck hacc'
  obtain ⟨hweak, hpol⟩ := verifyBytesPinnedWeakOf_to_family hkV hvk hweakB
  exact twoKeyEntryRecSystemWeakM_accepts_vm_of_runGTrace G' hkV.decode_keyWith
    hkV.toPinnedSystem_keyWith hsetup hpre hvm hvk r'
    (hkV.keyOk_keyWith k.2) hkV.tensor_template hkV.multiArity_false
    (pinnedRosAgreeHookG_toBatch (pinnedRosAgreeHookG G') _ _ _ _ _)
    (fun e he => hsub e (by rwa [hrunEq] at he)) hG' hlogged hweak hpol

/-- Zero-fresh-query completeness of `twoKeyEntryRecSystemWeakM` on a fixed-key IxVM leaf child
from `FixedChild.RunG`, explicit `FlatIxvmTables` (`keyChecks` + `TableChecks`), and
`verifyBatchWithFloorG G 1`. -/
theorem accepts_vm_of_fixedTable {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkV : KeyFamilyOk vkV kV sysV TV)
    {tbl : FlatIxvmTables} {G : ByteOracleFn} {k : Digest × Digest}
    {l₀ l : Log ByteAns} {tr : OracleTrace} {c : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = setupVkV kV k)
    (r : WireBridgeG.FixedChild.RunG G c.1 c.2.1 c.2.2)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).ok = 1)
    (hchecks : WireBridge.FixedChild.keyChecks tbl c.1 (keyWith kV k.2) = true)
    (htbl : WireBridge.FixedChild.TableChecks tbl c.2.2)
    (hcon : TraceConsistent G tr)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  set G' := l.toFun G
  have hG' : ∀ x y, l.dlookup x = some y → G' x = y := fun _ _ h => Log.toFun_of_dlookup G h
  obtain ⟨hvtrEq, hvEq⟩ := verifyBatchWithFloorG_congr_logged hcon hlogged hsub
  obtain ⟨-, -, -, hbchSub, hshSub⟩ :=
    CallsLogBridge.verifyBatchWithFloorGWithLog_decomp G (by rw [hok]; decide)
  have hrunSub : ∀ e ∈ runGTrace G c.1 c.2.2, e ∈ tr := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact hsub e (hbchSub he)
    · exact hsub e (hshSub he)
  obtain ⟨-, hrunImp, -⟩ := runG_congr_logged hcon hlogged hrunSub
  have r' := hrunImp r
  have hok' : (verifyBatchWithFloorG G' 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).ok = 1 := by rw [hvEq]; exact hok
  have hdk : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hkV.decode_keyWith k.2
  have hkey' := hkV.keyOk_keyWith k.2
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact hkV.programKeyBoundsOk_keyWith k.2
  have hweakB : WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G' c.1 c.2.1 c.2.2 = true :=
    WireBridgeG.MirrorStrict.fixedChild_runG_pinned G' r' hdk hchecks htbl
      (r'.weakRest hdk hkey' hbounds)
  obtain ⟨hweak, hpol⟩ := verifyBytesPinnedWeakOf_to_family hkV hvk hweakB
  exact twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace G' hkV.decode_keyWith
    hkV.toPinnedSystem_keyWith hsetup hpre hvm hvk r' hok'
    hkey' hkV.tensor_template hkV.multiArity_false
    (pinnedRosAgreeHookG_toBatch (pinnedRosAgreeHookG G') _ _ _ _ _)
    (fun e he => hsub e (by rwa [hvtrEq] at he)) hG' hlogged hweak hpol

/-- A child verification step of fixed-key `aggregation-c^O` against an arbitrary oracle `G`,
paired with a `G`-consistent oracle trace `childTr` containing the child's verifier queries. -/
inductive FixedAggrChildExec (kA kV : Key) (idxA : ℕ) (k : Digest × Digest)
    (G : ByteOracleFn) (c : ByteNode) (childTr : OracleTrace) : Prop where
  /-- Recursive aggregation child (`kind = 1`) verified via `aggrVerifyChildBytesG`. -/
  | aggr (kind : ℕ) (dV dA : Digest32Words) :
      c.1 = setupVkA kA k →
      c.1.size < 2 ^ 40 → c.2.2.size < 2 ^ 40 →
      aggrVerifyChildBytesG G kind dV dA
        (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1 →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      claimLenOk kA (childClaimLen c.2.1) = true →
      entryClaimOk idxA c = true →
      TraceConsistent G childTr →
      (∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
          (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList)
          (ofBytes c.2.2.data.toList)).2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr
  /-- Fixed-key IxVM leaf verified via `FixedChild.checkKey`, `FixedChild.acceptsG`, and
  `verifyBatchWithFloorG G 1`, logging `(verifyBatchWithFloorGWithLog G 1 ...).2`. -/
  | vmFixed :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      WireBridge.FixedChild.checkKey c.1 = true →
      WireBridgeG.FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true →
      (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
        (WireBridge.FixedChild.proof c.2.2)).ok = 1 →
      TraceConsistent G childTr →
      (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
          (WireBridge.FixedChild.proof c.2.2)).2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr
  /-- Fixed-key IxVM leaf verified via `FixedChild.checkKey` and `FixedChild.acceptsG`, logging
  `runGTrace G c.1 c.2.2`. -/
  | vmFixedRun :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      WireBridge.FixedChild.checkKey c.1 = true →
      WireBridgeG.FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true →
      TraceConsistent G childTr →
      (∀ e ∈ runGTrace G c.1 c.2.2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr
  /-- Fixed-key IxVM leaf verified via `FixedChild.RunG`, explicit `FlatIxvmTables`, and
  `verifyBatchWithFloorG G 1`. -/
  | vmFixedTable (tbl : FlatIxvmTables) :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      WireBridgeG.FixedChild.RunG G c.1 c.2.1 c.2.2 →
      (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
        (WireBridge.FixedChild.proof c.2.2)).ok = 1 →
      WireBridge.FixedChild.keyChecks tbl c.1 (keyWith kV k.2) = true →
      WireBridge.FixedChild.TableChecks tbl c.2.2 →
      TraceConsistent G childTr →
      (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
          (WireBridge.FixedChild.proof c.2.2)).2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr

/-- Construct `FixedAggrChildExec.aggr` from `verifyBatchBytesCoreG G 1`, a 64-byte `B2M16`
address match against `setupVkA kA k`, and the explicit `NoKeyCollision` escape. -/
theorem FixedAggrChildExec.aggr_of_noCollision {kA kV : Key} {idxA : ℕ} {k : Digest × Digest}
    {G : ByteOracleFn} {c : ByteNode} {childTr : OracleTrace}
    (hnocol : NoKeyCollision c.1 (setupVkA kA k))
    (hpin : b2m16Addr c.1.data.toList = b2m16Addr (setupVkA kA k).data.toList)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hcore : verifyBatchBytesCoreG G 1
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hcl : claimLenOk kA (childClaimLen c.2.1) = true)
    (hentry : entryClaimOk idxA c = true)
    (hcon : TraceConsistent G childTr)
    (hsub : ∀ e ∈ childTraceCore G c, e ∈ childTr) :
    FixedAggrChildExec kA kV idxA k G c childTr := by
  refine .aggr 1 (keyDigest c.1.data.toList) (keyDigest c.1.data.toList)
    (hnocol hpin) hkb hpb (aggrVerifyChildBytesG_self_of_core hcore) hone hcl hentry hcon ?_
  rw [aggrVerifyChildBytesGWithLog_self_snd_eq]
  exact hsub

/-- Unified oracle-gated child verification step covering both fixed-key `aggregation-c^O` and
generic (dynamic-key) `ix_aggr^O` children against an arbitrary byte oracle `G`. -/
inductive OracleGatedChildExec (kA kV : Key) (idxA : ℕ) (k : Digest × Digest)
    (G : ByteOracleFn) (c : ByteNode) (childTr : OracleTrace) : Prop where
  /-- Any fixed-key child (recursive aggregation child or fixed-key IxVM leaf). -/
  | ofFixed : FixedAggrChildExec kA kV idxA k G c childTr →
      OracleGatedChildExec kA kV idxA k G c childTr
  /-- Dynamic-key IxVM leaf child (`kind = 0`) verified via `aggrVerifyChildBytesG`. -/
  | vmGeneric (kind : ℕ) (dV dA : Digest32Words) :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      c.1.size < 2 ^ 40 → c.2.2.size < 2 ^ 40 →
      aggrVerifyChildBytesG G kind dV dA
        (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1 →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      claimLenOk kV (childClaimLen c.2.1) = true →
      TraceConsistent G childTr →
      (∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
          (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList)
          (ofBytes c.2.2.data.toList)).2, e ∈ childTr) →
      OracleGatedChildExec kA kV idxA k G c childTr

theorem accepts_of_fixedChildExec {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (hChildWeak : ∀ G', ChildWeakBridgeG G')
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns}
    {childTr : OracleTrace} {c : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hex : FixedAggrChildExec kA kV idxA k G c childTr)
    (hlogged : CallsLogged (oracleTraceToLog childTr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  cases hex with
  | aggr _ _ _ hvk hkb hpb hacc hone hcl hentry hcon hsub =>
    exact accepts_aggr_of_child hkA hwtA hChildWeak hsetup hpre hvk hkb hpb hacc hone hcl hentry
      hcon hsub hlogged
  | vmFixed hvm hvk hck hacc hok hcon hsub =>
    exact accepts_vm_of_fixedTrace hkV hsetup hpre hvm hvk hck hacc hok hcon hsub hlogged
  | vmFixedRun hvm hvk hck hacc hcon hsub =>
    exact accepts_vm_of_fixedRunG hkV hsetup hpre hvm hvk hck hacc hcon hsub hlogged
  | vmFixedTable _ hvm hvk r hok hchecks htbl hcon hsub =>
    exact accepts_vm_of_fixedTable hkV hsetup hpre hvm hvk r hok hchecks htbl hcon hsub hlogged

theorem accepts_of_childExec {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G', ChildWeakBridgeG G')
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns}
    {childTr : OracleTrace} {c : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hex : OracleGatedChildExec kA kV idxA k G c childTr)
    (hlogged : CallsLogged (oracleTraceToLog childTr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  cases hex with
  | ofFixed hf =>
    exact accepts_of_fixedChildExec hkA hwtA hkV hChildWeak hsetup hpre hf hlogged
  | vmGeneric _ _ _ hvm hvk hkb hpb hacc hone hcl hcon hsub =>
    exact accepts_vm_of_child hkV hwtV hChildWeak hsetup hpre hvm hvk hkb hpb hacc hone hcl
      hcon hsub hlogged

/-! ## Section 3: Oracle-Gated `ix_aggr^O` Node Relation, Selector, and Hint-Gate Bridge -/

/-- Explicit per-child side conditions for the `i`-th decoded child `c := childDec R cs i` of a
generic `MultiStark::ix_aggr^O` call trace `cs` under setup keys `k = (rA, rV)`. -/
structure OracleGatedChildSideConds (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (cs : List (Call F)) (i : ℕ) : Prop where
  /-- Excludes external `aggr_dynamic_link` checks whose keys lie outside `{setupVkA, setupVkV}`. -/
  notExternal : ¬ ExternalCheck cs i
  /-- 40-bit key byte-length bound (challenger-buffer bound). -/
  keySizeLt : (childDec R cs i).1.size < 2 ^ 40
  /-- 40-bit proof byte-length bound (challenger-buffer bound). -/
  proofSizeLt : (childDec R cs i).2.2.size < 2 ^ 40
  /-- Plain-BLAKE3 collision escape against `setupVkA kA k`. -/
  noColA : NoKeyCollision (childDec R cs i).1 (setupVkA kA k)
  /-- Plain-BLAKE3 collision escape against `setupVkV kV k`. -/
  noColV : NoKeyCollision (childDec R cs i).1 (setupVkV kV k)
  /-- Recursive aggregation children pass `entryClaimOk idxA` and `claimLenOk kA`. -/
  aggrOk : (childDec R cs i).1 = setupVkA kA k →
    entryClaimOk idxA (childDec R cs i) = true ∧
      claimLenOk kA (childClaimLen (childDec R cs i).2.1) = true
  /-- IxVM leaf children are `IsVmNode kA kV` and pass `claimLenOk kV`. -/
  vmOk : (childDec R cs i).1 = setupVkV kV k →
    IsVmNode kA kV (childDec R cs i) ∧
      claimLenOk kV (childClaimLen (childDec R cs i).2.1) = true

/-- Convenience constructor for `OracleGatedChildSideConds` when aggregation children carry length-18
claims (`claimLenOk (keyWith kA k.1) 18 = true`), IxVM leaves carry length-10 claims
(`claimLenOk (keyWith kV k.2) 10 = true`), and `kA`/`kV` have distinct templates. -/
theorem OracleGatedChildSideConds.ofLengths {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {cs : List (Call F)} {i : ℕ}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hne : (encodeKey (keyWith kA default)).data ≠ (encodeKey (keyWith kV default)).data)
    (hclA18 : claimLenOk (keyWith kA k.1) 18 = true)
    (hclV10 : claimLenOk (keyWith kV k.2) 10 = true)
    (hnotExt : ¬ ExternalCheck cs i)
    (hkb : (childDec R cs i).1.size < 2 ^ 40) (hpb : (childDec R cs i).2.2.size < 2 ^ 40)
    (hcolA : NoKeyCollision (childDec R cs i).1 (setupVkA kA k))
    (hcolV : NoKeyCollision (childDec R cs i).1 (setupVkV kV k))
    (hrec : (childDec R cs i).1 = setupVkA kA k →
      entryClaimOk idxA (childDec R cs i) = true ∧ childClaimLen (childDec R cs i).2.1 = 18)
    (hleaf : (childDec R cs i).1 = setupVkV kV k →
      childClaimLen (childDec R cs i).2.1 = 10) :
    OracleGatedChildSideConds R kA kV idxA k cs i where
  notExternal := hnotExt
  keySizeLt := hkb
  proofSizeLt := hpb
  noColA := hcolA
  noColV := hcolV
  aggrOk h := ⟨(hrec h).1, by rw [(hrec h).2]; exact hclA18⟩
  vmOk h := ⟨isVmNode_of_encodeKey_keyWith hdecA hdecV hne h, by rw [hleaf h]; exact hclV10⟩

/-- Every 144-byte allowed blob hashing to `ad` under `B2M16` pins `allowedV64` to `setupVkV kV k`
and `allowedA64` to `setupVkA kA k`. -/
def AllowedBlobPins (kA kV : Key) (k : Digest × Digest) (ad : Digest32Words) : Prop :=
  ∀ blob : List UInt8, blob.length = 144 → ad = b2m16KeyDigest blob →
    allowedV64 blob = b2m16Addr (setupVkV kV k).data.toList ∧
      allowedA64 blob = b2m16Addr (setupVkA kA k).data.toList

/-- Derive `AllowedBlobPins` from a canonical 144-byte `allowBlob` and absence of a `B2M16`
packed-digest collision against `allowBlob`. -/
theorem allowedBlobPins_of_noCollision {kA kV : Key} {k : Digest × Digest}
    {ad : Digest32Words} (allowBlob : List UInt8)
    (had : ad = b2m16KeyDigest allowBlob)
    (hV : allowedV64 allowBlob = b2m16Addr (setupVkV kV k).data.toList)
    (hA : allowedA64 allowBlob = b2m16Addr (setupVkA kA k).data.toList)
    (hnocol : ∀ blob : List UInt8, blob.length = 144 →
      b2m16KeyDigest blob = b2m16KeyDigest allowBlob → blob = allowBlob) :
    AllowedBlobPins kA kV k ad := by
  intro blob hlen hdb
  have heq : blob = allowBlob := hnocol blob hlen (hdb.symm.trans had)
  subst heq
  exact ⟨hV, hA⟩

/-- Purely deterministic per-child structural side conditions for the `i`-th decoded child
`c := childDec R cs i` of a generic `MultiStark::ix_aggr^O` call trace `cs`, stripped of the
probabilistic collision-escape predicates `noColA` and `noColV` (which live in
`OracleGateTraceBadEvents` / `OracleGateBadEvents`). -/
structure OracleGatedChildStructSideConds (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (cs : List (Call F)) (i : ℕ) : Prop where
  /-- Excludes external `aggr_dynamic_link` checks whose keys lie outside `{setupVkA, setupVkV}`. -/
  notExternal : ¬ ExternalCheck cs i
  /-- 40-bit key byte-length bound (challenger-buffer bound). -/
  keySizeLt : (childDec R cs i).1.size < 2 ^ 40
  /-- 40-bit proof byte-length bound (challenger-buffer bound). -/
  proofSizeLt : (childDec R cs i).2.2.size < 2 ^ 40
  /-- Recursive aggregation children pass `entryClaimOk idxA` and `claimLenOk kA`. -/
  aggrOk : (childDec R cs i).1 = setupVkA kA k →
    entryClaimOk idxA (childDec R cs i) = true ∧
      claimLenOk kA (childClaimLen (childDec R cs i).2.1) = true
  /-- IxVM leaf children are `IsVmNode kA kV` and pass `claimLenOk kV`. -/
  vmOk : (childDec R cs i).1 = setupVkV kV k →
    IsVmNode kA kV (childDec R cs i) ∧
      claimLenOk kV (childClaimLen (childDec R cs i).2.1) = true

/-- Combine deterministic `OracleGatedChildStructSideConds` with explicit collision escapes
`noColA` and `noColV` to build `OracleGatedChildSideConds`. -/
def OracleGatedChildStructSideConds.toSideConds {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {cs : List (Call F)} {i : ℕ}
    (hs : OracleGatedChildStructSideConds R kA kV idxA k cs i)
    (hcolA : NoKeyCollision (childDec R cs i).1 (setupVkA kA k))
    (hcolV : NoKeyCollision (childDec R cs i).1 (setupVkV kV k)) :
    OracleGatedChildSideConds R kA kV idxA k cs i where
  notExternal := hs.notExternal
  keySizeLt := hs.keySizeLt
  proofSizeLt := hs.proofSizeLt
  noColA := hcolA
  noColV := hcolV
  aggrOk := hs.aggrOk
  vmOk := hs.vmOk

/-- Purely deterministic structural witness for an accepting `ObsFnV6 W G` execution of
`MultiStark::ix_aggr` on node `n` with public allowed digest `ad`, call trace `cs`, and oracle
trace `tr`: carries `BoundClaim`, `ObsFnV6`, `FieldArgsBounded`, and deterministic
`OracleGatedChildStructSideConds`, with **zero** probabilistic escape assumptions
(`NoKeyCollision`, `AllowedBlobPins`, `SampleBoundG`). -/
def OracleGatedStructWitness (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (n : ByteNode) (G : ByteOracleFn) (ad : Digest32Words)
    (cs : List (Call F)) (tr : OracleTrace) : Prop :=
  ∃ (od : Digest32Words) (ret : SourceValue F) (heap : Heap F),
    BoundClaim idxA n ad od ∧
    ObsFnV6 W G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] ret heap cs tr ∧
    FieldArgsBounded cs callBound ∧
    ∀ i < (childChecks cs).length, OracleGatedChildStructSideConds R kA kV idxA k cs i

/-- Explicit probabilistic escape events for a single extracted `ObsFnV6 W G` execution of
`MultiStark::ix_aggr` on public allowed digest `ad` and call trace `cs`:
1. a plain-BLAKE3 child-key collision against `setupVkA kA k` or `setupVkV kV k`,
2. a plain-BLAKE3 allowed-blob collision violating `AllowedBlobPins kA kV k ad`, or
3. a Goldilocks rejection-sampling fuel exceedance violating `RefineG.Transcript.SampleBoundG G 64 cs`. -/
def OracleGateTraceBadEvents (R : RepIface) (kA kV : Key)
    (k : Digest × Digest) (G : ByteOracleFn) (ad : Digest32Words) (cs : List (Call F)) : Prop :=
  (∃ i < (childChecks cs).length,
    ¬ NoKeyCollision (childDec R cs i).1 (setupVkA kA k) ∨
    ¬ NoKeyCollision (childDec R cs i).1 (setupVkV kV k)) ∨
  ¬ AllowedBlobPins kA kV k ad ∨
  ¬ RefineG.Transcript.SampleBoundG G 64 cs

/-- A deterministic structural witness whose trace avoids `OracleGateTraceBadEvents` induces a full
`OracleGatedAggrWitness`. -/
theorem oracleGatedAggrWitness_of_struct_noBadEvents {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {n : ByteNode} {G : ByteOracleFn} {ad : Digest32Words}
    {cs : List (Call F)} {tr : OracleTrace}
    (hs : OracleGatedStructWitness R kA kV idxA k n G ad cs tr)
    (hnb : ¬ OracleGateTraceBadEvents R kA kV k G ad cs) :
    OracleGatedAggrWitness R kA kV idxA k n G cs tr := by
  obtain ⟨od, ret, heap, hbc, hob, hfb, hch⟩ := hs
  have hnoCol : ∀ i < (childChecks cs).length,
      NoKeyCollision (childDec R cs i).1 (setupVkA kA k) ∧
      NoKeyCollision (childDec R cs i).1 (setupVkV kV k) := by
    intro i hi
    constructor
    · by_contra hbad
      exact hnb (Or.inl ⟨i, hi, Or.inl hbad⟩)
    · by_contra hbad
      exact hnb (Or.inl ⟨i, hi, Or.inr hbad⟩)
  have hpins : AllowedBlobPins kA kV k ad := by
    by_contra hbad
    exact hnb (Or.inr (Or.inl hbad))
  have hsb : RefineG.Transcript.SampleBoundG G 64 cs := by
    by_contra hbad
    exact hnb (Or.inr (Or.inr hbad))
  exact ⟨ad, od, ret, heap, hbc, hob, hfb, hsb, hpins,
    fun i hi => (hch i hi).toSideConds (hnoCol i hi).1 (hnoCol i hi).2⟩

/-- An accepting `ObsFnV6 W G` execution of `MultiStark::ix_aggr` on node `n` with call trace `cs`
and oracle trace `tr`, meeting the bound, sampler-fuel, allowed-blob, and child side conditions. -/
def OracleGatedAggrWitness (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (n : ByteNode) (G : ByteOracleFn)
    (cs : List (Call F)) (tr : OracleTrace) : Prop :=
  ∃ (ad od : Digest32Words) (ret : SourceValue F) (heap : Heap F),
    BoundClaim idxA n ad od ∧
    ObsFnV6 W G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] ret heap cs tr ∧
    FieldArgsBounded cs callBound ∧
    RefineG.Transcript.SampleBoundG G 64 cs ∧
    AllowedBlobPins kA kV k ad ∧
    ∀ i < (childChecks cs).length, OracleGatedChildSideConds R kA kV idxA k cs i

private theorem wordsCanon_of_boundClaim {idx : ℕ} {n : ByteNode} {ad od : Digest32Words}
    (h : BoundClaim idx n ad od) : WordsCanon ad := by
  obtain ⟨a, _, -, rfl, -⟩ := h
  exact ⟨ZMod.val_lt (a 0), ZMod.val_lt (a 1), ZMod.val_lt (a 2), ZMod.val_lt (a 3),
    ZMod.val_lt (a 4), ZMod.val_lt (a 5), ZMod.val_lt (a 6), ZMod.val_lt (a 7)⟩

/-- Extract `OracleGatedChildExec` (and the containing `verify_batch` sub-log `childLog <:+: tr`)
for every decoded child `childDec R cs i` of an `OracleGatedAggrWitness`, using `IxAggrGoodGOn`. -/
theorem childExec_of_aggrWitness {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {n : ByteNode} {G : ByteOracleFn}
    {cs : List (Call F)} {tr : OracleTrace}
    (hAccepted : IxAggrGoodGOn R G (fun cs' _ => RefineG.Transcript.SampleBoundG G 64 cs'))
    (hw : OracleGatedAggrWitness R kA kV idxA k n G cs tr)
    {i : ℕ} (hi : i < (childChecks cs).length) :
    let c := childDec R cs i
    ∃ childLog : OracleTrace, childLog <:+: tr ∧
      TraceConsistent G childLog ∧
      (∀ e ∈ childTraceCore G c, e ∈ childLog) ∧
      OracleGatedChildExec kA kV idxA k G c (childTraceCore G c) := by
  obtain ⟨ad, od, ret, heap, hbc, hob, hfb, hsb, hpins, hchOk⟩ := hw
  obtain ⟨blob, hlen, hadV, hgood⟩ := hAccepted hob hfb hsb
  have had : ad = b2m16KeyDigest blob :=
    wordsV_inj (wordsCanon_of_boundClaim hbc) (b2m16KeyDigest_canon blob) hadV
  obtain ⟨hpinV, hpinA⟩ := hpins blob hlen had
  obtain ⟨j, callJ, hidx, hgetJ, hnameJ⟩ :=
    idxOf_spec (fun x : Call F => x.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, hfacts, hpin⟩ :=
    hgood j callJ hgetJ (by simpa using hnameJ)
  obtain ⟨hcore, hone, -, -, _, _, _, _, _, childLog, -, -, -, -, -, hinf, -, hsubCore⟩ := hfacts
  have hdecEq : childDec R cs i =
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, childAt, h1, h3, h5, Option.bind_some, h2, h4, h6,
      Option.map_some, Option.getD_some]
  have hside := hchOk i hi
  have htrCon : TraceConsistent G tr := obsFnG_v6_traceConsistent hob
  have hclCon : TraceConsistent G childLog := traceConsistent_of_subset hinf.subset htrCon
  dsimp only
  have hcore' : verifyBatchBytesCoreG G 1 (ofBytes (childDec R cs i).1.data.toList)
      (ofBytes (childDec R cs i).2.1.data.toList)
      (ofBytes (childDec R cs i).2.2.data.toList) = 1 := by
    rw [hdecEq]; exact hcore
  have hone' : (AggregatePure.aggrOnlyClaim
      (readClaims (ofBytes (childDec R cs i).2.1.data.toList)).val).ok = 1 := by
    rw [hdecEq]; exact hone
  have hsub' : ∀ e ∈ childTraceCore G (childDec R cs i), e ∈ childLog := by
    rw [hdecEq]; exact hsubCore
  refine ⟨childLog, hinf, hclCon, hsub', ?_⟩
  rcases hpin with hV | hA | hExt
  · have hkd : b2m16Addr (childDec R cs i).1.data.toList = allowedV64 blob := by
      rw [hdecEq]; exact hV
    have hvk : (childDec R cs i).1 = setupVkV kV k := hside.noColV (hkd.trans hpinV)
    obtain ⟨hvm, hcl⟩ := hside.vmOk hvk
    have hacc := aggrVerifyChildBytesG_self_of_core (kind := 0) hcore'
    refine .vmGeneric 0 (keyDigest (childDec R cs i).1.data.toList)
      (keyDigest (childDec R cs i).1.data.toList) hvm hvk hside.keySizeLt hside.proofSizeLt
      hacc hone' hcl (traceConsistent_childTraceCore G _) ?_
    rw [aggrVerifyChildBytesGWithLog_self_snd_eq]
    exact fun _ h => h
  · have hkd : b2m16Addr (childDec R cs i).1.data.toList = allowedA64 blob := by
      rw [hdecEq]; exact hA
    have hvk : (childDec R cs i).1 = setupVkA kA k := hside.noColA (hkd.trans hpinA)
    obtain ⟨hentry, hcl⟩ := hside.aggrOk hvk
    have hacc := aggrVerifyChildBytesG_self_of_core (kind := 1) hcore'
    refine .ofFixed (.aggr 1 (keyDigest (childDec R cs i).1.data.toList)
      (keyDigest (childDec R cs i).1.data.toList) hvk hside.keySizeLt hside.proofSizeLt
      hacc hone' hcl hentry (traceConsistent_childTraceCore G _) ?_)
    rw [aggrVerifyChildBytesGWithLog_self_snd_eq]
    exact fun _ h => h
  · obtain ⟨cE, hE, hEn⟩ := hExt
    exact (hside.notExternal ⟨j, cE, hidx, hE, hEn⟩).elim

/-- Oracle-gated generic `ix_aggr^O` node relation: whenever `n` carries the setup-generated
aggregation key `setupVkA kA k` and passes `entryClaimOk idxA`, there exist a log-consistent total
oracle `G` and an `OracleGatedAggrWitness` on `n`. Per-child `CallsLogged` is kept explicit in
`RelativizedAfter` (not baked in here). -/
def oracleGatedAggrGood (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  n.1 = setupVkA kA k → entryClaimOk idxA n = true →
    ∃ (G : ByteOracleFn) (cs : List (Call F)) (tr : OracleTrace),
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      OracleGatedAggrWitness R kA kV idxA k n G cs tr

/-- Logged variant of `oracleGatedAggrGood`, additionally requiring the full parent execution trace
`oracleTraceToLog tr` to be logged in `l`. -/
def oracleGatedAggrGoodLogged (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  n.1 = setupVkA kA k → entryClaimOk idxA n = true →
    ∃ (G : ByteOracleFn) (cs : List (Call F)) (tr : OracleTrace),
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      CallsLogged (oracleTraceToLog tr) l ∧
      OracleGatedAggrWitness R kA kV idxA k n G cs tr

theorem oracleGatedAggrGood_of_logged {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (h : oracleGatedAggrGoodLogged R kA kV idxA k l n) :
    oracleGatedAggrGood R kA kV idxA k l n := by
  intro hvk hentry
  obtain ⟨G, cs, tr, hG, -, hw⟩ := h hvk hentry
  exact ⟨G, cs, tr, hG, hw⟩

/-- Combined node validity for the oracle-gated generic `ix_aggr^O` `RecSystem`: pairs CertiFRI's
extracted witness validity `twoKeyGood` with setup-key binding on aggregation nodes and
`oracleGatedAggrGood`. -/
def OracleGatedGood (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n ∧
    (IsAggrNode kA kV n → n.1 = setupVkA kA k) ∧
    oracleGatedAggrGood R kA kV idxA k l n

/-- Fixed-key `aggregation-c^O` per-parent child-execution relation. -/
def oracleGatedFixedGood (kA kV : Key) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  ∀ c ∈ children k l n, ∃ (G : ByteOracleFn) (childTr : OracleTrace),
    FixedAggrChildExec kA kV idxA k G c childTr ∧
    CallsLogged (oracleTraceToLog childTr) (calls k l n c)

private def HasAggrWitness (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  n.1 = setupVkA kA k ∧ entryClaimOk idxA n = true ∧
    ∃ (G : ByteOracleFn) (cs : List (Call F)) (tr : OracleTrace),
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      OracleGatedAggrWitness R kA kV idxA k n G cs tr

private noncomputable def chooseAggrWitness (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) :
    Option (ByteOracleFn × List (Call F) × OracleTrace) :=
  @dite _ (HasAggrWitness R kA kV idxA k l n) (Classical.propDecidable _)
    (fun h =>
      let G := Classical.choose h.2.2
      let cs := Classical.choose (Classical.choose_spec h.2.2)
      let tr := Classical.choose (Classical.choose_spec (Classical.choose_spec h.2.2))
      some (G, cs, tr))
    (fun _ => none)

private theorem chooseAggrWitness_spec {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    {G : ByteOracleFn} {cs : List (Call F)} {tr : OracleTrace}
    (h : chooseAggrWitness R kA kV idxA k l n = some (G, cs, tr)) :
    n.1 = setupVkA kA k ∧ entryClaimOk idxA n = true ∧
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      OracleGatedAggrWitness R kA kV idxA k n G cs tr := by
  unfold chooseAggrWitness at h
  split_ifs at h with hex
  · cases Option.some.inj h
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex.2.2))
    exact ⟨hex.1, hex.2.1, hspec.1, hspec.2⟩

private theorem chooseAggrWitness_of_has {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (hex : HasAggrWitness R kA kV idxA k l n) :
    ∃ G cs tr, chooseAggrWitness R kA kV idxA k l n = some (G, cs, tr) ∧
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      OracleGatedAggrWitness R kA kV idxA k n G cs tr := by
  let G := Classical.choose hex.2.2
  let cs := Classical.choose (Classical.choose_spec hex.2.2)
  let tr := Classical.choose (Classical.choose_spec (Classical.choose_spec hex.2.2))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex.2.2))
  refine ⟨G, cs, tr, ?_, hspec.1, hspec.2⟩
  simp only [chooseAggrWitness, hex, ↓reduceDIte]
  rfl

/-- Explicit child selector for oracle-gated `ix_aggr^O`: returns `decodedChildren (childDec R) cs`
(i.e. `childDec R cs i` for `i < (childChecks cs).length`) from the chosen `ObsFnV6` witness, and
`[]` on leaf or unwitnessed nodes. -/
noncomputable def oracleGatedChildren (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : List ByteNode :=
  match chooseAggrWitness R kA kV idxA k l n with
  | some (_, cs, _) => decodedChildren (childDec R) cs
  | none => []

/-- Explicit per-child oracle-gate call table for oracle-gated `ix_aggr^O`: records the
deterministic child mirror trace `oracleTraceToLog (childTraceCore G c)` of the chosen witness
oracle `G` (equal to `(aggrVerifyChildBytesGWithLog G kind dV dA ...).2` on every accepted child,
and contained in an infix `childLog <:+: tr` of the parent's `ObsFnV6` trace). -/
noncomputable def oracleGatedCalls (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (n c : ByteNode) : Log ByteAns :=
  match chooseAggrWitness R kA kV idxA k l n with
  | some (G, _, _) => oracleTraceToLog (childTraceCore G c)
  | none => []

/-- IxVM leaf nodes have no children under `oracleGatedChildren`. -/
theorem oracleGatedChildren_of_isVmNode {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode} (hvm : IsVmNode kA kV n) :
    oracleGatedChildren R kA kV idxA k l n = [] := by
  unfold oracleGatedChildren
  cases hw : chooseAggrWitness R kA kV idxA k l n with
  | none => rfl
  | some w =>
    have hvk := (chooseAggrWitness_spec hw).1
    have hA : IsAggrNode kA kV n := isAggrNode_of_encodeKey_keyWith hvk
    exact absurd (hA.symm.trans hvm) (by decide)

theorem oracleGatedChildren_pruneLeaves (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) :
    pruneLeaves (IsVmNode kA kV) (oracleGatedChildren R kA kV idxA k) =
      oracleGatedChildren R kA kV idxA k := by
  funext l n
  by_cases hV : IsVmNode kA kV n
  · rw [pruneLeaves_of_leaf hV, oracleGatedChildren_of_isVmNode hV]
  · exact pruneLeaves_of_not_leaf hV

/-- Every entry of `oracleGatedCalls` for a selected child `c` is contained in the parent's
`ObsFnV6` witness trace `tr` (specifically, in the child's `verify_batch` infix `childLog <:+: tr`)
and is therefore logged whenever `oracleTraceToLog tr` is logged in `l`. -/
theorem oracleGatedCalls_logged_of_parent_trace {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n c : ByteNode}
    {G : ByteOracleFn} {cs : List (Call F)} {tr : OracleTrace}
    (hAccepted : IxAggrGoodGOn R G (fun cs' _ => RefineG.Transcript.SampleBoundG G 64 cs'))
    (hch : chooseAggrWitness R kA kV idxA k l n = some (G, cs, tr))
    (hc : c ∈ oracleGatedChildren R kA kV idxA k l n)
    (hlogParent : CallsLogged (oracleTraceToLog tr) l) :
    CallsLogged (oracleGatedCalls R kA kV idxA k l n c) l := by
  obtain ⟨-, -, hG, hw⟩ := chooseAggrWitness_spec hch
  simp only [oracleGatedChildren, hch, decodedChildren, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  obtain ⟨childLog, hinf, -, hsub, -⟩ := childExec_of_aggrWitness hAccepted hw hi
  simp only [oracleGatedCalls, hch]
  exact callsLogged_oracleTraceToLog_of_subset_of_agrees
    (traceConsistent_childTraceCore G _) hG (fun e he => hinf.subset (hsub e he)) hlogParent

/-- Concrete setup-indexed `RecSystem` for oracle-gated generic `ix_aggr^O`, sharing the exact
verifier of `twoKeyEntryRecSystemWeakM` and strengthening `Good` to `OracleGatedGood`. -/
noncomputable def oracleGatedAggrRecSystem (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (k : Digest × Digest) : RecSystem ByteAns ByteNode where
  verifier := templateVerifier kA kV sysA sysV TA TV idxA
  Good := OracleGatedGood R kA kV sysA sysV TA TV idxA k
  children := oracleGatedChildren R kA kV idxA k
  calls := oracleGatedCalls R kA kV idxA k

/-- Concrete setup-indexed `RecSystem` for oracle-gated fixed-key `aggregation-c^O` over any
caller-supplied `(children, calls)`. -/
noncomputable def oracleGatedFixedRecSystem (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) : RecSystem ByteAns ByteNode where
  verifier := templateVerifier kA kV sysA sysV TA TV idxA
  Good l n :=
    twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n ∧
      (IsAggrNode kA kV n → n.1 = setupVkA kA k) ∧
      oracleGatedFixedGood kA kV idxA children calls k l n
  children := children k
  calls := calls k

/-- Unified inner-node witness predicate for `oracleGatedAggrRecSystem`: `ch` is literally the
decoded child list `decodedChildren (childDec R) cs` of a valid `OracleGatedAggrWitness` on `n`. -/
def OracleGatedInnerWitnessed (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (n : ByteNode) (ch : List ByteNode) : Prop :=
  ∃ (G : ByteOracleFn) (cs : List (Call F)) (tr : OracleTrace),
    OracleGatedAggrWitness R kA kV idxA k n G cs tr ∧
    ch = decodedChildren (childDec R) cs

/-- Lift a hint-consistent execution of the transformed oracle-gate program
`toOracleGateWorld MultiStarkSource.Aggregate.source` (under `OracleHintRel G`) to an `ObsFnV6 W G`
derivation preserving `FieldArgsBounded` and `SampleBoundG`, plus `TraceConsistent` and
`AllV6BatchQueries`. -/
theorem obsFnWithHints_ixAggr_to_obsFnV6 {G : ByteOracleFn}
    {ad od : Digest32Words} {ret : SourceValue F} {heap : Heap F} {cs : List (Call F)}
    (h : ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source) (OracleHintRel G)
      "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] ret heap cs)
    (hb : FieldArgsBounded cs callBound)
    (hsb : RefineG.Transcript.SampleBoundG G 64 cs) :
    ∃ (cs' : List (Call F)) (tr : OracleTrace),
      cs'.Sublist cs ∧
      ObsFnV6 W G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] ret heap cs' tr ∧
      FieldArgsBounded cs' callBound ∧
      RefineG.Transcript.SampleBoundG G 64 cs' ∧
      TraceConsistent G tr ∧
      AllV6BatchQueries tr := by
  obtain ⟨cs', tr, hsub, hob⟩ :=
    obsFnWithHints_oracleGateWorld_to_obsFnG_v6 (s := MultiStarkSource.Aggregate.source)
      aggregate_hasV6OracleGates h
  exact ⟨cs', tr, hsub, hob,
    hb.mono fun _ hx => hsub.subset hx,
    hsb.mono fun _ hx => hsub.subset hx,
    obsFnG_v6_traceConsistent hob,
    obsFnG_v6_allV6Batch hob⟩

/-- Lift a hint-consistent `ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)`
execution of `MultiStark::ix_aggr` into `OracleGatedAggrWitness` and `oracleGatedAggrGood` (and
`oracleGatedAggrGoodLogged` whenever the lifted oracle trace `tr` is logged in `l`). -/
theorem oracleGatedAggrGood_of_obsFnWithHints {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode} {G : ByteOracleFn}
    {ad od : Digest32Words} {ret : SourceValue F} {heap : Heap F} {cs : List (Call F)}
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hbc : BoundClaim idxA n ad od)
    (h : ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source) (OracleHintRel G)
      "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] ret heap cs)
    (hb : FieldArgsBounded cs callBound)
    (hsb : RefineG.Transcript.SampleBoundG G 64 cs)
    (hpins : AllowedBlobPins kA kV k ad) :
    ∃ (cs' : List (Call F)) (tr : OracleTrace),
      cs'.Sublist cs ∧
      TraceConsistent G tr ∧
      AllV6BatchQueries tr ∧
      ((∀ i < (childChecks cs').length, OracleGatedChildSideConds R kA kV idxA k cs' i) →
        OracleGatedAggrWitness R kA kV idxA k n G cs' tr ∧
        oracleGatedAggrGood R kA kV idxA k l n ∧
        (CallsLogged (oracleTraceToLog tr) l →
          oracleGatedAggrGoodLogged R kA kV idxA k l n)) := by
  obtain ⟨cs', tr, hsub, hob, hb', hsb', hcon, hv6⟩ := obsFnWithHints_ixAggr_to_obsFnV6 h hb hsb
  refine ⟨cs', tr, hsub, hcon, hv6, fun hch => ?_⟩
  have hw : OracleGatedAggrWitness R kA kV idxA k n G cs' tr :=
    ⟨ad, od, ret, heap, hbc, hob, hb', hsb', hpins, hch⟩
  exact ⟨hw, fun _ _ => ⟨G, cs', tr, hG, hw⟩, fun hlog _ _ => ⟨G, cs', tr, hG, hlog, hw⟩⟩

/-! ## Section 4: `RelativizedAfter`, `RelativizedAggrObligation`, and 123-Bit PCD -/

/-- **Unified core `RelativizedAfter` theorem:** on `twoKeyEntryRecSystemWeakM` with any
setup-indexed `children` and `calls`, if every child of an accepted, witness-valid parent has an
`OracleGatedChildExec` whose trace is logged in `calls k l n c`, then `RelativizedAfter` holds
against `templateSetup`. -/
theorem relativizedAfter_ixAggr_core {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ children k l n, ∃ G childTr,
        OracleGatedChildExec kA kV idxA k G c childTr ∧
        CallsLogged (oracleTraceToLog childTr) (calls k l n c)) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k) := by
  refine ⟨fun k l₀ l n hsetup hpre hAcc hGood c hc hlog => ?_⟩
  obtain ⟨G, childTr, hex, hsubLog⟩ := hExec k l₀ l n hsetup hpre hAcc hGood c hc
  exact accepts_of_childExec hkA hwtA hkV hwtV hChildWeak hsetup hpre hex
    (callsLogged_trans hsubLog hlog)

/-- **`RelativizedAfter` for generic `ix_aggr^O` on `twoKeyEntryRecSystemWeakM`** with any
caller-supplied `(children, calls)` whose children come from an `OracleGatedAggrWitness` and whose
edge tables contain `oracleTraceToLog (childTraceCore G c)`. -/
theorem relativizedAfter_ixAggr_generic_of_children (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ children k l n, ∃ G cs tr,
        OracleGatedAggrWitness R kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec R) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c)) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k) := by
  refine relativizedAfter_ixAggr_core hkA hwtA hkV hwtV hChildWeak children calls
    fun k l₀ l n hsetup hpre hAcc hGood c hc => ?_
  obtain ⟨G, cs, tr, hw, hcDec, hcl⟩ := hMatch k l₀ l n hsetup hpre hAcc hGood c hc
  simp only [decodedChildren, List.mem_map, List.mem_range] at hcDec
  obtain ⟨i, hi, rfl⟩ := hcDec
  obtain ⟨_, -, -, -, hex⟩ := childExec_of_aggrWitness (hAccepted G) hw hi
  exact ⟨G, childTraceCore G (childDec R cs i), hex, hcl⟩

/-- **`RelativizedAfter` for generic `ix_aggr^O` on `twoKeyEntryRecSystemWeakM`** using the
explicit selector `oracleGatedChildren` and per-child call table `oracleGatedCalls`.
Parameterized solely by the static key-family checks and the two callbacks `hChildWeak` and
`hAccepted`. -/
theorem relativizedAfter_ixAggr_generic_twoKeyEntry (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs)) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k) := by
  refine relativizedAfter_ixAggr_generic_of_children R hkA hwtA hkV hwtV hChildWeak hAccepted
    (oracleGatedChildren R kA kV idxA) (oracleGatedCalls R kA kV idxA)
    fun k _ l n _ _ _ _ c hc => ?_
  unfold oracleGatedChildren at hc
  cases hw : chooseAggrWitness R kA kV idxA k l n with
  | none => simp [hw] at hc
  | some w =>
    rcases w with ⟨G, cs, tr⟩
    simp only [hw] at hc
    obtain ⟨-, -, -, hww⟩ := chooseAggrWitness_spec hw
    refine ⟨G, cs, tr, hww, hc, ?_⟩
    simp only [oracleGatedCalls, hw]
    exact fun _ _ h => h

/-- **Headline `RelativizedAfter` for oracle-gated generic `ix_aggr^O`** on
`oracleGatedAggrRecSystem` (where `Good` is `OracleGatedGood`, guaranteeing every accepted
aggregation node takes the witnessing `some` branch of `oracleGatedChildren` with zero fallback
to `[]`). Parameterized solely by the static key checks and the two callbacks `hChildWeak` and
`hAccepted`. -/
theorem relativizedAfter_ixAggr_generic (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs)) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA) := by
  have h := relativizedAfter_ixAggr_generic_twoKeyEntry R (idxA := idxA) hkA hwtA hkV hwtV
    hChildWeak hAccepted
  exact ⟨fun k l₀ l n hsetup hpre hAcc hGood c hc hlog =>
    h.stays k l₀ l n hsetup hpre hAcc hGood.1 c hc hlog⟩

/-- **`RelativizedAfter` for fixed-key `aggregation-c^O` on `twoKeyEntryRecSystemWeakM`** for any
caller-supplied `(children, calls)` (e.g. `fixedWeakSelectorM.children`), reusing
`fixedChild_pinnedWeak_of_acceptsG` and `twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace` on
fixed-key IxVM leaves and `twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace` on recursive children.
Does not require `keyRowWeightsMirrorOk` on `kV` or `hAccepted`. -/
theorem relativizedAfter_ixAggr_fixed_of_children {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA children calls k l n) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k) := by
  refine ⟨fun k l₀ l n hsetup hpre hAcc hGood c hc hlog => ?_⟩
  obtain ⟨G, childTr, hex, hsubLog⟩ := hExec k l₀ l n hsetup hpre hAcc hGood c hc
  exact accepts_of_fixedChildExec hkA hwtA hkV hChildWeak hsetup hpre hex
    (callsLogged_trans hsubLog hlog)

/-- **Headline `RelativizedAfter` for oracle-gated fixed-key `aggregation-c^O`** on
`oracleGatedFixedRecSystem`. -/
theorem relativizedAfter_ixAggr_fixed {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedFixedRecSystem kA kV sysA sysV TA TV idxA children calls) := by
  refine ⟨fun k l₀ l n hsetup hpre _ hGood c hc hlog => ?_⟩
  obtain ⟨G, childTr, hex, hsubLog⟩ := hGood.2.2 c hc
  exact accepts_of_fixedChildExec (children := children k) (calls := calls k)
    hkA hwtA hkV hChildWeak hsetup hpre hex (callsLogged_trans hsubLog hlog)

/-- Instantiate `RelativizedAggrCapstone.RelativizedAggrObligation` for generic `ix_aggr^O` on
`oracleGatedChildren` / `oracleGatedCalls`. -/
noncomputable def relativizedAfter_ixAggr_obligation (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs)) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA
      (oracleGatedChildren R kA kV idxA) where
  s₀ := s₀
  calls := oracleGatedCalls R kA kV idxA
  decA := hkA.dec
  chkA := hkA.chk
  sysA_eq := hkA.sys_eq
  decV := hkV.dec
  chkV := hkV.chk
  sysV_eq := hkV.sys_eq
  relativized := relativizedAfter_ixAggr_generic_twoKeyEntry R hkA hwtA hkV hwtV
    hChildWeak hAccepted

/-- Instantiate `RelativizedAggrObligation` for generic `ix_aggr^O` over any caller-supplied
`(children, calls)` (including `genericWeakSelectorM.children`). -/
def relativizedAfter_ixAggr_obligation_of_children (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ children k l n, ∃ G cs tr,
        OracleGatedAggrWitness R kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec R) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c)) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children where
  s₀ := s₀
  calls := calls
  decA := hkA.dec
  chkA := hkA.chk
  sysA_eq := hkA.sys_eq
  decV := hkV.dec
  chkV := hkV.chk
  sysV_eq := hkV.sys_eq
  relativized := relativizedAfter_ixAggr_generic_of_children R hkA hwtA hkV hwtV
    hChildWeak hAccepted children calls hMatch

/-- Instantiate `RelativizedAggrObligation` for fixed-key `aggregation-c^O` over any
caller-supplied `(children, calls)` (including `fixedWeakSelectorM.children`). -/
def relativizedAfter_ixAggr_fixed_obligation {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA children calls k l n) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children where
  s₀ := s₀
  calls := calls
  decA := hkA.dec
  chkA := hkA.chk
  sysA_eq := hkA.sys_eq
  decV := hkV.dec
  chkV := hkV.chk
  sysV_eq := hkV.sys_eq
  relativized := relativizedAfter_ixAggr_fixed_of_children hkA hwtA hkV hChildWeak
    children calls hExec

/-- `AcceptedSound` for `oracleGatedAggrRecSystem`: every accepted, witness-valid IxVM leaf
satisfies `LeafHolds`, and every accepted, witness-valid aggregation node carries an actual
`OracleGatedAggrWitness` whose `decodedChildren (childDec R) cs` equals `children` (no fallback to
`[]`). -/
theorem oracleGatedAggr_acceptedSound (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (k : Digest × Digest) :
    AcceptedSound (oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k)
      (IsVmNode kA kV)
      (LeafHolds kV (sysV.withFixedCommit default) TV)
      (OracleGatedInnerWitnessed R kA kV idxA k) := by
  refine ⟨fun l n _ hGood hvm => leafHolds_of_good hvm hGood.1, fun l n hAcc hGood hnotVm => ?_⟩
  obtain ⟨hAcc0, hgate⟩ := accepts_gate_inv hAcc
  have hA : IsAggrNode kA kV n := isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode hAcc0 hnotVm
  have hentry : entryClaimOk idxA n = true := aggrEntryGate_eq_true_iff.mp hgate hA
  have hvk : n.1 = setupVkA kA k := hGood.2.1 hA
  obtain ⟨G, cs, tr, hch, -, hw⟩ :=
    chooseAggrWitness_of_has (R := R) (kV := kV) ⟨hvk, hentry, hGood.2.2 hvk hentry⟩
  refine ⟨G, cs, tr, hw, ?_⟩
  change oracleGatedChildren R kA kV idxA k l n = _
  simp only [oracleGatedChildren, hch]

/-- Explicit AIR-to-`ObsFnV6` gate-extraction contract for the oracle-gated aggregation circuit
`kA^O` (legacy bundled form): every post-setup accepted aggregation node with a valid extracted
base-field witness (`twoKeyGood`) and matching `entryClaimOk idxA` induces a log-consistent
`OracleGatedAggrWitness`. Note that this bundled form hides probabilistic escape events
(`NoKeyCollision`, `AllowedBlobPins`, `SampleBoundG`); prefer the honest split
`OracleGateStructExtract` + `OracleGateBadEvents` below. -/
def OracleGateExtract (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ) : Prop :=
  ∀ (k : Digest × Digest) (l₀ l : Log ByteAns) (n : ByteNode),
    Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
    Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n →
    twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n →
    oracleGatedAggrGood R kA kV idxA k l n

/-- **Purely deterministic structural AIR-to-`ObsFnV6` extraction interface** for the oracle-gated
aggregation circuit `kA^O`: every post-setup accepted aggregation node with a valid extracted
base-field witness (`twoKeyGood`), matching `setupVkA kA k`, and `entryClaimOk idxA` induces a
log-consistent `OracleGatedStructWitness` (AIR-to-`ObsFnV6` derivation, `BoundClaim`,
`FieldArgsBounded`, and deterministic `< 2^40` / `entryClaimOk` / `claimLenOk` / `¬ ExternalCheck`
child bounds), with **zero** probabilistic escape assumptions (`NoKeyCollision`,
`AllowedBlobPins`, or `SampleBoundG`). -/
def OracleGateStructExtract (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ) : Prop :=
  ∀ (k : Digest × Digest) (l₀ l : Log ByteAns) (n : ByteNode),
    Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
    Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n →
    twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n →
    n.1 = setupVkA kA k → entryClaimOk idxA n = true →
    ∃ (G : ByteOracleFn) (ad : Digest32Words) (cs : List (Call F)) (tr : OracleTrace),
      (∀ x y, l.dlookup x = some y → G x = y) ∧
      OracleGatedStructWitness R kA kV idxA k n G ad cs tr

/-- **Log-level probabilistic escape event for `oracleGatedAggrRecSystem`**: some node `n` accepted
from `l` without fresh queries admits a log-consistent structural `ObsFnV6 W G` execution of
`MultiStark::ix_aggr` whose trace triggers `OracleGateTraceBadEvents` (`¬ NoKeyCollision`,
`¬ AllowedBlobPins`, or `¬ SampleBoundG G 64 cs`). -/
def OracleGateBadEvents (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) : Prop :=
  ∃ (n : ByteNode) (G : ByteOracleFn) (ad : Digest32Words)
    (cs : List (Call F)) (tr : OracleTrace),
    Outcome ((templateVerifier kA kV sysA sysV TA TV idxA).verifyM n) l true l ∧
    n.1 = setupVkA kA k ∧ entryClaimOk idxA n = true ∧
    (∀ x y, l.dlookup x = some y → G x = y) ∧
    OracleGatedStructWitness R kA kV idxA k n G ad cs tr ∧
    OracleGateTraceBadEvents R kA kV k G ad cs

/-- Absence of `OracleGateBadEvents` upgrades deterministic `OracleGateStructExtract` to
`oracleGatedAggrGood` on any node accepted from `l` without fresh queries. -/
theorem oracleGatedAggrGood_of_structExtract_noBadEvents {R : RepIface} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hStruct : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    {k : Digest × Digest} {l₀ l : Log ByteAns} {n : ByteNode}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hst : Outcome ((templateVerifier kA kV sysA sysV TA TV idxA).verifyM n) l true l)
    (htg : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n)
    (hnoBad : ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA k l) :
    oracleGatedAggrGood R kA kV idxA k l n := by
  intro hvk hentry
  obtain ⟨G, ad, cs, tr, hG, hsw⟩ :=
    hStruct k l₀ l n hsetup hpre (accepts_of_outcome hst) htg hvk hentry
  have hnb : ¬ OracleGateTraceBadEvents R kA kV k G ad cs := fun hbad =>
    hnoBad ⟨n, G, ad, cs, tr, hst, hvk, hentry, hG, hsw, hbad⟩
  exact ⟨G, cs, tr, hG, oracleGatedAggrWitness_of_struct_noBadEvents hsw hnb⟩

/-- Direct 123-bit post-setup relativized-ROM PCD soundness for `oracleGatedAggrRecSystem`
(oracle-consistent form in `resolveTreeAfter`), discharging `RelativizedAfter`, `AcceptedSound`,
and `SimKnowledgeSoundDepAfterLoad` (from `twoKeyWeakM_simKnowledgeSoundLoad` + `hGateExtract`)
with zero `ChildKnowledgeAfter`, zero existential `verifyM`, and zero depth or branching-factor
loss. -/
theorem ixAggr_oracleGate_pcd_bits_123 (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (hGateExtract : OracleGateExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hkA.dec hkA.chk
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hkV.dec hkV.chk
  cases Option.some.inj (hsA'.symm.trans hkA.sys_eq)
  cases Option.some.inj (hsV'.symm.trans hkV.sys_eq)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V RS NS
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hSim0 := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep0 := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (hSim0.gate (aggrEntryGate kA kV idxA))
  have hSimDep : SimKnowledgeSoundDepAfterLoad (templateSetup sysA TA sysV TV)
      (fun k => (RS k).verifier) (fun k => (RS k).Good)
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV))
      fun Q' W' => ∑ i : Bool,
        Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr
          (bif i then aiurProfile kA else aiurProfile kV)
          (bif i then sysA.withFixedCommit default else sysV.withFixedCommit default)
          (bif i then TA else TV) ((NS + Q') + V.queries)
          (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W' i +
            V.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) := by
    intro A' adv' Q' W' hQ' root' hW'
    refine (prob_mono_of_outcome
      (E' := fun _ l => BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) l)
      fun r l hout hbad => ?_).trans (hSimDep0 A' adv' Q' W' hQ' root' hW')
    obtain ⟨l₀, _, hsetup, _, _, hpre⟩ := outcome_experimentAfter hout
    obtain ⟨n, hst, hng⟩ := hbad
    refine ⟨n, hst, fun htg => hng ⟨htg, ?_, ?_⟩⟩
    · exact fun hA => aggrNode_key_eq_setupVkA hkA.decode_keyWith hsetup hpre
        (accepts_of_outcome hst) hA
    · exact hGateExtract r.1.1 l₀ l n hsetup hpre (accepts_of_outcome hst) htg
  have hRel := relativizedAfter_ixAggr_generic R (idxA := idxA) hkA hwtA hkV hwtV hChildWeak
    hAccepted
  have hAcc := oracleGatedAggr_acceptedSound R kA kV sysA sysV TA TV idxA
  have hcore := relativized_pcd_sound_afterSetup_of_sim_load (R := RS)
    (Leaf := fun _ => IsVmNode kA kV)
    (Holds := fun _ => LeafHolds kV (sysV.withFixedCommit default) TV)
    (Witnessed := OracleGatedInnerWitnessed R kA kV idxA)
    (M := 2 ^ 256) (by positivity) (fun _ => Cryptix.CertiFRI.P3.card_digest.ge)
    hRel hSimDep hAcc TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      have hp : pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
        oracleGatedChildren_pruneLeaves R kA kV idxA k
      rw [hp] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpR : ∀ k, pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
    fun k => oracleGatedChildren_pruneLeaves R kA kV idxA k
  simp only [hpR] at hcore
  change prob _ (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
    (experimentAfter (fun _ => V) _ adv root)) [] ≤ _ at hcore
  rw [experimentAfter_const] at hcore
  have h123 := twoKeyTightErr_sum_bits_123_weak hkA.dec hkA.chk hkA.sys_eq
    hkV.dec hkV.chk hkV.sys_eq
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (oracleGatedChildren R kA kV idxA (default, default))
    (oracleGatedCalls R kA kV idxA (default, default)) Q W
  have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardCast] at hcore
  exact hcore.trans (add_le_add h123 le_rfl)

/-- Logged twin of `ixAggr_oracleGate_pcd_bits_123` (no `+ 1 / 2 ^ 256` term). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123 (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (hGateExtract : OracleGateExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hkA.dec hkA.chk
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hkV.dec hkV.chk
  cases Option.some.inj (hsA'.symm.trans hkA.sys_eq)
  cases Option.some.inj (hsV'.symm.trans hkV.sys_eq)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V RS NS
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hSim0 := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep0 := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (hSim0.gate (aggrEntryGate kA kV idxA))
  have hSimDep : SimKnowledgeSoundDepAfterLoad (templateSetup sysA TA sysV TV)
      (fun k => (RS k).verifier) (fun k => (RS k).Good)
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV))
      fun Q' W' => ∑ i : Bool,
        Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr
          (bif i then aiurProfile kA else aiurProfile kV)
          (bif i then sysA.withFixedCommit default else sysV.withFixedCommit default)
          (bif i then TA else TV) ((NS + Q') + V.queries)
          (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W' i +
            V.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) := by
    intro A' adv' Q' W' hQ' root' hW'
    refine (prob_mono_of_outcome
      (E' := fun _ l => BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) l)
      fun r l hout hbad => ?_).trans (hSimDep0 A' adv' Q' W' hQ' root' hW')
    obtain ⟨l₀, _, hsetup, _, _, hpre⟩ := outcome_experimentAfter hout
    obtain ⟨n, hst, hng⟩ := hbad
    refine ⟨n, hst, fun htg => hng ⟨htg, ?_, ?_⟩⟩
    · exact fun hA => aggrNode_key_eq_setupVkA hkA.decode_keyWith hsetup hpre
        (accepts_of_outcome hst) hA
    · exact hGateExtract r.1.1 l₀ l n hsetup hpre (accepts_of_outcome hst) htg
  have hRel := relativizedAfter_ixAggr_generic R (idxA := idxA) hkA hwtA hkV hwtV hChildWeak
    hAccepted
  have hAcc := oracleGatedAggr_acceptedSound R kA kV sysA sysV TA TV idxA
  have hcore := relativized_pcd_sound_afterSetup_logged_of_sim_load (R := RS)
    (Leaf := fun _ => IsVmNode kA kV)
    (Holds := fun _ => LeafHolds kV (sysV.withFixedCommit default) TV)
    (Witnessed := OracleGatedInnerWitnessed R kA kV idxA)
    hRel hSimDep hAcc TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      have hp : pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
        oracleGatedChildren_pruneLeaves R kA kV idxA k
      rw [hp] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpR : ∀ k, pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
    fun k => oracleGatedChildren_pruneLeaves R kA kV idxA k
  simp only [hpR] at hcore
  change prob _ (experimentAfter (fun _ => V) _ adv root) [] ≤ _ at hcore
  rw [experimentAfter_const] at hcore
  exact hcore.trans (twoKeyTightErr_sum_bits_123_weak hkA.dec hkA.chk hkA.sys_eq
    hkV.dec hkV.chk hkV.sys_eq
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (oracleGatedChildren R kA kV idxA (default, default))
    (oracleGatedCalls R kA kV idxA (default, default)) Q W)

/-! ### Honest Bad-Event Accounting: Explicit-Disjunct & Adaptive Byte-ROM-Charged PCD -/

/-- Helper factoring `ixAggr_oracleGate_pcd_bits_123_explicit_badEvents` over any `RelativizedAfter`
proof for `oracleGatedAggrRecSystem` (shared between `RelativizedAggrCore` and callback-free
`RelativizedAggr`). -/
theorem ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_of_rel (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hkV : KeyFamilyOk vkV kV sysV TV)
    (hRel : RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hkA.dec hkA.chk
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hkV.dec hkV.chk
  cases Option.some.inj (hsA'.symm.trans hkA.sys_eq)
  cases Option.some.inj (hsV'.symm.trans hkV.sys_eq)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V RS NS
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hSim0 := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep0 := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (hSim0.gate (aggrEntryGate kA kV idxA))
  have hAcc := oracleGatedAggr_acceptedSound R kA kV sysA sysV TA TV idxA
  let E₀ := experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root
  have hsplit :
      prob (fun rl l' => rl.1.2 = true ∧
          (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
            ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
          ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
          TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
        (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) [] ≤
      prob (fun rl _ => BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) rl.2)
        (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) [] +
      prob (fun rl l' =>
          (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
            ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
          ¬ ValidTreeCallsLogged (RS rl.1.1.1) rl.2 (root rl.1.1) d)
        (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) [] := by
    refine prob_le_add_of_outcome fun ⟨r, l⟩ l' hout ⟨hacc, hcon, hnoBad, hfail⟩ => ?_
    obtain ⟨hr, -⟩ := Ix.Cert.Aggr.RelativizedRom.outcome_resolveWith hout
    by_cases hlog : ValidTreeCallsLogged (RS r.1.1) l (root r.1) d
    · refine Or.inl ?_
      rw [← experimentAfter_const] at hr
      obtain ⟨l₀, _, hsetup, _, hv, hpre⟩ := outcome_experimentAfter hr
      have hroot : Outcome ((RS r.1.1).verifier.verifyM (root r.1)) l true l :=
        (hacc ▸ hv).replay (List.prefix_refl _)
      by_contra hnb2
      have hnbRS : ¬ BadLog (RS r.1.1).verifier (RS r.1.1).Good l := by
        rintro ⟨n, hst, hng⟩
        have htg : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
            (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n :=
          Classical.byContradiction fun hntg => hnb2 ⟨n, hst, hntg⟩
        exact hng ⟨htg,
          fun hA => aggrNode_key_eq_setupVkA hkA.decode_keyWith hsetup hpre
            (accepts_of_outcome hst) hA,
          oracleGatedAggrGood_of_structExtract_noBadEvents hStructExtract hsetup hpre hst htg
            hnoBad⟩
      have hall := Ix.Cert.Aggr.RelativizedRomSetup.all_relativizedValid_after_of_not_badLog
        hRel hsetup hpre hroot hnbRS hlog
      exact hNotFails r.1.1 l (root r.1) hall
        (fun l' n hv' hvm => (hAcc r.1.1).leaf l' n (accepts_of_outcome hv'.1) hv'.2 hvm)
        (fun l' n hv' hnv => (hAcc r.1.1).inner l' n (accepts_of_outcome hv'.1) hv'.2 hnv)
        hfail
    · exact Or.inr ⟨hcon, hlog⟩
  have h1 :
      prob (fun rl _ => BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) rl.2)
        (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
    rw [resolveTreeAfter, Ix.Cert.Aggr.RelativizedRom.prob_resolveWith_fst
      (E := fun (_ : ((Digest × Digest) × A) × Bool) l =>
        BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) l)]
    have hsim := hSimDep0 A adv Q W hQ root hW
    rw [experimentAfter_const] at hsim
    have h123 := twoKeyTightErr_sum_bits_123_weak hkA.dec hkA.chk hkA.sys_eq
      hkV.dec hkV.chk hkV.sys_eq
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (oracleGatedChildren R kA kV idxA (default, default))
      (oracleGatedCalls R kA kV idxA (default, default)) Q W
    exact (le_min (prob_le_one _ _ _) hsim).trans h123
  have h2 :
      prob (fun rl l' =>
          (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
            ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
          ¬ ValidTreeCallsLogged (RS rl.1.1.1) rl.2 (root rl.1.1) d)
        (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) [] ≤
      1 / (2 : ℝ) ^ 256 := by
    have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hcardCast]
    exact Ix.Cert.Aggr.RelativizedRomSetup.prob_unlogged_after_le_inv_card
      E₀ RS (fun r => r.1.1) (fun r => root r.1) d (M := 2 ^ 256) (by positivity)
      (fun _ => Cryptix.CertiFRI.P3.card_digest.ge)
  exact hsplit.trans (add_le_add h1 h2)

/-- Logged helper factoring `ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents` over any
`RelativizedAfter` proof for `oracleGatedAggrRecSystem` (no `+ 1 / 2 ^ 256` term). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_of_rel (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hkV : KeyFamilyOk vkV kV sysV TV)
    (hRel : RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA r.1.1 l ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hkA.dec hkA.chk
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hkV.dec hkV.chk
  cases Option.some.inj (hsA'.symm.trans hkA.sys_eq)
  cases Option.some.inj (hsV'.symm.trans hkV.sys_eq)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V RS NS
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hSim0 := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep0 := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (hSim0.gate (aggrEntryGate kA kV idxA))
  have hAcc := oracleGatedAggr_acceptedSound R kA kV sysA sysV TA TV idxA
  have hmono :
      prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
          ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA r.1.1 l ∧
          TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      prob (fun _ l => BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) l)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] := by
    refine prob_mono_of_outcome fun r l hr ⟨hacc, hlog, hnoBad, hfail⟩ => ?_
    rw [← experimentAfter_const] at hr
    obtain ⟨l₀, _, hsetup, _, hv, hpre⟩ := outcome_experimentAfter hr
    have hroot : Outcome ((RS r.1.1).verifier.verifyM (root r.1)) l true l :=
      (hacc ▸ hv).replay (List.prefix_refl _)
    by_contra hnb2
    have hnbRS : ¬ BadLog (RS r.1.1).verifier (RS r.1.1).Good l := by
      rintro ⟨n, hst, hng⟩
      have htg : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n :=
        Classical.byContradiction fun hntg => hnb2 ⟨n, hst, hntg⟩
      exact hng ⟨htg,
        fun hA => aggrNode_key_eq_setupVkA hkA.decode_keyWith hsetup hpre
          (accepts_of_outcome hst) hA,
        oracleGatedAggrGood_of_structExtract_noBadEvents hStructExtract hsetup hpre hst htg
          hnoBad⟩
    have hall := Ix.Cert.Aggr.RelativizedRomSetup.all_relativizedValid_after_of_not_badLog
      hRel hsetup hpre hroot hnbRS hlog
    exact hNotFails r.1.1 l (root r.1) hall
      (fun l' n hv' hvm => (hAcc r.1.1).leaf l' n (accepts_of_outcome hv'.1) hv'.2 hvm)
      (fun l' n hv' hnv => (hAcc r.1.1).inner l' n (accepts_of_outcome hv'.1) hv'.2 hnv)
      hfail
  have hsim := hSimDep0 A adv Q W hQ root hW
  rw [experimentAfter_const] at hsim
  have h123 := twoKeyTightErr_sum_bits_123_weak hkA.dec hkA.chk hkA.sys_eq
    hkV.dec hkV.chk hkV.sys_eq
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (oracleGatedChildren R kA kV idxA (default, default))
    (oracleGatedCalls R kA kV idxA (default, default)) Q W
  exact hmono.trans ((le_min (prob_le_one _ _ _) hsim).trans h123)

/-- **123-bit post-setup relativized-ROM PCD soundness with explicit bad-event separation
(`ixAggr_oracleGate_pcd_bits_123_explicit_badEvents`):**
Replaces the bundled `OracleGateExtract` of `ixAggr_oracleGate_pcd_bits_123` with purely
deterministic structural extraction (`OracleGateStructExtract`), exposing the probabilistic escape
events (`OracleGateBadEvents`: `¬ NoKeyCollision ∨ ¬ AllowedBlobPins ∨ ¬ SampleBoundG G 64 cs`)
explicitly in the event (equivalently: except with probability `≤ work / 2 ^ 123 + 1 / 2 ^ 256`,
acceptance + oracle consistency implies `¬ TreeFails ∨ OracleGateBadEvents`). -/
theorem ixAggr_oracleGate_pcd_bits_123_explicit_badEvents (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_of_rel R s₀ hkA hkV
    (relativizedAfter_ixAggr_generic R (idxA := idxA) hkA hwtA hkV hwtV hChildWeak hAccepted)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- Logged twin of `ixAggr_oracleGate_pcd_bits_123_explicit_badEvents` (no `+ 1 / 2 ^ 256`). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA r.1.1 l ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_of_rel R s₀ hkA hkV
    (relativizedAfter_ixAggr_generic R (idxA := idxA) hkA hwtA hkV hwtV hChildWeak hAccepted)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-! ### Adaptive Byte-ROM Failure Charging for `OracleGateBadEvents` -/

/-- Oracle-parametric challenger-query log coverage for `SampleBoundG G 64 cs`: every represented
field draw `SampleCall st c` in `cs` has at most `56` buffered words (`8 * 56` bytes), and when
its output buffer is empty, the corresponding `v6Batch` transcript query `tq (gadgetState st).input`
is logged in `l`. Unlike `FixedSamples.Covered`, this requires **no** BLAKE3-to-oracle equality
because `G` already agrees with `l` on every logged query. -/
def SampleQueriesCoveredG (l : Log ByteAns) (cs : List (Call F)) : Prop :=
  ∀ {st : ChallengerState} {c : Call F}, c ∈ cs → Refine.Lenient.SampleCall st c →
    byteListLen st.output ≤ 8 * 56 ∧
      (st.output = .nil → ∃ d : Digest,
        l.dlookup (Cryptix.CertiFRI.P3.HonestRunOracle.tq (WireBridge.gadgetState st).input) =
          some d)

/-- Explicit byte-ROM coverage for a `B2M16`-hashed key/blob byte array `b`: its 32-byte `B2M16`
prefix `digest32ToP3 (b2m16Prefix32 b.data.toList)` is recorded in `l` at
`Cryptix.CertiFRI.P3.ByteTranscript.tInput .v6Batch b`. -/
def KeyHashCovered (l : Log ByteAns) (b : ByteArray) : Prop :=
  l.dlookup (Cryptix.CertiFRI.P3.ByteTranscript.tInput .v6Batch b) =
    some (digest32ToP3 (b2m16Prefix32 b.data.toList))

private theorem read_len_og (bs : ByteList) :
    byteListLen (readU8 bs).rest ≤ byteListLen bs - 1 := by
  cases bs with
  | nil => simp [readU8, byteListLen]
  | cons b t =>
    rw [readU8]
    split <;> simp [byteListLen]

private theorem pop_len_og (bs : ByteList) :
    byteListLen (pop8Bytes bs).state.output ≤ byteListLen bs - 8 := by
  unfold pop8Bytes
  dsimp only
  repeat' first | apply le_trans (read_len_og _) | apply Nat.sub_le_sub_right
  omega

private theorem rev_len_og (bs acc : ByteList) :
    byteListLen (byteListRevOnto bs acc) = byteListLen bs + byteListLen acc := by
  induction bs generalizing acc with
  | nil => simp [byteListRevOnto, byteListLen]
  | cons x xs ih => rw [byteListRevOnto, ih, byteListLen, byteListLen]; omega

private theorem drainG_og (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState), byteListLen st.output ≤ 8 * n →
      ∃ j ≤ n, (RefineG.Transcript.drawnG G st j).output = .nil
  | 0, st, len => by
    refine ⟨0, le_rfl, ?_⟩
    cases e : st.output <;> simp [RefineG.Transcript.drawnG, e]
    simp [e, byteListLen] at len
  | n + 1, st, len => by
    cases e : st.output with
    | nil => exact ⟨0, Nat.zero_le _, e⟩
    | cons b t =>
      have next : byteListLen (chSample8G G st).state.output ≤ 8 * n := by
        simp only [chSample8G, e]
        exact le_trans (pop_len_og _) (by rw [e] at len; omega)
      obtain ⟨j, hj, emp⟩ := drainG_og G n _ next
      exact ⟨j + 1, by omega, emp⟩

private theorem stateRel_og {st : ChallengerState} {c : Call F}
    (call : Refine.Lenient.SampleCall st c) (emp : st.output = .nil) :
    ChallengerRel st (WireBridge.gadgetState st) := by
  obtain ⟨_, _, _, _, ⟨i, hi, _⟩, _, small⟩ := call
  refine ⟨?_, ?_, by omega, ?_, rfl, rfl, rfl⟩
  · rw [hi]
    exact Refine.Transcript.validBytes_ofBytes i
  · rw [emp]; trivial
  · rw [emp]; rfl

private theorem sampleState_eq_of_tq_eq {s t : ChallengerState} {c d : Call F}
    (cs : Refine.Lenient.SampleCall s c) (ct : Refine.Lenient.SampleCall t d)
    (es : s.output = .nil) (et : t.output = .nil)
    (eq : Cryptix.CertiFRI.P3.HonestRunOracle.tq (WireBridge.gadgetState s).input =
      Cryptix.CertiFRI.P3.HonestRunOracle.tq (WireBridge.gadgetState t).input) : s = t := by
  have bytes := congrArg (fun b : ByteArray => ofBytes b.data.toList)
    (Cryptix.CertiFRI.P3.HonestRunOracle.tq_injective eq)
  simp only [WireBridge.gadgetState_input] at bytes
  rw [Refine.Transcript.ofBytes_toUInt8List _ (stateRel_og cs es).validInput,
      Refine.Transcript.ofBytes_toUInt8List _ (stateRel_og ct et).validInput] at bytes
  cases s; cases t
  congr
  exact es.trans et.symm

/-- Oracle-parametric twin of `Refine.Lenient.chSampleGlF_of_sampleBaseWith`: `chSampleGlGF G fuel`
accepts whenever CertiFRI's `sampleBaseWith (transcriptOf .v6Batch G) fuel` accepts. -/
theorem chSampleGlGF_of_sampleBaseWithG (G : ByteOracleFn) :
    ∀ (fuel : Nat) {st : ChallengerState}
      {s : Cryptix.CertiFRI.P3.ChallengerState} {a : Goldilocks}
      {s' : Cryptix.CertiFRI.P3.ChallengerState},
      ChallengerRel st s →
      Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith
        (Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G) fuel s = some (a, s') →
      (Refine.LenientG.chSampleGlGF G fuel st).ok = 1
  | 0, _, _, _, _, _, hs => by simp [Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith] at hs
  | fuel + 1, st, s, a, s', hrel, hs => by
    obtain ⟨hvW, hwEq, hrel'⟩ := CompressWrapCoreSpecG.chSample8G_eq_sampleWord G hrel
    have hlt64 : u64BytesToNat (chSample8G G st).word < 2 ^ 64 :=
      CompressWrapSpec.u64BytesToNat_lt _ hvW
    have hp3_toNat :
        (Cryptix.CertiFRI.P3.ChallengerState.sampleWord
          (Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G) s).1.toNat =
          u64BytesToNat (chSample8G G st).word := by
      rw [← hwEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    unfold Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith at hs
    simp only [hrel.notExhausted, Bool.false_eq_true, ↓reduceIte] at hs
    unfold Refine.LenientG.chSampleGlGF chSampleGlFuelG
    by_cases hltP : glLtPBytes (chSample8G G st).word = 1
    · simp only [hltP, beq_self_eq_true, ↓reduceIte]
    · have hbf : (glLtPBytes (chSample8G G st).word == 1) = false := beq_false_of_ne hltP
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hgeP : ¬ u64BytesToNat (chSample8G G st).word < glPrime :=
        fun h => hltP ((CompressWrapSpec.glLtPBytes_eq_one_iff hvW).mpr h)
      have hgeU64 : ¬ (Cryptix.CertiFRI.P3.ChallengerState.sampleWord
          (Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G) s).1 <
            (18446744069414584321 : UInt64) := by
        rw [UInt64.lt_iff_toNat_lt, hp3_toNat]
        exact hgeP
      have hofCan :
          Cryptix.CertiFRI.P3.Goldilocks.ofCanonical?
            (Cryptix.CertiFRI.P3.ChallengerState.sampleWord
              (Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G) s).1 = none := by
        unfold Cryptix.CertiFRI.P3.Goldilocks.ofCanonical?
        rw [dite_eq_right hgeU64]
      rw [hofCan] at hs
      exact chSampleGlGF_of_sampleBaseWithG G fuel hrel' hs

/-- Failure of `SampleBoundG G 64 cs` isolates a represented field draw in `cs` that rejects at
least `64` consecutive words before accepting. -/
theorem sampleBoundG_failure {G : ByteOracleFn} {cs : List (Call F)}
    (failed : ¬ RefineG.Transcript.SampleBoundG G 64 cs) :
    ∃ (c : Call F) (st : ChallengerState) (k : Nat),
      c ∈ cs ∧ Refine.Lenient.SampleCall st c ∧
      64 ≤ k ∧
      (∀ j, j < k → RefineG.Transcript.RejectsG G (RefineG.Transcript.drawnG G st j)) ∧
      ¬ RefineG.Transcript.RejectsG G (RefineG.Transcript.drawnG G st k) ∧
      (∀ j, j ≤ k → ∃ c' ∈ cs, Refine.Lenient.SampleCall (RefineG.Transcript.drawnG G st j) c') := by
  by_contra hnone
  apply failed
  apply RefineG.Transcript.sampleBoundG_of_fields
  intro st ip op r h h' cs' log' hmem hsub hs ob
  by_contra hrej64
  obtain ⟨k, hrej, hacc, hcalls, -, -, -⟩ :=
    RefineG.Transcript.ch_sample_field_runG cs'.length le_rfl hs ob
  have hlate : 64 ≤ k := by
    by_contra hsmall
    have hlt : k + 1 ≤ 64 := by omega
    have hok := RefineG.Transcript.chSampleGlGF_acceptsG hrej hacc
    exact hrej64 (by
      rw [Refine.LenientG.chSampleGlGF_mono hlt (by rw [hok]; exact Nat.one_ne_zero)]
      exact hok)
  apply hnone
  refine ⟨⟨"Transcript::ch_sample_field", [ip, op], h⟩, st, k, hmem, ⟨rfl, ip, op, rfl, hs⟩,
    hlate, hrej, hacc, fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨_, hmem, rfl, ip, op, rfl, hs⟩
  | succ j' =>
    obtain ⟨c', hc', hsc'⟩ := hcalls (j' + 1) (by omega) hj
    exact ⟨c', hsub c' hc', hsc'⟩

/-- **Oracle-parametric adaptive sampling reduction (`sampleBoundG_not_of_covered_implies_hasTwoAllNonCan`):**
Whenever `G` agrees with the ROM log `l` and `cs` satisfies `SampleQueriesCoveredG l cs`, failure
of `SampleBoundG G 64 cs` forces two distinct logged digests with all four sampled words
non-canonical (`WireBridge.StrictGap.HasTwoAllNonCan l`), charging at most `Q^2 / 2^257` in the
byte ROM via `WireBridge.StrictGap.prob_hasTwoAllNonCan_le_pow257`. -/
theorem sampleBoundG_not_of_covered_implies_hasTwoAllNonCan {G : ByteOracleFn} {l : Log ByteAns}
    {cs : List (Call F)}
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hcov : SampleQueriesCoveredG l cs)
    (hfail : ¬ RefineG.Transcript.SampleBoundG G 64 cs) :
    WireBridge.StrictGap.HasTwoAllNonCan l := by
  have rejected_digest : ∀ {st : ChallengerState} {c : Call F},
      c ∈ cs → Refine.Lenient.SampleCall st c → st.output = .nil →
      (∀ a, a < 4 → RefineG.Transcript.RejectsG G (RefineG.Transcript.drawnG G st a)) →
      ∃ d : Digest,
        l.dlookup (Cryptix.CertiFRI.P3.HonestRunOracle.tq (WireBridge.gadgetState st).input) =
          some d ∧
        WireBridge.StrictGap.allFourNonCanonical d := by
    intro st c hmem hcall hemp hrej4
    obtain ⟨d, hhit⟩ := (hcov hmem hcall).2 hemp
    refine ⟨d, hhit, ?_⟩
    by_contra hnotAll
    have hhash : Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G
        (WireBridge.gadgetState st).input = d.toBytes := by
      unfold Cryptix.CertiFRI.P3.ByteOracle.transcriptOf
      exact congrArg Digest.toBytes (hG _ _ hhit)
    have hsome := WireBridge.StrictGap.sampleBaseWith_4_isSome_of_not_allFourNonCanonical
      (Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G)
      (s := WireBridge.gadgetState st) rfl
      (by simp [WireBridge.gadgetState, hemp, byteListToUInt8List]) hhash hnotAll
    obtain ⟨⟨a, t⟩, ht⟩ := Option.isSome_iff_exists.mp hsome
    have hok := chSampleGlGF_of_sampleBaseWithG G 4 (stateRel_og hcall hemp) ht
    have h0 : Refine.LenientG.chSampleGlGF G (4 + 0) st =
        Refine.LenientG.chSampleGlGF G 0 (RefineG.Transcript.drawnG G st 4) :=
      RefineG.Transcript.chSampleGlGF_drawnG G 4 0 st hrej4
    simp only [Nat.add_zero] at h0
    rw [h0] at hok
    simp [Refine.LenientG.chSampleGlGF, chSampleGlFuelG] at hok
  obtain ⟨c, st, k, hmem, hcall, hlate, hrej, hacc, hcalls⟩ := sampleBoundG_failure hfail
  obtain ⟨i, hi, ei⟩ := drainG_og G 56 st (hcov hmem hcall).1
  have hnext : byteListLen (RefineG.Transcript.drawnG G st (i + 1)).output ≤ 8 * 3 := by
    rw [RefineG.Transcript.drawnG_add]
    change byteListLen (chSample8G G (RefineG.Transcript.drawnG G st i)).state.output ≤ 8 * 3
    simp only [chSample8G, ei]
    refine le_trans (pop_len_og _) ?_
    rw [rev_len_og, CompressWrapSpec.byteListLen_digest32Onto, byteListLen]
  obtain ⟨n, hn, en⟩ := drainG_og G 3 _ hnext
  let j := i + 1 + n
  have ej : (RefineG.Transcript.drawnG G st j).output = .nil := by
    rw [RefineG.Transcript.drawnG_add]; exact en
  have hj : j ≤ 60 := by unfold j; omega
  obtain ⟨c₁, m₁, h₁⟩ := hcalls i (by omega)
  obtain ⟨c₂, m₂, h₂⟩ := hcalls j (by omega)
  obtain ⟨d₁, hit₁, bad₁⟩ := rejected_digest m₁ h₁ ei fun a ha => by
    rw [← RefineG.Transcript.drawnG_add]
    exact hrej _ (by omega)
  obtain ⟨d₂, hit₂, bad₂⟩ := rejected_digest m₂ h₂ ej fun a ha => by
    rw [← RefineG.Transcript.drawnG_add]
    exact hrej _ (by omega)
  refine two_le_countAllNonCan_of_two_entries ?_ hit₁ hit₂ bad₁ bad₂
  intro eq
  have ij := RefineG.Transcript.drawnG_injective hrej hacc (by omega : i ≤ k) (by omega : j ≤ k)
    (sampleState_eq_of_tq_eq h₁ h₂ ei ej eq)
  unfold j at ij
  omega

/-- A violated `NoKeyCollision x y` whose inputs are `KeyHashCovered` in `l` implies
`Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l`. -/
theorem digestCollision_of_not_noKeyCollision {l : Log ByteAns} {x y : ByteArray}
    (hx : KeyHashCovered l x) (hy : KeyHashCovered l y) (hbad : ¬ NoKeyCollision x y) :
    Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l := by
  have ⟨haddr, hne⟩ : b2m16Addr x.data.toList = b2m16Addr y.data.toList ∧ x ≠ y := by
    by_contra h
    exact hbad fun haddr => Classical.byContradiction fun hne => h ⟨haddr, hne⟩
  have hbh : b2m16Prefix32 x.data.toList = b2m16Prefix32 y.data.toList :=
    b2m16Prefix32_of_addr_eq haddr
  by_contra hnc
  have hmemX := List.of_mem_dlookup hx
  have hmemY := List.of_mem_dlookup hy
  have hq := Cryptix.CertiFRI.Oracle.eq_of_not_logCollision hnc hmemX hmemY
    (z := digest32ToP3 (b2m16Prefix32 x.data.toList)) rfl (by rw [hbh])
  exact hne (Cryptix.CertiFRI.P3.ByteTranscript.tInput_inj hq)

/-- A violated `AllowedBlobPins kA kV k ad` anchored at a canonical 144-byte `allowBlob` whose
`B2M16` packed digest matches `ad`, with `KeyHashCovered` for `allowBlob` and every colliding
144-byte blob, implies `Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l`. -/
theorem digestCollision_of_not_allowedBlobPins {l : Log ByteAns} {kA kV : Key}
    {k : Digest × Digest} {ad : Digest32Words} (allowBlob : List UInt8)
    (had : ad = b2m16KeyDigest allowBlob)
    (hV : allowedV64 allowBlob = b2m16Addr (setupVkV kV k).data.toList)
    (hA : allowedA64 allowBlob = b2m16Addr (setupVkA kA k).data.toList)
    (hcovAllow : KeyHashCovered l ⟨allowBlob.toArray⟩)
    (hcovCol : ∀ blob : List UInt8, blob.length = 144 →
      b2m16KeyDigest blob = b2m16KeyDigest allowBlob → blob ≠ allowBlob →
      KeyHashCovered l ⟨blob.toArray⟩)
    (hbad : ¬ AllowedBlobPins kA kV k ad) :
    Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l := by
  have ⟨blob, hlen, hkd, hne⟩ :
      ∃ blob : List UInt8, blob.length = 144 ∧ b2m16KeyDigest blob = b2m16KeyDigest allowBlob ∧
        blob ≠ allowBlob := by
    by_contra hnone
    apply hbad
    refine allowedBlobPins_of_noCollision allowBlob had hV hA fun blob hlen hkd => ?_
    by_contra hne
    exact hnone ⟨blob, hlen, hkd, hne⟩
  have hbh : b2m16Prefix32 blob = b2m16Prefix32 allowBlob :=
    Refine.Range.packDigest_inj hkd
  have hneArr : (⟨blob.toArray⟩ : ByteArray) ≠ ⟨allowBlob.toArray⟩ := by
    intro h
    have hdata : blob.toArray = allowBlob.toArray := congrArg ByteArray.data h
    exact hne (by simpa using congrArg Array.toList hdata)
  by_contra hnc
  have hmemX := List.of_mem_dlookup (hcovCol blob hlen hkd hne)
  have hmemY := List.of_mem_dlookup hcovAllow
  have hx' : (⟨blob.toArray⟩ : ByteArray).data.toList = blob := Array.toList_toArray blob
  have hy' : (⟨allowBlob.toArray⟩ : ByteArray).data.toList = allowBlob :=
    Array.toList_toArray allowBlob
  have hq := Cryptix.CertiFRI.Oracle.eq_of_not_logCollision hnc hmemX hmemY
    (z := digest32ToP3 (b2m16Prefix32 blob))
    (by simp [hx']) (by simp [hy', hbh])
  exact hneArr (Cryptix.CertiFRI.P3.ByteTranscript.tInput_inj hq)

/-- Explicit byte-ROM coverage of all probabilistic escape events in `OracleGateBadEvents`:
on every accepted structural `ObsFnV6` witness triggering `OracleGateTraceBadEvents`,
1. any colliding child key and its target setup key (`setupVkA` / `setupVkV`) are `KeyHashCovered`,
2. any `¬ AllowedBlobPins` witness is anchored at a canonical `allowBlob` whose `KeyHashCovered`
   holds alongside any colliding 144-byte preimage, and
3. any `¬ SampleBoundG G 64 cs` trace has `SampleQueriesCoveredG l cs`. -/
def OracleGateBadEventsRomCovered (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) : Prop :=
  ∀ (n : ByteNode) (G : ByteOracleFn) (ad : Digest32Words)
    (cs : List (Call F)) (tr : OracleTrace),
    Outcome ((templateVerifier kA kV sysA sysV TA TV idxA).verifyM n) l true l →
    n.1 = setupVkA kA k → entryClaimOk idxA n = true →
    (∀ x y, l.dlookup x = some y → G x = y) →
    OracleGatedStructWitness R kA kV idxA k n G ad cs tr →
    (∀ i < (childChecks cs).length,
      (¬ NoKeyCollision (childDec R cs i).1 (setupVkA kA k) →
        KeyHashCovered l (childDec R cs i).1 ∧ KeyHashCovered l (setupVkA kA k)) ∧
      (¬ NoKeyCollision (childDec R cs i).1 (setupVkV kV k) →
        KeyHashCovered l (childDec R cs i).1 ∧ KeyHashCovered l (setupVkV kV k))) ∧
    (¬ AllowedBlobPins kA kV k ad →
      ∃ allowBlob : List UInt8,
        ad = b2m16KeyDigest allowBlob ∧
        allowedV64 allowBlob = b2m16Addr (setupVkV kV k).data.toList ∧
        allowedA64 allowBlob = b2m16Addr (setupVkA kA k).data.toList ∧
        KeyHashCovered l ⟨allowBlob.toArray⟩ ∧
        (∀ blob : List UInt8, blob.length = 144 →
          b2m16KeyDigest blob = b2m16KeyDigest allowBlob → blob ≠ allowBlob →
          KeyHashCovered l ⟨blob.toArray⟩)) ∧
    (¬ RefineG.Transcript.SampleBoundG G 64 cs → SampleQueriesCoveredG l cs)

/-- Any ROM-covered `OracleGateBadEvents` reduces directly to `HasTwoAllNonCan l ∨ DigestCollision l`. -/
theorem oracleGateBadEvents_romCovered_implies_bad {R : RepIface} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns}
    (hbad : OracleGateBadEvents R kA kV sysA sysV TA TV idxA k l)
    (hcov : OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA k l) :
    WireBridge.StrictGap.HasTwoAllNonCan l ∨
      Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l := by
  obtain ⟨n, G, ad, cs, tr, hst, hvk, hentry, hG, hsw, htrBad⟩ := hbad
  obtain ⟨hcovCol, hcovBlob, hcovSamp⟩ := hcov n G ad cs tr hst hvk hentry hG hsw
  rcases htrBad with ⟨i, hi, hcolA | hcolV⟩ | hblob | hsamp
  · obtain ⟨hx, hy⟩ := (hcovCol i hi).1 hcolA
    exact Or.inr (digestCollision_of_not_noKeyCollision hx hy hcolA)
  · obtain ⟨hx, hy⟩ := (hcovCol i hi).2 hcolV
    exact Or.inr (digestCollision_of_not_noKeyCollision hx hy hcolV)
  · obtain ⟨allowBlob, had, hV, hA, hca, hcc⟩ := hcovBlob hblob
    exact Or.inr (digestCollision_of_not_allowedBlobPins allowBlob had hV hA hca hcc hblob)
  · exact Or.inl (sampleBoundG_not_of_covered_implies_hasTwoAllNonCan hG (hcovSamp hsamp) hsamp)

/-- Helper factoring `ixAggr_oracleGate_pcd_bits_123_rom_charged` over any `RelativizedAfter` proof
for `oracleGatedAggrRecSystem`. -/
theorem ixAggr_oracleGate_pcd_bits_123_rom_charged_of_rel (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hkV : KeyFamilyOk vkV kV sysV TV)
    (hRel : RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := NS + Q + V.queries
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 +
        ((Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) := by
  intro V RS NS Qtot
  let E₀ := experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hA : (afterSetup (templateSetup sysA TA sysV TV) adv).QueryBound (NS + Q) :=
    hS.bind fun k => by
      simpa using (hQ k).bind (m := 0) fun a => queryBound_pure (k, a) 0
  have hE₀ : E₀.QueryBound Qtot :=
    Ix.Cert.Aggr.Recursion.queryBound_experiment V hA root
  have hsplit := prob_le_add_of_outcome
    (E := fun rl l' => rl.1.2 = true ∧
      (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
      OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
      TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
    (E₁ := fun rl l' => rl.1.2 = true ∧
      (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
      ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
      TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
    (E₂ := fun rl _ =>
      WireBridge.StrictGap.HasTwoAllNonCan rl.2 ∨
      Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision rl.2)
    (c := resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) (l := [])
    (fun rl l' _ ⟨hacc, hcon, hcov, hfail⟩ => by
      by_cases hbad : OracleGateBadEvents R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2
      · exact Or.inr (oracleGateBadEvents_romCovered_implies_bad hbad hcov)
      · exact Or.inl ⟨hacc, hcon, hbad, hfail⟩)
  have h1 := ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_of_rel R s₀ hkA hkV hRel
    hStructExtract TreeFails d hNotFails adv hQ root hW
  have h2 :
      prob (fun rl _ =>
          WireBridge.StrictGap.HasTwoAllNonCan rl.2 ∨
          Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision rl.2)
        (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1) E₀) [] ≤
      (Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2 := by
    rw [resolveTreeAfter, Ix.Cert.Aggr.RelativizedRom.prob_resolveWith_fst
      (E := fun (_ : ((Digest × Digest) × A) × Bool) l =>
        WireBridge.StrictGap.HasTwoAllNonCan l ∨
        Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l)]
    exact (prob_le_add_of_outcome fun _ _ _ h => h).trans
      (add_le_add (WireBridge.StrictGap.prob_hasTwoAllNonCan_le_pow257 hE₀)
        (Cryptix.CertiFRI.P3.ByteTranscript.prob_digestCollision_le hE₀))
  exact hsplit.trans (add_le_add h1 h2)

/-- Logged helper factoring `ixAggr_oracleGate_pcd_logged_bits_123_rom_charged` over any
`RelativizedAfter` proof for `oracleGatedAggrRecSystem` (no `+ 1 / 2 ^ 256` term). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_of_rel (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hkV : KeyFamilyOk vkV kV sysV TV)
    (hRel : RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := NS + Q + V.queries
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA r.1.1 l ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        ((Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) := by
  intro V RS NS Qtot
  let E₀ := experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hA : (afterSetup (templateSetup sysA TA sysV TV) adv).QueryBound (NS + Q) :=
    hS.bind fun k => by
      simpa using (hQ k).bind (m := 0) fun a => queryBound_pure (k, a) 0
  have hE₀ : E₀.QueryBound Qtot :=
    Ix.Cert.Aggr.Recursion.queryBound_experiment V hA root
  have hsplit := prob_le_add_of_outcome
    (E := fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
      OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA r.1.1 l ∧
      TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
    (E₁ := fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
      ¬ OracleGateBadEvents R kA kV sysA sysV TA TV idxA r.1.1 l ∧
      TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
    (E₂ := fun _ l =>
      WireBridge.StrictGap.HasTwoAllNonCan l ∨
      Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l)
    (c := E₀) (l := [])
    (fun r l _ ⟨hacc, hlog, hcov, hfail⟩ => by
      by_cases hbad : OracleGateBadEvents R kA kV sysA sysV TA TV idxA r.1.1 l
      · exact Or.inr (oracleGateBadEvents_romCovered_implies_bad hbad hcov)
      · exact Or.inl ⟨hacc, hlog, hbad, hfail⟩)
  have h1 := ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_of_rel R s₀ hkA hkV hRel
    hStructExtract TreeFails d hNotFails adv hQ root hW
  have h2 :
      prob (fun _ l =>
          WireBridge.StrictGap.HasTwoAllNonCan l ∨
          Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l) E₀ [] ≤
      (Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2 :=
    (prob_le_add_of_outcome fun _ _ _ h => h).trans
      (add_le_add (WireBridge.StrictGap.prob_hasTwoAllNonCan_le_pow257 hE₀)
        (Cryptix.CertiFRI.P3.ByteTranscript.prob_digestCollision_le hE₀))
  exact hsplit.trans (add_le_add h1 h2)

/-- **ROM-charged 123-bit post-setup relativized-ROM PCD soundness
(`ixAggr_oracleGate_pcd_bits_123_rom_charged`):**
Takes purely deterministic `OracleGateStructExtract` (zero probabilistic escape hypotheses hidden
inside extraction!) and explicitly charges the adaptive byte-ROM rejection-sampling failure bound
`Qtot^2 / 2^257` and collision bound `1 / 2^256 * Qtot * (Qtot - 1) / 2` on the right-hand side. -/
theorem ixAggr_oracleGate_pcd_bits_123_rom_charged (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := NS + Q + V.queries
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 +
        ((Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) :=
  ixAggr_oracleGate_pcd_bits_123_rom_charged_of_rel R s₀ hkA hkV
    (relativizedAfter_ixAggr_generic R (idxA := idxA) hkA hwtA hkV hwtV hChildWeak hAccepted)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- Logged twin of `ixAggr_oracleGate_pcd_bits_123_rom_charged` (no `+ 1 / 2 ^ 256` term). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_rom_charged (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (hStructExtract : OracleGateStructExtract R kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed R kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem R kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := NS + Q + V.queries
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        OracleGateBadEventsRomCovered R kA kV sysA sysV TA TV idxA r.1.1 l ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        ((Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) :=
  ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_of_rel R s₀ hkA hkV
    (relativizedAfter_ixAggr_generic R (idxA := idxA) hkA hwtA hkV hwtV hChildWeak hAccepted)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- Direct plugging of `relativizedAfter_ixAggr_obligation` into
`twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123` (with `RelativizedAfter` fully discharged
by `hChildWeak` and `hAccepted`, leaving only the caller's `AcceptedSound`). -/
theorem ixAggr_twoKeyEntry_pcd_bits_123 (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k))
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k)
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let ob := relativizedAfter_ixAggr_obligation R (idxA := idxA) s₀ hkA hwtA hkV hwtV hChildWeak hAccepted
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (pruneLeaves (IsVmNode kA kV) (ob.recSystem rl.1.1.1).children)
          (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  let ob := relativizedAfter_ixAggr_obligation R (idxA := idxA) s₀ hkA hwtA hkV hwtV hChildWeak hAccepted
  exact twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123 ob.decA ob.chkA ob.sysA_eq
    ob.decV ob.chkV ob.sysV_eq ob.s₀ idxA (oracleGatedChildren R kA kV idxA) ob.calls
    ob.relativized hAcc TreeFails d hNotFails adv hQ root hW

/-- Logged twin of `ixAggr_twoKeyEntry_pcd_bits_123` via
`twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123`. -/
theorem ixAggr_twoKeyEntry_pcd_logged_bits_123 (R : RepIface)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k))
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k)
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let ob := relativizedAfter_ixAggr_obligation R (idxA := idxA) s₀ hkA hwtA hkV hwtV hChildWeak hAccepted
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (ob.recSystem r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (pruneLeaves (IsVmNode kA kV) (ob.recSystem r.1.1).children)
          (root r.1) d l)
      (experiment ob.verifier (afterSetup ob.setup adv) root) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) /
        2 ^ 123 := by
  let ob := relativizedAfter_ixAggr_obligation R (idxA := idxA) s₀ hkA hwtA hkV hwtV hChildWeak hAccepted
  exact twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123 ob.decA ob.chkA ob.sysA_eq
    ob.decV ob.chkV ob.sysV_eq ob.s₀ idxA (oracleGatedChildren R kA kV idxA) ob.calls
    ob.relativized hAcc TreeFails d hNotFails adv hQ root hW

/-- One-step adapter snapping `relativizedAfter_ixAggr_fixed_obligation` directly into
`RelativizedAggrCapstone.fixed_aggr_relativizedAfter_of_obligation`. -/
theorem fixed_aggr_capstone_of_oracleGate
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA (fun _ => sel.children) calls k l n)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
      let ob := relativizedAfter_ixAggr_fixed_obligation s₀ hkA hwtA hkV hChildWeak
        (fun _ => sel.children) calls hExec
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap Ix.Cert.MultiStark.MAX_BATCH_ROWS
          kA kV sysV TV idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        Refine.EndToEnd.AcceptedSoundFixed.FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n
          (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation s₀ hkA hwtA hkV hChildWeak
      (fun _ => sel.children) calls hExec
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_of_obligation P hkA.chk hkA.sys_eq linkA
    (relativizedAfter_ixAggr_fixed_obligation s₀ hkA hwtA hkV hChildWeak
      (fun _ => (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA).children)
      calls hExec)
    TreeFails d hNotFails adv hQ root hW

/-- One-step adapter snapping `relativizedAfter_ixAggr_obligation_of_children` directly into
`RelativizedAggrCapstone.generic_aggr_relativizedAfter_of_obligation`. -/
theorem generic_aggr_capstone_of_oracleGate (R : RepIface)
    {source : Aiur.Generic.Source F} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA idxV : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (s₀ : Digest)
    (hChildWeak : ∀ G, ChildWeakBridgeG G)
    (hAccepted : ∀ G, IxAggrGoodGOn R G (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs))
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ sel.children l n, ∃ G cs tr,
        OracleGatedAggrWitness R kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec R) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
      let ob := relativizedAfter_ixAggr_obligation_of_children R s₀ hkA hwtA hkV hwtV
        hChildWeak hAccepted (fun _ => sel.children) calls hMatch
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap Ix.Cert.MultiStark.MAX_BATCH_ROWS
          kA kV sysV TV idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        Refine.EndToEnd.AcceptedSoundGeneric.GenericInnerWitnessed source entry kA kV idxA n
          (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
    let ob := relativizedAfter_ixAggr_obligation_of_children R s₀ hkA hwtA hkV hwtV
      hChildWeak hAccepted (fun _ => sel.children) calls hMatch
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  generic_aggr_relativizedAfter_of_obligation (idxV := idxV) hkA.dec hkA.chk hkA.sys_eq
    linkA unitA hEntry
    (relativizedAfter_ixAggr_obligation_of_children R s₀ hkA hwtA hkV hwtV hChildWeak hAccepted
      (fun _ => (genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry).children)
      calls hMatch)
    TreeFails d hNotFails adv hQ root hW

/-- Definitional-equality witness matching `twoKeyEntryRecSystemWeakM` on the oracle-gated
generic selector with the gated `MultiStarkAggrPcd.twoKeyRecSystemWeak`. -/
theorem oracleGated_twoKeyEntry_eq_gate (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (k : Digest × Digest) :
    twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
      (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k) =
    (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (oracleGatedChildren R kA kV idxA k) (oracleGatedCalls R kA kV idxA k)).gate
      (aggrEntryGate kA kV idxA) :=
  twoKeyEntryRecSystemWeakM_eq_gate _ _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 5: Non-Vacuity Witnesses and Negative Controls -/

/-- All-zero 32-byte digest used as a concrete input for the Protocol `v6` MMCS oracle gate. -/
def zeroDigestBytes : DigestBytes :=
  let z : U64Bytes := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  ⟨z, z, z, z⟩

theorem zeroDigestBytes_ok : Refine.DigestOk zeroDigestBytes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- The three canonical pairwise-distinct Protocol `v6` oracle queries exercised by
`v6OracleRel_nonvacuous`: Merkle node compression (setup), empty leaf hash, and empty transcript
squeeze (child). -/
def v6GateSetupQuery : DomainSep.KeyedInput :=
  DomainSep.v6Batch.nodeInput (digestBytesToP3 zeroDigestBytes) (digestBytesToP3 zeroDigestBytes)

def v6GateLeafQuery : DomainSep.KeyedInput :=
  DomainSep.v6Batch.leafInput ByteArray.empty

def v6GateTxQuery : DomainSep.KeyedInput :=
  DomainSep.v6Batch.transcriptInput ByteArray.empty

private theorem v6Gate_queries_ne :
    v6GateSetupQuery ≠ v6GateLeafQuery ∧
    v6GateSetupQuery ≠ v6GateTxQuery ∧
    v6GateLeafQuery ≠ v6GateTxQuery := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Post-setup oracle computation over the real 256-bit `ByteAns` oracle sampling `v6GateSetupQuery`
(the `Mmcs::mmcs_compress` oracle gate on `zeroDigestBytes`). -/
def v6GateSetup : OracleComp ByteAns Digest :=
  OracleComp.query v6GateSetupQuery

/-- Verifier of a concrete `ByteAns` recursion chain checking the setup root query
`v6GateSetupQuery` and the two child oracle-gate queries `v6GateLeafQuery` and `v6GateTxQuery`. -/
def v6GateVerifier : RomVerifier ByteAns (Option (ℕ × Digest × Digest × Digest)) where
  verdict G
    | none => false
    | some (_, r, dl, dt) =>
      decide (r = G v6GateSetupQuery) && decide (dl = G v6GateLeafQuery) &&
        decide (dt = G v6GateTxQuery)
  verifyM
    | none => .pure false
    | some (_, r, dl, dt) =>
      (OracleComp.query v6GateSetupQuery).bind fun r' =>
        if r = r' then
          (OracleComp.query v6GateLeafQuery).bind fun dl' =>
            if dl = dl' then
              (OracleComp.query v6GateTxQuery).bind fun dt' => .pure (decide (dt = dt'))
            else .pure false
        else .pure false
  queries := 3
  run_eq n G := by
    cases n with
    | none => rfl
    | some x =>
      rcases x with ⟨_, r, dl, dt⟩
      dsimp only
      rw [run_bind, run_query]
      by_cases hr : r = G v6GateSetupQuery
      · simp only [hr, ↓reduceIte, decide_true, Bool.true_and, run_bind, run_query]
        by_cases hl : dl = G v6GateLeafQuery <;> simp [hl]
      · simp [hr]
  queryBound n := by
    cases n with
    | none => trivial
    | some x =>
      rcases x with ⟨_, r, dl, _⟩
      dsimp only
      refine (queryBound_query v6GateSetupQuery).bind (m := 2) fun r' => ?_
      split
      · refine (queryBound_query v6GateLeafQuery).bind (m := 1) fun dl' => ?_
        split
        · exact (queryBound_query v6GateTxQuery).bind (m := 0) fun _ => trivial
        · trivial
      · trivial

/-- Concrete depth-`d` post-setup `RecSystem ByteAns` whose node validity requires genuine
`ObsFnV6 W G` derivations for both `Pcs::leaf_hash_at` and `Transcript::ch_sample8` matching the
log `l`, and whose edge call table `oracleTraceToLog [(v6GateLeafQuery, dl), (v6GateTxQuery, dt)]`
omits the setup query `v6GateSetupQuery`. -/
def v6GateChainSystem (k : Digest) : RecSystem ByteAns (Option (ℕ × Digest × Digest × Digest)) where
  verifier := v6GateVerifier
  Good l
    | none => False
    | some (_, r, dl, dt) =>
      r = k ∧
        ∃ G : ByteOracleFn, (∀ x y, l.dlookup x = some y → G x = y) ∧
          G v6GateLeafQuery = dl ∧ G v6GateTxQuery = dt ∧
          (∃ (before : Heap F) (rp lp res : SourceValue F) (after : Heap F),
            ObsFnV6 W G "Pcs::leaf_hash_at" [rp, lp, Refine.natV 0] before res after []
              [(v6GateLeafQuery, dl)]) ∧
          (∃ (before : Heap F) (ip op res : SourceValue F) (after : Heap F),
            ObsFnV6 W G "Transcript::ch_sample8" [ip, op] before res after []
              [(v6GateTxQuery, dt)])
  children _
    | none => []
    | some (0, _, _, _) => []
    | some (m + 1, r, dl, dt) => [some (m, r, dl, dt)]
  calls _
    | none, _ => []
    | some (_, _, dl, dt), _ => oracleTraceToLog [(v6GateLeafQuery, dl), (v6GateTxQuery, dt)]

private theorem outcome_query_of_lookup {X : Type} {Y : X → Type} [DecidableEq X]
    {l : Log Y} {x : X} {y : Y x} (h : l.dlookup x = some y) :
    Outcome (OracleComp.query x) l y l :=
  (outcome_queryBind_of_lookup h _ y l).mpr ⟨rfl, rfl⟩

private theorem dlookup_cons_ne' {X : Type} {Y : X → Type} [DecidableEq X]
    {x a : X} {v : Y a} {l : Log Y} (h : x ≠ a) :
    (⟨a, v⟩ :: l).dlookup x = l.dlookup x :=
  List.dlookup_cons_ne l ⟨a, v⟩ h

/-- `v6GateChainSystem` satisfies `RelativizedAfter v6GateSetup` even though child call tables omit
`v6GateSetupQuery`. -/
theorem v6GateChain_relativizedAfter : RelativizedAfter v6GateSetup v6GateChainSystem := by
  refine ⟨fun k l₀ l n hsetup hpre _ hG c hc hlog => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp hsetup
  cases hy
  have hqs : l.dlookup v6GateSetupQuery = some k :=
    dlookup_of_prefix (by simp) hpre
  cases n with
  | none => cases hG
  | some x =>
    rcases x with ⟨step, r, dl, dt⟩
    cases step with
    | zero => cases hc
    | succ m =>
      simp only [v6GateChainSystem, List.mem_singleton] at hc
      subst hc
      obtain ⟨rfl, -⟩ := hG
      have hql : l.dlookup v6GateLeafQuery = some dl :=
        hlog v6GateLeafQuery dl (by simp [v6GateChainSystem])
      have hqt : l.dlookup v6GateTxQuery = some dt :=
        hlog v6GateTxQuery dt (by
          simp [v6GateChainSystem, dlookup_cons_ne' v6Gate_queries_ne.2.2.symm])
      exact outcome_bind.mpr ⟨r, l, outcome_query_of_lookup hqs, by
        simp only [↓reduceIte]
        exact outcome_bind.mpr ⟨dl, l, outcome_query_of_lookup hql, by
          simp only [↓reduceIte]
          exact outcome_bind.mpr ⟨dt, l, outcome_query_of_lookup hqt, ⟨by simp, rfl⟩⟩⟩⟩

private theorem v6Gate_simKnowledgeSound :
    SimKnowledgeSoundDepAfterLoad v6GateSetup (fun _ => v6GateVerifier)
      (fun k => (v6GateChainSystem k).Good) (fun (_ : Empty) _ => 0) (fun _ _ => 0) := by
  intro A adv Q W _ root _
  refine (prob_eq_zero_of_outcome fun res l hout ⟨n, hn, hng⟩ => ?_).le
  rcases res with ⟨⟨k0, _⟩, _⟩
  obtain ⟨l₀, _, hsetup, _, _, hpre⟩ := outcome_experimentAfter hout
  obtain ⟨k', hk', rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp hsetup
  cases hk'
  have hqs : l.dlookup v6GateSetupQuery = some k0 := dlookup_of_prefix (by simp) hpre
  cases n with
  | none => cases hn.1
  | some x =>
    rcases x with ⟨_, r, dl, dt⟩
    obtain ⟨r', hr', h1⟩ := outcome_bind_self hn
    obtain ⟨hre, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hqs) hr'
    rw [hre] at h1
    by_cases hrr : r = k0
    · subst hrr
      simp only [↓reduceIte] at h1
      obtain ⟨dl', hdl', h2⟩ := outcome_bind_self h1
      cases hql : l.dlookup v6GateLeafQuery with
      | none =>
        obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh hql _ _ _).mp hdl'
        have := congrArg List.length hlen; simp at this
      | some dl'' =>
        obtain ⟨hdle, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hql) hdl'
        rw [hdle] at h2
        by_cases hll : dl = dl''
        · subst hll
          simp only [↓reduceIte] at h2
          obtain ⟨dt', hdt', hpure⟩ := outcome_bind_self h2
          cases hqt : l.dlookup v6GateTxQuery with
          | none =>
            obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh hqt _ _ _).mp hdt'
            have := congrArg List.length hlen; simp at this
          | some dt'' =>
            obtain ⟨hdte, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hqt) hdt'
            rw [hdte] at hpure
            obtain rfl : dt = dt'' := of_decide_eq_true hpure.1.symm
            let G : ByteOracleFn := l.toFun fun _ => default
            have hGA : ∀ q v, l.dlookup q = some v → G q = v := fun _ _ h => Log.toFun_of_dlookup _ h
            have hGl : G v6GateLeafQuery = dl := hGA _ _ hql
            have hGt : G v6GateTxQuery = dt := hGA _ _ hqt
            obtain ⟨-, ⟨hL, rp, lp, rL, hL', lgL, -, -, evL, -, hlgL⟩,
              ⟨hT, ip, op, rT, hT', lgT, -, evT, -, hlgT⟩⟩ :=
              v6OracleRel_nonvacuous G zeroDigestBytes zeroDigestBytes
                zeroDigestBytes_ok zeroDigestBytes_ok
            rw [show v6GateLeafQuery = DomainSep.v6Batch.leafInput ByteArray.empty from rfl] at hGl
            rw [show v6GateTxQuery = DomainSep.v6Batch.transcriptInput ByteArray.empty from rfl] at hGt
            rw [hGl] at hlgL
            rw [hGt] at hlgT
            exact hng ⟨rfl, G, hGA, hGA _ _ hql, hGA _ _ hqt,
              ⟨hL, rp, lp, rL, hL', hlgL ▸ evL⟩, ⟨hT, ip, op, rT, hT', hlgT ▸ evT⟩⟩
        · simp only [hll, ↓reduceIte] at h2; cases h2.1
    · simp only [hrr, ↓reduceIte] at h1; cases h1.1

private theorem v6Gate_nodeAt_eq (k : Digest) {l : Log ByteAns} :
    ∀ {p : List ℕ} {step : ℕ} {r dl dt : Digest} {n : Option (ℕ × Digest × Digest × Digest)},
      nodeAt (v6GateChainSystem k).children l (some (step, r, dl, dt)) p = some n →
        ∃ m, n = some (m, r, dl, dt)
  | [], step, _, _, _, _, hn => by simp only [nodeAt, Option.some.injEq] at hn; exact ⟨step, hn.symm⟩
  | _ :: _, 0, _, _, _, _, hn => by simp [nodeAt, v6GateChainSystem] at hn
  | i :: p, step + 1, r, dl, dt, n, hn => by
    cases i with
    | zero =>
      simp only [nodeAt, v6GateChainSystem, List.getElem?_cons_zero] at hn
      exact v6Gate_nodeAt_eq k hn
    | succ _ => simp [nodeAt, v6GateChainSystem] at hn

/-- **Honest, `keyedDigest`-free non-vacuity witness:**
1. For **every** byte oracle `G : ByteOracleFn` (not restricted to `keyedDigest`), all three
   Protocol `v6` oracle entry points (`Mmcs::mmcs_compress`, `Pcs::leaf_hash_at`,
   `Transcript::ch_sample8`) execute as `ObsFnV6 W G` derivations backed by `V6OracleRel G` with
   `TraceConsistent G log`, `AllV6BatchQueries log`, and `OracleConsistent (oracleTraceToLog log) G`,
   and the `Mmcs::mmcs_compress` gate body executes in `toOracleGateWorld MultiStarkSource.Aggregate.source`
   under `OracleHintRel G`.
2. `v6GateChainSystem` satisfies `RelativizedAfter v6GateSetup` over the real 256-bit `ByteAns`
   oracle with edge tables built via `oracleTraceToLog` (omitting `v6GateSetupQuery`).
3. At every depth `d : ℕ`, running the honest 2-query adversary after `v6GateSetup` yields
   acceptance and `ValidTreeOracleConsistent` with probability `1` under the uniform lazy random
   oracle on `ByteAns`, while the post-setup PCD theorem gives failure probability
   `≤ 1 / 2 ^ 256 < 1` (and `≤ 0` in the logged variant). -/
theorem oracleGate_aggr_realizable_forall_G (d : ℕ) :
    (∀ G : ByteOracleFn,
      (∃ (before : Heap F) (ap bp res : SourceValue F) (after : Heap F) (log : OracleTrace),
        ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source) (OracleHintRel G)
          [] [("ap", ap), ("bp", bp)] (mmcsCompressGateBody "ap" "bp") before res after [] ∧
        ObsFnV6 W G "Mmcs::mmcs_compress" [ap, bp] before res after [] log ∧
        TraceConsistent G log ∧ AllV6BatchQueries log ∧
        OracleConsistent (oracleTraceToLog log) G ∧
        log = [(v6GateSetupQuery, G v6GateSetupQuery)]) ∧
      (∃ (before : Heap F) (rp lp res : SourceValue F) (after : Heap F) (log : OracleTrace),
        ObsFnV6 W G "Pcs::leaf_hash_at" [rp, lp, Refine.natV 0] before res after [] log ∧
        TraceConsistent G log ∧ AllV6BatchQueries log ∧
        OracleConsistent (oracleTraceToLog log) G ∧
        log = [(v6GateLeafQuery, G v6GateLeafQuery)]) ∧
      (∃ (before : Heap F) (ip op res : SourceValue F) (after : Heap F) (log : OracleTrace),
        ObsFnV6 W G "Transcript::ch_sample8" [ip, op] before res after [] log ∧
        TraceConsistent G log ∧ AllV6BatchQueries log ∧
        OracleConsistent (oracleTraceToLog log) G ∧
        log = [(v6GateTxQuery, G v6GateTxQuery)])) ∧
    RelativizedAfter v6GateSetup v6GateChainSystem ∧
    (let Leaf : Option (ℕ × Digest × Digest × Digest) → Prop :=
      fun n => match n with | some (0, _, _, _) => True | _ => False
     let TreeFails : (Log ByteAns → Option (ℕ × Digest × Digest × Digest) →
         List (Option (ℕ × Digest × Digest × Digest))) → Option (ℕ × Digest × Digest × Digest) →
         ℕ → Log ByteAns → Prop :=
       fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧
         m.isSome ≠ true
     let adv : Digest → OracleComp ByteAns (Digest × Digest) := fun _ =>
       (OracleComp.query v6GateLeafQuery).bind fun dl =>
         (OracleComp.query v6GateTxQuery).bind fun dt => .pure (dl, dt)
     let root : Digest × Digest × Digest → Option (ℕ × Digest × Digest × Digest) :=
       fun p => some (d, p.1, p.2.1, p.2.2)
     prob (fun rl l' => rl.1.2 = true ∧
         ∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
           ValidTreeOracleConsistent (v6GateChainSystem rl.1.1.1) rl.2 (root rl.1.1) d G)
       (resolveTreeAfter v6GateChainSystem d (fun r => r.1.1) (fun r => root r.1)
         (experiment v6GateVerifier (afterSetup v6GateSetup adv) root)) [] = 1 ∧
     prob (fun rl l' => rl.1.2 = true ∧
         (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
           ValidTreeOracleConsistent (v6GateChainSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
         TreeFails (pruneLeaves Leaf (v6GateChainSystem rl.1.1.1).children) (root rl.1.1) d rl.2)
       (resolveTreeAfter v6GateChainSystem d (fun r => r.1.1) (fun r => root r.1)
         (experiment v6GateVerifier (afterSetup v6GateSetup adv) root)) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
     (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
     prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (v6GateChainSystem r.1.1) l (root r.1) d ∧
         TreeFails (pruneLeaves Leaf (v6GateChainSystem r.1.1).children) (root r.1) d l)
       (experiment v6GateVerifier (afterSetup v6GateSetup adv) root) [] ≤ 0) := by
  refine ⟨fun G => ?_, v6GateChain_relativizedAfter, ?_⟩
  · obtain ⟨⟨hM, ap, bp, -, -, -, hA, hB, -, -, -⟩,
      ⟨hL, rp, lp, rL, hL', lgL, -, -, evL, hcL, hlgL⟩,
      ⟨hT, ip, op, rT, hT', lgT, -, evT, hcT, hlgT⟩⟩ :=
      v6OracleRel_nonvacuous G zeroDigestBytes zeroDigestBytes zeroDigestBytes_ok zeroDigestBytes_ok
    obtain ⟨rM, hM', lgM, hevM, hrelM, hcM, hlgM⟩ :=
      oracleGate_mmcs_realizable MultiStarkSource.Aggregate.source G hA hB
    exact ⟨⟨hM, ap, bp, rM, hM', lgM, hevM, .oracle v6IsOracle_mmcs_compress hrelM, hcM,
        v6OracleRel_allV6Batch hrelM, oracleConsistent_of_traceConsistent hcM, hlgM⟩,
      ⟨hL, rp, lp, rL, hL', lgL, evL, hcL, obsFnG_v6_allV6Batch evL,
        oracleConsistent_of_traceConsistent hcL, hlgL⟩,
      ⟨hT, ip, op, rT, hT', lgT, evT, hcT, obsFnG_v6_allV6Batch evT,
        oracleConsistent_of_traceConsistent hcT, hlgT⟩⟩
  · intro Leaf TreeFails adv root
    have hAcc : ∀ k, AcceptedSound (v6GateChainSystem k) Leaf (fun n => n.isSome = true)
        (fun n cs => n.isSome = true ∧ ∀ c ∈ cs, c.isSome = true) := by
      intro k
      refine ⟨fun _ n _ hG _ => by cases n with | none => cases hG | some _ => rfl,
        fun _ n _ hG _ => ?_⟩
      cases n with
      | none => cases hG
      | some x =>
        rcases x with ⟨step, r, dl, dt⟩
        cases step with
        | zero => exact ⟨rfl, fun _ hc => by cases hc⟩
        | succ m =>
          refine ⟨rfl, fun c hc => ?_⟩
          simp only [v6GateChainSystem, List.mem_singleton] at hc
          subst hc; rfl
    have hNotFails : ∀ (k : Digest) (l : Log ByteAns) (n₀ : Option (ℕ × Digest × Digest × Digest)),
        (∀ p n, p.length ≤ d →
          nodeAt (pruneLeaves Leaf (v6GateChainSystem k).children) l n₀ p = some n →
          RelativizedValid (v6GateChainSystem k) l n) →
        (∀ l' n, RelativizedValid (v6GateChainSystem k) l' n → Leaf n → n.isSome = true) →
        (∀ l' n, RelativizedValid (v6GateChainSystem k) l' n → ¬ Leaf n →
          n.isSome = true ∧ ∀ c ∈ pruneLeaves Leaf (v6GateChainSystem k).children l' n,
            c.isSome = true) →
        (∀ l' n, Leaf n → pruneLeaves Leaf (v6GateChainSystem k).children l' n = []) →
        ¬ TreeFails (pruneLeaves Leaf (v6GateChainSystem k).children) n₀ d l := by
      rintro k l n₀ hall hleaf _ _ ⟨p, m, hp, hm, hL, hne⟩
      exact hne (hleaf l m (hall p m hp hm) hL)
    have hQ : ∀ k : Digest, (adv k).QueryBound 2 := fun _ =>
      (queryBound_query v6GateLeafQuery).bind (m := 1) fun _ =>
        (queryBound_query v6GateTxQuery).bind (m := 0) fun _ => trivial
    have hbound := relativized_pcd_sound_afterSetup_of_sim_load
      (setup := v6GateSetup) (R := v6GateChainSystem) (Leaf := fun _ => Leaf)
      (M := 2 ^ 256) (by positivity) (fun _ => Cryptix.CertiFRI.P3.card_digest.ge)
      v6GateChain_relativizedAfter v6Gate_simKnowledgeSound hAcc
      (fun _ => TreeFails) d hNotFails adv hQ root (W := fun _ => 0) (fun i => Empty.elim i)
    change prob _ (resolveTreeAfter v6GateChainSystem d (fun r => r.1.1) (fun r => root r.1)
      (experimentAfter (fun _ => v6GateVerifier) v6GateSetup adv root)) [] ≤ _ at hbound
    rw [experimentAfter_const] at hbound
    have hlogBound := relativized_pcd_sound_afterSetup_logged_of_sim_load
      (setup := v6GateSetup) (R := v6GateChainSystem) (Leaf := fun _ => Leaf)
      v6GateChain_relativizedAfter v6Gate_simKnowledgeSound hAcc
      (fun _ => TreeFails) d hNotFails adv hQ root (W := fun _ => 0) (fun i => Empty.elim i)
    change prob _ (experimentAfter (fun _ => v6GateVerifier) v6GateSetup adv root) [] ≤ _
      at hlogBound
    rw [experimentAfter_const] at hlogBound
    refine ⟨?_, hbound.trans (le_of_eq (by norm_num)), by norm_num,
      hlogBound.trans (le_of_eq (by norm_num))⟩
    refine prob_eq_one_of_outcome fun ⟨⟨⟨k, dl, dt⟩, b⟩, l⟩ l' hout => ?_
    obtain ⟨hr, ⟨_, hq⟩⟩ := Ix.Cert.Aggr.RelativizedRom.outcome_resolveWith hout
    rw [← experimentAfter_const] at hr
    obtain ⟨l₀, l₁, hsetup, hadv, hv, -⟩ := outcome_experimentAfter hr
    dsimp only [root] at hsetup hadv hv
    obtain ⟨y0, hy0, rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp hsetup
    cases hy0
    simp only [List.nil_append] at hadv
    obtain ⟨dl', l₂, hdl, hadv2⟩ := outcome_bind.mp hadv
    have hmissL : ([⟨v6GateSetupQuery, k⟩] : Log ByteAns).dlookup v6GateLeafQuery = none := by
      simp [dlookup_cons_ne' v6Gate_queries_ne.1.symm]
    obtain ⟨y1, hy1, rfl⟩ := (outcome_queryBind_of_fresh hmissL _ _ _).mp hdl
    cases hy1
    obtain ⟨dt', l₃, hdt, hpure⟩ := outcome_bind.mp hadv2
    have hmissT : ([⟨v6GateSetupQuery, k⟩] ++ [⟨v6GateLeafQuery, dl'⟩] :
        Log ByteAns).dlookup v6GateTxQuery = none := by
      simp [dlookup_cons_ne' v6Gate_queries_ne.2.1.symm,
        dlookup_cons_ne' v6Gate_queries_ne.2.2.symm]
    obtain ⟨y2, hy2, rfl⟩ := (outcome_queryBind_of_fresh hmissT _ _ _).mp hdt
    cases hy2
    obtain ⟨hpair, rfl⟩ := outcome_pure.mp hpure
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    set lf : Log ByteAns := [⟨v6GateSetupQuery, k⟩] ++ [⟨v6GateLeafQuery, dl⟩] ++
      [⟨v6GateTxQuery, dt⟩]
    have hls : lf.dlookup v6GateSetupQuery = some k := by simp [lf]
    have hll : lf.dlookup v6GateLeafQuery = some dl := by
      simp [lf, dlookup_cons_ne' v6Gate_queries_ne.1.symm]
    have hlt : lf.dlookup v6GateTxQuery = some dt := by
      simp [lf, dlookup_cons_ne' v6Gate_queries_ne.2.1.symm,
        dlookup_cons_ne' v6Gate_queries_ne.2.2.symm]
    obtain ⟨r1, _, hr1, hc1⟩ := outcome_bind.mp hv
    obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays (outcome_query_of_lookup hls) hr1
    simp only [↓reduceIte] at hc1
    obtain ⟨r2, _, hr2, hc2⟩ := outcome_bind.mp hc1
    obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays (outcome_query_of_lookup hll) hr2
    simp only [↓reduceIte] at hc2
    obtain ⟨r3, _, hr3, hc3⟩ := outcome_bind.mp hc2
    obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays (outcome_query_of_lookup hlt) hr3
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hc3
    refine ⟨by simp, l'.toFun fun _ => r1, fun _ _ hxy => Log.toFun_of_dlookup _ hxy, ?_⟩
    intro p n _ hn _ c _ x y hxy
    obtain ⟨m, rfl⟩ := v6Gate_nodeAt_eq r1 hn
    by_cases hx1 : x = v6GateLeafQuery
    · subst hx1
      simp only [v6GateChainSystem, oracleTraceToLog_cons, List.dlookup_cons_eq,
        Option.some.injEq] at hxy
      subst hxy
      exact Log.toFun_of_dlookup _ (dlookup_of_prefix hll hq.prefix)
    · simp only [v6GateChainSystem, oracleTraceToLog_cons, oracleTraceToLog_nil,
        dlookup_cons_ne' hx1] at hxy
      by_cases hx2 : x = v6GateTxQuery
      · subst hx2
        simp only [List.dlookup_cons_eq, Option.some.injEq] at hxy
        subst hxy
        exact Log.toFun_of_dlookup _ (dlookup_of_prefix hlt hq.prefix)
      · simp [dlookup_cons_ne' hx2] at hxy

/-- Companion reference to `RelativizedRomSetup.setupBoundChain_relativizedAfter_pcd_nonvacuous`. -/
theorem setupBoundChain_nonvacuous (d : ℕ) :
    let Leaf : Option (ℕ × Digest × Digest) → Prop :=
      fun n => match n with | some (0, _, _) => True | _ => False
    let TreeFails : (Log Ix.Cert.Aggr.RelativizedRomSetup.TwoSlotAns →
        Option (ℕ × Digest × Digest) → List (Option (ℕ × Digest × Digest))) →
        Option (ℕ × Digest × Digest) → ℕ → Log Ix.Cert.Aggr.RelativizedRomSetup.TwoSlotAns →
        Prop :=
      fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧ m.isSome ≠ true
    let adv : Digest → OracleComp Ix.Cert.Aggr.RelativizedRomSetup.TwoSlotAns Digest :=
      fun _ => OracleComp.query true
    let root : Digest × Digest → Option (ℕ × Digest × Digest) := fun p => some (d, p.1, p.2)
    prob (fun rl l' => rl.1.2 = true ∧
        ∃ G : Bool → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem rl.1.1.1)
            rl.2 (root rl.1.1) d G)
      (resolveTreeAfter Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem d
        (fun r => r.1.1) (fun r => root r.1)
        (experiment Ix.Cert.Aggr.RelativizedRomSetup.setupBoundVerifier
          (afterSetup Ix.Cert.Aggr.RelativizedRomSetup.setupSlot adv) root)) [] = 1 ∧
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : Bool → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem rl.1.1.1)
            rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf
          (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem rl.1.1.1).children)
          (root rl.1.1) d rl.2)
      (resolveTreeAfter Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem d
        (fun r => r.1.1) (fun r => root r.1)
        (experiment Ix.Cert.Aggr.RelativizedRomSetup.setupBoundVerifier
          (afterSetup Ix.Cert.Aggr.RelativizedRomSetup.setupSlot adv) root)) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
    (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
    prob (fun r l => r.2 = true ∧
        ValidTreeCallsLogged (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem r.1.1) l
          (root r.1) d ∧
        TreeFails (pruneLeaves Leaf
          (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem r.1.1).children)
          (root r.1) d l)
      (experiment Ix.Cert.Aggr.RelativizedRomSetup.setupBoundVerifier
        (afterSetup Ix.Cert.Aggr.RelativizedRomSetup.setupSlot adv) root) [] ≤ 0 :=
  Ix.Cert.Aggr.RelativizedRomSetup.setupBoundChain_relativizedAfter_pcd_nonvacuous d

/-- **Negative control (unlogged aggregation-child query):** if a single query `x` in
`pinnedBatchCheckWeakQueries` of a recursive child `c` is absent from `l` (`l.dlookup x = none`),
`twoKeyEntryRecSystemWeakM` cannot accept `c` from `l` without fresh queries. -/
theorem not_outcome_twoKeyEntry_aggr_of_unlogged_query
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {c : ByteNode}
    {x : DomainSep.KeyedInput}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvk : c.1 = setupVkA kA k)
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hx : x ∈ pinnedBatchCheckWeakQueries (aiurProfile kA) (keyWith kA k.1)
      ((sysA.withFixedCommit default).withFixedCommit k.1) G (pinnedBatchOf c.2.2))
    (hmiss : l.dlookup x = none) :
    ¬ Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  intro hout
  obtain ⟨b, hb, hgate⟩ := outcome_bind_self hout
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hgate.1.symm
  have hA : familyIdx kA kV c = some true := isAggrNode_of_encodeKey_keyWith hvk
  change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
    (Ix.Cert.Aggr.FixedCheckM.twoKeyVerifiersWeakM (aiurProfile kA) (aiurProfile kV) kA kV
      proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV)
    ).verifyM c) l true l at hb
  rw [RomVerifier.dispatch_verifyM hA] at hb
  obtain ⟨b', hfc, hfg⟩ := outcome_bind_self hb
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hfg.1.symm
  obtain ⟨r, hr, hcont⟩ := outcome_bind_self hfc
  obtain ⟨hre, -⟩ := outcome_eq_of_stays ((outcome_twoKeySetup_roots hsetup).1.replay hpre) hr
  rw [hre] at hcont
  have hfd : (familyAttempt kA c).1 = k.1 := by
    change familyDigest kA c.1 = k.1
    rw [hvk, familyDigest_encodeKey_keyWith hdecA k.1]
  rw [hfd] at hcont
  simp only [↓reduceIte] at hcont
  exact pinnedBatchCheckWeakM_not_outcome_of_unlogged_query hG hx hmiss hcont

/-- **Negative control (unlogged IxVM-child query):** if a single query `x` in
`pinnedBatchCheckWeakQueries` of an IxVM leaf `c` is absent from `l`, `twoKeyEntryRecSystemWeakM`
cannot accept `c` from `l` without fresh queries. -/
theorem not_outcome_twoKeyEntry_vm_of_unlogged_query
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {c : ByteNode}
    {x : DomainSep.KeyedInput}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = setupVkV kV k)
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hx : x ∈ pinnedBatchCheckWeakQueries (aiurProfile kV) (keyWith kV k.2)
      ((sysV.withFixedCommit default).withFixedCommit k.2) G (pinnedBatchOf c.2.2))
    (hmiss : l.dlookup x = none) :
    ¬ Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  intro hout
  obtain ⟨b, hb, hgate⟩ := outcome_bind_self hout
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hgate.1.symm
  change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
    (Ix.Cert.Aggr.FixedCheckM.twoKeyVerifiersWeakM (aiurProfile kA) (aiurProfile kV) kA kV
      proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV)
    ).verifyM c) l true l at hb
  rw [RomVerifier.dispatch_verifyM hvm] at hb
  obtain ⟨b', hfc, hfg⟩ := outcome_bind_self hb
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hfg.1.symm
  obtain ⟨r, hr, hcont⟩ := outcome_bind_self hfc
  obtain ⟨hre, -⟩ := outcome_eq_of_stays ((outcome_twoKeySetup_roots hsetup).2.replay hpre) hr
  rw [hre] at hcont
  have hfd : (familyAttempt kV c).1 = k.2 := by
    change familyDigest kV c.1 = k.2
    rw [hvk, familyDigest_encodeKey_keyWith hdecV k.2]
  rw [hfd] at hcont
  simp only [↓reduceIte] at hcont
  exact pinnedBatchCheckWeakM_not_outcome_of_unlogged_query hG hx hmiss hcont

/-- **Negative control (`RelativizedAfter` fails when a child query is unlogged):** if a parent's
recorded call table `calls k l n c` is logged in `l` while omitting a single query `x` executed by
`pinnedBatchCheckWeakM` on child `c` (`l.dlookup x = none`), then `RelativizedAfter` is refuted. -/
theorem not_relativizedAfter_of_unlogged_child_query
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {n c : ByteNode}
    {x : DomainSep.KeyedInput}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hAcc : Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n)
    (hGood : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n)
    (hc : c ∈ children k l n)
    (hlogged : CallsLogged (calls k l n c) l)
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hmiss : l.dlookup x = none)
    (hchild :
      (c.1 = setupVkA kA k ∧
        x ∈ pinnedBatchCheckWeakQueries (aiurProfile kA) (keyWith kA k.1)
          ((sysA.withFixedCommit default).withFixedCommit k.1) G (pinnedBatchOf c.2.2)) ∨
      (IsVmNode kA kV c ∧ c.1 = setupVkV kV k ∧
        x ∈ pinnedBatchCheckWeakQueries (aiurProfile kV) (keyWith kV k.2)
          ((sysV.withFixedCommit default).withFixedCommit k.2) G (pinnedBatchOf c.2.2))) :
    ¬ RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k' => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k') (calls k') := by
  intro hRel
  have hout := hRel.stays k l₀ l n hsetup hpre hAcc hGood c hc hlogged
  rcases hchild with ⟨hvk, hx⟩ | ⟨hvm, hvk, hx⟩
  · exact not_outcome_twoKeyEntry_aggr_of_unlogged_query hdecA hsetup hpre hvk hG hx hmiss hout
  · exact not_outcome_twoKeyEntry_vm_of_unlogged_query hdecV hsetup hpre hvm hvk hG hx hmiss hout

/-- **Unconditional concrete negative control (dropped child query):** dropping the single
`v6GateTxQuery` entry from `v6GateChainSystem`'s edge call table refutes `RelativizedAfter`. -/
theorem not_relativizedAfter_v6Gate_dropped_query :
    ¬ RelativizedAfter v6GateSetup fun k =>
      { v6GateChainSystem k with
        calls := fun _ n _ => match n with
          | some (_, _, dl, _) => [⟨v6GateLeafQuery, dl⟩]
          | none => [] } := by
  intro hRel
  let d₀ : Digest := default
  let l₀ : Log ByteAns := [⟨v6GateSetupQuery, d₀⟩]
  let l : Log ByteAns := [⟨v6GateSetupQuery, d₀⟩, ⟨v6GateLeafQuery, d₀⟩]
  have hsetup : Outcome v6GateSetup [] d₀ l₀ :=
    (outcome_queryBind_of_fresh rfl _ _ _).mpr ⟨d₀, rfl, rfl⟩
  have hGA : ∀ q y, l.dlookup q = some y → (fun _ => d₀) q = y := by
    intro q y hqy
    by_cases h1 : q = v6GateSetupQuery
    · subst h1; simp [l] at hqy; exact hqy
    · simp only [l, dlookup_cons_ne' h1] at hqy
      by_cases h2 : q = v6GateLeafQuery
      · subst h2; simp at hqy; exact hqy
      · simp [dlookup_cons_ne' h2] at hqy
  have hAcc : Accepts v6GateVerifier l (some (1, d₀, d₀, d₀)) :=
    ⟨fun _ => d₀, hGA, by simp [v6GateVerifier]⟩
  obtain ⟨-, ⟨hL, rp, lp, rL, hL', lgL, -, -, evL, -, hlgL⟩,
    ⟨hT, ip, op, rT, hT', lgT, -, evT, -, hlgT⟩⟩ :=
    v6OracleRel_nonvacuous (fun _ => d₀) zeroDigestBytes zeroDigestBytes
      zeroDigestBytes_ok zeroDigestBytes_ok
  have hG : (v6GateChainSystem d₀).Good l (some (1, d₀, d₀, d₀)) :=
    ⟨rfl, fun _ => d₀, hGA, rfl, rfl,
      ⟨hL, rp, lp, rL, hL', hlgL ▸ evL⟩, ⟨hT, ip, op, rT, hT', hlgT ▸ evT⟩⟩
  have hls : l.dlookup v6GateSetupQuery = some d₀ := by simp [l]
  have hll : l.dlookup v6GateLeafQuery = some d₀ := by
    simp [l, dlookup_cons_ne' v6Gate_queries_ne.1.symm]
  have hlog : CallsLogged ([⟨v6GateLeafQuery, d₀⟩] : Log ByteAns) l := by
    intro q y hqy
    by_cases h1 : q = v6GateLeafQuery
    · subst h1
      simp only [List.dlookup_cons_eq, Option.some.injEq] at hqy
      subst hqy
      exact hll
    · simp [dlookup_cons_ne' h1] at hqy
  have hout := hRel.stays d₀ l₀ l (some (1, d₀, d₀, d₀)) hsetup ⟨[⟨v6GateLeafQuery, d₀⟩], rfl⟩
    hAcc hG (some (0, d₀, d₀, d₀)) (by simp [v6GateChainSystem]) hlog
  obtain ⟨r1, hr1, h1⟩ := outcome_bind_self hout
  obtain ⟨rfl, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hls) hr1
  simp only [↓reduceIte] at h1
  obtain ⟨r2, hr2, h2⟩ := outcome_bind_self h1
  obtain ⟨rfl, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hll) hr2
  simp only [↓reduceIte] at h2
  obtain ⟨_, hr3, -⟩ := outcome_bind_self h2
  have hmiss : l.dlookup v6GateTxQuery = none := by
    simp [l, dlookup_cons_ne' v6Gate_queries_ne.2.1.symm,
      dlookup_cons_ne' v6Gate_queries_ne.2.2.symm]
  obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh hmiss _ _ _).mp hr3
  have := congrArg List.length hlen; simp at this

/-- **Unconditional concrete negative control (missing setup query):** dropping the setup prefix
guard `l₀ <+: l` breaks unguarded `Relativized` on `v6GateChainSystem`. -/
theorem not_relativized_v6GateChain (d₀ : Digest) : ¬ Relativized (v6GateChainSystem d₀) := by
  intro hRel
  let l : Log ByteAns := [⟨v6GateLeafQuery, d₀⟩, ⟨v6GateTxQuery, d₀⟩]
  have hGA : ∀ q y, l.dlookup q = some y → (fun _ => d₀) q = y := by
    intro q y hqy
    by_cases h1 : q = v6GateLeafQuery
    · subst h1; simp [l] at hqy; exact hqy
    · simp only [l, dlookup_cons_ne' h1] at hqy
      by_cases h2 : q = v6GateTxQuery
      · subst h2; simp at hqy; exact hqy
      · simp [dlookup_cons_ne' h2] at hqy
  have hAcc : Accepts v6GateVerifier l (some (1, d₀, d₀, d₀)) :=
    ⟨fun _ => d₀, hGA, by simp [v6GateVerifier]⟩
  obtain ⟨-, ⟨hL, rp, lp, rL, hL', lgL, -, -, evL, -, hlgL⟩,
    ⟨hT, ip, op, rT, hT', lgT, -, evT, -, hlgT⟩⟩ :=
    v6OracleRel_nonvacuous (fun _ => d₀) zeroDigestBytes zeroDigestBytes
      zeroDigestBytes_ok zeroDigestBytes_ok
  have hGood : (v6GateChainSystem d₀).Good l (some (1, d₀, d₀, d₀)) :=
    ⟨rfl, fun _ => d₀, hGA, rfl, rfl,
      ⟨hL, rp, lp, rL, hL', hlgL ▸ evL⟩, ⟨hT, ip, op, rT, hT', hlgT ▸ evT⟩⟩
  have hlog : CallsLogged ((v6GateChainSystem d₀).calls l (some (1, d₀, d₀, d₀))
      (some (0, d₀, d₀, d₀))) l := fun _ _ h => h
  have hout := hRel.stays l (some (1, d₀, d₀, d₀)) hAcc hGood (some (0, d₀, d₀, d₀))
    (by simp [v6GateChainSystem]) hlog
  obtain ⟨r', hr', -⟩ := outcome_bind_self hout
  have hmiss : l.dlookup v6GateSetupQuery = none := by
    simp [l, dlookup_cons_ne' v6Gate_queries_ne.1,
      dlookup_cons_ne' v6Gate_queries_ne.2.1]
  obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh hmiss _ _ _).mp hr'
  have := congrArg List.length hlen; simp at this

/-! ## Section 6: Axiom Audits -/

/-- info: 'Oracle.RelativizedAggrCore.relativizedAfter_ixAggr_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.relativizedAfter_ixAggr_generic

/-- info: 'Oracle.RelativizedAggrCore.relativizedAfter_ixAggr_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.relativizedAfter_ixAggr_fixed

/-- info: 'Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_bits_123

/-- info: 'Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_bits_123_explicit_badEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_bits_123_explicit_badEvents

/-- info: 'Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents

/-- info: 'Oracle.RelativizedAggrCore.sampleBoundG_not_of_covered_implies_hasTwoAllNonCan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.sampleBoundG_not_of_covered_implies_hasTwoAllNonCan

/-- info: 'Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_bits_123_rom_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_bits_123_rom_charged

/-- info: 'Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_logged_bits_123_rom_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.ixAggr_oracleGate_pcd_logged_bits_123_rom_charged

/-- info: 'Oracle.RelativizedAggrCore.oracleGate_aggr_realizable_forall_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggrCore.oracleGate_aggr_realizable_forall_G

end Oracle.RelativizedAggrCore
