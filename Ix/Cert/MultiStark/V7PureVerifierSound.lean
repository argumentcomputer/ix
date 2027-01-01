import Ix.Cert.MultiStark.V7PureVerifierSound.KeyDecode
import Ix.Cert.MultiStark.V7PureVerifierSound.Preamble
import Ix.Cert.MultiStark.V7PureVerifierSound.EnvelopeAndHvzk
import Ix.Cert.MultiStark.V7PureVerifierSound.QromSound

/-! # Executed Pure-Lean Protocol `v7` & `v7-zk` Verifier Soundness (`Ix.Cert.MultiStark.V7PureVerifierSound`)

Directly certifies the shipped zero-FFI pure-Lean Protocol `v7` (`F9 00 00 06`) and `v7-zk`
(`F9 02 00 06`) STARK verifier in `Ix.Cert.MultiStark.V7PureVerifier`:

1. **Executed Runtime Guard Extraction (`verifyProtocolV7Bytes_sound_guards`,
   `verifyProtocolV7ZkBytes_sound_guards`):**
   Unpacks EVERY key, preamble, claim-binding, PoW, challenger-health, and STARK check actually
   executed by `V7PureVerifier.verifyProtocolV7Bytes` and `V7PureVerifier.verifyProtocolV7ZkBytes`:
   - `proofBytes.size ≤ MAX_PROOF_BYTES` (`256 MiB`),
   - layout `8` (`v7`) / layout `9` (`v7-zk`, `fixedOuterShape = 1`, `8 ≤ randomizerWidth`,
     `minZkLogDegree ≤ minLogDegree ≤ v7MaxLogDegree`),
   - `meetsCdhz25FloorFri` (`mla ∈ {3, 4}, lfp = 8, cpow = 0, qpow = 28`, `lb=3 q≥187` or
     `lb=4 q≥142` or `lb=4 mla=3 q=136`),
   - `pinningOkV7`, `quotientFitsWithQd`, `constraintsPlainOk`, `lookupsPlainOk`,
     `Admissible.fixedOk`, `admissibleHeightOkV7`, `!ixV7RomPolicy.hasForbiddenMemseg`,
   - `decodeClaims`, `1 ≤ shards ≤ 4096`, `Admissible.fixedActiveOk`, `checkClosurePairsV7`,
     weighted `MAX_BATCH_ROWS = 2^39`, `V7_ROUND_BUDGET` row/lookup-row/rectangular item-len caps
     (`v7BatchPreambleOkWith_rectBudget`),
     LogUp `< Goldilocks.order`, per-shard `v7ShardLinearTensorCapOk`, canonical PoW,
   - `Cryptix.CertiFRI.Stark.verifyBatchPinned true v7InputMmcs v7FriMmcs ... = true` (`v7`), and
     the full unfolded `verifyBatchPinnedZk = true` with `v7Challenger.ok = true` (`v7-zk`).
2. **Envelope Framing & Digest-Binding Soundness (`verifyV7EnvelopeBytes_sound_guards`,
   `verifyV7ZkEnvelopeBytes_sound_guards`):**
   Connects `V7PureVerifier.verifyV7EnvelopeBytes` directly to `Ix.Cert.V7.V7Header.decode`,
   exposing `hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
   `hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`, FRI parameter parity, and
   `verifyProtocolV7{,Zk}Bytes ... = true`.
3. **Multi-Arity QROM-Q1 128-Bit PQ Composition (`verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`,
   `verifyProtocolV7Bytes_qrom128_multi_conditional`):**
   Discharges ALL five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds (`hC`, `hZ`, `hβ`,
   `hγ`, `hpin`) unconditionally from `pinningOkV7 false k.sys = true` and
   `v7BatchPreambleOkWith_rectBudget` (no `hRectBudget` hypothesis in `_uncond`, including uncapped
   `Admissible.zetaBound ≤ zb`), and dispatches directly across the exact 3 contractive `CDHZ25`
   branches to `qrom_soundness_v7_inner_lb3_multi_128`, `qrom_soundness_v7_inner_lb4_multi_128`,
   and `qrom_soundness_v7_ep1_q136_128`.
4. **Full Protocol `v7-zk` ROM HVZK Composition (Indexed & Shipped Unindexed-Leaf):**
   Composes executed `V7PureVerifier.verifyProtocolV7ZkBytes` directly with BOTH the indexed-leaf
   theorems (`verifyProtocolV7ZkBytes{,_lb3,_lb4_ep1}_hvzk_salt64`) AND the shipped unindexed-leaf
   (`UnindexedSaltedAns`, `RO(payload || salt_64B)`) theorems
   (`verifyProtocolV7ZkBytes_unindexed_hvzk_salt64`,
   `verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64`,
   `verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64`).

Submodule layout:
* `V7PureVerifierSound.KeyDecode`: decoder combinator helpers and key-decoding guards
  (`decodeV7KeyWith_sound_guards`, `v7ZkMinLogDegreeOk_iff_minZkLogDegree`,
  `decodeV7ZkKeyWith_sound_guards`).
* `V7PureVerifierSound.Preamble`: batch-preamble guard extraction (`v7BatchPreambleOkWith_sound`),
  closure-pair validation (`checkClosurePairsV7_sound`), per-batch bounds (`v7BatchBounds`,
  `v7BatchPreambleOkWith_within_v7BatchBounds`, `lenBound_v7BatchBounds_eq`), and unconditional
  rectangular item-length budget discharge (`v7BatchPreambleOkWith_rectBudget` and corollaries).
* `V7PureVerifierSound.EnvelopeAndHvzk`: executed `v7-zk` guards
  (`verifyProtocolV7ZkBytes_sound_guards`), `V7Header` envelope framing & digest-binding parity
  (`verifyV7EnvelopeBytes_sound_guards`, `verifyV7ZkEnvelopeBytes_sound_guards`), and all six
  Protocol `v7-zk` ROM HVZK theorems (indexed-leaf and unindexed-leaf).
* `V7PureVerifierSound.QromSound`: contractive `CDHZ25` branch dispatch
  (`meetsCdhz25FloorFri_cases`), executed transparent `v7` guards
  (`verifyProtocolV7Bytes_sound_guards`), QROM numeric bounds (`decodeV7Key_implies_qrom_bounds`,
  `decodeV7Key_v7BatchBounds_implies_qrom_bounds`), multi-arity `RbrSound`, and QROM-Q1 128-bit PQ
  composition (`verifyProtocolV7Bytes_qrom128_multi_conditional{,_uncond}`).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.V7PureVerifierSound

/-! ## 7. Strict Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7KeyWith_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7KeyWith_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7ZkKeyWith_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7ZkKeyWith_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_sound

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7ZkEnvelopeBytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7ZkEnvelopeBytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_implies_qrom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_implies_qrom_bounds

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.checkClosurePairsV7_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.checkClosurePairsV7_sound

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_within_v7BatchBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_within_v7BatchBounds

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_v7BatchBounds_implies_qrom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_v7BatchBounds_implies_qrom_bounds

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_uniform_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_uniform_claims

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_single_shard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_single_shard

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_canonical_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_canonical_claims

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_rbrSound_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_rbrSound_multi

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rbrSound_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rbrSound_multi

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7ZkMinLogDegreeOk_iff_minZkLogDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7ZkMinLogDegreeOk_iff_minZkLogDegree

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_rectBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_rectBudget

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64

end Ix.Cert.MultiStark.V7PureVerifierSound
