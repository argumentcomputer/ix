import IxCCAiur.Compression.WireBridge.MirrorClosed
import IxCCAiur.Compression.WireBridge.AggrChildPolicy
import IxCCAiur.Compression.WireBridge.StrictEntry
import Ix.Cert.Aggr.RecursionPcdIxTight

/-! # The natively verified aggregation root down to the IxVM consumer statements
(`WireBridge.NativeRootConsumer`)

The aggregation root is verified natively against the random oracle; its IxVM children are
verified inside the aggregation circuit by `Aggregation::aggr_load_sys` and
`Aggregation::aggr_verify_child`, mirrored by `RecursionEntryPure.aggrVerifyChildBytes`.

* `childAcceptedInCircuit dV dA n`: the circuit's own child check, at some kind, accepts the key,
  claims and proof bytes of `n`, with expected key digests `dV` (IxVM) and `dA` (aggregation).
* `vmChildStatement_of_pinned`: an IxVM child that `Pinned.verifyBatchBytesPinned` accepts has
  `VmChildStatement` as soon as it has the base-field statement; `vmChildStatement_of_runnable`
  (the circuit's child check and the runnable checks `MirrorRunnableFull`) and
  `vmChildStatement_of_strict` (the strict mirror entry `verifyRootBytesStrict`) reach that
  verifier.
* `vmChildStatement_of_runnable`: for an IxVM child of the deployed IxVM key that the circuit
  accepts and on which the runnable checks `MirrorRunnableFull` pass, `VmChildStatement` holds as
  soon as the base-field statement `LeafHolds` does. On such children the heuristic of the
  headline asserts the base-field statement and nothing more: the rest of `LeafFacts` (message
  policy, row bound, trace heights, two-adicity, lookup-row budget, claim) follows from the
  circuit's acceptance through CertiFRI's pinned verifier.
* `ix_aggregation_consumer_sound_pcd_tight`: the headline for the deployed aggregation key and
  the Lean-computed IxVM key, at the tight root error, with the children pinned to the root
  witness's `ix_aggr` execution and its child checks (`AggregateExecution`, `ChildArgsDecode`),
  the recursive-composition heuristic with `Holds := VmChildStatement`, and the content of that
  heuristic on runnable children (`vmChildStatement_of_runnable` at the IxVM key, given
  `keyOk kV`).

| Hypothesis | Kind |
|---|---|
| `decodeKey`, `keyChecksPinnedImported`, `toPinnedSystem`, `buildExported`, `exportExecution`, `formalKeyOfCert`, `rootChecksB`, `keyOk kV` | Runnable checks |
| `ChildArgsDecode preparedA dec childrenOf` | Open named Prop (the decoder `dec` is the missing piece) |
| `AggregateExecution preparedA (IsAggrNode kA kV) R argsOf childrenOf` | Open named Prop |
| `ChildSoundAfter … Class (VmChildStatement …) κ` | Heuristic (recursive composition) |
| `Class A adv root`, `(adv k).QueryBound Q`, `LoadBounded … W A adv root` | Adversary class |
-/

set_option autoImplicit false

namespace WireBridge.NativeRootConsumer

open StarkWire CompressWrapPure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (ClaimsFor Digest8)
open CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.ByteLinkPinnedFixed
open CertiFri.Exec.Stark (FixedTrace)
open CertiFri.Stark (System)

/-- **The circuit accepts the child `n`**: for some kind, the mirror of the deployed child check
`Aggregation::aggr_load_sys` / `Aggregation::aggr_verify_child`, with expected key digests `dV`
(kind `0`) and `dA` (any other kind), accepts the key, claims and proof bytes of `n`. -/
def childAcceptedInCircuit (dV dA : Digest32Words) (n : ByteNode) : Prop :=
  ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (ofBytes n.1.data.toList)
    (ofBytes n.2.1.data.toList) (ofBytes n.2.2.data.toList) = 1

/-- **A child CertiFRI's pinned batch verifier accepts has `VmChildStatement` as soon as it has the
base-field statement.** Let the IxVM key `kV` have pinned system `sysV`, commit to the root of
`TV`, read back at every root of its family, have `sysV.FixedOk`, and pass `keyOk`. If, for the
key its bytes decode to whenever that key passes `keyOk`, `Pinned.verifyBatchBytesPinned` accepts
the node `c`, and `c` has `VmChildHolds`, then `c` has `VmChildStatement`. -/
theorem vmChildStatement_of_pinned {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : keyOk kV = true) {c : ByteNode}
    (hpin : ∀ k, decodeKey c.1 = some k → keyOk k = true →
      verifyBatchBytesPinned c.1 c.2.1 c.2.2 = true)
    (hH : VmChildHolds kA kV sysV TV c) : VmChildStatement kA kV sysV TV idx c := by
  intro hV d hcl
  obtain ⟨e, he⟩ := exists_root_of_isVmNode hV
  have hk : decodeKey c.1 = some (keyWith kV e) := he ▸ hdecK e
  obtain ⟨key, hk', -, hpol, hv⟩ :=
    verifyBatchBytesPinned_eq_true (hpin _ hk (keyOk_family hrootV hkey e))
  obtain rfl : key = keyWith kV e := Option.some.inj (hk'.symm.trans hk)
  rw [batchPolicyOk_keyWith] at hpol
  obtain ⟨-, -, _, -, hbs, -⟩ := keyOk_checks hkey
  rw [aiurProfile_keyWith hbs e, ← CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigest] at hv
  exact leafFacts_of_accepted hsV hrootV hdecK hfixed ⟨e, he⟩ ⟨_, hv⟩ hpol hcl (hH hV)

/-- **On runnable children the heuristic's content is the base-field statement.** With the key
facts of `vmChildStatement_of_pinned`: for a node `c` on which the runnable checks
`MirrorRunnableFull` pass under its decoded key and which the circuit's child check accepts, if
`c` has the base-field statement (`VmChildHolds`) it has `VmChildStatement`. -/
theorem vmChildStatement_of_runnable {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : keyOk kV = true) (hunsegV : keyHasUnsegmentedRom kV = false)
    (hwtV : keyRowWeightsMirrorOk kV = true)
    {dV dA : Digest32Words} {c : ByteNode}
    (hrun : ∀ k, decodeKey c.1 = some k → MirrorRunnableFull c.1 c.2.2 k)
    (hacc : childAcceptedInCircuit dV dA c) (hH : VmChildHolds kA kV sysV TV c) :
    VmChildStatement kA kV sysV TV idx c := by
  intro hV
  obtain ⟨kind, hck⟩ := hacc
  obtain ⟨e, he⟩ := exists_root_of_isVmNode hV
  exact vmChildStatement_of_pinned hsV hrootV hdecK hfixed hkey
    (fun k hk hke => by
      have heq : k = keyWith kV e := Option.some.inj (hk.symm.trans (he ▸ hdecK e))
      have hunseg : keyHasUnsegmentedRom k = false := by
        rw [heq, keyHasUnsegmentedRom_keyWith]; exact hunsegV
      have hwt : keyRowWeightsMirrorOk k = true := by
        rw [heq, keyRowWeightsMirrorOk_keyWith]; exact hwtV
      exact (verifyBatchBytesPinned_of_aggrChild_mirrorRunnable hck hk hke hunseg hwt
        (hrun _ hk)).1)
    hH hV

/-- **The same through the strict mirror entry.** With the key facts of
`vmChildStatement_of_pinned`: for a node `c` the strict mirror entry `verifyRootBytesStrict`
accepts at some statement limbs, `VmChildHolds` gives `VmChildStatement`. -/
theorem vmChildStatement_of_strict {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : keyOk kV = true) (hunsegV : keyHasUnsegmentedRom kV = false)
    (hwtV : keyRowWeightsMirrorOk kV = true)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {c : ByteNode}
    (hstrict : verifyRootBytesStrict r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 c.1 c.2.1
      c.2.2 = true)
    (hH : VmChildHolds kA kV sysV TV c) : VmChildStatement kA kV sysV TV idx c := by
  intro hV
  obtain ⟨e, he⟩ := exists_root_of_isVmNode hV
  exact vmChildStatement_of_pinned hsV hrootV hdecK hfixed hkey
    (fun k hk hke => by
      have heq : k = keyWith kV e := Option.some.inj (hk.symm.trans (he ▸ hdecK e))
      have hunseg : keyHasUnsegmentedRom k = false := by
        rw [heq, keyHasUnsegmentedRom_keyWith]; exact hunsegV
      have hwt : keyRowWeightsMirrorOk k = true := by
        rw [heq, keyRowWeightsMirrorOk_keyWith]; exact hwtV
      exact verifyBatchBytesPinned_of_strict hstrict hk hke hunseg hwt)
    hH hV

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, natively
verified root, at the tight root error.**

`vkA` is the deployed aggregation key; `vkV` the deployed IxVM key, which decodes to the key
`formalKeyOfCert` computes from the certified compilation of IxVM, with `TV` the fixed trace of
the compiled bytecode and the root-message checks `rootChecksB`; all hypotheses on the keys are
runnable checks, `keyOk kV` included. Then:

* the statement of
  `Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight`:
  `verifyBatchBytes` on `vkA` accepts only what CertiFRI's pinned verifier accepts with keyed
  BLAKE3, and there are computations `vA`, `vV` of the node checks such that, for the recursive
  system `R` whose children are those of the root witness's accepting `MultiStark::ix_aggr`
  execution (`AggregateExecution`) read off its child checks (`ChildArgsDecode` with decoder
  `dec`), under the recursive-composition heuristic `ChildSoundAfter … Class
  (VmChildStatement …) κ`, for every adversary of the class with at most `Q` queries and
  transcript loads at most `W`,
  `Pr[root accepted ∧ ConsumerFails … R.children root 1] ≤ ∑ i, twoKeyTightErr … i + κ Q`;
* on every node on which the runnable checks `MirrorRunnableFull` pass and which the circuit's
  child check accepts (`childAcceptedInCircuit`), `VmChildStatement` follows from the base-field
  statement `VmChildHolds`: on such children the heuristic asserts no more than the base-field
  statement. -/
theorem ix_aggregation_consumer_sound_pcd_tight {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hb : Ix.Cert.MultiStark.FormalKey.buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
    (hk : Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hroots : Ix.Cert.IxVMBridge.rootChecksB cert
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      Ix.Cert.MultiStark.FormalKey.entryIndex = true)
    {TV : FixedTrace Goldilocks}
    (hTV : TV = Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hkeyV : keyOk kV = true) (hunsegV : keyHasUnsegmentedRom kV = false)
    (hwtV : keyRowWeightsMirrorOk kV = true) (s₀ : Digest) :
    type_of% (Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight
      hdecA hchkA hsA hdecV hb hex hk hsV hroots hTV hchkV s₀) ∧
    ∀ (dV dA : Digest32Words) (c : ByteNode),
      (∀ k, decodeKey c.1 = some k → MirrorRunnableFull c.1 c.2.2 k) →
      childAcceptedInCircuit dV dA c → VmChildHolds kA kV sysV TV c →
      VmChildStatement kA kV sysV TV Ix.Cert.MultiStark.FormalKey.entryIndex c := by
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  exact ⟨Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight
      hdecA hchkA hsA hdecV hb hex hk hsV hroots hTV hchkV s₀,
    fun _ _ _ hrun hacc hH =>
      vmChildStatement_of_runnable hsV hrootV hdecK hfixed hkeyV hunsegV hwtV hrun hacc hH⟩

end WireBridge.NativeRootConsumer
