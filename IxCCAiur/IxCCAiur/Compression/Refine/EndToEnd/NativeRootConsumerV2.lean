import IxCCAiur.Compression.WireBridge.NativeRootConsumer
import IxCCAiur.Compression.Refine.EndToEnd.AggrChildren
import Ix.Cert.Aggr.RecursionPcdKinds

/-! # The natively verified aggregation root down to the IxVM consumer statements, children by kind

`WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight` with the Ix headline over
a relation of the execution to the children (`RecursionPcdKinds`, no `ChildArgsDecode`), and the
content of the recursive-composition heuristic on every IxVM batch the circuit accepts, whole or
range-assembled.

* `vmChildStatement_of_runnable_batch`: on a runnable IxVM batch the circuit accepts, whole or
  piecewise by a range tree (`WireBridge.AggrChildren.VmBatchNodeAccepted`), `VmChildStatement`
  follows from the base-field statement, given the range assembly (`RangeAssembly`: a batch
  accepted piecewise is accepted whole).
* `ix_aggregation_consumer_sound_pcd_tight_by_kind`: the statement of
  `RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_tight_by_kind` for the deployed keys,
  the heuristic's content on runnable children of the uniform child check, and, under
  `RangeAssembly`, on runnable IxVM batches of both kinds.

| Hypothesis | Kind |
|---|---|
| `decodeKey`, `keyChecksPinnedImported`, `toPinnedSystem`, `buildExported`, `exportExecution`, `formalKeyOfCert`, `rootChecksB`, `keyOk kV` | Runnable checks |
| `AggregateExecutionRel preparedA (IsAggrNode kA kV) R argsOf execChildren` | Open named Prop (`execChildren` pinned by its instance, `Refine.EndToEnd.execChildrenDec` for the deployed aggregator) |
| `RangeAssembly` (range batches only) | Mirror-side lemma, a named hypothesis until proved |
| `ChildSoundAfter … Class (VmChildStatement …) κ` | Heuristic (recursive composition) |
| `Class A adv root`, `(adv k).QueryBound Q`, `LoadBounded … W A adv root` | Adversary class |
-/

set_option autoImplicit false

namespace WireBridge.NativeRootConsumer

open StarkWire CompressWrapPure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Stark (System)

/-- **On runnable IxVM batches, whole or range-assembled, the heuristic's content is the
base-field statement.** As `vmChildStatement_of_runnable`, for a node the circuit accepts as an
IxVM batch (`VmBatchNodeAccepted`: verified whole, or piecewise by a range tree), given the range
assembly. -/
theorem vmChildStatement_of_runnable_batch (HR : WireBridge.AggrChildren.RangeAssembly)
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : keyOk kV = true) (hunsegV : keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    {dV dA : Digest32Words} {c : ByteNode}
    (hrun : ∀ k, decodeKey c.1 = some k → MirrorRunnableFull c.1 c.2.2 k)
    (hacc : WireBridge.AggrChildren.VmBatchNodeAccepted dV dA c)
    (hH : VmChildHolds kA kV sysV TV c) : VmChildStatement kA kV sysV TV idx c := by
  have hw := WireBridge.AggrChildren.wholeVmAccepted_of_vmBatchNodeAccepted HR hacc
  have hc : childAcceptedInCircuit dV dA c := by
    refine ⟨0, ?_⟩
    rw [ofBytes_eq_ofUInt8List, ofBytes_eq_ofUInt8List, ofBytes_eq_ofUInt8List]
    exact hw
  exact vmChildStatement_of_runnable hsV hrootV hdecK hfixed hkey hunsegV hwtV hrun hc hH

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, natively
verified root, at the tight root error, children a relation of the execution.**

The hypotheses on the keys are those of `ix_aggregation_consumer_sound_pcd_tight` (runnable
checks). Then:

* the statement of
  `Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_tight_by_kind`: for the
  recursive system `R` whose children are related by `execChildren` to the recorded calls of the
  root witness's accepting `MultiStark::ix_aggr` execution (`AggregateExecutionRel`), under the
  recursive-composition heuristic `ChildSoundAfter … Class (VmChildStatement …) κ`,
  `Pr[root accepted ∧ ConsumerFails … R.children root 1] ≤ ∑ i, twoKeyTightErr … i + κ Q`;
* on every runnable node the uniform child check accepts, `VmChildStatement` follows from the
  base-field statement `VmChildHolds`;
* under `RangeAssembly`, the same on every runnable IxVM batch the circuit accepts, whole or
  range-assembled (`VmBatchNodeAccepted`). -/
theorem ix_aggregation_consumer_sound_pcd_tight_by_kind {vkA vkV : ByteArray} {kA kV : Key}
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
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true) (s₀ : Digest) :
    type_of% (Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_tight_by_kind
      hdecA hchkA hsA hdecV hb hex hk hsV hroots hTV hchkV s₀) ∧
    (∀ (dV dA : Digest32Words) (c : ByteNode),
      (∀ k, decodeKey c.1 = some k → MirrorRunnableFull c.1 c.2.2 k) →
      childAcceptedInCircuit dV dA c → VmChildHolds kA kV sysV TV c →
      VmChildStatement kA kV sysV TV Ix.Cert.MultiStark.FormalKey.entryIndex c) ∧
    (WireBridge.AggrChildren.RangeAssembly →
      ∀ (dV dA : Digest32Words) (c : ByteNode),
        (∀ k, decodeKey c.1 = some k → MirrorRunnableFull c.1 c.2.2 k) →
        WireBridge.AggrChildren.VmBatchNodeAccepted dV dA c → VmChildHolds kA kV sysV TV c →
        VmChildStatement kA kV sysV TV Ix.Cert.MultiStark.FormalKey.entryIndex c) := by
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  exact ⟨Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_tight_by_kind
      hdecA hchkA hsA hdecV hb hex hk hsV hroots hTV hchkV s₀,
    fun _ _ _ hrun hacc hH =>
      vmChildStatement_of_runnable hsV hrootV hdecK hfixed hkeyV hunsegV hwtV hrun hacc hH,
    fun HR _ _ _ hrun hacc hH =>
      vmChildStatement_of_runnable_batch HR hsV hrootV hdecK hfixed hkeyV hunsegV hwtV hrun hacc hH⟩

end WireBridge.NativeRootConsumer
