import CertiFriProofs.P3.KeyChecksImported
import Ix.Cert.ProgramBridge.Accepted
import Ix.Cert.ProgramBridge.MultiStarkPrograms
import IxCCAiur.AggrEnvelopeEntrySound

/-! # Native STARK statements for the compiled two-digest verifier entries -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledVerifierIngress

open Aiur Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLinkPinned CertiFri.P3.ByteLinkPinnedFixed
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.ProgramBridge

/-- The native byte verifier's public claim and the field statement supplied by its
soundness theorem refer to the same proof and the same generated key. -/
structure CheckedBatch (key : Key) (sys : CertiFri.Stark.System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (index : Nat) (a b : Digest8)
    (bytes : ByteArray × ByteArray × ByteArray) : Prop where
  system : key.toPinnedSystem = some sys
  fixedRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]
  wire : key.wireOk = true
  template : (keyWith key default).check = true
  admissible : sys.admissible = true
  accepted : ∃ G d, (aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
    bytes.1 bytes.2.1 bytes.2.2 = true
  policy : batchPolicyOk key bytes.2.1 bytes.2.2 = true
  claims : ClaimsForOf index (tupleWords (digestPair a b)) bytes.1
  statement : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
    (aiurProfile key).bounds (pinnedBatchOf bytes.2.2).batch.preamble

section Batch

variable {source : Generic.Source Fp} {entry : String} {key : Key}
  {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
  {index : Nat} {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}

abbrev DigestLink (source : Generic.Source Fp) (entry : String) (key : Key)
    (sys : CertiFri.Stark.System Goldilocks Digest) (T : FixedTrace Goldilocks) (index : Nat) :=
  ProgramLink source entry key sys T index (tupleArgs (widths := [8, 8]))
    (tupleWords (widths := [8, 8]))

/-- An accepted field witness for the compiled key gives a unit-returning execution
on the public digests claimed by the byte verifier. -/
theorem unit_call (link : DigestLink source entry key sys T index)
    (unit : link.result = .tuple []) (batch : CheckedBatch key sys T index a b bytes) :
    ∃ heap : Heap Fp, EvalFn source.world entry [IxVM.Refinement.digestValue a,
      IxVM.Refinement.digestValue b] [] (.tuple []) heap := by
  obtain ⟨G, d, acc⟩ := batch.accepted
  have roundTrip := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec batch.wire)
    batch.template
  obtain ⟨msg, rows, heights, two, budget, claims⟩ := factsOf_accepted batch.system
    batch.fixedRoot roundTrip (CertiFri.Stark.System.admissible_sound batch.admissible).1
    acc batch.policy
  obtain ⟨rom, table, valid, _, size, checked⟩ := memoFacts_of_fieldPlainBase link
    batch.statement msg rows heights two budget (claims _ _ batch.claims)
  have decoded := link.decoded
  rw [unit] at decoded
  obtain ⟨_, heap, _, obs, rep, _⟩ :=
    link.cert.prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed
      link.cert.compiled link.cert.depthCertified link.cert.bitsLe24 link.cert.plan
      link.cert.wellFormedActivation (List.mem_singleton.mpr rfl) valid
      (link.signed _) (link.rooted _) (link.outside _) size checked (link.arguments _) decoded
  cases rep with
  | tuple items =>
    cases items
    exact ⟨heap, (tupleArgs_digestPair a b) ▸ obs.erase⟩

/-- The public aggregation call extracted from the STARK passes its claimed digests
and the privately read canonical envelope to the selected function, which returns one. -/
theorem aggregation (link : DigestLink source AggrStreamABI.Entry.envelope.publicName key sys T index)
    (unit : link.result = .tuple []) (batch : CheckedBatch key sys T index a b bytes)
    {program : Generic.Program Nat} {layout : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : AggrStreamABI.CheckedEnvelopeIngress program source layout root i)
    (kernel : KernelPrimSpec.checkKernelPrimWorld source = true)
    (io : WitnessIO.IxVMIOWorld source.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (checkedAlias : CompressionIntrinsics.checkAliasEntry source spec = true)
    (name : spec.entry = AggrStreamABI.Entry.envelope.publicName)
    (target : spec.targetEntry = Lower.qualified (Lower.entryName i)) (pass : spec.assertOk = false) :
    ∃ heap : Heap Fp, AggrStreamABI.EnvelopeAcceptedCall source.world layout root (IxVM.Refinement.digestValue a)
      (IxVM.Refinement.digestValue b) [] heap := by
  obtain ⟨heap, ev⟩ := unit_call link unit batch
  exact ⟨heap, AggrStreamABI.envelope_alias_calls_selected checks
    TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel) io
    wrapped checkedAlias name target pass ev⟩

/-- An accepted recursive call binds both public digests and the three private byte
sequences to the arguments on which the selected verifier returned one. -/
theorem recursive (link : DigestLink source "MultiStark::verify_multi_stark_proof" key sys T index)
    (unit : link.result = .tuple []) (batch : CheckedBatch key sys T index a b bytes)
    {layout : RecursiveEntry.Layout} {root : Fir.FunId} {i : Nat}
    (digestLocal : Lower.hasDoubleColon layout.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon layout.bytes.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (WitnessIO.streamToDataByteListName layout.bytes).toList = false)
    (kernel : KernelPrimSpec.checkKernelPrimWorld source = true)
    (io : WitnessIO.IxVMIOWorld source.world) (stark : WitnessIO.checkStarkIOFunctions source = true)
    (word : World.checkFunction source ParamsEntry.checkU32Fn = true)
    (converter : World.checkFunction source (RecursiveEntry.byteConverter layout) = true)
    (bridge : World.checkFunction source (RecursiveEntry.bridge layout root) = true)
    (entryCheck : World.checkFunction source (RecursiveEntry.wrapper i) = true)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (checkedAlias : CompressionIntrinsics.checkAliasEntry source spec = true)
    (name : spec.entry = "MultiStark::verify_multi_stark_proof")
    (target : spec.targetEntry = Lower.qualified (Lower.entryName i)) (pass : spec.assertOk = false) :
    ∃ (k c p : List UInt8) (sd cd vk claims proof : SourceValue Fp) (mid heap : Heap Fp),
      RecursiveEntry.InputDigest layout mid (IxVM.Refinement.digestValue a) sd ∧
      RecursiveEntry.InputDigest layout mid (IxVM.Refinement.digestValue b) cd ∧
      RecursiveEntry.InputBytes layout mid k vk ∧ RecursiveEntry.InputBytes layout mid c claims ∧
      RecursiveEntry.InputBytes layout mid p proof ∧
      EvalFn source.world (Lower.qualified (Lower.funName root)) [sd, cd, vk, claims, proof] mid (.field 1) heap := by
  obtain ⟨heap, ev⟩ := unit_call link unit batch
  rw [← name] at ev
  have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped checkedAlias ev
  simp only [pass, Bool.false_eq_true, ite_false, target] at inner
  obtain ⟨k, c, p, sd, cd, vk, claims, proof, mid, _, args⟩ := RecursiveEntry.entry_calls_selected
    layout root digestLocal enumLocal helperLocal TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel) io stark word converter bridge entryCheck _ _ inner
  exact ⟨k, c, p, sd, cd, vk, claims, proof, mid, heap, args⟩

end Batch

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned GoldilocksExt3
  ByteLinkPinnedFixed TranscriptSim TightBound

/-- Work and failure event for a native pinned proof claiming two public digests. -/
def NativeBound (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (index : Nat) (post : Digest8 → Digest8 → Prop) : Prop :=
  let profile := aiurProfile key
  let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries profile.bounds.shards
  let NT := fixedRootQueries starkModel sys T
  let SQ := profile.bounds.shards * shardQueriesPinnedSponge sys profile.bounds.toBounds 32
  ∃ verifyM, ComputesByteVerifier (fixedCheckOf profile key sys T) (NT + N) verifyM ∧
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : Nat),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (profile.bounds.shards + 1)) W) →
      ∀ output : A → ByteArray × ByteArray × ByteArray,
        prob (fun out log =>
          Ix.Cert.IxVMBridge.AcceptedIn key log out.1.1 (output out.1.2) ∧
          ∃ a b, ClaimsForOf index (tupleWords (digestPair a b)) (output out.1.2).1 ∧ ¬ post a b)
          (byteExperiment verifyM (keyedAdversary key sys T adv)
            fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound profile.bounds.shards NT N SQ Q W

/-- An imported pinned key transfers the native byte-level Johnson error to a consumer
property established for each deterministic batch witness. The public claim and policy
are checked in the same oracle experiment as the adversary's proof. -/
theorem imported_consumer_bound {vk : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {index : Nat}
    (decoded : decodeKey vk = some key) (system : key.toPinnedSystem = some sys)
    (imported : (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true)
    (post : Digest8 → Digest8 → Prop)
    (consume : ∀ {a b bytes}, CheckedBatch key sys T index a b bytes → post a b) :
    NativeBound key sys T index post := by
  obtain ⟨k, S, hk, hs, hw, hcheck, _, hroot, hp⟩ := KeyChecked.keyChecksPinnedImported_spec imported
  have keyEq := Option.some.inj (hk.symm.trans decoded)
  subst k
  have sysEq := Option.some.inj (hs.symm.trans system)
  subst S
  obtain ⟨_, _, hadm, _⟩ := KeyChecked.pinnedSysOk_spec hp
  obtain ⟨k, S, hk, hs, hkd, _, _, _, verifyM, hcomp, bound⟩ :=
    KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked imported
  have keyEq := Option.some.inj (hk.symm.trans decoded)
  subst k
  have sysEq := Option.some.inj (hs.symm.trans system)
  subst S
  have template : (keyWith key default).check = true := by
    rwa [VerifyBytesPinnedKeyed.keyWith_check key default (FixedKeygen.fixedRoot sys T), hkd]
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
  refine (prob_mono (fun out log bad => ?_) _ _).trans (bound A adv Q W hQ hW output)
  obtain ⟨⟨raw, policy⟩, a, b, claim, fails⟩ := bad
  obtain ⟨G, agrees, accepted⟩ := raw
  exact ⟨⟨G, agrees, accepted⟩, fun statement =>
    fails (consume ⟨system, hroot, hw, template, hadm, ⟨G, _, accepted⟩, policy, claim, statement⟩)⟩



/-- Bad acceptance at a checked native binary pinned STARK entry has the
same Johnson error budget as the native field statement for its imported key. -/
theorem unit_call_bound {source : Generic.Source Fp} {entry : String} {vk : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {index : Nat}
    (decoded : decodeKey vk = some key) (system : key.toPinnedSystem = some sys)
    (imported : (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true)
    (link : DigestLink source entry key sys T index) (unit : link.result = .tuple []) :
    NativeBound key sys T index (fun a b => ∃ heap : Heap Fp, EvalFn source.world entry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] (.tuple []) heap) :=
  imported_consumer_bound decoded system imported _ (unit_call link unit)

/-- An accepted aggregation STARK over the linked source binds the claimed digests
to an accepting call on its private envelope, up to the imported key's native error. -/
theorem aggregation_bound {source : Generic.Source Fp} {vk : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {index : Nat}
    (decoded : decodeKey vk = some key) (system : key.toPinnedSystem = some sys)
    (imported : (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true)
    (link : DigestLink source AggrStreamABI.Entry.envelope.publicName key sys T index)
    (unit : link.result = .tuple [])
    {program : Generic.Program Nat} {layout : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (ingress : AggrStreamABI.CheckedEnvelopeIngress program source layout root i)
    (kernel : KernelPrimSpec.checkKernelPrimWorld source = true)
    (blake : Blake3Spec.checkBlake3World source = true)
    (io : WitnessIO.checkIxvmIOFunctions source = true)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (checkedAlias : CompressionIntrinsics.checkAliasEntry source spec = true)
    (name : spec.entry = AggrStreamABI.Entry.envelope.publicName)
    (target : spec.targetEntry = Lower.qualified (Lower.entryName i)) (pass : spec.assertOk = false) :
    NativeBound key sys T index (fun a b => ∃ heap : Heap Fp, AggrStreamABI.EnvelopeAcceptedCall
      source.world layout root (IxVM.Refinement.digestValue a) (IxVM.Refinement.digestValue b) [] heap) :=
  imported_consumer_bound decoded system imported _ fun batch =>
    aggregation link unit batch ingress kernel
      (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io)
      wrapped checkedAlias name target pass

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.recursive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursive

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.unit_call_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_call_bound

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.aggregation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregation_bound

end IxCC.AiurBackend.CompiledVerifierIngress
