import CryptixProofs.CertiFRI.P3.KeyChecksImported
import Ix.Cert.ProgramBridge.Accepted
import Ix.Cert.ProgramBridge.MultiStarkPrograms
import IxCCAiur.AggrEnvelopeFirInput
import IxCCAiur.RecursiveFirPublic

/-! # Native STARK statements for the compiled two-digest verifier entries -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledVerifierIngress

open Aiur Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.ProgramBridge

/-- The native byte verifier's public claim and the field statement supplied by its
soundness theorem refer to the same proof and the same generated key. -/
structure CheckedBatch (key : Key) (sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest)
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
  {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
  {index : Nat} {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}

abbrev DigestLink (source : Generic.Source Fp) (entry : String) (key : Key)
    (sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest) (T : FixedTrace Goldilocks) (index : Nat) :=
  ProgramLink source entry key sys T index (tupleArgs (widths := [8, 8]))
    (tupleWords (widths := [8, 8]))

/-- An accepted field witness for the compiled key gives a unit-returning execution
on the public digests claimed by the byte verifier. -/
theorem unit_call (link : DigestLink source entry key sys T index)
    (unit : link.result = .tuple []) (batch : CheckedBatch key sys T index a b bytes) :
    ∃ heap : Heap Fp, EvalFn source.world entry [IxVM.Refinement.digest8Value a,
      IxVM.Refinement.digest8Value b] [] (.tuple []) heap := by
  obtain ⟨G, d, acc⟩ := batch.accepted
  have roundTrip := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec batch.wire)
    batch.template
  obtain ⟨msg, rows, heights, two, budget, claims⟩ := factsOf_accepted batch.system
    batch.fixedRoot roundTrip (Cryptix.CertiFRI.Stark.System.admissible_sound batch.admissible).1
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
    ∃ heap : Heap Fp, AggrStreamABI.EnvelopeAcceptedCall source.world layout root (IxVM.Refinement.digest8Value a)
      (IxVM.Refinement.digest8Value b) [] heap := by
  obtain ⟨heap, ev⟩ := unit_call link unit batch
  exact ⟨heap, AggrStreamABI.envelope_alias_calls_selected checks
    TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel) io
    wrapped checkedAlias name target pass ev⟩

end Batch

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Stark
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
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap) :=
  imported_consumer_bound decoded system imported _ (unit_call link unit)

/-- For an actual compiler certificate, the verified key and the runnable root-message
checks determine the source entry, all sixteen public words and the unit result. -/
theorem unit_call_bound_of_checks {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id} {ex : Aiur.Execution.Export Fp} {index : Nat}
    {key : Key} {sys : System Goldilocks Digest} {vk : ByteArray}
    (compiled : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (exported : source.exportExecution [entry] = .ok ex)
    (derived : formalKeyOfCertOf cert ex index = .ok key) (decoded : decodeKey vk = some key)
    (system : key.toPinnedSystem = some sys)
    (root : rootChecksOfB cert [8, 8] (Ix.Cert.IxVMBridge.callableIndexFast
      (certBytecodeOf cert ex)) index = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true →
      NativeBound key sys T index (fun a b => ∃ heap : Heap Fp, EvalFn source.world entry
        [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap) := by
  intro T imported
  obtain ⟨_, link, unit⟩ := programLink_unit_of_checks compiled exported derived system root
  exact unit_call_bound decoded system imported link unit

/-- At the native Johnson bound, the recursive entry passes both public digest
values and all three private streams to its selected function at their FIR types. -/
theorem recursive_bound {source : Generic.Source Fp} {vk : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {index : Nat}
    (decoded : decodeKey vk = some key) (system : key.toPinnedSystem = some sys)
    (imported : (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true)
    (link : DigestLink source "MultiStark::verify_multi_stark_proof" key sys T index)
    (unit : link.result = .tuple [])
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatLower.BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {spec : CompressionIntrinsics.AliasSpec}
    (entry : RecursiveFirInput.publicEntryOk P cert plan i program source spec = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld source = true)
    (blake : Blake3Spec.checkBlake3World source = true) (io : WitnessIO.checkIxvmIOFunctions source = true) :
    NativeBound key sys T index (fun a b => ∃ heap : Heap Fp,
      RecursiveFirInput.AcceptedFirCall P cert plan program source.world i (IxVM.Refinement.digest8Value a)
        (IxVM.Refinement.digest8Value b) [] heap) := by
  refine imported_consumer_bound decoded system imported _ fun batch => ?_
  obtain ⟨heap, call⟩ := unit_call link unit batch
  exact ⟨heap, RecursiveFirInput.publicEntryOk_goldilocks entry kernel blake io call⟩

/-- An accepted aggregation STARK over the linked source binds the claimed digests
to an accepting call on its private envelope, up to the imported key's native error. -/
theorem aggregation_bound {source : Generic.Source Fp} {vk : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {index : Nat}
    (decoded : decodeKey vk = some key) (system : key.toPinnedSystem = some sys)
    (imported : (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true)
    (link : DigestLink source AggrStreamABI.Entry.envelope.publicName key sys T index)
    (unit : link.result = .tuple [])
    {program : Generic.Program Nat} {layout : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatLower.BigNatPlan}
    (ingress : AggrStreamABI.CheckedEnvelopeIngress program source layout root i)
    (inputs : AggrStreamABI.resolvedEnvelopeInputsOk P cert plan i root layout = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld source = true)
    (blake : Blake3Spec.checkBlake3World source = true)
    (io : WitnessIO.checkIxvmIOFunctions source = true)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (checkedAlias : CompressionIntrinsics.checkAliasEntry source spec = true)
    (name : spec.entry = AggrStreamABI.Entry.envelope.publicName)
    (target : spec.targetEntry = Lower.qualified (Lower.entryName i)) (pass : spec.assertOk = false) :
    NativeBound key sys T index (fun a b => ∃ heap : Heap Fp, ∃ digest bytes,
      RecursiveFirInput.resolveLayouts P cert root layout.core = some (digest, bytes) ∧
      AggrStreamABI.EnvelopeFirCall source.world P cert plan i root digest bytes
        (IxVM.Refinement.digest8Value a) (IxVM.Refinement.digest8Value b) [] heap) := by
  refine imported_consumer_bound decoded system imported _ fun batch => ?_
  obtain ⟨heap, body⟩ := aggregation link unit batch ingress kernel
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io)
    wrapped checkedAlias name target pass
  exact ⟨heap, body.resolvedFirInputs inputs⟩

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.recursive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursive_bound

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.unit_call_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_call_bound

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.unit_call_bound_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_call_bound_of_checks

/-- info: 'IxCC.AiurBackend.CompiledVerifierIngress.aggregation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregation_bound

end IxCC.AiurBackend.CompiledVerifierIngress
