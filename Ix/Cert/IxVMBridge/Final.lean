import Ix.Cert.IxVMBridge.Imported
import Ix.Cert.IxVMBridge.TwoRun
import Ix.Cert.IxVMBridge.Adapt
import Ix.Cert.IxVMBridge.Messages
import Ix.Cert.IxVMBridge.Budget
import Ix.Cert.IxVMBridge.ShardedRom
import Ix.Cert.IxVMBridge.ShardedCheckMemo
import Ix.Cert.IxVMBridge.ClaimsBytes
import IxVM_A.CompiledCert
import Ix.IxVM_A.Consistency.TableValid

set_option autoImplicit false

/-! # From accepted IxVM batch proofs to the IxVM consumer statement

This file composes CertiFRI's base-field soundness statement for `verifyBatchBytes` on the pinned
IxVM key with the Aiur circuit soundness of the IxVM program (`IxVM.Refinement.CircuitSound`) and
with the two-run consistency statement it is proved for (`IxVM.Refinement.Endpoint.circuitComposed`).

## The link between the key and the program (`IxVMLink`)

The key bytes are produced by the Rust compiler from the IxVM package; nothing in Lean computes
them. `IxVMLink key sys T idx` collects, as one named hypothesis, what the composition needs to
know about them:

* a certified compilation `cert : IxVM_A.CompiledCert id` of `IxVM_A.source` at `verify_claim`, its
  grouping plan and the lowering parameters (`fixedMaps`, `romWidths`, `logBlowup = 2`,
  `segmented`, `extDegree = 3`, vectorized ROM);
* `KeyGraphSem`: evaluating the graph of every circuit of the key's system `sys` on any row gives
  the values of the lowered Aiur constraints and lookups of the corresponding circuit of
  `lowerFullSystem` (every lowered constraint is a zero of the key; the key's lookups are the
  lowered lookups as a multiset); and `FixedTableSem`: the fixed traces `T` committed by the key
  hold the map claims of the source;
* static facts of the plan (distinct circuit names, enables, ROM widths, memory widths) and the
  shape of the public root message of `verify_claim(d)` for every digest `d`.

Every field is a statement about fixed objects (the key, the program, its compilation and `T`),
none about a proof or a witness. They are discharged by evaluation of the compiler, not by the
kernel.

## The deterministic step (`consumer_of_fieldPlainBase`)

If a batch preamble satisfies CertiFRI's `BatchStatementHoldsFieldPlainBase` for the key's
system and `T`, its messages pass Ix's message policy, its rows Ix's row bound and CertiFRI's
lookup-row budget, its trace heights the verifier's height checks, and its only claim is the
call of `verify_claim` on `d`, then for every `P` with `CircuitSound P` some observed derivation
of `verify_claim(d)` satisfies `P`.

## The probabilistic statement (`ixvm_two_run_soundness`)

In the two-batch experiment (`twoBatchExperiment`), the probability that both batches are
accepted for the claims of `dB` and `dA` while no pair of observed derivations of
`verify_claim(dB)` and `verify_claim(dA)` satisfies `IxVM.Consistency.ComposedSpec` is at most
the sum of CertiFRI's tight bound for the adversary and for the adversary that also runs one
verification.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM.Refinement (CircuitSound digestValue verifyClaim)

/-- The lowered system of the IxVM compilation at the production lowering parameters. -/
abbrev loweredOf {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta) (romWidths : List Nat) :
    List (CompiledCircuit Fp) :=
  lowerFullSystem callableId cert.plan fixedMaps romWidths 2 true 3 .vectorized

/-- **The link between the pinned key and the IxVM program** (see the module docstring). -/
structure IxVMLink (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (idx : ℕ) where
  id : String → Except String Nat
  cert : IxVM_A.CompiledCert id
  callableId : String → Nat
  idOk : ∀ x n, id x = .ok n → n = callableId x
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  names : (circuitNames cert.plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips cert.plan, checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  sem : KeyGraphSem sys (loweredOf cert callableId fixedMaps romWidths)
  fixedSem : FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system) callableId
    (lowerPlanFunctionsOrdered callableId cert.plan).length
    (lowerFixedTables (F := Fp) fixedMaps 2)
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD
        ((lowerPlanFunctionsOrdered callableId cert.plan).length +
          (lowerFixedTables (F := Fp) fixedMaps 2).length + j) default)
  rootOf : Digest8 → Message Fp
  wiresOf : Digest8 → List (WireValue Fp)
  output : WireValue Fp
  result : Value Fp
  signed : ∀ d, Erasure.Signed cert.compiled.system ⟨IxVM_A.entry, wiresOf d, output⟩
  rooted : ∀ d, Depth.erase cert.cfg (rootOf d) =
    Erasure.message cert.compiled.system ⟨IxVM_A.entry, wiresOf d, output⟩
  outside : ∀ d, (rootOf d).channel ∉ cert.cfg.names
  arguments : ∀ d, DecodesValues cert.specialized.program.enums (wiresOf d)
    (entryValues [digestValue d])
  decoded : output.decode cert.specialized.program.enums = some result
  rootEncode : ∀ d, trimZeros (encode callableId (rootOf d)) = trimZeros (claimFp idx d)
  shaped : ∀ d, Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootOf d) (2 ^ 63) = true
  ctxEmpty : ∀ d, (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf d) = .ok ()

/-! ## Claims -/

theorem foldl_append_claims (hs : List (Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest))
    (acc : Array (Array Goldilocks)) :
    (hs.foldl (fun acc h => acc ++ h.claims) acc).toList =
      acc.toList ++ hs.flatMap fun h => h.claims.toList := by
  induction hs generalizing acc with
  | nil => simp
  | cons h t ih => simp [ih]

/-- The base-field claims of a batch are its claims (`batchClaims`, in shard order) read through
`Goldilocks.toZMod`. -/
theorem batchClaimsFp_eq (b : Wire.Batch) :
    batchClaimsFp b.preamble =
      (batchClaims b).toList.map fun c => c.toList.map Ix.Cert.MultiStark.baseToFp := by
  simp only [batchClaimsFp, batchClaims, ← Array.foldl_toList, foldl_append_claims,
    List.nil_append, List.map_flatMap]
  rfl

/-! ## The deterministic step -/

/-- **An accepted IxVM batch statement gives the circuit statement of `verify_claim(d)`.**

Let `L` link the key to the IxVM program. Let the batch preamble `pre` satisfy CertiFRI's
`BatchStatementHoldsFieldPlainBase` for the key's system `sys` and the fixed traces `T`, pass the
message policy (`messagesOk`) and the row bound (`batchRowsOk`) of Ix's verifier, have its trace
heights pass the verifier's height checks (`hheights`, `htwo`) and its lookup rows within the
key's budget, which is below `2 ^ 63` (`hlk`), and carry exactly one claim, the call of `verify_claim` on `d`
(`hclaims`). Then for every source statement `P` that the circuit proves (`CircuitSound P`), some
observed derivation of `verify_claim(d)` has calls satisfying `P`. -/
theorem consumer_of_fieldPlainBase {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink key sys T idx)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {d : Digest8}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFp idx d]) :
    ∀ P : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) → Digest8 → Prop, CircuitSound P →
      ∃ (value : Aiur.SourceValue IxVM_A.F) (heap : Aiur.Heap IxVM_A.F) (calls : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)),
        ObsFn IxVM_A.source.world verifyClaim [digestValue d] [] value heap calls ∧ P calls d := by
  intro P hP
  set lowered := loweredOf L.cert L.callableId L.fixedMaps L.romWidths with hlowered
  obtain ⟨t, hsat⟩ := loweredSystemSatisfiedSharded_of_fieldPlainBase L.callableId L.cert.plan
    L.fixedMaps L.romWidths 2 true 3 .vectorized (L.rootOf d) L.sem L.fixedSem hheights htwo
    hclaims (L.rootEncode d).symm L.enables (msgLedger_boundaryOk hmsg) h
  obtain ⟨ivlsOf, hEq, hdisj⟩ := msgLedger_eq_memsegPreambleLedger hmsg L.romNodup L.keyRom
  rw [hEq] at hsat
  set traces := shardTraces sys pre t lowered.length with htraces
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hn : lowered.length = (lowerPlanFunctionsOrdered L.callableId L.cert.plan).length +
      (lowerFixedTables (F := Fp) L.fixedMaps 2).length + L.romWidths.length := by
    simp [hlowered, loweredOf, lowerFullSystem_eq_map, lowerRomCircuitsWithLayout_eq]
    omega
  have hromCnt := romEntries_romShardsOf_forall₂ sys pre t L.callableId L.cert.plan L.fixedMaps
    2 key lowered.length L.romWidths .vectorized Aiur.Library.U32.Goldilocks.modulus
    (by norm_num [Aiur.Library.U32.Goldilocks.modulus]) hn L.romLanes hrows
  have hvalid := extractWidthROMSharded_valid_segmented_zmod hp16 L.callableId L.idOk L.cert.plan
    L.fixedMaps L.romWidths L.romNodup (fun w hw => lt_trans (L.romWidthsLt w hw) h63lt) 2 3
    .vectorized (L.rootOf d) ivlsOf (fun w _ => hdisj w) traces hsat hromCnt
  have hctx : (Depth.system L.cert.cfg L.cert.prepared.system).checkContext
      (Erasure.rawROM (extractWidthROMSharded L.romWidths .vectorized
        (romShardsOf L.callableId L.cert.plan L.fixedMaps 2 traces))) (L.rootOf d) = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp (L.ctxEmpty d)
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hvalid, hwf⟩
  have hlen : ∀ ci (hci : ci < lowered.length),
      lowered[ci].lookups.length = (sys.circuits.getD ci default).graph.lookups.size := by
    intro ci hci
    have := (L.sem.lookups ci hci (RingHom.id Fp) ⟨#[], #[], #[], #[], #[], #[], #[], 0, 0, 0⟩).length_eq
    simpa using this.symm
  have hbud : shardedBudget lowered traces < 2 ^ 63 := by
    have := shardedBudget_shardTraces_le sys pre t lowered hlen
    rw [htraces]
    omega
  obtain ⟨wrows, hwlen, hmemo⟩ := lowerFullSystem_satisfied_implies_checkMemo_sharded
    L.callableId L.idOk L.cert.plan L.cert.wellFormedActivation L.names L.fixedMaps L.romWidths
    2 true 3 .vectorized (L.rootOf d) _ traces hsat goldilocks_smallCast_63
    goldilocks_sixteen_lt_63 hbud L.romWidthsLt L.memWidth (L.shaped d) hctx
  have hrowsLen : wrows.length ≤ 2 ^ 39 :=
    hwlen.trans ((shardedRows_fnShardsOf_le _ _ _).trans
      (shardedRows_shardTraces_le_of_batchRowsOk key sys pre t _ hrows))
  have hromLen := romEntries_romShardsOf_le sys pre t L.callableId L.cert.plan L.fixedMaps 2 key
    lowered.length L.romWidths .vectorized L.romLanes hrows
  obtain ⟨value, heap, calls, hobs, -, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen d (L.signed d) (L.rooted d) (L.outside d)
      hrowsLen hmemo (L.arguments d) L.decoded
  exact ⟨value, heap, calls, hobs, hpc⟩

/-! ## Acceptance in the experiment -/

/-- **A batch accepted in the experiment**: some oracle agreeing with the log `l` makes the pinned
byte-level verifier of the key's Aiur profile accept the claims, messages and proof bytes `o` for
the key with root `d`, and the batch passes Ix's batch checks (`batchPolicyOk`, which
`verifyBatchBytes` runs). -/
def AcceptedIn (key : Key) (l : Log ByteAns) (d : Digest)
    (o : ByteArray × ByteArray × ByteArray) : Prop :=
  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
    (aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2 = true) ∧
  batchPolicyOk key o.2.1 o.2.2 = true

/-- **What an accepted batch gives the deterministic step**: its preamble passes the message
policy and the row bound, its trace heights the height and two-adicity checks, its lookup rows
the key's budget (below `2 ^ 63`), and its claims are the claims the claims bytes decode to. -/
theorem facts_of_accepted {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2
      = true)
    (hpol : batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    messagesOk key pre.headers.size pre.messages = true ∧ batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

/-! ## The two-run statement -/

/-- **The consumer statement of two runs**: some observed derivation of `verify_claim(dB)` (the
`binding` claim) with calls `callsB` and some observed derivation of `verify_claim(dA)` (the
typing claim) with calls `callsA` satisfy `IxVM.Consistency.ComposedSpec callsA callsB dA dB`. -/
def Consumer2 (dA dB : Digest8) : Prop :=
  ∃ (valueB : Aiur.SourceValue IxVM_A.F) (heapB : Aiur.Heap IxVM_A.F) (callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)),
    ObsFn IxVM_A.source.world verifyClaim [digestValue dB] [] valueB heapB callsB ∧
    ∃ (valueA : Aiur.SourceValue IxVM_A.F) (heapA : Aiur.Heap IxVM_A.F) (callsA : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)),
      ObsFn IxVM_A.source.world verifyClaim [digestValue dA] [] valueA heapA callsA ∧
      IxVM.Consistency.ComposedSpec.{0} callsA callsB dA dB

/-- **Two statements of the circuit give the consumer statement.** -/
theorem consumer2_of_fieldPlainBase {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink key sys T idx)
    (hcc : IxVM.Consistency.CircuitComposed.{0}) {B : Cryptix.CertiFRI.Stark.BatchBounds}
    {preB preA : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {dB dA : Digest8}
    (hB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B preB)
    (hA : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B preA)
    (fB : messagesOk key preB.headers.size preB.messages = true ∧ batchRowsOk key preB = true ∧
      (∀ q ∈ shardPairs preB, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs preB,
        q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
      Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preB + 1 < 2 ^ 63 ∧
      batchClaimsFp preB = [claimFp idx dB])
    (fA : messagesOk key preA.headers.size preA.messages = true ∧ batchRowsOk key preA = true ∧
      (∀ q ∈ shardPairs preA, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs preA,
        q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
      Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preA + 1 < 2 ^ 63 ∧
      batchClaimsFp preA = [claimFp idx dA]) :
    Consumer2 dA dB := by
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := fB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := fA
  unfold IxVM.Consistency.CircuitComposed at hcc
  obtain ⟨vB, eB, callsB, oB, hsB⟩ := consumer_of_fieldPlainBase L hB mB rB hhB htB lB cB
    (fun callsB dB => CircuitSound fun callsA dA =>
      IxVM.Consistency.ComposedSpec.{0} callsA callsB dA dB) hcc
  obtain ⟨vA, eA, callsA, oA, hsA⟩ := consumer_of_fieldPlainBase L hA mA rA hhA htA lA cA
    (fun callsA dA => IxVM.Consistency.ComposedSpec.{0} callsA callsB dA dB) hsB
  exact ⟨vB, eB, callsB, oB, vA, eA, callsA, oA, hsA⟩

/-- **End-to-end soundness of `ix verify` for two IxVM claim proofs.**

`vkBytes` decodes to the pinned IxVM key `key`, which passes the runnable key checks and commits
to the root of the fixed traces `T`, and `L` links it to the IxVM program. Then:

1. `verifyBatchBytes vkBytes` accepts only batches passing `batchPolicyOk` that the pinned
   byte-level verifier of the key's Aiur profile accepts against keyed BLAKE3;
2. the byte-level verifier reads `vkBytes` as the bytes of `key`, and `key` is the key generated
   from `T`;
3. in the experiment that generates the key from `T`, runs an adversary with at most `Q` queries
   and transcript load at most `W` on every key, and verifies two batches it outputs
   (`twoBatchExperiment`), the probability that both are accepted (`AcceptedIn`), their claims
   bytes decode to the claims of `verify_claim(dB)` and `verify_claim(dA)`, and the consumer
   statement `Consumer2 dA dB` fails, is at most
   `tightBound S N_T N SQ Q W + tightBound S N_T N SQ (Q + N_V) (W + N_V (S + 1))`,
   `N_V = N_T + N`. -/
theorem ixvm_two_run_soundness {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink key sys T idx) (hcc : IxVM.Consistency.CircuitComposed.{0})
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
        batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true ∧
        (aiurProfile key).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest vkBytes claimsBytes
          (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      (aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        (aiurProfile key).verifyBytesPinnedOf G (encodeKey key) claimsBytes messagesBytes
          proofBytes) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    let P := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧ ¬ Consumer2 dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            tightBound P.bounds.shards NT N SQ Q W +
              tightBound P.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (P.bounds.shards + 1)) := by
  obtain ⟨hkd, -, hcongr, hreal, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hreal, hcongr, hkd, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        (aiurProfile key).bounds)
      (fun Q W => tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W)
      hbound adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted hks hroot hdecK hfixed haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted hks hroot hdecK hfixed haccA hpolA
  exact hnot (consumer2_of_fieldPlainBase L hcc sB sA
    ⟨mB, rB, hhB, htB, lB, cB idx dB hcB⟩ ⟨mA, rA, hhA, htA, lA, cA idx dA hcA⟩)

end Ix.Cert.IxVMBridge
