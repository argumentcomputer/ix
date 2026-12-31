import IxCCAiur.Compression.Oracle.RefG.FixedSlotsG
import IxCCAiur.Compression.Oracle.RefG.FixedChildExecG

/-! # Execution evidence for the actual fixed-key children

Retain the shape, full key pointers, ordered roles and node witnesses of the
observed entry. Only the nodes produced by this extraction need to satisfy
the size, setup and framing checks. These are explicit obligations. The
historical statement carries eight words per digest, including for a VM
leaf. It is not a proof about the full-width v7 leaf. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Oracle.FixedExecDischarge

open Aiur (Value SourceValue Heap evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure CompressWrapPureG AggregatePure WireBridge
open CallsLogBase
open Oracle.ObsFnGBridge
open Oracle.RelativizedAggrCore
open Refine (Canon natV FieldArgsBounded callBound)
open Refine.Aggr (WordsCanon wordsV keyDigest allowedV allowedA addrWords_canon
  keyDigest_canon wordsV_inj proj8_wordsV ofUInt8List_eq_ofBytes)
open Refine.Aggr.FixedBatch (encoded)
open Refine.Aggr.FixedAllowed (params indexAt)
open Refine.Aggr.FixedDispatch (lookup_of_match)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open RefineG.AggrSlice (obsFnG_of_sharedCalls)
open RefineG.FixedDispatch (ChildG fixedPolicyFns fixed_entry_observedGF)
open RefineG.FixedShard (fixed_parent_observedGF_closed fixedChallengeFns fixedShardFns)
open RefineG.Transcript (SampleBoundG)
open Cryptix.CertiFRI.Oracle (Log)
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3 (Digest Goldilocks)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark.KeyBounds (claimLenOk)
open Ix.Cert.Aggr.Recursion (ByteNode CallsLogged)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk)

open Refine.Aggr.B2M16 (AllowedParams64 RepAddr64 b2m16Addr b2m16KeyDigest)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Oracle.CallsLog (runGTrace)
open RefineG.FixedDispatch (legacy_recursive_verifier_of_coreG)

/-- The key, claim and proof bytes belong to this slot and were
checked on the supplied trace. Keep the full child key address distinct
from the historical eight-word public statement. -/
def SlotRead (G : ByteOracleFn) (kb : ByteArray) (ap : AllowedParams64)
    (ad : Digest32Words) (log : List V6Entry) (sl : Bool × Digest32Words) (n : ByteNode) : Prop :=
  if sl.1 then
    b2m16Addr n.1.data.toList = ap.selfVkAddr ∧ n.2.1.size = 160 ∧
    BoundClaim ap.aggrIdx n ad sl.2 ∧
    verifyBatchBytesCoreG G 1
      (CompressWrapSpec.ofUInt8List n.1.data.toList)
      (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
      (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1 ∧
    (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
      (CompressWrapSpec.ofUInt8List n.1.data.toList)
      (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
      (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log)
  else
    n.1 = kb ∧ ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧
    ∃ B, Refine.Aggr.FixedBatch.ReadFacts n.2.1 B ∧ n.2.2 = encoded B ∧
      n.2.2.size = Refine.ProofDes.szBatch 1 B ∧
      (∀ e ∈ (batchChallengesGWithLog G (WireBridge.FixedChild.sys kb) B.headers B.messages B.pinned).2, e ∈ log) ∧
      (let bch := WireBridgeG.FixedChild.challengeG G (WireBridge.FixedChild.sys kb) B
       let mAcc := WireBridgeG.FixedChild.initialG G (WireBridge.FixedChild.sys kb) B
       ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 (WireBridge.FixedChild.sys kb) B.headers B.proofs B.pinned 0
         bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).2, e ∈ log) ∧
      (n.2.2.size < 2 ^ 40 →
        WireBridgeG.FixedChild.acceptsG G kb n.2.1 n.2.2 = true ∧
        (∀ e ∈ runGTrace G kb n.2.2, e ∈ log) ∧
        ∃ d : Digest8, ClaimsFor8 ap.verifyIdx d n.2.1 ∧ sl.2 = digest32OfDigest8 d)

theorem recover_slot {G : ByteOracleFn} {kb : ByteArray} {ap : AllowedParams64}
    {ad : Digest32Words} {log : List V6Entry} {sl : Bool × Digest32Words}
    (hc : ChildG G kb ap ad sl.1 sl.2 log) :
    ∃ c : ByteNode, SlotRead G kb ap ad log sl c := by
  rcases sl with ⟨kind, out⟩
  cases kind with
  | true =>
    obtain ⟨ck, cb, pb, key, len, bound, core, trace, _⟩ := hc
    exact ⟨(ck, cb, pb), key, len, bound, core, trace⟩
  | false =>
    obtain ⟨key, cb, B, read, len, chal, shards, fit⟩ := hc
    refine ⟨(kb, cb, encoded B), rfl, key, B, read, rfl, len, chal, shards, ?_⟩
    intro small
    obtain ⟨_, ok, _, trace, d, claim, word, _⟩ := fit (len ▸ small)
    exact ⟨ok, trace, d, claim, word⟩

/-- Preserve both the challenge and shard sublogs when moving a selected
slot to the parent log, including before the size check. -/
theorem SlotRead.mono_log {G : ByteOracleFn} {kb : ByteArray} {ap : AllowedParams64}
    {ad : Digest32Words} {lg log : List V6Entry} {sl : Bool × Digest32Words} {n : ByteNode}
    (h : SlotRead G kb ap ad lg sl n) (part : lg <:+: log) :
    SlotRead G kb ap ad log sl n := by
  rcases sl with ⟨b, d⟩
  cases b with
  | true =>
    obtain ⟨key, len, claim, core, trace⟩ := h
    exact ⟨key, len, claim, core, fun e he => part.subset (trace e he)⟩
  | false =>
    obtain ⟨key, pin, B, read, enc, len, chal, shards, fit⟩ := h
    refine ⟨key, pin, B, read, enc, len, fun e he => part.subset (chal e he),
      fun e he => part.subset (shards e he), ?_⟩
    intro small
    obtain ⟨acc, trace, rest⟩ := fit small
    exact ⟨acc, fun e he => part.subset (trace e he), rest⟩

/-- The exact setup key must match. An equality of digest projections is
insufficient. These checks are on the recovered node, including the actual
encoded batch size. -/
def FixedSlotSideConds (kA kV : Key) (idxA : ℕ) (k : Digest × Digest)
    (slot : Bool × Digest32Words) (c : ByteNode) : Prop :=
  c.2.2.size < 2 ^ 40 ∧
  if slot.1 then
    c.1 = setupVkA kA k ∧ c.1.size < 2 ^ 40 ∧
    entryClaimOk idxA c = true ∧ claimLenOk kA (childClaimLen c.2.1) = true ∧
    (aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1
  else IsVmNode kA kV c

/-- Use the core result on the same bytes after the full setup-key check.
The compatibility verifier's short key is computed from those bytes. -/
theorem recover_fixedChildExec_of_childG {G : ByteOracleFn}
    {kA kV : Key} {idxA : ℕ} {k : Digest × Digest}
    {kb : ByteArray} {ap : AllowedParams64} {ad : Digest32Words}
    {sl : Bool × Digest32Words} {log : List V6Entry} {c : ByteNode}
    (hkbV : kb = setupVkV kV k)
    (hck : WireBridge.FixedChild.checkKey kb = true)
    (hcon : TraceConsistent G log)
    (read : SlotRead G kb ap ad log sl c)
    (checked : FixedSlotSideConds kA kV idxA k sl c) :
    FixedAggrChildExec kA kV idxA k G c log := by
  rcases sl with ⟨kind, out⟩
  obtain ⟨small, side⟩ := checked
  cases kind with
  | true =>
    obtain ⟨key, klen, entry, clen, one⟩ := side
    obtain ⟨_, _, _, core, trace⟩ := read
    obtain ⟨acc, sub⟩ := legacy_recursive_verifier_of_coreG
      (kb := c.1) (cb := c.2.1) (pb := c.2.2) (keyDigest kb.data.toList) core trace
    exact .aggr 1 _ _ key klen small acc one clen entry hcon sub
  | false =>
    obtain ⟨key, _, _, _, _, _, _, _, fit⟩ := read
    obtain ⟨acc, trace, _⟩ := fit small
    rw [← key] at hck acc trace
    exact .vmFixedRun side (key.trans hkbV) hck acc hcon trace

/-- The actual controller, ordered roles and typed key cells from the
entry observation. In particular, a two-slot shape cannot be represented
by the empty list. -/
def Frame (s : Source F) (G : ByteOracleFn) (kb : ByteArray)
    (ad od : Digest32Words) (r : SourceValue F) (t : Heap F)
    (cs : List (Call F)) (log : List V6Entry)
    (blob : List UInt8) (shape : Nat) (slots : List (Bool × Digest32Words)) : Prop :=
  blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧ shape < 19 ∧
  Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) ∧
  ∃ dv da m calls slog, calls ⊆ cs ∧ slog <:+: log ∧
    RepAddr64 m (params blob).ixvmVkAddr dv ∧ RepAddr64 m (params blob).selfVkAddr da ∧
    (⟨Refine.Aggr.FixedEntry.name shape,
      Refine.Aggr.FixedEntry.args shape dv da blob (wordsV od), m⟩ : Call F) ∈ cs ∧
    ObsFnV6 s.world G (Refine.Aggr.FixedEntry.name shape)
      (Refine.Aggr.FixedEntry.args shape dv da blob (wordsV od)) m r t calls slog ∧
    slots.length ≤ 2 ∧ SlotLayout s G calls slog (slots.map Prod.fst) shape ∧
    ∀ sl ∈ slots, ChildG G kb (params blob) ad sl.1 sl.2 log

/-- Requirements on the observed identities and the corresponding child
bytes. This does not assume that every blob with a matching short digest
has the same keys, or that every batch fits the byte limit. -/
def FrameChecks (s : Source F) (G : ByteOracleFn) (kb : ByteArray)
    (ad od : Digest32Words) (r : SourceValue F) (t : Heap F)
    (cs : List (Call F)) (log : List V6Entry) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) : Prop :=
  ∀ blob shape slots, Frame s G kb ad od r t cs log blob shape slots →
    (params blob).aggrIdx = idxA ∧
    (params blob).ixvmVkAddr = b2m16Addr kb.data.toList ∧
    (params blob).selfVkAddr = b2m16Addr (setupVkA kA k).data.toList ∧
    ∀ sl ∈ slots, ∀ c, SlotRead G kb (params blob) ad log sl c →
      FixedSlotSideConds kA kV idxA k sl c

/-- **Main Fixed-Key Child Execution Discharge (`fixedChildExec_of_parent_observedG`):**
Specializes `FixedDispatchG.fixed_entry_observedGF` and `FixedShardG.fixed_parent_observedGF_closed`
(`fuel = 64`) across all 19 aggregation shapes `0..18`, returning concrete recovered child nodes
paired with `FixedAggrChildExec` and log-containment inside the parent's `ObsFnV6` trace. -/
theorem fixedChildExec_of_parent_observedG
    {s : Source F} {G : ByteOracleFn} {kA kV : Key} {idxA : ℕ} {k : Digest × Digest}
    {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {r : SourceValue F} {t : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hShapes : Refine.Aggr.FixedParent.check s = true)
    (hChecks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true)
    (hPolFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (hChFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (hShardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hValid : WireBridge.FixedChild.checkKey kb = true)
    (hTable : WireBridge.FixedChild.tableFor kb = some tbl)
    (hKlen : kb.size < 2 ^ 40)
    (hkbV : kb = setupVkV kV k)
    (hAuth : WordsCanon ad) (hOut : WordsCanon od)
    (hOb : ObsFnV6 s.world G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs log)
    (hBound : FieldArgsBounded cs callBound)
    (hSamp : SampleBoundG G 64 cs)
    (checks : FrameChecks s G kb ad od r t cs log kA kV idxA k) :
    ∃ blob shape slots children,
      Frame s G kb ad od r t cs log blob shape slots ∧
      (params blob).aggrIdx = idxA ∧
      (params blob).ixvmVkAddr = b2m16Addr kb.data.toList ∧
      (params blob).selfVkAddr = b2m16Addr (setupVkA kA k).data.toList ∧
      List.Forall₂ (SlotRead G kb (params blob) ad log) slots children ∧
      children.length = slots.length ∧ children.length ≤ 2 ∧
      ∀ c ∈ children, FixedAggrChildExec kA kV idxA k G c log := by
  obtain ⟨blob, shape, size, auth, lt, vi, ai, dv, da, m, calls, slog, sub, inf,
    vm, aggr, mem, obs, slots, len, layout, checked⟩ :=
    fixedChildSlots_of_parent_observedG hShapes hChecks hPolFree hChFree hShardFree hValid hTable
      hKlen hAuth hOut hOb hBound hSamp
  have frame : Frame s G kb ad od r t cs log blob shape slots :=
    ⟨size, auth, lt, vi, ai, dv, da, m, calls, slog, sub, inf, vm, aggr, mem, obs, len, layout, checked⟩
  obtain ⟨idx, vmPin, aggrPin, side⟩ := checks blob shape slots frame
  have trace := obsFnG_v6_traceConsistent hOb
  have build : ∀ ss : List (Bool × Digest32Words), ss ⊆ slots →
      ∃ cs, List.Forall₂ (SlotRead G kb (params blob) ad log) ss cs ∧
        cs.length = ss.length ∧ ∀ c ∈ cs, FixedAggrChildExec kA kV idxA k G c log := by
    intro ss
    induction ss with
    | nil => exact fun _ => ⟨[], .nil, rfl, fun _ h => nomatch h⟩
    | cons sl rest ih =>
      intro inc
      have member := inc (List.mem_cons_self ..)
      obtain ⟨c, read⟩ := recover_slot (sl := sl) (checked sl member)
      have exec := recover_fixedChildExec_of_childG hkbV hValid trace read (side sl member c read)
      obtain ⟨tail, reads, size, more⟩ := ih (fun _ h => inc (List.mem_cons_of_mem _ h))
      refine ⟨c :: tail, .cons read reads, by simp [size], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact exec
      · exact more x hx
  obtain ⟨children, reads, size, exec⟩ := build slots (List.Subset.refl _)
  exact ⟨blob, shape, slots, children, frame, idx, vmPin, aggrPin, reads, size, size.trans_le len, exec⟩

/-- Bridge `fixedChildExec_of_parent_observedG` directly into
`Oracle.RelativizedAggrCore.oracleGatedFixedGood` whenever `children k l n` matches the recovered
child nodes and `calls k l n c` logs the parent's `G`-consistent oracle trace `log`. -/
theorem oracleGatedFixedGood_of_parent_observedG
    {kA kV : Key} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (hParent : ∀ c ∈ children k l n, ∃ (G : ByteOracleFn) (log : OracleTrace),
      TraceConsistent G log ∧
      (∀ x y, (calls k l n c).dlookup x = some y → G x = y) ∧
      (∃ childTr : OracleTrace,
        FixedAggrChildExec kA kV idxA k G c childTr ∧
        (∀ e ∈ childTr, e ∈ log)) ∧
      CallsLogged (oracleTraceToLog log) (calls k l n c)) :
    oracleGatedFixedGood kA kV idxA children calls k l n := by
  intro c hc
  obtain ⟨G, log, hcon, hG, ⟨childTr, hcx, hsub⟩, hlogged⟩ := hParent c hc
  refine ⟨G, childTr, hcx, ?_⟩
  have hcc := traceConsistent_of_subset hsub hcon
  exact Oracle.CallsLog.callsLogged_oracleTraceToLog_of_subset_of_agrees hcc hG hsub hlogged

/-! ## Section 4: Axiom Audits -/

/-- info: 'Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG

/-- info: 'Oracle.FixedExecDischarge.oracleGatedFixedGood_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.FixedExecDischarge.oracleGatedFixedGood_of_parent_observedG

end Oracle.FixedExecDischarge
