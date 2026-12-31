import IxCCAiur.Compression.Oracle.FixedExecDischarge

/-! # From fixed-key observations to covered children

Require coverage for the ordered slots recovered from the observed
controller. An arbitrary list of at most two children, such as an empty
list for a binary join, cannot substitute for those slots. The parent
statement and the observed public arguments are tied by `BoundClaim`.
Key checks, bounds, observations and query coverage are explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace Oracle.RelativizedAggr
open Aiur (SourceValue Heap)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPureG
open CallsLogBase (oracleTraceToLog)
open Oracle.ObsFnGBridge (ObsFnV6 obsFnG_v6_traceConsistent)
open Oracle.RelativizedAggrCore (setupVkV FixedAggrChildExec oracleGatedFixedGood)
open Oracle.FixedExecDischarge (Frame SlotRead SlotLayout FixedSlotSideConds recover_slot
  recover_fixedChildExec_of_childG)
open Refine.Aggr (wordsV WordsCanon wordsV_inj)
open Refine.Aggr.B2M16 (AllowedParams64 b2m16Addr RepAddr64)
open RefineG.FixedDispatch (ChildG)
open Oracle.ObsFnGBridge (V6Entry)
open Refine.Aggr.FixedAllowed (params)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Cryptix.CertiFRI.Oracle (Log)
open Cryptix.CertiFRI.P3 (Digest)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.Aggr.Recursion (ByteNode CallsLogged)

/-- The actual controller invocation supplies the layout witness. -/
theorem ordered_slot_count {s : Source F} {G : ByteOracleFn} {kb : ByteArray}
    {ad od : Digest32Words} {r : SourceValue F} {t : Heap F}
    {cs : List (Call F)} {log : List Oracle.ObsFnGBridge.V6Entry}
    {blob : List UInt8} {shape : Nat} {slots : List (Bool × Digest32Words)} {nodes : List ByteNode}
    (frame : Frame s G kb ad od r t cs log blob shape slots)
    (reads : List.Forall₂ (SlotRead G kb (params blob) ad log) slots nodes) :
    nodes.length ≤ 2 ∧
    (shape = 0 ∨ shape = 1 ∨ shape = 12 → nodes.length = 1) ∧
    (2 ≤ shape → shape ≤ 9 → nodes.length = 2) ∧
    (nodes = [] → shape = 10 ∨ shape = 17) := by
  obtain ⟨_, _, lt, _, _, _, _, _, calls, slog, _, _, _, _, _, _, len, layout, _⟩ := frame
  have nl : nodes.length = slots.length := reads.length_eq.symm
  have count : nodes.length = (slots.map Prod.fst).length := by simpa using nl
  refine ⟨nl.trans_le len, ?_, ?_, ?_⟩
  · rintro (rfl | rfl | rfl) <;> rw [count] <;> simp only [SlotLayout] at layout <;> rw [layout] <;> rfl
  · intro lo hi
    rw [count]
    interval_cases shape <;> simp only [SlotLayout] at layout <;> rw [layout] <;> rfl
  · intro empty
    rw [empty, List.length_nil] at count
    interval_cases shape <;> simp only [SlotLayout] at layout <;>
      first | exact Or.inl rfl | exact Or.inr rfl | (rw [layout] at count; contradiction)

/-- A selected occurrence has its own subtrace and its own canonical
result. Two spots with the same role need not have the same result. -/
structure ChildSite where
  slot : Bool × Digest32Words
  calls : List (Call F)
  log : List V6Entry

/-- Execution data supplied by the child-selection step. No verifier
success, setup identity or acceptance conclusion is assumed here. -/
def ChildSite.observed (site : ChildSite) (s : Source F) (G : ByteOracleFn)
    (ap : AllowedParams64) (ad : Digest32Words) : Prop :=
  WordsCanon site.slot.2 ∧
  ∃ key dv da h t,
    RepAddr64 h ap.ixvmVkAddr dv ∧ RepAddr64 h ap.selfVkAddr da ∧
    ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [Refine.Aggr.FixedParent.tag site.slot.1, key, dv, da,
        Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, wordsV ad]
      h (wordsV site.slot.2) t site.calls site.log

/-- The selector supplies the ordered, disjoint occurrences. Check the
size and setup on reads at that occurrence. Coverage need only hold there,
not for an arbitrary repetition of another child of the same role. -/
def SiteSelection (s : Source F) (G : ByteOracleFn) (kb : ByteArray) (ap : AllowedParams64)
    (ad : Digest32Words) (cs : List (Call F)) (log : List V6Entry)
    (kA kV : Key) (idxA : ℕ) (k : Digest × Digest)
    (roles : List Bool) (wanted : List ByteNode) : Prop :=
  ap.aggrIdx = idxA ∧ ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧
  ap.selfVkAddr = b2m16Addr (Oracle.RelativizedAggrCore.setupVkA kA k).data.toList ∧
  ∃ sites : List ChildSite,
    (sites.map ChildSite.slot).map Prod.fst = roles ∧
    (sites.flatMap ChildSite.calls).Sublist cs ∧
    (sites.flatMap ChildSite.log).Sublist log ∧
    (∀ site ∈ sites, site.observed s G ap ad ∧ site.calls ⊆ cs ∧ site.log <:+: log ∧
      ∀ c, SlotRead G kb ap ad site.log site.slot c →
        FixedSlotSideConds kA kV idxA k site.slot c) ∧
    (∀ recovered, List.Forall₂
      (fun site => SlotRead G kb ap ad site.log site.slot) sites recovered → wanted ⊆ recovered)

/-- An observed public parent together with a selector for its actual
child occurrences. The selector and call coverage still need witnesses
on the production path. -/
def FixedParentObservedG (kA kV : Key) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  ∃ (s : Aiur.Generic.Source F) (G : ByteOracleFn) (kb : ByteArray) (tbl : FlatIxvmTables)
    (ad od : Digest32Words) (r : SourceValue F) (t : Heap F)
    (cs : List (Call F)) (log : List Oracle.ObsFnGBridge.V6Entry),
    Refine.Aggr.FixedParent.check s = true ∧
    Refine.Aggr.FixedVerifier.programChecks s kb tbl = true ∧
    Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedDispatch.fixedPolicyFns = true ∧
    Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedChallengeFns = true ∧
    Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedShardFns = true ∧
    WireBridge.FixedChild.checkKey kb = true ∧
    WireBridge.FixedChild.tableFor kb = some tbl ∧
    kb.size < 2 ^ 40 ∧
    kb = setupVkV kV k ∧
    BoundClaim idxA n ad od ∧
    Refine.Aggr.WordsCanon ad ∧ Refine.Aggr.WordsCanon od ∧
    ObsFnV6 s.world G "MultiStark::ix_aggr"
      [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] r t cs log ∧
    Refine.FieldArgsBounded cs Refine.callBound ∧
    RefineG.Transcript.SampleBoundG G 64 cs ∧
    (∀ blob shape slots,
      Frame s G kb ad od r t cs log blob shape slots →
      SiteSelection s G kb (params blob) ad cs log kA kV idxA k
        (slots.map Prod.fst) (children k l n)) ∧
    (∀ c ∈ children k l n,
      (∀ x y, (calls k l n c).dlookup x = some y → G x = y) ∧
      CallsLogged (oracleTraceToLog log) (calls k l n c))

/-- The recovered list covers the required children and respects the actual
controller's arity. The bound statement is about this parent node. -/
theorem FixedParentObservedG.covered {kA kV : Key} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (h : FixedParentObservedG kA kV idxA children calls k l n) :
    ∃ (s : Source F), ∃ G kb ad od r t cs log blob shape slots recovered,
      BoundClaim idxA n ad od ∧
      ObsFnV6 s.world G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs log ∧
      Frame s G kb ad od r t cs log blob shape slots ∧
      List.Forall₂ (SlotRead G kb (params blob) ad log) slots recovered ∧
      (∃ sites : List ChildSite,
        sites.map ChildSite.slot = slots ∧
        (sites.flatMap ChildSite.calls).Sublist cs ∧
        (sites.flatMap ChildSite.log).Sublist log ∧
        (∀ site ∈ sites, site.observed s G (params blob) ad) ∧
        List.Forall₂ (fun site => SlotRead G kb (params blob) ad site.log site.slot)
          sites recovered) ∧
      (params blob).aggrIdx = idxA ∧
      (params blob).ixvmVkAddr = b2m16Addr kb.data.toList ∧
      (params blob).selfVkAddr = b2m16Addr (Oracle.RelativizedAggrCore.setupVkA kA k).data.toList ∧
      children k l n ⊆ recovered ∧
      (∀ c ∈ recovered, FixedAggrChildExec kA kV idxA k G c log) ∧
      (∀ c ∈ children k l n,
        (∀ x y, (calls k l n c).dlookup x = some y → G x = y) ∧
        CallsLogged (oracleTraceToLog log) (calls k l n c)) := by
  obtain ⟨s, G, kb, tbl, ad, od, r, t, cs, log,
    hShapes, hChecks, hPolFree, hChFree, hShardFree, hValid, hTable, hKlen, hkbV, parent,
    hAuth, hOut, hOb, hBound, hSamp, selectSites, hLog⟩ := h
  obtain ⟨blob, shape, size, auth, lt, vi, ai, dv, da, m, calls₀, slog, sub, inf,
    vm, aggr, mem, obs, slots, len, layout, checked⟩ :=
    Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG
      hShapes hChecks hPolFree hChFree hShardFree hValid hTable hKlen hAuth hOut hOb hBound hSamp
  have frame : Frame s G kb ad od r t cs log blob shape slots :=
    ⟨size, auth, lt, vi, ai, dv, da, m, calls₀, slog, sub, inf, vm, aggr, mem, obs, len, layout, checked⟩
  obtain ⟨idx, vk, ak, sites, roles, order, logOrder, atSite, coverage⟩ := selectSites blob shape slots frame
  have derive : ∀ site ∈ sites,
      ChildG G kb (params blob) ad site.slot.1 site.slot.2 site.log := by
    intro site hs
    obtain ⟨⟨canon, key, v, a, u, w, hv, ha, run⟩, subset, _, _⟩ := atSite site hs
    obtain ⟨d, eq, cd, child⟩ := RefineG.FixedShard.fixed_parent_observedGF_closed
      (ap := params blob) hChecks hPolFree hChFree hShardFree hValid hTable hKlen hv ha vi ai hAuth
      (Nat.le_refl 64) site.slot.1 run (hBound.mono subset) (hSamp.mono fun c hc => subset hc)
    rwa [wordsV_inj canon cd eq]
  have matched : Frame s G kb ad od r t cs log blob shape (sites.map ChildSite.slot) := by
    have same : (sites.map ChildSite.slot).length = slots.length := by
      simpa using congrArg List.length roles
    refine ⟨size, auth, lt, vi, ai, dv, da, m, calls₀, slog, sub, inf, vm, aggr, mem, obs,
      same.trans_le len, roles.symm ▸ layout, ?_⟩
    intro sl member
    obtain ⟨site, hs, rfl⟩ := List.mem_map.mp member
    exact (derive site hs).mono_log (atSite site hs).2.2.1
  have build : ∀ parts : List ChildSite, parts ⊆ sites →
      ∃ nodes, List.Forall₂ (fun site => SlotRead G kb (params blob) ad site.log site.slot)
          parts nodes ∧
        List.Forall₂ (SlotRead G kb (params blob) ad log) (parts.map ChildSite.slot) nodes ∧
        ∀ c ∈ nodes, FixedAggrChildExec kA kV idxA k G c log := by
    intro parts
    induction parts with
    | nil => exact fun _ => ⟨[], .nil, .nil, fun _ h => nomatch h⟩
    | cons site rest ih =>
      intro included
      have hs := included (List.mem_cons_self ..)
      obtain ⟨_, _, part, side⟩ := atSite site hs
      obtain ⟨c, read⟩ := recover_slot (sl := site.slot) (derive site hs)
      have whole := read.mono_log part
      have exec := recover_fixedChildExec_of_childG hkbV hValid (obsFnG_v6_traceConsistent hOb)
        whole (side c read)
      obtain ⟨tail, localReads, allReads, more⟩ := ih (fun _ hx => included (List.mem_cons_of_mem _ hx))
      refine ⟨c :: tail, .cons read localReads, .cons whole allReads, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact exec
      · exact more x hx
  obtain ⟨nodes, localReads, allReads, exec⟩ := build sites (List.Subset.refl _)
  exact ⟨s, G, kb, ad, od, r, t, cs, log, blob, shape, _, nodes, parent, hOb, matched,
    allReads, ⟨sites, rfl, order, logOrder, fun x hx => (atSite x hx).1, localReads⟩,
    idx, vk, ak, coverage nodes localReads, exec, hLog⟩

/-- Transfer query coverage for exactly the children justified above. -/
theorem oracleGatedFixedGood_of_fixedParentObservedG {kA kV : Key} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (h : FixedParentObservedG kA kV idxA children calls k l n) :
    oracleGatedFixedGood kA kV idxA children calls k l n := by
  obtain ⟨_, G, _, _, _, _, _, _, log, _, _, _, _, _, entry, _, _, _, _, _, _, sub, exec, hLog⟩ :=
    h.covered
  exact Oracle.FixedExecDischarge.oracleGatedFixedGood_of_parent_observedG (fun c hc =>
    let ⟨hG, hlogged⟩ := hLog c hc
    ⟨G, log, obsFnG_v6_traceConsistent entry, hG, ⟨log, exec c (sub hc), fun _ mem => mem⟩, hlogged⟩)

/-- info: 'Oracle.RelativizedAggr.ordered_slot_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered_slot_count

/-- info: 'Oracle.RelativizedAggr.FixedParentObservedG.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FixedParentObservedG.covered

/-- info: 'Oracle.RelativizedAggr.oracleGatedFixedGood_of_fixedParentObservedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleGatedFixedGood_of_fixedParentObservedG

end Oracle.RelativizedAggr
