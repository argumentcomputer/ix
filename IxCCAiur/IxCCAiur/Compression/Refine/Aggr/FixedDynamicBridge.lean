import IxCCAiur.Compression.Refine.Aggr.FixedTraversal

/-! # Shape-17 dynamic-link isolation and Shape 2–9 64-byte pair-context extraction

Provides two focused bridges built directly on `FixedShapes`, `FixedBinding`,
`FixedPair`, `FixedChildBridge`, and `FixedTraversal`:

1. **Shape-17 external verifier & bridge isolation** (`dynamicLink_isolate`,
   `dynamicLink_isolate_of_policy`, `dynamicLink_someBridge_upgrade`,
   `linked_of_noBridge_for_any_keys`, `externalLink_does_not_establish_statement`):
   Connects `FixedParent.Linked` (Shape 17) to its exact external verifier call,
   parsed dynamic-link statement, and optional bridge slot (`NoBridge` vs
   `SomeBridge`).

2. **64-byte `B2M16` pair-context & merged-shape facts** (`assertSameContextBase64_iff`,
   `pairResult_extract_gates`, `whole_pair_extract_gates`,
   `pairContextBase_does_not_determine_body`):
   Connects `FixedParent.PairResult` (Shapes 2–5 flat pairs and Shapes 6–9
   structural pairs) to exact `LeafChildGates` / `RecursiveChildGates` (up to
   `B2M16` key collision on recursive slots) on BOTH child slots together with
   pairwise `(spec, binding, validator)` context-base agreement across left,
   right, and output claims, and exhibits valid 64-byte `CheckEnv` claim bytes
   satisfying `PairContextBaseAgreed` whose `axioms`, `root`, and `assumptions`
   all differ. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedDynamicBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.Aggr.Recursion (ByteNode)
open StarkWire CompressWrapPure AggregatePure WireBridge
open FixedAllowed (params)
open FixedPair (context)
open Refine.Aggr.B2M16 (Addr64 AllowedParams64 CheckEnvCtx64 b2m16Addr b2m16KeyDigest
  assertSameContextBase64)
open Refine.Range (Collision64)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal

/-! ## Unified single-slot gate upgrade -/

def SlotGateOutcome (kb vkA : ByteArray) (kA kV : Key) (idxA idxV : Nat)
    (ap : AllowedParams64) (ad : Digest32Words) (recursive : Bool) (cd : Digest32Words) : Prop :=
  if recursive then
    ∃ node : ByteNode,
      b2m16Addr node.1.data.toList = b2m16Addr vkA.data.toList ∧
      BoundClaim idxA node ad cd ∧
      (Collision64 [ofBytes node.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA ad cd node)
  else
    ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧
    ∃ node : ByteNode, LeafChildGates kA kV idxV kb cd node

theorem slotGateOutcome_of_child
    {kb vkA : ByteArray} {ap : AllowedParams64} {ad cd : Digest32Words}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {recursive : Bool}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkAddr = b2m16Addr vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hchild : FixedParent.Child kb ap ad recursive cd) :
    SlotGateOutcome kb vkA kA kV idxA idxV ap ad recursive cd := by
  cases recursive with
  | false => exact of_leaf pins hdecV hrV hidxV hchild
  | true => exact of_recursive pins hdecA hrA hpinA hidxA hkSize hchkA hchild

theorem slotGateOutcome_of_policy
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {cd : Digest32Words} {recursive : Bool}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchild : FixedParent.Child kb (params blob) (b2m16KeyDigest blob) recursive cd) :
    SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (b2m16KeyDigest blob) recursive cd :=
  slotGateOutcome_of_child P.pins P.decA P.decV P.rootA_eq P.rootV_eq
    P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hchild

/-! ## Section 1: Shape-17 external verifier & bridge isolation -/

def ExternalLinkEvidence (s : Source F) (od : Digest32Words) (cs : List (Call F))
    (opt : SourceValue F) : Prop :=
  ∃ (o : List UInt8) (sys claim : SourceValue F) (m n : Heap F) (external : List (Call F)),
    od = b2m16KeyDigest o ∧
    ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m claim n external ∧
    external ⊆ cs ∧
    ∃ (u v : Heap F) (b vk entry ins outs : SourceValue F) (calls : List (Call F)),
      MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
      ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
        (.tuple [vk, entry, ins, outs, opt]) v calls ∧
      calls ⊆ cs

theorem externalCall_of_evidence {s : Source F} {od : Digest32Words}
    {cs : List (Call F)} {opt : SourceValue F}
    (hev : ExternalLinkEvidence s od cs opt) :
    ExternalCall s od := by
  obtain ⟨o, sys, claim, m, n, ext, ho, hver, -, u, v, b, vk, entry, ins, outs, calls,
    hstr, hparse, -⟩ := hev
  exact ⟨o, sys, claim, m, n, ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, calls,
    hstr, hparse⟩

abbrev noBridgeVal : SourceValue F :=
  .construct "Aggregation::AggrOptBridge" "NoBridge" []

def IsSomeBridge (opt : SourceValue F) : Prop :=
  ∃ spec binding target codec cert : SourceValue F,
    opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
      [spec, binding, target, codec, cert]

theorem not_isSomeBridge_of_noBridge {opt : SourceValue F}
    (hno : opt = noBridgeVal) : ¬ IsSomeBridge opt := by
  rintro ⟨spec, binding, target, codec, cert, hsome⟩
  have heq := hno.symm.trans hsome
  simp [noBridgeVal] at heq

theorem dynamicLink_isolate
    {s : Source F} {kb vkA : ByteArray} {ap : AllowedParams64} {ad od : Digest32Words}
    {cs : List (Call F)} {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkAddr = b2m16Addr vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hlink : FixedParent.Linked s kb ap ad od cs) :
    ∃ opt : SourceValue F,
      ExternalLinkEvidence s od cs opt ∧
      ExternalCall s od ∧
      (opt = noBridgeVal ∨
        (IsSomeBridge opt ∧
          ∃ (kind : Bool) (bytes : List UInt8),
            SlotGateOutcome kb vkA kA kV idxA idxV ap ad kind (b2m16KeyDigest bytes))) := by
  obtain ⟨o, sys, claim, m, n, ext, ho, hver, hextSub, u, v, b, vk, entry, ins, outs, opt,
    calls, hstr, hparse, hcallsSub, hbridge⟩ := hlink
  have hev : ExternalLinkEvidence s od cs opt :=
    ⟨o, sys, claim, m, n, ext, ho, hver, hextSub, u, v, b, vk, entry, ins, outs, calls,
      hstr, hparse, hcallsSub⟩
  refine ⟨opt, hev, externalCall_of_evidence hev, ?_⟩
  rcases hbridge with hno | ⟨hsome, kind, bytes, hchild⟩
  · exact .inl hno
  · exact .inr ⟨hsome, kind, bytes,
      slotGateOutcome_of_child pins hdecA hdecV hrA hrV hpinA hidxA hidxV hkSize hchkA hchild⟩

theorem dynamicLink_isolate_of_policy
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words} {cs : List (Call F)}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hbind : FixedParent.BindingResult s kb (params blob) (b2m16KeyDigest blob) od cs 17) :
    ∃ opt : SourceValue F,
      ExternalLinkEvidence s od cs opt ∧
      ExternalCall s od ∧
      (opt = noBridgeVal ∨
        (IsSomeBridge opt ∧
          ∃ (kind : Bool) (bytes : List UInt8),
            SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (b2m16KeyDigest blob)
              kind (b2m16KeyDigest bytes))) :=
  dynamicLink_isolate P.pins P.decA P.decV P.rootA_eq P.rootV_eq
    P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hbind

theorem dynamicLink_someBridge_upgrade
    {s : Source F} {kb vkA : ByteArray} {ap : AllowedParams64} {ad od : Digest32Words}
    {cs : List (Call F)} {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkAddr = b2m16Addr vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hlink : FixedParent.Linked s kb ap ad od cs)
    (hnotNo : ∀ opt, ExternalLinkEvidence s od cs opt → opt ≠ noBridgeVal) :
    ExternalCall s od ∧
    ∃ (bytes : List UInt8) (node : ByteNode),
      Collision64 [ofBytes node.1.data.toList, ofBytes vkA.data.toList] ∨
      LeafChildGates kA kV idxV kb (b2m16KeyDigest bytes) node ∨
      RecursiveChildGates kA kV idxA vkA ad (b2m16KeyDigest bytes) node := by
  obtain ⟨opt, hev, hext, hbr⟩ :=
    dynamicLink_isolate pins hdecA hdecV hrA hrV hpinA hidxA hidxV hkSize hchkA hlink
  refine ⟨hext, ?_⟩
  rcases hbr with hno | ⟨-, kind, bytes, hslot⟩
  · exact (hnotNo opt hev hno).elim
  · cases kind with
    | false =>
      obtain ⟨-, node, hleaf⟩ := hslot
      exact ⟨bytes, node, .inr (.inl hleaf)⟩
    | true =>
      obtain ⟨node, -, -, hcol | hrec⟩ := hslot
      · exact ⟨bytes, node, .inl hcol⟩
      · exact ⟨bytes, node, .inr (.inr hrec)⟩

theorem linked_of_noBridge_for_any_keys
    {s : Source F} {od : Digest32Words} {cs : List (Call F)}
    (hev : ExternalLinkEvidence s od cs noBridgeVal)
    (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words) :
    FixedParent.Linked s kb ap ad od cs := by
  obtain ⟨o, sys, claim, m, n, ext, ho, hver, hextSub, u, v, b, vk, entry, ins, outs, calls,
    hstr, hparse, hcallsSub⟩ := hev
  exact ⟨o, sys, claim, m, n, ext, ho, hver, hextSub, u, v, b, vk, entry, ins, outs,
    noBridgeVal, calls, hstr, hparse, hcallsSub, .inl rfl⟩

/-- A non-canonical `Digest32Words` (`w0 = 2^64`) cannot match any `BoundClaim` (`digest32OfDigest8`). -/
private def unmatchableDigest : Digest32Words :=
  ⟨2 ^ 64, 0, 0, 0, 0, 0, 0, 0⟩

/-- A 64-byte address differing from `b2m16Addr []` at byte 0. -/
private def notEmptyAddr64 : Addr64 :=
  Vector.ofFn fun i : Fin 64 =>
    if i.val = 0 then (b2m16Addr [])[0] ^^^ 1 else (b2m16Addr [])[i.val]

private def unmatchableParams : AllowedParams64 :=
  { ixvmVkAddr := notEmptyAddr64
    selfVkAddr := notEmptyAddr64
    verifyIdx := 0
    aggrIdx := 0 }

private theorem notEmptyAddr64_ne : notEmptyAddr64 ≠ b2m16Addr ByteArray.empty.data.toList := by
  intro h
  have h0 : notEmptyAddr64[0] = (b2m16Addr ByteArray.empty.data.toList)[0] :=
    congrArg (fun v : Addr64 => v[0]) h
  have hxor : ∀ b : UInt8, b ^^^ (1 : UInt8) ≠ b := by decide
  exact hxor (b2m16Addr [])[0] h0

/-- **Explicit boundary: recovering the external verifier call does not
establish any external statement or any child gate.** -/
theorem externalLink_does_not_establish_statement
    {s : Source F} {od : Digest32Words} {cs : List (Call F)}
    (hev : ExternalLinkEvidence s od cs noBridgeVal)
    {ExtStmt : Digest32Words → Prop} (hfalse : ¬ ExtStmt od) :
    ∃ (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words),
      FixedParent.Linked s kb ap ad od cs ∧
      ExternalCall s od ∧
      ¬ ExtStmt od ∧
      ∀ (kind : Bool) (d : Digest32Words), ¬ FixedParent.Child kb ap ad kind d := by
  refine ⟨ByteArray.empty, unmatchableParams, unmatchableDigest,
    linked_of_noBridge_for_any_keys hev ByteArray.empty unmatchableParams unmatchableDigest,
    externalCall_of_evidence hev, hfalse, ?_⟩
  intro kind d hch
  cases kind with
  | false =>
    exact notEmptyAddr64_ne hch.1
  | true =>
    obtain ⟨_, _, _, _, _, ⟨a, _, _, had, _⟩, _⟩ := hch
    have hlt : (a 0).val < 2 ^ 64 := lt_trans (ZMod.val_lt (a 0)) (by decide)
    have h0 : (a 0).val = 2 ^ 64 := congrArg Digest32Words.w0 had
    omega

/-! ## Section 2: 64-byte pair-context & merged-shape facts (Shapes 2–9) -/

theorem assertSameContextBase64_iff (a b : CheckEnvCtx64) :
    assertSameContextBase64 a b = 1 ↔
      a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator := by
  unfold assertSameContextBase64
  split <;> simp_all

theorem assertSameContextBase64_symm {a b : CheckEnvCtx64}
    (h : assertSameContextBase64 a b = 1) :
    assertSameContextBase64 b a = 1 := by
  rw [assertSameContextBase64_iff] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem assertSameContextBase64_trans {a b c : CheckEnvCtx64}
    (hab : assertSameContextBase64 a b = 1)
    (hbc : assertSameContextBase64 b c = 1) :
    assertSameContextBase64 a c = 1 := by
  rw [assertSameContextBase64_iff] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩

def PairContextBaseAgreed (l r o : List UInt8) : Prop :=
  (context l).ok = 1 ∧ (context r).ok = 1 ∧ (context o).ok = 1 ∧
  assertSameContextBase64 (context l).ctx (context r).ctx = 1 ∧
  assertSameContextBase64 (context l).ctx (context o).ctx = 1 ∧
  assertSameContextBase64 (context r).ctx (context o).ctx = 1 ∧
  (context l).ctx.spec = (context r).ctx.spec ∧
  (context l).ctx.spec = (context o).ctx.spec ∧
  (context l).ctx.binding = (context r).ctx.binding ∧
  (context l).ctx.binding = (context o).ctx.binding ∧
  (context l).ctx.validator = (context r).ctx.validator ∧
  (context l).ctx.validator = (context o).ctx.validator

def pairKinds : Nat → Bool × Bool
  | 2 | 6 => (false, false)
  | 3 | 7 => (false, true)
  | 4 | 8 => (true, false)
  | 5 | 9 => (true, true)
  | _ => (false, false)

theorem pairResult_extract_gates
    {kb vkA : ByteArray} {ap : AllowedParams64} {ad od : Digest32Words}
    {left right : Bool} {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkAddr = b2m16Addr vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hpair : FixedParent.PairResult kb ap ad od left right) :
    ∃ l r o : List UInt8,
      od = b2m16KeyDigest o ∧
      SlotGateOutcome kb vkA kA kV idxA idxV ap ad left (b2m16KeyDigest l) ∧
      SlotGateOutcome kb vkA kA kV idxA idxV ap ad right (b2m16KeyDigest r) ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, hL, hR, hokL, hokR, hokO, hLR, hLO⟩ := hpair
  have hRO : assertSameContextBase64 (context r).ctx (context o).ctx = 1 :=
    assertSameContextBase64_trans (assertSameContextBase64_symm hLR) hLO
  obtain ⟨hsLR, hbLR, hvLR⟩ := (assertSameContextBase64_iff _ _).mp hLR
  obtain ⟨hsLO, hbLO, hvLO⟩ := (assertSameContextBase64_iff _ _).mp hLO
  exact ⟨l, r, o, hod,
    slotGateOutcome_of_child pins hdecA hdecV hrA hrV hpinA hidxA hidxV hkSize hchkA hL,
    slotGateOutcome_of_child pins hdecA hdecV hrA hrV hpinA hidxA hidxV hkSize hchkA hR,
    hokL, hokR, hokO, hLR, hLO, hRO, hsLR, hsLO, hbLR, hbLO, hvLR, hvLO⟩

theorem whole_pair_extract_gates
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words} {shape : Nat}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hlo : 2 ≤ shape) (hhi : shape ≤ 9)
    (hwhole : FixedParent.Whole kb (params blob) (b2m16KeyDigest blob) od shape) :
    ∃ l r o : List UInt8,
      od = b2m16KeyDigest o ∧
      SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (b2m16KeyDigest blob)
        (pairKinds shape).1 (b2m16KeyDigest l) ∧
      SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (b2m16KeyDigest blob)
        (pairKinds shape).2 (b2m16KeyDigest r) ∧
      PairContextBaseAgreed l r o := by
  have extractPair : ∀ {lb rb : Bool},
      FixedParent.PairResult kb (params blob) (b2m16KeyDigest blob) od lb rb →
      ∃ l r o : List UInt8,
        od = b2m16KeyDigest o ∧
        SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (b2m16KeyDigest blob) lb (b2m16KeyDigest l) ∧
        SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (b2m16KeyDigest blob) rb (b2m16KeyDigest r) ∧
        PairContextBaseAgreed l r o :=
    fun hp => pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hp
  interval_cases shape <;> exact extractPair hwhole

theorem pairResult_leaf_leaf
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (b2m16KeyDigest blob) od false false) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = b2m16KeyDigest o ∧
      LeafChildGates kA kV idxV kb (b2m16KeyDigest l) nL ∧
      LeafChildGates kA kV idxV kb (b2m16KeyDigest r) nR ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨-, nL, hgL⟩, ⟨-, nR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hgL, hgR, hctx⟩

theorem pairResult_leaf_rec
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (b2m16KeyDigest blob) od false true) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = b2m16KeyDigest o ∧
      LeafChildGates kA kV idxV kb (b2m16KeyDigest l) nL ∧
      BoundClaim idxA nR (b2m16KeyDigest blob) (b2m16KeyDigest r) ∧
      (Collision64 [ofBytes nR.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) (b2m16KeyDigest r) nR) ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨-, nL, hgL⟩, ⟨nR, -, hclR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hgL, hclR, hgR, hctx⟩

theorem pairResult_rec_leaf
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (b2m16KeyDigest blob) od true false) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = b2m16KeyDigest o ∧
      BoundClaim idxA nL (b2m16KeyDigest blob) (b2m16KeyDigest l) ∧
      (Collision64 [ofBytes nL.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) (b2m16KeyDigest l) nL) ∧
      LeafChildGates kA kV idxV kb (b2m16KeyDigest r) nR ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨nL, -, hclL, hgL⟩, ⟨-, nR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hclL, hgL, hgR, hctx⟩

theorem pairResult_rec_rec
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (b2m16KeyDigest blob) od true true) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = b2m16KeyDigest o ∧
      BoundClaim idxA nL (b2m16KeyDigest blob) (b2m16KeyDigest l) ∧
      (Collision64 [ofBytes nL.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) (b2m16KeyDigest l) nL) ∧
      BoundClaim idxA nR (b2m16KeyDigest blob) (b2m16KeyDigest r) ∧
      (Collision64 [ofBytes nR.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) (b2m16KeyDigest r) nR) ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨nL, -, hclL, hgL⟩, ⟨nR, -, hclR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hclL, hgL, hclR, hgR, hctx⟩

/-! ### Isolation: 64-byte context-base agreement vs full claim-body decoding -/

private def repByte (n : Nat) (b : UInt8) : List UInt8 :=
  List.replicate n b

/-- Construct a well-formed 64-byte `CheckEnv` claim byte sequence:
tag `229`, format `4`, validator `3`, 64-byte `spec` (all `0`), 64-byte
`binding` (all `0`), optional `axioms` (0 = none, 1 + 64 bytes = some),
64-byte `root`, optional `assumptions` (0 = none, 1 + 64 bytes = some). -/
private def mkCheckEnvBytes64 (axSome : Bool) (axByte rootByte : UInt8)
    (asmSome : Bool) (asmByte : UInt8) : List UInt8 :=
  [229, 4, 3] ++
  repByte 64 0 ++
  repByte 64 0 ++
  (if axSome then (1 : UInt8) :: repByte 64 axByte else [0]) ++
  repByte 64 rootByte ++
  (if asmSome then (1 : UInt8) :: repByte 64 asmByte else [0])

/-- **Deterministic context-base agreement does not determine claim bodies.** -/
theorem pairContextBase_does_not_determine_body :
    ∃ l r o : List UInt8,
      PairContextBaseAgreed l r o ∧
      (context l).ctx.axioms ≠ (context o).ctx.axioms ∧
      (context l).root ≠ (context o).root ∧
      (context l).assumptions ≠ (context o).assumptions := by
  let l := mkCheckEnvBytes64 false 0 1 false 0
  let r := mkCheckEnvBytes64 false 0 2 false 0
  let o := mkCheckEnvBytes64 true 7 3 true 9
  refine ⟨l, r, o, ?_, ?_, ?_, ?_⟩
  · have hokL : (context l).ok = 1 := by decide
    have hokR : (context r).ok = 1 := by decide
    have hokO : (context o).ok = 1 := by decide
    have hLR : assertSameContextBase64 (context l).ctx (context r).ctx = 1 := by decide
    have hLO : assertSameContextBase64 (context l).ctx (context o).ctx = 1 := by decide
    have hRO : assertSameContextBase64 (context r).ctx (context o).ctx = 1 := by decide
    obtain ⟨hsLR, hbLR, hvLR⟩ := (assertSameContextBase64_iff _ _).mp hLR
    obtain ⟨hsLO, hbLO, hvLO⟩ := (assertSameContextBase64_iff _ _).mp hLO
    exact ⟨hokL, hokR, hokO, hLR, hLO, hRO, hsLR, hsLO, hbLR, hbLO, hvLR, hvLO⟩
  · decide
  · decide
  · decide

/-! ## Axiom audit -/

/-- info: 'Refine.Aggr.FixedDynamicBridge.slotGateOutcome_of_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slotGateOutcome_of_child

/-- info: 'Refine.Aggr.FixedDynamicBridge.slotGateOutcome_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slotGateOutcome_of_policy

/-- info: 'Refine.Aggr.FixedDynamicBridge.externalCall_of_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms externalCall_of_evidence

/-- info: 'Refine.Aggr.FixedDynamicBridge.not_isSomeBridge_of_noBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isSomeBridge_of_noBridge

/-- info: 'Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dynamicLink_isolate

/-- info: 'Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dynamicLink_isolate_of_policy

/-- info: 'Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dynamicLink_someBridge_upgrade

/-- info: 'Refine.Aggr.FixedDynamicBridge.linked_of_noBridge_for_any_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linked_of_noBridge_for_any_keys

/-- info: 'Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms externalLink_does_not_establish_statement

/-- info: 'Refine.Aggr.FixedDynamicBridge.assertSameContextBase64_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assertSameContextBase64_iff

/-- info: 'Refine.Aggr.FixedDynamicBridge.assertSameContextBase64_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assertSameContextBase64_symm

/-- info: 'Refine.Aggr.FixedDynamicBridge.assertSameContextBase64_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assertSameContextBase64_trans

/-- info: 'Refine.Aggr.FixedDynamicBridge.pairResult_extract_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairResult_extract_gates

/-- info: 'Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whole_pair_extract_gates

/-- info: 'Refine.Aggr.FixedDynamicBridge.pairResult_leaf_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairResult_leaf_leaf

/-- info: 'Refine.Aggr.FixedDynamicBridge.pairResult_leaf_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairResult_leaf_rec

/-- info: 'Refine.Aggr.FixedDynamicBridge.pairResult_rec_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairResult_rec_leaf

/-- info: 'Refine.Aggr.FixedDynamicBridge.pairResult_rec_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairResult_rec_rec

/-- info: 'Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairContextBase_does_not_determine_body

end Refine.Aggr.FixedDynamicBridge
