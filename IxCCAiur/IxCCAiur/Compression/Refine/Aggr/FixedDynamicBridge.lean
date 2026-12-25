import IxCCAiur.Compression.Refine.Aggr.FixedTraversal

/-! # Shape-17 dynamic-link isolation and Shape 2–9 pair-context extraction

Provides two focused bridges built directly on `FixedShapes`, `FixedBinding`,
`FixedPair`, `FixedChildBridge`, and `FixedTraversal`:

1. **Shape-17 external verifier & bridge isolation** (`dynamicLink_isolate`,
   `dynamicLink_isolate_of_policy`, `dynamicLink_someBridge_upgrade`,
   `linked_noBridge_key_independent`, `externalLink_does_not_establish_statement`):
   Connects `FixedParent.Linked` (Shape 17) to its exact external verifier call
   (`ObsFn s.world "Aggregation::aggr_verify_child"`), parsed dynamic-link
   statement (`ObsFn s.world "Aggregation::aggr_parse_dynamic_link"`), and
   optional bridge slot (`NoBridge` vs `SomeBridge`), upgrading `SomeBridge`
   via `FixedChildBridge.of_leaf` / `of_recursive` to either a BLAKE3 key
   collision, `LeafChildGates`, or `RecursiveChildGates`. Formally isolates
   that recovering the external verifier call (`NoBridge`) places zero
   constraints on `FixedParent.Child`, on the pinned keys `(kb, ap, ad)`, or on
   any external semantic statement predicate `ExtStmt`.

2. **Pair-context & merged-shape facts** (`aggrAssertSameContextBase_iff`,
   `pairResult_extract_gates`, `whole_pair_extract_gates`,
   `pairContextBase_does_not_determine_body`):
   Connects `FixedParent.PairResult` (Shapes 2–5 flat pairs and Shapes 6–9
   structural pairs) to exact `LeafChildGates` / `RecursiveChildGates` (up to
   BLAKE3 key collision on recursive slots) on BOTH child slots together with
   pairwise `(spec, binding, validator)` context-base agreement across left,
   right, and output claims, and formally exhibits valid `CheckEnv` claim bytes
   satisfying `PairContextBaseAgreed` whose `axioms`, `root`, and `assumptions`
   all differ — isolating what follows deterministically from context-base
   extraction vs what requires full claim-body decoding.
-/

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
open Refine.Range (Collision)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal

/-! ## Unified single-slot gate upgrade -/

/-- Deterministic gate conclusion for a single child slot recovered from a
fixed parent: an IxVM leaf upgrades to `LeafChildGates`, while a recursive
child upgrades to `BoundClaim` plus either an explicit BLAKE3 key collision
with `vkA` or `RecursiveChildGates`. -/
def SlotGateOutcome (kb vkA : ByteArray) (kA kV : Key) (idxA idxV : Nat)
    (ap : AllowedParams) (ad : Digest32Words) (recursive : Bool) (cd : Digest32Words) : Prop :=
  if recursive then
    ∃ node : ByteNode,
      keyDigest node.1.data.toList = keyDigest vkA.data.toList ∧
      BoundClaim idxA node ad cd ∧
      (Collision [ofBytes node.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA ad cd node)
  else
    ap.ixvmVkDigest = keyDigest kb.data.toList ∧
    ∃ node : ByteNode, LeafChildGates kA kV idxV kb cd node

/-- Upgrade any `FixedParent.Child kb ap ad recursive cd` slot via
`FixedChildBridge.of_leaf` (`recursive = false`) or `FixedChildBridge.of_recursive`
(`recursive = true`). -/
theorem slotGateOutcome_of_child
    {kb vkA : ByteArray} {ap : AllowedParams} {ad cd : Digest32Words}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {recursive : Bool}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkDigest = keyDigest vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hchild : FixedParent.Child kb ap ad recursive cd) :
    SlotGateOutcome kb vkA kA kV idxA idxV ap ad recursive cd := by
  cases recursive with
  | false =>
    exact of_leaf pins hdecV hrV hidxV hchild
  | true =>
    exact of_recursive pins hdecA hrA hpinA hidxA hkSize hchkA hchild

/-- Specialize `slotGateOutcome_of_child` to a `StaticPolicy` bundle. -/
theorem slotGateOutcome_of_policy
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {cd : Digest32Words} {recursive : Bool}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchild : FixedParent.Child kb (params blob) (keyDigest blob) recursive cd) :
    SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (keyDigest blob) recursive cd :=
  slotGateOutcome_of_child P.pins P.decA P.decV P.rootA_eq P.rootV_eq
    P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hchild

/-! ## Section 1: Shape-17 external verifier & bridge isolation -/

/-- Exact Shape-17 external verifier observation and dynamic-link parse recorded
in the call trace `cs`, exposing the parsed bridge option value `opt`. -/
def ExternalLinkEvidence (s : Source F) (od : Digest32Words) (cs : List (Call F))
    (opt : SourceValue F) : Prop :=
  ∃ (o : List UInt8) (sys claim : SourceValue F) (m n : Heap F) (external : List (Call F)),
    od = keyDigest o ∧
    ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m claim n external ∧
    external ⊆ cs ∧
    ∃ (u v : Heap F) (b vk entry ins outs : SourceValue F) (calls : List (Call F)),
      MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
      ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
        (.tuple [vk, entry, ins, outs, opt]) v calls ∧
      calls ⊆ cs

/-- `ExternalLinkEvidence` directly yields `FixedTraversal.ExternalCall`. -/
theorem externalCall_of_evidence {s : Source F} {od : Digest32Words}
    {cs : List (Call F)} {opt : SourceValue F}
    (hev : ExternalLinkEvidence s od cs opt) :
    ExternalCall s od := by
  obtain ⟨o, sys, claim, m, n, ext, ho, hver, -, u, v, b, vk, entry, ins, outs, calls,
    hstr, hparse, -⟩ := hev
  exact ⟨o, sys, claim, m, n, ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, calls,
    hstr, hparse⟩

/-- Exact constructor shape for `NoBridge` in `Aggregation::AggrOptBridge`. -/
abbrev noBridgeVal : SourceValue F :=
  .construct "Aggregation::AggrOptBridge" "NoBridge" []

/-- Existential witness that `opt` is a `SomeBridge` constructor of
`Aggregation::AggrOptBridge`. -/
def IsSomeBridge (opt : SourceValue F) : Prop :=
  ∃ spec binding target codec cert : SourceValue F,
    opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
      [spec, binding, target, codec, cert]

/-- `NoBridge` and `SomeBridge` are disjoint constructor values. -/
theorem not_isSomeBridge_of_noBridge {opt : SourceValue F}
    (hno : opt = noBridgeVal) : ¬ IsSomeBridge opt := by
  rintro ⟨spec, binding, target, codec, cert, hsome⟩
  have heq := hno.symm.trans hsome
  simp [noBridgeVal] at heq

/-- **Shape-17 external verifier & bridge isolation.**
Connects `FixedParent.Linked` (Shape 17) to:
1. its exact external verifier call (`ObsFn s.world "Aggregation::aggr_verify_child"`
   on slot `0` with witness-supplied `sys`),
2. its exact dynamic-link parse (`ObsFn s.world "Aggregation::aggr_parse_dynamic_link"`
   on the byte stream whose BLAKE3 digest is `od`), yielding `ExternalCall s od`, and
3. the disjoint bridge outcome: either `NoBridge` (no slot-1 child check) or
   `SomeBridge` together with `SlotGateOutcome` on slot 1 (upgraded via
   `FixedChildBridge.of_leaf` / `of_recursive`). -/
theorem dynamicLink_isolate
    {s : Source F} {kb vkA : ByteArray} {ap : AllowedParams} {ad od : Digest32Words}
    {cs : List (Call F)} {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkDigest = keyDigest vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hlink : FixedParent.Linked s kb ap ad od cs) :
    ∃ opt : SourceValue F,
      ExternalLinkEvidence s od cs opt ∧
      ExternalCall s od ∧
      (opt = noBridgeVal ∨
        (IsSomeBridge opt ∧
          ∃ (kind : Bool) (bytes : List UInt8),
            SlotGateOutcome kb vkA kA kV idxA idxV ap ad kind (keyDigest bytes))) := by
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

/-- Specialize `dynamicLink_isolate` to `StaticPolicy` and `FixedParent.BindingResult ... 17`. -/
theorem dynamicLink_isolate_of_policy
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words} {cs : List (Call F)}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hbind : FixedParent.BindingResult s kb (params blob) (keyDigest blob) od cs 17) :
    ∃ opt : SourceValue F,
      ExternalLinkEvidence s od cs opt ∧
      ExternalCall s od ∧
      (opt = noBridgeVal ∨
        (IsSomeBridge opt ∧
          ∃ (kind : Bool) (bytes : List UInt8),
            SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (keyDigest blob)
              kind (keyDigest bytes))) :=
  dynamicLink_isolate P.pins P.decA P.decV P.rootA_eq P.rootV_eq
    P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hbind

/-- Explicit three-way gate upgrade for a `SomeBridge` slot: once `SomeBridge`
is observed (excluding `NoBridge`), slot 1 yields either a key collision with
`vkA`, `LeafChildGates` (when `kind = false`), or `RecursiveChildGates` (when
`kind = true`). -/
theorem dynamicLink_someBridge_upgrade
    {s : Source F} {kb vkA : ByteArray} {ap : AllowedParams} {ad od : Digest32Words}
    {cs : List (Call F)} {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkDigest = keyDigest vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hlink : FixedParent.Linked s kb ap ad od cs)
    (hnotNo : ∀ opt, ExternalLinkEvidence s od cs opt → opt ≠ noBridgeVal) :
    ExternalCall s od ∧
    ∃ (bytes : List UInt8) (node : ByteNode),
      Collision [ofBytes node.1.data.toList, ofBytes vkA.data.toList] ∨
      LeafChildGates kA kV idxV kb (keyDigest bytes) node ∨
      RecursiveChildGates kA kV idxA vkA ad (keyDigest bytes) node := by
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

/-- **Parametric key independence of `NoBridge` Shape 17.**
Whenever `ExternalLinkEvidence s od cs noBridgeVal` holds, `FixedParent.Linked`
holds for *arbitrary* `(kb, ap, ad)` — demonstrating formally that the
external verifier call on slot 0 carries no dependency on `kb`, `ap`, or `ad`,
and triggers zero `FixedParent.Child` checks. -/
theorem linked_of_noBridge_for_any_keys
    {s : Source F} {od : Digest32Words} {cs : List (Call F)}
    (hev : ExternalLinkEvidence s od cs noBridgeVal)
    (kb : ByteArray) (ap : AllowedParams) (ad : Digest32Words) :
    FixedParent.Linked s kb ap ad od cs := by
  obtain ⟨o, sys, claim, m, n, ext, ho, hver, hextSub, u, v, b, vk, entry, ins, outs, calls,
    hstr, hparse, hcallsSub⟩ := hev
  exact ⟨o, sys, claim, m, n, ext, ho, hver, hextSub, u, v, b, vk, entry, ins, outs,
    noBridgeVal, calls, hstr, hparse, hcallsSub, .inl rfl⟩

/-- An `AllowedParams` with non-canonical key digests (`≥ 2 ^ 64`) cannot
match any `keyDigest` output, so no `FixedParent.Child` (leaf or recursive)
can ever hold under it. -/
private def unmatchableDigest : Digest32Words :=
  ⟨2 ^ 64, 0, 0, 0, 0, 0, 0, 0⟩

private def unmatchableParams : AllowedParams :=
  { ixvmVkDigest := unmatchableDigest
    selfVkDigest := unmatchableDigest
    verifyIdx := 0
    aggrIdx := 0 }

private theorem unmatchableDigest_ne_keyDigest (xs : List UInt8) :
    unmatchableDigest ≠ keyDigest xs := by
  intro h
  have hc : (keyDigest xs).w0 < 2 ^ 64 := lt_trans (keyDigest_canon xs).1 (by decide)
  have h0 : 2 ^ 64 = (keyDigest xs).w0 := congrArg Digest32Words.w0 h
  omega

/-- **Explicit boundary: recovering the external verifier call does not
establish any external statement or any child gate.**
Given any `ExternalLinkEvidence s od cs noBridgeVal` (the exact Shape-17
external verifier + dynamic-link parse observation) and any external semantic
predicate `ExtStmt : Digest32Words → Prop` that fails at `od`, there exist
`kb, ap, ad` such that `FixedParent.Linked s kb ap ad od cs` and
`ExternalCall s od` both hold while:
1. `¬ ExtStmt od` (the external statement does not follow), and
2. `∀ kind d, ¬ FixedParent.Child kb ap ad kind d` (no leaf or recursive
   child gate is implied). -/
theorem externalLink_does_not_establish_statement
    {s : Source F} {od : Digest32Words} {cs : List (Call F)}
    (hev : ExternalLinkEvidence s od cs noBridgeVal)
    {ExtStmt : Digest32Words → Prop} (hfalse : ¬ ExtStmt od) :
    ∃ (kb : ByteArray) (ap : AllowedParams) (ad : Digest32Words),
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
    exact unmatchableDigest_ne_keyDigest ByteArray.empty.data.toList hch.1
  | true =>
    obtain ⟨k, _, _, hdig, _⟩ := hch
    exact unmatchableDigest_ne_keyDigest k.data.toList hdig.symm

/-! ## Section 2: Pair-context & merged-shape facts (Shapes 2–9) -/

/-- Exact characterization of `aggrAssertSameContextBase a b = 1`: equality of
`(spec, binding, validator)` across two parsed `CheckEnv` contexts. -/
theorem aggrAssertSameContextBase_iff (a b : CheckEnvCtx) :
    aggrAssertSameContextBase a b = 1 ↔
      a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator := by
  unfold aggrAssertSameContextBase
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, CompressWrapSpec.digestBytesEq_eq_one_iff] at hc
    exact ⟨fun _ => ⟨hc.1.1, hc.1.2, hc.2⟩, fun _ => rfl⟩
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, CompressWrapSpec.digestBytesEq_eq_one_iff,
      not_and] at hc
    constructor
    · intro h0; cases h0
    · rintro ⟨hs, hb, hv⟩
      exact (hc ⟨hs, hb⟩ hv).elim

/-- Symmetry of `aggrAssertSameContextBase = 1`. -/
theorem aggrAssertSameContextBase_symm {a b : CheckEnvCtx}
    (h : aggrAssertSameContextBase a b = 1) :
    aggrAssertSameContextBase b a = 1 := by
  rw [aggrAssertSameContextBase_iff] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Transitivity of `aggrAssertSameContextBase = 1`. -/
theorem aggrAssertSameContextBase_trans {a b c : CheckEnvCtx}
    (hab : aggrAssertSameContextBase a b = 1)
    (hbc : aggrAssertSameContextBase b c = 1) :
    aggrAssertSameContextBase a c = 1 := by
  rw [aggrAssertSameContextBase_iff] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩

/-- Full deterministic context-base agreement extracted from a pair step
(Shapes 2–9): all three claim preimages parse as `CheckEnv` (`ok = 1`) and
share identical `(spec, binding, validator)` pairwise across `(l, r, o)`. -/
def PairContextBaseAgreed (l r o : List UInt8) : Prop :=
  (context l).ok = 1 ∧ (context r).ok = 1 ∧ (context o).ok = 1 ∧
  aggrAssertSameContextBase (context l).ctx (context r).ctx = 1 ∧
  aggrAssertSameContextBase (context l).ctx (context o).ctx = 1 ∧
  aggrAssertSameContextBase (context r).ctx (context o).ctx = 1 ∧
  (context l).ctx.spec = (context r).ctx.spec ∧
  (context l).ctx.spec = (context o).ctx.spec ∧
  (context l).ctx.binding = (context r).ctx.binding ∧
  (context l).ctx.binding = (context o).ctx.binding ∧
  (context l).ctx.validator = (context r).ctx.validator ∧
  (context l).ctx.validator = (context o).ctx.validator

/-- Slot-kind `(left, right)` assignment for pair shapes `2–5` (flat pairs)
and `6–9` (structural pairs). -/
def pairKinds : Nat → Bool × Bool
  | 2 | 6 => (false, false)
  | 3 | 7 => (false, true)
  | 4 | 8 => (true, false)
  | 5 | 9 => (true, true)
  | _ => (false, false)

/-- **Deterministic extraction from `FixedParent.PairResult` (Shapes 2–9).**
Upgrades BOTH child slots to `SlotGateOutcome` (`LeafChildGates` or
`RecursiveChildGates` up to BLAKE3 key collision) and extracts full pairwise
context-base agreement (`PairContextBaseAgreed`) on `(l, r, o)`. -/
theorem pairResult_extract_gates
    {kb vkA : ByteArray} {ap : AllowedParams} {ad od : Digest32Words}
    {left right : Bool} {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hdecV : decodeKey kb = some kV)
    (hrA : kA.preprocessedCommit = some #[rootA])
    (hrV : kV.preprocessedCommit = some #[rootV])
    (hpinA : ap.selfVkDigest = keyDigest vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA) (hidxV : ap.verifyIdx = idxV)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hpair : FixedParent.PairResult kb ap ad od left right) :
    ∃ l r o : List UInt8,
      od = keyDigest o ∧
      SlotGateOutcome kb vkA kA kV idxA idxV ap ad left (keyDigest l) ∧
      SlotGateOutcome kb vkA kA kV idxA idxV ap ad right (keyDigest r) ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, hL, hR, hokL, hokR, hokO, hLR, hLO⟩ := hpair
  have hRO : aggrAssertSameContextBase (context r).ctx (context o).ctx = 1 :=
    aggrAssertSameContextBase_trans (aggrAssertSameContextBase_symm hLR) hLO
  obtain ⟨hsLR, hbLR, hvLR⟩ := (aggrAssertSameContextBase_iff _ _).mp hLR
  obtain ⟨hsLO, hbLO, hvLO⟩ := (aggrAssertSameContextBase_iff _ _).mp hLO
  exact ⟨l, r, o, hod,
    slotGateOutcome_of_child pins hdecA hdecV hrA hrV hpinA hidxA hidxV hkSize hchkA hL,
    slotGateOutcome_of_child pins hdecA hdecV hrA hrV hpinA hidxA hidxV hkSize hchkA hR,
    hokL, hokR, hokO, hLR, hLO, hRO, hsLR, hsLO, hbLR, hbLO, hvLR, hvLO⟩

/-- **Unified extraction across all 8 pair shapes (`2 ≤ shape ≤ 9`).**
Both flat pairs (`2–5`) and structural pairs (`6–9`) discharge to the exact
same deterministic gate + context-base agreement theorem on `(pairKinds shape)`. -/
theorem whole_pair_extract_gates
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words} {shape : Nat}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hlo : 2 ≤ shape) (hhi : shape ≤ 9)
    (hwhole : FixedParent.Whole kb (params blob) (keyDigest blob) od shape) :
    ∃ l r o : List UInt8,
      od = keyDigest o ∧
      SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (keyDigest blob)
        (pairKinds shape).1 (keyDigest l) ∧
      SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (keyDigest blob)
        (pairKinds shape).2 (keyDigest r) ∧
      PairContextBaseAgreed l r o := by
  have extractPair : ∀ {lb rb : Bool},
      FixedParent.PairResult kb (params blob) (keyDigest blob) od lb rb →
      ∃ l r o : List UInt8,
        od = keyDigest o ∧
        SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (keyDigest blob) lb (keyDigest l) ∧
        SlotGateOutcome kb vkA kA kV idxA idxV (params blob) (keyDigest blob) rb (keyDigest r) ∧
        PairContextBaseAgreed l r o :=
    fun hp => pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hp
  interval_cases shape <;> exact extractPair hwhole

/-- Explicit `(leaf, leaf)` pair extraction (Shapes 2 and 6): both slots yield
`LeafChildGates` alongside `PairContextBaseAgreed`. -/
theorem pairResult_leaf_leaf
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (keyDigest blob) od false false) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = keyDigest o ∧
      LeafChildGates kA kV idxV kb (keyDigest l) nL ∧
      LeafChildGates kA kV idxV kb (keyDigest r) nR ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨-, nL, hgL⟩, ⟨-, nR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hgL, hgR, hctx⟩

/-- Explicit `(leaf, recursive)` pair extraction (Shapes 3 and 7): left yields
`LeafChildGates`, right yields either a BLAKE3 key collision or
`RecursiveChildGates`, alongside `PairContextBaseAgreed`. -/
theorem pairResult_leaf_rec
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (keyDigest blob) od false true) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = keyDigest o ∧
      LeafChildGates kA kV idxV kb (keyDigest l) nL ∧
      BoundClaim idxA nR (keyDigest blob) (keyDigest r) ∧
      (Collision [ofBytes nR.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (keyDigest blob) (keyDigest r) nR) ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨-, nL, hgL⟩, ⟨nR, -, hclR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hgL, hclR, hgR, hctx⟩

/-- Explicit `(recursive, leaf)` pair extraction (Shapes 4 and 8): left yields
either a BLAKE3 key collision or `RecursiveChildGates`, right yields
`LeafChildGates`, alongside `PairContextBaseAgreed`. -/
theorem pairResult_rec_leaf
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (keyDigest blob) od true false) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = keyDigest o ∧
      BoundClaim idxA nL (keyDigest blob) (keyDigest l) ∧
      (Collision [ofBytes nL.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (keyDigest blob) (keyDigest l) nL) ∧
      LeafChildGates kA kV idxV kb (keyDigest r) nR ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨nL, -, hclL, hgL⟩, ⟨-, nR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hclL, hgL, hgR, hctx⟩

/-- Explicit `(recursive, recursive)` pair extraction (Shapes 5 and 9): both
slots yield either a BLAKE3 key collision or `RecursiveChildGates`, alongside
`PairContextBaseAgreed`. -/
theorem pairResult_rec_rec
    {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    {od : Digest32Words}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hpair : FixedParent.PairResult kb (params blob) (keyDigest blob) od true true) :
    ∃ (l r o : List UInt8) (nL nR : ByteNode),
      od = keyDigest o ∧
      BoundClaim idxA nL (keyDigest blob) (keyDigest l) ∧
      (Collision [ofBytes nL.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (keyDigest blob) (keyDigest l) nL) ∧
      BoundClaim idxA nR (keyDigest blob) (keyDigest r) ∧
      (Collision [ofBytes nR.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA (keyDigest blob) (keyDigest r) nR) ∧
      PairContextBaseAgreed l r o := by
  obtain ⟨l, r, o, hod, ⟨nL, -, hclL, hgL⟩, ⟨nR, -, hclR, hgR⟩, hctx⟩ :=
    pairResult_extract_gates P.pins P.decA P.decV P.rootA_eq P.rootV_eq
      P.pinA P.idxA_eq P.idxV_eq P.vkASize P.chkA hpair
  exact ⟨l, r, o, nL, nR, hod, hclL, hgL, hclR, hgR, hctx⟩

/-! ### Isolation: context-base agreement vs full claim-body decoding -/

private def repByte (n : Nat) (b : UInt8) : List UInt8 :=
  List.replicate n b

/-- Construct a well-formed `CheckEnv` claim byte sequence:
tag `229`, format `4`, validator `3`, 32-byte `spec` (all `0`), 32-byte
`binding` (all `0`), optional `axioms` (0 = none, 1 + 32 bytes = some),
32-byte `root`, optional `assumptions` (0 = none, 1 + 32 bytes = some). -/
private def mkCheckEnvBytes (axSome : Bool) (axByte rootByte : UInt8)
    (asmSome : Bool) (asmByte : UInt8) : List UInt8 :=
  [229, 4, 3] ++
  repByte 32 0 ++
  repByte 32 0 ++
  (if axSome then (1 : UInt8) :: repByte 32 axByte else [0]) ++
  repByte 32 rootByte ++
  (if asmSome then (1 : UInt8) :: repByte 32 asmByte else [0])

/-- **Deterministic context-base agreement does not determine claim bodies.**
Exhibits concrete valid `CheckEnv` preimages `(l, r, o)` that satisfy full
`PairContextBaseAgreed l r o` (matching `(spec, binding, validator)` and
`ok = 1` on all three), yet disagree on `ctx.axioms`, `root`, and
`assumptions`. Thus semantic merge properties of `axioms`, `root`, and
`assumptions` are strictly beyond deterministic context-base extraction and
require decoding the full claim bodies (and the shape-specific merge checks). -/
theorem pairContextBase_does_not_determine_body :
    ∃ l r o : List UInt8,
      PairContextBaseAgreed l r o ∧
      (context l).ctx.axioms ≠ (context o).ctx.axioms ∧
      (context l).root ≠ (context o).root ∧
      (context l).assumptions ≠ (context o).assumptions := by
  let l := mkCheckEnvBytes false 0 1 false 0
  let r := mkCheckEnvBytes false 0 2 false 0
  let o := mkCheckEnvBytes true 7 3 true 9
  refine ⟨l, r, o, ?_, ?_, ?_, ?_⟩
  · have hokL : (context l).ok = 1 := by decide
    have hokR : (context r).ok = 1 := by decide
    have hokO : (context o).ok = 1 := by decide
    have hLR : aggrAssertSameContextBase (context l).ctx (context r).ctx = 1 := by decide
    have hLO : aggrAssertSameContextBase (context l).ctx (context o).ctx = 1 := by decide
    have hRO : aggrAssertSameContextBase (context r).ctx (context o).ctx = 1 := by decide
    obtain ⟨hsLR, hbLR, hvLR⟩ := (aggrAssertSameContextBase_iff _ _).mp hLR
    obtain ⟨hsLO, hbLO, hvLO⟩ := (aggrAssertSameContextBase_iff _ _).mp hLO
    exact ⟨hokL, hokR, hokO, hLR, hLO, hRO, hsLR, hsLO, hbLR, hbLO, hvLR, hvLO⟩
  · intro h
    have hne : optAddrEq (context l).ctx.axioms (context o).ctx.axioms = 0 := by decide
    have heq : optAddrEq (context o).ctx.axioms (context o).ctx.axioms = 1 := by decide
    rw [h] at hne
    exact absurd (hne.symm.trans heq) (by decide)
  · intro h
    have hne : digestBytesEq (context l).root (context o).root = 0 := by decide
    have heq : digestBytesEq (context o).root (context o).root = 1 := by decide
    rw [h] at hne
    exact absurd (hne.symm.trans heq) (by decide)
  · intro h
    have hne : optAddrEq (context l).assumptions (context o).assumptions = 0 := by decide
    have heq : optAddrEq (context o).assumptions (context o).assumptions = 1 := by decide
    rw [h] at hne
    exact absurd (hne.symm.trans heq) (by decide)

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

/-- info: 'Refine.Aggr.FixedDynamicBridge.aggrAssertSameContextBase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrAssertSameContextBase_iff

/-- info: 'Refine.Aggr.FixedDynamicBridge.aggrAssertSameContextBase_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrAssertSameContextBase_symm

/-- info: 'Refine.Aggr.FixedDynamicBridge.aggrAssertSameContextBase_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrAssertSameContextBase_trans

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
