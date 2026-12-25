import IxCCAiur.Compression.Refine.Aggr.FixedTraversal

/-! # Negative-control theorems on `FixedTraversal.TreeClosed` and `FixedTraversal.RangeClosed`

Formally refutes malformed aggregation traversal configurations:

1. **Bare range interior shapes at top-level `TreeClosed`** (`treeClosed_shape_not_rangeInterior`,
   `not_treeClosed_of_rangeInterior_shape`, `not_treeClosed_of_shape10`, `not_treeClosed_of_shape11`):
   Shape `10` (range leaf) and Shape `11` (range join) with an aligned blob are rejected
   at any top-level `TreeClosed` node.
2. **Non-range shapes inside `RangeClosed`** (`rangeClosed_shape_is_rangeInterior`,
   `not_rangeClosed_of_nonRange_shape`, `not_rangeClosed_of_shape_lt10`,
   `not_rangeClosed_of_shape_ge12`, `not_rangeClosed_of_shape12`):
   Any shape `< 10` or `≥ 12` (including Shape `12` range roots) with an aligned blob
   is rejected inside `RangeClosed`.
3. **Malformed range joins and inverted intervals** (`not_joinOk_of_nonAdjacent`,
   `not_joinOk_of_batchDigest_mismatch`, `not_rangeClosed_of_nonAdjacent_join`,
   `not_rangeLeaf_of_inverted_interval`, `not_linked_of_inverted_interval`,
   `rangeClosed_inverted_interval_implies_collision`,
   `not_rangeClosed_of_inverted_interval_noCollision`):
   Rejects non-adjacent range joins (`rangeHi left ≠ rangeLo right`), mismatched batch
   digests, and inverted intervals (`rangeHi out < rangeLo out`) across leaves,
   `FixedRangeTree.Linked`, and arbitrary-depth `RangeClosed` subtrees.
4. **Swapped child slots, wrong claim widths, and allowed-digest mismatches**
   (`not_recursiveChildGates_of_isVmNode`, `not_leafChildGates_of_isAggrNode`,
   `not_recursiveChildGates_of_vmKey`, `not_leafChildGates_of_aggrKey`,
   `not_recursiveChildGates_of_wrong_claim_size`, `not_boundClaim_of_vmClaimsFor`,
   `not_recursiveChildGates_of_vmClaimsFor`, `not_leafChildGates_of_boundClaim`,
   `not_treeClosed_ad_mismatch`, `not_rangeClosed_ad_mismatch`):
   Rejects IxVM keys/nodes in recursive slots, aggregation keys/nodes in leaf slots,
   10-word VM claims in 18-word recursive slots (and vice versa), wrong claim byte
   sizes (`≠ 160`), and `step.ad ≠ keyDigest blob`.
5. **Missing child observations and depth exhaustion** (`not_treeClosed_depth_zero`,
   `not_rangeClosed_depth_zero`, `not_treeClosed_root_missing`,
   `not_rangeClosed_root_missing`, `not_slotClosed_recursive_of_missing_child`,
   `not_slotClosed_recursive_depth_zero_of_node`,
   `slotClosed_recursive_depth_zero_implies_key_collision`,
   `slotClosed_recursive_missing_child_implies_key_collision`,
   `rangeClosed_join_depth_one_implies_collision`,
   `rangeClosed_join_missing_child_implies_collision`,
   `treeClosed_shape12_depth_one_implies_collision`,
   `treeClosed_shape12_missing_child_implies_collision`).
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedTraversalControls

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp)
open Ix.Cert.ProgramBridge (claimFpOf_digestPair)
open Ix.Cert.Aggr.Recursion (ByteNode)
open Ix.Cert.Aggr.RecursionIx (IsAggrNode IsVmNode)
open StarkWire CompressWrapPure AggregatePure WireBridge
open FixedAllowed (params)
open Refine.Range (Collision JoinNode JoinOk eq_of_noCollision stmtDigest stmtDigest_hash
  rangeLo rangeHi)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys aggr_of_key vm_of_key)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal

section Controls

variable {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
  {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}

/-! ## Section 1: Reject bare range interior shapes (10 or 11) at top-level `TreeClosed` -/

/-- Any `TreeClosed` node must either exhibit a BLAKE3 collision against `blob`
or select a non-interior shape (`shape ≠ 10 ∧ shape ≠ 11`). -/
theorem treeClosed_shape_not_rangeInterior
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hcl : TreeClosed (kb := kb) read vkA blob d n od) :
    0 < d ∧
    ∃ step, read n = some step ∧ step.ad = keyDigest blob ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (shape : Nat) (m : Heap F) (calls : List (Call F)),
      blob'.length = 80 ∧ keyDigest blob = keyDigest blob' ∧
      shape < 19 ∧ calls ⊆ step.cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls ∧
      (Collision [ofBytes blob, ofBytes blob'] ∨ (blob' = blob ∧ shape ≠ 10 ∧ shape ≠ 11)) := by
  cases d with
  | zero => exact False.elim hcl
  | succ d =>
    obtain ⟨step, hread, had, hod, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩ := hcl
    refine ⟨Nat.succ_pos d, step, hread, had, hod, blob', shape, m, calls,
      hlen, hdig, hlt, hsub, hfn, ?_⟩
    rcases align_bytes hdig with hcol | hEq
    · exact .inl hcol
    · subst blob'
      right
      refine ⟨rfl, ?_, ?_⟩
      · rintro rfl; exact hbr rfl
      · rintro rfl; exact hbr rfl

/-- Reject bare range interior shapes (`shape = 10` or `shape = 11` with aligned
blob) at a top-level `TreeClosed` node. -/
theorem not_treeClosed_of_rangeInterior_shape
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ (shape = 10 ∨ shape = 11)) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩
    cases Option.some.inj (hread.symm.trans hread')
    obtain ⟨hEq, h10 | h11⟩ := hshape hlen hdig hlt hsub hfn
    · subst blob'; subst shape; exact hbr rfl
    · subst blob'; subst shape; exact hbr rfl

/-- Reject a bare Shape-10 range leaf (with aligned blob) at a top-level `TreeClosed` node. -/
theorem not_treeClosed_of_shape10
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ shape = 10) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od :=
  not_treeClosed_of_rangeInterior_shape hread fun hlen hdig hlt hsub hfn =>
    let ⟨hEq, h10⟩ := hshape hlen hdig hlt hsub hfn
    ⟨hEq, .inl h10⟩

/-- Reject a bare Shape-11 range join (with aligned blob) at a top-level `TreeClosed` node. -/
theorem not_treeClosed_of_shape11
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ shape = 11) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od :=
  not_treeClosed_of_rangeInterior_shape hread fun hlen hdig hlt hsub hfn =>
    let ⟨hEq, h11⟩ := hshape hlen hdig hlt hsub hfn
    ⟨hEq, .inr h11⟩

/-! ## Section 2: Reject non-range shapes (`shape < 10` or `shape ≥ 12`) inside `RangeClosed` -/

/-- Any `RangeClosed` node must either exhibit a BLAKE3 collision against `blob`
or select an interior range shape (`shape = 10 ∨ shape = 11`). -/
theorem rangeClosed_shape_is_rangeInterior
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hcl : RangeClosed (vkA := vkA) read blob d n od) :
    0 < d ∧
    ∃ step, read n = some step ∧ step.ad = keyDigest blob ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (shape : Nat) (m : Heap F) (calls : List (Call F)),
      blob'.length = 80 ∧ keyDigest blob = keyDigest blob' ∧
      shape < 19 ∧ calls ⊆ step.cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls ∧
      (Collision [ofBytes blob, ofBytes blob'] ∨ (blob' = blob ∧ (shape = 10 ∨ shape = 11))) := by
  cases d with
  | zero => exact False.elim hcl
  | succ d =>
    obtain ⟨step, hread, had, hod, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩ := hcl
    refine ⟨Nat.succ_pos d, step, hread, had, hod, blob', shape, m, calls,
      hlen, hdig, hlt, hsub, hfn, ?_⟩
    rcases align_bytes hdig with hcol | hEq
    · exact .inl hcol
    · subst blob'
      rcases hbr rfl with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inr ⟨rfl, .inl rfl⟩
      · exact .inr ⟨rfl, .inr rfl⟩

/-- Reject non-range shapes (`shape < 10` or `12 ≤ shape` with aligned blob)
inside `RangeClosed`. -/
theorem not_rangeClosed_of_nonRange_shape
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)) :
    ¬ RangeClosed (vkA := vkA) read blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩
    cases Option.some.inj (hread.symm.trans hread')
    obtain ⟨hEq, hbad⟩ := hshape hlen hdig hlt hsub hfn
    subst blob'
    rcases hbr rfl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- Reject whole-batch shapes (`shape < 10` with aligned blob) inside `RangeClosed`. -/
theorem not_rangeClosed_of_shape_lt10
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ shape < 10) :
    ¬ RangeClosed (vkA := vkA) read blob d n od :=
  not_rangeClosed_of_nonRange_shape hread fun hlen hdig hlt hsub hfn =>
    let ⟨hEq, hlt10⟩ := hshape hlen hdig hlt hsub hfn
    ⟨hEq, .inl hlt10⟩

/-- Reject range-root / binding / dynamic-link / eval shapes (`12 ≤ shape` with
aligned blob) inside `RangeClosed`. -/
theorem not_rangeClosed_of_shape_ge12
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ 12 ≤ shape) :
    ¬ RangeClosed (vkA := vkA) read blob d n od :=
  not_rangeClosed_of_nonRange_shape hread fun hlen hdig hlt hsub hfn =>
    let ⟨hEq, hge12⟩ := hshape hlen hdig hlt hsub hfn
    ⟨hEq, .inr hge12⟩

/-- Reject a Shape-12 range root (with aligned blob) inside `RangeClosed`. -/
theorem not_rangeClosed_of_shape12
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ shape = 12) :
    ¬ RangeClosed (vkA := vkA) read blob d n od :=
  not_rangeClosed_of_shape_ge12 hread fun hlen hdig hlt hsub hfn =>
    let ⟨hEq, h12⟩ := hshape hlen hdig hlt hsub hfn
    ⟨hEq, by omega⟩

/-! ## Section 3: Reject malformed range joins (non-adjacent endpoints or inverted intervals) -/

/-- A range join with non-adjacent child endpoints (`rangeHi left ≠ rangeLo right`)
cannot satisfy `JoinOk`. -/
theorem not_joinOk_of_nonAdjacent {j : JoinNode} {lb rb : ByteList}
    (hbad : rangeHi (aggrParseRange j.leftBytes) ≠ rangeLo (aggrParseRange j.rightBytes)) :
    ¬ JoinOk j lb rb :=
  fun h => hbad h.adj

/-- A range join whose left and right statements name different batch digests
cannot satisfy `JoinOk`. -/
theorem not_joinOk_of_batchDigest_mismatch {j : JoinNode} {lb rb : ByteList}
    (hbad : (aggrParseRange j.leftBytes).batchDigest ≠ (aggrParseRange j.rightBytes).batchDigest) :
    ¬ JoinOk j lb rb :=
  fun h => hbad h.same

/-- Reject a Shape-11 `RangeClosed` node whose join witnesses have non-adjacent
endpoints (`rangeHi left ≠ rangeLo right`). -/
theorem not_rangeClosed_of_nonAdjacent_join
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob ∧ shape = 11)
    (hnonAdj : ∀ j : JoinNode, od = stmtDigest j.outBytes →
      rangeHi (aggrParseRange j.leftBytes) ≠ rangeLo (aggrParseRange j.rightBytes)) :
    ¬ RangeClosed (vkA := vkA) read blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩
    cases Option.some.inj (hread.symm.trans hread')
    obtain ⟨hEq, h11⟩ := hshape hlen hdig hlt hsub hfn
    subst blob'; subst shape
    rcases hbr rfl with ⟨hbad, _⟩ | ⟨-, j, hod, -, -, hjok, _⟩
    · cases hbad
    · exact not_joinOk_of_nonAdjacent (hnonAdj j hod) hjok

/-- A range leaf cannot accept an inverted interval (`rangeHi < rangeLo`). -/
theorem not_rangeLeaf_of_inverted_interval
    {vk od : Digest32Words} {out pb : ByteList} {pre : Refine.Range.Preamble}
    (hinv : rangeHi (aggrParseRange out) < rangeLo (aggrParseRange out)) :
    ¬ FixedRangeLeaf.Evidence kb tbl vk od out pb pre :=
  fun hev => Nat.not_le_of_gt hinv hev.2.2.2.2.1

/-- Without a BLAKE3 collision among `bytes`, no `FixedRangeTree.Linked` range
tree (leaf or arbitrary-depth join) can produce an inverted interval
(`rangeHi < rangeLo`). -/
theorem not_linked_of_inverted_interval
    {ap : AllowedParams} {ad : Digest32Words} {out : ByteList} {bytes : List ByteList}
    (hnc : ¬ Collision bytes)
    (hinv : rangeHi (aggrParseRange out) < rangeLo (aggrParseRange out)) :
    ¬ FixedRangeTree.Linked kb tbl ap ad out bytes := by
  intro hlink
  have hle := (FixedRangeTree.reconstruct hlink hnc (List.Subset.refl _)).2.1
  omega

/-- **Inverted-interval rejection on `RangeClosed` (leaves and joins alike).**
If a `RangeClosed` subtree under `StaticPolicy` produces `stmtDigest out` for
an inverted interval `rangeHi (aggrParseRange out) < rangeLo (aggrParseRange out)`,
then there must be an explicit BLAKE3 `Collision` among `out :: hashed`. -/
theorem rangeClosed_inverted_interval_implies_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {out : ByteList}
    (hinv : rangeHi (aggrParseRange out) < rangeLo (aggrParseRange out))
    (hcl : RangeClosed (vkA := vkA) read blob d n (stmtDigest out)) :
    ∃ hashed : List ByteList, Collision (out :: hashed) := by
  obtain ⟨hashed, _, _, _, hres⟩ := extract_range P hcl
  refine ⟨hashed, ?_⟩
  rcases hres with hcol | ⟨⟨out', bytes, hout, hsub, hlink⟩, _⟩
  · obtain ⟨a, ha, b, hb, hne, hhash⟩ := hcol
    exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hne, hhash⟩
  · by_contra hnc
    have hsub' : bytes ⊆ out :: hashed := fun x hx => List.mem_cons_of_mem _ (hsub hx)
    obtain ⟨hmem, hle, _⟩ := FixedRangeTree.reconstruct hlink hnc hsub'
    have hEq := eq_of_noCollision hnc (List.mem_cons_self) hmem (stmtDigest_hash hout)
    subst hEq
    omega

/-- Negative-control form of `rangeClosed_inverted_interval_implies_collision`:
under BLAKE3 collision-freedom, no `RangeClosed` tree can produce an inverted
interval (`rangeHi < rangeLo`). -/
theorem not_rangeClosed_of_inverted_interval_noCollision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {out : ByteList}
    (hinv : rangeHi (aggrParseRange out) < rangeLo (aggrParseRange out))
    (hnc : ∀ hashed : List ByteList, ¬ Collision (out :: hashed)) :
    ¬ RangeClosed (vkA := vkA) read blob d n (stmtDigest out) := by
  intro hcl
  obtain ⟨hashed, hcol⟩ := rangeClosed_inverted_interval_implies_collision P hinv hcl
  exact hnc hashed hcol

/-! ## Section 4: Reject swapped child slots, wrong claim width, and allowed-digest mismatch -/

/-- A node classified as an IxVM leaf (`IsVmNode`) cannot satisfy `RecursiveChildGates`. -/
theorem not_recursiveChildGates_of_isVmNode
    {ad od : Digest32Words} {node : ByteNode}
    (hvm : IsVmNode kA kV node) :
    ¬ RecursiveChildGates kA kV idxA vkA ad od node := by
  rintro ⟨-, -, haggr, -⟩
  exact absurd (haggr.symm.trans hvm) (by decide)

/-- A node classified as an aggregation node (`IsAggrNode`) cannot satisfy `LeafChildGates`. -/
theorem not_leafChildGates_of_isAggrNode
    {od : Digest32Words} {node : ByteNode}
    (haggr : IsAggrNode kA kV node) :
    ¬ LeafChildGates kA kV idxV kb od node := by
  rintro ⟨-, hvm, -⟩
  exact absurd (haggr.symm.trans hvm) (by decide)

/-- Under distinct pinned keys (`checkKeys kA kV = true`), a child carrying the
IxVM key bytes `kb` cannot satisfy `RecursiveChildGates`. -/
theorem not_recursiveChildGates_of_vmKey
    {ad od : Digest32Words} {node : ByteNode}
    (pins : checkKeys kA kV = true)
    (hdecV : decodeKey kb = some kV)
    (hkey : node.1 = kb) :
    ¬ RecursiveChildGates kA kV idxA vkA ad od node := by
  have hvm : IsVmNode kA kV node :=
    vm_of_key pins (hkey.trans (encodeKey_of_decodeKey hdecV).symm)
  exact not_recursiveChildGates_of_isVmNode hvm

/-- Under distinct pinned keys (`checkKeys kA kV = true`), a child carrying the
aggregation key bytes `vkA` cannot satisfy `LeafChildGates`. -/
theorem not_leafChildGates_of_aggrKey
    {od : Digest32Words} {node : ByteNode}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA)
    (hkey : node.1 = vkA) :
    ¬ LeafChildGates kA kV idxV kb od node := by
  have haggr : IsAggrNode kA kV node :=
    aggr_of_key pins (hkey.trans (encodeKey_of_decodeKey hdecA).symm)
  exact not_leafChildGates_of_isAggrNode haggr

/-- A recursive slot rejects any child whose claim bytes do not have length 160. -/
theorem not_recursiveChildGates_of_wrong_claim_size
    {ad od : Digest32Words} {node : ByteNode}
    (hsize : node.2.1.size ≠ 160) :
    ¬ RecursiveChildGates kA kV idxA vkA ad od node :=
  fun hg => hsize hg.2.1

/-- **Wrong claim width (10-word VM claim vs 18-word recursive claim).**
A node carrying a 10-word IxVM leaf claim (`ClaimsFor idxV d node.2.1`) cannot
satisfy an 18-word recursive `BoundClaim idxA node ad od`. -/
theorem not_boundClaim_of_vmClaimsFor
    {d : Digest8} {ad od : Digest32Words} {node : ByteNode}
    (hvmClaim : ClaimsFor idxV d node.2.1) :
    ¬ BoundClaim idxA node ad od := by
  rintro ⟨a, b, ⟨v, hv, ev⟩, -, -⟩
  obtain ⟨u, hu, eu⟩ := hvmClaim
  cases hu.symm.trans hv
  have hlen := congrArg List.length (eu.symm.trans ev)
  simp only [claimFp, claimFpOf_digestPair, List.length_cons, List.length_ofFn,
    List.length_append] at hlen
  omega

/-- A node carrying a 10-word IxVM leaf claim (`ClaimsFor`) cannot satisfy
`RecursiveChildGates`. -/
theorem not_recursiveChildGates_of_vmClaimsFor
    {d : Digest8} {ad od : Digest32Words} {node : ByteNode}
    (hvmClaim : ClaimsFor idxV d node.2.1) :
    ¬ RecursiveChildGates kA kV idxA vkA ad od node :=
  fun hg => not_boundClaim_of_vmClaimsFor hvmClaim hg.2.2.2.1

/-- Conversely, a node carrying an 18-word recursive `BoundClaim` (with proof
size `< 2 ^ 40`) cannot satisfy `LeafChildGates`. -/
theorem not_leafChildGates_of_boundClaim
    {ad od od' : Digest32Words} {node : ByteNode}
    (hrecClaim : BoundClaim idxA node ad od)
    (hfit : node.2.2.size < 2 ^ 40) :
    ¬ LeafChildGates kA kV idxV kb od' node := by
  rintro ⟨-, -, B, -, -, hsize, hsmall⟩
  rw [hsize] at hfit
  obtain ⟨-, -, -, ⟨d, hvmClaim, -, -⟩, -⟩ := hsmall hfit
  exact not_boundClaim_of_vmClaimsFor hvmClaim hrecClaim

/-- Reject a `TreeClosed` node whose observed allowed digest `step.ad` does not
match `keyDigest blob`. -/
theorem not_treeClosed_ad_mismatch
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step) (hne : step.ad ≠ keyDigest blob) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hread', had, _⟩
    cases Option.some.inj (hread.symm.trans hread')
    exact hne had

/-- Reject a `RangeClosed` node whose observed allowed digest `step.ad` does
not match `keyDigest blob`. -/
theorem not_rangeClosed_ad_mismatch
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step) (hne : step.ad ≠ keyDigest blob) :
    ¬ RangeClosed (vkA := vkA) read blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hread', had, _⟩
    cases Option.some.inj (hread.symm.trans hread')
    exact hne had

/-! ## Section 5: Reject missing child observations and depth exhaustion -/

/-- Depth exhaustion (`d = 0`) is rejected for `TreeClosed`. -/
theorem not_treeClosed_depth_zero
    (read : StepMap s kb tbl idxA) (vkA : ByteArray) (blob : List UInt8)
    (n : ByteNode) (od : Digest32Words) :
    ¬ TreeClosed (kb := kb) read vkA blob 0 n od :=
  not_treeClosed_zero read vkA blob n od

/-- Depth exhaustion (`d = 0`) is rejected for `RangeClosed`. -/
theorem not_rangeClosed_depth_zero
    (read : StepMap s kb tbl idxA) (blob : List UInt8)
    (n : ByteNode) (od : Digest32Words) :
    ¬ RangeClosed (vkA := vkA) read blob 0 n od :=
  not_rangeClosed_zero read blob n od

/-- A missing root observation (`read n = none`) is rejected for `TreeClosed`. -/
theorem not_treeClosed_root_missing
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hnone : read n = none) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od :=
  not_treeClosed_missing hnone

/-- A missing root observation (`read n = none`) is rejected for `RangeClosed`. -/
theorem not_rangeClosed_root_missing
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hnone : read n = none) :
    ¬ RangeClosed (vkA := vkA) read blob d n od :=
  not_rangeClosed_missing hnone

/-- A recursive `SlotClosed` slot rejects a `vkA`-keyed matching child `c`
whose observation is missing from `read` (`read c = none`). -/
theorem not_slotClosed_recursive_of_missing_child
    {read : StepMap s kb tbl idxA} {d : Nat} {cd : Digest32Words} {c : ByteNode}
    (hclaim : BoundClaim idxA c (keyDigest blob) cd)
    (hkey : c.1 = vkA) (hnone : read c = none) :
    ¬ SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) true cd := by
  rintro ⟨-, hrec⟩
  exact not_treeClosed_missing hnone (hrec rfl c hclaim hkey)

/-- A recursive `SlotClosed` slot at remaining depth `0` rejects any
`vkA`-keyed matching child `c`. -/
theorem not_slotClosed_recursive_depth_zero_of_node
    {read : StepMap s kb tbl idxA} {cd : Digest32Words} {c : ByteNode}
    (hclaim : BoundClaim idxA c (keyDigest blob) cd)
    (hkey : c.1 = vkA) :
    ¬ SlotClosed kb idxA vkA blob (TreeClosed read vkA blob 0) true cd := by
  rintro ⟨-, hrec⟩
  exact not_treeClosed_zero read vkA blob c cd (hrec rfl c hclaim hkey)

/-- Under `StaticPolicy`, a recursive `SlotClosed` slot at remaining depth `0`
is impossible without a BLAKE3 key collision against `vkA`. -/
theorem slotClosed_recursive_depth_zero_implies_key_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {cd : Digest32Words}
    (hslot : SlotClosed kb idxA vkA blob (TreeClosed read vkA blob 0) true cd) :
    ∃ c : ByteNode, Collision [ofBytes c.1.data.toList, ofBytes vkA.data.toList] := by
  obtain ⟨hchild, hrec⟩ := hslot
  obtain ⟨c, -, hclaim, hcol | hgates⟩ :=
    of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
  · exact ⟨c, hcol⟩
  · exact False.elim (not_treeClosed_zero read vkA blob c cd (hrec rfl c hclaim hgates.1))

/-- Under `StaticPolicy`, if every `vkA`-keyed child node matching `cd` is
missing from `read`, then a recursive `SlotClosed` slot is impossible without
a BLAKE3 key collision against `vkA`. -/
theorem slotClosed_recursive_missing_child_implies_key_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {cd : Digest32Words}
    (hmiss : ∀ c : ByteNode, BoundClaim idxA c (keyDigest blob) cd → c.1 = vkA → read c = none)
    (hslot : SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) true cd) :
    ∃ c : ByteNode, Collision [ofBytes c.1.data.toList, ofBytes vkA.data.toList] := by
  obtain ⟨hchild, hrec⟩ := hslot
  obtain ⟨c, -, hclaim, hcol | hgates⟩ :=
    of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
  · exact ⟨c, hcol⟩
  · exact False.elim
      (not_treeClosed_missing (hmiss c hclaim hgates.1) (hrec rfl c hclaim hgates.1))

/-- Under `StaticPolicy`, a Shape-11 range join at depth `1` (`RangeClosed ... 1`)
cannot close without a BLAKE3 collision (either on `blob` or on `vkA`). -/
theorem rangeClosed_join_depth_one_implies_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape = 11)
    (hcl : RangeClosed (vkA := vkA) read blob 1 n od) :
    ∃ a b : ByteList, Collision [a, b] := by
  obtain ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩ := hcl
  cases Option.some.inj (hread.symm.trans hread')
  rcases align_bytes hdig with hcol | hEq
  · exact ⟨ofBytes blob, ofBytes blob', hcol⟩
  · subst blob'
    have h11 := hshape hlen hdig hlt hsub hfn rfl
    subst shape
    rcases hbr rfl with ⟨hbad, _⟩ | ⟨-, j, -, hL, -, -, hclL, -⟩
    · cases hbad
    · obtain ⟨nL, -, hclaimL, hcol | hgatesL⟩ :=
        of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hL
      · exact ⟨ofBytes nL.1.data.toList, ofBytes vkA.data.toList, hcol⟩
      · exact False.elim (not_rangeClosed_zero read blob nL (stmtDigest j.leftBytes)
          (hclL nL hclaimL hgatesL.1))

/-- Under `StaticPolicy`, a Shape-11 range join inside `RangeClosed` whose
`vkA`-keyed left (or right) child is missing from `read` cannot close without a
BLAKE3 collision. -/
theorem rangeClosed_join_missing_child_implies_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape = 11)
    (hmiss : ∀ j : JoinNode, od = stmtDigest j.outBytes →
      (∀ nL : ByteNode, BoundClaim idxA nL (keyDigest blob) (stmtDigest j.leftBytes) →
        nL.1 = vkA → read nL = none) ∨
      (∀ nR : ByteNode, BoundClaim idxA nR (keyDigest blob) (stmtDigest j.rightBytes) →
        nR.1 = vkA → read nR = none))
    (hcl : RangeClosed (vkA := vkA) read blob d n od) :
    ∃ a b : ByteList, Collision [a, b] := by
  cases d with
  | zero => exact False.elim hcl
  | succ d =>
    obtain ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩ := hcl
    cases Option.some.inj (hread.symm.trans hread')
    rcases align_bytes hdig with hcol | hEq
    · exact ⟨ofBytes blob, ofBytes blob', hcol⟩
    · subst blob'
      have h11 := hshape hlen hdig hlt hsub hfn rfl
      subst shape
      rcases hbr rfl with ⟨hbad, _⟩ | ⟨-, j, hod, hL, hR, -, hclL, hclR⟩
      · cases hbad
      · rcases hmiss j hod with hmissL | hmissR
        · obtain ⟨nL, -, hclaimL, hcol | hgatesL⟩ :=
            of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hL
          · exact ⟨ofBytes nL.1.data.toList, ofBytes vkA.data.toList, hcol⟩
          · exact False.elim (not_rangeClosed_missing (hmissL nL hclaimL hgatesL.1)
              (hclL nL hclaimL hgatesL.1))
        · obtain ⟨nR, -, hclaimR, hcol | hgatesR⟩ :=
            of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hR
          · exact ⟨ofBytes nR.1.data.toList, ofBytes vkA.data.toList, hcol⟩
          · exact False.elim (not_rangeClosed_missing (hmissR nR hclaimR hgatesR.1)
              (hclR nR hclaimR hgatesR.1))

/-- Under `StaticPolicy`, a Shape-12 range root at depth `1` (`TreeClosed ... 1`)
cannot close without a BLAKE3 collision (either on `blob` or on `vkA`). -/
theorem treeClosed_shape12_depth_one_implies_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape = 12)
    (hcl : TreeClosed (kb := kb) read vkA blob 1 n od) :
    ∃ a b : ByteList, Collision [a, b] := by
  obtain ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩ := hcl
  cases Option.some.inj (hread.symm.trans hread')
  rcases align_bytes hdig with hcol | hEq
  · exact ⟨ofBytes blob, ofBytes blob', hcol⟩
  · subst blob'
    have h12 := hshape hlen hdig hlt hsub hfn rfl
    subst shape
    obtain ⟨hroot, hsubRange⟩ := hbr rfl
    obtain ⟨bs, -, -, hchild, -, -, -, -⟩ :=
      FixedRangeTree.result P.valid P.table P.readSys P.kbSize hroot
    obtain ⟨nSub, -, hclaimSub, hcol | hgatesSub⟩ :=
      of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
    · exact ⟨ofBytes nSub.1.data.toList, ofBytes vkA.data.toList, hcol⟩
    · exact False.elim (not_rangeClosed_zero read blob nSub (stmtDigest bs)
        (hsubRange bs hchild nSub hclaimSub hgatesSub.1))

/-- Under `StaticPolicy`, a Shape-12 range root inside `TreeClosed` whose
`vkA`-keyed range subtree root is missing from `read` cannot close without a
BLAKE3 collision. -/
theorem treeClosed_shape12_missing_child_implies_collision
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step)
    (hshape : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape = 12)
    (hmiss : ∀ (bs : ByteList) (nSub : ByteNode),
      FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest bs) →
      BoundClaim idxA nSub (keyDigest blob) (stmtDigest bs) →
      nSub.1 = vkA → read nSub = none)
    (hcl : TreeClosed (kb := kb) read vkA blob d n od) :
    ∃ a b : ByteList, Collision [a, b] := by
  cases d with
  | zero => exact False.elim hcl
  | succ d =>
    obtain ⟨step', hread', -, -, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, hbr⟩ := hcl
    cases Option.some.inj (hread.symm.trans hread')
    rcases align_bytes hdig with hcol | hEq
    · exact ⟨ofBytes blob, ofBytes blob', hcol⟩
    · subst blob'
      have h12 := hshape hlen hdig hlt hsub hfn rfl
      subst shape
      obtain ⟨hroot, hsubRange⟩ := hbr rfl
      obtain ⟨bs, -, -, hchild, -, -, -, -⟩ :=
        FixedRangeTree.result P.valid P.table P.readSys P.kbSize hroot
      obtain ⟨nSub, -, hclaimSub, hcol | hgatesSub⟩ :=
        of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
      · exact ⟨ofBytes nSub.1.data.toList, ofBytes vkA.data.toList, hcol⟩
      · exact False.elim (not_rangeClosed_missing
          (hmiss bs nSub hchild hclaimSub hgatesSub.1)
          (hsubRange bs hchild nSub hclaimSub hgatesSub.1))

end Controls

/-! ## Axiom audit -/

/-- info: 'Refine.Aggr.FixedTraversalControls.treeClosed_shape_not_rangeInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeClosed_shape_not_rangeInterior

/-- info: 'Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_of_rangeInterior_shape

/-- info: 'Refine.Aggr.FixedTraversalControls.not_treeClosed_of_shape10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_of_shape10

/-- info: 'Refine.Aggr.FixedTraversalControls.not_treeClosed_of_shape11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_of_shape11

/-- info: 'Refine.Aggr.FixedTraversalControls.rangeClosed_shape_is_rangeInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeClosed_shape_is_rangeInterior

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_of_nonRange_shape

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_shape_lt10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_of_shape_lt10

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_shape_ge12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_of_shape_ge12

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_shape12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_of_shape12

/-- info: 'Refine.Aggr.FixedTraversalControls.not_joinOk_of_nonAdjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_joinOk_of_nonAdjacent

/-- info: 'Refine.Aggr.FixedTraversalControls.not_joinOk_of_batchDigest_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_joinOk_of_batchDigest_mismatch

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_of_nonAdjacent_join

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeLeaf_of_inverted_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeLeaf_of_inverted_interval

/-- info: 'Refine.Aggr.FixedTraversalControls.not_linked_of_inverted_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_linked_of_inverted_interval

/-- info: 'Refine.Aggr.FixedTraversalControls.rangeClosed_inverted_interval_implies_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeClosed_inverted_interval_implies_collision

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_of_inverted_interval_noCollision

/-- info: 'Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_recursiveChildGates_of_isVmNode

/-- info: 'Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_leafChildGates_of_isAggrNode

/-- info: 'Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_recursiveChildGates_of_vmKey

/-- info: 'Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_aggrKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_leafChildGates_of_aggrKey

/-- info: 'Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_wrong_claim_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_recursiveChildGates_of_wrong_claim_size

/-- info: 'Refine.Aggr.FixedTraversalControls.not_boundClaim_of_vmClaimsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_boundClaim_of_vmClaimsFor

/-- info: 'Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_recursiveChildGates_of_vmClaimsFor

/-- info: 'Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_boundClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_leafChildGates_of_boundClaim

/-- info: 'Refine.Aggr.FixedTraversalControls.not_treeClosed_ad_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_ad_mismatch

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_ad_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_ad_mismatch

/-- info: 'Refine.Aggr.FixedTraversalControls.not_treeClosed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_depth_zero

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_depth_zero

/-- info: 'Refine.Aggr.FixedTraversalControls.not_treeClosed_root_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_root_missing

/-- info: 'Refine.Aggr.FixedTraversalControls.not_rangeClosed_root_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_rangeClosed_root_missing

/-- info: 'Refine.Aggr.FixedTraversalControls.not_slotClosed_recursive_of_missing_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_slotClosed_recursive_of_missing_child

/-- info: 'Refine.Aggr.FixedTraversalControls.not_slotClosed_recursive_depth_zero_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_slotClosed_recursive_depth_zero_of_node

/-- info: 'Refine.Aggr.FixedTraversalControls.slotClosed_recursive_depth_zero_implies_key_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slotClosed_recursive_depth_zero_implies_key_collision

/-- info: 'Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slotClosed_recursive_missing_child_implies_key_collision

/-- info: 'Refine.Aggr.FixedTraversalControls.rangeClosed_join_depth_one_implies_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeClosed_join_depth_one_implies_collision

/-- info: 'Refine.Aggr.FixedTraversalControls.rangeClosed_join_missing_child_implies_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeClosed_join_missing_child_implies_collision

/-- info: 'Refine.Aggr.FixedTraversalControls.treeClosed_shape12_depth_one_implies_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeClosed_shape12_depth_one_implies_collision

/-- info: 'Refine.Aggr.FixedTraversalControls.treeClosed_shape12_missing_child_implies_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeClosed_shape12_missing_child_implies_collision

end Refine.Aggr.FixedTraversalControls
