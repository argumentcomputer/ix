import IxCCAiur.Compression.Refine.Aggr.FixedChildBridge
import IxCCAiur.Compression.Refine.Aggr.FixedRangeTree

/-! # Well-founded 19-shape fixed aggregation traversal with range composition

Relates selected byte nodes, one pinned 80-byte allowed blob, pinned key bytes,
entry indices, and child digests across all 19 aggregation shapes (`0..18`).

* Shapes `0–9`, `13–16`, and `18` descend into their recovered recursive child
  byte nodes and collect their whole-batch IxVM leaves (`LeafChildGates`).
* Shapes `10–11` form a well-founded range subtree (`RangeClosed`), composed
  bottom-up with `FixedRangeTree.leaf` and `FixedRangeTree.join` via
  `BoundClaim.unique`.
* Shape `12` descends into its range subtree and collapses it via
  `FixedRangeTree.result` into either an explicit BLAKE3 `Collision` among the
  exact hashed byte strings or a whole-batch IxVM leaf (`LeafChildGates`).
* Shape `17` records the observed external verifier call and dynamic-link parse,
  and descends into slot 1 when a bridge is requested.

No finite graph is declared complete arbitrarily: hitting depth `0`, a missing
observation, a digest mismatch, a bare interior range node (`10` or `11`) at a
whole-batch position, or a non-range node inside a range subtree is explicitly
refuted.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedTraversal

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.Aggr.Recursion (ByteNode)
open StarkWire CompressWrapPure AggregatePure WireBridge
open FixedAllowed (params)
open Refine.Range (Collision packDigest_inj stmtDigest)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Refine.Aggr.FixedChildBridge

/-! ## Static policy and executable release-key checker -/

/-- Proof-independent checks on the fixed aggregation program, the pinned IxVM
and aggregation keys, and the 80-byte allowed-program blob. -/
structure StaticPolicy (s : Source F) (kb vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (rootA rootV : Digest) (idxA idxV : Nat) (blob : List UInt8) : Prop where
  pins : checkKeys kA kV = true
  decA : decodeKey vkA = some kA
  decV : decodeKey kb = some kV
  rootA_eq : kA.preprocessedCommit = some #[rootA]
  rootV_eq : kV.preprocessedCommit = some #[rootV]
  code : FixedRangeExecution.check s = true
  checks : FixedVerifier.programChecks s kb tbl = true
  valid : FixedChild.checkKey kb = true
  table : FixedChild.tableFor kb = some tbl
  readSys : (readSystem (ofBytes kb.data.toList)).ok = 1
  kbSize : kb.size < 2 ^ 40
  vkASize : vkA.size < 2 ^ 40
  chkA : checkChildKey vkA 18 = true
  blobLen : blob.length = 80
  idxA_eq : (params blob).aggrIdx = idxA
  idxV_eq : (params blob).verifyIdx = idxV
  pinA : (params blob).selfVkDigest = keyDigest vkA.data.toList
  pinV : (params blob).ixvmVkDigest = keyDigest kb.data.toList

private def digestWordsEqB (a b : Digest32Words) : Bool :=
  digest32WordsEq a b == 1

private def oneCommitB (k : Key) : Bool :=
  match k.preprocessedCommit with
  | some ⟨[_]⟩ => true
  | _ => false

private theorem oneCommitB_spec {k : Key} (h : oneCommitB k = true) :
    ∃ r, k.preprocessedCommit = some #[r] := by
  unfold oneCommitB at h
  split at h
  · exact ⟨_, by assumption⟩
  · contradiction

private theorem digestWordsEqB_spec {a b : Digest32Words} (h : digestWordsEqB a b = true) :
    a = b := by
  unfold digestWordsEqB at h
  have h1 := beq_iff_eq.mp h
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold digest32WordsEq at h1
  split at h1
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Digest32Words.mk.injEq]
    omega
  · cases h1

/-- Fast 8-word digest of a `ByteArray` via `Address.blake3Pure`, provably equal
to `WireBridge.keyDigest b.data.toList` for every `ByteArray` below `2^64` bytes. -/
def blake3Words (b : ByteArray) : Digest32Words :=
  let ws := MultiStark.FixedIxvmKey.digestWords (_root_.Address.blake3Pure b).hash
  ⟨ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0,
   ws.getD 4 0, ws.getD 5 0, ws.getD 6 0, ws.getD 7 0⟩

theorem blake3Words_eq {b : ByteArray} (bound : b.size < 2 ^ 64) :
    blake3Words b = keyDigest b.data.toList := by
  have small (i : Fin 8) :
      Refine.Canon ((MultiStark.FixedIxvmKey.digestWords (_root_.Address.blake3Pure b).hash).getD i.val 0) :=
    (Ix.Cert.Aggr.digestWords_size_and_bound _).2 i
  have kcanon := keyDigest_canon b.data.toList
  have eqAt (i : Fin 8) (v : Nat) (hv : Refine.Canon v)
      (hval : (v : Ix.Cert.MultiStark.Fp) = digest8OfWords (keyDigest b.data.toList) i) :
      (MultiStark.FixedIxvmKey.digestWords (_root_.Address.blake3Pure b).hash).getD i.val 0 = v := by
    have same :
        (((MultiStark.FixedIxvmKey.digestWords (_root_.Address.blake3Pure b).hash).getD i.val 0 :
            Nat) : Ix.Cert.MultiStark.Fp) = (v : Ix.Cert.MultiStark.Fp) := by
      rw [Ix.Cert.Aggr.digestWords_eq_packDigest8, WireBridge.packDigest8_blake3Pure_eq b bound]
      exact hval.symm
    have h1 := congrArg ZMod.val same
    rwa [ZMod.val_natCast_of_lt (small i), ZMod.val_natCast_of_lt hv] at h1
  rcases hkd : keyDigest b.data.toList with ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩
  rw [hkd] at kcanon
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := kcanon
  unfold blake3Words
  simp only [Digest32Words.mk.injEq]
  exact ⟨eqAt 0 k0 c0 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 1 k1 c1 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 2 k2 c2 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 3 k3 c3 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 4 k4 c4 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 5 k5 c5 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 6 k6 c6 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList]),
    eqAt 7 k7 c7 (by simp [hkd, digest8OfWords, CompressWrapSpec.digest32WordsToList])⟩

/-- Executable checker for `StaticPolicy` on concrete key bytes, prepared
program source, entry indices, and 80-byte allowed-program blob. -/
def checkStaticPolicy (s : Source F) (kb vkA : ByteArray) (tbl : FlatIxvmTables)
    (idxA idxV : Nat) (blob : List UInt8) : Bool :=
  match decodeKey vkA, decodeKey kb with
  | some kA, some kV =>
      oneCommitB kA &&
      oneCommitB kV &&
      checkKeys kA kV &&
      FixedRangeExecution.check s &&
      FixedVerifier.programChecks s kb tbl &&
      FixedChild.checkKey kb &&
      (match FixedChild.tableFor kb with | some t => t == tbl | none => false) &&
      ((readSystem (ofBytes kb.data.toList)).ok == 1) &&
      decide (kb.size < 2 ^ 40) &&
      decide (vkA.size < 2 ^ 40) &&
      checkChildKey vkA 18 &&
      (blob.length == 80) &&
      ((params blob).aggrIdx == idxA) &&
      ((params blob).verifyIdx == idxV) &&
      digestWordsEqB (params blob).selfVkDigest (blake3Words vkA) &&
      digestWordsEqB (params blob).ixvmVkDigest (blake3Words kb)
  | _, _ => false

theorem checkStaticPolicy_spec {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {idxA idxV : Nat} {blob : List UInt8}
    (h : checkStaticPolicy s kb vkA tbl idxA idxV blob = true) :
    ∃ kA kV rootA rootV, StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob := by
  unfold checkStaticPolicy at h
  cases hA : decodeKey vkA with
  | none => simp [hA] at h
  | some kA =>
    cases hV : decodeKey kb with
    | none => simp [hA, hV] at h
    | some kV =>
      simp only [hA, hV, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcV⟩, pins⟩, code⟩, checks⟩, valid⟩, htbl⟩, rsys⟩, kbS⟩, vkS⟩,
        chkA⟩, blen⟩, iA⟩, iV⟩, pA⟩, pV⟩ := h
      obtain ⟨rA, hrA⟩ := oneCommitB_spec hcA
      obtain ⟨rV, hrV⟩ := oneCommitB_spec hcV
      cases ht : FixedChild.tableFor kb with
      | none => simp [ht] at htbl
      | some t =>
        simp only [ht, beq_iff_eq] at htbl
        subst t
        have hpinA := (digestWordsEqB_spec pA).trans (blake3Words_eq (by omega))
        have hpinV := (digestWordsEqB_spec pV).trans (blake3Words_eq (by omega))
        exact ⟨kA, kV, rA, rV, pins, hA, hV, hrA, hrV, code, checks, valid, ht, rsys,
          kbS, vkS, chkA, blen, iA, iV, hpinA, hpinV⟩

/-! ## Per-node observed execution and allowed-blob alignment -/

/-- One observed execution of `MultiStark::ix_aggr` at a byte node `n`, with
both public digests bound to `n.2.1` and the selected controller extracted. -/
structure NodeStep (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables)
    (idxA : Nat) (n : ByteNode) where
  ad : Digest32Words
  od : Digest32Words
  r : SourceValue F
  t : Heap F
  cs : List (Call F)
  claim : BoundClaim idxA n ad od
  obs : FixedRangeExecution.Observed s kb tbl ad od r t cs

/-- A deterministic partial map assigning at most one observed fixed execution
to each aggregate byte node. -/
abbrev StepMap (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) (idxA : Nat) :=
  (n : ByteNode) → Option (NodeStep s kb tbl idxA n)

/-- External verifier call and dynamic-link parse recorded by a Shape-17 node. -/
def ExternalCall (s : Source F) (od : Digest32Words) : Prop :=
  ∃ (o : List UInt8) (sys claim : SourceValue F) (m n : Heap F) (external : List (Call F)),
    od = keyDigest o ∧
    ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m claim n external ∧
    ∃ u v b vk entry ins outs opt calls,
      MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
      ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
        (.tuple [vk, entry, ins, outs, opt]) v calls

private theorem list_eq_of_ofBytes_eq : ∀ {xs ys : List UInt8},
    ofBytes xs = ofBytes ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [ofBytes, ByteList.cons.injEq] at h
    exact congrArg₂ List.cons (UInt8.ext h.1) (list_eq_of_ofBytes_eq h.2)

/-- Two byte lists with the same packed BLAKE3 digest are either equal or form
a concrete two-element collision. -/
theorem align_bytes {xs ys : List UInt8} (heq : keyDigest xs = keyDigest ys) :
    Collision [ofBytes xs, ofBytes ys] ∨ xs = ys := by
  by_cases h : xs = ys
  · exact .inr h
  · refine .inl ⟨ofBytes xs, by simp, ofBytes ys, by simp, ?_, packDigest_inj heq⟩
    intro he
    exact h (list_eq_of_ofBytes_eq he)

private theorem collision_mono {xs ys : List ByteList} (hsub : xs ⊆ ys)
    (hc : Collision xs) : Collision ys := by
  obtain ⟨a, ha, b, hb, hne, hhash⟩ := hc
  exact ⟨a, hsub ha, b, hsub hb, hne, hhash⟩

/-! ## Well-founded range subtree traversal (shapes 10 and 11) -/

section Traversal

variable {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
  {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}

/-- A well-founded range subtree rooted at `(n, od)` of depth at most `d`.
Every visited node must be present in `read`, match the allowed digest and
expected output digest, and execute shape `10` (range leaf) or shape `11`
(range join, descending strictly in `d` into both recovered recursive child
byte nodes). Any missing observation, digest mismatch, depth exhaustion, or
non-range shape is rejected. -/
def RangeClosed (read : StepMap s kb tbl idxA) (blob : List UInt8) :
    Nat → ByteNode → Digest32Words → Prop
  | 0, _, _ => False
  | d + 1, n, od =>
    ∃ step, read n = some step ∧ step.ad = keyDigest blob ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (shape : Nat) (m : Heap F) (calls : List (Call F)),
      blob'.length = 80 ∧ keyDigest blob = keyDigest blob' ∧
      shape < 19 ∧ calls ⊆ step.cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls ∧
      (blob' = blob →
        (shape = 10 ∧ FixedRangeExecution.Result kb tbl (params blob) (keyDigest blob) od 10) ∨
        (shape = 11 ∧ ∃ j : Refine.Range.JoinNode, od = stmtDigest j.outBytes ∧
          FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest j.leftBytes) ∧
          FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest j.rightBytes) ∧
          Refine.Range.JoinOk j j.leftBytes j.rightBytes ∧
          (∀ nL : ByteNode,
            BoundClaim idxA nL (keyDigest blob) (stmtDigest j.leftBytes) →
            nL.1 = vkA → RangeClosed read blob d nL (stmtDigest j.leftBytes)) ∧
          (∀ nR : ByteNode,
            BoundClaim idxA nR (keyDigest blob) (stmtDigest j.rightBytes) →
            nR.1 = vkA → RangeClosed read blob d nR (stmtDigest j.rightBytes))))

/-- Compose a well-founded range subtree (shapes `10–11`) into either a
concrete BLAKE3 collision among the actual hashed byte strings or a
`FixedRangeTree.Linked` witness matching `od`, along with every visited
recursive child node and execution trace. -/
theorem extract_range
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : RangeClosed (vkA := vkA) read blob d n od) :
    ∃ (hashed : List ByteList) (recNodes : List ByteNode) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision hashed ∨
        ((∃ out bytes, od = stmtDigest out ∧ bytes ⊆ hashed ∧
          FixedRangeTree.Linked kb tbl (params blob) (keyDigest blob) out bytes) ∧
         (∀ rn ∈ recNodes, ∃ od', RecursiveChildGates kA kV idxA vkA (keyDigest blob) od' rn))) := by
  induction d generalizing n od with
  | zero => exact False.elim hclosed
  | succ d ih =>
    obtain ⟨step, hread, -, -, blob', shape, m, calls, -, hdig, -, -, -, hbranch⟩ := hclosed
    rcases align_bytes hdig.symm with hcol | rfl
    · exact ⟨[ofBytes blob', ofBytes blob], [], [step.cs],
        fun cs hcs => by cases List.mem_singleton.mp hcs; exact ⟨n, step, hread, rfl⟩,
        .inl hcol⟩
    · rcases hbranch rfl with ⟨rfl, hres⟩ | ⟨rfl, j, hod, hL, hR, hjok, hclL, hclR⟩
      · obtain ⟨out, bytes, hout, hlink⟩ := FixedRangeTree.leaf hres
        refine ⟨bytes, [], [step.cs],
          fun cs hcs => by cases List.mem_singleton.mp hcs; exact ⟨n, step, hread, rfl⟩,
          .inr ⟨⟨out, bytes, hout, List.Subset.refl _, hlink⟩, fun _ hm => by cases hm⟩⟩
      · obtain ⟨nL, _, hclaimL, hrecL⟩ :=
          of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hL
        obtain ⟨nR, _, hclaimR, hrecR⟩ :=
          of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hR
        rcases hrecL with hcolL | hgatesL
        · exact ⟨[ofBytes nL.1.data.toList, ofBytes vkA.data.toList], [], [step.cs],
            fun cs hcs => by cases List.mem_singleton.mp hcs; exact ⟨n, step, hread, rfl⟩,
            .inl hcolL⟩
        rcases hrecR with hcolR | hgatesR
        · exact ⟨[ofBytes nR.1.data.toList, ofBytes vkA.data.toList], [nL], [step.cs],
            fun cs hcs => by cases List.mem_singleton.mp hcs; exact ⟨n, step, hread, rfl⟩,
            .inl hcolR⟩
        obtain ⟨hashL, recsL, trL, htrL, resL⟩ := ih (hclL nL hclaimL hgatesL.1)
        obtain ⟨hashR, recsR, trR, htrR, resR⟩ := ih (hclR nR hclaimR hgatesR.1)
        let allHash := j.leftBytes :: j.rightBytes :: j.outBytes :: (hashL ++ hashR)
        let allRecs := nL :: nR :: (recsL ++ recsR)
        let allTr := step.cs :: (trL ++ trR)
        have htrAll : ∀ cs ∈ allTr, ∃ m st, read m = some st ∧ st.cs = cs := by
          intro cs hcs
          rcases List.mem_cons.mp hcs with rfl | hrest
          · exact ⟨n, step, hread, rfl⟩
          · rcases List.mem_append.mp hrest with h1 | h2
            · exact htrL cs h1
            · exact htrR cs h2
        refine ⟨allHash, allRecs, allTr, htrAll, ?_⟩
        rcases resL with hcolL | ⟨⟨l, ls, hl, hsubL, hlinkL⟩, hgateRecsL⟩
        · exact .inl (collision_mono (fun x hx => by simp [allHash, hx]) hcolL)
        rcases resR with hcolR | ⟨⟨r, rs, hr, hsubR, hlinkR⟩, hgateRecsR⟩
        · exact .inl (collision_mono (fun x hx => by simp [allHash, hx]) hcolR)
        right
        refine ⟨⟨j.outBytes, j.leftBytes :: j.rightBytes :: j.outBytes :: (ls ++ rs), hod, ?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [allHash, List.mem_cons, List.mem_append] at hx ⊢
          rcases hx with rfl | rfl | rfl | h1 | h2
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl (hsubL h1))))
          · exact .inr (.inr (.inr (.inr (hsubR h2))))
        · exact .join hL hR { hjok with llink := hl, rlink := hr } hlinkL hlinkR
        · intro rn hrn
          rcases List.mem_cons.mp hrn with rfl | hrn
          · exact ⟨stmtDigest j.leftBytes, hgatesL⟩
          rcases List.mem_cons.mp hrn with rfl | hrn
          · exact ⟨stmtDigest j.rightBytes, hgatesR⟩
          rcases List.mem_append.mp hrn with h1 | h2
          · exact hgateRecsL rn h1
          · exact hgateRecsR rn h2

/-- Collapse a Shape-12 range root together with a `RangeClosed` proof of its
recursive child into either a concrete BLAKE3 collision or a whole-batch IxVM
leaf (`LeafChildGates`). -/
theorem rangeRoot_collapse
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {od : Digest32Words}
    (hroot : FixedRangeExecution.Result kb tbl (params blob) (keyDigest blob) od 12)
    (hsub : ∀ (bs : ByteList),
      FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest bs) →
      ∀ nSub : ByteNode,
        BoundClaim idxA nSub (keyDigest blob) (stmtDigest bs) →
        nSub.1 = vkA → RangeClosed (vkA := vkA) read blob d nSub (stmtDigest bs)) :
    ∃ (hashed : List ByteList) (recNodes : List ByteNode) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision hashed ∨
        ((∃ leafNode : ByteNode, LeafChildGates kA kV idxV kb od leafNode) ∧
         (∀ rn ∈ recNodes, ∃ od', RecursiveChildGates kA kV idxA vkA (keyDigest blob) od' rn))) := by
  obtain ⟨bs, p, pre, hchild, _, _, _, hcont⟩ :=
    FixedRangeTree.result P.valid P.table P.readSys P.kbSize hroot
  obtain ⟨nSub, _, hclaimSub, hrecSub⟩ :=
    of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
  rcases hrecSub with hcol | hgatesSub
  · exact ⟨[ofBytes nSub.1.data.toList, ofBytes vkA.data.toList], [], [],
      (fun _ hm => by cases hm), .inl hcol⟩
  obtain ⟨hashSub, recsSub, trSub, htrSub, resSub⟩ :=
    extract_range P (hsub bs hchild nSub hclaimSub hgatesSub.1)
  let allHash := bs :: ofBytes kb.data.toList :: ofBytes p :: hashSub
  refine ⟨allHash, nSub :: recsSub, trSub, htrSub, ?_⟩
  rcases resSub with hcolSub | ⟨⟨out, bytes, hout, hsubBytes, hlink⟩, hgateRecs⟩
  · exact .inl (collision_mono (fun x hx => by simp [allHash, hx]) hcolSub)
  rcases hcont hout hlink with hcolRoot | hleafChild
  · refine .inl (collision_mono (fun x hx => ?_) hcolRoot)
    simp only [allHash, List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | rfl | hm
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (hsubBytes hm)))
  · obtain ⟨_, leafNode, hleafGates⟩ := of_leaf P.pins P.decV P.rootV_eq P.idxV_eq hleafChild
    refine .inr ⟨⟨leafNode, hleafGates⟩, fun rn hrn => ?_⟩
    rcases List.mem_cons.mp hrn with rfl | hrn
    · exact ⟨stmtDigest bs, hgatesSub⟩
    · exact hgateRecs rn hrn

/-! ## Unified 19-shape fixed traversal (`TreeClosed` and `extract_tree`) -/

/-- Helper specifying how a single child slot (`recursive : Bool`, digest `cd`)
closes against `RecTarget`: an IxVM leaf terminates immediately; a recursive
slot must satisfy `RecTarget` for any recovered `vkA`-keyed child node matching `cd`. -/
def SlotClosed (kb : ByteArray) (idxA : Nat) (vkA : ByteArray) (blob : List UInt8)
    (RecTarget : ByteNode → Digest32Words → Prop)
    (recursive : Bool) (cd : Digest32Words) : Prop :=
  FixedParent.Child kb (params blob) (keyDigest blob) recursive cd ∧
  (recursive = true →
    ∀ c : ByteNode, BoundClaim idxA c (keyDigest blob) cd → c.1 = vkA → RecTarget c cd)

/-- Well-founded 19-shape traversal closure at depth `d` for root `(n, od)`.
Covers:
* Shapes `0–1` (wraps), `2–9` (pairs & structural pairs),
* Shape `12` (range root descending into `RangeClosed` for shapes `10–11`),
* Shapes `13–16`, `18` (binding discharge, cross-binding, catalog, eval),
* Shape `17` (dynamic link external call + optional bridge slot).

Bare range interior nodes (`10` and `11`) are rejected at top-level aggregate
positions, as are depth `0`, missing observations, and digest mismatches. -/
def TreeClosed (read : StepMap s kb tbl idxA) (vkA : ByteArray) (blob : List UInt8) :
    Nat → ByteNode → Digest32Words → Prop
  | 0, _, _ => False
  | d + 1, n, od =>
    let next := TreeClosed read vkA blob d
    ∃ step, read n = some step ∧ step.ad = keyDigest blob ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (shape : Nat) (m : Heap F) (calls : List (Call F)),
      blob'.length = 80 ∧ keyDigest blob = keyDigest blob' ∧
      shape < 19 ∧ calls ⊆ step.cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls ∧
      (blob' = blob →
        match shape with
        | 0 => SlotClosed kb idxA vkA blob next false od
        | 1 => SlotClosed kb idxA vkA blob next true od
        | 2 | 6 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next false (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next false (keyDigest r) ∧
            (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
            (FixedPair.context o).ok = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
        | 3 | 7 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next false (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next true (keyDigest r) ∧
            (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
            (FixedPair.context o).ok = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
        | 4 | 8 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next true (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next false (keyDigest r) ∧
            (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
            (FixedPair.context o).ok = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
        | 5 | 9 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next true (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next true (keyDigest r) ∧
            (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
            (FixedPair.context o).ok = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
            aggrAssertSameContextBase (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
        | 12 =>
          FixedRangeExecution.Result kb tbl (params blob) (keyDigest blob) od 12 ∧
          (∀ bs : ByteList,
            FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest bs) →
            ∀ nSub : ByteNode,
              BoundClaim idxA nSub (keyDigest blob) (stmtDigest bs) →
              nSub.1 = vkA → RangeClosed (vkA := vkA) read blob d nSub (stmtDigest bs))
        | 13 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next false (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next false (keyDigest r)
        | 14 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next true (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next false (keyDigest r)
        | 15 | 16 =>
          ∃ l r o : List UInt8, od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next true (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next true (keyDigest r)
        | 17 =>
          ∃ (o : List UInt8) (sys claim : SourceValue F) (m' n' : Heap F) (ext : List (Call F)),
            od = keyDigest o ∧
            ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m' claim n' ext ∧
            ∃ (u v : Heap F) (b vk entry ins outs opt : SourceValue F) (cs' : List (Call F)),
              MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
              ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
                (.tuple [vk, entry, ins, outs, opt]) v cs' ∧
              (opt = .construct "Aggregation::AggrOptBridge" "NoBridge" [] ∨
                ((∃ spec binding target codec cert,
                  opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
                    [spec, binding, target, codec, cert]) ∧
                  ∃ (kind : Bool) (bytes : List UInt8),
                    SlotClosed kb idxA vkA blob next kind (keyDigest bytes)))
        | 18 =>
          ∃ (lb rb : Bool) (l r o : List UInt8), od = keyDigest o ∧
            SlotClosed kb idxA vkA blob next lb (keyDigest l) ∧
            SlotClosed kb idxA vkA blob next rb (keyDigest r)
        | _ => False)

/-- Collected outputs of a completed 19-shape fixed traversal: every concrete
hashed byte string (for collision tracking), every reached IxVM leaf (including
assembled Shape-12 range roots), every visited recursive child node, every
Shape-17 external verifier digest, and every visited node's call trace. -/
structure TreeSummary (s : Source F) where
  hashed : List ByteList
  leaves : List (Digest32Words × ByteNode)
  recNodes : List ByteNode
  externals : List Digest32Words
  traces : List (List (Call F))

/-- Validity of a `TreeSummary` under `StaticPolicy`: every leaf satisfies
`LeafChildGates`, every recursive child satisfies `RecursiveChildGates`, and
every recorded Shape-17 external digest has an `ExternalCall` witness. -/
def TreeSummaryValid (s : Source F) (kb vkA : ByteArray) (kA kV : Key)
    (idxA idxV : Nat) (blob : List UInt8) (sum : TreeSummary s) : Prop :=
  (∀ lf ∈ sum.leaves, LeafChildGates kA kV idxV kb lf.1 lf.2) ∧
  (∀ rn ∈ sum.recNodes, ∃ od', RecursiveChildGates kA kV idxA vkA (keyDigest blob) od' rn) ∧
  (∀ ex ∈ sum.externals, ExternalCall s ex)

private theorem combine_summaries
    {sum1 sum2 : TreeSummary s}
    {read : StepMap s kb tbl idxA}
    (htr1 : ∀ cs ∈ sum1.traces, ∃ m st, read m = some st ∧ st.cs = cs)
    (htr2 : ∀ cs ∈ sum2.traces, ∃ m st, read m = some st ∧ st.cs = cs)
    (hres1 : Collision sum1.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum1)
    (hres2 : Collision sum2.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum2)
    (extraTrace : List (Call F)) (hExtra : ∃ m st, read m = some st ∧ st.cs = extraTrace) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (Collision sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) := by
  let sum : TreeSummary s := {
    hashed := sum1.hashed ++ sum2.hashed
    leaves := sum1.leaves ++ sum2.leaves
    recNodes := sum1.recNodes ++ sum2.recNodes
    externals := sum1.externals ++ sum2.externals
    traces := extraTrace :: (sum1.traces ++ sum2.traces)
  }
  refine ⟨sum, ?_, ?_⟩
  · intro cs hcs
    rcases List.mem_cons.mp hcs with rfl | hrest
    · exact hExtra
    · rcases List.mem_append.mp hrest with h1 | h2
      · exact htr1 cs h1
      · exact htr2 cs h2
  · rcases hres1 with hc1 | hv1
    · exact .inl (collision_mono (fun x hx => List.mem_append_left _ hx) hc1)
    rcases hres2 with hc2 | hv2
    · exact .inl (collision_mono (fun x hx => List.mem_append_right _ hx) hc2)
    refine .inr ⟨fun lf hlf => ?_, fun rn hrn => ?_, fun ex hex => ?_⟩
    · rcases List.mem_append.mp hlf with h1 | h2
      · exact hv1.1 lf h1
      · exact hv2.1 lf h2
    · rcases List.mem_append.mp hrn with h1 | h2
      · exact hv1.2.1 rn h1
      · exact hv2.2.1 rn h2
    · rcases List.mem_append.mp hex with h1 | h2
      · exact hv1.2.2 ex h1
      · exact hv2.2.2 ex h2

private theorem extract_slot
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {recB : Bool} {cd : Digest32Words}
    (ih : ∀ {n' od'}, TreeClosed (kb := kb) read vkA blob d n' od' →
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
        (Collision sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum))
    (hslot : SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) recB cd) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (Collision sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) := by
  obtain ⟨hchild, hrec⟩ := hslot
  cases recB with
  | false =>
    obtain ⟨_, leafNode, hgates⟩ := of_leaf P.pins P.decV P.rootV_eq P.idxV_eq hchild
    exact ⟨⟨[], [(cd, leafNode)], [], [], []⟩, (fun _ hm => by cases hm),
      .inr ⟨(fun lf hlf => by cases List.mem_singleton.mp hlf; exact hgates),
            (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩⟩
  | true =>
    obtain ⟨cNode, _, hclaim, hbr⟩ :=
      of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
    rcases hbr with hcol | hgates
    · exact ⟨⟨[ofBytes cNode.1.data.toList, ofBytes vkA.data.toList], [], [], [], []⟩,
        (fun _ hm => by cases hm), .inl hcol⟩
    · obtain ⟨sum, htr, hres⟩ := ih (hrec rfl cNode hclaim hgates.1)
      refine ⟨{ sum with recNodes := cNode :: sum.recNodes }, htr, ?_⟩
      rcases hres with hcol | hv
      · exact .inl hcol
      · refine .inr ⟨hv.1, fun rn hrn => ?_, hv.2.2⟩
        rcases List.mem_cons.mp hrn with rfl | hrn
        · exact ⟨cd, hgates⟩
        · exact hv.2.1 rn hrn

/-- **Main 19-shape well-founded fixed extraction.**
From `StaticPolicy` and a depth-bounded `TreeClosed` witness on `read`, recover
a concrete `TreeSummary` whose call traces all come from `read`, such that
either there is an explicit BLAKE3 `Collision` among the exact hashed bytes
(`sum.hashed`) or every reached IxVM leaf (including Shape-12 assembled range
roots), recursive child, and Shape-17 external link satisfies its deterministic
verifier gate. -/
theorem extract_tree
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) := by
  induction d generalizing n od with
  | zero => exact False.elim hclosed
  | succ d ih =>
    obtain ⟨step, hread, -, -, blob', shape, m, calls, -, hdig, hlt, -, -, hbranch⟩ := hclosed
    have hSelf : ∃ m st, read m = some st ∧ st.cs = step.cs := ⟨n, step, hread, rfl⟩
    rcases align_bytes hdig with hcol | hEq
    · exact ⟨⟨[ofBytes blob, ofBytes blob'], [], [], [], [step.cs]⟩,
        (fun cs hcs => by cases List.mem_singleton.mp hcs; exact hSelf), .inl hcol⟩
    · subst blob'
      have hb := hbranch rfl
      have addSelf : ∀ {sum : TreeSummary s},
          (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) →
          (Collision sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) →
          ∃ sum' : TreeSummary s,
            (∀ cs ∈ sum'.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
            (Collision sum'.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum') := by
        intro sum htr hres
        refine ⟨{ sum with traces := step.cs :: sum.traces }, fun cs hcs => ?_, hres⟩
        rcases List.mem_cons.mp hcs with rfl | hrest
        · exact hSelf
        · exact htr cs hrest
      have handlePair : ∀ {lb rb : Bool} {l r : List UInt8},
          SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) lb (keyDigest l) →
          SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) rb (keyDigest r) →
          ∃ sum : TreeSummary s,
            (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
            (Collision sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) := by
        intro lb rb l r hl hr
        obtain ⟨s1, htr1, hres1⟩ := extract_slot P ih hl
        obtain ⟨s2, htr2, hres2⟩ := extract_slot P ih hr
        exact combine_summaries htr1 htr2 hres1 hres2 step.cs hSelf
      interval_cases shape
      · -- Shape 0: wrap leaf
        obtain ⟨sum, htr, hres⟩ := extract_slot P ih hb
        exact addSelf htr hres
      · -- Shape 1: wrap recursive
        obtain ⟨sum, htr, hres⟩ := extract_slot P ih hb
        exact addSelf htr hres
      · -- Shape 2: pair (leaf, leaf)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 3: pair (leaf, rec)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 4: pair (rec, leaf)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 5: pair (rec, rec)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 6: structural pair (leaf, leaf)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 7: structural pair (leaf, rec)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 8: structural pair (rec, leaf)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 9: structural pair (rec, rec)
        obtain ⟨l, r, _, _, hl, hr, _⟩ := hb; exact handlePair hl hr
      · -- Shape 10: bare range leaf rejected at top level
        exact False.elim hb
      · -- Shape 11: bare range join rejected at top level
        exact False.elim hb
      · -- Shape 12: range root collapsed via FixedRangeTree.result
        obtain ⟨hroot, hsub⟩ := hb
        obtain ⟨hashed, recs, trs, htr, hres⟩ := rangeRoot_collapse P hroot hsub
        rcases hres with hcol | ⟨⟨leafNode, hleaf⟩, hrecs⟩
        · refine ⟨⟨hashed, [], recs, [], step.cs :: trs⟩, ?_, .inl hcol⟩
          intro cs hcs
          rcases List.mem_cons.mp hcs with rfl | hrest
          · exact hSelf
          · exact htr cs hrest
        · refine ⟨⟨hashed, [(od, leafNode)], recs, [], step.cs :: trs⟩, ?_,
            .inr ⟨fun lf hlf => by cases List.mem_singleton.mp hlf; exact hleaf,
                  hrecs, fun _ hm => by cases hm⟩⟩
          intro cs hcs
          rcases List.mem_cons.mp hcs with rfl | hrest
          · exact hSelf
          · exact htr cs hrest
      · -- Shape 13: discharge (leaf, leaf)
        obtain ⟨l, r, _, _, hl, hr⟩ := hb; exact handlePair hl hr
      · -- Shape 14: discharge (rec, leaf)
        obtain ⟨l, r, _, _, hl, hr⟩ := hb; exact handlePair hl hr
      · -- Shape 15: cross binding (rec, rec)
        obtain ⟨l, r, _, _, hl, hr⟩ := hb; exact handlePair hl hr
      · -- Shape 16: catalog join (rec, rec)
        obtain ⟨l, r, _, _, hl, hr⟩ := hb; exact handlePair hl hr
      · -- Shape 17: dynamic link (external verifier + optional bridge)
        obtain ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
          hstr, hparse, hbridge⟩ := hb
        have hext : ExternalCall s od :=
          ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
            hstr, hparse⟩
        rcases hbridge with _ | ⟨_, kind, bytes, hslot⟩
        · exact ⟨⟨[], [], [], [od], [step.cs]⟩,
            (fun cs hcs => by cases List.mem_singleton.mp hcs; exact hSelf),
            .inr ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm),
                  (fun ex hex => by cases List.mem_singleton.mp hex; exact hext)⟩⟩
        · obtain ⟨sum, htr, hres⟩ := extract_slot P ih hslot
          refine ⟨{ sum with externals := od :: sum.externals, traces := step.cs :: sum.traces },
            fun cs hcs => ?_, ?_⟩
          · rcases List.mem_cons.mp hcs with rfl | hrest
            · exact hSelf
            · exact htr cs hrest
          · rcases hres with hcol | hv
            · exact .inl hcol
            · refine .inr ⟨hv.1, hv.2.1, fun ex hex => ?_⟩
              rcases List.mem_cons.mp hex with rfl | hex
              · exact hext
              · exact hv.2.2 ex hex
      · -- Shape 18: eval discharge (arbitrary left/right kinds)
        obtain ⟨lb, rb, l, r, _, _, hl, hr⟩ := hb; exact handlePair hl hr

/-! ## Negative controls on the traversal -/

/-- Depth zero cannot close an aggregate node (rejects truncated traces). -/
theorem not_treeClosed_zero (read : StepMap s kb tbl idxA) (vkA : ByteArray)
    (blob : List UInt8) (n : ByteNode) (od : Digest32Words) :
    ¬ TreeClosed (kb := kb) read vkA blob 0 n od :=
  fun h => h

/-- A missing observation in `read` cannot close at any depth. -/
theorem not_treeClosed_missing {read : StepMap s kb tbl idxA} {d : Nat}
    {n : ByteNode} {od : Digest32Words} (hnone : read n = none) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step, hsome, _⟩
    rw [hnone] at hsome
    cases hsome

/-- A digest mismatch between `read n` and the requested output digest is rejected. -/
theorem not_treeClosed_digest_mismatch {read : StepMap s kb tbl idxA} {d : Nat}
    {n : ByteNode} {od : Digest32Words} {step : NodeStep s kb tbl idxA n}
    (hsome : read n = some step) (hne : step.od ≠ od) :
    ¬ TreeClosed (kb := kb) read vkA blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hsome', -, hod, _⟩
    cases Option.some.inj (hsome.symm.trans hsome')
    exact hne hod

/-- Depth zero cannot close a range subtree. -/
theorem not_rangeClosed_zero (read : StepMap s kb tbl idxA) (blob : List UInt8)
    (n : ByteNode) (od : Digest32Words) :
    ¬ RangeClosed (vkA := vkA) read blob 0 n od :=
  fun h => h

/-- A missing range node cannot close at any depth. -/
theorem not_rangeClosed_missing {read : StepMap s kb tbl idxA} {d : Nat}
    {n : ByteNode} {od : Digest32Words} (hnone : read n = none) :
    ¬ RangeClosed (vkA := vkA) read blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step, hsome, _⟩
    rw [hnone] at hsome
    cases hsome

/-- A range digest mismatch is rejected. -/
theorem not_rangeClosed_digest_mismatch {read : StepMap s kb tbl idxA} {d : Nat}
    {n : ByteNode} {od : Digest32Words} {step : NodeStep s kb tbl idxA n}
    (hsome : read n = some step) (hne : step.od ≠ od) :
    ¬ RangeClosed (vkA := vkA) read blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    rintro ⟨step', hsome', -, hod, _⟩
    cases Option.some.inj (hsome.symm.trans hsome')
    exact hne hod

/-- Construct `RangeClosed` at depth `d + 1` directly from an observed execution
`read n = some step` whose selected shape is `10` (leaf) or `11` (join with
both recovered recursive children range-closed at depth `d`). -/
theorem rangeClosed_of_obs {read : StepMap s kb tbl idxA} {d : Nat}
    {n : ByteNode} {od : Digest32Words} {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step) (had : step.ad = keyDigest blob) (hod : step.od = od)
    (hchildren : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob →
      (shape = 10 ∨ shape = 11) ∧
      (shape = 11 → ∀ j : Refine.Range.JoinNode,
        od = stmtDigest j.outBytes →
        FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest j.leftBytes) →
        FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest j.rightBytes) →
        (∀ nL : ByteNode,
          BoundClaim idxA nL (keyDigest blob) (stmtDigest j.leftBytes) →
          nL.1 = vkA → RangeClosed (vkA := vkA) read blob d nL (stmtDigest j.leftBytes)) ∧
        (∀ nR : ByteNode,
          BoundClaim idxA nR (keyDigest blob) (stmtDigest j.rightBytes) →
          nR.1 = vkA → RangeClosed (vkA := vkA) read blob d nR (stmtDigest j.rightBytes)))) :
    RangeClosed (vkA := vkA) read blob (d + 1) n od := by
  have hobs := step.obs
  rw [had, hod] at hobs
  obtain ⟨blob', hlen, hdig, -, -, shape, m, calls, hlt, hsub, -, hfn, -, hranges, -⟩ := hobs
  refine ⟨step, hread, had, hod, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, ?_⟩
  intro hEq
  subst blob'
  obtain ⟨hshape, hjoin⟩ := hchildren hlen hdig hlt hsub hfn rfl
  rcases hshape with rfl | rfl
  · exact .inl ⟨rfl, hranges (by omega) (by omega)⟩
  · obtain ⟨j, hjo, hL, hR, hjok⟩ := hranges (by omega) (by omega)
    obtain ⟨hclL, hclR⟩ := hjoin rfl j hjo hL hR
    exact .inr ⟨rfl, j, hjo, hL, hR, hjok, hclL, hclR⟩

/-- Construct `TreeClosed` at depth `d + 1` directly from an observed execution
`read n = some step` whose selected shape is not a bare interior range shape
(`shape ≠ 10 ∧ shape ≠ 11`), whenever every recovered recursive child closes at
depth `d` (with `RangeClosed` for a Shape-12 child and `TreeClosed` otherwise). -/
theorem treeClosed_of_obs {read : StepMap s kb tbl idxA} {d : Nat}
    {n : ByteNode} {od : Digest32Words} {step : NodeStep s kb tbl idxA n}
    (hread : read n = some step) (had : step.ad = keyDigest blob) (hod : step.od = od)
    (hnotRange : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape ≠ 10 ∧ shape ≠ 11)
    (hrecWhole : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape ≠ 12 →
      ∀ {cd : Digest32Words} {c : ByteNode},
        FixedParent.Child kb (params blob) (keyDigest blob) true cd →
        BoundClaim idxA c (keyDigest blob) cd → c.1 = vkA →
        TreeClosed (kb := kb) read vkA blob d c cd)
    (hrecRange : ∀ {blob' : List UInt8} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name 12) (FixedEntry.args 12 blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob →
      ∀ {bs : ByteList} {nSub : ByteNode},
        FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest bs) →
        BoundClaim idxA nSub (keyDigest blob) (stmtDigest bs) → nSub.1 = vkA →
        RangeClosed (vkA := vkA) read blob d nSub (stmtDigest bs)) :
    TreeClosed (kb := kb) read vkA blob (d + 1) n od := by
  have hobs := step.obs
  rw [had, hod] at hobs
  obtain ⟨blob', hlen, hdig, -, -, shape, m, calls, hlt, hsub, -, hfn, hwhole, hranges, hbind⟩ := hobs
  refine ⟨step, hread, had, hod, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, ?_⟩
  intro hEq
  subst blob'
  have hnr := hnotRange hlen hdig hlt hsub hfn rfl
  have mkSlot : ∀ (hne12 : shape ≠ 12) (recB : Bool) (cd : Digest32Words),
      FixedParent.Child kb (params blob) (keyDigest blob) recB cd →
      SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) recB cd := by
    intro hne12 recB cd hc
    refine ⟨hc, fun hr c hcl hk => ?_⟩
    subst hr
    exact hrecWhole hlen hdig hlt hsub hfn rfl hne12 hc hcl hk
  interval_cases shape
  · exact mkSlot (by decide) false od (hwhole (by omega))
  · exact mkSlot (by decide) true od (hwhole (by omega))
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) false _ hl, mkSlot (by decide) false _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) false _ hl, mkSlot (by decide) true _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) false _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) true _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) false _ hl, mkSlot (by decide) false _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) false _ hl, mkSlot (by decide) true _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) false _ hr, ctx⟩
  · obtain ⟨l, r, o, ho, hl, hr, ctx⟩ := hwhole (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) true _ hr, ctx⟩
  · exact (hnr.1 rfl).elim
  · exact (hnr.2 rfl).elim
  · exact ⟨hranges (by omega) (by omega),
      fun bs hc nSub hcl hk => hrecRange hlen hdig hsub hfn rfl hc hcl hk⟩
  · obtain ⟨l, r, o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) false _ hl, mkSlot (by decide) false _ hr⟩
  · obtain ⟨l, r, o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) false _ hr⟩
  · obtain ⟨l, r, o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) true _ hr⟩
  · obtain ⟨l, r, o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨l, r, o, ho, mkSlot (by decide) true _ hl, mkSlot (by decide) true _ hr⟩
  · obtain ⟨o, sys, claim, m', n', ext, ho, hver, -, u, v, b, vk, entry, ins, outs, opt, cs',
      hstr, hparse, -, hbr⟩ := hbind (by omega)
    refine ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
      hstr, hparse, ?_⟩
    rcases hbr with hno | ⟨hsome, kind, bytes, hch⟩
    · exact .inl hno
    · exact .inr ⟨hsome, kind, bytes, mkSlot (by decide) kind _ hch⟩
  · obtain ⟨lb, rb, l, r, o, ho, hl, hr⟩ := hbind (by omega)
    exact ⟨lb, rb, l, r, o, ho, mkSlot (by decide) lb _ hl, mkSlot (by decide) rb _ hr⟩

end Traversal

/-- info: 'Refine.Aggr.FixedTraversal.checkStaticPolicy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticPolicy_spec

/-- info: 'Refine.Aggr.FixedTraversal.extract_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_range

/-- info: 'Refine.Aggr.FixedTraversal.rangeRoot_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeRoot_collapse

/-- info: 'Refine.Aggr.FixedTraversal.extract_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_tree

/-- info: 'Refine.Aggr.FixedTraversal.rangeClosed_of_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeClosed_of_obs

/-- info: 'Refine.Aggr.FixedTraversal.treeClosed_of_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeClosed_of_obs

/-- info: 'Refine.Aggr.FixedTraversal.not_treeClosed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_zero

/-- info: 'Refine.Aggr.FixedTraversal.not_treeClosed_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_missing

/-- info: 'Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeClosed_digest_mismatch

end Refine.Aggr.FixedTraversal
