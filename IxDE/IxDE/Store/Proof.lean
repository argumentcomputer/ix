import IxDE.PreIxon.Proof
import IxDE.Store.Core
import IxDE.Store.WorkspaceRevision

/-!
# `IxDE.Store.Proof` — Machine-Checked Soundness & Indexed-Equivalence Proofs for `IxDE.Store`

Proves (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`):
1. **Exact 3-way semantic merge algebraic laws (`64 B` `B2M16`):**
   `mergeTreeValue_self`, `mergeTreeValue_left_unchanged`, `mergeTreeValue_right_unchanged`,
   `mergeTreeValue_divergent_conflict`.
2. **Exact Spec ↔ Fast `Std.HashMap` Index Equivalence:**
   `semTreeIndexOf_getElem?_eq_treeLookup`, `mergeSemTreesIndexedByNames_eq_spec`,
   `diffSemTreesIndexedByNames_eq_spec`,
   `workspaceMapOfList_getElem?_eq_findWorkspaceList`, `bookmarkMapOfList_getElem?_eq_findBookmarkList`.
3. **JJ `changeId` stability, predecessor tracking, and `OpLog` growth across `amendCommitTree`:**
   `amendCommitTree_preserves_changeId`, `amendCommitTree_records_predecessor`,
   `amendCommitTree_advances_oplog`.
4. **Exact Operation-Log `undoOp` restoration theorem (both canonical lists AND O(1) `HashMap`s):**
   `undoOp_restores_prev_state`.
5. **`WorkspaceRevision` (`E9 0A`) header & fail-closed rejection theorems.**
6. **`513 B` `B2M16` `Ix.Margin` size bound & inclusion verification theorems.**
7. **Non-vacuity `#guard` workflow witness + standard-axiom `#guard_msgs in #print axioms` fences.**
-/

set_option autoImplicit false

namespace IxDE.Store

open IxDE.PreIxon

/-! ## 1. Exact 3-Way Semantic Merge Algebraic Laws (`64 B` `B2M16` `Address`) -/

/-- Identical or α-equivalent edits on both branches NEVER produce a conflict. -/
theorem mergeTreeValue_self (base x : Option TreeValue) :
    mergeTreeValue base x x = x := by
  unfold mergeTreeValue
  simp

/-- When the left branch did not modify a declaration, 3-way merge cleanly takes the right branch. -/
theorem mergeTreeValue_left_unchanged (base right : Option TreeValue) :
    mergeTreeValue base base right = right := by
  unfold mergeTreeValue
  by_cases h : base = right
  · subst h; simp
  · simp [h]

/-- When the right branch did not modify a declaration, 3-way merge cleanly takes the left branch. -/
theorem mergeTreeValue_right_unchanged (base left : Option TreeValue) :
    mergeTreeValue base left base = left := by
  unfold mergeTreeValue
  by_cases h : left = base
  · subst h; simp
  · simp [h]

/-- Genuinely divergent edits (`l ≠ r`, `l ≠ b`, `r ≠ b`) produce a first-class conflict
    retaining both `64 B` `B2M16` sides (`dedupSortAddrs [l, r]`) and the common base. -/
theorem mergeTreeValue_divergent_conflict (b l r : Address)
    (hlr : l ≠ r) (hlb : l ≠ b) (hrb : r ≠ b) :
    mergeTreeValue (some (.resolved b)) (some (.resolved l)) (some (.resolved r)) =
    some (.conflict (some b) (dedupSortAddrs [l, r])) := by
  unfold mergeTreeValue
  simp [hlr, hlb, hrb, collectSidesFromOptVal, baseHashOfOptVal]

/-! ## 2. Exact Spec ↔ Fast `Std.HashMap` Index Equivalence Proofs -/

private theorem treeLookup_eq_none_of_not_mem (entries : List SemTreeEntry) (k : String)
    (h : k ∉ entries.map (·.name)) : treeLookup entries k = none := by
  induction entries with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (x.name == k) = false := beq_false_of_ne (Ne.symm h.1)
    change (if (x.name == k) = true then some x.val else treeLookup xs k) = none
    rw [hne]
    exact ih h.2

private theorem foldl_insert_tree_getElem? (m : Std.HashMap String TreeValue)
    (entries : List SemTreeEntry) (hnd : (entries.map (·.name)).Nodup) (k : String) :
    (entries.foldl (fun acc e => acc.insert e.name e.val) m)[k]? =
      match treeLookup entries k with
      | some v => some v
      | none => m[k]? := by
  induction entries generalizing m with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotin, hndRest⟩
    simp only [List.foldl_cons]
    rw [ih (m.insert e.name e.val) hndRest]
    change (match treeLookup rest k with | some v => some v | none => (m.insert e.name e.val)[k]?) =
      match (if (e.name == k) = true then some e.val else treeLookup rest k) with
      | some v => some v
      | none => m[k]?
    by_cases hke : e.name = k
    · subst hke
      have hnone := treeLookup_eq_none_of_not_mem rest e.name hnotin
      rw [hnone]
      simp
    · have hne : (e.name == k) = false := beq_false_of_ne hke
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases treeLookup rest k with
      | some v => rfl
      | none => simp [Std.HashMap.getElem?_insert, hne]

/-- **Indexed-vs-Spec Equivalence for `SemTree`:** for any duplicate-free `SemTree`,
    O(1) `Std.HashMap` lookup in `semTreeIndexOf entries` is bit-for-bit identical
    to the linear `treeLookup entries` specification! -/
theorem semTreeIndexOf_getElem?_eq_treeLookup (entries : List SemTreeEntry)
    (hnd : (entries.map (·.name)).Nodup) (k : String) :
    (semTreeIndexOf entries)[k]? = treeLookup entries k := by
  unfold semTreeIndexOf
  rw [foldl_insert_tree_getElem? _ entries hnd k]
  cases treeLookup entries k <;> simp

/-- **Indexed-vs-Spec Equivalence for 3-Way Semantic Merge:** for any duplicate-free
    `base`, `left`, and `right` trees and any name list `names`, fast O(1)-indexed
    `mergeSemTreesIndexedByNames` produces the EXACT same output as `mergeSemTreesByNames`. -/
theorem mergeSemTreesIndexedByNames_eq_spec
    (base left right : List SemTreeEntry)
    (hb : (base.map (·.name)).Nodup)
    (hl : (left.map (·.name)).Nodup)
    (hr : (right.map (·.name)).Nodup)
    (names : List String) :
    mergeSemTreesIndexedByNames (semTreeIndexOf base) (semTreeIndexOf left)
      (semTreeIndexOf right) names =
    mergeSemTreesByNames base left right names := by
  induction names with
  | nil => rfl
  | cons nm rest ih =>
    simp only [mergeSemTreesIndexedByNames, mergeSemTreesByNames, ih,
      semTreeIndexOf_getElem?_eq_treeLookup base hb nm,
      semTreeIndexOf_getElem?_eq_treeLookup left hl nm,
      semTreeIndexOf_getElem?_eq_treeLookup right hr nm]

/-- **Indexed-vs-Spec Equivalence for Semantic Diff:** O(1)-indexed `diffSemTreesIndexedByNames`
    agrees identically with `diffSemTreesByNames` on all duplicate-free trees. -/
theorem diffSemTreesIndexedByNames_eq_spec
    (oldTree newTree : List SemTreeEntry)
    (ho : (oldTree.map (·.name)).Nodup)
    (hn : (newTree.map (·.name)).Nodup)
    (names : List String) :
    diffSemTreesIndexedByNames (semTreeIndexOf oldTree) (semTreeIndexOf newTree) names =
    diffSemTreesByNames oldTree newTree names := by
  induction names with
  | nil => rfl
  | cons nm rest ih =>
    simp only [diffSemTreesIndexedByNames, diffSemTreesByNames, ih,
      semTreeIndexOf_getElem?_eq_treeLookup oldTree ho nm,
      semTreeIndexOf_getElem?_eq_treeLookup newTree hn nm]

private theorem findWorkspaceList_eq_none_of_not_mem (ws : List Workspace) (k : String)
    (h : k ∉ ws.map (·.name)) : findWorkspaceList ws k = none := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (x.name == k) = false := beq_false_of_ne (Ne.symm h.1)
    change (if (x.name == k) = true then some x else findWorkspaceList xs k) = none
    rw [hne]
    exact ih h.2

private theorem foldl_insert_ws_getElem? (m : Std.HashMap String Address)
    (ws : List Workspace) (hnd : (ws.map (·.name)).Nodup) (k : String) :
    (ws.foldl (fun acc w => acc.insert w.name w.wcCommitId) m)[k]? =
      match findWorkspaceList ws k with
      | some w => some w.wcCommitId
      | none => m[k]? := by
  induction ws generalizing m with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotin, hndRest⟩
    simp only [List.foldl_cons]
    rw [ih (m.insert w.name w.wcCommitId) hndRest]
    change (match findWorkspaceList rest k with
            | some w => some w.wcCommitId
            | none => (m.insert w.name w.wcCommitId)[k]?) =
      match (if (w.name == k) = true then some w else findWorkspaceList rest k) with
      | some w => some w.wcCommitId
      | none => m[k]?
    by_cases hkw : w.name = k
    · subst hkw
      have hnone := findWorkspaceList_eq_none_of_not_mem rest w.name hnotin
      rw [hnone]
      simp
    · have hne : (w.name == k) = false := beq_false_of_ne hkw
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases findWorkspaceList rest k with
      | some w' => rfl
      | none => simp [Std.HashMap.getElem?_insert, hne]

theorem workspaceMapOfList_getElem?_eq_findWorkspaceList
    (ws : List Workspace) (hnd : (ws.map (·.name)).Nodup) (k : String) :
    (workspaceMapOfList ws)[k]? = (findWorkspaceList ws k).map (·.wcCommitId) := by
  unfold workspaceMapOfList
  rw [foldl_insert_ws_getElem? _ ws hnd k]
  cases findWorkspaceList ws k <;> simp

private theorem findBookmarkList_eq_none_of_not_mem (bms : List Bookmark) (k : String)
    (h : k ∉ bms.map (·.name)) : findBookmarkList bms k = none := by
  induction bms with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (x.name == k) = false := beq_false_of_ne (Ne.symm h.1)
    change (if (x.name == k) = true then some x else findBookmarkList xs k) = none
    rw [hne]
    exact ih h.2

private theorem foldl_insert_bm_getElem? (m : Std.HashMap String Address)
    (bms : List Bookmark) (hnd : (bms.map (·.name)).Nodup) (k : String) :
    (bms.foldl (fun acc b => acc.insert b.name b.commitId) m)[k]? =
      match findBookmarkList bms k with
      | some b => some b.commitId
      | none => m[k]? := by
  induction bms generalizing m with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotin, hndRest⟩
    simp only [List.foldl_cons]
    rw [ih (m.insert b.name b.commitId) hndRest]
    change (match findBookmarkList rest k with
            | some b => some b.commitId
            | none => (m.insert b.name b.commitId)[k]?) =
      match (if (b.name == k) = true then some b else findBookmarkList rest k) with
      | some b => some b.commitId
      | none => m[k]?
    by_cases hkb : b.name = k
    · subst hkb
      have hnone := findBookmarkList_eq_none_of_not_mem rest b.name hnotin
      rw [hnone]
      simp
    · have hne : (b.name == k) = false := beq_false_of_ne hkb
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases findBookmarkList rest k with
      | some b' => rfl
      | none => simp [Std.HashMap.getElem?_insert, hne]

theorem bookmarkMapOfList_getElem?_eq_findBookmarkList
    (bms : List Bookmark) (hnd : (bms.map (·.name)).Nodup) (k : String) :
    (bookmarkMapOfList bms)[k]? = (findBookmarkList bms k).map (·.commitId) := by
  unfold bookmarkMapOfList
  rw [foldl_insert_bm_getElem? _ bms hnd k]
  cases findBookmarkList bms k <;> simp

/-! ## 3. JJ `changeId` Stability, Predecessor Tracking, & `undoOp` Restoration -/

theorem amendCommitTree_preserves_changeId (repo : IxStoreRepo) (oldCommit : Commit)
    (newTree : List SemTreeEntry) (newDesc opDesc : String) :
    (amendCommitTree repo oldCommit newTree newDesc opDesc).2.changeId = oldCommit.changeId := by
  unfold amendCommitTree
  dsimp only

theorem amendCommitTree_records_predecessor (repo : IxStoreRepo) (oldCommit : Commit)
    (newTree : List SemTreeEntry) (newDesc opDesc : String) :
    (amendCommitTree repo oldCommit newTree newDesc opDesc).2.predecessors =
    oldCommit.commitId :: oldCommit.predecessors := by
  unfold amendCommitTree
  dsimp only

private theorem insertTree_oplog (repo : IxStoreRepo) (h : Address) (entries : List SemTreeEntry) :
    (insertTree repo h entries).oplog = repo.oplog := by
  unfold insertTree
  split <;> rfl

private theorem addCommit_oplog (repo : IxStoreRepo) (c : Commit) :
    (addCommit repo c).oplog = repo.oplog := rfl

private theorem rebasePassGo_oplog :
    ∀ (cids : List Address) (repo : IxStoreRepo) (rw : Std.HashMap Address Address),
      (rebasePassGo repo rw cids).1.oplog = repo.oplog
  | [], _, _ => rfl
  | cid :: rest, repo, rws => by
    unfold rebasePassGo
    cases h : findCommit repo cid with
    | none => exact rebasePassGo_oplog rest repo rws
    | some c =>
      dsimp only
      split
      · exact rebasePassGo_oplog rest repo rws
      · rw [rebasePassGo_oplog rest]
        exact insertTree_oplog repo _ _

theorem amendCommitTree_advances_oplog (repo : IxStoreRepo) (oldCommit : Commit)
    (newTree : List SemTreeEntry) (newDesc opDesc : String) :
    (amendCommitTree repo oldCommit newTree newDesc opDesc).1.oplog.length =
    repo.oplog.length + 1 := by
  unfold amendCommitTree recordOp applyRewriteAndAutoRebase
  dsimp only
  rw [List.length_cons, rebasePassGo_oplog]
  dsimp only
  rw [addCommit_oplog, insertTree_oplog]

/-- Exact JJ Operation Log `undo` theorem: whenever at least two oplog entries exist,
    `undoOp` succeeds and restores BOTH the canonical `(workspaceList, bookmarkList)` AND
    the fast `Std.HashMap` indexes `(workspaces, bookmarks)` verbatim to `prev`. -/
theorem undoOp_restores_prev_state (repo : IxStoreRepo) (cur prev : OpEntry) (rest : List OpEntry)
    (hlog : repo.oplog = cur :: prev :: rest) :
    ∃ repo' opNew,
      undoOp repo = .ok (repo', opNew) ∧
      repo'.workspaceList = prev.workspaces ∧
      repo'.bookmarkList = prev.bookmarks ∧
      repo'.workspaces = workspaceMapOfList prev.workspaces ∧
      repo'.bookmarks = bookmarkMapOfList prev.bookmarks := by
  unfold undoOp
  rw [hlog]
  refine ⟨recordOp
    { repo with
      workspaceList := prev.workspaces
      workspaces := workspaceMapOfList prev.workspaces
      bookmarkList := prev.bookmarks
      bookmarks := bookmarkMapOfList prev.bookmarks } "undo",
    { opId := computeOpId (UInt64.ofNat repo.oplog.length) "undo" prev.workspaces prev.bookmarks
      seq := UInt64.ofNat repo.oplog.length
      description := "undo"
      workspaces := prev.workspaces
      bookmarks := prev.bookmarks },
    ?_, rfl, rfl, rfl, rfl⟩
  simp [recordOp, hlog]

/-! ## 4. `WorkspaceRevision` (`E9 0A`) & `513 B` `Ix.Margin` Theorems -/

theorem workspaceRevision_encode_prefix (r : WorkspaceRevision) :
    (r.encodeBytes Ix.IxVersion.current).take 5 = [0xE9, 0x0A, 0x00, 0x06, 0x00] := by
  rfl

theorem workspaceRevision_address_size (r : WorkspaceRevision) :
    r.address.hash.size = 64 :=
  Address.b2m16Pure_size _

theorem workspaceRevision_decode_rejects_empty :
    (WorkspaceRevision.decode ByteArray.empty).isOk = false := by
  decide

theorem workspaceRevision_decode_rejects_wrong_tag :
    (WorkspaceRevision.decode (ByteArray.mk #[0xE9, 0x00, 0x00, 0x06, 0x00])).isOk = false := by
  decide

theorem workspaceRevision_decode_rejects_dev_version :
    (WorkspaceRevision.decode (ByteArray.mk #[0xE9, 0x0A, 0xFF, 0x00, 0x00])).isOk = false := by
  decide

/-- Every valid path-only `Ix.Margin.MarginProof` (`depth ≤ 8`, up to 256 constants)
    fits within the exact `513 B` `B2M16` margin budget (`≤ 524 B`). -/
theorem marginProof_wireSize_le_513 (p : Ix.Margin.MarginProof)
    (hd : p.siblings.size ≤ Ix.Margin.maxDepth) :
    p.wireSize ≤ 513 ∧ p.wireSize ≤ Ix.Margin.fermatMarginBudget := by
  unfold Ix.Margin.MarginProof.wireSize Ix.Margin.maxDepth Ix.Margin.fermatMarginBudget at *
  omega

/-- Every valid embedded-leaf `Ix.Margin.MarginEmbeddedProof` (`depth ≤ 7`, up to 128 constants)
    fits within the exact `513 B` `B2M16` margin budget (`≤ 524 B`). -/
theorem marginEmbeddedProof_wireSize_le_513 (p : Ix.Margin.MarginEmbeddedProof)
    (hd : p.siblings.size ≤ Ix.Margin.maxEmbeddedDepth) :
    p.wireSize ≤ 513 ∧ p.wireSize ≤ Ix.Margin.fermatMarginBudget := by
  unfold Ix.Margin.MarginEmbeddedProof.wireSize Ix.Margin.maxEmbeddedDepth
    Ix.Margin.fermatMarginBudget at *
  omega

/-- Any serialized path-only proof accepted by `CuratedManifest.verifyInclusionBytes`
    decodes to a valid `MarginProof` of wire size `≤ 513 B` whose `verify` succeeds. -/
theorem verifyInclusionBytes_sound (root target : Address) (proofBytes : ByteArray)
    (h : CuratedManifest.verifyInclusionBytes root target proofBytes = true) :
    ∃ p : Ix.Margin.MarginProof,
      Ix.Margin.MarginProof.de proofBytes = .ok p ∧
      p.verify root target = true ∧
      p.wireSize ≤ 513 := by
  unfold CuratedManifest.verifyInclusionBytes at h
  cases hde : Ix.Margin.MarginProof.de proofBytes with
  | error e => rw [hde] at h; cases h
  | ok p =>
    rw [hde] at h
    have hd : p.siblings.size ≤ Ix.Margin.maxDepth := by
      unfold Ix.Margin.MarginProof.verify at h
      by_cases hgt : p.siblings.size > Ix.Margin.maxDepth
      · simp [hgt] at h
      · omega
    exact ⟨p, rfl, h, (marginProof_wireSize_le_513 p hd).1⟩

/-! ## 5. Non-Vacuity End-to-End JJ Semantic VCS + `E9 0A` + `513 B` `Ix.Margin` Witness -/

private def sampleDeclA : PreDecl :=
  .defn .defn "helperA" []
    [.mk "x" .default (some (.ref (.name "Nat") []))]
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "Nat.add") []) [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 10))]) []

private def sampleDeclAAlpha : PreDecl :=
  .defn .defn "helperA" []
    [.mk "renamedParam" .default (some (.ref (.name "Nat") []))]
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "Nat.add") []) [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 10))]) []

private def sampleDeclEntry : PreDecl :=
  .defn .defn "entry" [] [] (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "helperA") []) [.mk .explicit (.lit (.nat 32))]) []

private def sampleDeclB : PreDecl :=
  .defn .defn "helperB" []
    [.mk "y" .default (some (.ref (.name "Nat") []))]
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "Nat.mul") []) [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 2))]) []

private def sampleDeclEntryV2 : PreDecl :=
  .defn .defn "entry" [] [] (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "Nat.add") [])
      [.mk .explicit (.app false (.ref (.name "helperA") []) [.mk .explicit (.lit (.nat 32))]),
       .mk .explicit (.lit (.nat 7))]) []

private def runWorkflowWitness : Bool :=
  let r0 := initRepo
  match putDeclOp r0 "default" sampleDeclA with
  | .error _ => false
  | .ok (r1, c1, hA, ch1) =>
    if !ch1 || hA.hash.size != 64 then false
    else match putDeclOp r1 "default" sampleDeclAAlpha with
    | .error _ => false
    | .ok (r2, c2, hA2, ch2) =>
      if ch2 || hA != hA2 || c1.commitId != c2.commitId then false
      else match putDeclOp r2 "default" sampleDeclEntry with
      | .error _ => false
      | .ok (r3, c3, _, _) =>
        match newCommitOp r3 "default" [c3.commitId] "feat-B" with
        | .error _ => false
        | .ok (r4, _) =>
          match putDeclOp r4 "default" sampleDeclB with
          | .error _ => false
          | .ok (r5, cFeat2, _, _) =>
            let featChangeId := cFeat2.changeId
            match setBookmarkOp r5 "feat-b" cFeat2.commitId with
            | .error _ => false
            | .ok r6 =>
              match editCommitOp r6 "default" c3.commitId with
              | .error _ => false
              | .ok (r7, _) =>
                match putDeclOp r7 "default" sampleDeclEntryV2 with
                | .error _ => false
                | .ok (r8, _, _, _) =>
                  match findBookmark r8 "feat-b" with
                  | none => false
                  | some bmCid =>
                    match findCommit r8 bmCid with
                    | none => false
                    | some rebasedFeat =>
                      let rebasedTree := treeOfCommitId r8 rebasedFeat.commitId
                      let okRebase :=
                        rebasedFeat.changeId == featChangeId &&
                        rebasedFeat.commitId != cFeat2.commitId &&
                        (treeConflicts rebasedTree).isEmpty &&
                        (treeLookupAtCommit r8 rebasedFeat.commitId "helperB").isSome
                      if !okRebase then false
                      else
                        let wr := WorkspaceRevision.fromCommit r8 rebasedFeat rebasedFeat.treeHash
                        let wrOk := match WorkspaceRevision.decode wr.encode with
                          | .ok wr' => wr' == wr
                          | .error _ => false
                        let marginOk := match CuratedManifest.fromCommit r8 rebasedFeat.commitId with
                          | .error _ => false
                          | .ok man =>
                            match CuratedManifest.decode man.encode with
                            | .error _ => false
                            | .ok man2 =>
                              man2 == man &&
                              match man.proveInclusionBytes hA with
                              | .error _ => false
                              | .ok proofBs =>
                                proofBs.size ≤ 513 &&
                                CuratedManifest.verifyInclusionBytes man.root hA proofBs
                        if !wrOk || !marginOk then false
                        else
                          match cascadeRenameOp r8 "default" "helperA" "computeA" with
                          | .error _ => false
                          | .ok (r9, cRen, cnt) =>
                            let renOk := cnt == 2 &&
                              (treeLookupAtCommit r9 cRen.commitId "computeA").isSome &&
                              (treeLookupAtCommit r9 cRen.commitId "helperA").isNone
                            if !renOk then false
                            else
                              match undoOp r9 with
                              | .error _ => false
                              | .ok (r10, _) =>
                                match findWorkspace r10 "default" with
                                | none => false
                                | some wcAfter =>
                                  (treeLookupAtCommit r10 wcAfter "helperA").isSome &&
                                  (treeLookupAtCommit r10 wcAfter "computeA").isNone

#guard runWorkflowWitness == true

/-! ## 6. Standard-Axiom Fences (`#guard_msgs in #print axioms`) -/

/--
info: 'IxDE.Store.mergeTreeValue_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.mergeTreeValue_self

/--
info: 'IxDE.Store.mergeTreeValue_left_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.mergeTreeValue_left_unchanged

/--
info: 'IxDE.Store.mergeTreeValue_right_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.mergeTreeValue_right_unchanged

/--
info: 'IxDE.Store.mergeTreeValue_divergent_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.mergeTreeValue_divergent_conflict

/--
info: 'IxDE.Store.semTreeIndexOf_getElem?_eq_treeLookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.semTreeIndexOf_getElem?_eq_treeLookup

/--
info: 'IxDE.Store.mergeSemTreesIndexedByNames_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.mergeSemTreesIndexedByNames_eq_spec

/--
info: 'IxDE.Store.amendCommitTree_preserves_changeId' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.amendCommitTree_preserves_changeId

/--
info: 'IxDE.Store.amendCommitTree_records_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.amendCommitTree_records_predecessor

/--
info: 'IxDE.Store.amendCommitTree_advances_oplog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.amendCommitTree_advances_oplog

/--
info: 'IxDE.Store.undoOp_restores_prev_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.undoOp_restores_prev_state

/--
info: 'IxDE.Store.verifyInclusionBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Store.verifyInclusionBytes_sound

end IxDE.Store
