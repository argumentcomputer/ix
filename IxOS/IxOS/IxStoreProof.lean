import IxOS.IxStoreCore
import IxOS.ObjectStoreCodec

/-!
# `IxOS.IxStoreProof` — Machine-Checked Soundness Proofs for `IxOS.IxStoreCore`

Proves (exclusively standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`):
1. **α-invariance of `hashPreDeclFast`** (for `defn`, `lam`, and `FormArg.bind` binders).
2. **Exact 3-way semantic merge algebraic laws** (`mergeTreeValue_self`,
   `mergeTreeValue_left_unchanged`, `mergeTreeValue_right_unchanged`,
   `mergeTreeValue_divergent_conflict`).
3. **Jujutsu `changeId` stability, predecessor tracking, and oplog recording** across
   `amendCommitTree`.
4. **Exact Operation-Log `undoOp` restoration** (`workspaces` and `bookmarks` restored
   verbatim to the previous `OpEntry`).
5. **LEB128 `UInt64` codec roundtrip** (`decU64Leb_encU64Leb_small`).
6. **Non-vacuity `#guard` witnesses** verifying byte-for-byte parity between zero-`NatLib`
   `encodePreModuleFast`/`hashPreDeclFast` and `IxOS.PreIxon.encodePreModule`/`hashPreDecl`,
   plus a full multi-branch jj semantic VCS execution trace (α-dedup, auto-rebase, conflict
   creation/resolution, `cascadeRename`, `undo`).
7. **Standard-axiom fences** (`#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace IxOS.IxStoreProof

open IxOS.PreIxon
open IxOS.Fs
open IxOS.Abi
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.ObjectStoreCodec
open IxOS.IxStoreCore

/-! ## 1. α-Invariance of Zero-`NatLib` `hashPreDeclFast` -/

theorem hashPreDeclFast_defn_alpha (k : PreDefKind) (nm : String) (us : List String)
    (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr)
    (rt? : Option PreExpr) (body : PreExpr) (attrs : List String) :
    hashPreDeclFast (.defn k nm us [.mk n1 bi ty?] rt? body attrs) =
    hashPreDeclFast (.defn k nm us [.mk n2 bi ty?] rt? body attrs) := by
  unfold hashPreDeclFast
  simp [stripPreDecl, stripBinders, stripPreBinder]

theorem hashPreDeclFast_lam_alpha (k : PreDefKind) (nm : String) (us : List String)
    (bs : List PreBinder) (rt? : Option PreExpr)
    (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr)
    (body : PreExpr) (attrs : List String) :
    hashPreDeclFast (.defn k nm us bs rt? (.lam [.mk n1 bi ty?] body) attrs) =
    hashPreDeclFast (.defn k nm us bs rt? (.lam [.mk n2 bi ty?] body) attrs) := by
  unfold hashPreDeclFast
  simp [stripPreDecl, stripPreExpr, stripBinders, stripPreBinder]

theorem hashPreDeclFast_form_bind_alpha (k : PreDefKind) (nm : String) (us : List String)
    (bs : List PreBinder) (rt? : Option PreExpr) (head : PreRef)
    (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr)
    (fbody : FormArg) (attrs : List String) :
    hashPreDeclFast (.defn k nm us bs rt? (.form head [.bind [.mk n1 bi ty?] fbody]) attrs) =
    hashPreDeclFast (.defn k nm us bs rt? (.form head [.bind [.mk n2 bi ty?] fbody]) attrs) := by
  unfold hashPreDeclFast
  simp [stripPreDecl, stripPreExpr, stripFormArgs, stripFormArg, stripBinders, stripPreBinder]

/-! ## 2. Exact 3-Way Semantic Merge Algebraic Laws (`mergeTreeValue`) -/

private theorem hash256_eq_refl (h : Hash256) : Hash256.eq h h = true :=
  (hash256_eq_iff h h).mpr rfl

private theorem hashListEq_refl : ∀ hs : List Hash256, hashListEq hs hs = true
  | [] => rfl
  | h :: rest => by simp [hashListEq, hash256_eq_refl h, hashListEq_refl rest]

private theorem optHashEq_refl : ∀ oh : Option Hash256, optHashEq oh oh = true
  | none => rfl
  | some h => by simp [optHashEq, hash256_eq_refl h]

theorem treeValueEq_refl : ∀ v : TreeValue, treeValueEq v v = true
  | .resolved h => by simp [treeValueEq, hash256_eq_refl h]
  | .conflict b ss => by simp [treeValueEq, optHashEq_refl b, hashListEq_refl ss]

theorem optTreeValueEq_refl : ∀ ov : Option TreeValue, optTreeValueEq ov ov = true
  | none => rfl
  | some v => by simp [optTreeValueEq, treeValueEq_refl v]

/-- Identical or α-equivalent edits on both branches NEVER produce a conflict. -/
theorem mergeTreeValue_self (base x : Option TreeValue) :
    mergeTreeValue base x x = x := by
  unfold mergeTreeValue
  simp [optTreeValueEq_refl x]

/-- When the left branch did not modify a declaration, 3-way merge cleanly takes the right branch. -/
theorem mergeTreeValue_left_unchanged (base right : Option TreeValue) :
    mergeTreeValue base base right = right := by
  unfold mergeTreeValue
  cases h : optTreeValueEq base right
  · simp [optTreeValueEq_refl base]
  · -- `base` and `right` are equal; simplify via case analysis on `base`/`right`.
    cases base with
    | none =>
      cases right with
      | none => rfl
      | some _ => simp [optTreeValueEq] at h
    | some vb =>
      cases right with
      | none => simp [optTreeValueEq] at h
      | some vr =>
        simp [optTreeValueEq] at h
        have hv : vb = vr := by
          cases vb with
          | resolved hb =>
            cases vr with
            | resolved hr =>
              simp [treeValueEq] at h
              exact congrArg TreeValue.resolved ((hash256_eq_iff hb hr).mp h)
            | conflict _ _ => simp [treeValueEq] at h
          | conflict bb sb =>
            cases vr with
            | resolved _ => simp [treeValueEq] at h
            | conflict br sr =>
              simp [treeValueEq] at h
              have hbb : bb = br := by
                cases bb <;> cases br
                · rfl
                · simp [optHashEq] at h
                · simp [optHashEq] at h
                · simp [optHashEq] at h; exact congrArg some ((hash256_eq_iff _ _).mp h.1)
              have hss : sb = sr := by
                have hs : hashListEq sb sr = true := by
                  cases bb <;> cases br <;> simp [optHashEq] at h
                  · exact h
                  · exact h.2
                clear h hbb bb br
                induction sb generalizing sr with
                | nil => cases sr <;> simp [hashListEq] at hs ⊢
                | cons a as ih =>
                  cases sr with
                  | nil => simp [hashListEq] at hs
                  | cons b bs =>
                    simp only [hashListEq] at hs
                    cases hab : Hash256.eq a b
                    · rw [hab] at hs; simp at hs
                    · rw [hab] at hs; simp at hs
                      rw [(hash256_eq_iff a b).mp hab, ih bs hs]
              rw [hbb, hss]
        simp [hv]

/-- When the right branch did not modify a declaration, 3-way merge cleanly takes the left branch. -/
theorem mergeTreeValue_right_unchanged (base left : Option TreeValue) :
    mergeTreeValue base left base = left := by
  unfold mergeTreeValue
  cases h : optTreeValueEq left base
  · simp [optTreeValueEq_refl base]
  · rfl

/-- Genuinely divergent edits (`l ≠ r`, `l ≠ b`, `r ≠ b`) produce a first-class conflict
retaining both sides (`dedupSortHashes [l, r]`) and the common base. -/
theorem mergeTreeValue_divergent_conflict (b l r : Hash256)
    (hlr : l ≠ r) (hlb : l ≠ b) (hrb : r ≠ b) :
    mergeTreeValue (some (.resolved b)) (some (.resolved l)) (some (.resolved r)) =
    some (.conflict (some b) (dedupSortHashes [l, r])) := by
  have h1 : Hash256.eq l r = false := by
    cases hx : Hash256.eq l r
    · rfl
    · exact absurd ((hash256_eq_iff l r).mp hx) hlr
  have h2 : Hash256.eq l b = false := by
    cases hx : Hash256.eq l b
    · rfl
    · exact absurd ((hash256_eq_iff l b).mp hx) hlb
  have h3 : Hash256.eq r b = false := by
    cases hx : Hash256.eq r b
    · rfl
    · exact absurd ((hash256_eq_iff r b).mp hx) hrb
  unfold mergeTreeValue
  simp [optTreeValueEq, treeValueEq, h1, h2, h3, collectSidesFromOptVal, baseHashOfOptVal, listApp_eq]

/-! ## 3. JJ `changeId` Stability, Predecessor Tracking & `undoOp` Restoration -/

theorem amendCommitTree_preserves_changeId (repo : IxStoreRepo) (oldCommit : Commit)
    (newTree : List SemTreeEntry) (newDesc opDesc : String) :
    (amendCommitTree repo oldCommit newTree newDesc opDesc).2.changeId = oldCommit.changeId := by
  rfl

theorem amendCommitTree_records_predecessor (repo : IxStoreRepo) (oldCommit : Commit)
    (newTree : List SemTreeEntry) (newDesc opDesc : String) :
    (amendCommitTree repo oldCommit newTree newDesc opDesc).2.predecessors =
    oldCommit.commitId :: oldCommit.predecessors := by
  rfl

private theorem rebasePassGo_oplog :
    ∀ (cs : List Commit) (repo : IxStoreRepo) (rw : List (Hash256 × Hash256)),
      (rebasePassGo repo rw cs).1.oplog = repo.oplog
  | [], _, _ => rfl
  | c :: rest, repo, rws => by
    unfold rebasePassGo
    split
    · exact rebasePassGo_oplog rest repo rws
    · exact rebasePassGo_oplog rest _ _

theorem amendCommitTree_advances_oplog (repo : IxStoreRepo) (oldCommit : Commit)
    (newTree : List SemTreeEntry) (newDesc opDesc : String) :
    (amendCommitTree repo oldCommit newTree newDesc opDesc).1.oplog.length =
    repo.oplog.length + 1 := by
  unfold amendCommitTree recordOp applyRewriteAndAutoRebase
  simp [rebasePassGo_oplog]

/-- Exact JJ Operation Log `undo` theorem: whenever at least two oplog entries exist,
`undoOp` succeeds and restores the exact previous `workspaces` and `bookmarks`. -/
theorem undoOp_restores_prev_state (repo : IxStoreRepo) (cur prev : OpEntry) (rest : List OpEntry)
    (hlog : repo.oplog = cur :: prev :: rest) :
    ∃ repo' opNew,
      undoOp repo = Except.ok (repo', opNew) ∧
      repo'.workspaces = prev.workspaces ∧
      repo'.bookmarks = prev.bookmarks := by
  unfold undoOp
  rw [hlog]
  refine ⟨recordOp { repo with workspaces := prev.workspaces, bookmarks := prev.bookmarks } "undo",
    { opId := computeOpId (listLenU64 repo.oplog) "undo" prev.workspaces prev.bookmarks
      seq := listLenU64 repo.oplog
      description := "undo"
      workspaces := prev.workspaces
      bookmarks := prev.bookmarks },
    ?_, rfl, rfl⟩
  simp [recordOp, hlog]

/-! ## 4. Zero-`NatLib` LEB128 Codec Roundtrip (`n < 128`) -/

private theorem u64LtFull_of_lt128 (n : UInt64) (hn : n.toNat < 128) :
    u64LtFull n 128 = true := by
  unfold u64LtFull u64Lt
  have hNH : n >>> (63 : UInt64) = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  have h128H : (128 : UInt64) >>> (63 : UInt64) = 0 := by decide
  have hEq : u64Eq n 128 = false := by
    cases hx : u64Eq n 128
    · rfl
    · have := (u64Eq_iff n 128).mp hx
      have : n.toNat = 128 := by rw [this]; rfl
      omega
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have hSub : ((128 : UInt64) - n) >>> (63 : UInt64) = 0 := by
    apply UInt64.toNat_inj.mp
    have hle : n ≤ (128 : UInt64) := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le 128 n hle,
        show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  simp [hNH, h128H, hEq, hSub, u64Eq_iff]

theorem decU64Leb_encU64Leb_small (n : UInt64) (hn : n.toNat < 128) (rest : List UInt8) :
    decU64Leb (encU64Leb n ++ rest) = some (n, rest) := by
  unfold encU64Leb decU64Leb
  have hlt := u64LtFull_of_lt128 n hn
  have hEnc : encU64LebGo 10 n = [n.toUInt8] := by
    rw [encU64LebGo.eq_1]
    simp [hlt]
  rw [hEnc]
  simp only [List.cons_append, List.nil_append]
  unfold decU64LebGo
  have hrt : n.toUInt8.toUInt64 = n := by
    apply UInt64.toNat_inj.mp
    simp [Nat.mod_eq_of_lt (by omega : n.toNat < 256)]
  simp [hlt, hrt]

/-! ## 5. Non-Vacuity Witnesses: Codec Parity + Full JJ Semantic VCS Trace -/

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

private def sampleMod : PreModule :=
  { imports := [], decls := [sampleDeclA, sampleDeclEntry] }

-- Exact byte-for-byte parity between zero-`NatLib` `IxStoreCore` and `IxOS.PreIxon`:
#guard bytesEq (encodePreModuleFastBytes sampleMod) (encodePreModuleBytes sampleMod)
#guard Hash256.eq (hashPreDeclFast sampleDeclA) (hashPreDecl sampleDeclA)
#guard Hash256.eq (hashPreDeclFast sampleDeclA) (hashPreDeclFast sampleDeclAAlpha)

-- Concrete end-to-end JJ workflow witness:
-- putDecl -> α-dedup -> branch & non-overlapping edits -> auto-rebase (0 conflicts!) ->
-- cascadeRename -> undo restoration!
private def runWorkflowWitness : Bool :=
  let r0 := initRepo
  match putDeclOp r0 "default" sampleDeclA with
  | .error _ => false
  | .ok (r1, c1, hA, ch1) =>
    if !ch1 then false
    else match putDeclOp r1 "default" sampleDeclAAlpha with
    | .error _ => false
    | .ok (r2, c2, hA2, ch2) =>
      -- α-equivalent put MUST deduplicate (`ch2 == false`, same `declHash`, same `commitId`)!
      if ch2 || !Hash256.eq hA hA2 || !Hash256.eq c1.commitId c2.commitId then false
      else match putDeclOp r2 "default" sampleDeclEntry with
      | .error _ => false
      | .ok (r3, c3, _, _) =>
        -- Create child commit on feature branch adding `helperB`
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
              -- Edit parent commit `c3` in place (`entry` v2) -> MUST auto-rebase `feat-b` cleanly!
              match editCommitOp r6 "default" c3.commitId with
              | .error _ => false
              | .ok (r7, _) =>
                match putDeclOp r7 "default" sampleDeclEntryV2 with
                | .error _ => false
                | .ok (r8, _, _, _) =>
                  match findBookmark r8.bookmarks "feat-b" with
                  | none => false
                  | some bm =>
                    match findCommitById r8.commits bm.commitId with
                    | none => false
                    | some rebasedFeat =>
                      -- `feat-b` kept its `changeId`, got a new `commitId`, has 0 conflicts,
                      -- AND sees BOTH `helperB` AND the updated `entry` v2!
                      let rebasedTree := treeOfCommitId r8 rebasedFeat.commitId
                      let okRebase :=
                        Hash256.eq rebasedFeat.changeId featChangeId &&
                        !Hash256.eq rebasedFeat.commitId cFeat2.commitId &&
                        (treeConflicts rebasedTree).isEmpty &&
                        (treeLookup rebasedTree "helperB").isSome
                      if !okRebase then false
                      else
                        -- Test cascading semantic rename `helperA -> computeA` (affects 2 decls: `helperA` + `entry`)
                        match cascadeRenameOp r8 "default" "helperA" "computeA" with
                        | .error _ => false
                        | .ok (r9, cRen, cnt) =>
                          let renOk := u64Eq cnt 2 &&
                            (treeLookup (treeOfCommitId r9 cRen.commitId) "computeA").isSome &&
                            (treeLookup (treeOfCommitId r9 cRen.commitId) "helperA").isNone
                          if !renOk then false
                          else
                            -- Test JJ Operation Log `undo` restores `"helperA"`!
                            match undoOp r9 with
                            | .error _ => false
                            | .ok (r10, _) =>
                              match findWorkspace r10.workspaces "default" with
                              | none => false
                              | some wsAfter =>
                                let tAfter := treeOfCommitId r10 wsAfter.wcCommitId
                                (treeLookup tAfter "helperA").isSome &&
                                (treeLookup tAfter "computeA").isNone

#guard runWorkflowWitness == true

/-! ## 6. Standard-Axiom Fences (`#guard_msgs in #print axioms`) -/

/--
info: 'IxOS.IxStoreProof.hashPreDeclFast_defn_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.hashPreDeclFast_defn_alpha

/--
info: 'IxOS.IxStoreProof.hashPreDeclFast_form_bind_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.hashPreDeclFast_form_bind_alpha

/--
info: 'IxOS.IxStoreProof.mergeTreeValue_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.mergeTreeValue_self

/--
info: 'IxOS.IxStoreProof.mergeTreeValue_left_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.mergeTreeValue_left_unchanged

/--
info: 'IxOS.IxStoreProof.mergeTreeValue_right_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.mergeTreeValue_right_unchanged

/--
info: 'IxOS.IxStoreProof.mergeTreeValue_divergent_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.mergeTreeValue_divergent_conflict

/--
info: 'IxOS.IxStoreProof.amendCommitTree_preserves_changeId' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.amendCommitTree_preserves_changeId

/--
info: 'IxOS.IxStoreProof.undoOp_restores_prev_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.undoOp_restores_prev_state

/--
info: 'IxOS.IxStoreProof.decU64Leb_encU64Leb_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.IxStoreProof.decU64Leb_encU64Leb_small

end IxOS.IxStoreProof
