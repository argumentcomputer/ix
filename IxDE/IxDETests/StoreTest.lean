import IxDE.PreIxon
import IxDE.Store

/-!
# `IxDETests.StoreTest` — Executable Gate G1 Verification Suite

Exercises:
1. `PreIxon` (`E9 1D`) binary codec, S-expr codec with `128`-hex `B2M16` hash refs,
   α-invariance, and fail-closed rejection of legacy `"IXPR"`, `0xFF.*` dev versions, and trailing bytes.
2. Full JJ semantic VCS workflow under `64 B` `B2M16`: α-dedup, branching, in-place parent edit
   with automatic descendant rebasing (`changeId` stability + `predecessors`), divergent 3-way
   merge creating first-class per-declaration `TreeValue.conflict`, `resolveConflictOp`,
   `dependentsOf`, atomic `cascadeRenameOp`, `squashOp`, `undoOp` restoration, and `PreModule` export.
3. Scalability check: 300 declarations in an indexed `IxStoreRepo`, O(1) lookups, reverse-dep
   indexing, cascading rename, and merge/diff equivalence against the linear spec.
4. `WorkspaceRevision` (`E9 0A`) bridge encode/decode + negative controls.
5. `513 B` `B2M16` `Ix.Margin` curated manifest tests:
   - Exact `513 B` path-only proof at `256` entries (`d = 8`) + 1-bit tamper rejection
   - Exact `513 B` embedded-leaf proof at `128` entries (`d = 7`) + 1-bit tamper rejection
   - Binary `CuratedManifest` roundtrip & root-tamper rejection (ZERO JSON).
-/

set_option autoImplicit false

open IxDE.PreIxon
open IxDE.Store

private def check (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"FAIL: {label}"
  IO.println s!"  [PASS] {label}"

private def mkNatDef (nm : String) (n : Nat) : PreDecl :=
  .defn .defn nm []
    [.mk "x" .default (some (.ref (.name "Nat") []))]
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "Nat.add") [])
      [.mk .explicit (.var 0), .mk .explicit (.lit (.nat n))]) []

private def mkCallerDef (nm callee : String) (arg : Nat) : PreDecl :=
  .defn .defn nm [] []
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name callee) []) [.mk .explicit (.lit (.nat arg))]) []

private def testPreIxon : IO Unit := do
  IO.println "1. PreIxon (E9 1D, 64 B B2M16)..."
  let d1 := mkNatDef "alphaFn" 42
  let d1Alpha : PreDecl :=
    .defn .defn "alphaFn" []
      [.mk "totallyDifferentBinder" .default (some (.ref (.name "Nat") []))]
      (some (.ref (.name "Nat") []))
      (.app false (.ref (.name "Nat.add") [])
        [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 42))]) []
  let h1 := hashPreDecl d1
  let h1a := hashPreDecl d1Alpha
  check "hashPreDecl is 64 B B2M16" (h1.hash.size == 64)
  check "hashPreDecl is α-invariant" (h1 == h1a)

  let mod : PreModule := { imports := [.hash h1, .name "Init"], decls := [d1, mkCallerDef "useAlpha" "alphaFn" 7] }
  let bin := encodePreModule mod
  check "E9 1D header bytes [E9, 1D, 00, 06, 00]"
    (bin.size ≥ 5 && bin[0]! == 0xE9 && bin[1]! == 0x1D && bin[2]! == 0x00 && bin[3]! == 0x06 && bin[4]! == 0x00)
  check "PreModule E9 1D binary roundtrip" (decodePreModule bin == some mod)

  -- Negative controls on E9 1D codec & P2-4 canonical LEB128
  let trailing := bin.push 0x00
  check "PreModule rejects trailing byte" (decodePreModule trailing == none)
  let legacy := ByteArray.mk #[0x49, 0x58, 0x50, 0x52, 0x01, 0x00, 0x00]
  check "PreModule rejects legacy IXPR magic" (decodePreModule legacy == none)
  let devVer := ByteArray.mk #[0xE9, 0x1D, 0xFF, 0x00, 0x00, 0x00, 0x00]
  check "PreModule rejects 0xFF.* dev version" (decodePreModule devVer == none)
  check "P2-4: decNat rejects overlong LEB128 [0x80, 0x00] and [0x85, 0x00]"
    (decNat [0x80, 0x00] == none && decNat [0x85, 0x00] == none && decNat [0x00] == some (0, []))
  check "P2-4: encNatChecked rejects Nat > MAX_CANONICAL_LEB128"
    (!(encNatChecked (MAX_CANONICAL_LEB128 + 1)).isOk && (encNatChecked 42).isOk)
  check "P2-5: encAddr64Checked rejects malformed short/long Address"
    (!(encAddr64Checked ⟨ByteArray.mk #[1, 2, 3]⟩).isOk && (encAddr64Checked h1).isOk)

  -- Single PreDecl envelope roundtrip
  let declBin := encodePreDeclEnvelope d1
  check "PreDecl E9 1D subkind=0x01 roundtrip" (decodePreDeclEnvelope declBin == some d1)

  -- S-expr roundtrip with 128-hex B2M16 hash import
  let sexpr := printPreModule mod
  check "S-expr renders 128-hex #B2M16 ref" (sexpr.contains (hexOfBytes h1.hash))
  let parsedOk := match parsePreModule sexpr with
    | .ok m => m == mod
    | .error _ => false
  check "PreModule S-expr roundtrip" parsedOk

private def testJjStoreWorkflow : IO Unit := do
  IO.println "2. JJ IxStoreCore (64 B B2M16, auto-rebase, conflicts, cascadeRename, undo)..."
  let r0 := initRepo
  let dA := mkNatDef "helperA" 10
  let dAAlpha : PreDecl :=
    .defn .defn "helperA" []
      [.mk "otherParam" .default (some (.ref (.name "Nat") []))]
      (some (.ref (.name "Nat") []))
      (.app false (.ref (.name "Nat.add") [])
        [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 10))]) []
  let dEntry := mkCallerDef "entry" "helperA" 5
  let dEntryLeft := mkCallerDef "entry" "helperA" 100
  let dEntryRight := mkCallerDef "entry" "helperA" 200
  let dEntryResolved := mkCallerDef "entry" "helperA" 300
  let dB := mkNatDef "helperB" 99

  let .ok (r1, c1, hA, ch1) := putDeclOp r0 "default" dA | throw (IO.userError "putDecl A failed")
  check "putDecl A changed=true" ch1
  let .ok (r2, c2, hA2, ch2) := putDeclOp r1 "default" dAAlpha | throw (IO.userError "putDecl A alpha failed")
  check "α-equivalent putDecl deduplicates (changed=false, same commitId)" (!ch2 && hA == hA2 && c1.commitId == c2.commitId)

  let .ok (r3, cBase, _, _) := putDeclOp r2 "default" dEntry | throw (IO.userError "putDecl entry failed")
  -- Branch 1: feat-left edits `entry` to 100 and adds `helperB`
  let .ok (r4, _) := newCommitOp r3 "default" [cBase.commitId] "feat-left" | throw (IO.userError "newCommit left failed")
  let .ok (r5, _, _, _) := putDeclOp r4 "default" dB | throw (IO.userError "putDecl B failed")
  let .ok (r6, cLeft, _, _) := putDeclOp r5 "default" dEntryLeft | throw (IO.userError "putDecl entryLeft failed")
  let .ok r7 := setBookmarkOp r6 "left" cLeft.commitId | throw (IO.userError "setBookmark left failed")

  -- Branch 2: feat-right edits `entry` to 200 from same base
  let .ok (r8, _) := newCommitOp r7 "default" [cBase.commitId] "feat-right" | throw (IO.userError "newCommit right failed")
  let .ok (r9, cRight, _, _) := putDeclOp r8 "default" dEntryRight | throw (IO.userError "putDecl entryRight failed")

  -- 3-way semantic merge commit on [cLeft, cRight]: `helperB` merges cleanly, `entry` records first-class conflict!
  let .ok (r10, cMerge) := newCommitOp r9 "default" [cLeft.commitId, cRight.commitId] "merge left+right"
    | throw (IO.userError "merge commit failed")
  check "3-way merge carries helperB cleanly" ((treeLookupAtCommit r10 cMerge.commitId "helperB").isSome)
  let hasEntryConflict := match treeLookupAtCommit r10 cMerge.commitId "entry" with
    | some (.conflict (some baseH) sides) => baseH == hashPreDecl dEntry && sides.length == 2
    | _ => false
  check "3-way merge records first-class conflict on divergent entry" hasEntryConflict
  check "exportCommitModule fails closed on unresolved conflict"
    (match exportCommitModule r10 cMerge.commitId with | .error (.unresolvedConflict "entry") => true | _ => false)

  -- Resolve conflict, check changeId preserved & predecessors updated
  let .ok (r11, cResolved, _) := resolveConflictOp r10 "default" dEntryResolved
    | throw (IO.userError "resolveConflict failed")
  check "resolveConflict preserves changeId and records predecessor"
    (cResolved.changeId == cMerge.changeId && cResolved.predecessors == cMerge.commitId :: cMerge.predecessors)
  check "dependentsOf helperA finds entry" (dependentsOf r11 cResolved.commitId "helperA" == ["entry"])

  -- Atomic cascading rename helperA -> computeA
  let .ok (r12, cRen, cnt) := cascadeRenameOp r11 "default" "helperA" "computeA"
    | throw (IO.userError "cascadeRename failed")
  check "cascadeRename rewrites 2 decls (helperA + entry)" (cnt == 2)
  check "dependentsOf computeA finds entry" (dependentsOf r12 cRen.commitId "computeA" == ["entry"])

  -- Commit record binary encode/decode roundtrip (E9 0A 00 06 11, checked P2-13)
  let .ok cBytes := encodeCommitRecord cRen | throw (IO.userError "encodeCommitRecord failed")
  check "Commit binary record roundtrip" (decodeCommitRecord cBytes == some cRen)
  let mut badCommit := cBytes
  badCommit := badCommit.set! 10 (badCommit[10]! ^^^ 0x01)
  check "Commit binary record rejects 1-bit tamper" (decodeCommitRecord badCommit == none)

  -- OpEntry binary encode/decode roundtrip (E9 0B 00 06 13, checked P2-13)
  let some headOp := r12.oplog.head? | throw (IO.userError "empty oplog")
  let .ok opBytes := encodeOpEntry headOp | throw (IO.userError "encodeOpEntry failed")
  check "OpEntry binary record roundtrip" (decodeOpEntry opBytes == some headOp)

  -- Undo restores `helperA` and removes `computeA`
  let .ok (r13, _) := undoOp r12 | throw (IO.userError "undo failed")
  let some wcAfter := findWorkspace r13 "default" | throw (IO.userError "default ws missing")
  check "undoOp restores helperA and removes computeA"
    ((treeLookupAtCommit r13 wcAfter "helperA").isSome && (treeLookupAtCommit r13 wcAfter "computeA").isNone)

  -- Auto-rebase when editing `cBase` in place
  let .ok (r14, _) := editCommitOp r13 "default" cBase.commitId | throw (IO.userError "editCommit failed")
  let dC := mkNatDef "helperC" 777
  let .ok (r15, _, _, _) := putDeclOp r14 "default" dC | throw (IO.userError "putDecl C failed")
  let some leftAfter := findBookmark r15 "left" | throw (IO.userError "bookmark left missing")
  let some leftCommit := findCommit r15 leftAfter | throw (IO.userError "left commit missing")
  check "in-place parent edit auto-rebases bookmark `left` preserving changeId & propagating helperC"
    (leftCommit.changeId == cLeft.changeId &&
     leftCommit.commitId != cLeft.commitId &&
     (treeLookupAtCommit r15 leftCommit.commitId "helperC").isSome &&
     (treeLookupAtCommit r15 leftCommit.commitId "helperB").isSome)

  -- Export resolved commit as PreModule
  let .ok exported := exportCommitModule r15 leftCommit.commitId
    | throw (IO.userError "exportCommitModule failed")
  check "exportCommitModule returns all 4 resolved declarations" (exported.decls.length == 4)

  -- P2-5 / P2-13: Enforce 64-byte Address width on checked commit & opEntry encoders!
  let badShortAddr : Address := ⟨ByteArray.mk #[0x01, 0x02]⟩
  check "P2-5/P2-13: newCommitOp / editCommitOp / setBookmarkOp / encodeCommitRecord / encodeOpEntry reject non-64-byte addresses"
    (!(newCommitOp r15 "default" [badShortAddr] "bad").isOk &&
     !(editCommitOp r15 "default" badShortAddr).isOk &&
     !(setBookmarkOp r15 "badbm" badShortAddr).isOk &&
     !(encodeCommitRecordChecked { cRen with treeHash := badShortAddr }).isOk &&
     !(encodeCommitRecord { cRen with treeHash := badShortAddr }).isOk &&
     !(encodeOpEntryChecked { headOp with opId := badShortAddr }).isOk &&
     !(encodeOpEntry { headOp with opId := badShortAddr }).isOk)

  -- Octopus 3-parent merge test: root -> mid (adds `midFn`) -> p1 (adds `p1Fn`), p2 (adds `p2Fn`),
  -- and root -> p3 (adds `p3Fn`). Pairwise LCA between {p1, p2} and p3 MUST be `root` (NOT `mid`),
  -- so `midFn` MUST survive in the 3-parent merge [p1, p2, p3]!
  let ro0 := initRepo
  let some rootWs := findWorkspace ro0 "default" | throw (IO.userError "missing ws")
  let .ok (ro1, cMid, _, _) := putDeclOp ro0 "default" (mkNatDef "midFn" 1) | throw (IO.userError "mid")
  let .ok (ro2, _) := newCommitOp ro1 "p1" [cMid.commitId] "p1" | throw (IO.userError "p1")
  let .ok (ro3, cP1, _, _) := putDeclOp ro2 "p1" (mkNatDef "p1Fn" 2) | throw (IO.userError "p1Fn")
  let .ok (ro4, _) := newCommitOp ro3 "p2" [cMid.commitId] "p2" | throw (IO.userError "p2")
  let .ok (ro5, cP2, _, _) := putDeclOp ro4 "p2" (mkNatDef "p2Fn" 3) | throw (IO.userError "p2Fn")
  let .ok (ro6, _) := newCommitOp ro5 "p3" [rootWs] "p3" | throw (IO.userError "p3")
  let .ok (ro7, cP3, _, _) := putDeclOp ro6 "p3" (mkNatDef "p3Fn" 4) | throw (IO.userError "p3Fn")
  let .ok (ro8, cOct) := newCommitOp ro7 "oct" [cP1.commitId, cP2.commitId, cP3.commitId] "octopus"
    | throw (IO.userError "octopus")
  check "P2-5: 3-parent octopus merge uses pairwise LCA (preserves midFn, p1Fn, p2Fn, p3Fn with 0 conflicts!)"
    ((treeLookupAtCommit ro8 cOct.commitId "midFn").isSome &&
     (treeLookupAtCommit ro8 cOct.commitId "p1Fn").isSome &&
     (treeLookupAtCommit ro8 cOct.commitId "p2Fn").isSome &&
     (treeLookupAtCommit ro8 cOct.commitId "p3Fn").isSome &&
     (treeConflicts (treeOfCommitId ro8 cOct.commitId)).isEmpty)

private def testScalability : IO Unit := do
  IO.println "3. Indexed Scalability (300 decls, O(1) lookups, merge spec parity)..."
  let mut repo := initRepo
  let mut entries : List SemTreeEntry := []
  for i in [:300] do
    let nm := s!"mod.decl_{i}"
    let d := if i == 0 then mkNatDef nm i else mkCallerDef nm "mod.decl_0" i
    let h := hashPreDecl d
    repo := insertDecl repo h d
    entries := treeSet entries nm (.resolved h)
  let th := hashSemTree entries
  repo := insertTree repo th entries
  let some wcId := findWorkspace repo "default" | throw (IO.userError "missing default ws")
  let some wc := findCommit repo wcId | throw (IO.userError "missing wc")
  let (repo1, cBulk) := amendCommitTree repo wc entries "bulk 300 decls" "bulkLoad"
  check "300-decl indexed lookup finds mod.decl_299"
    ((treeLookupAtCommit repo1 cBulk.commitId "mod.decl_299").isSome)
  let deps := dependentsOf repo1 cBulk.commitId "mod.decl_0"
  check "reverse-dep index finds all 299 dependents of mod.decl_0" (deps.length == 299)
  let .ok (repo2, cRen, cnt) := cascadeRenameOp repo1 "default" "mod.decl_0" "mod.root_0"
    | throw (IO.userError "bulk cascadeRename failed")
  check "bulk cascadeRename rewrites all 300 declarations atomically" (cnt == 300)
  let t1 := treeOfCommitId repo1 cBulk.commitId
  let t2 := treeOfCommitId repo2 cRen.commitId
  check "fast mergeSemTrees matches linear mergeSemTreesSpec on 300-decl trees"
    (mergeSemTrees t1 t1 t2 == mergeSemTreesSpec t1 t1 t2)

private def testWorkspaceRevisionAndMargin513 : IO Unit := do
  IO.println "4. WorkspaceRevision (E9 0A) & 513 B B2M16 Ix.Margin Curated Manifests..."
  let envRoot := Address.b2m16Pure "ixde-test-env-root".toUTF8
  let forkBase := Address.b2m16Pure "ixde-test-fork-base".toUTF8
  let evidence := Address.b2m16Pure "ixde-test-certiwhir-proof".toUTF8
  let r0 := initRepo
  let some wcId := findWorkspace r0 "default" | throw (IO.userError "missing default")
  let some wc := findCommit r0 wcId | throw (IO.userError "missing wc")
  let wr := WorkspaceRevision.fromCommit r0 wc envRoot (some forkBase) (some evidence)
  let enc := wr.encode
  check "WorkspaceRevision starts with E9 0A 00 06 00"
    (enc.size ≥ 5 && enc[0]! == 0xE9 && enc[1]! == 0x0A && enc[2]! == 0x00 && enc[3]! == 0x06 && enc[4]! == 0x00)
  check "WorkspaceRevision binary roundtrip"
    (match WorkspaceRevision.decode enc with | .ok wr' => wr' == wr | .error _ => false)
  check "WorkspaceRevision rejects trailing byte" ((WorkspaceRevision.decode (enc.push 0x00)).isOk == false)

  -- Build a full 256-entry curated manifest (depth = 8 -> EXACT 513 B path-only proof!)
  let mut entries256 : Array Ix.Margin.MarginEntry := Array.mkEmpty 256
  for i in [:256] do
    let addr := Address.b2m16Pure s!"curated-constant-{i}".toUTF8
    entries256 := entries256.push { address := addr, name := some s!"C.{i}" }
  let .ok man256 := CuratedManifest.build entries256 (some evidence)
    | throw (IO.userError "build 256-entry manifest failed")
  check "256-entry binary CuratedManifest roundtrip (ZERO JSON)"
    (match CuratedManifest.decode man256.encode with | .ok m' => m' == man256 | .error _ => false)
  let target256 := entries256[173]!.address
  let .ok proof513 := man256.proveInclusionBytes target256
    | throw (IO.userError "proveInclusion 256 failed")
  check "256-entry path-only MarginProof is EXACT 513 B" (proof513.size == 513)
  check "513 B MarginProof verifies cleanly"
    (CuratedManifest.verifyInclusionBytes man256.root target256 proof513)
  check "256-entry B2M16 Margin root matches Rust ixde-git golden vector bit-for-bit"
    (hexOfBytes man256.root.hash ==
      "8d0cd653cfe839f531af1871efdc2cd41e1b1ac19b02c6f19726beac6827c3d789691f0224666fe512aa6371ec30d45c1792390b5e186ee9660c4858e028def6")
  check "513 B MarginProof digest matches Rust ixde-git golden vector bit-for-bit"
    (hexOfBytes (Address.b2m16Pure proof513).hash ==
      "5a15cfbbc51b5672ed883a03118e7a2be8e08e955f64e384f783542b95f541e8fbed6a5185bcfc20f1d62086e432c6fd17a4808c4f49bcf3b2c2a56e8375a064")
  let mut tampered513 := proof513
  tampered513 := tampered513.set! 200 (tampered513[200]! ^^^ 0x01)
  check "513 B MarginProof rejects 1-bit flip"
    (!CuratedManifest.verifyInclusionBytes man256.root target256 tampered513)

  -- Build a 128-entry curated manifest (depth = 7 -> EXACT 513 B embedded-leaf proof!)
  let entries128 := entries256.extract 0 128
  let .ok man128 := CuratedManifest.build entries128
    | throw (IO.userError "build 128-entry manifest failed")
  let target128 := entries128[77]!.address
  let .ok emb513 := man128.proveInclusionEmbeddedBytes target128
    | throw (IO.userError "proveInclusionEmbedded 128 failed")
  check "128-entry embedded-leaf MarginEmbeddedProof is EXACT 513 B" (emb513.size == 513)
  check "513 B MarginEmbeddedProof verifies and recovers exact leaf"
    (CuratedManifest.verifyInclusionEmbeddedBytes man128.root emb513 == some target128)
  let mut tamperedEmb := emb513
  tamperedEmb := tamperedEmb.set! 33 (tamperedEmb[33]! ^^^ 0x80)
  check "513 B MarginEmbeddedProof rejects 1-bit flip in embedded leaf"
    (CuratedManifest.verifyInclusionEmbeddedBytes man128.root tamperedEmb == none)

  -- Tamper 1 bit in binary CuratedManifest root -> must fail closed on decode
  let mut badMan := man128.encode
  badMan := badMan.set! 10 (badMan[10]! ^^^ 0x01)
  check "CuratedManifest binary decode rejects 1-bit root tamper"
    ((CuratedManifest.decode badMan).isOk == false)

def main : IO UInt32 := do
  IO.println "=== IxDE 0.7 Gate G1 StoreTest ==="
  testPreIxon
  testJjStoreWorkflow
  testScalability
  testWorkspaceRevisionAndMargin513
  IO.println "=== ALL IxDE Gate G1 StoreTest CHECKS PASSED ==="
  return 0
