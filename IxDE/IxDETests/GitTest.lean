import IxDE.Git

/-!
# `IxDETests.GitTest` — Real-`git` End-to-End & Negative-Control Suite for Pure Lean `IxDE.Git`

Exercises REAL `git init --object-format=sha256 --ref-format=reftable` (plus format-agnostic
SHA-1/`files`), Class-Based 3B Git-Diet (`anchored`/`all`/`none`, `P2-12` closed!), exact
`152 B` `E9 03` `IXPT v1.0` pointers, local `IxStore v10` hydration, 1-bit tamper rejection
(inline blob, `.ixptr` pointer, `E9 08` outboard, streamed `16 KiB` chunk), atomic CAS
orphan/headless refs reusing Lean's canonical `IxDE.{Store,Wiki,Issues,AgentM,IxNS}` codecs,
and real `git fsck --full --strict` passing exit 0!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

open Ix
open IxDE.AgentM.Wire
open IxDE.Wiki.Wire
open IxDE.Store
open IxDE.Wiki
open IxDE.Issues
open IxDE.Issues.Reviews
open IxDE.AgentM
open IxDE.IxNS
open IxDE.Git

private structure TestCounter where
  passed : IO.Ref Nat

private def assertTrue (c : TestCounter) (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"FAIL: {label}"
  c.passed.modify (· + 1)
  IO.println s!"  [PASS] {label}"

private def expectOk {α : Type} (label : String) (res : Except GitError α) : IO α :=
  match res with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"FAIL ({label}): unexpected error: {e}"

private def mkBytesPattern (len : Nat) (seed : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    let b : UInt8 := UInt8.ofNat ((i * 31 + seed.toNat * 17 + 7) % 256)
    out := out.push b
  return out

private def mkCertiWhirPayload (totalLen : Nat) (zk : Bool) (seed : UInt8) : ByteArray :=
  let sub : UInt8 := if zk then 0x05 else 0x04
  let hdr := ByteArray.mk #[0xF9, sub, 0x00, 0x06]
  let bodyLen := if totalLen ≥ 4 then totalLen - 4 else 0
  hdr ++ mkBytesPattern bodyLen seed

private def setByteAt (bs : ByteArray) (idx : Nat) (val : UInt8) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx val h
  else
    bs

private def flipBitAt (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx ((bs[idx]'h) ^^^ 0x01) h
  else
    bs

private def plantRawObjectInStore (repo : GitRepo) (addr : Address) (isPtr : Bool)
    (rawBytes : ByteArray) : IO Unit := do
  let (aa, bb, restInline, restPtr) := shardParts addr
  let leafName := if isPtr then restPtr else restInline
  let tip? ← expectOk "plant readRef" (← readRef repo OBJECTS_REF)
  let baseTree? ← match tip? with
    | none => pure none
    | some cid =>
      let info ← expectOk "plant readCommit" (← readCommit repo cid)
      pure (some info.tree)
  let (newTree, _) ← expectOk "plant putTreePathBlob"
    (← putTreePathBlob repo baseTree? [aa, bb, leafName] rawBytes)
  let newCommit ← expectOk "plant commitTree"
    (← commitTree repo newTree tip?.toList "test: plant tampered object")
  let _ ← expectOk "plant casRef" (← casRef repo OBJECTS_REF tip? newCommit)

private def testPlumbingAndFormats (c : TestCounter) (rootTmp : System.FilePath) : IO GitRepo := do
  IO.println "1. Real git init (SHA-256 + reftable & SHA-1 + files), .gitattributes, binary-safe blobs..."
  let sha256Dir := rootTmp / "repo-sha256-reftable"
  let repo ← expectOk "init sha256+reftable" (← initRepo sha256Dir .sha256 .reftable)
  assertTrue c "repo objectFormat == sha256" (repo.objectFormat == .sha256)
  assertTrue c "repo refFormat == reftable" (repo.refFormat == .reftable)

  let gitattrPath := sha256Dir / ".gitattributes"
  let gitattrTxt ← IO.FS.readFile gitattrPath
  assertTrue c ".gitattributes contains *.ix merge=ixvcs"
    ((gitattrTxt.splitOn "*.ix merge=ixvcs").length > 1)
  assertTrue c ".gitattributes contains *.ixp -delta"
    ((gitattrTxt.splitOn "*.ixp -delta").length > 1)

  -- Binary-safe blob roundtrip with NUL bytes & invalid UTF-8 bytes (0xFF, 0xFE, 0x80, 0xC0)
  let gnarly := ByteArray.mk #[0x00, 0xFF, 0xFE, 0x80, 0xC0, 0x00, 0x0A, 0x0D, 0x00, 0xE9, 0x03, 0x00]
  let blobOid ← expectOk "hashObjectWrite binary" (← hashObjectWrite repo gnarly)
  let sz ← expectOk "blobSize binary" (← blobSize repo blobOid)
  assertTrue c "cat-file -s exact binary size" (sz == gnarly.size)
  let readBack ← expectOk "readBlob binary" (← readBlob repo blobOid)
  assertTrue c "cat-file --batch binary-safe roundtrip (NUL + non-UTF-8)"
    (readBack.data == gnarly.data)

  -- Negative controls on validateRefName
  assertTrue c "validateRefName rejects embedded NUL"
    (!(validateRefName "refs/ixde/bad\x00name").isOk)
  assertTrue c "validateRefName rejects .."
    (!(validateRefName "refs/ixde/a..b").isOk)
  assertTrue c "validateRefName rejects .lock"
    (!(validateRefName "refs/ixde/wiki.lock").isOk)
  assertTrue c "validateRefName rejects missing refs/"
    (!(validateRefName "heads/main").isOk)
  assertTrue c "validateRefName accepts refs/ixde/wiki"
    ((validateRefName "refs/ixde/wiki").isOk)

  -- Format-agnostic SHA-1 + files repository check
  let sha1Dir := rootTmp / "repo-sha1-files"
  let repo1 ← expectOk "init sha1+files" (← initRepo sha1Dir .sha1 .files)
  assertTrue c "sha1+files objectFormat == sha1" (repo1.objectFormat == .sha1)
  assertTrue c "sha1+files refFormat == files" (repo1.refFormat == .files)
  let put1 ← expectOk "sha1+files objectPut" (← objectPut repo1 "sha1-files-ok".toUTF8 .raw .metadata .anchored)
  let got1 ← expectOk "sha1+files objectGetInline" (← objectGetInline repo1 put1.address)
  assertTrue c "sha1+files inline roundtrip" (got1.data == "sha1-files-ok".toUTF8.data)
  let _ ← expectOk "sha1+files git fsck --full --strict" (← fsck repo1)
  assertTrue c "sha1+files passes real git fsck --full --strict" true

  -- Canonical Git tree-entry sorting check (`foo-bar` < `foo.txt` < `foo/` subtree)
  let b1 ← expectOk "blob foo-bar" (← hashObjectWrite repo "b1".toUTF8)
  let b2 ← expectOk "blob foo.txt" (← hashObjectWrite repo "b2".toUTF8)
  let subTree ← expectOk "subtree foo" (← mkTree repo [{ mode := .blob, name := "inner", oid := b1 }])
  let sortedTree ← expectOk "mkTree canonical sort (foo-bar, foo.txt, foo/)"
    (← mkTree repo [
      { mode := .tree, name := "foo", oid := subTree },
      { mode := .blob, name := "foo.txt", oid := b2 },
      { mode := .blob, name := "foo-bar", oid := b1 }
    ])
  let listed ← expectOk "lsTree canonical sort" (← lsTree repo sortedTree)
  assertTrue c "canonical Git tree order matches git fsck: foo-bar < foo.txt < foo/"
    (listed.map (·.name) == ["foo-bar", "foo.txt", "foo"])
  let sortCommit ← expectOk "commit canonical sorted tree"
    (← commitTree repo sortedTree [] "test: canonical tree sorting")
  let _ ← expectOk "casRef refs/ixde/sort-check"
    (← casRef repo "refs/ixde/sort-check" none sortCommit)

  -- Atomic multi-ref casBatch: 1 stale ref aborts ENTIRE batch atomically!
  let cA ← expectOk "commit A" (← commitTree repo sortedTree [] "batch A" 1)
  let cB ← expectOk "commit B" (← commitTree repo sortedTree [] "batch B" 2)
  let _ ← expectOk "casBatch create 2 refs"
    (← casBatch repo [
      RefUpdate.create "refs/ixde/batch-a" cA,
      RefUpdate.create "refs/ixde/batch-b" cA
    ])
  match ← casBatch repo [
    RefUpdate.update "refs/ixde/batch-a" (some cA) cB,
    RefUpdate.update "refs/ixde/batch-b" none cB -- stale (exists as cA!)
  ] with
  | .error (.refConflict r _ _) =>
    let afterA ← expectOk "readRef batch-a after aborted batch" (← readRef repo "refs/ixde/batch-a")
    assertTrue c "atomic casBatch aborts ALL refs when any ref is stale"
      (r == "refs/ixde/batch-b" && afterA == some cA)
  | _ =>
    assertTrue c "atomic casBatch with stale second ref MUST fail with RefConflict" false
  -- P2-1: `initRepo` handles leading-`-` path safely via `--`!
  let dashDir := rootTmp / "-leading-dash-repo"
  let repoDash ← expectOk "P2-1 initRepo leading-dash path" (← initRepo dashDir .sha256 .reftable)
  let _ ← expectOk "P2-1 leading-dash fsck" (← fsck repoDash)
  assertTrue c "P2-1: initRepo handles leading-`-` path safely via `--` and passes fsck"
    (repoDash.objectFormat == .sha256)

  -- P2-2: Symbolic ref rejection in `readRef` + `--no-deref` in `casBatch`!
  let _ ← expectOk "P2-2 create protected ref"
    (← casRef repo "refs/heads/protected-target" none cA)
  let _ ← expectOk "P2-2 create symbolic ref trap"
    (← runGitText #["--git-dir", repo.commonDir.toString, "symbolic-ref",
      "refs/ixde/sym-trap", "refs/heads/protected-target"])
  match ← readRef repo "refs/ixde/sym-trap" with
  | .error (.invalidRefName r _) =>
    assertTrue c "P2-2: readRef rejects symbolic ref fail-closed" (r == "refs/ixde/sym-trap")
  | _ =>
    assertTrue c "P2-2: readRef MUST reject symbolic ref" false
  -- Even if someone tries casRef on the symref, `--no-deref` prevents overwriting protected-target!
  let _ ← casRef repo "refs/ixde/sym-trap" (some cA) cB
  let protAfter ← expectOk "P2-2 readRef protected-target" (← readRef repo "refs/heads/protected-target")
  assertTrue c "P2-2: casRef --no-deref NEVER overwrites target of symbolic ref"
    (protAfter == some cA)
  -- Remove sym-trap so final fsck is pristine
  let _ ← runGitText #["--git-dir", repo.commonDir.toString, "update-ref", "--no-deref", "-d", "refs/ixde/sym-trap"]

  -- P2-3: `revParse --end-of-options` & bounded `readBlob`
  let rpOk ← expectOk "P2-3 revParse valid ref" (← revParse repo "refs/heads/protected-target")
  assertTrue c "P2-3: revParse resolves valid ref and rejects leading-`-` flag"
    (rpOk == some cA && !(← revParse repo "--all").isOk)
  let bigBlobOid ← expectOk "P2-3 hashObjectWrite 256B" (← hashObjectWrite repo (mkBytesPattern 256 33))
  match ← readBlob repo bigBlobOid (some 64) with
  | .error _ => assertTrue c "P2-3: readBlob enforces built-in maxBytes cap fail-closed" true
  | .ok _ => assertTrue c "P2-3: readBlob MUST enforce maxBytes cap" false
  return repo

private def testGitDietAndPointers (c : TestCounter) (repo : GitRepo)
    (storeDir : System.FilePath) : IO Unit := do
  IO.println "2. Class-Based 3B Git-Diet (anchored/all/none, P2-12 closed, 152 B IXPT v1.0, LocalV10Hydrator)..."
  let localStore : LocalV10Hydrator := { storeDir }
  let hydrator := localStore.toHydrator

  -- Small metadata (<= 64 KiB) inlines under all 3 policies
  let metaBytes := mkBytesPattern 512 1
  let outMeta ← expectOk "put metadata anchored"
    (← objectPutWithStore repo metaBytes .raw .metadata localStore .anchored)
  assertTrue c "metadata 512 B inlined under anchored" (!outMeta.isPointer)
  let gotMeta ← expectOk "get metadata" (← objectGetVerified repo outMeta.address (some hydrator))
  assertTrue c "metadata roundtrip verified" (gotMeta.data == metaBytes.data)

  -- CertiWHIR F9 04 00 06 milestone proof (120 KiB <= 600 KiB):
  -- inlined under anchored, forced to 152 B IXPT pointer under none!
  let cwBytes := mkCertiWhirPayload 122880 false 2
  let outCwAnchored ← expectOk "put CertiWHIR 120 KiB anchored"
    (← objectPutWithStore repo cwBytes .proof .anchoredMilestoneProof localStore .anchored)
  assertTrue c "CertiWHIR F9 04 120 KiB inlined under anchored" (!outCwAnchored.isPointer)
  let gotCw ← expectOk "get CertiWHIR inline" (← objectGetInline repo outCwAnchored.address)
  assertTrue c "CertiWHIR inline roundtrip verified" (gotCw.data == cwBytes.data)

  let cwZkBytes := mkCertiWhirPayload 80000 true 3
  let outCwNone ← expectOk "put CertiWHIR ZK 80 KiB under none"
    (← objectPutWithStore repo cwZkBytes .proof .anchoredMilestoneProof localStore .none)
  assertTrue c "CertiWHIR ZK 80 KiB forced to pointer under none" outCwNone.isPointer
  match outCwNone with
  | .pointer addr ptrOid rec_ _ =>
    let rawPtr ← expectOk "readBlob .ixptr" (← readBlob repo ptrOid)
    assertTrue c "IXPT v1.0 zero-hint pointer is EXACT 152 bytes" (rawPtr.size == 152)
    assertTrue c "IXPT v1.0 header bytes [E9, 03, 00, 06]"
      (rawPtr[0]! == 0xE9 && rawPtr[1]! == 0x03 && rawPtr[2]! == 0x00 && rawPtr[3]! == 0x06)
    assertTrue c "IxPtrV10 decode roundtrip matches record"
      (match IxPtrV10.decode rawPtr with | .ok r => r == rec_ | .error _ => false)
    let v10Path := localStore.objectPath addr
    assertTrue c "LocalV10Hydrator persisted payload under v10/<b0>/<b1>/<b2>/<122-hex>"
      (← v10Path.pathExists)
    let hydrated ← expectOk "hydrateVerified CertiWHIR ZK"
      (← objectGetVerified repo addr (some hydrator))
    assertTrue c "LocalV10Hydrator chunk-streamed hydration bit-exact" (hydrated.data == cwZkBytes.data)
    -- Negative controls on IxPtrV10.decode
    let devPtr := setByteAt rawPtr 2 0xFF
    assertTrue c "IxPtrV10.decode rejects 0xFF dev version" (!(IxPtrV10.decode devPtr).isOk)
    let badRsv := setByteAt rawPtr 6 0x01
    assertTrue c "IxPtrV10.decode rejects non-zero reserved byte" (!(IxPtrV10.decode badRsv).isOk)
    let badTag := setByteAt rawPtr 1 0x04
    assertTrue c "IxPtrV10.decode rejects bad tag" (!(IxPtrV10.decode badTag).isOk)
    let trailing := rawPtr.push 0x00
    assertTrue c "IxPtrV10.decode rejects trailing byte" (!(IxPtrV10.decode trailing).isOk)
    let badKind := setByteAt rawPtr 4 0x7F
    assertTrue c "IxPtrV10.decode rejects unknown object_kind" (!(IxPtrV10.decode badKind).isOk)
    let badClass := setByteAt rawPtr 5 0x7F
    assertTrue c "IxPtrV10.decode rejects unknown object_class" (!(IxPtrV10.decode badClass).isOk)
    let badChunk := setByteAt rawPtr 144 0x01
    assertTrue c "IxPtrV10.decode rejects wrong chunk_size" (!(IxPtrV10.decode badChunk).isOk)
    let truncated := rawPtr.extract 0 151
    assertTrue c "IxPtrV10.decode rejects truncated 151 B header" (!(IxPtrV10.decode truncated).isOk)
    -- Invalid UTF-8 fetch_hint (hint_count = 1, hint_len = 2, bytes = [0xFF, 0xFE])
    let badUtf8Hint := setByteAt rawPtr 148 0x01 ++ ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xFF, 0xFE]
    assertTrue c "IxPtrV10.decode rejects non-UTF-8 fetch_hint" (!(IxPtrV10.decode badUtf8Hint).isOk)
  | .inline _ _ =>
    assertTrue c "expected pointer outcome under none" false

  -- P2-12 negative control: non-CertiWHIR > 64 KiB forced to pointer EVEN under `all`!
  let nonCw80k := mkBytesPattern 80000 4
  let outNonCwMile ← expectOk "P2-12 anchoredMilestoneProof non-CertiWHIR under all"
    (← objectPutWithStore repo nonCw80k .proof .anchoredMilestoneProof localStore .all)
  assertTrue c "P2-12: non-CertiWHIR 80 KiB milestone forced to pointer even under `all`"
    outNonCwMile.isPointer

  let nonCwEph := ByteArray.mk #[0xF9, 0x00, 0x00, 0x06] ++ mkBytesPattern 70000 5
  let outNonCwEph ← expectOk "P2-12 ephemeralProof non-CertiWHIR under all"
    (← objectPutWithStore repo nonCwEph .proof .ephemeralProof localStore .all)
  assertTrue c "P2-12: non-CertiWHIR (F9 00) 70 KiB ephemeral forced to pointer even under `all`"
    outNonCwEph.isPointer

  let devCw := ByteArray.mk #[0xF9, 0x04, 0xFF, 0x00] ++ mkBytesPattern 70000 6
  let outDevCw ← expectOk "P2-12 dev-versioned F9 04 FF 00 under all"
    (← objectPutWithStore repo devCw .proof .anchoredMilestoneProof localStore .all)
  assertTrue c "P2-12: dev-versioned F9 04 FF 00 forced to pointer even under `all`"
    outDevCw.isPointer

  -- buildCache & heavyBlob ALWAYS pointer even when tiny (128 B) under `all`
  let tinyCache := mkBytesPattern 128 7
  let outCache ← expectOk "put buildCache under all"
    (← objectPutWithStore repo tinyCache .cache .buildCache localStore .all)
  assertTrue c "buildCache 128 B forced to 152 B pointer under `all`" outCache.isPointer

  let tinyHeavy := mkBytesPattern 128 8
  let outHeavy ← expectOk "put heavyBlob under all"
    (← objectPutWithStore repo tinyHeavy .blob .heavyBlob localStore .all)
  assertTrue c "heavyBlob 128 B forced to 152 B pointer under `all`" outHeavy.isPointer

  -- Payload > 600 KiB (620 KiB even with valid CertiWHIR header) forced to pointer + hydrated!
  let over600k := mkCertiWhirPayload 634880 false 9
  let outOver ← expectOk "put 620 KiB CertiWHIR under all"
    (← objectPutWithStore repo over600k .proof .anchoredMilestoneProof localStore .all)
  assertTrue c "> 600 KiB (620 KiB) CertiWHIR forced to 152 B pointer under `all`" outOver.isPointer
  let hydOver ← expectOk "hydrate 620 KiB (39 chunks)"
    (← objectGetVerified repo outOver.address (some hydrator))
  assertTrue c "620 KiB 39-chunk B2M16 streaming hydration verified bit-exact"
    (hydOver.data == over600k.data)

  -- Pointer with fetchHints roundtrips too
  let hintedOb := generateOutboard tinyHeavy
  let hintedPtr ← expectOk "IxPtrV10 with fetchHints"
    (IxPtrV10.fromOutboard hintedOb .blob .heavyBlob ["https://cas.example/v10", "local://store"])
  let hintedEnc ← expectOk "encode hinted IxPtrV10" hintedPtr.encode
  assertTrue c "IxPtrV10 with 2 fetchHints decodes identically"
    (match IxPtrV10.decode hintedEnc with | .ok r => r == hintedPtr | .error _ => false)

private def testTamperControls (c : TestCounter) (repo : GitRepo)
    (storeDir : System.FilePath) : IO Unit := do
  IO.println "3. Fail-closed 1-bit tamper & > 600 KiB inline ceiling rejection..."
  let localStore : LocalV10Hydrator := { storeDir }

  -- (a) Oversized > 600 KiB inline blob planted directly into Git tree rejected BEFORE read!
  let huge := mkBytesPattern (INLINE_MILESTONE_PROOF_MAX_BYTES + 1024) 11
  let hugeAddr := Address.b2m16Pure huge
  plantRawObjectInStore repo hugeAddr false huge
  match ← objectGetEntry repo hugeAddr with
  | .error (.corruptRepository msg) =>
    assertTrue c "> 600 KiB planted inline blob rejected fail-closed via cat-file -s"
      ((msg.splitOn "hard ceiling").length > 1)
  | _ =>
    assertTrue c "> 600 KiB planted inline blob MUST be rejected" false

  -- (b) 1-bit flip on inline blob rejected with IntegrityMismatch
  let goodInline := mkBytesPattern 2048 12
  let goodAddr := Address.b2m16Pure goodInline
  let flippedInline := flipBitAt goodInline 777
  plantRawObjectInStore repo goodAddr false flippedInline
  match ← objectGetEntry repo goodAddr with
  | .error (.integrityMismatch a _ _) =>
    assertTrue c "1-bit tamper on inline blob rejected with IntegrityMismatch" (a == goodAddr)
  | _ =>
    assertTrue c "1-bit tamper on inline blob MUST fail with IntegrityMismatch" false

  -- (c) 1-bit flip on .ixptr pointer blob rejected
  let multiChunk := mkBytesPattern (16384 * 5 + 333) 13 -- 6 chunks (82,253 B)
  let ob := generateOutboard multiChunk
  let ptr ← expectOk "ptr for multiChunk" (IxPtrV10.fromOutboard ob .blob .heavyBlob)
  let ptrBytes ← expectOk "encode ptr" ptr.encode
  let flippedPtr := flipBitAt ptrBytes 20 -- flips 1 bit inside b2m16_root
  plantRawObjectInStore repo ob.b2m16Root true flippedPtr
  match ← objectGetEntry repo ob.b2m16Root with
  | .error (.integrityMismatch a _ _) =>
    assertTrue c "1-bit tamper on .ixptr b2m16_root rejected with IntegrityMismatch" (a == ob.b2m16Root)
  | _ =>
    assertTrue c "1-bit tamper on .ixptr MUST fail" false

  -- Now store valid pointer + payload in LocalV10Hydrator for streaming tamper tests
  let multiChunk2 := mkBytesPattern (16384 * 5 + 555) 14 -- 6 chunks
  let outMulti ← expectOk "put multiChunk2 heavyBlob"
    (← objectPutWithStore repo multiChunk2 .blob .heavyBlob localStore .anchored)
  match outMulti with
  | .pointer _ _ rec2 ob2 =>
    -- (d1) 1-bit flip in E9 08 outboard bytes rejected by VerifiedB2m16Outboard.verifyNew
    let badObBytes := flipBitAt ob2.outboardBytes (ob2.outboardBytes.size - 1)
    let badObHydrator : ObjectHydrator := {
      fetchOutboard := fun _ => pure (.ok badObBytes)
      fetchChunk := localStore.toHydrator.fetchChunk
    }
    match ← hydrateVerified rec2 badObHydrator with
    | .error (.integrityMismatch a _ _) =>
      assertTrue c "1-bit tamper on E9 08 outboard rejected before any chunk read"
        (a == rec2.outboardAddr)
    | _ =>
      assertTrue c "1-bit tamper on E9 08 outboard MUST fail" false

    -- (d2) 1-bit flip in internal node pair inside B2m16StreamVerifier rejected immediately!
    let vOb ← expectOk "verifyNew clean outboard"
      (match VerifiedB2m16Outboard.verifyNew rec2.b2m16Root rec2.outboardAddr
          rec2.byteLen.toNat ob2.outboardBytes with
       | .ok v => .ok v
       | .error e => .error (.b2m16VerificationFailed rec2.b2m16Root 0 e.toMessage))
    let sv0 := vOb.intoStreamVerifier
    let svBadNode : B2m16StreamVerifier := {
      sv0 with outboardBytes := flipBitAt sv0.outboardBytes 16
    }
    let ch0 := (sliceChunk multiChunk2 0).getD ByteArray.empty
    match svBadNode.verifyNextChunk ch0 with
    | .error (.nodeHashMismatch 0 _ _) =>
      assertTrue c "1-bit flip in internal B2M16 node pair rejected immediately at chunk #0" true
    | _ =>
      assertTrue c "1-bit flip in internal B2M16 node pair MUST reject with nodeHashMismatch" false

    -- (e) 1-bit flip in streamed 16 KiB leaf chunk #2 rejected IMMEDIATELY at chunk #2
    --     (chunk #3 is NEVER fetched or delivered to callback!)
    let deliveredRef ← IO.mkRef ([] : List Nat)
    let fetchedRef ← IO.mkRef ([] : List Nat)
    let tamperChunk2Hydrator : ObjectHydrator := {
      fetchOutboard := localStore.toHydrator.fetchOutboard
      fetchChunk := fun p idx => do
        fetchedRef.modify (· ++ [idx])
        match ← localStore.toHydrator.fetchChunk p idx with
        | .error e => return .error e
        | .ok ch =>
          if idx == 2 then return .ok (flipBitAt ch 4096) else return .ok ch
    }
    match ← hydrateStream rec2 tamperChunk2Hydrator (fun idx _ => do
      deliveredRef.modify (· ++ [idx])
      return .ok ()) with
    | .error (.b2m16VerificationFailed _ failIdx _) =>
      let delivered ← deliveredRef.get
      let fetched ← fetchedRef.get
      assertTrue c "1-bit flip in streamed 16 KiB chunk #2 fails at exact chunkIdx=2"
        (failIdx == 2 && delivered == [0, 1] && fetched == [0, 1, 2])
    | _ =>
      assertTrue c "1-bit flip in streamed chunk #2 MUST fail immediately at chunk #2" false
  | .inline _ _ =>
    assertTrue c "multiChunk2 expected pointer" false

  -- (f) P1-5 Adversarial Test: Pre-verification OOM DoS pointer (64 GiB & UInt64.MAX) rejected
  --     IMMEDIATELY before allocation or fetching!
  let fetchCalledRef ← IO.mkRef false
  let spyHydrator : ObjectHydrator := {
    fetchOutboard := fun _ => do fetchCalledRef.set true; return .ok ByteArray.empty
    fetchChunk := fun _ _ => do fetchCalledRef.set true; return .ok ByteArray.empty
  }
  let ptr64GiB : IxPtrV10 := {
    b2m16Root := Address.b2m16Pure "oom-64gib".toUTF8
    outboardAddr := Address.b2m16Pure "oom-ob".toUTF8
    byteLen := 0x0000001000000000
  }
  let ptrU64Max : IxPtrV10 := { ptr64GiB with byteLen := 0xFFFFFFFFFFFFFFFF }
  let res64G ← hydrateVerified ptr64GiB spyHydrator
  let resMax ← hydrateVerified ptrU64Max spyHydrator
  let spyCalled ← fetchCalledRef.get
  assertTrue c "P1-5: hydrateVerified rejects 64 GiB & UInt64.MAX IXPT pointers BEFORE allocation or fetch"
    ((match res64G with | .error (.invalidPointer _) => true | _ => false) &&
     (match resMax with | .error (.invalidPointer _) => true | _ => false) &&
     !spyCalled)

  -- (g) P1-6 Adversarial Tests: LocalV10Hydrator O(N) pread + symlink/size-mismatch rejection!
  let multi10 := mkBytesPattern (16384 * 10 + 123) 19 -- 11 chunks (163,963 B)
  let out10 ← expectOk "P1-6 put 11-chunk payload"
    (← objectPutWithStore repo multi10 .blob .heavyBlob localStore .anchored)
  match out10 with
  | .pointer addr10 _ rec10 ob10 =>
    let hyd10 ← expectOk "P1-6 O(N) pread 11-chunk hydration"
      (← objectGetVerified repo addr10 (some localStore.toHydrator))
    assertTrue c "P1-6: LocalV10Hydrator O(N) pread chunk reader hydrates 11 chunks bit-exact"
      (hyd10.data == multi10.data)
    -- Size-mismatch file rejected BEFORE reading chunks!
    let badSizeStore : LocalV10Hydrator := { storeDir := storeDir / "bad-size" }
    let _ ← expectOk "P1-6 write padded payload" (← badSizeStore.writeV10At addr10 (multi10.push 0x00))
    let _ ← expectOk "P1-6 write valid ob" (← badSizeStore.writeV10At ob10.outboardAddr ob10.outboardBytes)
    assertTrue c "P1-6: LocalV10Hydrator rejects size-mismatched payload file fail-closed"
      (!(← hydrateVerified rec10 badSizeStore.toHydrator).isOk)
    -- Symlink at v10 object path rejected via O_NOFOLLOW + symlinkMetadata!
    let symStore : LocalV10Hydrator := { storeDir := storeDir / "sym-store" }
    let symObjPath := symStore.objectPath addr10
    if let some par := symObjPath.parent then IO.FS.createDirAll par
    IxDE.Server.Unix.createSymlink (localStore.objectPath addr10).toString symObjPath.toString
    let _ ← expectOk "P1-6 write ob for symStore" (← symStore.writeV10At ob10.outboardAddr ob10.outboardBytes)
    assertTrue c "P1-6: LocalV10Hydrator refuses symlinked v10 blob (O_NOFOLLOW)"
      (!(← symStore.readV10 addr10).isOk && !(← hydrateVerified rec10 symStore.toHydrator).isOk)
    -- P2-4: atomicPublishFileNoFollow refuses to overwrite a symlink target!
    assertTrue c "P2-4: atomicPublishFileNoFollow refuses symlink destination"
      (!(← atomicPublishFileNoFollow symObjPath "nope".toUTF8).isOk)
  | .inline _ _ =>
    assertTrue c "P1-6 expected pointer for heavyBlob" false

  -- (h) P2-5 Adversarial Tests:
  -- 1. Planted > 64 KiB non-CertiWHIR inline blob rejected on READ!
  let badInline70k := mkBytesPattern 70000 44
  let badInline70kAddr := Address.b2m16Pure badInline70k
  plantRawObjectInStore repo badInline70kAddr false badInline70k
  match ← objectGetEntry repo badInline70kAddr with
  | .error (.corruptRepository msg) =>
    assertTrue c "P2-5: objectGetEntry rejects planted > 64 KiB non-CertiWHIR inline blob on read"
      ((msg.splitOn "Git-Diet").length > 1)
  | _ =>
    assertTrue c "P2-5: planted > 64 KiB non-CertiWHIR inline blob MUST be rejected on read" false
  -- 2. objectPutPointers rejects conflicting duplicate b2m16Root in batch!
  let dupRoot := Address.b2m16Pure "dup-ptr-root".toUTF8
  let dupPtr1 : IxPtrV10 := {
    b2m16Root := dupRoot, outboardAddr := Address.b2m16Pure "ob1".toUTF8, byteLen := 100
  }
  let dupPtr2 : IxPtrV10 := {
    b2m16Root := dupRoot, outboardAddr := Address.b2m16Pure "ob2".toUTF8, byteLen := 200
  }
  assertTrue c "P2-5: objectPutPointers fails closed on conflicting duplicate b2m16Root"
    (!(← objectPutPointers repo [dupPtr1, dupPtr2]).isOk)

private def testOrphanRefsAndCas (c : TestCounter) (repo : GitRepo) : IO Unit := do
  IO.println "4. Orphan/headless refs with atomic CAS & stale-oldoid conflict rejection (canonical IxDE codecs)..."
  let a1 := Address.b2m16Pure "ref-test-a1".toUTF8
  let a2 := Address.b2m16Pure "ref-test-a2".toUTF8
  let a3 := Address.b2m16Pure "ref-test-a3".toUTF8
  let a4 := Address.b2m16Pure "ref-test-a4".toUTF8

  -- 4a. refs/ixde/wiki (IxDE.Wiki.WikiPageOp E9 18)
  let wikiOp1 : WikiPageOp := {
    pageId := "arch-plan"
    slug := "plans/arch"
    lamportTs := 1
    author := "alice"
    parents := []
    action := .create "Architecture Plan" "See ixon://..." [a1] ["design"]
  }
  let wRes1 ← expectOk "writeWikiOpCas v1" (← writeWikiOpCas repo none wikiOp1)
  let wRead1 ← expectOk "readWikiOp v1" (← readWikiOp repo)
  assertTrue c "refs/ixde/wiki E9 18 roundtrip via IxDE.Wiki"
    (match wRead1 with | some r => r.value == wikiOp1 && r.commitOid == wRes1.commitOid | none => false)

  let wikiOp2 : WikiPageOp := {
    pageId := "arch-plan"
    slug := "plans/arch"
    lamportTs := 2
    author := "bob"
    parents := [wRes1.recordAddr]
    action := .edit (some "Architecture Plan v2") none [a2] ["reviewed"] []
  }
  let wRes2 ← expectOk "writeWikiOpCas v2 (valid oldoid)"
    (← writeWikiOpCas repo (some wRes1.commitOid) wikiOp2)
  match ← writeWikiOpCas repo (some wRes1.commitOid) wikiOp2 with
  | .error (.refConflict r exp act) =>
    assertTrue c "refs/ixde/wiki rejects stale oldoid with RefConflict"
      (r == REF_IXDE_WIKI && exp == some wRes1.commitOid && act == some wRes2.commitOid)
  | _ =>
    assertTrue c "refs/ixde/wiki stale oldoid MUST fail with RefConflict" false

  -- 4b. refs/ixde/issues (IxDE.Issues.IssueOp E9 19) + ReviewRecord (E9 1A)
  let issueOp1 : IssueOp := {
    lamportTs := 10
    author := "alice"
    parents := []
    kind := .create "Close P2-12" "Enforce CertiWHIR header > 64 KiB" ["p0", "git"]
      (.requireWitness [.certiWhir, .elabV2] (some a1))
  }
  let iRes1 ← expectOk "writeIssueOpCas v1" (← writeIssueOpCas repo none issueOp1)
  let iRead1 ← expectOk "readIssueOp v1" (← readIssueOp repo)
  assertTrue c "refs/ixde/issues E9 19 roundtrip via IxDE.Issues"
    (match iRead1 with | some r => r.value == issueOp1 | none => false)

  let fakePqSig := ByteArray.mk #[0xF9, 0x22, 0x00, 0x06] ++ mkBytesPattern 4627 21
  let revRec : ReviewRecord := {
    lamportTs := 11
    reviewer := "carol"
    targetLane := "main"
    baseRev := iRes1.commitOid
    candidateRev := wRes2.commitOid
    verdict := .approved
    summary := "All proofs verified"
    milestoneProofAddr := some a3
    pqSignature := some fakePqSig
  }
  let rRes1 ← expectOk "writeReviewRecordCas on refs/ixde/issues"
    (← writeReviewRecordCas repo (some iRes1.commitOid) revRec REF_IXDE_ISSUES)
  let rRead1 ← expectOk "readReviewRecord on refs/ixde/issues"
    (← readReviewRecord repo REF_IXDE_ISSUES)
  assertTrue c "refs/ixde/issues E9 1A ReviewRecord roundtrip via IxDE.Issues.Reviews"
    (match rRead1 with | some r => r.value == revRec | none => false)
  match ← writeIssueOpCas repo (some iRes1.commitOid) issueOp1 with
  | .error (.refConflict r _ act) =>
    assertTrue c "refs/ixde/issues rejects stale oldoid with RefConflict"
      (r == REF_IXDE_ISSUES && act == some rRes1.commitOid)
  | _ =>
    assertTrue c "refs/ixde/issues stale oldoid MUST fail with RefConflict" false

  -- 4c. refs/ixde/agents/<id> (IxDE.AgentM.EventsLogEnvelope E9 0B)
  let epHdr : EpisodeHeader := {
    signatureName := "IxDE.Git.Agent"
    planAddr := a1
    grantAddr := a2
    envRoot := a3
    budget := 1000
  }
  let evEntry : WireEventEntry := {
    ordinal := 0
    opAddr := a1
    responseAddr := a2
    meterDelta := Meter.zero
  }
  let evLog := EventsLogEnvelope.build epHdr [evEntry] Meter.zero
  let aRes1 ← expectOk "writeAgentEventsCas v1"
    (← writeAgentEventsCas repo "agent-alpha" none evLog)
  let aRead1 ← expectOk "readAgentEvents v1" (← readAgentEvents repo "agent-alpha")
  assertTrue c "refs/ixde/agents/agent-alpha E9 0B roundtrip via IxDE.AgentM"
    (match aRead1 with | some r => r.value == evLog | none => false)
  match ← writeAgentEventsCas repo "agent-alpha" none evLog with
  | .error (.refConflict r exp act) =>
    assertTrue c "refs/ixde/agents/agent-alpha rejects create-only conflict with RefConflict"
      (r == "refs/ixde/agents/agent-alpha" && exp == none && act == some aRes1.commitOid)
  | _ =>
    assertTrue c "refs/ixde/agents/agent-alpha create-only conflict MUST fail" false

  -- 4d. refs/ixde/ns (IxDE.IxNS.EpochCheckpointV1 EA 07)
  let dummySig : PqSignature := {
    alg := .slhDsaBlake2b256s
    signerKeyAddr := a1
    sigBytes := mkBytesPattern 64 22
  }
  let cpSigned : EpochCheckpointV1 := {
    version := 0x0006
    chainId := 7
    zoneAid := a1
    epochSeq := 42
    prevCheckpoint := some a2
    genesisStateRoot := a3
    stateRoot := a4
    envRoot := some a1
    finality := .localSelfSigned dummySig
  }
  let nRes1 ← expectOk "writeNsCheckpointCas v1" (← writeNsCheckpointCas repo none cpSigned)
  let nRead1 ← expectOk "readNsCheckpoint v1" (← readNsCheckpoint repo)
  assertTrue c "refs/ixde/ns EA 07 EpochCheckpointV1 roundtrip via IxDE.IxNS"
    (match nRead1 with | some r => r.value == cpSigned | none => false)
  let cp2 : EpochCheckpointV1 := { cpSigned with epochSeq := 43 }
  let nRes2 ← expectOk "writeNsCheckpointCas v2"
    (← writeNsCheckpointCas repo (some nRes1.commitOid) cp2)
  match ← writeNsCheckpointCas repo (some nRes1.commitOid) cp2 with
  | .error (.refConflict r exp act) =>
    assertTrue c "refs/ixde/ns rejects stale oldoid with RefConflict"
      (r == REF_IXDE_NS && exp == some nRes1.commitOid && act == some nRes2.commitOid)
  | _ =>
    assertTrue c "refs/ixde/ns stale oldoid MUST fail with RefConflict" false

  -- 4e. refs/ixde/op-log (IxDE.Store.OpEntry E9 0B + WorkspaceRevision E9 0A)
  let wsList : List Workspace := [{ name := "default", wcCommitId := a1 }]
  let bmList : List Bookmark := [{ name := "main", commitId := a1 }]
  let opEntry : OpEntry := {
    opId := computeOpId 1 "init workspace" wsList bmList
    seq := 1
    description := "init workspace"
    workspaces := wsList
    bookmarks := bmList
  }
  let oRes1 ← expectOk "writeOpEntryCas v1" (← writeOpEntryCas repo none opEntry)
  let oRead1 ← expectOk "readOpEntry v1" (← readOpEntry repo)
  assertTrue c "refs/ixde/op-log E9 0B OpEntry roundtrip via IxDE.Store"
    (match oRead1 with | some r => r.value == opEntry | none => false)

  let wsRev : WorkspaceRevision := {
    commitId := a1
    changeId := a2
    predecessors := []
    parents := [a3]
    forkBase := some a4
    envRoot := a1
    preTreeAddr := a2
    nameMapAddr := a3
    evidenceAddr := some a4
  }
  let wrRes1 ← expectOk "writeWorkspaceRevisionCas on refs/ixde/op-log"
    (← writeWorkspaceRevisionCas repo (some oRes1.commitOid) wsRev REF_IXDE_OP_LOG)
  let wrRead1 ← expectOk "readWorkspaceRevision on refs/ixde/op-log"
    (← readWorkspaceRevision repo REF_IXDE_OP_LOG)
  assertTrue c "refs/ixde/op-log E9 0A WorkspaceRevision roundtrip via IxDE.Store"
    (match wrRead1 with | some r => r.value == wsRev | none => false)
  match ← writeOpEntryCas repo (some oRes1.commitOid) opEntry with
  | .error (.refConflict r exp act) =>
    assertTrue c "refs/ixde/op-log rejects stale oldoid with RefConflict"
      (r == REF_IXDE_OP_LOG && exp == some oRes1.commitOid && act == some wrRes1.commitOid)
  | _ =>
    assertTrue c "refs/ixde/op-log stale oldoid MUST fail with RefConflict" false

  -- P2-13: Checked writeOpEntryCas rejects malformed <64 B Address & readOrphanBytes enforces maxBytes cap!
  let badOpEntry : OpEntry := { opEntry with opId := ⟨ByteArray.mk #[0x01, 0x02]⟩ }
  assertTrue c "P2-13: writeOpEntryCas fails closed on malformed non-64-byte Address (encodeOpEntryChecked)"
    (!(← writeOpEntryCas repo (some wrRes1.commitOid) badOpEntry).isOk)
  assertTrue c "P2-13: readOrphanBytes enforces configurable maxBytes cap before reading"
    (!(← readOrphanBytes repo REF_IXDE_WIKI "wiki-op.ixon" 8).isOk)

private def testFsckFinal (c : TestCounter) (repo : GitRepo) : IO Unit := do
  IO.println "5. Final real `git fsck --full --strict` verification..."
  let _ ← expectOk "git fsck --full --strict" (← fsck repo)
  assertTrue c "SHA-256 + reftable repo passes real `git fsck --full --strict` exit 0" true

def main : IO UInt32 := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let tmpRoot := System.FilePath.mk s!"/tmp/ixde-git-test-{pid}-{stamp}"
  IO.FS.createDirAll tmpRoot
  let passedRef ← IO.mkRef 0
  let c : TestCounter := { passed := passedRef }
  try
    let repo ← testPlumbingAndFormats c tmpRoot
    let storeDir := tmpRoot / "ix-store"
    testGitDietAndPointers c repo storeDir
    testTamperControls c repo storeDir
    testOrphanRefsAndCas c repo
    testFsckFinal c repo
    let total ← passedRef.get
    IO.println s!"\nALL {total} IxDE.Git E2E TESTS PASSED!"
    let _ ← (IO.FS.removeDirAll tmpRoot).toBaseIO
    return 0
  catch e =>
    let _ ← (IO.FS.removeDirAll tmpRoot).toBaseIO
    IO.eprintln s!"IxDE.Git test suite FAILED: {e}"
    return 1
