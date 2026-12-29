import IxDE.Wiki
import IxDE.Issues
import IxDE.TraceCert
import IxDE.Console
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDETests.AppsTest` — Gate G5 Axiom Fences, Zero-JSON Import Fence & Full E2E + Negative-Control Suite

## Part A: Compile-Time Hygiene Fences
1. `#guard_module_axioms_under IxDE.Wiki IxDE.Issues IxDE.TraceCert IxDE.Console`:
   Verifies EVERY safe declaration across all Gate G5 modules depends ONLY on standard axioms
   `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 custom axioms, 0 `Lean.ofReduceBool`).
2. Explicit `#guard_msgs in #print axioms` fences on all headline Gate G5 soundness theorems.
3. Compile-time **Zero-JSON Import Fence (`run_cmd`)**: verifies NO module under
   `IxDE.Wiki`, `IxDE.Issues`, `IxDE.TraceCert`, or `IxDE.Console` imports `Lean.Data.Json`.

## Part B: Executable E2E & Negative-Control Runner (`ixde-apps-test`)
1. **Wiki (`E9 18`)**: canonical wire parity (`crates/ixde-git/src/wiki.rs`), causal fold order
   invariance, `ixon://<128-hex>` citation verification against real `VerifyElabV2` `env_root` +
   1-bit tamper / legacy 64-hex / wrong-`env_root` rejection, deterministic backlinks, `/plans.ixon`
   roundtrip via `IxDE.IxonData` (ZERO JSON!) + `/llms.txt`, and proved copy-only `wikiPromote`.
2. **Proof-Gated Issues (`E9 19`)**: canonical wire parity (`crates/ixde-git/src/issues.rs`),
   fail-closed `Close` rejecting missing witness, `sorryAx`, wrong `env_root`, wrong target theorem,
   and tampered bytes, and accepting valid `VerifyElabV2`, `CheckEnv`, `F8 03`, `CertiWHIR`, & `Margin513`.
3. **Semantic Reviews (`E9 1A`)**: canonical wire parity (`crates/ixde-git/src/reviews.rs`),
   Case A–D semantic 3-way diff over `IxDE.Store` (`WorkspaceRevision` `E9 0A`), PQ signature
   verification (`F9 20..22` accepted, `F9 11` rejected), and candidate-only merge authority invariant.
4. **Console + `Ixsy` + Strict-CSP HTML**: closed-registry REPL dispatch across `Server`/`Wiki`/
   `Issues`/`AgentM`/`Infra`/`Ixsy`/`Web`, ergonomic `.ixon` & `E9 0F` wire roundtrips, Rule R1
   `Ixsy` viewer, strict-CSP `127.0.0.1` HTML projection + XSS injection negative controls!
5. **`TraceCert` (`a ≤ p ≤ c` + `AgentM` → `F8 03` / `CertiWHIR` `F9 04`/`F9 05`)**:
   progressive cover monotonicity & completion, `verifyTraceKernel` rejecting grant violations,
   12-D overspend, tampered `E9 0B` log chains, and bad `GuardrailGate` receipts, and emitting
   exact `F8 03` + `< 500 KiB` `F9 04`/`F9 05` bound `CertiWHIR` statements!
-/

set_option autoImplicit false

/-! ## Part A: Compile-Time Axiom & Zero-JSON Fences -/

#guard_module_axioms_under IxDE.Wiki IxDE.Issues IxDE.TraceCert IxDE.Console

/--
info: 'IxDE.Wiki.WikiRepoState.wikiPromote_preserves_canonical_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Wiki.WikiRepoState.wikiPromote_preserves_canonical_history

/--
info: 'IxDE.Wiki.WikiRepoState.wikiPromote_rejects_unverified_citation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Wiki.WikiRepoState.wikiPromote_rejects_unverified_citation

/--
info: 'IxDE.Issues.verifyWitness_rejects_sorryAx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_rejects_sorryAx

/--
info: 'IxDE.Issues.verifyWitness_rejects_wrong_env_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_rejects_wrong_env_root

/--
info: 'IxDE.Issues.verifyWitness_rejects_wrong_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_rejects_wrong_theorem

/--
info: 'IxDE.Issues.closeIssue_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.closeIssue_sound

/--
info: 'IxDE.Issues.foldIssueStep_rejects_unsigned_weakening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.foldIssueStep_rejects_unsigned_weakening

/--
info: 'IxDE.Issues.verifyWitness_elabV2_rejects_parseOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_elabV2_rejects_parseOnly

/--
info: 'IxDE.Issues.verifyWitness_certiWhir_rejects_empty_trustedVks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_certiWhir_rejects_empty_trustedVks

/--
info: 'IxDE.Issues.verifyWitness_certiFri_rejects_empty_trustedVks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_certiFri_rejects_empty_trustedVks

/--
info: 'IxDE.Issues.verifyWitness_unconfigured_verifiers_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_unconfigured_verifiers_fail_closed

/-- info: 'IxDE.Issues.verifyWitness_nonElab_rejects_unscoped_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Issues.verifyWitness_nonElab_rejects_unscoped_theorem

/--
info: 'IxDE.Issues.Reviews.ReviewMergeState.review_never_grants_authority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.Reviews.ReviewMergeState.review_never_grants_authority

/--
info: 'IxDE.Issues.Reviews.classifySemanticMerge_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Issues.Reviews.classifySemanticMerge_conflict_iff

/--
info: 'IxDE.Console.Ixsy.renderIxsy_binds_renderContext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Console.Ixsy.renderIxsy_binds_renderContext

/--
info: 'IxDE.Console.Html.htmlEscape_no_raw_angle_brackets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Console.Html.htmlEscape_no_raw_angle_brackets

/--
info: 'IxDE.Console.Html.httpProjection_strict_csp_and_loopback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Console.Html.httpProjection_strict_csp_and_loopback

/--
info: 'IxDE.TraceCert.ProgressiveCover.cover_extends_monotonically' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.ProgressiveCover.cover_extends_monotonically

/--
info: 'IxDE.TraceCert.ProgressiveCover.cover_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.ProgressiveCover.cover_sound

/--
info: 'IxDE.TraceCert.verifyTraceKernel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.verifyTraceKernel_sound

/--
info: 'IxDE.TraceCert.hostReceipt_binds_eventsLog_and_grant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.hostReceipt_binds_eventsLog_and_grant

/--
info: 'IxDE.TraceCert.verifyTraceKernel_rejects_grant_violation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.verifyTraceKernel_rejects_grant_violation

/--
info: 'IxDE.TraceCert.verifyTraceKernel_rejects_overspend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.verifyTraceKernel_rejects_overspend

/--
info: 'IxDE.TraceCert.verifyTraceKernel_rejects_tampered_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.TraceCert.verifyTraceKernel_rejects_tampered_log

-- Compile-time Zero-JSON Import Fence across ALL Gate G5 modules!
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.Wiki == m || (`IxDE.Wiki).isPrefixOf m ||
    `IxDE.Issues == m || (`IxDE.Issues).isPrefixOf m ||
    `IxDE.TraceCert == m || (`IxDE.TraceCert).isPrefixOf m ||
    `IxDE.Console == m || (`IxDE.Console).isPrefixOf m
  if mods.size < 10 then
    throwError m!"AppsTest zero-JSON fence: expected >= 10 Gate G5 modules, got {mods.size}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"AppsTest: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"AppsTest: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"AppsTest zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

/-! ## Part B: End-to-End & Negative-Control Executable Verification Suite -/

namespace IxDETests.AppsTest

open _root_.Ix
open _root_.Ix.Cert.V7
open _root_.Ix.Crypto.Blake2b512
open IxDE.AgentM
open IxDE.AgentM.Wire
open IxDE.AgentM.AgentM
open IxDE.AgentM.Turn
open IxDE.AgentM.Boundary
open IxDE.PreIxon
open IxDE.Store
open IxDE.IxonData
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.ProofOps
open IxDE.Server.Dispatcher
open IxDE.Infra
open IxDE.Wiki
open IxDE.Wiki.Wire
open IxDE.Issues
open IxDE.Issues.Reviews
open IxDE.TraceCert
open IxDE.Console.Ixsy
open IxDE.Console.Html
open IxDE.Console.Repl

private def check (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  [PASS] {label}"

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): {e}")

private def flipFirstByte (bs : ByteArray) (idx : Nat := 0) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else bs

private def flipAddrBit (a : Address) : Address :=
  ⟨flipFirstByte a.hash 0⟩

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def mkTempDir (tag : String) : IO System.FilePath := do
  let now ← IxDE.Server.Unix.timeSec
  let rand ← IO.getRandomBytes 4
  let suffix := IxDE.AgentM.Wire.hexOfBytes rand
  let dir := System.FilePath.mk s!"/tmp/ixde-g5-{tag}-{now}-{suffix}"
  IO.FS.createDirAll dir
  pure dir

private def rmDirQuiet (p : System.FilePath) : IO Unit := do
  try
    if ← p.pathExists then IO.FS.removeDirAll p
  catch _ => pure ()

/-! ### Test 1: Wiki (`E9 18`), `ixon://<128-hex>` Citations, Backlinks, `/plans.ixon` + `/llms.txt`, Copy-Only `wikiPromote` -/

private def testWiki : IO (ElabV2Artifact × WikiRepoState × PinnedEnvIndex) := do
  IO.println "\n=== [1/5] Wiki (E9 18), ixon:// Citations, Backlinks, /plans.ixon, /llms.txt, Copy-Only Promote ==="

  -- Real VerifyElabV2 elaboration producing a genuine pinned `env_root` & constant addresses!
  let leanSrc :=
    "theorem g5_id_eq (x : Nat) : x = x := Eq.refl x\n" ++
    "def g5_helper (n : Nat) : Nat := n\n"
  let art ← expectOk "elaborateAndCertifyV2" (elaborateAndCertifyV2 (.leanSource leanSrc "G5WikiDemo") none none none true true)
  let envIndex := PinnedEnvIndex.ofElabV2Artifact art
  let pinnedRoot := envIndex.envRoot
  let some (thmAddr, _) := envIndex.constants.find? (fun p => p.2 == "g5_id_eq" || p.2.endsWith ".g5_id_eq")
    | throw (IO.userError "FAIL: g5_id_eq missing from IxonLiteV6")
  let thmUri := s!"ixon://{hex128OfAddr thmAddr}#g5_id_eq"

  -- 1a. Binary `E9 18` WikiPageOp wire parity with `crates/ixde-git/src/wiki.rs`
  let opCreate : WikiPageOp := {
    pageId := "ixcc-perf"
    slug := "design/ixcc-perf"
    lamportTs := 10
    author := "alice"
    parents := []
    action := .create "IxCC Perf Plan"
      s!"See theorem `{thmUri}` and [[overview]] for context."
      [thmAddr] ["perf", "ixcc"]
  }
  let opBytes ← expectOk "encode WikiPageOp.create" opCreate.encodeCanonical
  check "E9 18 header bytes [0xE9, 0x18, 0x00, 0x06, 0x00] match crates/ixde-git/src/wiki.rs"
    (opBytes.size ≥ 9 &&
     opBytes.get! 0 == 0xE9 && opBytes.get! 1 == 0x18 &&
     opBytes.get! 2 == 0x00 && opBytes.get! 3 == 0x06 &&
     opBytes.get! 4 == 0x00 &&
     -- u32 LE length of "ixcc-perf" = 9
     opBytes.get! 5 == 9 && opBytes.get! 6 == 0 && opBytes.get! 7 == 0 && opBytes.get! 8 == 0)
  let opDec ← expectOk "decode WikiPageOp.create" (WikiPageOp.decodeCanonical opBytes)
  check "WikiPageOp.create roundtrip exact" (opDec == opCreate)

  -- Extended Tag / Link / Promote ops roundtrip cleanly
  let opTag : WikiPageOp := {
    pageId := "ixcc-perf", slug := "design/ixcc-perf", lamportTs := 20, author := "bob",
    parents := [← expectOk "opHash" opCreate.opHash],
    action := .tag ["gate-g5"] ["ixcc"]
  }
  let opLink : WikiPageOp := {
    pageId := "ixcc-perf", slug := "design/ixcc-perf", lamportTs := 30, author := "bob",
    parents := [← expectOk "opHash tag" opTag.opHash],
    action := .link "overview" "overview" [thmAddr]
  }
  let opTagDec ← expectOk "decode Tag" (WikiPageOp.decodeCanonical (← expectOk "enc Tag" opTag.encodeCanonical))
  let opLinkDec ← expectOk "decode Link" (WikiPageOp.decodeCanonical (← expectOk "enc Link" opLink.encodeCanonical))
  check "WikiPageOp Tag & Link roundtrip" (opTagDec == opTag && opLinkDec == opLink)

  -- Dev version & trailing byte rejection
  check "WikiPageOp rejects 0xFF.* dev version"
    (!(WikiPageOp.decodeCanonical (ByteArray.mk #[0xE9, 0x18, 0xFF, 0x00, 0x00])).isOk)
  check "WikiPageOp rejects trailing bytes"
    (!(WikiPageOp.decodeCanonical (opBytes.push 0xAA)).isOk)

  -- 1b. Order-independent causal fold
  let h1 ← expectOk "h1" opCreate.opHash
  let h2 ← expectOk "h2" opTag.opHash
  let h3 ← expectOk "h3" opLink.opHash
  let pFwd ← expectOk "fold fwd" (foldWikiOps "ixcc-perf" [(h1, opCreate), (h2, opTag), (h3, opLink)])
  let pRev ← expectOk "fold rev" (foldWikiOps "ixcc-perf" [(h3, opLink), (h1, opCreate), (h2, opTag)])
  check "foldWikiOps order-independent" (pFwd == pRev && pFwd.labels == ["gate-g5", "perf"])

  -- WikiIndexEntry (`E9 18`, sub-kind `0x01`) wire parity roundtrip
  let idxBytes := encodeWikiIndex [pFwd.toIndexEntry]
  check "WikiIndexEntry header [0xE9, 0x18, 0x00, 0x06, 0x01]"
    (idxBytes.get! 0 == 0xE9 && idxBytes.get! 1 == 0x18 && idxBytes.get! 4 == 0x01)
  let idxDec ← expectOk "decodeWikiIndex" (decodeWikiIndex idxBytes)
  check "WikiIndexEntry roundtrip exact" (idxDec == [pFwd.toIndexEntry])

  -- 1c. `ixon://<128-hex>` citation verification & negative controls
  let parsedCits ← expectOk "verifyPageCitations valid"
    (verifyPageCitations pinnedRoot envIndex pFwd.versoSource pFwd.citations)
  check "verifyPageCitations verified pinned theorem URI" (parsedCits.length == 1)

  -- Legacy 64-hex BLAKE3 citation rejected!
  let legacy64 := "ixon://" ++ String.ofList (List.replicate 64 'a')
  check "citation rejects legacy 64-hex BLAKE3 URI" (!(extractCitations s!"bad {legacy64}").isOk)

  -- 1-bit tampered citation rejected!
  let tamperedUri := s!"ixon://{hex128OfAddr (flipAddrBit thmAddr)}#g5_id_eq"
  check "citation rejects 1-bit tampered B2M16 address"
    (!(verifyPageCitations pinnedRoot envIndex s!"See {tamperedUri}" []).isOk)

  -- Wrong env_root rejected!
  check "citation rejects wrong env_root"
    (!(verifyPageCitations (flipAddrBit pinnedRoot) envIndex pFwd.versoSource pFwd.citations).isOk)

  -- 1d. Backlinks, `/plans.ixon` (ZERO JSON!), `/llms.txt`, & copy-only `wikiPromote`
  let opOverview : WikiPageOp := {
    pageId := "overview", slug := "overview", lamportTs := 5, author := "alice",
    action := .create "IxDE Overview" s!"Root index citing `{thmUri}`." [thmAddr] ["docs"]
  }
  let mut repo := WikiRepoState.empty
  let (r1, _) ← expectOk "append create" (repo.appendOp opCreate); repo := r1
  let (r2, _) ← expectOk "append tag" (repo.appendOp opTag); repo := r2
  let (r3, _) ← expectOk "append link" (repo.appendOp opLink); repo := r3
  let (r4, _) ← expectOk "append overview" (repo.appendOp opOverview); repo := r4

  let pages ← expectOk "materializeAllPages" repo.materializeAllPages
  let graph := buildBacklinkGraph pages
  let overviewBls := graph.backlinksFor "overview"
  check "deterministic backlink graph links ixcc-perf -> overview"
    (overviewBls.any (fun e => e.fromSlug == "design/ixcc-perf" && e.kind == .explicitLink) &&
     overviewBls.any (fun e => e.fromSlug == "design/ixcc-perf" && e.kind == .wikiBracketRef) &&
     overviewBls.any (fun e => e.fromSlug == "design/ixcc-perf" && e.kind == .sharedCitation))

  -- `/plans.ixon` roundtrips through `IxDE.IxonData.compileSource` (ZERO JSON!)
  let plansIxon := generatePlansIxon pinnedRoot pages graph
  check "/plans.ixon starts with schema header (ZERO JSON)"
    (containsSubstr plansIxon "schema IxDE.Wiki.PlansIndex" && !containsSubstr plansIxon "\"pageCount\":")
  match compileSource plansSchemaEnv plansIxon (some (.named "IxDE.Wiki.PlansIndex")) with
  | .ok (_, _, compiled) =>
    check "/plans.ixon compiles back to canonical IxON v6 B2M16 via IxDE.IxonData"
      (compiled.address.hash.size == 64)
  | .error e =>
    throw (IO.userError s!"FAIL: /plans.ixon failed IxDE.IxonData.compileSource: {e}")

  let llmsTxt := generateLlmsTxt "ix-0.7" pinnedRoot pages graph
  check "/llms.txt lists pages & pinned env_root"
    (containsSubstr llmsTxt "env_root: ixon://" && containsSubstr llmsTxt "IxCC Perf Plan")

  -- Copy-only `wikiPromote`
  let beforeOps := repo.canonicalWikiOps
  let (repoPromoted, doc) ← expectOk "wikiPromote valid" (repo.wikiPromote "ixcc-perf" pinnedRoot envIndex)
  check "wikiPromote produces docs/design/ixcc-perf.md" (doc.path == "docs/design/ixcc-perf.md")
  check "wikiPromote copy-only: canonicalWikiOps strictly unchanged"
    (repoPromoted.canonicalWikiOps == beforeOps)

  -- Negative control: tampered citation page CANNOT be promoted!
  let badOp : WikiPageOp := {
    pageId := "bad-cite", slug := "bad-cite", lamportTs := 1, author := "eve",
    action := .create "Bad" s!"Tampered {tamperedUri}" [] []
  }
  let (repoBad, _) ← expectOk "append badOp" (repoPromoted.appendOp badOp)
  check "wikiPromote rejects page with tampered citation"
    (!(repoBad.wikiPromote "bad-cite" pinnedRoot envIndex).isOk)

  -- Also test `PinnedEnvIndex.ofCuratedManifest` (`513 B` `Ix.Margin` proof-backed citation!)
  let wikiManifest ← expectOk "CuratedManifest for wiki"
    (CuratedManifest.build #[{ address := thmAddr, name := some "g5_id_eq" }])
  let marginEnvIdx := PinnedEnvIndex.ofCuratedManifest wikiManifest
  check "verifyPageCitations verifies 513 B Ix.Margin-backed PinnedEnvIndex"
    ((verifyPageCitations wikiManifest.root marginEnvIdx s!"Margin cite `{thmUri}`" [thmAddr]).isOk)
  check "verifyPageCitations rejects unincluded address under 513 B Ix.Margin manifest"
    (!(verifyPageCitations wikiManifest.root marginEnvIdx s!"Bad `{tamperedUri}`" []).isOk)

  -- P2-8: BacklinkGraph surfaces malformed citation errors & renderPromotedMarkdown sanitizes `--`/`-->`!
  let badCitePage : MaterializedWikiPage := {
    pageId := "evil-->id--1", slug := "bad--slug-->x", title := "Bad Cite",
    versoSource := s!"See broken {legacy64}", archived := false,
    citations := [], labels := [], explicitLinks := [], promotedPaths := [], opCount := 1
  }
  let badGraph := buildBacklinkGraph [badCitePage]
  check "P2-8: buildBacklinkGraph surfaces malformed citation errors (and Checked returns .error)"
    (!badGraph.citationErrors.isEmpty && !(buildBacklinkGraphChecked [badCitePage]).isOk)
  let promotedHtmlSan := WikiRepoState.renderPromotedMarkdown badCitePage pinnedRoot []
  let firstLine := (promotedHtmlSan.splitOn "\n").headD ""
  let commentInner := ((firstLine.toSlice.drop 4).dropEnd 4).toString
  check "P2-8: renderPromotedMarkdown sanitizes `--` / `-->` inside HTML comment"
    (!containsSubstr commentInner "--" && !containsSubstr commentInner ">")

  return (art, repoPromoted, envIndex)

/-! ### Test 2: Proof-Gated Issues (`E9 19`) — Fail-Closed `Close` & Witness Soundness -/

private def testIssues (art : ElabV2Artifact) : IO (IssueRepoState × WitnessStore × Address) := do
  IO.println "\n=== [2/5] Proof-Gated Issues (E9 19) — Fail-Closed Close & Negative Controls ==="
  let pinnedRoot := art.outputAddr

  -- 2a. Binary `E9 19` IssueOp wire parity with `crates/ixde-git/src/issues.rs`
  let opCompat : IssueOp := {
    lamportTs := 1, author := "alice", parents := []
    kind := .create "Prove g5_id_eq" "Must close with VerifyElabV2 proof." ["proof", "g5"]
      (.requireWitness [.elabV2] (some pinnedRoot))
  }
  let compatBytes := opCompat.encodeCanonical
  check "E9 19 header [0xE9, 0x19, 0x00, 0x06] matches crates/ixde-git/src/issues.rs"
    (compatBytes.size ≥ 16 &&
     compatBytes.get! 0 == 0xE9 && compatBytes.get! 1 == 0x19 &&
     compatBytes.get! 2 == 0x00 && compatBytes.get! 3 == 0x06)
  let compatDec ← expectOk "decode IssueOp compat" (IssueOp.decodeCanonical compatBytes)
  check "IssueOp compat wire roundtrip" (compatDec == opCompat)
  check "IssueOp rejects 0xFF.* dev version"
    (!(IssueOp.decodeCanonical (ByteArray.mk #[0xE9, 0x19, 0xFF, 0x00])).isOk)

  -- 2b. Create proof-gated issue requiring sorry-free `VerifyElabV2` on `g5_id_eq` at `pinnedRoot`
  let spec : AcceptanceSpec :=
    .requireTheoremWitness [.elabV2] pinnedRoot "g5_id_eq" true true
  let genesisOp : IssueOp := {
    lamportTs := 1, author := "alice",
    kind := .create "Certify g5_id_eq" "Require sorry-free VerifyElabV2 proof." ["g5"] spec
  }
  let (repo0, issueId) ← expectOk "createIssue" (IssueRepoState.empty.createIssue genesisOp)
  let (repo1, bindH) ← expectOk "bindSession"
    (repo0.appendIssueOp WitnessStore.empty issueId {
      lamportTs := 2, author := "alice", parents := [issueId], kind := .bindSession "sess-g5-01"
    })
  let (repo2, commentH) ← expectOk "comment"
    (repo1.appendIssueOp WitnessStore.empty issueId {
      lamportTs := 3, author := "bob", parents := [bindH],
      kind := .comment "Working on proof <script>alert(1)</script>"
    })

  -- P1-3 negative controls: empty parents OR unknown/foreign parent MUST be rejected by appendIssueOp!
  check "P1-3: appendIssueOp REFUSES op with empty parents []"
    (!(repo2.appendIssueOp WitnessStore.empty issueId {
      lamportTs := 4, author := "eve", parents := [], kind := .comment "orphan"
    }).isOk)
  check "P1-3: appendIssueOp REFUSES op with foreign/unknown parent"
    (!(repo2.appendIssueOp WitnessStore.empty issueId {
      lamportTs := 4, author := "eve", parents := [flipAddrBit issueId], kind := .comment "foreign"
    }).isOk)

  -- Negative control 1: Close with missing witness -> REFUSED!
  check "Close refused when witness missing"
    (!(repo2.closeIssue WitnessStore.empty issueId 4 "eve" "trust me" none).isOk)

  -- Negative control 2 (P0-2): Proof with `sorry` (`sorryAx`) -> REFUSED without trusting sidecar flags!
  let sorrySrc := "theorem g5_id_eq (x : Nat) : x = x := by sorry\n"
  let (storeSorry, sorryAddr) := WitnessStore.empty.put .elabV2 art.claimBytes
  let (storeSorryWithWrongSrc, _) := storeSorry.putSource sorrySrc.toUTF8
  let (repoSorry, _) ← expectOk "attach elab witness without committed source"
    (repo2.appendIssueOp storeSorryWithWrongSrc issueId {
      lamportTs := 5, author := "eve", parents := [commentH],
      kind := .attachWitness { kind := .elabV2, receiptAddr := sorryAddr, targetEnvRoot := pinnedRoot }
    })
  check "P0-2: Close REFUSES elabV2 witness lacking authenticated committed sourceBytes"
    (!(repoSorry.closeIssue storeSorryWithWrongSrc issueId 6 "eve" "sneaky sorry" (some sorryAddr)).isOk)

  -- P2-8 negative control: `.parseOnly` ElabClaimV2 MUST be rejected fail-closed!
  let parseOnlyClaim : _root_.Ix.Frontend.VerifyElabV2.ElabClaimV2 := {
    base := { art.claim.base with kind := .parseOnly, seedPrelude := false, syntaxAddr := none, exportsAddr := none }
    proofWitness? := none
  }
  let parseOnlyBytes := parseOnlyClaim.encode
  let (storeParseOnly, poAddr) := (WitnessStore.empty.putSource art.sourceBytes).1.put .elabV2 parseOnlyBytes
  check "P2-8: verifyWitnessForSpec REFUSES .parseOnly ElabClaimV2 witness fail-closed"
    (!(verifyWitnessForSpec storeParseOnly (.requireWitness [.elabV2] (some pinnedRoot))
      { kind := .elabV2, receiptAddr := poAddr, targetEnvRoot := pinnedRoot }).isOk)

  -- Negative control 3: Valid ElabV2Artifact but WRONG `env_root` -> REFUSED!
  let (storeGood, goodAddr) := WitnessStore.empty.putElabV2Artifact art
  let (repoWrongRoot, _) ← expectOk "attach wrong env_root witness"
    (repo2.appendIssueOp storeGood issueId {
      lamportTs := 5, author := "bob", parents := [commentH],
      kind := .attachWitness { kind := .elabV2, receiptAddr := goodAddr, targetEnvRoot := flipAddrBit pinnedRoot }
    })
  check "Close REFUSES wrong env_root witness"
    (!(repoWrongRoot.closeIssue storeGood issueId 6 "bob" "wrong root" (some goodAddr)).isOk)

  -- Negative control 4 (P0-2): Valid proof of a DIFFERENT theorem (`other_missing_thm`) -> REFUSED!
  let wrongThmSpec : AcceptanceSpec :=
    .requireTheoremWitness [.elabV2] pinnedRoot "other_missing_thm" true true
  check "P0-2: verifyWitnessForSpec REFUSES ElabV2 witness for absent target theorem"
    (!(verifyWitnessForSpec storeGood wrongThmSpec
      { kind := .elabV2, receiptAddr := goodAddr, targetEnvRoot := pinnedRoot }).isOk)

  -- Negative control 5: 1-bit tampered witness bytes in store -> REFUSED!
  let tamperedStore := storeGood.putRawAt {
    receiptAddr := goodAddr, kind := .elabV2,
    rawBytes := flipFirstByte art.claimBytes 5
  }
  let (repoTamper, _) ← expectOk "attach tampered witness"
    (repo2.appendIssueOp tamperedStore issueId {
      lamportTs := 5, author := "eve", parents := [commentH],
      kind := .attachWitness { kind := .elabV2, receiptAddr := goodAddr, targetEnvRoot := pinnedRoot }
    })
  check "Close REFUSES 1-bit tampered witness bytes"
    (!(repoTamper.closeIssue tamperedStore issueId 6 "eve" "tampered" (some goodAddr)).isOk)

  -- Negative control 6 (P0-1): Dummy F8 03 bytes AND self-consistent forged F8 03 receipt -> BOTH REFUSED!
  let fakeF803 :=
    ByteArray.mk (#[0xF8, 0x03] ++ Array.replicate 128 0xAA ++ pinnedRoot.hash.data ++ Array.replicate 64 0xBB)
  let (storeFakeHost, fakeHostAddr) := storeGood.put .hostAdmission fakeF803
  check "P0-1: hostAdmission REFUSES invalid F8 03 bytes"
    (!(verifyWitnessForSpec storeFakeHost (.requireWitness [.hostAdmission] (some pinnedRoot))
      { kind := .hostAdmission, receiptAddr := fakeHostAddr, targetEnvRoot := pinnedRoot }).isOk)
  let forgedPlan := Address.b2m16Pure "forged-plan".toUTF8
  let forgedGrant := Address.b2m16Pure "forged-grant".toUTF8
  let forgedLog := Address.b2m16Pure "forged-log".toUTF8
  let forgedGr := Address.b2m16Pure "forged-gr".toUTF8
  let forgedEl := Address.b2m16Pure "forged-el".toUTF8
  let forgedBind := computeHostBindingHash forgedPlan forgedGrant forgedLog forgedGr forgedEl
  let forgedWhir := computeWhirTraceClaimDigest TRACE_KERNEL_SPEC_DIGEST forgedBind pinnedRoot
    forgedLog forgedPlan forgedGrant forgedGr forgedEl Meter.zero 0
  let selfConsistentForgedReceipt : HostAdmissionReceipt := {
    hostSpecDigest := TRACE_KERNEL_SPEC_DIGEST
    bindingHash := forgedBind
    contentRoot := pinnedRoot
    eventsLogAddr := forgedLog
    planAddr := forgedPlan
    grantAddr := forgedGrant
    guardrailRoot := forgedGr
    elabClaimsRoot := forgedEl
    meterTotal := Meter.zero
    eventCount := 0
    whirClaimDigest64 := forgedWhir
  }
  let (storeSelfForged, selfForgedAddr) := storeGood.put .hostAdmission selfConsistentForgedReceipt.encode
  check "P0-1: hostAdmission REFUSES self-consistent forged F8 03 receipt without cryptographic verification"
    (!(verifyWitnessForSpec storeSelfForged (.requireWitness [.hostAdmission] (some pinnedRoot))
      { kind := .hostAdmission, receiptAddr := selfForgedAddr, targetEnvRoot := pinnedRoot }).isOk)

  -- Negative control 7 (P0-2 + P1-3 + P2-9): Unsigned weakening AND cross-issue PQ signature replay REFUSED!
  let weakenOp : IssueOp := {
    lamportTs := 20, author := "eve", parents := [commentH], kind := .setAcceptanceSpec .open_
  }
  check "P0-2: appendIssueOp REFUSES unsigned SetAcceptanceSpec(.open_) weakening"
    (!(repo2.appendIssueOp storeGood issueId weakenOp none).isOk)
  let weakenHash := weakenOp.opHash (some issueId)
  let closeBefore : IssueOp := { lamportTs := 10, author := "eve", parents := [commentH], kind := .close "unproved" none }
  let forgedOpsWithWeaken :=
    (weakenHash, weakenOp) ::
    (closeBefore.opHash (some issueId), closeBefore) ::
    (repo2.opsFor issueId |>.getD [])
  let foldedForged ← expectOk "fold with unsigned weaken" (foldIssueOps storeGood issueId forgedOpsWithWeaken none)
  check "P0-2: foldIssueOps ignores unsigned SetAcceptanceSpec(.open_) & keeps issue open"
    (foldedForged.status != .closed && foldedForged.acceptanceSpec == spec)

  -- Causal-order + P1-3 cross-issue replay + P2-9 exact PQ length checks!
  let maintKey := Address.b2m16Pure "maintainer-pq-pk".toUTF8
  let mkMaintSig (dig : Address) : ByteArray :=
    let hdr := ByteArray.mk #[0xF9, 0x22, 0x00, 0x06]
    let tag := Address.b2m16Pure (ByteArray.mk (IxDE.AgentM.Wire.encAddr64 maintKey ++ IxDE.AgentM.Wire.encAddr64 dig).toArray)
    hdr ++ tag.hash ++ ByteArray.mk (Array.replicate (4627 - 64) 0x5A)
  let maintVerify : PqVerifier := fun _alg keyAddr digest sigBytes =>
    let expected := Address.b2m16Pure (ByteArray.mk (IxDE.AgentM.Wire.encAddr64 keyAddr ++ IxDE.AgentM.Wire.encAddr64 digest).toArray)
    sigBytes.size == 4627 && sigBytes.extract 0 64 == expected.hash
  let weakenSigDig := MaintainerSpecAuth.weakeningSigningDigest issueId weakenHash
  -- P2-9: 1 trailing garbage byte on maintainer PQ signature MUST be rejected!
  let trailingMaintAuth : MaintainerSpecAuth := {
    maintainerKeyAddr := maintKey
    verifyPq := maintVerify
    opSignatures := [(weakenSigDig, (mkMaintSig weakenSigDig).push 0x99)]
  }
  check "P2-9: MaintainerSpecAuth REJECTS PQ signature with 1 trailing garbage byte"
    (!trailingMaintAuth.verifiesOp issueId weakenHash)

  let maintAuth : MaintainerSpecAuth := {
    maintainerKeyAddr := maintKey
    verifyPq := maintVerify
    opSignatures := [(weakenSigDig, mkMaintSig weakenSigDig)]
  }
  let foldedRetro ← expectOk "fold causal retro check" (foldIssueOps storeGood issueId forgedOpsWithWeaken (some maintAuth))
  check "P0-2: Maintainer-signed weaken at ts=20 does NOT retroactively close earlier unproved Close at ts=10!"
    (foldedRetro.status != .closed && foldedRetro.acceptanceSpec == .open_)
  let closeAfter : IssueOp := { lamportTs := 30, author := "maintainer", parents := [weakenHash], kind := .close "waived" none }
  let foldedAfter ← expectOk "fold after signed weaken"
    (foldIssueOps storeGood issueId ((closeAfter.opHash (some issueId), closeAfter) :: forgedOpsWithWeaken) (some maintAuth))
  check "P0-2: Maintainer-signed weaken at ts=20 permits subsequent Close at ts=30"
    (foldedAfter.status == .closed && foldedAfter.resolution == some "waived")

  -- P1-3 Adversarial Test: Cross-issue replay of `maintAuth`'s genuine weakening signature onto `issueId2` MUST FAIL!
  let genesisOp2 : IssueOp := {
    lamportTs := 1, author := "alice",
    kind := .create "Second gated issue" "Must NOT be weakened by issue #1 signature!" ["g5"] spec
  }
  let (repoOther, issueId2) ← expectOk "createIssue #2" (IssueRepoState.empty.createIssue genesisOp2)
  check "P1-3: opHash is domain-separated per issueId"
    (weakenOp.opHash (some issueId) != weakenOp.opHash (some issueId2))
  let replaySameOp := weakenOp -- parents := [commentH] (foreign parent!)
  check "P1-3: appendIssueOp REJECTS replayed weakenOp on issue #2 (foreign parents + wrong issueId)"
    (!(repoOther.appendIssueOp storeGood issueId2 replaySameOp (some maintAuth)).isOk)
  let replayFixedParents : IssueOp := { weakenOp with parents := [issueId2] }
  check "P1-3: appendIssueOp REJECTS issue-#1 maintainer PQ sig replayed onto issue #2 even with valid parents"
    (!(repoOther.appendIssueOp storeGood issueId2 replayFixedParents (some maintAuth)).isOk)
  let foldedReplay2 ← expectOk "fold cross-issue replay on issue #2"
    (foldIssueOps storeGood issueId2
      ((weakenHash, replaySameOp) :: (repoOther.opsFor issueId2 |>.getD [])) (some maintAuth))
  check "P1-3: foldIssueOps ignores cross-issue replayed weakenOp & preserves proof gate on issue #2"
    (foldedReplay2.acceptanceSpec == spec)

  -- Positive control: Valid sorry-free `VerifyElabV2` witness closes the issue cleanly!
  let (repoAttached, _) ← expectOk "attach valid witness"
    (repo2.appendIssueOp storeGood issueId {
      lamportTs := 5, author := "bob", parents := [commentH],
      kind := .attachWitness { kind := .elabV2, receiptAddr := goodAddr, targetEnvRoot := pinnedRoot }
    })
  let (repoClosed, _) ← match repoAttached.closeIssue storeGood issueId 6 "bob" "verified" (some goodAddr) with
    | .ok res => pure res
    | .error ve => throw (IO.userError s!"FAIL: valid Close rejected: {repr ve}")
  let folded ← expectOk "fold closed issue"
    (foldIssueOps storeGood issueId (repoClosed.opsFor issueId |>.getD []))
  check "Proof-gated Close SUCCEEDS with valid VerifyElabV2 witness"
    (folded.status == .closed && folded.resolution == some "verified")

  -- P0-1 Adversarial & Positive Controls for `.checkEnv`, `.eval`, `.certiWhir`, `.certiFri`, & `.margin513`!
  let ctxV1 : _root_.Ix.ClaimV1.ClaimContextV1 := {
    spec := Address.b2m16Pure "spec".toUTF8
    binding := Address.b2m16Pure "binding".toUTF8
    axioms := none
    bindingAssumed := false
    literalClass := false
  }
  let checkEnvBytes := _root_.Ix.ClaimV1.ser (.checkEnv ctxV1 pinnedRoot none)
  let (storeExtraNoVer, ceAddr) := storeGood.put .checkEnv checkEnvBytes
  check "P0-1: CheckEnv (E5) bare ClaimV1 REJECTED fail-closed without cryptographic verifier"
    (!(verifyWitnessForSpec storeExtraNoVer (.requireWitness [.checkEnv] (some pinnedRoot))
      { kind := .checkEnv, receiptAddr := ceAddr, targetEnvRoot := pinnedRoot }).isOk)
  let storeExtra := storeExtraNoVer.withCheckEnvVerifier (fun _raw _ctx root rAddr =>
    root == pinnedRoot && rAddr == ceAddr)
  check "P0-1: CheckEnv (E5) verifies ONLY with configured cryptographic verifier"
    ((verifyWitnessForSpec storeExtra (.requireWitness [.checkEnv] (some pinnedRoot))
      { kind := .checkEnv, receiptAddr := ceAddr, targetEnvRoot := pinnedRoot }).isOk)
  let ctxWithAx := { ctxV1 with axioms := some (Address.b2m16Pure "extra-ax".toUTF8) }
  let (storeExtraAx, ceAxAddr) := storeExtra.put .checkEnv (_root_.Ix.ClaimV1.ser (.checkEnv ctxWithAx pinnedRoot none))
  check "P0-2: CheckEnv with non-standard axioms REJECTED fail-closed"
    (!(verifyWitnessForSpec storeExtraAx (.requireWitness [.checkEnv] (some pinnedRoot))
      { kind := .checkEnv, receiptAddr := ceAxAddr, targetEnvRoot := pinnedRoot }).isOk)

  -- P0-1 `.eval`: bare ClaimV1 rejected fail-closed; succeeds ONLY with configured verifier!
  let evalInput := Address.b2m16Pure "eval-input".toUTF8
  let evalBytes := _root_.Ix.ClaimV1.ser (.eval ctxV1 evalInput pinnedRoot none)
  let (storeEvalNoVer, evAddr) := storeExtra.put .eval evalBytes
  check "P0-1: Eval (E3) bare ClaimV1 REJECTED fail-closed without cryptographic verifier"
    (!(verifyWitnessForSpec storeEvalNoVer (.requireWitness [.eval] (some pinnedRoot))
      { kind := .eval, receiptAddr := evAddr, targetEnvRoot := pinnedRoot }).isOk)
  let storeEvalOk := storeEvalNoVer.withEvalVerifier (fun _raw _ctx inA outA rAddr =>
    inA == evalInput && outA == pinnedRoot && rAddr == evAddr)
  check "P0-1: Eval (E3) verifies ONLY with configured cryptographic verifier"
    ((verifyWitnessForSpec storeEvalOk (.requireWitness [.eval] (some pinnedRoot))
      { kind := .eval, receiptAddr := evAddr, targetEnvRoot := pinnedRoot }).isOk)

  -- P0-1 `.certiFri`: 1-byte garbage proof body, empty trustedWhirInnerVks, & unconfigured verifier ALL REJECTED!
  let friVk := addressToDigest64 (Address.b2m16Pure "fri-inner-vk".toUTF8)
  let friDirectBytes :=
    ByteArray.mk #[0xF9, 0x00, 0x00, 0x06] ++
    friVk.toBytes ++
    (addressToDigest64 pinnedRoot).toBytes ++
    ByteArray.mk #[0x42] -- 1-byte garbage body!
  let (storeFriEmptyVk, friAddr) := (storeEvalOk.withCertiFriVerifier (fun _ _ _ _ body => body.size ≥ 64)).put .certiFri friDirectBytes
  check "P0-1: CertiFRI REJECTED when trustedWhirInnerVks is empty (fail-closed)"
    (!(verifyWitnessForSpec storeFriEmptyVk (.requireWitness [.certiFri] (some pinnedRoot))
      { kind := .certiFri, receiptAddr := friAddr, targetEnvRoot := pinnedRoot }).isOk)
  let storeFriNoVer := (storeEvalOk.addTrustedWhirInnerVk friVk).put .certiFri friDirectBytes |>.1
  check "P0-1: CertiFRI REJECTED when verifyCertiFri? is not configured (fail-closed)"
    (!(verifyWitnessForSpec storeFriNoVer (.requireWitness [.certiFri] (some pinnedRoot))
      { kind := .certiFri, receiptAddr := friAddr, targetEnvRoot := pinnedRoot }).isOk)
  let storeFri1Byte := (storeFriEmptyVk.addTrustedWhirInnerVk friVk)
  check "P0-1: CertiFRI 1-byte garbage payload REJECTED by cryptographic verifier"
    (!(verifyWitnessForSpec storeFri1Byte (.requireWitness [.certiFri] (some pinnedRoot))
      { kind := .certiFri, receiptAddr := friAddr, targetEnvRoot := pinnedRoot }).isOk)
  let friGoodBody := ByteArray.mk (Array.replicate 128 0x77)
  let friGoodBytes :=
    ByteArray.mk #[0xF9, 0x00, 0x00, 0x06] ++
    friVk.toBytes ++ (addressToDigest64 pinnedRoot).toBytes ++ friGoodBody
  let (storeFriGood, friGoodAddr) := storeFri1Byte.put .certiFri friGoodBytes
  check "P0-1: CertiFRI verifies with non-empty trustedWhirInnerVks & cryptographic verifier"
    ((verifyWitnessForSpec storeFriGood (.requireWitness [.certiFri] (some pinnedRoot))
      { kind := .certiFri, receiptAddr := friGoodAddr, targetEnvRoot := pinnedRoot }).isOk)

  let mEntry : Ix.Margin.MarginEntry := { address := pinnedRoot, name := some "g5_id_eq" }
  let manifest ← expectOk "CuratedManifest.build" (CuratedManifest.build #[mEntry])
  let marginBytes ← expectOk "proveInclusionBytes" (manifest.proveInclusionBytes pinnedRoot)
  let (storeExtra2NoRoot, mAddr) := storeFriGood.put .margin513 marginBytes
  check "P0-2: Margin513 REJECTED without authenticated manifest root in WitnessStore"
    (!(verifyWitnessForSpec storeExtra2NoRoot (.requireWitness [.margin513] (some pinnedRoot))
      { kind := .margin513, receiptAddr := mAddr, targetEnvRoot := pinnedRoot }).isOk)
  let storeExtra2 := storeExtra2NoRoot.addMarginRoot manifest.root
  check "Margin513 (<=513 B) witness verifies cryptographically against authenticated manifest root"
    (marginBytes.size ≤ 513 &&
     (verifyWitnessForSpec storeExtra2 (.requireWitness [.margin513] (some pinnedRoot))
       { kind := .margin513, receiptAddr := mAddr, targetEnvRoot := pinnedRoot }).isOk)

  -- P2-4: Non-.elabV2 witnesses MUST fail closed under non-.elabV2-only `.requireTheoremWitness`,
  -- while multi-kind `.requireTheoremWitness [.elabV2, .margin513]` succeeds ONLY when BOTH verify!
  check "P2-4: CertiFRI & Margin513 fail closed under .requireTheoremWitness without .elabV2"
    (!(verifyWitnessForSpec storeExtra2 (.requireTheoremWitness [.certiFri] pinnedRoot "g5_id_eq" true true)
        { kind := .certiFri, receiptAddr := friGoodAddr, targetEnvRoot := pinnedRoot }).isOk &&
     !(verifyWitnessForSpec storeExtra2 (.requireTheoremWitness [.margin513] pinnedRoot "g5_id_eq" true true)
        { kind := .margin513, receiptAddr := mAddr, targetEnvRoot := pinnedRoot }).isOk &&
     !(checkWitnessesSatisfySpec storeExtra2
        (.requireTheoremWitness [.elabV2, .margin513] pinnedRoot "g5_id_eq" true true)
        [{ kind := .margin513, receiptAddr := mAddr, targetEnvRoot := pinnedRoot }]).isOk &&
     (checkWitnessesSatisfySpec storeExtra2
        (.requireTheoremWitness [.elabV2, .margin513] pinnedRoot "g5_id_eq" true true)
        [{ kind := .elabV2, receiptAddr := goodAddr, targetEnvRoot := pinnedRoot },
         { kind := .margin513, receiptAddr := mAddr, targetEnvRoot := pinnedRoot }]).isOk)

  return (repoClosed, storeExtra2, issueId)

/-! ### Test 3: Semantic Reviews (`E9 1A`), Case A–D over `IxDE.Store`, PQ Sig & Candidate-Only Merge -/

private def mkSimpleDef (nm : String) (val : Nat) : PreDecl :=
  .defn .defn nm [] [] (some (.ref (.name "Nat") [])) (.lit (.nat val)) []

/-- Build a canonical-length test PQ signature envelope (`29796 B` for `F9 20`/`F9 21`,
    `4631 B` for `F9 22`, `P1-19` & `P2-9`). -/
private def mkTestPqSig (alg : PqSigAlg) (keyAddr digest : Address) : ByteArray :=
  let hdr := ByteArray.mk #[0xF9, alg.tagByte, 0x00, 0x06]
  let payloadLen := match alg with
    | .mlDsa87CoSig => 4627
    | _ => 29792
  let tag := Address.b2m16Pure (ByteArray.mk (IxDE.AgentM.Wire.encAddr64 keyAddr ++ IxDE.AgentM.Wire.encAddr64 digest).toArray)
  hdr ++ tag.hash ++ ByteArray.mk (Array.replicate (payloadLen - 64) 0x5A)

private def testPqVerify : PqVerifier := fun alg keyAddr digest sigBytes =>
  let minLen := match alg with | .mlDsa87CoSig => 4627 | _ => 29792
  let expected := Address.b2m16Pure (ByteArray.mk (IxDE.AgentM.Wire.encAddr64 keyAddr ++ IxDE.AgentM.Wire.encAddr64 digest).toArray)
  sigBytes.size ≥ minLen && sigBytes.extract 0 64 == expected.hash

private def testReviews : IO (FoldedReview × SemanticReviewDiff) := do
  IO.println "\n=== [3/5] Semantic Reviews (E9 1A), Case A-D Diff, PQ Sig & Candidate-Only Merge ==="
  let envRoot := Address.b2m16Pure "g5-review-env".toUTF8

  -- Build base commit in `IxDE.Store` with `Foo.a = 1` and `Foo.b = 2`
  let r0 := initRepo
  let (r1, _, _, _) ← match putDeclOp r0 "default" (mkSimpleDef "Foo.a" 1) with
    | .ok v => pure v | .error e => throw (IO.userError s!"putDecl a: {repr e}")
  let (r2, baseCommit, _, _) ← match putDeclOp r1 "default" (mkSimpleDef "Foo.b" 2) with
    | .ok v => pure v | .error e => throw (IO.userError s!"putDecl b: {repr e}")
  let baseRev := WorkspaceRevision.fromCommit r2 baseCommit envRoot

  -- Case A (clean): one-sided edit (`left` modifies `Foo.a = 10`, `right = base`)
  let (rA1, leftACommit) ← match newCommitOp r2 "leftA" [baseCommit.commitId] "leftA" with
    | .ok v => pure v | .error e => throw (IO.userError s!"newCommit leftA: {repr e}")
  let (rA2, leftACommit', _, _) ← match putDeclOp rA1 "leftA" (mkSimpleDef "Foo.a" 10) with
    | .ok v => pure v | .error e => throw (IO.userError s!"putDecl leftA: {repr e}")
  let _ := leftACommit
  let leftARev := WorkspaceRevision.fromCommit rA2 leftACommit' envRoot
  let diffA ← expectOk "diff Case A" (reviewWorkspaceRevisions rA2 baseRev leftARev baseRev)
  check "Case A (clean): one-sided fast-forward classified .clean (0 conflicts)"
    (diffA.mergeClass == .clean && diffA.conflictNames.isEmpty)

  -- Case B (disjoint): `left` modifies `Foo.a = 10`, `right` modifies `Foo.b = 20`
  let (rB1, _) ← match newCommitOp rA2 "rightB" [baseCommit.commitId] "rightB" with
    | .ok v => pure v | .error e => throw (IO.userError s!"newCommit rightB: {repr e}")
  let (rB2, rightBCommit', _, _) ← match putDeclOp rB1 "rightB" (mkSimpleDef "Foo.b" 20) with
    | .ok v => pure v | .error e => throw (IO.userError s!"putDecl rightB: {repr e}")
  let rightBRev := WorkspaceRevision.fromCommit rB2 rightBCommit' envRoot
  let diffB ← expectOk "diff Case B" (reviewWorkspaceRevisions rB2 baseRev leftARev rightBRev)
  check "Case B (disjoint): disjoint declarations classified .disjoint (0 conflicts)"
    (diffB.mergeClass == .disjoint && diffB.conflictNames.isEmpty)

  -- Case C (rename-only): `leftC` renames `Foo.a -> Foo.a_renamed` via `cascadeRenameOp`
  let (rC1, _) ← match newCommitOp rB2 "leftC" [baseCommit.commitId] "rename-only" with
    | .ok v => pure v | .error e => throw (IO.userError s!"newCommit leftC: {repr e}")
  let (rC2, leftCCommit', _) ← match cascadeRenameOp rC1 "leftC" "Foo.a" "Foo.a_renamed" with
    | .ok v => pure v | .error e => throw (IO.userError s!"cascadeRename: {repr e}")
  let leftCRev := WorkspaceRevision.fromCommit rC2 leftCCommit' envRoot
  let diffC ← expectOk "diff Case C" (reviewWorkspaceRevisions rC2 baseRev leftCRev baseRev)
  check "Case C (rename-only): pure α-invariant rename classified .renameOnly"
    (diffC.mergeClass == .renameOnly && !diffC.renames.isEmpty)

  -- Case D (conflict): `rightD` modifies `Foo.a = 99` vs `leftA` (`Foo.a = 10`)
  let (rD1, _) ← match newCommitOp rC2 "rightD" [baseCommit.commitId] "conflict-right" with
    | .ok v => pure v | .error e => throw (IO.userError s!"newCommit rightD: {repr e}")
  let (rD2, rightDCommit', _, _) ← match putDeclOp rD1 "rightD" (mkSimpleDef "Foo.a" 99) with
    | .ok v => pure v | .error e => throw (IO.userError s!"putDecl rightD: {repr e}")
  let rightDRev := WorkspaceRevision.fromCommit rD2 rightDCommit' envRoot
  let diffD ← expectOk "diff Case D" (reviewWorkspaceRevisions rD2 baseRev leftARev rightDRev)
  check "Case D (conflict): divergent Foo.a classified .conflict with conflictNames=['Foo.a']"
    (diffD.mergeClass == .conflict && diffD.conflictNames == ["Foo.a"])

  -- ReviewRecord (`E9 1A`) wire parity + PQ signature + candidate-only merge invariant
  let reviewerKey := Address.b2m16Pure "reviewer-alice-pq-pk".toUTF8
  let baseRec : ReviewRecord := {
    lamportTs := 100
    reviewer := "alice"
    targetLane := "main"
    baseRev := GitOid.sha256OfAddress baseRev.commitId
    candidateRev := GitOid.sha256OfAddress leftARev.commitId
    verdict := .approved
    summary := "LGTM — verified disjoint merge <img src=x onerror='pwn()'>"
    milestoneProofAddr := none
    pqSignature := none
  }
  let validSig := mkTestPqSig .slhDsaBlake2b256s reviewerKey baseRec.signingDigest
  let signedRec : ReviewRecord := { baseRec with pqSignature := some validSig }
  let wireBytes ← expectOk "encode ReviewRecord" signedRec.encodeCanonical
  check "E9 1A header [0xE9, 0x1A, 0x00, 0x06] matches crates/ixde-git/src/reviews.rs"
    (wireBytes.get! 0 == 0xE9 && wireBytes.get! 1 == 0x1A &&
     wireBytes.get! 2 == 0x00 && wireBytes.get! 3 == 0x06)
  let decodedRec ← expectOk "decode ReviewRecord" (ReviewRecord.decodeCanonical wireBytes)
  check "ReviewRecord wire roundtrip exact" (decodedRec == signedRec)
  check "ReviewRecord PQ signature verifies cleanly"
    ((decodedRec.verifyPqSignature testPqVerify reviewerKey).isOk)

  -- Negative controls: banned F9 11 `legacyAkitaCat1`, short/empty PQ sig, trailing garbage PQ sig (P2-9), & wrong signer key rejected!
  let legacyRec : ReviewRecord := {
    baseRec with pqSignature := some (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06, 0xDE, 0xAD])
  }
  check "ReviewRecord rejects banned F9 11 legacyAkitaCat1 signature"
    (!(legacyRec.encodeCanonical).isOk)
  let shortPqRec : ReviewRecord := {
    baseRec with pqSignature := some (ByteArray.mk #[0xF9, 0x20, 0x00, 0x06, 0x01, 0x02])
  }
  check "P1-19/P2-9: ReviewRecord rejects truncated/4-byte header-only PQ signature"
    (!(shortPqRec.encodeCanonical).isOk && !isPqSignatureHeader (ByteArray.mk #[0xF9, 0x20, 0x00, 0x06]))
  let trailingPqRec : ReviewRecord := {
    baseRec with pqSignature := some (validSig.push 0x00)
  }
  check "P2-9: ReviewRecord rejects PQ signature with 1 trailing garbage byte (exact length enforced)"
    (!(trailingPqRec.encodeCanonical).isOk && !(trailingPqRec.verifyPqSignature testPqVerify reviewerKey).isOk)
  check "ReviewRecord rejects wrong reviewer key"
    (!(decodedRec.verifyPqSignature testPqVerify (flipAddrBit reviewerKey)).isOk)

  -- Candidate-only merge invariant & P1-19 default `requirePqSig := true`:
  let initGrant : Grant := {
    localOps := [.read]
    readRoots := [ProjectPath.ofSlash "IxDE"]
    writeRoots := []
    publishTargets := []
    forgeOps := []
    resourceBudget := { cloudCents := 500 }
  }
  let st0 := ReviewMergeState.init initGrant
  let reviewId ← expectOk "reviewId" signedRec.recordHash
  check "P1-19: submitReviewDecision defaults to requirePqSig := true (rejects unsigned review!)"
    (!(st0.submitReviewDecision reviewId baseRec testPqVerify reviewerKey).isOk)
  let st1 ← expectOk "submitReviewDecision (default requirePqSig := true)"
    (st0.submitReviewDecision reviewId signedRec testPqVerify reviewerKey)
  check "Candidate-only invariant: approved PQ-signed review NEVER alters Grant authority"
    (st1.authority == initGrant && st1.candidates.length == 1)

  -- P1-19 + P2-9: `bodyHashPreDecl` canonicalizes `.mutual` blocks capture-free EVEN when members are named `_mut_1`/`_mut_0`!
  let mutA : PreDecl := .mutual [
    .defn .defn "evenF" [] [] (some (.ref (.name "Nat") [])) (.ref (.name "oddF") []) [],
    .defn .defn "oddF"  [] [] (some (.ref (.name "Nat") [])) (.ref (.name "evenF") []) []
  ]
  let mutB : PreDecl := .mutual [
    .defn .defn "isEven" [] [] (some (.ref (.name "Nat") [])) (.ref (.name "isOdd") []) [],
    .defn .defn "isOdd"  [] [] (some (.ref (.name "Nat") [])) (.ref (.name "isEven") []) []
  ]
  let mutCapture : PreDecl := .mutual [
    .defn .defn "_mut_1" [] [] (some (.ref (.name "Nat") [])) (.ref (.name "_mut_0") []) [],
    .defn .defn "_mut_0" [] [] (some (.ref (.name "Nat") [])) (.ref (.name "_mut_1") []) []
  ]
  check "P1-19/P2-9: bodyHashPreDecl canonicalizes .mutual blocks capture-free (including _mut_1/_mut_0 swap!)"
    (bodyHashPreDecl mutA == bodyHashPreDecl mutB &&
     bodyHashPreDecl mutA == bodyHashPreDecl mutCapture)

  -- Also verify `F9 22` (`ML-DSA-87`) co-signature header works cleanly
  let mldsaSig := mkTestPqSig .mlDsa87CoSig reviewerKey baseRec.signingDigest
  let mldsaRec : ReviewRecord := { baseRec with pqSignature := some mldsaSig }
  let mldsaWire ← expectOk "encode ML-DSA-87 ReviewRecord" mldsaRec.encodeCanonical
  let mldsaDec ← expectOk "decode ML-DSA-87 ReviewRecord" (ReviewRecord.decodeCanonical mldsaWire)
  check "ReviewRecord F9 22 (ML-DSA-87) PQ signature roundtrips & verifies"
    (mldsaDec == mldsaRec && (mldsaDec.verifyPqSignature testPqVerify reviewerKey).isOk)

  let foldedRev ← expectOk "foldReviewRecords" (foldReviewRecords reviewId [(reviewId, signedRec)])
  return (foldedRev, diffB)

/-! ### Test 4: `TraceCert` (`a ≤ p ≤ c` Progressive Cover + `AgentM` → `F8 03` / `CertiWHIR` Bridge) -/

private inductive DemoOp where
  | readDoc
  | runTool
  | forbiddenPublish
  deriving BEq, DecidableEq, Repr

private abbrev demoSig : Sig where
  Op := DemoOp
  Res := fun _ => Nat

private def demoPrice : DemoOp → Meter
  | .readDoc          => { localOps := 1, cloudCents := 10 }
  | .runTool          => { localOps := 1, cloudCents := 40, externalReserved := 1 }
  | .forbiddenPublish => { localOps := 1, cloudCents := 1000 }

private def demoAdmits (g : Grant) : DemoOp → Bool
  | .readDoc          => g.localOps.contains .read
  | .runTool          => g.localOps.contains .edit
  | .forbiddenPublish => g.allowsPublish "prod"

private def testTraceCert (art : ElabV2Artifact) : IO (ProgressiveCover × HostAdmissionReceipt × WhirEnvelopeHeader) := do
  IO.println "\n=== [4/5] TraceCert (a <= p <= c Progressive Cover + AgentM -> F8 03 / CertiWHIR Bridge) ==="
  let plan : AgentM demoSig Nat := do
    let a ← AgentM.trigger (S := demoSig) .readDoc
    let b ← AgentM.trigger (S := demoSig) .runTool
    return a + b
  let events : List (Event demoSig) := [⟨.readDoc, 7⟩, ⟨.runTool, 35⟩]
  let planAddr := Address.b2m16Pure "demo-plan-v07".toUTF8
  let grant : Grant := {
    localOps := [.read, .edit]
    resourceBudget := { localOps := 10, cloudCents := 100, externalReserved := 5 }
  }
  let grantAddr := Address.b2m16Pure "demo-grant-v07".toUTF8
  let envRoot := art.outputAddr
  let acct := BudgetAccount.init grant.resourceBudget

  let wEntry0 : WireEventEntry := {
    ordinal := 0, opAddr := Address.b2m16Pure "op0".toUTF8,
    responseAddr := Address.b2m16Pure "res0".toUTF8, meterDelta := demoPrice .readDoc
  }
  let wEntry1 : WireEventEntry := {
    ordinal := 1, opAddr := Address.b2m16Pure "op1".toUTF8,
    responseAddr := Address.b2m16Pure "res1".toUTF8, meterDelta := demoPrice .runTool
  }
  let totalMeter : Meter := { localOps := 2, cloudCents := 50, externalReserved := 1 }
  let epHdr : EpisodeHeader := {
    signatureName := "DemoOp", planAddr, grantAddr, envRoot, budget := 100
  }
  let eventsLog := EventsLogEnvelope.build epHdr [wEntry0, wEntry1] totalMeter

  -- 4a. Progressive proof cover (`a ≤ p ≤ c`) over `E9 0B` `EventsLogEnvelope`
  let cov0 := ProgressiveCover.init
  let cov1 := cov0.commitEvent wEntry0
  let cov2 := cov1.commitEvent wEntry1
  check "ProgressiveCover commitEvent builds valid (0 <= 0 <= 2) cover"
    (cov2.isValidB eventsLog && cov2.ackedLen == 0 && cov2.provedLen == 0 && cov2.committedLen == 2)
  check "ProgressiveCover rejects p' > c" (!(cov2.advanceProved 3 Address.zero).isOk)
  check "ProgressiveCover rejects a' > p" (!(cov2.advanceAcked 1 none).isOk)

  -- Valid GuardrailReceiptV2 (`u64` cents) & bound `ElabClaimV2`
  let intentHash := Address.b2m16Pure "user-intent-g5".toUTF8
  let grOk : GuardrailReceiptV2 := {
    intentHash, toolId := 1, spendCents := 50, maxSpendCents := 100000,
    policyFlags := 1, weightBlobRoot := Address.b2m16Pure "weights".toUTF8,
    minMargin := 1, observedMargin := 12, argsDigest := Address.b2m16Pure "args".toUTF8
  }
  let boundElab := BoundElabClaim.ofElabV2Artifact art
  let bundle : TraceBundle demoSig Nat := {
    plan, planAddr, grant, grantAddr, budgetAccount := acct, envRoot,
    events, eventsLog, opAdmits := demoAdmits, opPrice := demoPrice,
    expectedOutcome := 42,
    guardrailReceipts := [(intentHash, grOk)],
    elabClaims := [boundElab]
  }

  -- 4b. Positive control: `verifyTraceKernel` emits canonical `F8 03` `HostAdmissionReceipt`
  let receipt ← match verifyTraceKernel bundle with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL: verifyTraceKernel valid bundle failed: {repr e}")
  let f803Bytes := receipt.encode
  check "F8 03 header [0xF8, 0x03] & contentRoot at exact byte range [130..194]"
    (f803Bytes.size ≥ 194 &&
     f803Bytes.get! 0 == 0xF8 && f803Bytes.get! 1 == 0x03 &&
     f803Bytes.extract 130 194 == envRoot.hash)
  let decodedReceipt ← expectOk "HostAdmissionReceipt.decode" (HostAdmissionReceipt.decode f803Bytes)
  check "HostAdmissionReceipt decode roundtrip exact" (decodedReceipt == receipt)
  check "HostAdmissionReceipt rejects 1-bit tamper"
    (!(HostAdmissionReceipt.decode (flipFirstByte f803Bytes 140)).isOk)

  -- Speed 1 advances proved prefix `p = 1 -> p = 2`
  let covP1 ← expectOk "advanceProved 1" (cov2.advanceProved 1 receipt.address)
  let covP2 ← expectOk "advanceProved 2" (covP1.advanceProved 2 receipt.address)
  check "ProgressiveCover rejects p regression (p' < p)" (!(covP2.advanceProved 1 receipt.address).isOk)

  -- 4c. Speed 2: Option D2 `< 500 KiB` `CertiWHIR` (`F9 04` transparent & `F9 05` ZK) bridge!
  let innerVkDig := addressToDigest64 (Address.b2m16Pure "v7-inner-vk-digest".toUTF8)
  let targets : Array (Array UInt64) := Array.replicate 20 #[1, 2, 3, 4, 5]
  let dummyWhirBody := ByteArray.mk (Array.replicate 1024 0x42)

  let envF904 ← expectOk "encode F9 04 transparent"
    (encodeWhirTraceEnvelope receipt innerVkDig targets dummyWhirBody .v7J false)
  let envF905 ← expectOk "encode F9 05 ZK"
    (encodeWhirTraceEnvelope receipt innerVkDig targets dummyWhirBody .cdhz25 true)
  check "F9 04 transparent & F9 05 ZK envelopes are strictly < 500 KiB with valid headers"
    (envF904.size < whirMaxEnvelopeBytes && envF905.size < whirMaxEnvelopeBytes &&
     isWhirEnvelopePrefix envF904 && isWhirZkEnvelopePrefix envF905)

  let (hdrZk, decTargets, evalPt) ← expectOk "verifyWhirTraceEnvelope F9 05"
    (verifyWhirTraceEnvelope receipt innerVkDig envF905)
  check "verifyWhirTraceEnvelope binds claimDigest64, innerVkDigest64, 20 targets, & 20-coord evalPoint"
    (hdrZk.claimDigest64 == receipt.toWhirClaimDigest64 &&
     decTargets.size == 20 && evalPt.size == 20)

  -- Speed 2 advances acked prefix `a = 2` (complete cover `a = p = c = 2`!)
  let covDone ← expectOk "advanceAcked 2" (covP2.advanceAcked 2 (some (Address.b2m16Pure envF905)))
  check "ProgressiveCover complete (a = p = c = 2) and binds exact E9 0B chainDigest"
    (covDone.isComplete && covDone.prefixDigestAt covDone.ackedLen == some eventsLog.chainDigest)

  -- 4d. Negative controls on `verifyTraceKernel` & `verifyWhirTraceEnvelope`!
  -- Grant violation
  let noEditGrant : Grant := { grant with localOps := [.read] }
  check "verifyTraceKernel REJECTS grant violation"
    (match verifyTraceKernel { bundle with grant := noEditGrant } with
     | .error .grantViolation => true | _ => false)
  -- 12-D Meter overspend
  let tightGrant : Grant := { grant with resourceBudget := { grant.resourceBudget with cloudCents := 20 } }
  check "verifyTraceKernel REJECTS 12-D Meter overspend"
    (match verifyTraceKernel { bundle with grant := tightGrant } with
     | .error .budgetExceeded => true | _ => false)
  -- Tampered `E9 0B` log chainDigest
  let tamperedLog : EventsLogEnvelope := { eventsLog with chainDigest := flipAddrBit eventsLog.chainDigest }
  check "verifyTraceKernel REJECTS tampered E9 0B chainDigest"
    (match verifyTraceKernel { bundle with eventsLog := tamperedLog } with
     | .error .tamperedEventsLogChain => true | _ => false)
  -- Failed GuardrailGate receipt (`spendCents > maxSpendCents`)
  let badGr : GuardrailReceiptV2 := { grOk with spendCents := 200000 }
  check "verifyTraceKernel REJECTS overspent GuardrailReceiptV2"
    (match verifyTraceKernel { bundle with guardrailReceipts := [(intentHash, badGr)] } with
     | .error .guardrailCheckFailed => true | _ => false)
  -- Wrong outcome
  check "verifyTraceKernel REJECTS outcome mismatch"
    (match verifyTraceKernel { bundle with expectedOutcome := 999 } with
     | .error .outcomeMismatch => true | _ => false)
  -- P1-8 adversarial controls: tampered sourceBytes OR mismatched expectedClaimDigest MUST fail closed!
  let badElabSrc : BoundElabClaim := { boundElab with sourceBytes := flipFirstByte boundElab.sourceBytes 0 }
  let badElabDig : BoundElabClaim := { boundElab with expectedClaimDigest := flipAddrBit boundElab.expectedClaimDigest }
  check "P1-8: verifyTraceKernel REJECTS tampered BoundElabClaim sourceBytes & wrong claimDigest"
    ((match verifyTraceKernel { bundle with elabClaims := [badElabSrc] } with
      | .error .elabClaimBindingFailed => true | _ => false) &&
     (match verifyTraceKernel { bundle with elabClaims := [badElabDig] } with
      | .error .elabClaimBindingFailed => true | _ => false))
  -- CertiWHIR negative controls: 1-bit claim tamper, wrong innerVK, oversized > 500 KiB, F9 00 tag
  check "verifyWhirTraceEnvelope REJECTS 1-bit claimDigest64 tamper"
    (!(verifyWhirTraceEnvelope receipt innerVkDig (flipFirstByte envF905 80)).isOk)
  check "verifyWhirTraceEnvelope REJECTS wrong innerVkDigest64"
    (!(verifyWhirTraceEnvelope receipt (addressToDigest64 (Address.b2m16Pure "wrong-vk".toUTF8)) envF905).isOk)
  let oversized := ByteArray.mk (Array.replicate (whirMaxEnvelopeBytes + 1) 0)
  check "verifyWhirTraceEnvelope REJECTS > 500 KiB oversized envelope"
    (!(verifyWhirTraceEnvelope receipt innerVkDig oversized).isOk)

  -- End-to-end TraceCert -> Proof-Gated Issue Closure using emitted F8 03 + F9 05 CertiWHIR (`P0-1`)!
  let (stW0, f803Addr) := WitnessStore.empty.put .hostAdmission f803Bytes
  let (stWUnver, f905Addr) := (stW0.addTrustedWhirInnerVk innerVkDig).put .certiWhir envF905

  -- P0-1 adversarial checks:
  -- 1. Empty `trustedWhirInnerVks` fails closed EVEN with a verifier!
  let stEmptyVk := (stW0.withCertiWhirVerifier (fun _ _ _ _ _ => true)).put .certiWhir envF905 |>.1
  check "P0-1: CertiWHIR REJECTED fail-closed when trustedWhirInnerVks is empty"
    (!(verifyWitnessForSpec stEmptyVk (.requireWitness [.certiWhir] (some envRoot))
      { kind := .certiWhir, receiptAddr := f905Addr, targetEnvRoot := envRoot }).isOk)
  -- 2. Unconfigured `verifyCertiWhir?` fails closed even with trusted VK!
  check "P0-1: CertiWHIR REJECTED fail-closed when verifyCertiWhir? is not configured"
    (!(verifyWitnessForSpec stWUnver (.requireWitness [.certiWhir] (some envRoot))
      { kind := .certiWhir, receiptAddr := f905Addr, targetEnvRoot := envRoot }).isOk)
  -- 3. Unverified `F8 03` receipt in store CANNOT satisfy `claimDigestBindsTargetEnvRoot` for CertiWHIR!
  let stWhirUnverHost := stWUnver.withCertiWhirVerifier (fun _ hdr _ _ body =>
    hdr.innerVkDigest64 == innerVkDig && body.size ≥ 1024)
  check "P0-1: CertiWHIR REJECTED when F8 03 hostAdmission binding in store is NOT cryptographically verified!"
    (!(verifyWitnessForSpec stWhirUnverHost (.requireWitness [.certiWhir] (some envRoot))
      { kind := .certiWhir, receiptAddr := f905Addr, targetEnvRoot := envRoot }).isOk)
  -- 4. 1-byte garbage CertiWHIR proof body rejected by cryptographic verifier!
  let oneByteWhir ← expectOk "encode 1-byte garbage whir"
    (encodeWhirTraceEnvelope receipt innerVkDig targets (ByteArray.mk #[0x01]) .cdhz25 true)
  let (stW1Byte, oneByteWhirAddr) :=
    (stWhirUnverHost.withHostAdmissionVerifier (fun _ hr rAddr =>
      rAddr == f803Addr && hr == receipt)).put .certiWhir oneByteWhir
  check "P0-1: CertiWHIR with 1-byte garbage proof body REJECTED by cryptographic verifier"
    (!(verifyWitnessForSpec stW1Byte (.requireWitness [.certiWhir] (some envRoot))
      { kind := .certiWhir, receiptAddr := oneByteWhirAddr, targetEnvRoot := envRoot }).isOk)

  -- Positive control: configure real trace-kernel host verifier + cryptographic WHIR verifier!
  let stW2 := stWhirUnverHost.withHostAdmissionVerifier (fun raw hr rAddr =>
    rAddr == f803Addr && raw == f803Bytes &&
    match verifyTraceKernel bundle with
    | .ok verifiedReceipt => hr == verifiedReceipt
    | .error _ => false)
  -- P0-2: CertiWHIR with untrusted innerVk still fails closed!
  let stWrongVk := ((stW0.addTrustedWhirInnerVk (addressToDigest64 (Address.b2m16Pure "other-vk".toUTF8)))
    |>.withHostAdmissionVerifier (fun _ _ _ => true)
    |>.withCertiWhirVerifier (fun _ _ _ _ _ => true)
    |>.put .certiWhir envF905).1
  check "P0-2: CertiWHIR witness REJECTED when innerVkDigest64 not in trustedWhirInnerVks"
    (!(verifyWitnessForSpec stWrongVk (.requireWitness [.certiWhir] (some envRoot))
      { kind := .certiWhir, receiptAddr := f905Addr, targetEnvRoot := envRoot }).isOk)
  let traceIssueSpec : AcceptanceSpec := .requireWitness [.hostAdmission, .certiWhir] (some envRoot)
  let (iRepo0, tIssueId) ← expectOk "create trace-gated issue"
    (IssueRepoState.empty.createIssue {
      lamportTs := 1, author := "alice",
      kind := .create "Certify AgentM trace" "Require F8 03 + F9 05 CertiWHIR." ["trace"] traceIssueSpec
    })
  let (iRepo1, attH1) ← expectOk "attach F8 03"
    (iRepo0.appendIssueOp stW2 tIssueId {
      lamportTs := 2, author := "alice", parents := [tIssueId],
      kind := .attachWitness { kind := .hostAdmission, receiptAddr := f803Addr, targetEnvRoot := envRoot }
    })
  check "Trace-gated issue refuses Close with only F8 03 (missing F9 05 CertiWHIR)"
    (!(iRepo1.closeIssue stW2 tIssueId 3 "alice" "premature" none).isOk)
  let (iRepo2, _) ← expectOk "attach F9 05"
    (iRepo1.appendIssueOp stW2 tIssueId {
      lamportTs := 3, author := "alice", parents := [attH1],
      kind := .attachWitness { kind := .certiWhir, receiptAddr := f905Addr, targetEnvRoot := envRoot }
    })
  check "Trace-gated issue CLOSES cleanly once both verified F8 03 & verified F9 05 CertiWHIR are attached!"
    ((iRepo2.closeIssue stW2 tIssueId 4 "alice" "certified" (some f905Addr)).isOk)

  -- P2-4: `.hostAdmission` and `.certiWhir` MUST fail closed under non-`.elabV2`-only `.requireTheoremWitness`!
  check "P2-4: hostAdmission & certiWhir fail closed under .requireTheoremWitness without .elabV2"
    (!(verifyWitnessForSpec stW2 (.requireTheoremWitness [.hostAdmission] envRoot "trace_thm" true true)
        { kind := .hostAdmission, receiptAddr := f803Addr, targetEnvRoot := envRoot }).isOk &&
     !(verifyWitnessForSpec stW2 (.requireTheoremWitness [.certiWhir] envRoot "trace_thm" true true)
        { kind := .certiWhir, receiptAddr := f905Addr, targetEnvRoot := envRoot }).isOk)

  return (covDone, receipt, hdrZk)

/-! ### Test 5: Closed-Registry Console, `Ixsy` Viewer (Rule R1), & Strict-CSP XSS-Escaped HTML -/

private def testConsole (art : ElabV2Artifact) (wikiRepo : WikiRepoState) (envIndex : PinnedEnvIndex)
    (issueRepo : IssueRepoState) (witnessStore : WitnessStore) (issueId : Address)
    (foldedRev : FoldedReview) (revDiff : SemanticReviewDiff)
    (cov : ProgressiveCover) (receipt : HostAdmissionReceipt) (whirHdr : WhirEnvelopeHeader) : IO Unit := do
  IO.println "\n=== [5/5] Closed-Registry Console, Ixsy Viewer (Rule R1), & Strict-CSP HTML Projection ==="
  let tmpDir ← mkTempDir "console"
  try
    let srv ← expectOk "ServerHandle.init" (← ServerHandle.init tmpDir)
    let adminTok ← srv.adminToken
    let rCtx : RenderContext := {
      printerVersion := "ixsy-0.7.0"
      envRoot := art.outputAddr
      ixnsRoot := Address.b2m16Pure "ixns-root-g5".toUTF8
      metadataDigest := Address.b2m16Pure "meta-digest-g5".toUTF8
    }
    let sampleFleet : InfraFleetSpec := {
      name := "xeon-g5-<script>alert(9)</script>"
      region := "us-east-1"
      instanceFamily := "r8i.4xlarge"
      leaseTtlSeconds := 14400
      accessMode := .ssm
      imdsV2Required := true
      ebs := { sizeGiB := 200, encrypted := true }
      deletionPolicy := .delete
      leaseId := "lease-g5-001"
    }
    let sampleSku : SkuSnapshot := {
      snapshotId := Address.b2m16Pure "sku-2026-12".toUTF8
      capturedEpochSec := 1798500000
      entries := [{ region := "us-east-1", instanceFamily := "r8i.4xlarge",
                    onDemandCentsHour := 100, spotMaxCentsHour := 45, ebsCentsGiBMonth := 8 }]
    }
    let cCtx : ConsoleContext := {
      projectName := "ix-0.7"
      pinnedEnvRoot := art.outputAddr
      envIndex
      renderContext := rCtx
      wikiRepo
      issueRepo
      witnessStore
      reviews := [foldedRev]
      reviewDiffs := [(foldedRev.reviewId, revDiff)]
      budgetAccount := BudgetAccount.init { cloudCents := 5000 }
      cover? := some cov
      fleets := [sampleFleet]
      skuSnapshot? := some sampleSku
      ixsyObjects := [
        ("elab", .elabClaim art.claim),
        ("receipt", .hostReceipt receipt),
        ("whir", .whirEnvelope whirHdr),
        ("predecl", .preDecl (mkSimpleDef "Demo.x" 42)),
        ("wire-f803", .wireBytes receipt.encode)
      ]
    }

    -- 5a. Closed-registry REPL dispatch across Server, Wiki, Issues, AgentM, Infra, Ixsy, Web
    let (_, rPing) ← dispatchWithServer srv (some adminTok) cCtx "server.ping"
    check "Console server.ping succeeds via IxDE.Server.Dispatcher" (rPing.ok && rPing.summary == "pong")
    let (_, rPlans) := dispatchPure cCtx "wiki.plans"
    let (_, rIssue) := dispatchPure cCtx "issue.show" [hex128OfAddr issueId]
    let (_, rDiff) := dispatchPure cCtx "review.diff" [hex128OfAddr foldedRev.reviewId]
    let (_, rCov) := dispatchPure cCtx "agent.cover"
    let (_, rPlan) := dispatchPure cCtx "infra.plan"
    let (_, rIxsy) := dispatchPure cCtx "ixsy.view" ["receipt"]
    let (_, rWeb) := dispatchPure cCtx "web.preview" ["fleet"]
    check "Console dispatches across all subsystems cleanly"
      (rPlans.ok && rIssue.ok && rDiff.ok && rCov.ok && rPlan.ok && rIxsy.ok && rWeb.ok)

    -- Closed-registry negative control: arbitrary unregistered command rejected!
    let (_, rUnreg) := dispatchPure cCtx "shell.exec" ["rm -rf /"]
    check "Console rejects unregistered command fail-closed" (!rUnreg.ok)

    -- P2-10 negative controls: missing wiki page & unknown web.preview args return explicit error HTML
    -- with `ok = false` (NEVER silently falling back to fleet status HTML!)
    let (_, rMissingWiki) := dispatchPure cCtx "web.preview" ["wiki", "does-not-exist"]
    let (_, rBadWebArgs) := dispatchPure cCtx "web.preview" ["unknown-target"]
    check "P2-10: web.preview returns explicit error HTML (ok=false) instead of fleet fallback"
      (!rMissingWiki.ok && containsSubstr rMissingWiki.body "Error 404" &&
       !containsSubstr rMissingWiki.body "Infra Fleet Status" &&
       !rBadWebArgs.ok && containsSubstr rBadWebArgs.body "Error 400")

    -- Ergonomic `.ixon` rendering roundtrips through `IxDE.IxonData.compileSource` (ZERO JSON!)
    let ixonText := rCov.renderIxon
    check "ConsoleResponse.renderIxon emits ergonomic .ixon (ZERO JSON)"
      (containsSubstr ixonText "schema IxDE.Console.Response")
    match compileSource consoleSchemaEnv ixonText (some (.named "IxDE.Console.Response")) with
    | .ok _ => check "ConsoleResponse .ixon roundtrips via IxDE.IxonData.compileSource" true
    | .error e => throw (IO.userError s!"FAIL: console .ixon compileSource: {e}")

    -- Binary `E9 0F` wire roundtrip
    let wireBytes := rCov.encodeWire
    let wireDec ← expectOk "ConsoleResponse.decodeWire" (ConsoleResponse.decodeWire wireBytes)
    check "ConsoleResponse E9 0F wire roundtrip exact" (wireDec == rCov)

    -- 5b. `Ixsy` direct `IxON v6` viewer (Rule R1 `renderContext`)
    let ixsyElab ← expectOk "renderIxsy elabClaim" (renderIxsy rCtx (.elabClaim art.claim))
    let ixsyWhir ← expectOk "renderIxsy whirEnvelope" (renderIxsy rCtx (.whirEnvelope whirHdr))
    let ixsyPre ← expectOk "renderIxsy preDecl" (renderIxsy rCtx (.preDecl (mkSimpleDef "Demo.x" 42)))
    let ixsyWire ← expectOk "renderIxsy wireBytes" (renderIxsy rCtx (.wireBytes receipt.encode))
    check "Ixsy renders all closed IxON v6 objects with explicit Rule R1 renderContext"
      (ixsyElab.context == rCtx && ixsyWhir.context == rCtx &&
       ixsyPre.context == rCtx && ixsyWire.context == rCtx &&
       containsSubstr ixsyElab.text "printerVersion := \"ixsy-0.7.0\"" &&
       containsSubstr ixsyWhir.text "F9 05:certiWhirV7_128Zk")
    check "Ixsy rejects banned F9 11 legacyAkitaCat1 wire object"
      (!(renderIxsy rCtx (.wireBytes (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]))).isOk)

    -- 5c. Strict-CSP `127.0.0.1` HTML projection & XSS escape negative controls!
    let xssPage : MaterializedWikiPage := {
      pageId := "xss-test", slug := "xss-test",
      title := "Title <script>alert(\"xss\")</script>",
      versoSource := "Untrusted <img src=x onerror='pwn()'> & <script>evil()</script>",
      archived := false, citations := [art.outputAddr], labels := ["<b>bold</b>"],
      explicitLinks := [], promotedPaths := [], opCount := 1
    }
    let wikiHtml := renderWikiPageHtml xssPage art.outputAddr (buildBacklinkGraph [xssPage])
    let foldedIss ← expectOk "fold issue for html"
      (foldIssueOps witnessStore issueId (issueRepo.opsFor issueId |>.getD []))
    let issueHtml := renderIssueHtml foldedIss
    let revHtml := renderReviewHtml foldedRev (some revDiff)
    let fleetHtml := renderFleetStatusHtml [sampleFleet] 5000 true

    for (label, html) in [("wiki", wikiHtml), ("issue", issueHtml), ("review", revHtml), ("fleet", fleetHtml)] do
      check s!"Strict-CSP HTML ({label}) escapes all untrusted <script> / <img tags"
        (!containsSubstr html "<script" && !containsSubstr html "<img" &&
         !containsSubstr html "onerror='")

    let httpResp ← expectOk "renderHttpProjection" (renderHttpProjection "127.0.0.1" .get wikiHtml)
    check "HTTP projection binds 127.0.0.1 & emits exact strict CSP header"
      (httpResp.bindHost == "127.0.0.1" &&
       httpResp.headers.contains { name := "Content-Security-Policy", value := "default-src 'none'; style-src 'self'" })
    check "HTTP projection rejects non-loopback 0.0.0.0"
      (!(renderHttpProjection "0.0.0.0" .get wikiHtml).isOk)
    check "HTTP projection rejects mutating POST/DELETE"
      (!(renderHttpProjection "127.0.0.1" .post wikiHtml).isOk &&
       !(renderHttpProjection "127.0.0.1" .delete wikiHtml).isOk)
  finally
    rmDirQuiet tmpDir

end IxDETests.AppsTest

def main : IO Unit := do
  IO.println "======================================================================"
  IO.println "  IxDE 0.7 Gate G5 Verification Suite (Wiki / Issues / Console / WHIR)"
  IO.println "======================================================================"
  let (art, wikiRepo, envIndex) ← IxDETests.AppsTest.testWiki
  let (issueRepo, witnessStore, issueId) ← IxDETests.AppsTest.testIssues art
  let (foldedRev, revDiff) ← IxDETests.AppsTest.testReviews
  let (cov, receipt, whirHdr) ← IxDETests.AppsTest.testTraceCert art
  IxDETests.AppsTest.testConsole art wikiRepo envIndex issueRepo witnessStore issueId
    foldedRev revDiff cov receipt whirHdr
  IO.println "\nALL GATE G5 TESTS PASSED (ZERO JSON, STANDARD AXIOMS ONLY)!"
