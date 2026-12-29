import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Margin
import IxDE.IxonData
import IxDE.Elab.PreIxonBridge
import IxDE.Store.WorkspaceRevision
import IxDE.Wiki.Wire

/-!
# `IxDE.Wiki.Core` — Causal Verso Wiki (`E9 18`), `ixon://<128-hex>` Citations, Backlinks, `/plans.ixon` + `/llms.txt`, & Copy-Only `wikiPromote`

Implements **IxDE 0.7 Gate G5** Wiki substrate with **ZERO JSON**:
1. **Binary Wire Parity (`E9 18` `wikiPageOp`):**
   - `WikiOpAction.create` (`0`), `.edit` (`1`), `.archive` (`2`) match `crates/ixde-git/src/wiki.rs`
     **byte-for-byte** (4-byte `[0xE9, 0x18, 0x00, 0x06]` header + `0x00` sub-kind + `u32` LE strings/slices).
   - Extended causal actions `.tag` (`3`), `.link` (`4`), `.promote` (`5`) fold deterministically
     alongside `Create`/`Edit`/`Archive` under order-independent `(lamportTs, opHash)` sorting.
   - `WikiIndexEntry` (`E9 18`, sub-kind `0x01`) matches `encode_wiki_index`/`decode_wiki_index`
     in `crates/ixde-git/src/wiki.rs` byte-for-byte.
2. **Pinned `ixon://<128-hex>` Citations:**
   - Parses `ixon://<128-lowercase-hex>` (and optional `#<declName>` fragment) from Verso/Markdown
     bodies; rejects 64-hex legacy hashes, uppercase, and malformed hex.
   - Elaborates/verifies every cited address against a pinned `envRoot` (`PinnedEnvIndex`,
     constructible directly from `IxDE.Elab.PreIxonBridge.ElabV2Artifact` or `IxDE.Store.CuratedManifest`
     with `513 B` `Ix.Margin` proofs), failing closed on tamper or missing constant!
3. **Deterministic Backlink Graph (`BacklinkGraph`):**
   - Indexes explicit `Link` ops, `[[slug]]` wiki references, and shared `ixon://<128-hex>`
     citations across pages in deterministic canonical order.
4. **Zero-JSON Index Generators:**
   - `/plans.ixon`: schema-typed ergonomic `.ixon` rendered via `IxDE.IxonData.printDocument`
     (roundtrip-parseable by `IxDE.IxonData.compileSource`!).
   - `/llms.txt`: deterministic plain-text LLM/agent index.
5. **Proved Copy-Only `wikiPromote` (`docs/<slug>.md`):**
   - Emits `docs/<slug>.md` ONLY after verifying all `ixon://` citations against `pinnedEnvRoot`,
     while leaving `canonicalWikiOps` bit-for-bit untouched (`wikiPromote_preserves_canonical_history`).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Wiki

open IxDE.AgentM.Wire
open IxDE.Wiki.Wire
open IxDE.IxonData
open IxDE.Elab.PreIxonBridge
open IxDE.Store

/-! ## 1. `E9 18` `WikiPageOp` & `WikiIndexEntry` (Wire Parity with `crates/ixde-git/src/wiki.rs`) -/

def WIKI_SUBKIND_OP    : UInt8 := 0x00
def WIKI_SUBKIND_INDEX : UInt8 := 0x01

/-- Explicit cross-page causal link target. -/
structure WikiLinkTarget where
  targetPageId : String
  targetSlug   : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Action payload inside a causal `WikiPageOp` (`E9 18`).
    Discriminants `0` (`create`), `1` (`edit`), `2` (`archive`) match `crates/ixde-git/src/wiki.rs`
    byte-for-byte; discriminants `3` (`tag`), `4` (`link`), `5` (`promote`) extend the causal log. -/
inductive WikiOpAction where
  | create (title : String) (versoSource : String) (citations : List Address) (labels : List String)
  | edit (title : Option String) (versoSource : Option String)
         (addCitations : List Address) (addLabels : List String) (removeLabels : List String)
  | archive
  | tag (addLabels : List String) (removeLabels : List String)
  | link (targetPageId : String) (targetSlug : String) (citations : List Address)
  | promote (targetDocPath : String) (pinnedEnvRoot : Address) (promotedDigest : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One causal operation in `refs/ix/wiki/<page-id>/ops` (`E9 18`, sub-kind `0x00`). -/
structure WikiPageOp where
  pageId    : String
  slug      : String
  lamportTs : UInt64
  author    : String
  parents   : List Address := []
  action    : WikiOpAction
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WikiPageOp

private def encAction : WikiOpAction → List UInt8
  | .create title src cits lbls =>
    0 :: (encGitStr title ++ encGitStr src ++ encGitList encAddr64 cits ++ encGitList encGitStr lbls)
  | .edit title? src? addCits addLbls remLbls =>
    1 :: (encOpt encGitStr title? ++ encOpt encGitStr src? ++
          encGitList encAddr64 addCits ++ encGitList encGitStr addLbls ++ encGitList encGitStr remLbls)
  | .archive => [2]
  | .tag addLbls remLbls =>
    3 :: (encGitList encGitStr addLbls ++ encGitList encGitStr remLbls)
  | .link targetPageId targetSlug cits =>
    4 :: (encGitStr targetPageId ++ encGitStr targetSlug ++ encGitList encAddr64 cits)
  | .promote docPath envRoot dig =>
    5 :: (encGitStr docPath ++ encAddr64 envRoot ++ encAddr64 dig)

private def decAction : List UInt8 → Option (WikiOpAction × List UInt8)
  | 0 :: r => do
    let (title, r1) ← decGitStr r
    let (src, r2) ← decGitStr r1
    let (cits, r3) ← decGitList decAddr64 r2
    let (lbls, r4) ← decGitList decGitStr r3
    return (.create title src cits lbls, r4)
  | 1 :: r => do
    let (title?, r1) ← decOpt decGitStr r
    let (src?, r2) ← decOpt decGitStr r1
    let (addCits, r3) ← decGitList decAddr64 r2
    let (addLbls, r4) ← decGitList decGitStr r3
    let (remLbls, r5) ← decGitList decGitStr r4
    return (.edit title? src? addCits addLbls remLbls, r5)
  | 2 :: r => some (.archive, r)
  | 3 :: r => do
    let (addLbls, r1) ← decGitList decGitStr r
    let (remLbls, r2) ← decGitList decGitStr r1
    return (.tag addLbls remLbls, r2)
  | 4 :: r => do
    let (targetPageId, r1) ← decGitStr r
    let (targetSlug, r2) ← decGitStr r1
    let (cits, r3) ← decGitList decAddr64 r2
    return (.link targetPageId targetSlug cits, r3)
  | 5 :: r => do
    let (docPath, r1) ← decGitStr r
    let (envRoot, r2) ← decAddr64 r1
    let (dig, r3) ← decAddr64 r2
    return (.promote docPath envRoot dig, r3)
  | _ => none

/-- Encode `WikiPageOp` into canonical binary `E9 18` (`sub-kind 0x00`) wire bytes (ZERO JSON).
    Matches `crates/ixde-git/src/wiki.rs::WikiPageOp::encode_canonical` byte-for-byte. -/
def encodeCanonical (op : WikiPageOp)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : Except String ByteArray := do
  validatePageId op.pageId
  validateWikiSlug op.slug
  let bs : List UInt8 :=
    encGitTagHeader .wikiPageOp ver ++ [WIKI_SUBKIND_OP] ++
      encGitStr op.pageId ++
      encGitStr op.slug ++
      encU64LE op.lamportTs ++
      encGitStr op.author ++
      encGitList encAddr64 op.parents ++
      encAction op.action
  return ByteArray.mk bs.toArray

/-- Fail-closed decoder for canonical binary `E9 18` (`sub-kind 0x00`) `WikiPageOp` bytes. -/
def decodeCanonical (bytes : ByteArray) : Except String WikiPageOp := do
  let body ← stripGitTagHeader .wikiPageOp bytes
  match body with
  | sk :: rest =>
    if sk != WIKI_SUBKIND_OP then
      throw s!"wikiPageOp: expected sub-kind 0x00, got {sk}"
    let op ← requireNoTrailing "wikiPageOp" (do
      let (pageId, r1) ← decGitStr rest
      let (slug, r2) ← decGitStr r1
      let (lamportTs, r3) ← decU64LE r2
      let (author, r4) ← decGitStr r3
      let (parents, r5) ← decGitList decAddr64 r4
      let (action, r6) ← decAction r5
      return ({ pageId, slug, lamportTs, author, parents, action }, r6))
    validatePageId op.pageId
    validateWikiSlug op.slug
    return op
  | [] => throw "wikiPageOp: missing sub-kind byte"

/-- Canonical `64 B` `B2M16` content address of a `WikiPageOp`. -/
def opHash (op : WikiPageOp) : Except String Address := do
  let bytes ← op.encodeCanonical
  return Address.b2m16Pure bytes

end WikiPageOp

/-- Entry stored inside binary `index.ixon` at `refs/ix/wiki/head` (`E9 18`, sub-kind `0x01`).
    Matches `crates/ixde-git/src/wiki.rs::WikiIndexEntry` byte-for-byte. -/
structure WikiIndexEntry where
  pageId    : String
  slug      : String
  title     : String
  archived  : Bool
  citations : List Address
  labels    : List String
  opCount   : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def encodeWikiIndex (entries : List WikiIndexEntry)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let encEntry (e : WikiIndexEntry) : List UInt8 :=
    encGitStr e.pageId ++
    encGitStr e.slug ++
    encGitStr e.title ++
    encBool e.archived ++
    encGitList encAddr64 (sortDedupAddrs e.citations) ++
    encGitList encGitStr (sortDedupStrs e.labels) ++
    encU64LE (UInt64.ofNat e.opCount)
  let bs := encGitTagHeader .wikiPageOp ver ++ [WIKI_SUBKIND_INDEX] ++ encGitList encEntry entries
  ByteArray.mk bs.toArray

def decodeWikiIndex (bytes : ByteArray) : Except String (List WikiIndexEntry) := do
  let body ← stripGitTagHeader .wikiPageOp bytes
  match body with
  | sk :: rest =>
    if sk != WIKI_SUBKIND_INDEX then
      throw s!"wikiIndex: expected sub-kind 0x01, got {sk}"
    let decEntry (bs : List UInt8) : Option (WikiIndexEntry × List UInt8) := do
      let (pageId, r1) ← decGitStr bs
      let (slug, r2) ← decGitStr r1
      let (title, r3) ← decGitStr r2
      let (archived, r4) ← decBool r3
      let (citations, r5) ← decGitList decAddr64 r4
      let (labels, r6) ← decGitList decGitStr r5
      let (opCntU64, r7) ← decU64LE r6
      return ({ pageId, slug, title, archived, citations, labels, opCount := opCntU64.toNat }, r7)
    requireNoTrailing "wikiIndex" (decGitList decEntry rest)
  | [] => throw "wikiIndex: missing sub-kind byte"

/-! ## 2. `ixon://<128-hex>` Citation Parsing & Pinned `env_root` Verification -/

/-- A parsed `ixon://<128-hex>[#<declName>]` semantic citation embedded in a Verso/Markdown page. -/
structure IxonCitation where
  rawUri       : String
  targetAddr   : Address
  fragmentName : Option String := none
  deriving BEq, DecidableEq, Repr, Inhabited

private def isFragmentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '-'

private def isUriTerminator (c : Char) : Bool :=
  c.isWhitespace || c == ')' || c == ']' || c == '>' || c == '"' || c == '\'' || c == '`' || c == ',' || c == ';'

private def scanTokenUntilStop (cs : List Char) : List Char × List Char :=
  let rec go : List Char → List Char → List Char × List Char
    | [], acc => (acc.reverse, [])
    | c :: rest, acc =>
      if isUriTerminator c then (acc.reverse, c :: rest)
      else go rest (c :: acc)
  go cs []

private def startsWithIxonScheme : List Char → Option (List Char)
  | 'i' :: 'x' :: 'o' :: 'n' :: ':' :: '/' :: '/' :: rest => some rest
  | _ => none

/-- Parse one `ixon://<128-hex>[#<fragment>]` token fail-closed. -/
def parseIxonUri (raw : String) : Except String IxonCitation := do
  match startsWithIxonScheme raw.toList with
  | none => throw s!"citation '{raw}': must start with 'ixon://'"
  | some rest =>
    let restStr := String.ofList rest
    let (hexPart, frag?) := match restStr.splitOn "#" with
      | [h] => (h, none)
      | [h, frag] => (h, some frag)
      | _ => ("", none)
    match decodeHex128? hexPart with
    | none =>
      throw s!"citation '{raw}': expected exact 128 lowercase hex digits (64 B B2M16), got '{hexPart}'"
    | some addr =>
      match frag? with
      | some f =>
        if f.isEmpty || !f.toList.all isFragmentChar then
          throw s!"citation '{raw}': invalid fragment name '#{f}'"
        else
          return { rawUri := raw, targetAddr := addr, fragmentName := some f }
      | none =>
        return { rawUri := raw, targetAddr := addr, fragmentName := none }

/-- Extract all `ixon://...` citations from a Verso/Markdown body fail-closed
    (if any `ixon://` occurrence is malformed, returns `.error`!). -/
def extractCitations (source : String) : Except String (List IxonCitation) :=
  let rec go : Nat → List Char → List IxonCitation → Except String (List IxonCitation)
    | 0, _, acc => .ok acc.reverse
    | _ + 1, [], acc => .ok acc.reverse
    | fuel + 1, cs, acc =>
      match startsWithIxonScheme cs with
      | some afterScheme =>
        let (tokChars, rem) := scanTokenUntilStop afterScheme
        let raw := "ixon://" ++ String.ofList tokChars
        match parseIxonUri raw with
        | .error e => .error e
        | .ok cit => go fuel rem (cit :: acc)
      | none =>
        match cs with
        | [] => .ok acc.reverse
        | _ :: rest => go fuel rest acc
  let chars := source.toList
  go (chars.length + 1) chars []

/-- Pinned semantic environment index against which wiki `ixon://<128-hex>` citations
    are elaborated and verified (constructed from `ElabV2Artifact`, `CuratedManifest`,
    or explicit `(constAddr, declName)` bindings). -/
structure PinnedEnvIndex where
  envRoot      : Address
  constants    : List (Address × String)
  manifest?    : Option CuratedManifest := none
  deriving BEq, Repr, Inhabited

namespace PinnedEnvIndex

/-- Build a `PinnedEnvIndex` directly from a certified `IxDE.Elab.PreIxonBridge.ElabV2Artifact`! -/
def ofElabV2Artifact (art : ElabV2Artifact) : PinnedEnvIndex :=
  let consts : List (Address × String) :=
    art.liteV6.named.toList.map fun (nm, a64) =>
      (⟨a64.hash⟩, _root_.Ix.Frontend.Name.toStringTotal nm)
  { envRoot := art.outputAddr, constants := consts, manifest? := none }

/-- Build a `PinnedEnvIndex` backed by a `513 B` `Ix.Margin` `CuratedManifest`. -/
def ofCuratedManifest (m : CuratedManifest) : PinnedEnvIndex :=
  let consts : List (Address × String) :=
    m.table.entries.toList.map fun e => (e.address, e.name.getD "")
  { envRoot := m.root, constants := consts, manifest? := some m }

/-- True iff `targetAddr` (and optional fragment name) is present and pinned in `idx` under `expectedEnvRoot`. -/
def containsCitation (idx : PinnedEnvIndex) (expectedEnvRoot : Address)
    (cit : IxonCitation) : Bool :=
  if idx.envRoot != expectedEnvRoot then false
  else
    let inConsts := idx.constants.any fun (addr, nm) =>
      addr == cit.targetAddr &&
      match cit.fragmentName with
      | none => true
      | some frag => nm == frag || nm.endsWith ("." ++ frag)
    let inManifest := match idx.manifest? with
      | none => true
      | some m =>
        match m.proveInclusionBytes cit.targetAddr with
        | .ok proofBytes => CuratedManifest.verifyInclusionBytes expectedEnvRoot cit.targetAddr proofBytes
        | .error _ => false
    inConsts && inManifest

end PinnedEnvIndex

/-- Verify a single `IxonCitation` fail-closed against `pinnedEnvRoot` and `idx`. -/
def verifyCitationAgainstEnv (pinnedEnvRoot : Address) (idx : PinnedEnvIndex)
    (cit : IxonCitation) : Except String Unit :=
  if decide (idx.envRoot ≠ pinnedEnvRoot) then
    .error s!"wiki citation: pinned env_root mismatch (expected {hex128OfAddr pinnedEnvRoot}, index has {hex128OfAddr idx.envRoot})"
  else if !idx.containsCitation pinnedEnvRoot cit then
    .error s!"wiki citation: unpinned or tampered citation '{cit.rawUri}' not found under env_root {hex128OfAddr pinnedEnvRoot}"
  else
    .ok ()

/-- Verify both explicit op-level `citations` AND every inline `ixon://<128-hex>` URI
    embedded in `versoSource` against `pinnedEnvRoot`! -/
def verifyPageCitations (pinnedEnvRoot : Address) (idx : PinnedEnvIndex)
    (versoSource : String) (explicitCitations : List Address) :
    Except String (List IxonCitation) := do
  let inlineCits ← extractCitations versoSource
  for c in inlineCits do
    verifyCitationAgainstEnv pinnedEnvRoot idx c
  for addr in explicitCitations do
    let synth : IxonCitation := { rawUri := "ixon://" ++ hex128OfAddr addr, targetAddr := addr }
    verifyCitationAgainstEnv pinnedEnvRoot idx synth
  return inlineCits

/-! ## 3. Deterministic Order-Independent Causal Op Folding -/

/-- Deterministically folded state of a single Verso/Markdown wiki page. -/
structure MaterializedWikiPage where
  pageId          : String
  slug            : String
  title           : String
  versoSource     : String
  archived        : Bool
  citations       : List Address
  labels          : List String
  explicitLinks   : List WikiLinkTarget
  promotedPaths   : List String
  opCount         : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical total order on `(opHash, WikiPageOp)` pairs matching `crates/ixde-git/src/wiki.rs`:
    ascending `(lamportTs, opHash.cmpBytes)`. -/
def wikiOpOrderLt (a b : Address × WikiPageOp) : Bool :=
  if a.2.lamportTs < b.2.lamportTs then true
  else if a.2.lamportTs > b.2.lamportTs then false
  else IxDE.Wiki.Wire.addrLt a.1 b.1

private def insertWikiOpOrdered (item : Address × WikiPageOp) :
    List (Address × WikiPageOp) → List (Address × WikiPageOp)
  | [] => [item]
  | x :: rest =>
    if item.1 == x.1 then x :: rest
    else if wikiOpOrderLt item x then item :: x :: rest
    else x :: insertWikiOpOrdered item rest

def canonicalOrderWikiOps (ops : List (Address × WikiPageOp)) : List (Address × WikiPageOp) :=
  ops.foldl (fun acc it => insertWikiOpOrdered it acc) []

private def removeStr (s : String) (xs : List String) : List String :=
  xs.filter (· != s)

private def insertUniqueLink (lk : WikiLinkTarget) (xs : List WikiLinkTarget) : List WikiLinkTarget :=
  if xs.contains lk then xs
  else
    let rec go : List WikiLinkTarget → List WikiLinkTarget
      | [] => [lk]
      | x :: rest =>
        if lk.targetSlug < x.targetSlug || (lk.targetSlug == x.targetSlug && lk.targetPageId < x.targetPageId) then
          lk :: x :: rest
        else x :: go rest
    go xs

/-- Deterministically fold a set of `(opHash, WikiPageOp)` records into a `MaterializedWikiPage`
    independent of DAG traversal / delivery order (matching `crates/ixde-git/src/wiki.rs::fold_wiki_ops`). -/
def foldWikiOps (pageId : String) (ops : List (Address × WikiPageOp)) :
    Except String MaterializedWikiPage := do
  validatePageId pageId
  let ordered := canonicalOrderWikiOps ops
  if ordered.isEmpty then
    throw s!"wiki page '{pageId}' has zero operations"
  let mut slug := ""
  let mut title := ""
  let mut versoSource := ""
  let mut archived := false
  let mut citations : List Address := []
  let mut labels : List String := []
  let mut explicitLinks : List WikiLinkTarget := []
  let mut promotedPaths : List String := []
  for (_, op) in ordered do
    slug := op.slug
    match op.action with
    | .create t src cits lbls =>
      title := t
      versoSource := src
      archived := false
      for c in cits do citations := insertUniqueSortedAddr c citations
      for l in lbls do labels := insertUniqueSortedStr l labels
    | .edit t? src? addCits addLbls remLbls =>
      if let some t := t? then title := t
      if let some src := src? then versoSource := src
      for c in addCits do citations := insertUniqueSortedAddr c citations
      for l in addLbls do labels := insertUniqueSortedStr l labels
      for l in remLbls do labels := removeStr l labels
    | .archive =>
      archived := true
    | .tag addLbls remLbls =>
      for l in addLbls do labels := insertUniqueSortedStr l labels
      for l in remLbls do labels := removeStr l labels
    | .link tPage tSlug cits =>
      explicitLinks := insertUniqueLink { targetPageId := tPage, targetSlug := tSlug } explicitLinks
      for c in cits do citations := insertUniqueSortedAddr c citations
    | .promote docPath _ _ =>
      promotedPaths := insertUniqueSortedStr docPath promotedPaths
  return {
    pageId, slug, title, versoSource, archived,
    citations, labels, explicitLinks, promotedPaths,
    opCount := ordered.length
  }

/-- Convert a `MaterializedWikiPage` into a wire-compatible `WikiIndexEntry`. -/
def MaterializedWikiPage.toIndexEntry (p : MaterializedWikiPage) : WikiIndexEntry :=
  { pageId := p.pageId
    slug := p.slug
    title := p.title
    archived := p.archived
    citations := p.citations
    labels := p.labels
    opCount := p.opCount }

/-! ## 4. Deterministic Backlink Graph -/

inductive BacklinkKind where
  | explicitLink
  | wikiBracketRef
  | sharedCitation
  deriving BEq, DecidableEq, Repr, Inhabited

structure BacklinkEdge where
  fromPageId : String
  fromSlug   : String
  targetSlug : String
  kind       : BacklinkKind
  viaAddr?   : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

structure BacklinkGraph where
  /-- Deterministic `(targetSlug, incomingEdges)` adjacency list sorted by `targetSlug`. -/
  byTargetSlug   : List (String × List BacklinkEdge)
  /-- Deterministic `(citationAddr, citingSlugs)` reverse citation index. -/
  byCitation     : List (Address × List String)
  /-- Citation parse errors surfaced instead of silently swallowed (`P2-8`). -/
  citationErrors : List (String × String) := []
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Extract `[[slug]]` wiki links from Markdown/Verso source text (total). -/
def extractWikiBracketLinks (source : String) : List String :=
  let rec scanClose : List Char → List Char → Option (String × List Char)
    | ']' :: ']' :: rest, acc => some (String.ofList acc.reverse, rest)
    | c :: rest, acc =>
      if c == '\n' || c == '[' then none else scanClose rest (c :: acc)
    | [], _ => none
  let rec go : Nat → List Char → List String → List String
    | 0, _, acc => acc
    | _ + 1, [], acc => acc
    | fuel + 1, '[' :: '[' :: rest, acc =>
      match scanClose rest [] with
      | some (slug, rem) =>
        match validateWikiSlug slug with
        | .ok () => go fuel rem (insertUniqueSortedStr slug acc)
        | .error _ => go fuel rem acc
      | none => go fuel rest acc
    | fuel + 1, _ :: rest, acc => go fuel rest acc
  let cs := source.toList
  go (cs.length + 1) cs []

private def edgeKey (e : BacklinkEdge) : String :=
  let kTag := match e.kind with | .explicitLink => "0" | .wikiBracketRef => "1" | .sharedCitation => "2"
  let aTag := match e.viaAddr? with | some a => hex128OfAddr a | none => ""
  s!"{e.targetSlug}|{e.fromSlug}|{e.fromPageId}|{kTag}|{aTag}"

private def insertUniqueEdge (e : BacklinkEdge) : List BacklinkEdge → List BacklinkEdge
  | [] => [e]
  | x :: rest =>
    if e == x then x :: rest
    else if edgeKey e < edgeKey x then e :: x :: rest
    else x :: insertUniqueEdge e rest

private def addBacklinkToMap (target : String) (e : BacklinkEdge) :
    List (String × List BacklinkEdge) → List (String × List BacklinkEdge)
  | [] => [(target, [e])]
  | (k, es) :: rest =>
    if target == k then (k, insertUniqueEdge e es) :: rest
    else if target < k then (target, [e]) :: (k, es) :: rest
    else (k, es) :: addBacklinkToMap target e rest

private def addCitationIndex (addr : Address) (slug : String) :
    List (Address × List String) → List (Address × List String)
  | [] => [(addr, [slug])]
  | (k, ss) :: rest =>
    if addr == k then (k, insertUniqueSortedStr slug ss) :: rest
    else if IxDE.Wiki.Wire.addrLt addr k then (addr, [slug]) :: (k, ss) :: rest
    else (k, ss) :: addCitationIndex addr slug rest

/-- Build a deterministic `BacklinkGraph` over all materialized wiki pages, surfacing any
    citation parse errors in `citationErrors` (`P2-8`). -/
def buildBacklinkGraph (pages : List MaterializedWikiPage) : BacklinkGraph := Id.run do
  let mut byTarget : List (String × List BacklinkEdge) := []
  let mut byCit : List (Address × List String) := []
  let mut citErrs : List (String × String) := []

  for p in pages do
    -- 1. Explicit `WikiOpAction.link` edges
    for lk in p.explicitLinks do
      byTarget := addBacklinkToMap lk.targetSlug {
        fromPageId := p.pageId, fromSlug := p.slug,
        targetSlug := lk.targetSlug, kind := .explicitLink
      } byTarget
    -- 2. Inline `[[slug]]` wiki references
    for targetSlug in extractWikiBracketLinks p.versoSource do
      if targetSlug != p.slug then
        byTarget := addBacklinkToMap targetSlug {
          fromPageId := p.pageId, fromSlug := p.slug,
          targetSlug, kind := .wikiBracketRef
        } byTarget
    -- 3. Citation reverse index (explicit + inline `ixon://`), surfacing parse errors (`P2-8`)!
    let mut allCits := p.citations
    match extractCitations p.versoSource with
    | .ok inlineCits =>
      for c in inlineCits do allCits := insertUniqueSortedAddr c.targetAddr allCits
    | .error e =>
      citErrs := citErrs ++ [(p.pageId, e)]
    for addr in allCits do
      byCit := addCitationIndex addr p.slug byCit

  -- 4. Shared `ixon://<128-hex>` citation backlinks between distinct pages
  for (addr, citingSlugs) in byCit do
    for srcSlug in citingSlugs do
      for dstSlug in citingSlugs do
        if srcSlug != dstSlug then
          let fromId := (pages.find? (fun p => p.slug == srcSlug)).map (·.pageId) |>.getD srcSlug
          byTarget := addBacklinkToMap dstSlug {
            fromPageId := fromId, fromSlug := srcSlug,
            targetSlug := dstSlug, kind := .sharedCitation, viaAddr? := some addr
          } byTarget

  return { byTargetSlug := byTarget, byCitation := byCit, citationErrors := citErrs }

/-- Fail-closed backlink graph builder returning `.error` if ANY page has malformed citations (`P2-8`). -/
def buildBacklinkGraphChecked (pages : List MaterializedWikiPage) : Except String BacklinkGraph :=
  let g := buildBacklinkGraph pages
  if g.citationErrors.isEmpty then .ok g
  else
    let rendered := g.citationErrors.map fun (pid, err) => s!"{pid}: {err}"
    .error ("wiki backlink citation parse error(s): " ++ "; ".intercalate rendered)

def BacklinkGraph.backlinksFor (g : BacklinkGraph) (slug : String) : List BacklinkEdge :=
  (g.byTargetSlug.find? (fun p => p.1 == slug)).map Prod.snd |>.getD []

/-! ## 5. `/plans.ixon` (Ergonomic `.ixon`, ZERO JSON!) & `/llms.txt` Index Generators -/

def wikiPlanEntrySpec : StructSpec := {
  name := "IxDE.Wiki.PlanEntry"
  fields := [
    { name := "pageId", ty := .string },
    { name := "slug", ty := .string },
    { name := "title", ty := .string },
    { name := "archived", ty := .bool, default? := some (.bool false) },
    { name := "labels", ty := .list .string, default? := some (.list .string []) },
    { name := "citations", ty := .list .address, default? := some (.list .address []) },
    { name := "backlinks", ty := .list .string, default? := some (.list .string []) },
    { name := "opCount", ty := .nat, default? := some (.nat 1) }
  ]
}

def wikiPlansIndexSpec : StructSpec := {
  name := "IxDE.Wiki.PlansIndex"
  fields := [
    { name := "envRoot", ty := .address },
    { name := "pageCount", ty := .nat },
    { name := "pages", ty := .list (.named "IxDE.Wiki.PlanEntry"),
      default? := some (.list (.named "IxDE.Wiki.PlanEntry") []) }
  ]
}

/-- Schema environment for ergonomic `/plans.ixon` output (parseable by `IxDE.IxonData`, ZERO JSON!). -/
def plansSchemaEnv : SchemaEnv :=
  SchemaEnv.empty
    |>.addStruct wikiPlanEntrySpec
    |>.addStruct wikiPlansIndexSpec

private def insertPageSorted (p : MaterializedWikiPage) :
    List MaterializedWikiPage → List MaterializedWikiPage
  | [] => [p]
  | x :: rest =>
    if p.slug < x.slug || (p.slug == x.slug && p.pageId < x.pageId) then p :: x :: rest
    else x :: insertPageSorted p rest

def sortPagesCanonical (pages : List MaterializedWikiPage) : List MaterializedWikiPage :=
  pages.foldl (fun acc p => insertPageSorted p acc) []

/-- Convert `(envRoot, pages, graph)` into a canonical schema-typed `IxDE.IxonData.DataVal`. -/
def plansIndexDataVal (envRoot : Address) (pages : List MaterializedWikiPage)
    (graph : BacklinkGraph) : DataVal :=
  let sorted := sortPagesCanonical pages
  let entries : List DataVal := sorted.map fun p =>
    let bLinks := sortDedupStrs ((graph.backlinksFor p.slug).map (·.fromSlug))
    .structVal "IxDE.Wiki.PlanEntry" [
      ("pageId", .string p.pageId),
      ("slug", .string p.slug),
      ("title", .string p.title),
      ("archived", .bool p.archived),
      ("labels", .list .string (p.labels.map DataVal.string)),
      ("citations", .list .address (p.citations.map DataVal.address)),
      ("backlinks", .list .string (bLinks.map DataVal.string)),
      ("opCount", .nat p.opCount)
    ]
  .structVal "IxDE.Wiki.PlansIndex" [
    ("envRoot", .address envRoot),
    ("pageCount", .nat sorted.length),
    ("pages", .list (.named "IxDE.Wiki.PlanEntry") entries)
  ]

/-- Generate ergonomic `/plans.ixon` via `IxDE.IxonData.printDocument` (**ZERO JSON!**). -/
def generatePlansIxon (envRoot : Address) (pages : List MaterializedWikiPage)
    (graph : BacklinkGraph) (omitDefaults : Bool := false) : String :=
  printDocument plansSchemaEnv (.named "IxDE.Wiki.PlansIndex")
    (plansIndexDataVal envRoot pages graph)
    { includeSchemaHeader := true, omitDefaults }

/-- Generate deterministic plain-text `/llms.txt` wiki index for LLM/agent consumption. -/
def generateLlmsTxt (projectName : String) (envRoot : Address)
    (pages : List MaterializedWikiPage) (graph : BacklinkGraph) : String :=
  let sorted := sortPagesCanonical pages
  let headerLines : List String := [
    s!"# {projectName} — IxDE 0.7 Wiki Index",
    s!"# env_root: ixon://{hex128OfAddr envRoot}",
    s!"# pages: {sorted.length}",
    ""
  ]
  let pageLines : List String := sorted.map fun p =>
    let statusTag := if p.archived then "[archived]" else "[active]"
    let lblPart := if p.labels.isEmpty then "" else " labels=" ++ ",".intercalate p.labels
    let blSlugs := sortDedupStrs ((graph.backlinksFor p.slug).map (·.fromSlug))
    let blPart := if blSlugs.isEmpty then "" else " backlinks=" ++ ",".intercalate blSlugs
    s!"- {p.title} ({p.slug}) {statusTag} citations={p.citations.length}{lblPart}{blPart}"
  "\n".intercalate (headerLines ++ pageLines) ++ "\n"

/-! ## 6. Proved Copy-Only `wikiPromote` (`docs/<slug>.md`) -/

/-- A promoted Markdown document emitted under `docs/<slug>.md` from a verified wiki page. -/
structure PromotedDoc where
  path          : String
  sourcePageId  : String
  sourceSlug    : String
  pinnedEnvRoot : Address
  citations     : List IxonCitation
  markdown      : String
  contentDigest : Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Repository state strictly separating immutable canonical wiki causal op logs from
    projected `docs/<slug>.md` promoted outputs (enforcing copy-only semantics!). -/
structure WikiRepoState where
  canonicalWikiOps : List (String × List (Address × WikiPageOp)) := []
  promotedDocs     : List (String × PromotedDoc) := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WikiRepoState

def empty : WikiRepoState := {}

/-- Append a canonical `WikiPageOp` (`E9 18`) to `pageId`'s immutable op log. -/
def appendOp (repo : WikiRepoState) (op : WikiPageOp) : Except String (WikiRepoState × Address) := do
  let h ← op.opHash
  let rec upd : List (String × List (Address × WikiPageOp)) →
      List (String × List (Address × WikiPageOp))
    | [] => [(op.pageId, [(h, op)])]
    | (pid, ops) :: rest =>
      if pid == op.pageId then (pid, (h, op) :: ops) :: rest
      else (pid, ops) :: upd rest
  return ({ repo with canonicalWikiOps := upd repo.canonicalWikiOps }, h)

def opsForPage (repo : WikiRepoState) (pageId : String) : List (Address × WikiPageOp) :=
  (repo.canonicalWikiOps.find? (fun p => p.1 == pageId)).map Prod.snd |>.getD []

def materializePage (repo : WikiRepoState) (pageId : String) : Except String MaterializedWikiPage :=
  foldWikiOps pageId (repo.opsForPage pageId)

def materializeAllPages (repo : WikiRepoState) : Except String (List MaterializedWikiPage) := do
  let mut out : List MaterializedWikiPage := []
  for (pid, ops) in repo.canonicalWikiOps do
    let p ← foldWikiOps pid ops
    out := out ++ [p]
  return sortPagesCanonical out

private def upsertPromotedDoc (doc : PromotedDoc) :
    List (String × PromotedDoc) → List (String × PromotedDoc)
  | [] => [(doc.path, doc)]
  | (k, v) :: rest =>
    if k == doc.path then (doc.path, doc) :: rest
    else if doc.path < k then (doc.path, doc) :: (k, v) :: rest
    else (k, v) :: upsertPromotedDoc doc rest

/-- Sanitize arbitrary text before embedding inside an HTML `<!-- ... -->` comment (`P2-8`):
    eliminates every `--` sequence, `>` and `<`, and any trailing `-` so comment breakout is impossible. -/
def sanitizeHtmlCommentChars : List Char → List Char
  | [] => []
  | '-' :: '-' :: rest => '-' :: ' ' :: sanitizeHtmlCommentChars ('-' :: rest)
  | '>' :: rest => ' ' :: sanitizeHtmlCommentChars rest
  | '<' :: rest => ' ' :: sanitizeHtmlCommentChars rest
  | c :: rest => c :: sanitizeHtmlCommentChars rest

def sanitizeHtmlComment (s : String) : String :=
  let step1 := sanitizeHtmlCommentChars s.toList
  let clean := match step1.reverse with
    | '-' :: r => ('_' :: r).reverse
    | _ => step1
  String.ofList clean

def renderPromotedMarkdown (page : MaterializedWikiPage) (pinnedEnvRoot : Address)
    (verifiedCits : List IxonCitation) : String :=
  let safePageId := sanitizeHtmlComment page.pageId
  let safeSlug := sanitizeHtmlComment page.slug
  let citLines := verifiedCits.map fun c => s!"- `{c.rawUri}`"
  let citSection :=
    if citLines.isEmpty then ""
    else "\n## Verified Citations\n\n" ++ "\n".intercalate citLines ++ "\n"
  s!"<!-- promoted-from: wiki/{safePageId} ({safeSlug}) -->\n" ++
  s!"<!-- env-root: ixon://{hex128OfAddr pinnedEnvRoot} -->\n\n" ++
  s!"# {page.title}\n\n" ++
  page.versoSource ++ "\n" ++ citSection

/-- **Copy-only `wikiPromote`**:
    1. Materializes `pageId` from `repo.canonicalWikiOps`.
    2. Rejects archived pages or invalid slugs.
    3. Verifies EVERY inline `ixon://<128-hex>` and explicit citation against `pinnedEnvRoot` + `envIndex`.
    4. Emits `docs/<slug>.md` into `repo.promotedDocs` WITHOUT mutating or deleting
       `repo.canonicalWikiOps`! -/
def wikiPromote (repo : WikiRepoState) (pageId : String)
    (pinnedEnvRoot : Address) (envIndex : PinnedEnvIndex) :
    Except String (WikiRepoState × PromotedDoc) := do
  let page ← repo.materializePage pageId
  validateWikiSlug page.slug
  if page.archived then
    throw s!"wikiPromote: cannot promote archived wiki page '{pageId}'"
  let verifiedCits ← verifyPageCitations pinnedEnvRoot envIndex page.versoSource page.citations
  let docPath := "docs/" ++ page.slug ++ ".md"
  let md := renderPromotedMarkdown page pinnedEnvRoot verifiedCits
  let doc : PromotedDoc := {
    path := docPath
    sourcePageId := page.pageId
    sourceSlug := page.slug
    pinnedEnvRoot := pinnedEnvRoot
    citations := verifiedCits
    markdown := md
    contentDigest := Address.b2m16Pure md.toUTF8
  }
  let repo' : WikiRepoState := {
    canonicalWikiOps := repo.canonicalWikiOps
    promotedDocs := upsertPromotedDoc doc repo.promotedDocs
  }
  return (repo', doc)

/-! ## 7. Machine-Checked Soundness & Copy-Only Theorems (Standard Axioms Only) -/

/-- **Copy-only preservation theorem**: `wikiPromote` NEVER mutates, truncates, or deletes
    canonical wiki causal history (`canonicalWikiOps` is strictly identical before and after). -/
theorem wikiPromote_preserves_canonical_history
    {repo repo' : WikiRepoState} {pageId : String} {pinnedEnvRoot : Address}
    {envIndex : PinnedEnvIndex} {doc : PromotedDoc}
    (h : repo.wikiPromote pageId pinnedEnvRoot envIndex = .ok (repo', doc)) :
    repo'.canonicalWikiOps = repo.canonicalWikiOps := by
  unfold wikiPromote at h
  cases hm : repo.materializePage pageId with
  | error e => simp [hm, bind, Except.bind] at h
  | ok page =>
    simp only [hm, bind, Except.bind] at h
    cases hv : validateWikiSlug page.slug with
    | error e => simp [hv] at h
    | ok _ =>
      simp only [hv] at h
      split at h
      · cases h
      · cases hc : verifyPageCitations pinnedEnvRoot envIndex page.versoSource page.citations with
        | error e => simp [hc] at h
        | ok cits =>
          simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hrepo, _⟩
          rw [← hrepo]

/-- `wikiPromote` ALWAYS writes exclusively under `docs/<slug>.md`. -/
theorem wikiPromote_doc_path
    {repo repo' : WikiRepoState} {pageId : String} {pinnedEnvRoot : Address}
    {envIndex : PinnedEnvIndex} {doc : PromotedDoc}
    (h : repo.wikiPromote pageId pinnedEnvRoot envIndex = .ok (repo', doc)) :
    doc.path = "docs/" ++ doc.sourceSlug ++ ".md" := by
  unfold wikiPromote at h
  cases hm : repo.materializePage pageId with
  | error e => simp [hm, bind, Except.bind] at h
  | ok page =>
    simp only [hm, bind, Except.bind] at h
    cases hv : validateWikiSlug page.slug with
    | error e => simp [hv] at h
    | ok _ =>
      simp only [hv] at h
      split at h
      · cases h
      · cases hc : verifyPageCitations pinnedEnvRoot envIndex page.versoSource page.citations with
        | error e => simp [hc] at h
        | ok cits =>
          simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, hdoc⟩
          rw [← hdoc]

/-- Archived pages are NEVER promoted. -/
theorem wikiPromote_rejects_archived
    {repo : WikiRepoState} {pageId : String} {pinnedEnvRoot : Address}
    {envIndex : PinnedEnvIndex} {page : MaterializedWikiPage}
    (hm : repo.materializePage pageId = .ok page)
    (hv : validateWikiSlug page.slug = .ok ())
    (harch : page.archived = true) :
    (repo.wikiPromote pageId pinnedEnvRoot envIndex).isOk = false := by
  unfold wikiPromote
  simp [hm, hv, harch, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    Except.isOk, Except.toBool]

/-- Any page whose citations fail verification against `pinnedEnvRoot` CANNOT be promoted. -/
theorem wikiPromote_rejects_unverified_citation
    {repo : WikiRepoState} {pageId : String} {pinnedEnvRoot : Address}
    {envIndex : PinnedEnvIndex} {page : MaterializedWikiPage} {err : String}
    (hm : repo.materializePage pageId = .ok page)
    (hv : validateWikiSlug page.slug = .ok ())
    (harch : page.archived = false)
    (hbad : verifyPageCitations pinnedEnvRoot envIndex page.versoSource page.citations = .error err) :
    repo.wikiPromote pageId pinnedEnvRoot envIndex = .error err := by
  unfold wikiPromote
  simp [hm, hv, harch, hbad, bind, Except.bind]

end WikiRepoState

/-- Citation verification ALWAYS fails closed when the index's `envRoot` mismatches `pinnedEnvRoot`. -/
theorem verifyCitation_rejects_wrong_envRoot
    {pinnedEnvRoot : Address} {idx : PinnedEnvIndex} {cit : IxonCitation}
    (hne : idx.envRoot ≠ pinnedEnvRoot) :
    (verifyCitationAgainstEnv pinnedEnvRoot idx cit).isOk = false := by
  unfold verifyCitationAgainstEnv
  simp [hne, Except.isOk, Except.toBool]

/-- `WikiPageOp.decodeCanonical` rejects `0xFF.*` dev-version wire bytes fail-closed. -/
theorem wikiPageOp_rejects_dev_version :
    (WikiPageOp.decodeCanonical (ByteArray.mk #[0xE9, 0x18, 0xFF, 0x00, 0x00])).isOk = false := by
  decide

/-- `WikiPageOp.decodeCanonical` rejects wrong `TagRegistry` tag bytes fail-closed. -/
theorem wikiPageOp_rejects_wrong_tag :
    (WikiPageOp.decodeCanonical (ByteArray.mk #[0xE9, 0x19, 0x00, 0x06, 0x00])).isOk = false := by
  decide

end IxDE.Wiki
