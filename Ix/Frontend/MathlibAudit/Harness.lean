/-
  Ix.Frontend.MathlibAudit.Harness: Repeatable Empirical Coverage & Hill-Climbing
  Harness for `Ix.Frontend.Parser` and `Ix.Frontend.Elab` on Real Lean 4 / Mathlib Files.

  Usage (on Build Xeon, capped to `<= 6` cores):
    `lake build Ix.Frontend.MathlibAudit.Harness --wfail`
    `lake env lean --run Ix/Frontend/MathlibAudit/Harness.lean -- \
       --root <corpus-root> --slice check|build-math|stratified|init|batteries \
       [--file-list <path>] [--offset N] [--limit N] [--json <out.json>] [--skip-elab] [--verbose]`

  Measures and reports:
  1. Whole-file parsing (`% files parsed cleanly`: raw unmodified AND header-stripped)
  2. Whole-file elaboration (`% full modules checked`)
  3. Per-declaration resilient parsing (`% commands parsed`, `% declarations parsed`,
     `% theorem statements parsed`)
  4. Per-declaration elaboration (`% statements elaborated`, `% defs/types elaborated`,
     `% full declarations elaborated`, both raw and excluding external missing-import errors)
  5. Exact ranked histograms of the top-15 parser failure buckets and top-15 elaborator
     failure buckets, with concrete file:line code snippets and raw error messages!
-/
import Ix.Frontend.Elab.Command
import Ix.Frontend.MathlibAudit.Slices
import Ix.Frontend.MathlibAudit.Chunker
import Ix.Frontend.MathlibAudit.Classify
import Lean.Data.Json

set_option autoImplicit false

namespace Ix.Frontend.MathlibAudit

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab

/-- A concrete example attached to a failure bucket for diagnostic inspection. -/
structure FailureExample where
  file     : String
  line     : Nat
  token    : String
  errorMsg : String
  snippet  : String
  deriving Repr, Inhabited

/-- Aggregated bucket statistics (count + up to 3 representative examples). -/
structure BucketStats where
  bucket           : String
  count            : Nat := 0
  isExternalImport : Bool := false
  examples         : Array FailureExample := #[]
  deriving Repr, Inhabited

/-- Per-file audit record. -/
structure FileAuditResult where
  relPath            : String
  rawFileParsed      : Bool := false
  rawFileElabbed     : Bool := false
  rawFileError       : String := ""
  noHdrFileParsed    : Bool := false
  noHdrFileElabbed   : Bool := false
  noHdrFileError     : String := ""
  totalChunks        : Nat := 0
  parsedChunks       : Nat := 0
  totalDecls         : Nat := 0
  parsedDecls        : Nat := 0
  totalTheorems      : Nat := 0
  parsedTheorems     : Nat := 0
  thmStmtsParsed     : Nat := 0
  thmStmtsElabbed    : Nat := 0
  totalDefs          : Nat := 0
  parsedDefs         : Nat := 0
  defsElabbed        : Nat := 0
  declsElabbedFull   : Nat := 0
  declsElabMissImp   : Nat := 0
  declsElabIntFail   : Nat := 0
  deriving Repr, Inhabited

/-- Aggregate audit summary across a slice. -/
structure SliceAuditSummary where
  sliceName          : String
  filesTotal         : Nat := 0
  filesRawParsed     : Nat := 0
  filesRawElabbed    : Nat := 0
  filesNoHdrParsed   : Nat := 0
  filesNoHdrElabbed  : Nat := 0
  chunksTotal        : Nat := 0
  chunksParsed       : Nat := 0
  declsTotal         : Nat := 0
  declsParsed        : Nat := 0
  theoremsTotal      : Nat := 0
  theoremsParsed     : Nat := 0
  thmStmtsParsed     : Nat := 0
  thmStmtsElabbed    : Nat := 0
  thmStmtsMissImp    : Nat := 0
  thmStmtsIntFail    : Nat := 0
  defsTotal          : Nat := 0
  defsParsed         : Nat := 0
  defsElabbed        : Nat := 0
  defsMissImp        : Nat := 0
  defsIntFail        : Nat := 0
  declsElabbedFull   : Nat := 0
  declsElabMissImp   : Nat := 0
  declsElabIntFail   : Nat := 0
  parserBuckets      : Std.HashMap String BucketStats := {}
  elabBuckets        : Std.HashMap String BucketStats := {}
  stmtElabBuckets    : Std.HashMap String BucketStats := {}
  rawFileBuckets     : Std.HashMap String BucketStats := {}
  noHdrFileBuckets   : Std.HashMap String BucketStats := {}
  fileResults        : Array FileAuditResult := #[]

/-- Record a failure into a bucket map, retaining up to 3 concrete examples per bucket. -/
private def recordBucket (m : Std.HashMap String BucketStats) (fc : FailureClass)
    (ex : FailureExample) : Std.HashMap String BucketStats :=
  let prev := m.getD fc.bucket { bucket := fc.bucket, isExternalImport := fc.isExternalImport }
  let examples := if prev.examples.size < 3 then prev.examples.push ex else prev.examples
  m.insert fc.bucket { prev with count := prev.count + 1, examples }

/-- Elaborate a parsed `Stx` module against `baseEnv`, preserving `ElabError.pos?` for precise
    failure attribution. When `coreOnly = true`, uses `elabTermCore` (disabling the tactic
    engine, useful for auditing statement/def elaboration cleanly when `simp` diverges). -/
private def elabStxWithPos (moduleStx : Stx) (baseEnv : IxElabEnv) (seedPrelude : Bool)
    (coreOnly : Bool := false) : Except ElabError IxElabEnv := do
  match buildModuleIndex moduleStx with
  | .error msg => .error { pos? := none, msg }
  | .ok modIdx =>
    let env0 := if seedPrelude then seedCorePreludeIfMissing baseEnv modIdx else baseEnv
    match scheduleModuleDecls modIdx (fun n => env0.contains n) (fun n => env0.isCtor n) with
    | .error msg => .error { pos? := none, msg }
    | .ok sched =>
      if coreOnly then
        elabModuleScheduleWith elabTermCore sched env0 false
      else
        elabModuleSchedule sched env0 false

/-- Base prelude environment seeded once per file: runs `seedCorePreludeIfMissing` FIRST
    so `Bool`, `Nat`, `Eq`, `List`, `Option`, `Prod`, `Decidable`, `Subtype`, `Sigma`, `Coe`
    are registered as real inductives/structures, then supplements with `seedLeanInitArith`
    for `OfNat`/`HAdd`/`HPow` arithmetic classes without overwriting inductives. -/
private def mkAuditBaseEnv : IxElabEnv :=
  let emptyModIdx : ModuleIndex := {}
  let coreEnv := seedCorePreludeIfMissing IxElabEnv.empty emptyModIdx
  seedLeanInitArith coreEnv

/-- Wrap a single declaration chunk with the currently active parsed scope prefix
    (`universe`, `variable`, `open`, `namespace` + matching `end`s). -/
private def wrapWithScope (scopeLines : Array String) (openNsDepth : Nat) (chunkSrc : String) :
    String × Nat :=
  if scopeLines.isEmpty then (chunkSrc, 0)
  else
    let pre := String.intercalate "\n" scopeLines.toList ++ "\n"
    let preLineCount := (pre.splitOn "\n").length - 1
    let ends := String.intercalate "\n" (List.replicate openNsDepth "end")
    let full := if openNsDepth == 0 then pre ++ chunkSrc else pre ++ chunkSrc ++ "\n" ++ ends
    (full, preLineCount)

/-- Audit a single file with `Ix.Frontend.Parser` and `Ix.Frontend.Elab`. -/
def auditFile (rootDir relPath : String) (skipElab coreOnly : Bool) (acc : SliceAuditSummary) :
    IO SliceAuditSummary := do
  let fullPath : System.FilePath := System.FilePath.mk rootDir / relPath
  let src ← IO.FS.readFile fullPath
  let mut s := acc
  s := { s with filesTotal := s.filesTotal + 1 }
  let mut fres : FileAuditResult := { relPath }

  -- 1. Raw whole-file strict parse & elab
  match parseModuleWithEnv src relPath defaultParserEnv with
  | .ok (stx, _) =>
    fres := { fres with rawFileParsed := true }
    s := { s with filesRawParsed := s.filesRawParsed + 1 }
    if !skipElab then
      match elabStxWithPos stx mkAuditBaseEnv true coreOnly with
      | .ok _ =>
        fres := { fres with rawFileElabbed := true }
        s := { s with filesRawElabbed := s.filesRawElabbed + 1 }
      | .error e =>
        fres := { fres with rawFileError := e.msg }
  | .error err =>
    fres := { fres with rawFileError := err }
    let (ln, col, msg) := parseParserErrLoc err
    let tok := extractTokenAtLineCol src ln col
    let rawLn := getRawLine src ln
    let snip := extractLineSnippet src ln
    let fc := classifyParserFailure msg tok rawLn col "" src
    s := { s with rawFileBuckets := (recordBucket s.rawFileBuckets fc
      { file := relPath, line := ln, token := tok, errorMsg := msg, snippet := snip }) }

  -- 2. Header-stripped whole-file parse & elab (beyond Lean 4.22+ module boilerplate)
  let noHdr := stripModuleHeader src
  match parseModuleWithEnv noHdr relPath defaultParserEnv with
  | .ok (stx, _) =>
    fres := { fres with noHdrFileParsed := true }
    s := { s with filesNoHdrParsed := s.filesNoHdrParsed + 1 }
    if !skipElab then
      match elabStxWithPos stx mkAuditBaseEnv true coreOnly with
      | .ok _ =>
        fres := { fres with noHdrFileElabbed := true }
        s := { s with filesNoHdrElabbed := s.filesNoHdrElabbed + 1 }
      | .error e =>
        fres := { fres with noHdrFileError := e.msg }
  | .error err =>
    fres := { fres with noHdrFileError := err }
    let (ln, col, msg) := parseParserErrLoc err
    let tok := extractTokenAtLineCol noHdr ln col
    let rawLn := getRawLine noHdr ln
    let snip := extractLineSnippet noHdr ln
    let fc := classifyParserFailure msg tok rawLn col "" noHdr
    s := { s with noHdrFileBuckets := (recordBucket s.noHdrFileBuckets fc
      { file := relPath, line := ln, token := tok, errorMsg := msg, snippet := snip }) }

  -- 3. Resilient per-chunk / per-declaration parse & elaboration
  let chunks := splitTopLevelChunks src
  let mut pEnv : IxParserEnv := defaultParserEnv
  let mut eEnv : IxElabEnv := mkAuditBaseEnv
  let mut scopeLines : Array String := #[]
  let mut openNsDepth : Nat := 0

  for ch in chunks do
    fres := { fres with totalChunks := fres.totalChunks + 1 }
    s := { s with chunksTotal := s.chunksTotal + 1 }
    if ch.isDecl then
      fres := { fres with totalDecls := fres.totalDecls + 1 }
      s := { s with declsTotal := s.declsTotal + 1 }
      if ch.isTheorem then
        fres := { fres with totalTheorems := fres.totalTheorems + 1 }
        s := { s with theoremsTotal := s.theoremsTotal + 1 }
      else
        fres := { fres with totalDefs := fres.totalDefs + 1 }
        s := { s with defsTotal := s.defsTotal + 1 }

    -- Try parsing this chunk with dynamic `pEnv`
    let parseRes := parseModuleWithEnv ch.rawText relPath pEnv
    match parseRes with
    | .ok (stx, pEnv') =>
      pEnv := pEnv'
      fres := { fres with parsedChunks := fres.parsedChunks + 1 }
      s := { s with chunksParsed := s.chunksParsed + 1 }
      -- Track successfully parsed scope commands for subsequent declarations
      if ch.isScope then
        if ch.declKw == "namespace" || ch.declKw == "section" then
          scopeLines := scopeLines.push ch.rawText
          openNsDepth := openNsDepth + 1
        else if ch.declKw == "end" then
          if openNsDepth > 0 then
            scopeLines := scopeLines.push ch.rawText
            openNsDepth := openNsDepth - 1
        else if ch.declKw == "universe" || ch.declKw == "variable" || ch.declKw == "open" then
          scopeLines := scopeLines.push ch.rawText
      if ch.isDecl then
        fres := { fres with parsedDecls := fres.parsedDecls + 1 }
        s := { s with declsParsed := s.declsParsed + 1 }
        if ch.isTheorem then
          fres := { fres with parsedTheorems := fres.parsedTheorems + 1 }
          s := { s with theoremsParsed := s.theoremsParsed + 1 }
        else
          fres := { fres with parsedDefs := fres.parsedDefs + 1 }
          s := { s with defsParsed := s.defsParsed + 1 }

        -- Elaborate this parsed declaration in accumulated file scope + `eEnv`
        if !skipElab then
          let (wrapped, preLines) := wrapWithScope scopeLines openNsDepth ch.rawText
          let elabTargetStx : Stx :=
            match parseModuleWithEnv wrapped relPath pEnv with
            | .ok (wStx, _) => wStx
            | .error _      => stx
          let elabSrc := if preLines > 0 then wrapped else ch.rawText
          match elabStxWithPos elabTargetStx eEnv true coreOnly with
          | .ok eEnv' =>
            eEnv := eEnv'
            fres := { fres with declsElabbedFull := fres.declsElabbedFull + 1 }
            s := { s with declsElabbedFull := s.declsElabbedFull + 1 }
            if !ch.isTheorem then
              fres := { fres with defsElabbed := fres.defsElabbed + 1 }
              s := { s with defsElabbed := s.defsElabbed + 1 }
          | .error err =>
            let (relLn, tok) := match err.pos? with
              | some bp => extractTokenAtBytePos elabSrc bp
              | none    => (1, ch.declKw)
            let chunkLn := if relLn > preLines then relLn - preLines else 1
            let fileLn := ch.startLine + chunkLn - 1
            let snip := extractLineSnippet ch.rawText chunkLn
            let fc := classifyElabFailure err.msg tok snip
            s := { s with elabBuckets := (recordBucket s.elabBuckets fc
              { file := relPath, line := fileLn, token := tok, errorMsg := err.msg, snippet := snip }) }
            if fc.isExternalImport then
              fres := { fres with declsElabMissImp := fres.declsElabMissImp + 1 }
              s := { s with declsElabMissImp := s.declsElabMissImp + 1 }
              if !ch.isTheorem then s := { s with defsMissImp := s.defsMissImp + 1 }
            else
              fres := { fres with declsElabIntFail := fres.declsElabIntFail + 1 }
              s := { s with declsElabIntFail := s.declsElabIntFail + 1 }
              if !ch.isTheorem then s := { s with defsIntFail := s.defsIntFail + 1 }
    | .error err =>
      let (relLn, col, msg) := parseParserErrLoc err
      let fileLn := ch.startLine + relLn - 1
      let tok := extractTokenAtLineCol ch.rawText relLn col
      let rawLn := getRawLine ch.rawText relLn
      let snip := extractLineSnippet ch.rawText relLn
      let fc := classifyParserFailure msg tok rawLn col ch.declKw ch.rawText
      s := { s with parserBuckets := (recordBucket s.parserBuckets fc
        { file := relPath, line := fileLn, token := tok, errorMsg := msg, snippet := snip }) }

    -- 4. Independent Tier-1 Statement-Only Parse & Elab for ALL `theorem` / `lemma` chunks
    --    (even when the proof body `:= by ...` failed to parse!)
    if ch.isTheorem then
      if let some stub := toTheoremAxiomStub ch.rawText then
        match parseModuleWithEnv stub relPath pEnv with
        | .ok (stubStx, _) =>
          fres := { fres with thmStmtsParsed := fres.thmStmtsParsed + 1 }
          s := { s with thmStmtsParsed := s.thmStmtsParsed + 1 }
          if !skipElab then
            let (wrapped, preLines) := wrapWithScope scopeLines openNsDepth stub
            let targetStx :=
              match parseModuleWithEnv wrapped relPath pEnv with
              | .ok (wStx, _) => wStx
              | .error _      => stubStx
            let elabSrc := if preLines > 0 then wrapped else stub
            match elabStxWithPos targetStx eEnv true coreOnly with
            | .ok _ =>
              fres := { fres with thmStmtsElabbed := fres.thmStmtsElabbed + 1 }
              s := { s with thmStmtsElabbed := s.thmStmtsElabbed + 1 }
            | .error err =>
              let (relLn, tok) := match err.pos? with
                | some bp => extractTokenAtBytePos elabSrc bp
                | none    => (1, "axiom")
              let chunkLn := if relLn > preLines then relLn - preLines else 1
              let fileLn := ch.startLine + chunkLn - 1
              let snip := extractLineSnippet stub chunkLn
              let fc := classifyElabFailure err.msg tok snip
              s := { s with stmtElabBuckets := (recordBucket s.stmtElabBuckets fc
                { file := relPath, line := fileLn, token := tok, errorMsg := err.msg, snippet := snip }) }
              if fc.isExternalImport then
                s := { s with thmStmtsMissImp := s.thmStmtsMissImp + 1 }
              else
                s := { s with thmStmtsIntFail := s.thmStmtsIntFail + 1 }
        | .error _ => pure ()

  s := { s with fileResults := s.fileResults.push fres }
  return s

/-- Format percentage with 2 decimal places (`xx.xx%`). -/
private def pctStr (num den : Nat) : String :=
  if den == 0 then "0.00%"
  else
    let scaled := (num * 10000) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}%"

/-- Sort buckets by descending count. -/
private def sortedBuckets (m : Std.HashMap String BucketStats) : Array BucketStats :=
  let arr := m.toList.map (·.2) |>.toArray
  arr.qsort fun a b => a.count > b.count

/-- Print ranked failure histogram (top `k` buckets). -/
private def printHistogram (title : String) (m : Std.HashMap String BucketStats) (k : Nat := 15) : IO Unit := do
  let sorted := sortedBuckets m
  let total := sorted.foldl (fun acc b => acc + b.count) 0
  IO.println s!"\n=== {title} (total failures = {total}) ==="
  for idx in [0 : min k sorted.size] do
    let b := sorted[idx]!
    let tag := if b.isExternalImport then " [ext-import]" else ""
    IO.println s!"  {idx + 1}. {b.bucket}{tag}: {b.count} ({pctStr b.count total})"
    if let some ex := b.examples[0]? then
      IO.println s!"       ex: {ex.file}:{ex.line} tok=`{ex.token}` err=`{ex.errorMsg}`"
      IO.println s!"           src: {ex.snippet}"

/-- Print full human-readable hill-climbing scorecard. -/
def printSummary (s : SliceAuditSummary) : IO Unit := do
  IO.println s!"=================================================================="
  IO.println s!"Ix.Frontend Mathlib Coverage Audit — Slice: {s.sliceName}"
  IO.println s!"=================================================================="
  IO.println s!"Files audited                 : {s.filesTotal}"
  IO.println s!"Whole-file parse (raw)        : {s.filesRawParsed} / {s.filesTotal} ({pctStr s.filesRawParsed s.filesTotal})"
  IO.println s!"Whole-file parse (no-header)  : {s.filesNoHdrParsed} / {s.filesTotal} ({pctStr s.filesNoHdrParsed s.filesTotal})"
  IO.println s!"Whole-file elab  (raw)        : {s.filesRawElabbed} / {s.filesTotal} ({pctStr s.filesRawElabbed s.filesTotal})"
  IO.println s!"Whole-file elab  (no-header)  : {s.filesNoHdrElabbed} / {s.filesTotal} ({pctStr s.filesNoHdrElabbed s.filesTotal})"
  IO.println s!"Top-level chunks parsed       : {s.chunksParsed} / {s.chunksTotal} ({pctStr s.chunksParsed s.chunksTotal})"
  IO.println s!"Declarations parsed (full)    : {s.declsParsed} / {s.declsTotal} ({pctStr s.declsParsed s.declsTotal})"
  IO.println s!"  Theorems/lemmas parsed      : {s.theoremsParsed} / {s.theoremsTotal} ({pctStr s.theoremsParsed s.theoremsTotal})"
  IO.println s!"  Defs/types/insts parsed     : {s.defsParsed} / {s.defsTotal} ({pctStr s.defsParsed s.defsTotal})"
  IO.println s!"Theorem statements parsed     : {s.thmStmtsParsed} / {s.theoremsTotal} ({pctStr s.thmStmtsParsed s.theoremsTotal})"
  IO.println s!"Theorem statements elaborated : {s.thmStmtsElabbed} / {s.thmStmtsParsed} parsed ({pctStr s.thmStmtsElabbed s.thmStmtsParsed}); {s.thmStmtsElabbed} / {s.theoremsTotal} total ({pctStr s.thmStmtsElabbed s.theoremsTotal})"
  IO.println s!"  stmt fail: ext-import={s.thmStmtsMissImp}, internal-elab={s.thmStmtsIntFail}"
  IO.println s!"Defs/types/insts elaborated   : {s.defsElabbed} / {s.defsParsed} parsed ({pctStr s.defsElabbed s.defsParsed}); {s.defsElabbed} / {s.defsTotal} total ({pctStr s.defsElabbed s.defsTotal})"
  IO.println s!"  def fail:  ext-import={s.defsMissImp}, internal-elab={s.defsIntFail}"
  IO.println s!"Full decls elaborated         : {s.declsElabbedFull} / {s.declsParsed} parsed ({pctStr s.declsElabbedFull s.declsParsed}); {s.declsElabbedFull} / {s.declsTotal} total ({pctStr s.declsElabbedFull s.declsTotal})"
  IO.println s!"  full fail: ext-import={s.declsElabMissImp}, internal-elab={s.declsElabIntFail}"
  printHistogram "TOP 15 PARSER FAILURE MODES (PER-CHUNK)" s.parserBuckets 15
  printHistogram "TOP 15 WHOLE-FILE PARSER FAILURES (HEADER-STRIPPED)" s.noHdrFileBuckets 15
  printHistogram "TOP 15 ELABORATOR FAILURE MODES (FULL DECLS)" s.elabBuckets 15
  printHistogram "TOP 15 ELABORATOR FAILURE MODES (THEOREM STATEMENTS)" s.stmtElabBuckets 15

/-- Convert bucket map to `Lean.Json` array (sorted descending). -/
private def bucketsToJson (m : Std.HashMap String BucketStats) : Lean.Json :=
  let arr := (sortedBuckets m).map fun b =>
    let exArr := b.examples.map fun e =>
      Lean.Json.mkObj [
        ("file", Lean.toJson e.file),
        ("line", Lean.toJson e.line),
        ("token", Lean.toJson e.token),
        ("error", Lean.toJson e.errorMsg),
        ("snippet", Lean.toJson e.snippet)
      ]
    Lean.Json.mkObj [
      ("bucket", Lean.toJson b.bucket),
      ("count", Lean.toJson b.count),
      ("is_external_import", Lean.toJson b.isExternalImport),
      ("examples", Lean.Json.arr exArr)
    ]
  Lean.Json.arr arr

/-- Serialize `SliceAuditSummary` to machine-readable JSON for regression tracking. -/
def summaryToJson (s : SliceAuditSummary) : Lean.Json :=
  let filesJson := s.fileResults.map fun f =>
    Lean.Json.mkObj [
      ("file", Lean.toJson f.relPath),
      ("raw_parsed", Lean.toJson f.rawFileParsed),
      ("raw_elabbed", Lean.toJson f.rawFileElabbed),
      ("no_hdr_parsed", Lean.toJson f.noHdrFileParsed),
      ("no_hdr_elabbed", Lean.toJson f.noHdrFileElabbed),
      ("chunks_total", Lean.toJson f.totalChunks),
      ("chunks_parsed", Lean.toJson f.parsedChunks),
      ("decls_total", Lean.toJson f.totalDecls),
      ("decls_parsed", Lean.toJson f.parsedDecls),
      ("theorems_total", Lean.toJson f.totalTheorems),
      ("theorems_parsed", Lean.toJson f.parsedTheorems),
      ("thm_stmts_parsed", Lean.toJson f.thmStmtsParsed),
      ("thm_stmts_elabbed", Lean.toJson f.thmStmtsElabbed),
      ("defs_total", Lean.toJson f.totalDefs),
      ("defs_parsed", Lean.toJson f.parsedDefs),
      ("defs_elabbed", Lean.toJson f.defsElabbed),
      ("decls_elabbed_full", Lean.toJson f.declsElabbedFull)
    ]
  Lean.Json.mkObj [
    ("slice", Lean.toJson s.sliceName),
    ("files_total", Lean.toJson s.filesTotal),
    ("files_raw_parsed", Lean.toJson s.filesRawParsed),
    ("files_raw_elabbed", Lean.toJson s.filesRawElabbed),
    ("files_no_hdr_parsed", Lean.toJson s.filesNoHdrParsed),
    ("files_no_hdr_elabbed", Lean.toJson s.filesNoHdrElabbed),
    ("chunks_total", Lean.toJson s.chunksTotal),
    ("chunks_parsed", Lean.toJson s.chunksParsed),
    ("decls_total", Lean.toJson s.declsTotal),
    ("decls_parsed", Lean.toJson s.declsParsed),
    ("theorems_total", Lean.toJson s.theoremsTotal),
    ("theorems_parsed", Lean.toJson s.theoremsParsed),
    ("thm_stmts_parsed", Lean.toJson s.thmStmtsParsed),
    ("thm_stmts_elabbed", Lean.toJson s.thmStmtsElabbed),
    ("thm_stmts_miss_imp", Lean.toJson s.thmStmtsMissImp),
    ("thm_stmts_int_fail", Lean.toJson s.thmStmtsIntFail),
    ("defs_total", Lean.toJson s.defsTotal),
    ("defs_parsed", Lean.toJson s.defsParsed),
    ("defs_elabbed", Lean.toJson s.defsElabbed),
    ("defs_miss_imp", Lean.toJson s.defsMissImp),
    ("defs_int_fail", Lean.toJson s.defsIntFail),
    ("decls_elabbed_full", Lean.toJson s.declsElabbedFull),
    ("decls_elab_miss_imp", Lean.toJson s.declsElabMissImp),
    ("decls_elab_int_fail", Lean.toJson s.declsElabIntFail),
    ("parser_buckets", bucketsToJson s.parserBuckets),
    ("raw_file_buckets", bucketsToJson s.rawFileBuckets),
    ("no_hdr_file_buckets", bucketsToJson s.noHdrFileBuckets),
    ("elab_buckets", bucketsToJson s.elabBuckets),
    ("stmt_elab_buckets", bucketsToJson s.stmtElabBuckets),
    ("files", Lean.Json.arr filesJson)
  ]

/-- CLI configuration parsed from command-line arguments. -/
structure CliConfig where
  rootDir  : String := "."
  slice    : String := "check"
  fileList : Option String := none
  jsonOut  : Option String := none
  offset   : Nat := 0
  limit    : Option Nat := none
  skipElab : Bool := false
  coreOnly : Bool := false
  verbose  : Bool := false
  deriving Repr, Inhabited

def parseCliArgs : List String → CliConfig → Except String CliConfig
  | [], cfg => .ok cfg
  | "--root" :: dir :: rest, cfg => parseCliArgs rest { cfg with rootDir := dir }
  | "--mathlib-root" :: dir :: rest, cfg => parseCliArgs rest { cfg with rootDir := dir }
  | "--slice" :: s :: rest, cfg => parseCliArgs rest { cfg with slice := s }
  | "--file-list" :: p :: rest, cfg => parseCliArgs rest { cfg with fileList := some p }
  | "--json" :: p :: rest, cfg => parseCliArgs rest { cfg with jsonOut := some p }
  | "--offset" :: n :: rest, cfg =>
    match n.toNat? with
    | some k => parseCliArgs rest { cfg with offset := k }
    | none => .error s!"invalid --offset value: {n}"
  | "--limit" :: n :: rest, cfg =>
    match n.toNat? with
    | some k => parseCliArgs rest { cfg with limit := some k }
    | none => .error s!"invalid --limit value: {n}"
  | "--skip-elab" :: rest, cfg => parseCliArgs rest { cfg with skipElab := true }
  | "--core-elab" :: rest, cfg => parseCliArgs rest { cfg with coreOnly := true }
  | "--verbose" :: rest, cfg => parseCliArgs rest { cfg with verbose := true }
  | "--" :: rest, cfg => parseCliArgs rest cfg
  | arg :: _, _ => .error s!"unknown argument: {arg}"

def resolveSliceFiles (cfg : CliConfig) : IO (Array String) := do
  if let some flPath := cfg.fileList then
    let txt ← IO.FS.readFile (System.FilePath.mk flPath)
    let lines := (txt.splitOn "\n").map trimStr |>.filter (!·.isEmpty)
    return lines.toArray
  match cfg.slice with
  | "check"      => return check16Slice
  | "build-math" => return buildMath41Slice
  | "stratified" => return stratified200Slice
  | "init"       => return init25Slice
  | "batteries"  => return batteries25Slice
  | other        => throw <| IO.userError s!"unknown slice '{other}' (expected check|build-math|stratified|init|batteries)"

end Ix.Frontend.MathlibAudit

open Ix.Frontend.MathlibAudit in
def main (args : List String) : IO UInt32 := do
  match parseCliArgs args {} with
  | .error e =>
    IO.eprintln s!"error: {e}"
    IO.eprintln "usage: Harness --root <dir> --slice check|build-math|stratified|init|batteries [--file-list <path>] [--offset N] [--limit N] [--json <out.json>] [--skip-elab] [--verbose]"
    return 1
  | .ok cfg =>
    let allFiles ← resolveSliceFiles cfg
    let startIdx := min cfg.offset allFiles.size
    let endIdx := match cfg.limit with
      | some lim => min (startIdx + lim) allFiles.size
      | none     => allFiles.size
    let files := allFiles.extract startIdx endIdx
    let mut summary : SliceAuditSummary := { sliceName := cfg.slice }
    for idx in [0 : files.size] do
      let rel := files[idx]!
      if cfg.verbose then
        IO.eprintln s!"[{idx + 1}/{files.size}] auditing {rel} ..."
      summary ← auditFile cfg.rootDir rel cfg.skipElab cfg.coreOnly summary
    printSummary summary
    if let some outPath := cfg.jsonOut then
      IO.FS.writeFile (System.FilePath.mk outPath) ((summaryToJson summary).pretty ++ "\n")
      IO.eprintln s!"Wrote JSON report to {outPath}"
    return 0
