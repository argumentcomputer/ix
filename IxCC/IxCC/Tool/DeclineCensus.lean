import IxCC.Recheck.Err
import Lean.Data.Json.Basic
import Lean.Data.Json.Printer

/-!
# Automated Decline Census Tool (`IxCC.Tool.DeclineCensus`)

Pure, structured report generator and classifier over IxCC's pipeline declines and
refusals (`Src.Admit`, `Lam.Erase`, `Anf`, `Fir`, `Own`, `Rt`, and downstream backend
stages):

- Classifies every compiler error/refusal into a canonical `DeclineCategory` and
  `(category, stage, code)` bucket.
- Preserves declaration names and exact accounting invariants (proved kernel-side with
  zero `sorry`: `ofOutcomes_accounting`, `build_sum_byCategory`, `build_sum_byCode`,
  `build_zeroDecline_iff`, `diff_before_accounting`).
- Supports diffing two census runs (`DeclineCensus.diff`) to track regressions and
  progress toward zero declines.
- Renders structured JSON (`ixcc/decline-census/1`) and human-readable Markdown summaries.
-/

set_option autoImplicit false

namespace IxCC.Tool.DeclineCensus

open IxCC.Recheck

/-! ## Decline Categories & Classification -/

/-- Coarse pipeline refusal category used to aggregate compiler declines. -/
inductive DeclineCategory where
  /-- Ingress, table, relevance, and `Src.Admit` rejections. -/
  | admit
  /-- `Lam.Erase` declines (`erase-*`). -/
  | erase
  /-- `Anf` replay, closure conversion, and defunctionalization (`anf.*`, `defun.*`). -/
  | anf
  /-- `Fir` lowering declines (`fir.*`). -/
  | fir
  /-- Ownership / RC / borrow lowering declines (`own.*`). -/
  | own
  /-- Runtime lowering and switch/ABI checks (`rt.*`). -/
  | rt
  /-- Downstream backend declines (`select`, `alloc`, `stacking`, `layout`, `x86`, `elf`, `exe`). -/
  | backend
  /-- Certificate parsing and CLI argument/file errors (`cert.*`, `cli.*`). -/
  | tooling
  /-- Unclassified decline category. -/
  | other
  deriving BEq, DecidableEq, Repr, Inhabited

namespace DeclineCategory

/-- Canonical wire name for JSON and Markdown output. -/
def name : DeclineCategory → String
  | .admit => "admit"
  | .erase => "erase"
  | .anf => "anf"
  | .fir => "fir"
  | .own => "own"
  | .rt => "rt"
  | .backend => "backend"
  | .tooling => "tooling"
  | .other => "other"

/-- Ordered list of all decline categories. -/
def all : List DeclineCategory :=
  [.admit, .erase, .anf, .fir, .own, .rt, .backend, .tooling, .other]

end DeclineCategory

/-- Classify a `(stage, code)` pair into its `DeclineCategory`.
Explicit code prefixes (`own.*`, `erase-*`, `anf.*`, `defun.*`, `fir.*`, `rt.*`,
backend/tooling prefixes) take precedence so cross-stage codes such as `own.*` are
categorized accurately even when carried through an existing `Recheck.Stage`. -/
def classifyStageCode (stage : Stage) (code : String) : DeclineCategory :=
  if code.startsWith "own." then .own
  else if code.startsWith "erase-" || code.startsWith "erase." then .erase
  else if code.startsWith "anf." || code.startsWith "defun." then .anf
  else if code.startsWith "fir." then .fir
  else if code.startsWith "rt." then .rt
  else if code.startsWith "select" || code.startsWith "alloc" ||
      code.startsWith "stacking" || code.startsWith "layout" ||
      code.startsWith "x86" || code.startsWith "elf" || code.startsWith "exe" then .backend
  else if code.startsWith "cert." || code.startsWith "cli." then .tooling
  else
    match stage with
    | .ingress | .table | .relevance | .admit => .admit
    | .erase => .erase
    | .anf => .anf
    | .fir => .fir
    | .rt => .rt
    | .select | .alloc | .stacking | .layout | .x86 | .elf | .exe => .backend
    | .cert | .cli => .tooling

/-- Classify a `Recheck.Err` into its `DeclineCategory`. -/
def classifyErr (e : Err) : DeclineCategory :=
  classifyStageCode e.stage e.code

/-! ## Decline Entries & Pipeline Adapters -/

/-- A single declined declaration with its stage, category, code, and diagnostic message. -/
structure DeclineEntry where
  decl : String
  stage : Stage
  category : DeclineCategory
  code : String
  message : String
  deriving BEq, DecidableEq, Repr, Inhabited

namespace DeclineEntry

/-- Build a `DeclineEntry` from a generic `Recheck.Err`. -/
def ofErr (decl : String) (e : Err) : DeclineEntry :=
  { decl
    stage := e.stage
    category := classifyErr e
    code := e.code
    message := e.message }

/-- Build a `DeclineEntry` from a `Src.Diag` (defaults to `.admit` stage). -/
def ofDiag (decl : String) (d : Src.Diag) (stage : Stage := .admit) : DeclineEntry :=
  ofErr decl (Err.ofDiag stage d)

/-- Build a `DeclineEntry` from a `Lam.Erase.EraseError`. -/
def ofErase (decl : String) (e : Lam.Erase.EraseError) : DeclineEntry :=
  ofErr decl (Err.ofErase e)

/-- Build a `DeclineEntry` from an `Anf.Pipeline.closures` error message. -/
def ofClosures (decl : String) (msg : String) : DeclineEntry :=
  ofErr decl (Err.ofClosures msg)

/-- Build a `DeclineEntry` from a `Fir.Lower.Error`. -/
def ofFir (decl : String) (e : Fir.Lower.Error) : DeclineEntry :=
  ofErr decl (Err.ofFir e)

/-- Build a `DeclineEntry` from an ownership lowering error (`own.*`). -/
def ofOwn (decl : String) (code : String) (message : String) : DeclineEntry :=
  let normalized := if code.startsWith "own." then code else s!"own.{code}"
  ofErr decl { stage := .fir, code := normalized, message }

/-- Build a `DeclineEntry` from an `Rt.Error`. -/
def ofRt (decl : String) (e : Rt.Error) : DeclineEntry :=
  ofErr decl (Err.ofRt e)

/-- Build a `DeclineEntry` from an `Rt.SwitchError`. -/
def ofSwitch (decl : String) (e : Rt.SwitchError) : DeclineEntry :=
  ofErr decl (Err.ofSwitch e)

/-- Build a `DeclineEntry` from an `Xv.Select.Error`. -/
def ofSelect (decl : String) (e : Xv.Select.Error) : DeclineEntry :=
  ofErr decl (Err.ofSelect e)

/-- Build a `DeclineEntry` from an `Xv.Validate.Err`. -/
def ofValidate (decl : String) (e : Xv.Validate.Err) : DeclineEntry :=
  ofErr decl (Err.ofValidate e)

/-- Build a `DeclineEntry` from a `Backend.Error`. -/
def ofBackend (decl : String) (e : Backend.Error) : DeclineEntry :=
  ofErr decl (Err.ofBackend e)

end DeclineEntry

/-- Per-declaration outcome for building a full census including compiled counts. -/
inductive DeclOutcome where
  | compiled (decl : String)
  | declined (entry : DeclineEntry)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace DeclOutcome

/-- Convert a compilation `Except Err α` for `decl` into a `DeclOutcome`. -/
def ofExcept {α : Type} (decl : String) : Except Err α → DeclOutcome
  | .ok _ => .compiled decl
  | .error e => .declined (DeclineEntry.ofErr decl e)

end DeclOutcome

/-! ## Census Buckets, Aggregation & Accounting Invariants -/

/-- Aggregated declines for one `DeclineCategory`. -/
structure CategoryBucket where
  category : DeclineCategory
  count : Nat
  decls : List String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Aggregated declines for one `(category, stage, code)` triple. -/
structure CodeBucket where
  category : DeclineCategory
  stage : Stage
  code : String
  count : Nat
  decls : List String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Insert one `DeclineEntry` into the category bucket list, preserving first-seen order. -/
def insertCategoryBucket (e : DeclineEntry) : List CategoryBucket → List CategoryBucket
  | [] => [{ category := e.category, count := 1, decls := [e.decl] }]
  | b :: bs =>
      if b.category == e.category then
        { b with count := b.count + 1, decls := b.decls ++ [e.decl] } :: bs
      else
        b :: insertCategoryBucket e bs

/-- Group decline entries into `CategoryBucket`s. -/
def groupByCategory : List DeclineEntry → List CategoryBucket
  | [] => []
  | e :: es => insertCategoryBucket e (groupByCategory es)

/-- Insert one `DeclineEntry` into the code bucket list, preserving first-seen order. -/
def insertCodeBucket (e : DeclineEntry) : List CodeBucket → List CodeBucket
  | [] => [{ category := e.category, stage := e.stage, code := e.code, count := 1, decls := [e.decl] }]
  | b :: bs =>
      if b.category == e.category && b.stage == e.stage && b.code == e.code then
        { b with count := b.count + 1, decls := b.decls ++ [e.decl] } :: bs
      else
        b :: insertCodeBucket e bs

/-- Group decline entries into `CodeBucket`s. -/
def groupByCode : List DeclineEntry → List CodeBucket
  | [] => []
  | e :: es => insertCodeBucket e (groupByCode es)

/-- Sum of counts across a list of `CategoryBucket`s. -/
def sumCategoryCounts : List CategoryBucket → Nat
  | [] => 0
  | b :: bs => b.count + sumCategoryCounts bs

/-- Sum of counts across a list of `CodeBucket`s. -/
def sumCodeCounts : List CodeBucket → Nat
  | [] => 0
  | b :: bs => b.count + sumCodeCounts bs

/-- Complete decline census report over a batch of declarations. -/
structure DeclineCensus where
  totalDecls : Nat
  compiledCount : Nat
  declinedCount : Nat
  entries : List DeclineEntry
  byCategory : List CategoryBucket
  byCode : List CodeBucket
  deriving BEq, DecidableEq, Repr, Inhabited

namespace DeclineCensus

/-- Construct a `DeclineCensus` from counts and decline entries. -/
def build (totalDecls : Nat) (compiledCount : Nat) (entries : List DeclineEntry) : DeclineCensus :=
  { totalDecls
    compiledCount
    declinedCount := entries.length
    entries
    byCategory := groupByCategory entries
    byCode := groupByCode entries }

/-- Count compiled declarations in a `List DeclOutcome`. -/
def countCompiled : List DeclOutcome → Nat
  | [] => 0
  | .compiled _ :: rest => countCompiled rest + 1
  | .declined _ :: rest => countCompiled rest

/-- Extract declined entries from a `List DeclOutcome`. -/
def extractDeclined : List DeclOutcome → List DeclineEntry
  | [] => []
  | .compiled _ :: rest => extractDeclined rest
  | .declined e :: rest => e :: extractDeclined rest

/-- Build a `DeclineCensus` directly from per-declaration outcomes. -/
def ofOutcomes (outcomes : List DeclOutcome) : DeclineCensus :=
  build outcomes.length (countCompiled outcomes) (extractDeclined outcomes)

/-- Whether zero declarations were declined. -/
def isZeroDecline (c : DeclineCensus) : Bool :=
  c.declinedCount == 0

/-- Number of declines in a given `DeclineCategory`. -/
def countOfCategory (c : DeclineCensus) (cat : DeclineCategory) : Nat :=
  match c.byCategory.find? (fun b => b.category == cat) with
  | some b => b.count
  | none => 0

/-- Number of declines with a specific `(stage, code)` pair. -/
def countOfCode (c : DeclineCensus) (stage : Stage) (code : String) : Nat :=
  match c.byCode.find? (fun b => b.stage == stage && b.code == code) with
  | some b => b.count
  | none => 0

/-- Number of declines occurring at a given `Recheck.Stage`. -/
def countOfStage (c : DeclineCensus) (stage : Stage) : Nat :=
  c.entries.foldl (fun acc e => if e.stage == stage then acc + 1 else acc) 0

end DeclineCensus

/-! ## Census Diffing (Tracking Progress Toward Zero Declines) -/

/-- Per-category before/after decline count delta. -/
structure CategoryDelta where
  category : DeclineCategory
  beforeCount : Nat
  afterCount : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structured comparison between two `DeclineCensus` snapshots. -/
structure CensusDiff where
  beforeTotal : Nat
  afterTotal : Nat
  beforeDeclined : Nat
  afterDeclined : Nat
  resolved : List DeclineEntry
  introduced : List DeclineEntry
  unchangedCount : Nat
  categoryDeltas : List CategoryDelta
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Helper predicate: does `decl` appear among `entries`? -/
def hasDecl (entries : List DeclineEntry) (decl : String) : Bool :=
  entries.any (fun e => e.decl == decl)

/-- Compare two `DeclineCensus` snapshots (`before` → `after`). -/
def DeclineCensus.diff (before after : DeclineCensus) : CensusDiff :=
  let resolved := before.entries.filter (fun e => !hasDecl after.entries e.decl)
  let unchanged := before.entries.filter (fun e => hasDecl after.entries e.decl)
  let introduced := after.entries.filter (fun e => !hasDecl before.entries e.decl)
  let deltas :=
    DeclineCategory.all.filterMap fun cat =>
      let bc := before.countOfCategory cat
      let ac := after.countOfCategory cat
      if bc == 0 && ac == 0 then none
      else some { category := cat, beforeCount := bc, afterCount := ac }
  { beforeTotal := before.totalDecls
    afterTotal := after.totalDecls
    beforeDeclined := before.declinedCount
    afterDeclined := after.declinedCount
    resolved
    introduced
    unchangedCount := unchanged.length
    categoryDeltas := deltas }

namespace CensusDiff

/-- Strictly fewer declines than before with zero newly introduced declines. -/
def isStrictImprovement (d : CensusDiff) : Bool :=
  d.afterDeclined < d.beforeDeclined && d.introduced.isEmpty

/-- Whether the `after` snapshot achieved zero declines. -/
def reachedZero (d : CensusDiff) : Bool :=
  d.afterDeclined == 0

end CensusDiff

/-! ## Proved Accounting Invariants -/

theorem sumCategoryCounts_insert (e : DeclineEntry) (bs : List CategoryBucket) :
    sumCategoryCounts (insertCategoryBucket e bs) = sumCategoryCounts bs + 1 := by
  induction bs with
  | nil =>
      simp [insertCategoryBucket, sumCategoryCounts]
  | cons b rest ih =>
      simp only [insertCategoryBucket, sumCategoryCounts]
      cases h : (b.category == e.category) with
      | true =>
          simp only [↓reduceIte, sumCategoryCounts]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sumCategoryCounts, ih]
          omega

theorem sumCategoryCounts_groupByCategory (es : List DeclineEntry) :
    sumCategoryCounts (groupByCategory es) = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp [groupByCategory, sumCategoryCounts_insert, ih]

theorem sumCodeCounts_insert (e : DeclineEntry) (bs : List CodeBucket) :
    sumCodeCounts (insertCodeBucket e bs) = sumCodeCounts bs + 1 := by
  induction bs with
  | nil =>
      simp [insertCodeBucket, sumCodeCounts]
  | cons b rest ih =>
      simp only [insertCodeBucket, sumCodeCounts]
      cases h : (b.category == e.category && b.stage == e.stage && b.code == e.code) with
      | true =>
          simp only [↓reduceIte, sumCodeCounts]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sumCodeCounts, ih]
          omega

theorem sumCodeCounts_groupByCode (es : List DeclineEntry) :
    sumCodeCounts (groupByCode es) = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp [groupByCode, sumCodeCounts_insert, ih]

/-- Category bucket counts always sum to `declinedCount`. -/
theorem build_sum_byCategory (totalDecls compiledCount : Nat) (entries : List DeclineEntry) :
    sumCategoryCounts (DeclineCensus.build totalDecls compiledCount entries).byCategory =
      (DeclineCensus.build totalDecls compiledCount entries).declinedCount :=
  sumCategoryCounts_groupByCategory entries

/-- Code bucket counts always sum to `declinedCount`. -/
theorem build_sum_byCode (totalDecls compiledCount : Nat) (entries : List DeclineEntry) :
    sumCodeCounts (DeclineCensus.build totalDecls compiledCount entries).byCode =
      (DeclineCensus.build totalDecls compiledCount entries).declinedCount :=
  sumCodeCounts_groupByCode entries

/-- Every declaration in `outcomes` is accounted for as either compiled or declined. -/
theorem countCompiled_add_extractDeclined (outcomes : List DeclOutcome) :
    DeclineCensus.countCompiled outcomes + (DeclineCensus.extractDeclined outcomes).length =
      outcomes.length := by
  induction outcomes with
  | nil => rfl
  | cons o rest ih =>
      cases o with
      | compiled _ =>
          simp only [DeclineCensus.countCompiled, DeclineCensus.extractDeclined, List.length]
          omega
      | declined _ =>
          simp only [DeclineCensus.countCompiled, DeclineCensus.extractDeclined, List.length]
          omega

/-- Top-level accounting theorem: `compiledCount + declinedCount = totalDecls`. -/
theorem ofOutcomes_accounting (outcomes : List DeclOutcome) :
    (DeclineCensus.ofOutcomes outcomes).compiledCount +
      (DeclineCensus.ofOutcomes outcomes).declinedCount =
        (DeclineCensus.ofOutcomes outcomes).totalDecls :=
  countCompiled_add_extractDeclined outcomes

/-- `isZeroDecline` holds iff the decline entry list is empty. -/
theorem build_zeroDecline_iff (totalDecls compiledCount : Nat) (entries : List DeclineEntry) :
    (DeclineCensus.build totalDecls compiledCount entries).isZeroDecline = true ↔ entries = [] := by
  cases entries with
  | nil =>
      simp [DeclineCensus.build, DeclineCensus.isZeroDecline]
  | cons e rest =>
      simp [DeclineCensus.build, DeclineCensus.isZeroDecline]

/-- Partition accounting for `filter`: `filter (!p)` + `filter p` equals `xs.length`. -/
private theorem filter_not_add_filter_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter (fun x => !p x)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases h : p x with
      | true =>
          simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length]
          omega
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length]
          omega

/-- Diff accounting invariant: every prior decline is either resolved or unchanged. -/
theorem diff_before_accounting (before after : DeclineCensus) :
    (DeclineCensus.diff before after).resolved.length +
      (DeclineCensus.diff before after).unchangedCount =
        before.entries.length :=
  filter_not_add_filter_length (fun e : DeclineEntry => hasDecl after.entries e.decl) before.entries

/-! ## JSON & Markdown Rendering -/

private def jsonStrList (xs : List String) : Lean.Json :=
  Lean.Json.arr (xs.map Lean.Json.str).toArray

/-- Serialize a `DeclineEntry` to `Lean.Json`. -/
def DeclineEntry.toJson (e : DeclineEntry) : Lean.Json :=
  Lean.Json.mkObj [
    ("decl", Lean.Json.str e.decl),
    ("stage", Lean.Json.str e.stage.name),
    ("category", Lean.Json.str e.category.name),
    ("code", Lean.Json.str e.code),
    ("message", Lean.Json.str e.message)
  ]

/-- Serialize a `CategoryBucket` to `Lean.Json`. -/
def CategoryBucket.toJson (b : CategoryBucket) : Lean.Json :=
  Lean.Json.mkObj [
    ("category", Lean.Json.str b.category.name),
    ("count", Lean.Json.num b.count),
    ("decls", jsonStrList b.decls)
  ]

/-- Serialize a `CodeBucket` to `Lean.Json`. -/
def CodeBucket.toJson (b : CodeBucket) : Lean.Json :=
  Lean.Json.mkObj [
    ("category", Lean.Json.str b.category.name),
    ("stage", Lean.Json.str b.stage.name),
    ("code", Lean.Json.str b.code),
    ("count", Lean.Json.num b.count),
    ("decls", jsonStrList b.decls)
  ]

/-- Serialize a `DeclineCensus` to `Lean.Json` (`ixcc/decline-census/1`). -/
def DeclineCensus.toJson (c : DeclineCensus) : Lean.Json :=
  Lean.Json.mkObj [
    ("format", Lean.Json.str "ixcc/decline-census/1"),
    ("totalDecls", Lean.Json.num c.totalDecls),
    ("compiledCount", Lean.Json.num c.compiledCount),
    ("declinedCount", Lean.Json.num c.declinedCount),
    ("zeroDecline", Lean.Json.bool c.isZeroDecline),
    ("byCategory", Lean.Json.arr (c.byCategory.map CategoryBucket.toJson).toArray),
    ("byCode", Lean.Json.arr (c.byCode.map CodeBucket.toJson).toArray),
    ("entries", Lean.Json.arr (c.entries.map DeclineEntry.toJson).toArray)
  ]

/-- Render a `DeclineCensus` as pretty-printed JSON. -/
def DeclineCensus.renderJson (c : DeclineCensus) : String :=
  c.toJson.pretty

/-- Serialize a `CategoryDelta` to `Lean.Json`. -/
def CategoryDelta.toJson (d : CategoryDelta) : Lean.Json :=
  Lean.Json.mkObj [
    ("category", Lean.Json.str d.category.name),
    ("before", Lean.Json.num d.beforeCount),
    ("after", Lean.Json.num d.afterCount)
  ]

/-- Serialize a `CensusDiff` to `Lean.Json` (`ixcc/decline-census-diff/1`). -/
def CensusDiff.toJson (d : CensusDiff) : Lean.Json :=
  Lean.Json.mkObj [
    ("format", Lean.Json.str "ixcc/decline-census-diff/1"),
    ("beforeTotal", Lean.Json.num d.beforeTotal),
    ("afterTotal", Lean.Json.num d.afterTotal),
    ("beforeDeclined", Lean.Json.num d.beforeDeclined),
    ("afterDeclined", Lean.Json.num d.afterDeclined),
    ("resolvedCount", Lean.Json.num d.resolved.length),
    ("introducedCount", Lean.Json.num d.introduced.length),
    ("unchangedCount", Lean.Json.num d.unchangedCount),
    ("strictImprovement", Lean.Json.bool d.isStrictImprovement),
    ("reachedZero", Lean.Json.bool d.reachedZero),
    ("categoryDeltas", Lean.Json.arr (d.categoryDeltas.map CategoryDelta.toJson).toArray),
    ("resolved", Lean.Json.arr (d.resolved.map DeclineEntry.toJson).toArray),
    ("introduced", Lean.Json.arr (d.introduced.map DeclineEntry.toJson).toArray)
  ]

/-- Render a `CensusDiff` as pretty-printed JSON. -/
def CensusDiff.renderJson (d : CensusDiff) : String :=
  d.toJson.pretty

private def formatSampleDecls (decls : List String) (limit : Nat := 5) : String :=
  let shown := decls.take limit
  let suffix := if decls.length > limit then s!", … (+{decls.length - limit} more)" else ""
  ", ".intercalate shown ++ suffix

/-- Render a `DeclineCensus` as a structured Markdown summary report. -/
def DeclineCensus.toMarkdown (c : DeclineCensus) : String :=
  let header :=
    [ "# IxCC Decline Census"
    , ""
    , s!"- Total declarations: {c.totalDecls}"
    , s!"- Compiled: {c.compiledCount}"
    , s!"- Declined: {c.declinedCount}"
    , s!"- Status: {if c.isZeroDecline then "ZERO DECLINES" else "DECLINES PRESENT"}"
    ]
  let catSection :=
    if c.byCategory.isEmpty then []
    else
      [ ""
      , "## By Category"
      , ""
      , "| Category | Count | Sample Declarations |"
      , "| --- | ---: | --- |"
      ] ++ c.byCategory.map fun b =>
        s!"| `{b.category.name}` | {b.count} | {formatSampleDecls b.decls} |"
  let codeSection :=
    if c.byCode.isEmpty then []
    else
      [ ""
      , "## By Stage & Code"
      , ""
      , "| Category | Stage | Code | Count | Sample Declarations |"
      , "| --- | --- | --- | ---: | --- |"
      ] ++ c.byCode.map fun b =>
        s!"| `{b.category.name}` | `{b.stage.name}` | `{b.code}` | {b.count} | {formatSampleDecls b.decls} |"
  "\n".intercalate (header ++ catSection ++ codeSection)

/-- Render a `CensusDiff` as a structured Markdown progress report. -/
def CensusDiff.toMarkdown (d : CensusDiff) : String :=
  let header :=
    [ "# IxCC Decline Census Diff"
    , ""
    , s!"- Declined: {d.beforeDeclined} → {d.afterDeclined}"
    , s!"- Resolved: {d.resolved.length}"
    , s!"- Introduced: {d.introduced.length}"
    , s!"- Unchanged: {d.unchangedCount}"
    , s!"- Reached zero declines: {d.reachedZero}"
    ]
  let deltaSection :=
    if d.categoryDeltas.isEmpty then []
    else
      [ ""
      , "## Category Deltas"
      , ""
      , "| Category | Before | After |"
      , "| --- | ---: | ---: |"
      ] ++ d.categoryDeltas.map fun cd =>
        s!"| `{cd.category.name}` | {cd.beforeCount} | {cd.afterCount} |"
  "\n".intercalate (header ++ deltaSection)

end IxCC.Tool.DeclineCensus
