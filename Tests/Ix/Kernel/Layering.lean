import Std.Data.HashMap
import Std.Data.HashSet
import Tests.Ix.Kernel.KernelLayout

/-! # The kernel's import-layering fence (`kernel-layering`)

Derived from con-leche's `tests/layering.sh` (Apache-2.0), modified; see
`IxCK/Kernel/NOTICE`. Upstream's is a Python program in a shell wrapper.

It covers the checker and the theory under `IxCK/Kernel/`, each file
classified by its path (`Tests.Ix.Kernel.KernelLayout`, whose table
`topLevel` must classify every file under `IxCK/Kernel/`), and rejects these
import edges:

  1. CHECKER→THEORY: no module of the checker (`KernelLayout.Part.checker`:
     the flattened implementation, `Cached/*`, `Frontend/*`) imports
     `Ix.Kernel.{Verify,SetTheory,Model,SetModel,Semantics,Term}.*`.
  2. BASE→MODEL: no base module (everything outside the model lane
     `IxCK/Kernel/Model{,/*}` and the capstone assembly `MainTheorem`,
     `Verify/Cached{,/*}`) imports the model lane.
  3. THE RULES FENCE: `IxCK/Kernel/Rules/*` and `IxCK/Kernel/Model/Rules/*`
     (except `Model.Rules.Recompose`) do not directly import
     `Ix.Kernel.{Core,TypeChecker,CoreIO,DeclCheck,Checker*}` or `Cached*`.
  4. THE RULES CLOSURE: the elaboration closure of those modules (direct
     imports, then `public import`s) reaches exactly the five recorded
     doors (`rulesClosureDoors`). A new door is a regression; a door no
     longer reached is progress to record by deleting it there. Both fail.
  5. THE BOUNDARY: a covered module imports only covered modules, `Init`,
     `Std` and `Lean` (the last at elaboration time; the Lean import audit
     checks that part), the two pure contract-data modules of Ixon
     that `BinderMeta` carries (`contractData`), and the pure address type
     an Ixon-mode input key carries (`addressData`). Ix's boundary (`Ixon`,
     `Audit`, `Ingress`, `Egress`, `Ref`, `Search`) imports the kernel,
     never the other way round.
  6. THE ANSWERS FENCE: `IxCK.Kernel.Tier.Answer`, the typing tier's
     answer view (δ and ι on tier constants), is imported by no module
     under `IxCK/Kernel/` (its boundary part included), `Ix/Cert/`,
     `Ix/CompileCert/` or `IxCK/Resource/`, and by no `Ix.LeanIngress` module,
     with one exception, `Ix.Typing` (`answersAllowed`): the artifact typing's
     uncertified part checks unsafe and assumption-axiom records
     transparently, as Lean does; its certified part never reads the view. A self-test
     plants an import from a certified module and from a mode-checker module
     beside the exception, and requires the scan to find both.
  7. THE MODE FENCE: the resource-mode library (`IxCK.Resource`, uncertified
     checker included) and its host entry (`Ix.ModeCheck`) are in no import
     closure of a trusted root (`trustedRoots`: the kernel, the consistency
     statement, `ix verify`).

Every import kind is an edge: `public`, `private`, `meta`, `import all`.
Lake gives no import barrier between `lean_lib`s of one package, so this
fence, not the library split, is the fence. The scan strips Lean comments and
string literals with a comment/string-aware lexer (`--` line comments, nested
`/- … -/` block comments, `"…"` strings with backslash escapes, and single-char
literals) before matching every line that begins, after blanks, with
`public`/`private`/`meta` keywords and `import` (with `all`) (Python `re`'s
grammar, with its Unicode whitespace). Changes from upstream: the checked files and their
classes come from the repository's own layout; upstream's dead base→model
clause (it compared with a lane that never occurs) is repaired, with the
capstone assembly classified by path as upstream's comment states; the
boundary clause is added; an empty `IxCK/Kernel/` passes vacuously, and the
rules-closure clause waits until a rules module exists.

Usage: `lake exe kernel-layering [--list]`, from the repository root
(`--list` prints the base→model edges, every rules module's elaboration
closure with its doors marked `!`, and one witnessing chain per door).
Exit code 0 on success, 1 on a finding.
-/

namespace Tests.Ix.Kernel.Layering

open Tests.Ix.Kernel.KernelLayout

/-! ## The scan -/

/-- Strip Lean comments (line comments and nested block comments), string literals
(with backslash escapes), and single-character literals, matching Lean's lexical nesting
so a line comment containing a block-comment opener cannot hide a following `import`, and
a block-comment opener inside a string literal cannot open a comment. Block comments,
string literals, and character literals each collapse to a single space; line comments stop
before `\n` (keeping `\n`). -/
def stripCommentsAndStrings (src : Array Char) : Array Char := Id.run do
  let n := src.size
  let at2 (i : Nat) (a b : Char) : Bool := i + 1 < n && src[i]! == a && src[i + 1]! == b
  let isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  let mut prevIdent := false
  while i < n do
    let c := src[i]!
    if at2 i '-' '-' then
      -- Line comment: consume until `\n` (leaving `\n` for the next iteration).
      i := i + 2
      while i < n && src[i]! != '\n' do i := i + 1
      prevIdent := false
    else if at2 i '/' '-' then
      -- Nested block comment: track `/-` / `-/` depth, ignoring `--` and `"` inside.
      let mut depth := 1
      i := i + 2
      while i < n && depth > 0 do
        if at2 i '/' '-' then
          depth := depth + 1; i := i + 2
        else if at2 i '-' '/' then
          depth := depth - 1; i := i + 2
        else
          i := i + 1
      out := out.push ' '
      prevIdent := false
    else if c == '"' then
      -- String literal: consume through unescaped closing `"`.
      i := i + 1
      while i < n do
        let ch := src[i]!
        if ch == '\\' then
          i := if i + 1 < n then i + 2 else i + 1
        else if ch == '"' then
          i := i + 1
          break
        else
          i := i + 1
      out := out.push ' '
      prevIdent := false
    else if c == '\'' && !prevIdent && i + 1 < n then
      -- Single-character literal (so `'"'` cannot open a string literal).
      if src[i + 1]! == '\\' && i + 3 < n && src[i + 3]! == '\'' then
        i := i + 4
        out := out.push ' '
        prevIdent := false
      else if src[i + 1]! != '\'' && i + 2 < n && src[i + 2]! == '\'' then
        i := i + 3
        out := out.push ' '
        prevIdent := false
      else
        out := out.push c
        i := i + 1
        prevIdent := true
    else
      out := out.push c
      i := i + 1
      prevIdent := isIdentChar c
  return out

def isModChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- The imports Python's `re.findall` finds with
`^\s*(?:K\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)` under `re.M`, where `K`
ranges over `keywords` and, with `atLeastOne`, the `(?:…)*` is a `+`. The
keywords and `import` share no prefix, so the regex never backtracks into
them and a deterministic scan is exact. -/
def findImports (src : Array Char) (keywords : List String) (atLeastOne : Bool) : Array String :=
  Id.run do
    let n := src.size
    let lit (i : Nat) (w : String) : Bool := Id.run do
      let cs := w.toList
      if i + cs.length > n then return false
      let mut k := i
      for c in cs do
        if src[k]! != c then return false
        k := k + 1
      return true
    let spaces (i : Nat) : Nat := Id.run do
      let mut j := i
      while j < n && isPySpace src[j]! do j := j + 1
      return j
    -- `w\s+` at `i`: the index after the blanks
    let word (i : Nat) (w : String) : Option Nat :=
      if lit i w then
        let j := spaces (i + w.length)
        if j > i + w.length then some j else none
      else none
    let ident (i : Nat) : Nat := Id.run do
      let mut j := i
      while j < n && isModChar src[j]! do j := j + 1
      return j
    -- one match attempt at `p`; returns `(endPos, matchedName?)`, where `some (e, some name)`
    -- is a matching import and `some (e, none)` is a skipped `module` or non-matching
    -- import statement on the same line (so `import A public import B` or `module import A`
    -- still reaches subsequent imports on the same line).
    let attempt (p : Nat) : Option (Nat × Option String) := Id.run do
      let mut i := spaces p
      if let some j := word i "module" then
        return some (j, none)
      let allModifiers := ["public", "private", "meta"]
      let mut count := 0
      let mut badMod := false
      let mut more := true
      while more do
        match allModifiers.findSome? (fun kw => (word i kw).map (kw, ·)) with
        | some (kw, j) =>
          i := j
          if keywords.contains kw then count := count + 1 else badMod := true
        | none => more := false
      let some k := word i "import" | return none
      let some (e, name) := (
        if let some j := word k "all" then
          let e := ident j
          if e > j then some (e, String.ofList (src.extract j e).toList)
          else
            let e' := ident k
            if e' > k then some (e', String.ofList (src.extract k e').toList) else none
        else
          let e := ident k
          if e > k then some (e, String.ofList (src.extract k e).toList) else none)
        | return none
      if badMod || (atLeastOne && count == 0) then
        return some (e, none)
      return some (e, some name)
    -- Scan from position 0 and every position after a newline, resuming immediately
    -- at the end of each matched `module` / `import` statement so multiple imports
    -- on a single line (`import A import B`, `module public import A import B`) are
    -- all captured, while comments (`-- import B`) and non-import lines skip to `\n`.
    let mut found := #[]
    let mut p := 0
    let mut more := true
    while more do
      match attempt p with
      | some (e, name?) =>
        if let some name := name? then
          found := found.push name
        if e > p then
          p := e
          continue
      | none => pure ()
      let mut j := p
      while j < n && src[j]! != '\n' do j := j + 1
      if j < n then p := j + 1 else more := false
    return found

/-! ## The classification -/

def theoryPrefixes : List String :=
  ["IxCK.Kernel.Verify.", "IxCK.Kernel.SetTheory.", "IxCK.Kernel.Model.", "IxCK.Kernel.SetModel.",
   "IxCK.Kernel.Semantics.", "IxCK.Kernel.Term."]

/-- The lanes, by path: the model lane, the capstone assembly, and the base
(the rest). -/
def lane (path : String) : String :=
  if isCapstone path then "caps" else if isModelLane path then "model" else "base"

/-- The kernel imports only itself and the toolchain. -/
def boundary : List String := ["Init", "Std", "Lean"]

/-- The Ixon binder contracts that `BinderMeta` carries: pure data types
whose modules import only each other. The codec may not import the kernel
(`IxCK/Ixon/Audit.lean`), so the types cannot move into the kernel, and
the kernel may import these two modules of Ixon and no other. -/
def contractData : List String := ["IxCK.Ixon.Types.Modes", "IxCK.Ixon.Types.Contract"]

/-- The address type an input key carries in the Ixon modes (`Mode.Id .anon =
Address`): the pure key type, its equality, order, hash and
hexadecimal spelling, in a module that imports nothing. The hashers that
make addresses live outside it (`Ix.Address`), and the kernel may import
this module of the address library and no other. -/
def addressData : List String := ["IxCK.Address.Core"]

def rulesExempt : List String := ["IxCK.Kernel.Model.Rules.Recompose"]

/-- The pure implementation the rules tier may not import. -/
def implMod (b : String) : Bool :=
  ["IxCK.Kernel.Core", "IxCK.Kernel.TypeChecker", "IxCK.Kernel.CoreIO", "IxCK.Kernel.DeclCheck",
   "IxCK.Kernel.Cached", "IxCK.Kernel.Circuit", "IxCK.Kernel.Native"].contains b ||
  b.startsWith "IxCK.Kernel.Checker" || b.startsWith "IxCK.Kernel.Cached."

/-- The implementation modules the rules tier's elaboration closure reaches
today. A new door is a regression; a door no longer reached is progress:
delete it here and say so in the evidence note. -/
def rulesClosureDoors : List String :=
  ["IxCK.Kernel.Core", "IxCK.Kernel.TypeChecker", "IxCK.Kernel.CoreIO", "IxCK.Kernel.Checker",
   "IxCK.Kernel.CheckerBase"]

/-- An insertion-ordered map, for the closure's first-entry parents (the
witnessing chains are those Python's dict order gives). -/
structure Parents where
  keys : Array String := #[]
  parent : Std.HashMap String String := {}

def Parents.insert (p : Parents) (k v : String) : Parents :=
  { keys := p.keys.push k, parent := p.parent.insert k v }

/-- The elaboration environment of `m`, and for each member the edge it
entered through (first hop: any non-meta import; later hops: public
imports only). -/
def closureWithParents (dir pub : Std.HashMap String (Array String)) (m : String) : Parents :=
  Id.run do
    let mut par : Parents := {}
    let mut todo : Array String := #[]
    for x in dir.getD m #[] do
      unless par.parent.contains x do
        par := par.insert x m
        todo := todo.push x
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      for y in pub.getD x #[] do
        unless par.parent.contains y do
          par := par.insert y x
          todo := todo.push y
    return par

def chainTo (par : Parents) (m t : String) : String := Id.run do
  let mut ch := #[t]
  let mut cur := t
  -- each step follows a parent edge towards `m`; the closure has finitely many
  for _ in [0:par.keys.size + 1] do
    if cur == m then break
    cur := par.parent.getD cur m
    ch := ch.push cur
  return " <- ".intercalate ch.toList

/-! ## The answers fence

`IxCK.Kernel.Tier.Answer` builds the typing tier's **answer view**, where tier
definitions unfold and a tier block's recursors fire: what a question
about an unsafe block needs, and what no check may see. It is a leaf of the
kernel and of every checking and certified path: no module under
`IxCK/Kernel/`, `Ix/Cert/`, `Ix/CompileCert/` or `IxCK/Resource/`, and no
`Ix.LeanIngress` module, imports it (by any import kind), except the one
module `answersAllowed` names. Its consumers are that one module and the
tests. -/

/-- The fenced module. -/
def answersModule : String := "IxCK.Kernel.Tier.Answer"

/-- The directories and files whose modules may not import it. -/
def answersFenced : List String :=
  ["IxCK/Kernel", "Ix/Cert", "Ix/CompileCert", "Ix/LeanIngress", "IxCK/Resource"]

/-- **The one exception**:
`Ix.Typing`, the typing of a compiled artifact, whose uncertified part (unsafe
inductives, assumption axioms and the records that depend on them) is
checked transparently, with δ on tier definitions and ι on unsafe
recursors, as Lean checks it. Its certified part
(`Ix.Kernel.Admission.checkBytesTiered`) never reads the view, and no mode
checker module may import it. -/
def answersAllowed : List String := ["Ix.Typing"]

/-- Whether a module may not import the answers module. -/
def answersBarred (m : String) : Bool :=
  m != answersModule && !answersAllowed.contains m &&
    (m.startsWith "IxCK.Kernel." || m.startsWith "Ix.Cert." || m.startsWith "Ix.CompileCert." ||
      m == "Ix.LeanIngress" || m.startsWith "Ix.LeanIngress." ||
      m == "IxCK.Resource" || m.startsWith "IxCK.Resource.")

/-- **The answers fence's findings**: each barred module that imports the
answers module, with it. -/
def answersFence (imports : Array (String × Array String)) : Array (String × String) :=
  imports.foldl (init := #[]) fun acc (m, is) =>
    if answersBarred m && is.contains answersModule then acc.push (m, answersModule) else acc

/-- **The fence's self-test**: a planted import from a certified module and
one from a mode-checker module beside the exception are found; the allowed ones
(a test's, the exception's) are not; and single-line multi-imports (`import A import B`,
`module public import A public import B`, `import A public import B`, and
commented `-- import C`) are parsed accurately. -/
def answersFenceSelfTest : Bool :=
  let fenceOk :=
    answersFence #[("Ix.Cert.Planted", #["Init", answersModule]),
        ("Tests.Ix.Kernel.Planted", #[answersModule]), ("IxCK.Kernel.Tier.Check", #["IxCK.Kernel.Tier.Basic"]),
        ("Ix.Typing", #[answersModule]), ("IxCK.Resource.Check", #[answersModule])] ==
      #[("Ix.Cert.Planted", answersModule), ("IxCK.Resource.Check", answersModule)]
  let multiLine1 := findImports ("import Init.Core import IxCK.Kernel.Tier.Answer\n".toList.toArray)
    ["public", "private", "meta"] false
  let multiLine2 := findImports ("module public import Init.Core public import IxCK.Kernel.Core\n".toList.toArray)
    ["public"] true
  let multiLine3 := findImports ("import Init.Core public import IxCK.Kernel.Core\n".toList.toArray)
    ["public"] true
  let withComment := findImports (stripCommentsAndStrings "import Init.Core -- import IxCK.Kernel.Tier.Answer\n".toList.toArray)
    ["public", "private", "meta"] false
  let dashBlockBypass := findImports (stripCommentsAndStrings "-- /-\nimport Foo\n-- -/\n".toList.toArray)
    ["public", "private", "meta"] false
  let nestedBlock := findImports (stripCommentsAndStrings "/- outer /- inner -/ import Evil -/\nimport Real\n".toList.toArray)
    ["public", "private", "meta"] false
  let stringFakeOpen := findImports (stripCommentsAndStrings "def s := \"/-\"\nimport Real\n-- -/\n".toList.toArray)
    ["public", "private", "meta"] false
  let multilineStr := findImports (stripCommentsAndStrings "def s := \"line1\nimport Evil\nline2\"\nimport Real\n".toList.toArray)
    ["public", "private", "meta"] false
  let escapedQuoteStr := findImports (stripCommentsAndStrings "def s := \"\\\" /-\"\nimport Real\n".toList.toArray)
    ["public", "private", "meta"] false
  let blockWithDashes := findImports (stripCommentsAndStrings "/- -- -/\nimport Real\n".toList.toArray)
    ["public", "private", "meta"] false
  let lineWithQuote := findImports (stripCommentsAndStrings "-- unclosed \"\nimport Real\n".toList.toArray)
    ["public", "private", "meta"] false
  let charQuote := findImports (stripCommentsAndStrings "def c := '\"'\nimport Real\n".toList.toArray)
    ["public", "private", "meta"] false
  let inlineBlock := findImports (stripCommentsAndStrings "import A /- c -/ public import B\n".toList.toArray)
    ["public", "private", "meta"] false
  let inlineBlockPub := findImports (stripCommentsAndStrings "import A /- c -/ public import B\n".toList.toArray)
    ["public"] true
  fenceOk &&
    multiLine1 == #["Init.Core", "IxCK.Kernel.Tier.Answer"] &&
    multiLine2 == #["Init.Core", "IxCK.Kernel.Core"] &&
    multiLine3 == #["IxCK.Kernel.Core"] &&
    withComment == #["Init.Core"] &&
    dashBlockBypass == #["Foo"] &&
    nestedBlock == #["Real"] &&
    stringFakeOpen == #["Real"] &&
    multilineStr == #["Real"] &&
    escapedQuoteStr == #["Real"] &&
    blockWithDashes == #["Real"] &&
    lineWithQuote == #["Real"] &&
    charQuote == #["Real"] &&
    inlineBlock == #["A", "B"] &&
    inlineBlockPub == #["B"]

#guard answersFenceSelfTest

def pairLt (a b : String × String) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-! ## The mode fence

The resource-mode library (`IxCK.Resource`) and its host entry (`Ix.ModeCheck`)
are uncertified: no trusted root reaches them. -/

/-- The trusted roots: the kernel, the consistency statement, `ix verify`. -/
def trustedRoots : List String := ["IxCK.Kernel", "Ix.IxVM_A.Consistency.Statement", "Ix.Cli.VerifyCmd"]

/-- The mode library and its host entry. -/
def modeModule (m : String) : Bool :=
  m == "IxCK.Resource" || m.startsWith "IxCK.Resource." || m == "Ix.ModeCheck"

/-- The experimental, unproved library (`IxCK.Experimental`). -/
def experimentalModule (m : String) : Bool :=
  m == "IxCK.Experimental" || m.startsWith "IxCK.Experimental."

/-- A module's source in this repository: at its path from the root, or under
its package's directory; `none` for an external module. -/
def sourceOf (m : String) : IO (Option String) := do
  let rel := m.replace "." "/" ++ ".lean"
  if ← System.FilePath.pathExists rel then return some rel
  let under := (m.splitOn ".").headD "" ++ "/" ++ rel
  if ← System.FilePath.pathExists under then return some under
  return none

/-- The import closure of `roots` over this repository's sources, each module
with the module that first imported it (external modules are leaves). -/
def importClosure (roots : List String) : IO (Std.HashMap String String) := do
  let mut seen : Std.HashMap String String := {}
  let mut todo : List (String × String) := roots.map (·, "")
  for _ in [0:1 <<< 20] do
    match todo with
    | [] => break
    | (m, parent) :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m parent
      let some rel ← sourceOf m | continue
      let src := stripCommentsAndStrings (← readText rel).toList.toArray
      for i in findImports src ["public", "private", "meta"] false do
        unless seen.contains i do todo := (i, m) :: todo
  return seen

def run (args : List String) : IO UInt32 := do
  let (tree, unclassified) ← covered
  if ← reportUnclassified "LAYERING" unclassified then return 1
  if tree.isEmpty then
    IO.println "layering: no kernel modules under IxCK/Kernel/; nothing to check"
    return 0
  let modName (rel : String) : String :=
    (String.ofList (rel.toList.take (rel.length - 5))).replace "/" "."
  let mods : Array String := tree.map modName
  let modSet : Std.HashSet String := Std.HashSet.ofArray mods
  let mut path : Std.HashMap String String := {}
  let mut imports : Std.HashMap String (Array String) := {}
  let mut pub : Std.HashMap String (Array String) := {}
  let mut dir : Std.HashMap String (Array String) := {}
  for rel in tree do
    let name := modName rel
    let src := stripCommentsAndStrings (← readText rel).toList.toArray
    path := path.insert name rel
    imports := imports.insert name (findImports src ["public", "private", "meta"] false)
    pub := pub.insert name ((findImports src ["public"] true).filter modSet.contains)
    dir := dir.insert name ((findImports src ["public", "private"] false).filter modSet.contains)
  let pathOf (m : String) := path.getD m ""
  let laneOf (m : String) := lane (pathOf m)
  let edges (m : String) := (imports.getD m #[]).filter modSet.contains
  let pairs (keep : String → String → Bool) (targets : String → Array String) :
      Array (String × String) :=
    (mods.foldl (fun acc a => acc ++ ((targets a).filter (keep a)).map (a, ·)) #[]).qsort pairLt
  let basev := pairs (fun a b => laneOf a == "base" && laneOf b == "model") edges
  let implv := pairs (fun a b => part? (pathOf a) == some .checker && theoryPrefixes.any (fun d => b.startsWith d))
    edges
  let boundv := pairs (fun _ b => !modSet.contains b && !boundary.contains ((b.splitOn ".").headD "") &&
      !contractData.contains b && !addressData.contains b)
    (imports.getD · #[])
  let isRules (a : String) := isRulesTier (pathOf a) && !rulesExempt.contains a
  let rulesv := pairs (fun a b => isRules a && implMod b) edges
  let rulesMods := (mods.filter isRules).qsort (· < ·)
  let closures : Std.HashMap String Parents :=
    rulesMods.foldl (fun acc m => acc.insert m (closureWithParents dir pub m)) {}
  -- the first rules module (in order) to reach each door, with its chain
  let mut doorsSeen : Array (String × String × String) := #[]
  for m in rulesMods do
    let par := closures.getD m {}
    for t in par.keys do
      if implMod t && !doorsSeen.any (·.1 == t) then
        doorsSeen := doorsSeen.push (t, m, chainTo par m t)
  let doorsSorted := doorsSeen.qsort (fun a b => a.1 < b.1)
  let newDoors := (doorsSorted.filter (!rulesClosureDoors.contains ·.1))
  -- the closure clause waits for the rules tier: while the subtree is
  -- imported step by step there may be no rules module yet
  let goneDoors := if rulesMods.isEmpty then #[] else
    (rulesClosureDoors.toArray.filter (fun t => !doorsSeen.any (·.1 == t))).qsort (· < ·)
  if args.contains "--list" then
    for (a, b) in basev do IO.println s!"{a} -> {b}"
    for m in rulesMods do
      let par := closures.getD m {}
      let marks := " ".intercalate ((par.keys.qsort (· < ·)).toList.map fun x =>
        (if implMod x then "!" else "") ++ x)
      IO.println s!"closure {m} ({par.keys.size}): {marks}"
    for (t, _, ch) in doorsSorted do IO.println s!"door {t}: {ch}"
    return 0
  let mut fail := false
  let report (title : String) (items : Array (String × String)) (hint : String) : IO Bool := do
    if items.isEmpty then return false
    IO.println s!"LAYERING FAIL — {title} ({items.size}):"
    for (a, b) in items do IO.println s!"    {a} -> {b}"
    IO.println s!"    {hint}"
    return true
  fail := (← report "base module importing the model lane" basev
    "the checker and IxCK/Kernel/{Verify,SetTheory,Term,SetModel,Semantics}/* stand BELOW the lane; \
    nothing there may import IxCK/Kernel/Model/*.") || fail
  fail := (← report "implementation importing theory" implv
    "the checker (Tests/Ix/Kernel/KernelLayout.lean) must never import \
    IxCK/Kernel/{SetTheory,SetModel,Semantics,Model,Verify,Term}/*.") || fail
  fail := (← report "rules tier importing the pure implementation" rulesv
    "IxCK/Kernel/Rules/* and IxCK/Kernel/Model/Rules/* are stated over IxCK/Kernel/CoreDefs and may not \
    import IxCK/Kernel/{Core,TypeChecker,CoreIO,Checker*,DeclCheck} or Cached/*.") || fail
  fail := (← report "rules tier CLOSURE reaching an unlisted implementation module"
    (newDoors.map (fun (t, m, _) => (m, t)) ++ newDoors.map (fun (_, _, ch) => ("  via", ch)))
    "a new public re-export carries the impl into the rules tier's elaboration environment; \
    repoint it (see --list).") || fail
  fail := (← report "rules tier CLOSURE door no longer reached (record the progress)"
    (goneDoors.map ("rulesClosureDoors", ·))
    "delete the door from rulesClosureDoors in Tests/Ix/Kernel/Layering.lean and say so in the \
    evidence note.") || fail
  fail := (← report "kernel importing outside itself and the toolchain" boundv
    "the checker and the theory import only themselves, Init, Std and Lean; Ix's boundary \
    imports the kernel, never the reverse.") || fail
  -- the answers fence: its self-test first (a planted import is found), then
  -- the scan of every fenced module, the kernel's boundary part included
  unless answersFenceSelfTest do
    IO.println "LAYERING FAIL — the answers fence's self-test: a planted import was not found"
    fail := true
  let mut fenced : Array (String × Array String) := #[]
  for fdir in answersFenced do
    let under ← if ← System.FilePath.isDir fdir then leanFilesUnder fdir else pure #[]
    let files := if ← System.FilePath.pathExists (fdir ++ ".lean") then under.push (fdir ++ ".lean")
      else under
    for rel in files do
      let src := stripCommentsAndStrings (← readText rel).toList.toArray
      fenced := fenced.push (modName rel, findImports src ["public", "private", "meta"] false)
  let answersv := answersFence fenced
  fail := (← report "a checking or certified module importing the answer view" answersv
    s!"{answersModule} (δ and ι on tier constants) serves tier answers outside checking only; \
    no module under {", ".intercalate answersFenced} may import it, except \
    {", ".intercalate answersAllowed} (the typing of unsafe and assumption records).") || fail
  -- the mode and experimental fences: no trusted root reaches uncertified code
  let trusted ← importClosure trustedRoots
  let modev := (trusted.toArray.filter (modeModule ·.1)).qsort pairLt
  let expv := (trusted.toArray.filter (experimentalModule ·.1)).qsort pairLt
  fail := (← report "a trusted root reaching the uncertified mode checker" modev
    "IxCK.Resource and Ix.ModeCheck are uncertified: no module in the import closure of the kernel, \
    the consistency statement or ix verify may import them (each pair: the module, its importer).") || fail
  fail := (← report "a trusted root reaching the experimental library" expv
    "IxCK.Experimental is unproved and outside the certified kernel: no module in the import closure of \
    the kernel, the consistency statement or ix verify may import it (each pair: the module, its importer).") || fail
  if fail then return 1
  let count (l : String) := (mods.filter (laneOf · == l)).size
  let doors := if rulesMods.isEmpty then " (no rules module yet)" else " as listed"
  let checker := (mods.filter fun m => part? (pathOf m) == some .checker).size
  IO.println s!"layering: base {count "base"} / model {count "model"} / caps {count "caps"} modules \
    ({checker} of the checker); {basev.size} base->model edges, {implv.size} impl->theory, \
    {rulesv.size} rules->impl, {boundv.size} outside the boundary; rules closure: \
    {rulesMods.size} modules, {doorsSeen.size} doors{doors}; answers fence: {fenced.size} fenced modules, \
    {answersv.size} importing {answersModule} (self-test: a planted import found); mode fence: \
    {trusted.size} modules from the trusted roots, {modev.size} of the mode checker, \
    {expv.size} experimental"
  return 0

end Tests.Ix.Kernel.Layering

def main (args : List String) : IO UInt32 := Tests.Ix.Kernel.Layering.run args
