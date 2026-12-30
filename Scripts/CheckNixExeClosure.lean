import Std.Data.HashMap
import Std.Data.HashSet

/-! # The Nix packages import neither Mathlib nor CryptixProofs (`Scripts/CheckNixExeClosure.lean`)

The flake (`flake.nix`) builds the `Ix` library and the `ix` and `ixck` executables without
Mathlib: its `lakeDeps` gives `mathlib`, `«cryptix-proofs»` and the packages Mathlib brings
(`aesop`, `Qq`, `proofwidgets`, `LeanSearchClient`, `importGraph`) empty build phases. When a
module of one of those packages enters the import closure of a packaged target, Lake compiles it
inside the sandbox, and with it most of Mathlib: thousands of modules, far beyond `nix.yml`'s time
limit, with the real error (an unbuildable `«cryptix-proofs»` C path) only at the end.

This check walks the import closure of `Main` (`lean_exe ix`), `Ix.Cli.IxckMain`
(`lean_exe ixck`) and `Ix` (the library) and fails on any module whose top-level name belongs to a
stubbed package, printing the import chain that reaches it. It reads the tree the flake builds:

* inside the flake's derivations (`lakeBuildArgs.preBuild`), the tree is already patched by the
  flake's `postPatch` and the dependencies are in `.lake/packages`;
* elsewhere (CI), `--flake flake.nix` first applies, in memory, every
  `substituteInPlace FILE --replace-fail OLD NEW` of the flake, failing as Nix does when `OLD` does
  not occur.

A module that resolves to no file (other than Lean's own `Init`, `Std`, `Lean`, `Lake`) is an
error, so the walk cannot pass by losing track of the closure. A self-test with planted edges runs
on every invocation (and alone with `--self-test`).

Usage: `lean --run Scripts/CheckNixExeClosure.lean [--flake flake.nix] [--self-test]`
-/

set_option autoImplicit false

namespace CheckNixExeClosure

/-- The root modules of the targets the flake packages: `ix` (`lean_exe ix`, root `Main`), `ixck`
(`lean_exe ixck`) and the library `Ix` (`packages.default`). -/
def roots : Array String := #["Main", "Ix.Cli.IxckMain", "Ix"]

/-- Top-level module names of the packages whose build the flake stubs (`flake.nix`,
`lakeDeps.depOverride`). -/
def stubbedRoots : Array String :=
  #["Mathlib", "Plausible", "CryptixProofs", "Aesop", "Qq", "ProofWidgets", "LeanSearchClient", "ImportGraph"]

/-- Module roots that ship with the Lean toolchain. -/
def toolchainRoots : Array String := #["Init", "Std", "Lean", "Lake"]

/-- Nested workspace packages whose module `P.X` lives at `P/P/X.lean`. -/
def nestedPackages : Array String := #["Aiur", "IxVM_A", "MultiStark"]

/-- The first component of a module name. -/
def topName (m : String) : String := (m.splitOn ".").headD m

/-- Whether `m` belongs to a package the flake stubs. -/
def isStubbed (m : String) : Bool := stubbedRoots.contains (topName m)

/-- The imports of a Lean file's header (nested block comments, line comments, `module`,
`prelude`, `public`/`private`/`meta`, `import all`, `«...»` names). Stops at the first token that
is not part of the header. Same grammar as `Scripts/CheckTcbDisjointness.lean`. -/
def parseLeanImports (src : String) : Array String := Id.run do
  let bs := src.toUTF8
  let n := bs.size
  let isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
  let mut i := 0
  let mut imports : Array String := #[]
  let mut expectMod := false
  while i < n do
    let b := bs[i]!
    if isSpace b then
      i := i + 1
    else if b == 47 && i + 1 < n && bs[i + 1]! == 45 then
      let mut depth := 1
      i := i + 2
      while i < n && depth > 0 do
        if bs[i]! == 47 && i + 1 < n && bs[i + 1]! == 45 then
          depth := depth + 1; i := i + 2
        else if bs[i]! == 45 && i + 1 < n && bs[i + 1]! == 47 then
          depth := depth - 1; i := i + 2
        else
          i := i + 1
    else if b == 45 && i + 1 < n && bs[i + 1]! == 45 then
      i := i + 2
      while i < n && bs[i]! != 10 do i := i + 1
    else
      let start := i
      while i < n do
        let c := bs[i]!
        if isSpace c then break
        if c == 47 && i + 1 < n && bs[i + 1]! == 45 then break
        if c == 45 && i + 1 < n && bs[i + 1]! == 45 then break
        i := i + 1
      let tok := String.fromUTF8! (bs.extract start i)
      if expectMod then
        if tok == "all" then
          continue
        imports := imports.push ((tok.replace "«" "").replace "»" "")
        expectMod := false
      else if tok == "module" || tok == "prelude" || tok == "public" || tok == "private" ||
          tok == "meta" then
        continue
      else if tok == "import" then
        expectMod := true
      else
        break
  return imports

/-! ## The flake's source edits -/

/-- One `substituteInPlace FILE` command: the file and its `(old, new, mustMatch)` replacements
in order. -/
structure Substitution where
  file : String
  replacements : Array (String × String × Bool)

/-- The shell words of the command starting at `i` (up to the first newline that is not escaped
by a backslash), with the index after it. Supports single and double quotes and backslash
escapes. Fails on Nix antiquotation (`${`) or a Nix indented-string escape (`''`), which this
reader cannot evaluate. -/
def shellWords (cs : Array Char) (i0 : Nat) : Except String (Array String × Nat) := do
  let n := cs.size
  let mut i := i0
  let mut words : Array String := #[]
  let mut fuel := n + 1
  while fuel > 0 do
    fuel := fuel - 1
    -- Skip blanks and line continuations between words.
    while i < n && (cs[i]! == ' ' || cs[i]! == '\t' ||
        (cs[i]! == '\\' && i + 1 < n && cs[i + 1]! == '\n')) do
      i := if cs[i]! == '\\' then i + 2 else i + 1
    if i ≥ n || cs[i]! == '\n' then break
    let mut w : String := ""
    let mut inWord := true
    while inWord && i < n do
      let c := cs[i]!
      if c == ' ' || c == '\t' || c == '\n' then
        inWord := false
      else if c == '\\' && i + 1 < n && cs[i + 1]! == '\n' then
        inWord := false
      else if c == '$' && i + 1 < n && cs[i + 1]! == '{' then
        throw s!"cannot read Nix antiquotation in a substituteInPlace command (offset {i})"
      else if c == '\'' then
        if i + 1 < n && cs[i + 1]! == '\'' then
          throw s!"cannot read a Nix '' escape in a substituteInPlace command (offset {i})"
        i := i + 1
        while i < n && cs[i]! != '\'' do
          w := w.push cs[i]!
          i := i + 1
        if i ≥ n then throw "unterminated single quote in a substituteInPlace command"
        i := i + 1
      else if c == '"' then
        i := i + 1
        while i < n && cs[i]! != '"' do
          if cs[i]! == '$' then
            throw s!"cannot expand '$' in a substituteInPlace command (offset {i})"
          if cs[i]! == '\\' && i + 1 < n &&
              (cs[i + 1]! == '"' || cs[i + 1]! == '\\' || cs[i + 1]! == '$' || cs[i + 1]! == '`') then
            w := w.push cs[i + 1]!
            i := i + 2
          else
            w := w.push cs[i]!
            i := i + 1
        if i ≥ n then throw "unterminated double quote in a substituteInPlace command"
        i := i + 1
      else if c == '\\' && i + 1 < n then
        w := w.push cs[i + 1]!
        i := i + 2
      else
        w := w.push c
        i := i + 1
    words := words.push w
  return (words, i)

/-- Every `substituteInPlace` command of `text` (a `flake.nix`), skipping `#` comment lines. -/
def parseSubstitutions (text : String) : Except String (Array Substitution) := do
  let cs := text.toList.toArray
  let key := "substituteInPlace".toList.toArray
  let n := cs.size
  let mut out : Array Substitution := #[]
  let mut i := 0
  let mut lineIsComment := false
  let mut atLineStart := true
  while i < n do
    let c := cs[i]!
    if c == '\n' then
      lineIsComment := false; atLineStart := true; i := i + 1
    else if atLineStart && (c == ' ' || c == '\t') then
      i := i + 1
    else if atLineStart && c == '#' then
      lineIsComment := true; atLineStart := false; i := i + 1
    else
      atLineStart := false
      let boundary := i == 0 || cs[i - 1]! == ' ' || cs[i - 1]! == '\t' || cs[i - 1]! == '\n'
      if !lineIsComment && boundary && i + key.size ≤ n &&
          (List.range key.size).all (fun k => cs[i + k]! == key[k]!) then
        let (words, j) ← shellWords cs i
        match words.toList with
        | _ :: file :: rest =>
          let mut reps : Array (String × String × Bool) := #[]
          let mut ws := rest
          while !ws.isEmpty do
            match ws with
            | opt :: old :: new :: tl =>
              if opt == "--replace-fail" then reps := reps.push (old, new, true)
              else if opt == "--replace-warn" || opt == "--replace-quiet" || opt == "--replace" then
                reps := reps.push (old, new, false)
              else throw s!"substituteInPlace {file}: unsupported option '{opt}'"
              ws := tl
            | _ => throw s!"substituteInPlace {file}: incomplete replacement {ws}"
          out := out.push { file, replacements := reps }
        | _ => throw "substituteInPlace without a file"
        i := j
      else
        i := i + 1
  return out

/-! ## The walk -/

/-- How the walk reads the tree: repository-relative file contents, and the directories of the
dependencies (`.lake/packages/*`). -/
structure Tree where
  read : String → IO (Option String)
  packageDirs : Array String

/-- The repository-relative paths that may hold module `m`, in the order Lake's workspace would
find it: its nested package, the root package, any nested package, then the dependencies. -/
def candidates (tree : Tree) (m : String) : Array String :=
  let rel := "/".intercalate (m.splitOn ".") ++ ".lean"
  let top := topName m
  let own := if nestedPackages.contains top then #[top ++ "/" ++ rel] else #[]
  own ++ #[rel] ++ nestedPackages.map (· ++ "/" ++ rel) ++ tree.packageDirs.map (· ++ "/" ++ rel)

/-- The outcome of a walk: modules reached, and the import chains (root first) that end at a
stubbed-package module or at a module no file holds. -/
structure Outcome where
  reached : Nat
  stubbed : Array (Array String)
  unresolved : Array (Array String)

/-- Breadth-first walk of the import closure of `rootMods`, reading `edited` files from the map
and every other file from `tree`. -/
def walk (tree : Tree) (edited : Std.HashMap String String) (rootMods : Array String) :
    IO Outcome := do
  let mut parent : Std.HashMap String String := {}
  for r in rootMods do parent := parent.insert r ""
  let mut queue := rootMods
  let mut head := 0
  let mut stubbed : Array (Array String) := #[]
  let mut unresolved : Array (Array String) := #[]
  let chain (parent : Std.HashMap String String) (m : String) : Array String := Id.run do
    let mut c := #[m]
    let mut cur := m
    let mut fuel := parent.size + 1
    while fuel > 0 do
      fuel := fuel - 1
      let p := (parent.get? cur).getD ""
      if p.isEmpty then
        break
      c := c.push p
      cur := p
    return c.reverse
  while head < queue.size do
    let m := queue[head]!
    head := head + 1
    if isStubbed m then
      stubbed := stubbed.push (chain parent m)
      continue
    if toolchainRoots.contains (topName m) then continue
    let mut src? : Option String := none
    for p in candidates tree m do
      if src?.isNone then
        match edited.get? p with
        | some s => src? := some s
        | none => src? := ← tree.read p
    match src? with
    | none =>
      unresolved := unresolved.push (chain parent m)
    | some src =>
      for t in parseLeanImports src do
        unless parent.contains t do
          parent := parent.insert t m
          queue := queue.push t
  return { reached := parent.size, stubbed, unresolved }

/-- Apply `subs` to the files of `tree`, returning the edited texts by path. -/
def applySubstitutions (tree : Tree) (subs : Array Substitution) :
    IO (Except String (Std.HashMap String String)) := do
  let mut edited : Std.HashMap String String := {}
  for s in subs do
    let cur? ← match edited.get? s.file with
      | some t => pure (some t)
      | none => tree.read s.file
    let some cur := cur? | return .error s!"substituteInPlace: no file {s.file}"
    let mut text := cur
    for (old, new, mustMatch) in s.replacements do
      if (text.splitOn old).length < 2 then
        if mustMatch then
          return .error s!"substituteInPlace {s.file} --replace-fail: pattern not found: {old}"
      else
        text := text.replace old new
    edited := edited.insert s.file text
  return .ok edited

/-! ## Self-test -/

/-- An in-memory tree. -/
def memTree (files : List (String × String)) : Tree :=
  let m : Std.HashMap String String := files.foldl (fun acc (p, s) => acc.insert p s) {}
  { read := fun p => pure (m.get? p), packageDirs := #[".lake/packages/dep"] }

/-- Planted edges: a stubbed import two steps from `Main`, removed by a flake edit; a `module`
header with `public import all`; a dependency module; an unresolved module; a flake pattern that
does not match. -/
def selfTest : IO Bool := do
  let base : List (String × String) := [
    ("Main.lean", "import Ix.A\nimport Ix.Heavy -- dropped by the flake\n"),
    ("Ix.lean", "/- doc -/ import Ix.A\n"),
    ("Ix/Cli/IxckMain.lean", "import Ix.A\n"),
    ("Ix/A.lean", "module\n\npublic import Std.Data.HashMap\npublic import Dep.Core\n"),
    (".lake/packages/dep/Dep/Core.lean", "import Init\n"),
    ("Ix/Heavy.lean", "import Ix.A\npublic meta import all CryptixProofs.CertiFRI.Qrom\ndef x := 1\n")]
  let flake := "  postPatch = ''\n    substituteInPlace Main.lean \\\n" ++
    "      --replace-fail 'import Ix.Heavy' '-- omitted'\n  '';\n"
  let mut ok := true
  -- 1. Unpatched: the chain Main <- Ix.Heavy <- CryptixProofs.CertiFRI.Qrom.
  let o1 ← walk (memTree base) {} roots
  unless o1.stubbed.map (·.toList) == #[["Main", "Ix.Heavy", "CryptixProofs.CertiFRI.Qrom"]] &&
      o1.unresolved.isEmpty do
    IO.eprintln s!"self-test 1 failed: {o1.stubbed} / {o1.unresolved}"; ok := false
  -- 2. Patched by the flake's edit: clean.
  match parseSubstitutions flake with
  | .error e => IO.eprintln s!"self-test 2 failed to parse: {e}"; ok := false
  | .ok subs =>
    match ← applySubstitutions (memTree base) subs with
    | .error e => IO.eprintln s!"self-test 2 failed: {e}"; ok := false
    | .ok edited =>
      let o2 ← walk (memTree base) edited roots
      unless o2.stubbed.isEmpty && o2.unresolved.isEmpty && o2.reached == 7 do
        IO.eprintln s!"self-test 2 failed: {o2.reached} {o2.stubbed} {o2.unresolved}"; ok := false
  -- 3. A Mathlib import through a dependency, and an unresolved module.
  let o3 ← walk (memTree (base ++ [(".lake/packages/dep/Dep/Core.lean",
    "import Mathlib.Tactic\nimport Dep.Missing\n")])) {} #["Ix"]
  unless o3.stubbed.map (·.toList) == #[["Ix", "Ix.A", "Dep.Core", "Mathlib.Tactic"]] &&
      o3.unresolved.map (·.toList) == #[["Ix", "Ix.A", "Dep.Core", "Dep.Missing"]] do
    IO.eprintln s!"self-test 3 failed: {o3.stubbed} / {o3.unresolved}"; ok := false
  -- 4. A flake pattern that does not match fails like `--replace-fail`.
  match parseSubstitutions (flake.replace "import Ix.Heavy" "import Ix.Gone") with
  | .error e => IO.eprintln s!"self-test 4 failed to parse: {e}"; ok := false
  | .ok subs =>
    let r ← applySubstitutions (memTree base) subs
    if let .ok _ := r then
      IO.eprintln "self-test 4 failed: a missing pattern was accepted"; ok := false
  -- 5. Nix antiquotation is refused.
  if let .ok _ := parseSubstitutions "substituteInPlace ${x} --replace-fail a b\n" then
    IO.eprintln "self-test 5 failed: antiquotation was accepted"; ok := false
  return ok

/-! ## Main -/

/-- The working tree: files relative to the current directory; dependencies under
`.lake/packages`. -/
def diskTree : IO Tree := do
  let dir : System.FilePath := ".lake/packages"
  let mut pkgs : Array String := #[]
  if ← dir.isDir then
    for e in ← dir.readDir do
      if ← e.path.isDir then pkgs := pkgs.push (".lake/packages/" ++ e.fileName)
  let sorted := pkgs.qsort (· < ·)
  return {
    read := fun p => do
      let fp : System.FilePath := p
      if ← fp.pathExists then
        if ← fp.isDir then return none
        return some (← IO.FS.readFile fp)
      return none
    packageDirs := sorted }

def run (args : List String) : IO UInt32 := do
  unless ← selfTest do
    IO.eprintln "CheckNixExeClosure: self-test failed"
    return 1
  if args == ["--self-test"] then
    IO.println "CheckNixExeClosure: self-test passed"
    return 0
  let mut flake? : Option String := none
  match args with
  | [] => pure ()
  | ["--flake", f] => flake? := some f
  | _ =>
    IO.eprintln "usage: lean --run Scripts/CheckNixExeClosure.lean [--flake flake.nix] [--self-test]"
    return 2
  let tree ← diskTree
  let mut edited : Std.HashMap String String := {}
  if let some f := flake? then
    match parseSubstitutions (← IO.FS.readFile f) with
    | .error e =>
      IO.eprintln s!"CheckNixExeClosure: {f}: {e}"
      return 1
    | .ok subs =>
      if subs.isEmpty then
        IO.eprintln s!"CheckNixExeClosure: {f} has no substituteInPlace edits"
        return 1
      match ← applySubstitutions tree subs with
      | .ok m => edited := m
      | .error e =>
        IO.eprintln s!"CheckNixExeClosure: {f}: {e}"
        return 1
  let o ← walk tree edited roots
  for c in o.stubbed do
    IO.eprintln s!"error: stubbed-package module in the Nix build: {" <- ".intercalate c.reverse.toList}"
  for c in o.unresolved do
    IO.eprintln s!"error: no source file for {" <- ".intercalate c.reverse.toList}"
  let rootsStr := ", ".intercalate roots.toList
  if o.stubbed.isEmpty && o.unresolved.isEmpty then
    IO.println s!"CheckNixExeClosure: {o.reached} modules reachable from {rootsStr}; none from \
      {", ".intercalate stubbedRoots.toList}"
    return 0
  IO.eprintln s!"CheckNixExeClosure: {o.stubbed.size} stubbed-package and {o.unresolved.size} \
    unresolved import(s) reachable from {rootsStr} (the flake stubs \
    {", ".intercalate stubbedRoots.toList}; move what the executables run into modules that do \
    not import them)"
  return 1

end CheckNixExeClosure

def main (args : List String) : IO UInt32 := CheckNixExeClosure.run args
