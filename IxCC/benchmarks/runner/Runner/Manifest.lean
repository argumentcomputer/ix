import Lean.Data.Json

/-! The fixture manifest (`benchmarks/fixtures/manifest.json`) and the rows
the runner builds from it. -/

namespace Runner

open Lean

structure Twin where
  path : String
  language : String
  compile : List String

structure Fixture where
  name : String
  rung : String
  variant : String
  lean : String
  /-- The pure entry's name and type (`Nat → Nat → Nat`). -/
  entryName : String
  entryType : String
  testArgs : List String
  benchArgs : List String
  expected : String
  /-- The output at the bench arguments, where recorded. -/
  benchExpected : Option String
  /-- Optional environment variables recorded for the fixture (e.g. `LEAN_STACK_SIZE_KB`). -/
  env : List (String × String) := []
  twin : Twin

structure Manifest where
  leanCompile : List String
  leanLink : List String
  fixtures : Array Fixture

def field (value : Json) (key : String) : Except String Json := value.getObjVal? key
def str (value : Json) (key : String) : Except String String := do (← field value key).getStr?
def strs (value : Json) (key : String) : Except String (List String) := do
  (← (← field value key).getArr?).toList.mapM (·.getStr?)

def Fixture.parse (value : Json) : Except String Fixture := do
  let twin ← field value "twin"
  let entry ← field value "entry"
  let env : List (String × String) ← match value.getObjVal? "env" with
    | .ok j =>
      let m ← j.getObj?
      m.toList.mapM fun (k, v) => do pure (k, ← v.getStr?)
    | .error _ => pure []
  return {
    name := ← str value "name", rung := ← str value "rung", variant := ← str value "variant"
    lean := ← str (← field value "lean") "path"
    entryName := ← str entry "name", entryType := ← str entry "type"
    testArgs := ← strs value "test_args", benchArgs := ← strs value "bench_args"
    expected := ← str value "expected"
    benchExpected := (str value "bench_expected").toOption
    env
    twin := { path := ← str twin "path", language := ← str twin "language",
              compile := ← strs twin "compile" } }

def Manifest.load (path : System.FilePath) : IO Manifest := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept do
    let lean ← field json "lean"
    return {
      leanCompile := ← strs lean "compile", leanLink := ← strs lean "link"
      fixtures := ← (← (← field json "fixtures").getArr?).mapM Fixture.parse }

/-- The fixture's name as a C identifier (`sum-loop` ↦ `sum_loop`). -/
def Fixture.ident (f : Fixture) : String := f.name.map fun c => if c == '-' then '_' else c

/-- The entry's arity when every parameter and the result are `Nat`, which
the entry profile's adapters pass as scalars. -/
def Fixture.natArity? (f : Fixture) : Option Nat :=
  let parts := (f.entryType.splitOn "→").map (·.trimAscii.toString)
  if parts.length ≥ 2 && parts.length ≤ 6 && parts.all (· == "Nat") then some (parts.length - 1)
  else none

/-- A measured implementation.

* `lean-clang` is the incumbent: the fixture's Lean source through Lean's own
  compiler and bundled `leanc`/clang at `-O3`.
* `clang-O2`/`clang-O3` compile the natural C or C++ twin.
* `ixcc` compiles the fixture's frozen Ixon closure
  (`fixtures/ixon-v4/bench-k1/<name>.ixe`, the closure of the same `entry`)
  with the `ixcc` executable.
* Diagnostic rows, entry profile only, which attribute a gap and are never
  real-program results: `clang-tagged`, the K1 algorithms on ixcc's
  value representation (tagged words, carry-checked `+ 1`) at `-O2`;
  `lir-kernel`, the early backend probe's hand-written Lir kernels (fib, sum-loop, gcd)
  through the current backend; and `ixcc@NAME`, objects with the
  ixcc row's interface from elsewhere (`build --variant NAME=DIR`,
  `DIR/<fixture>.o`): another commit's compiler, or a hand-edited
  what-if, measured against `ixcc` in the same blocks. -/
inductive Row | leanClang | clangO2 | clangO3 | ixcc | clangTagged | lirKernel
  | variant (name : String)
  deriving BEq, Repr, Inhabited

/-- The process profile's rows (each fixture's own program, whole-process time). -/
def Row.process : List Row := [.leanClang, .clangO2, .clangO3, .ixcc]

/-- The entry profile's fixed rows (in-process repetitions); variants join
them where built. -/
def Row.entry : List Row := [.ixcc, .lirKernel, .clangTagged, .leanClang, .clangO2, .clangO3]

def Row.all : List Row := [.leanClang, .clangO2, .clangO3, .ixcc, .clangTagged, .lirKernel]

def variantPrefix : String := "ixcc@"

def Row.name : Row → String
  | .leanClang => "lean-clang"
  | .clangO2 => "clang-O2"
  | .clangO3 => "clang-O3"
  | .ixcc => "ixcc"
  | .clangTagged => "clang-tagged"
  | .lirKernel => "lir-kernel"
  | .variant n => variantPrefix ++ n

def Row.ofName? (name : String) : Option Row :=
  match Row.all.find? (·.name == name) with
  | some r => some r
  | none =>
    if name.startsWith variantPrefix && name.length > variantPrefix.length then
      some (.variant (name.drop variantPrefix.length).toString)
    else none

def Row.diagnostic : Row → Bool
  | .clangTagged | .lirKernel | .variant _ => true
  | _ => false

/-- K1 fixtures whose natural twin the entry adapter calls, and which have a
tagged twin: the original five and the four from the scalar corpus. -/
def k1Twins : List String :=
  ["fib", "sum-loop", "ackermann", "tak", "gcd", "collatz", "prime-count", "even-odd", "sfib"]

/-- The early backend probe's hand-written Lir kernels: fixture name and object stem. -/
def lirKernels : List (String × String) := [("fib", "fib"), ("sum-loop", "sumLoop"), ("gcd", "gcd")]

/-- Substitute `{src}`, `{out}` and `{c}` placeholders. -/
def expand (template : List String) (subst : List (String × String)) : List String :=
  template.map fun word => subst.foldl (fun w (k, v) => w.replace ("{" ++ k ++ "}") v) word

/-- Resolve the `--root` argument for `fixture` in closure directory `dir`: when
`dir/corpus.json` lists an address for `fixture`'s root, return `NAME=<64-hex>` so
anonymous `.ixe` closures resolve without any `.equations.json` sidecar; otherwise
return `fixture.entryName` (resolved from named `.ixe` §4/§5 metadata). -/
def resolveClosureRoot (dir : System.FilePath) (fixture : Fixture) : IO String := do
  let corpus := dir / "corpus.json"
  if ← corpus.pathExists then
    try
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile corpus))
      let fixtures ← IO.ofExcept ((j.getObjVal? "fixtures").bind (·.getArr?))
      for fx in fixtures do
        if (fx.getObjValAs? String "name").toOption == some fixture.name then
          let roots ← IO.ofExcept ((fx.getObjVal? "roots").bind (·.getArr?))
          let chosen? :=
            roots.find? (fun r => (r.getObjValAs? String "name").toOption == some fixture.entryName)
            |>.orElse fun _ => roots[0]?
          if let some r := chosen? then
            if let (.ok nm, .ok addr) := (r.getObjValAs? String "name", r.getObjValAs? String "address") then
              return s!"{nm}={addr}"
    catch _ => pure ()
  return fixture.entryName

end Runner
