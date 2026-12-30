import Aiur.Generic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod

namespace AiurPointerPatternTests
open Aiur
instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def source : Generic.Program Nat := aiur% "
type Pair<T> = (T, T);
type Maybe<T> = Option<T>;
enum Option<T> { None, Some(T) }

fn read<T>(&x: &T) -> T { x }
fn twice(&&x: &&Field) -> Field { x }
fn simple(x: Field) -> Field { let &a = &x; a }
fn explicit(x: Field) -> Field { let a = *(&x); a }
fn call(x: Field) -> Field { read(&x) }
fn nested(x: Field) -> Field { twice(&&x) }
fn tuple(x: Field) -> Field { let (&a, (b, &c)) = (&x, (2, &(x + 3))); a + b + c }
fn aliased(x: Field) -> Field {
  let &Maybe::Some((a, b)) = &Maybe::Some((x, 3));
  a + b
}
fn once() -> Field { let &(a, b) = &(2, 3); a + b }
fn match_once(x: Field) -> Field {
  match &(x, x + 1) { &(0, _) => 0, &(a, b) => a + b }
}
fn inspect(p: &Field) -> Field { match p { &0 => 7, &1 => 8, &x => x + 10 } }
fn dispatch(x: Field) -> Field { inspect(&x) }
fn let_fail() -> Field { let &(0, x) = &(1, 2); 1 / 0 }
fn match_fail() -> Field { match &2 { &0 => 1, &1 => 2 } }
fn fallback(x: Field) -> Field {
  match (1, &5) { (x, &0) => x, _ => x }
}
fn inactive() -> Field {
  let value = Maybe::<&Field>::None;
  match value { Maybe::Some(&x) => x, Maybe::None => 17 }
}
fn guarded(value: (Field, &Field)) -> Field {
  match value { (0, &x) => x, _ => 19 }
}
fn ignore(p: &Field) -> Field { let &_ = p; 23 }
fn ignored(x: Field) -> Field { ignore(&x) }
fn unreachable() -> Field { match &1 { _ => 29, &0 => 0, &0 => 1 } }
fn overlap(x: Field, y: Field) -> Field {
  match (&x, &y) { (&0, _) => 31, (_, &0) => 37, _ => 41 }
}
fn singleton(x: Field) -> Field { let &(a,) = &(x,); a }
fn unit() -> () { let &() = &(); () }
"

def runSource (name : String) (args : List (SourceValue Rat)) := do
  let s ← Generic.prepare (source.toField Rat)
  s.run name args

def runSpecialized (name : String) (args : List (SourceValue Rat)) := do
  let s ← Generic.prepare (source.toField Rat)
  let q ← Generic.specialize s [name]
  q.run name args

def runCore (name : String) (args : List (SourceValue Rat)) := do
  let s ← Generic.prepare (source.toField Rat)
  let q ← Generic.specialize s [name]
  q.coreRun name args

-- Probe an internal call with a deliberately dangling pointer. An earlier
-- failed field test skips the read; `&_` itself always performs a read.
def runInternal (name : String) (args : List (SourceValue Rat)) := do
  let s ← Generic.prepare (source.toField Rat)
  let (types, locals, body) ← (s.world.prepare name args).mapError reprStr
  (Generic.SourceSemantics.evalExprWith s.world Generic.SourceSemantics.unavailable types locals 100 body []).mapError reprStr

def collision : Generic.Program Nat := aiur% "
fn inspect(p: &Field) -> Field { match p { &1 => 0, &102 => 1, _ => 2 } }
fn main(x: Field) -> Field { inspect(&x) }
"

-- Generated temporaries also avoid names in hand-built ASTs, not just names
-- which can be written as Rust-like identifiers.
def unusualName := "$pattern___________:0"
def handBuilt : Generic.Program Nat := {
  functions := [{
    name := "main", params := [(unusualName, .field)], result := .field
    body := .matchValue (.tuple [.literal 1, .store (.literal 5)]) [
      (.tuple [.bind unusualName, .load (.literal 0)], .var unusualName),
      (.wildcard, .var unusualName)]
  }]
}

-- Keep all original arm dependencies visible to conservative specialization,
-- even though the first arm makes the growing call unreachable at runtime.
run_cmd do
  let code := "fn grow<T>(x: T) -> Field { match &x { &a => 1, _ => grow((x, x)) } } fn main() -> Field { grow(0) }"
  match Generic.Frontend.ofString (← Lean.getEnv) code with
  | .error _ => pure ()
  | .ok _ => throwError "accepted type-changing recursion in an unreachable branch"

run_cmd do
  for code in [
    "fn f(x: Field) -> Field { let &a = x; a }",
    "fn f(x: Field) -> Field { match x { &a => a } }",
    "fn f(&0: &Field) -> Field { 1 }",
    "fn f(p: &Field) -> Field { let &(a, b) = p; a }",
    "fn f(x: Field) -> Field { let (&a, a) = (&x, x); a }",
    "fn f(p: &(Field, Field)) -> Field { match p { &(0, a) => a, &(0, b) => b } }",
    "fn f(p: &Field) -> Field { match p { &0 => 1, &0 => 2, _ => 3 } }",
    "fn f(&x: &Field, x: Field) -> Field { x }"
  ] do
    match Generic.Frontend.ofString (← Lean.getEnv) code with
    | .error _ => pure ()
    | .ok _ => throwError "unexpectedly accepted: {code}"

private def expect (label : String) (cond : Bool) : IO Unit := do
  unless cond do throw (IO.userError s!"pointer-pattern check failed: {label}")

def run : IO Unit := do
  let checks := [
    ("pointer let", runSource "simple" [.field 13], .ok (.field 13, [.field 13])),
    ("pointer parameter", runSpecialized "call" [.field 13], .ok (.field 13, [.field 13])),
    ("single scrutinee evaluation", runSource "match_once" [.field 4], .ok (.field 9, [.tuple [.field 4, .field 5]])),
    ("failed arm scope", runSource "fallback" [.field 42], .ok (.field 42, [.field 5]))
  ]
  for (name, actual, expected) in checks do
    unless actual = expected do throw (IO.userError s!"{name}: expected {repr expected}, got {repr actual}")
  let guardChecks : List (String × Bool) := [
    ("source/core agreement", ([
      ("simple", [.field 13]), ("nested", [.field 5]), ("tuple", [.field 5]),
      ("dispatch", [.field 0]), ("dispatch", [.field 1]), ("dispatch", [.field 2]),
      ("fallback", [.field 42]), ("overlap", [.field 0, .field 0]),
      ("overlap", [.field 1, .field 0]), ("let_fail", []), ("match_fail", [])
    ] : List (String × List (SourceValue Rat))).all fun (name, args) =>
      runSource name args == runCore name args),
    ("simple lowers to explicit", (source.findFunction? "simple").map (fun d => d.body.lower []) ==
      (source.findFunction? "explicit").map (fun d => d.body.lower [])),
    ("simple", runSource "simple" [.field 13] == .ok (.field 13, [.field 13])),
    ("simple == explicit", runSource "simple" [.field 13] == runSource "explicit" [.field 13]),
    ("call", runSpecialized "call" [.field 13] == .ok (.field 13, [.field 13])),
    ("nested", (runSource "nested" [.field 5]).map Prod.fst == .ok (.field 5)),
    ("tuple", (runSource "tuple" [.field 5]).map Prod.fst == .ok (.field 15)),
    ("aliased", (runSpecialized "aliased" [.field 5]).map Prod.fst == .ok (.field 8)),
    ("once", runSource "once" [] == .ok (.field 5, [.tuple [.field 2, .field 3]])),
    ("match_once", runSource "match_once" [.field 4] == .ok (.field 9, [.tuple [.field 4, .field 5]])),
    ("dispatch 0", (runSpecialized "dispatch" [.field 0]).map Prod.fst == .ok (.field 7)),
    ("dispatch 1", (runSpecialized "dispatch" [.field 1]).map Prod.fst == .ok (.field 8)),
    ("dispatch 2", (runSpecialized "dispatch" [.field 2]).map Prod.fst == .ok (.field 12)),
    ("let_fail", runSource "let_fail" [] == .error (reprStr EvalError.patternMismatch)),
    ("match_fail", runSource "match_fail" [] == .error (reprStr EvalError.noMatchingArm)),
    ("fallback", (runSource "fallback" [.field 42]).map Prod.fst == .ok (.field 42)),
    ("inactive", runSource "inactive" [] == .ok (.field 17, [])),
    ("ignored", (runSource "ignored" [.field 1]).map Prod.fst == .ok (.field 23)),
    ("unreachable", (runSource "unreachable" []).map Prod.fst == .ok (.field 29)),
    ("overlap 0 0", (runSource "overlap" [.field 0, .field 0]).map Prod.fst == .ok (.field 31)),
    ("overlap 1 0", (runSource "overlap" [.field 1, .field 0]).map Prod.fst == .ok (.field 37)),
    ("overlap 1 1", (runSource "overlap" [.field 1, .field 1]).map Prod.fst == .ok (.field 41)),
    ("singleton", runSpecialized "singleton" [.field 5] == .ok (.field 5, [.tuple [.field 5]])),
    ("unit", runSpecialized "unit" [] == .ok (.tuple [], [.tuple []])),
    ("guarded skip", runInternal "guarded" [.tuple [.field 1, .ptr .field 99]] == .ok (.field 19, [])),
    ("guarded read", (runInternal "guarded" [.tuple [.field 0, .ptr .field 99]]).toOption.isNone),
    ("ignore read", (runInternal "ignore" [.ptr .field 99]).toOption.isNone),
    ("compile ZMod 101", (do
      let s ← Generic.prepare (source.toField (ZMod 101))
      let q ← Generic.specialize s ["simple", "call", "nested", "tuple", "aliased", "match_once",
        "dispatch", "fallback", "inactive", "ignored", "unreachable", "overlap", "singleton", "unit",
        "let_fail", "match_fail"]
      return (← q.compile).system.chips.length).toOption.isSome),
    ("reject generic read entry", (do
      let s ← Generic.prepare (source.toField Rat)
      return (← Generic.specialize s ["read"]).program.functions.length).toOption.isNone),
    ("reject ptr entry inspect", (runSource "inspect" [.ptr .field 0]).toOption.isNone),
    ("reject ptr entry ignore", (do
      let s ← Generic.prepare (source.toField Rat)
      return (← Generic.specialize s ["ignore"]).program.functions.length).toOption.isNone),
    ("collision ZMod 101", (Generic.prepare (collision.toField (ZMod 101))).toOption.isNone),
    ("handBuilt source", (do
      let s ← Generic.prepare (handBuilt.toField Rat)
      s.run "main" [.field 42]) == .ok (.field 42, [.field 5])),
    ("handBuilt core", (do
      let s ← Generic.prepare (handBuilt.toField Rat)
      let q ← Generic.specialize s ["main"]
      q.coreRun "main" [.field 42]) == .ok (.field 42, [.field 5]))
  ]
  for (label, ok) in guardChecks do expect label ok
  IO.println s!"Passed {checks.length + guardChecks.length} pointer-pattern execution checks."

/-- info: 'Aiur.Generic.PatternLowering.load_bind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Generic.PatternLowering.load_bind_iff

/-- info: 'Aiur.Generic.PatternLowering.letSteps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Generic.PatternLowering.letSteps_iff

/-- info: 'Aiur.Generic.PatternLowering.matchSteps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Generic.PatternLowering.matchSteps_iff

end AiurPointerPatternTests
