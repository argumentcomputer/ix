import Aiur.Generic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod

namespace AiurConstTests
open Aiur
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def source : Generic.Program Nat := aiur% "
const ptr = &(::zero,);
const zero = 0;
const Pair = (one, ::one);
const one = 1;
const aliasOne = one;
const unit = ();
const empty = Maybe::None;
const fixed = Maybe::<Field>::None;
const somePtr = Maybe::Some(::ptr);
const nested = &Maybe::Some((Pair, ptr));
type Maybe<T> = Option<T>;
enum Option<T> { None, Some(T) }

fn scalar() -> Field { zero + ::one }
fn shadow(zero: Field) -> Field { let one = zero; one + ::one }
fn before_binding() -> Field { let one = one + 1; one }
fn closed_template(one: Field) -> Field { aliasOne }
fn upper() -> Field { match 7 { Pair => Pair } }
fn lower(x: Field) -> Field { match x { ::zero => 17, zero => zero } }
fn branch_scope(x: Field) -> Field { match x { 0 => { let one = 9; one }, one => one + ::one } }
fn make() -> &(Field,) { ::ptr }
fn repeated() -> (&(Field,), &(Field,)) { (::ptr, ptr) }
fn inspect(p: &(Field,)) -> Field { match p { ::ptr => 7, _ => 9 } }
fn main(x: Field) -> Field { inspect(&(x,)) }
fn let_match(x: Field) -> Field { let ::ptr = &(x,); 11 }
fn deep() -> Field { let ::nested = nested; 13 }
fn inferred() -> Option<(Field, Field)> { empty }
fn explicit() -> Option<Field> { fixed }
fn enum_match() -> Field { match somePtr { ::somePtr => 23, _ => 29 } }
fn nullary(::unit: ()) -> Field { 31 }
fn call_unit() -> Field { nullary(unit) }
fn lazy() -> Field { match 0 { 0 => 37, _ => { let ::ptr = &(1,); 1 / 0 } } }
fn generic<T>(x: Option<T>) -> Field { match x { ::empty => 41, _ => 43 } }
fn generic_entry() -> Field { generic(Option::<Field>::None) }
"

def runSource (name : String) (args : List (SourceValue Rat) := []) := do
  let s ← Generic.prepare (source.toField Rat)
  s.run name args

def runSpecialized (name : String) (args : List (SourceValue Rat) := []) := do
  let s ← Generic.prepare (source.toField Rat)
  let q ← Generic.specialize s [name]
  q.run name args

def tables : Generic.Program Nat := aiur% "
const a = 1;
const b = 2;
const Key = (::a, ::b);
table keys: (Field, Field) { ::Key }
table outputs: Field { b }
map lookup(x: Field, y: Field) -> Field = keys => outputs;
fn main() -> Field { lookup(a, b) }
"

def fieldCollision : Generic.Program Nat := aiur% "
const a = &1;
const b = &102;
fn test(p: &Field) -> Field { match p { ::a => 1, ::b => 2, _ => 3 } }
"

def literalCollision : Generic.Program Nat := aiur% "
const a = 1;
const b = 102;
fn main(x: Field) -> Field { match x { ::a => 7, ::b => 8, _ => 9 } }
"

def tableCollision : Generic.Program Nat := aiur% "
const a = 1;
const b = 102;
table inputs: (Field,) { (a,), (b,) }
table outputs: Field { 0, 1 }
map lookup(x: Field) -> Field = inputs => outputs;
"

def handBuilt : Generic.Program Nat := {
  consts := [⟨"zero", .literal 0⟩, ⟨"cell", .load (.global "zero")⟩]
  functions := [{
    name := "main", params := [], result := .field
    body := .letValue (.global "cell") (.global "cell") (.literal 7)
  }]
}

run_cmd do
  for code in [
    "const A = ::A;",
    "const a = b; const b = &a;",
    "const a = ::b; const b = &::a;",
    "const a = (0, ::b); const b = (1, ::c); const c = ::a;",
    "const a = ::unknown;",
    "const a = 0; const a = 1;",
    "const a = x;",
    "const a = _;",
    "const a = &(0, _);",
    "const a = 1 + 2;",
    "const a = *(&0);",
    "const a = hint::<Field>(0);",
    "const a = Missing::A;",
    "enum E { A } const a = E::B;",
    "enum E { A(Field) } const a = E::A;",
    "enum E { A(Field) } const a = E::A(());",
    "enum E<T> { A(T, T) } const a = E::A(0, ());",
    "enum E<T> { A } const a = E::<Missing>::A;",
    "const a = 0; fn a() -> Field { 0 }",
    "const a = 0; table keys: () {} table outputs: Field {} map a() -> Field = keys => outputs;",
    "fn main() -> Field { ::missing }",
    "fn main(missing: Field) -> Field { ::missing }",
    "fn main(x: Field) -> Field { match x { ::missing => 0, _ => 1 } }",
    "const a = &0; fn f(x: Field) -> Field { let ::a = x; 0 }",
    "const a = 0; fn f(::a: Field) -> Field { 1 }",
    "const a = &0; table cells: &Field { a }"
  ] do
    match Generic.Frontend.ofString (← Lean.getEnv) code with
    | .error _ => pure ()
    | .ok _ => throwError "unexpectedly accepted: {code}"
  match Frontend.ofString (← Lean.getEnv) "const a = 0; fn main() -> Field { 0 }" with
  | .error _ => pure ()
  | .ok _ => throwError "legacy frontend discarded a const declaration"

private def expect (label : String) (cond : Bool) : IO Unit := do
  unless cond do throw (IO.userError s!"const check failed: {label}")

def run : IO Unit := do
  let checks := [
    ("const expression", runSource "scalar", .ok (.field 1, [])),
    ("const shadowing", runSource "shadow" [.field 5], .ok (.field 6, [])),
    ("const pointer match", runSpecialized "main" [.field 0], .ok (.field 7, [.tuple [.field 0]])),
    ("const pointer fallback", runSpecialized "main" [.field 1], .ok (.field 9, [.tuple [.field 1]])),
    ("const refutable let", runSource "let_match" [.field 1], .error (reprStr EvalError.patternMismatch)),
    ("const inactive body", runSource "lazy", .ok (.field 37, []))
  ]
  for (name, actual, expected) in checks do
    unless actual = expected do throw (IO.userError s!"{name}: expected {repr expected}, got {repr actual}")
  let guardChecks : List (String × Bool) := [
    ("consts length", source.consts.length == 10),
    ("aliases length", source.aliases.length == 1),
    ("make body", (source.findFunction? "make").map (·.body) == some (.global "ptr" (some (.ptr (.tuple [.field]))))),
    ("scalar", runSource "scalar" == .ok (.field 1, [])),
    ("shadow", runSource "shadow" [.field 5] == .ok (.field 6, [])),
    ("before_binding", runSource "before_binding" == .ok (.field 2, [])),
    ("closed_template", runSource "closed_template" [.field 99] == .ok (.field 1, [])),
    ("upper", runSource "upper" == .ok (.field 7, [])),
    ("lower 0", runSource "lower" [.field 0] == .ok (.field 17, [])),
    ("lower 3", runSource "lower" [.field 3] == .ok (.field 3, [])),
    ("branch_scope 0", runSource "branch_scope" [.field 0] == .ok (.field 9, [])),
    ("branch_scope 4", runSource "branch_scope" [.field 4] == .ok (.field 5, [])),
    ("repeated", runSource "repeated" == .ok
      (.tuple [.ptr (.tuple [.field]) 0, .ptr (.tuple [.field]) 1], [.tuple [.field 0], .tuple [.field 0]])),
    ("main 0", runSpecialized "main" [.field 0] == .ok (.field 7, [.tuple [.field 0]])),
    ("main 1", runSpecialized "main" [.field 1] == .ok (.field 9, [.tuple [.field 1]])),
    ("let_match 0", runSource "let_match" [.field 0] == .ok (.field 11, [.tuple [.field 0]])),
    ("let_match 1", runSource "let_match" [.field 1] == .error (reprStr EvalError.patternMismatch)),
    ("deep", (runSpecialized "deep").map Prod.fst == .ok (.field 13)),
    ("inferred", runSpecialized "inferred" == runSource "inferred"),
    ("enum_match", (runSpecialized "enum_match").map Prod.fst == .ok (.field 23)),
    ("call_unit", runSource "call_unit" == .ok (.field 31, [])),
    ("lazy", runSource "lazy" == .ok (.field 37, [])),
    ("generic_entry", runSource "generic_entry" == .ok (.field 41, [])),
    ("compile ZMod 101", (do
      let s ← Generic.prepare (source.toField (ZMod 101))
      let q ← Generic.specialize s ["main", "repeated", "deep", "enum_match", "lazy", "generic_entry", "let_match"]
      return (← q.compile).system.chips.length).toOption.isSome),
    ("tables", (do
      let s ← Generic.prepare (tables.toField Rat)
      let q ← Generic.specialize s ["main"]
      q.run "main" []) == .ok (.field 2, [])),
    ("fieldCollision", (Generic.prepare (fieldCollision.toField (ZMod 101))).toOption.isNone),
    ("literalCollision", (do
      let s ← Generic.prepare (literalCollision.toField (ZMod 101))
      let q ← Generic.specialize s ["main"]
      return (← q.compile).system.chips.length).toOption.isNone),
    ("tableCollision", (Generic.prepare (tableCollision.toField (ZMod 101))).toOption.isNone),
    ("handBuilt", (do
      let s ← Generic.prepare (handBuilt.toField Rat)
      s.run "main" []) == .ok (.field 7, [.field 0])),
    ("handBuilt bad bind", (Generic.prepare (({ handBuilt with consts := [⟨"bad", .bind "x"⟩] }).toField Rat)).toOption.isNone),
    ("handBuilt bad wildcard", (Generic.prepare (({ handBuilt with consts := [⟨"bad", .wildcard⟩] }).toField Rat)).toOption.isNone)
  ]
  for (label, ok) in guardChecks do expect label ok
  IO.println s!"Passed {checks.length + guardChecks.length} const execution checks."

example (p : Generic.Program Nat) (F : Type) [NatCast F] :
    Generic.expandConsts (p.toField F) = (Generic.expandConsts p).map (fun q => q.toField F) :=
  Generic.expandConsts_toField p F

/-- info: 'Aiur.Generic.expandConsts_toField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Generic.expandConsts_toField

end AiurConstTests
