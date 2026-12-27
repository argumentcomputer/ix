import Aiur.Mutable
import Aiur.Library.U32.Goldilocks
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod

/-!
# Mutable Aiur Test Suite (`AiurTests.Mutable`)

Covers:
1. Surface parsing and elaboration via both `aiur_mut⟦ ... ⟧` and `aiur_mut% "..."`
   (global `no_memo;` header, `mut fn`, `fn`, `alloc`, `read`, `write`,
   `mut_ptr_eq`, `&mut T`, `&T`, `&mut [T]`, `alloc_slice`, `slice_len`,
   `slice_read`, `slice_write`, `slice_sub`, enums, tuples, `match`, recursion).
2. Reference evaluation (`eval` and `run`) for counter/in-place swap with aliasing,
   distinct `alloc(0)` identity vs same pointer, recursive mutable accumulation with
   `match` branching, mixed mutable + pure + `&T` ROM, global `no_memo;` recursive
   pure functions (`sum_to`, `fib`), and width-bucketed `MutSlice<T>` operations
   (single-word, multi-word `(Field, Field)`, empty slice `len = 0`, pure
   `slice_len`/`slice_sub` helpers, and out-of-bounds rejection).
3. Static effect-checker and boundary negative tests (`typecheck` and `checkEntry`).
4. Circuit compilation (`Circuit.compile`), Multi-STARK lowering
   (`MultiStark.lowerMutSystem` and `MultiStark.lowerMutSystemCompiled` with
   `sliceWidths`), bytecode compilation (`compileBytecode`), and binary `.ixa`
   v2/v3 + JSON export (`encodeProgramBytes`, `toJsonString`).
-/

namespace AiurMutableTests

open Aiur.Mutable

private abbrev GF := Aiur.Library.U32.Goldilocks.F

def sampleEmbedded : MutProgram Nat := aiur_mut⟦
  enum Op {
    Inc,
    Add(Field),
    Reset
  }

  fn double(x: Field) -> Field {
    x + x
  }

  fn read_rom_pair(p: &(Field, Field)) -> Field {
    let (a, b) = *p;
    double(a) + b
  }

  fn check_same_mut(p: &mut Field, q: &mut Field) -> Field {
    mut_ptr_eq(p, q)
  }

  fn fast_inc(x: Field) -> Field {
    x + 1
  }

  mut fn swap_cells(a: &mut Field, b: &mut Field) -> () {
    let va = read(a);
    let vb = read(b);
    write(a, vb);
    write(b, va);
  }

  mut fn counter_swap(x: Field, y: Field) -> (Field, Field, Field) {
    let a = alloc(x);
    let a_alias = a;
    let b = &mut y;
    write(a_alias, read(a) + 1);
    swap_cells(a, b);
    (read(a), read(a_alias), read(b))
  }

  mut fn alloc_identity() -> (Field, Field, Field) {
    let p = alloc(0);
    let q = alloc(0);
    (mut_ptr_eq(p, p), mut_ptr_eq(p, q), check_same_mut(p, q))
  }

  mut fn apply_op(acc: &mut Field, op: Op) -> () {
    let cur = read(acc);
    let next = match op {
      Op::Inc => fast_inc(cur),
      Op::Add(d) => cur + d,
      Op::Reset => 0
    };
    write(acc, next);
  }

  mut fn sum_down(acc: &mut Field, n: Field) -> Field {
    match n {
      0 => read(acc),
      _ => {
        apply_op(acc, Op::Add(n));
        sum_down(acc, n - 1)
      }
    }
  }

  mut fn accum_loop(n: Field) -> Field {
    let acc = alloc(0);
    apply_op(acc, Op::Inc);
    apply_op(acc, Op::Reset);
    sum_down(acc, n)
  }

  mut fn mixed_rom_ram(x: Field, y: Field) -> (Field, Field) {
    let rom_p = &(x, y);
    let rom_alias = rom_p;
    let rom_sum = read_rom_pair(rom_p);
    let cell = alloc(rom_sum);
    write(cell, fast_inc(read(cell)));
    (read(cell), ptr_eq(rom_p, rom_alias))
  }

  mut fn bump_once(x: Field) -> Field {
    let c = alloc(x);
    write(c, fast_inc(read(c)));
    read(c)
  }
⟧

def sampleString : MutProgram Nat := aiur_mut% "
  // Equivalent program elaborated via the string frontend.
  enum Op {
    Inc,
    Add(Field),
    Reset,
  }

  fn double(x: Field) -> Field {
    x + x
  }

  fn read_rom_pair(p: &(Field, Field)) -> Field {
    let (a, b) = *p;
    double(a) + b
  }

  fn check_same_mut(p: &mut Field, q: &mut Field) -> Field {
    mut_ptr_eq(p, q)
  }

  fn fast_inc(x: Field) -> Field {
    x + 1
  }

  mut fn swap_cells(a: &mut Field, b: &mut Field) -> () {
    let va = read(a);
    let vb = read(b);
    write(a, vb);
    write(b, va);
  }

  mut fn counter_swap(x: Field, y: Field) -> (Field, Field, Field) {
    let a = alloc(x);
    let a_alias = a;
    let b = &mut y;
    write(a_alias, read(a) + 1);
    swap_cells(a, b);
    (read(a), read(a_alias), read(b))
  }

  mut fn alloc_identity() -> (Field, Field, Field) {
    let p = alloc(0);
    let q = alloc(0);
    (mut_ptr_eq(p, p), mut_ptr_eq(p, q), check_same_mut(p, q))
  }

  mut fn apply_op(acc: &mut Field, op: Op) -> () {
    let cur = read(acc);
    let next = match op {
      Op::Inc => fast_inc(cur),
      Op::Add(d) => cur + d,
      Op::Reset => 0,
    };
    write(acc, next);
  }

  mut fn sum_down(acc: &mut Field, n: Field) -> Field {
    match n {
      0 => read(acc),
      _ => {
        apply_op(acc, Op::Add(n));
        sum_down(acc, n - 1)
      }
    }
  }

  mut fn accum_loop(n: Field) -> Field {
    let acc = alloc(0);
    apply_op(acc, Op::Inc);
    apply_op(acc, Op::Reset);
    sum_down(acc, n)
  }

  /* Mixed mutable + pure + immutable ROM */
  mut fn mixed_rom_ram(x: Field, y: Field) -> (Field, Field) {
    let rom_p = &(x, y);
    let rom_alias = rom_p;
    let rom_sum = read_rom_pair(rom_p);
    let cell = alloc(rom_sum);
    write(cell, fast_inc(read(cell)));
    (read(cell), ptr_eq(rom_p, rom_alias))
  }

  mut fn bump_once(x: Field) -> Field {
    let c = alloc(x);
    write(c, fast_inc(read(c)));
    read(c)
  }
"

/-- Both `aiur_mut⟦ ... ⟧` and `aiur_mut% "..."` elaborate to the identical AST. -/
example : sampleEmbedded = sampleString := rfl

/-- Global `no_memo;` pure recursive program (`sum_to` and `fib`). -/
def noMemoEmbedded : MutProgram Nat := aiur_mut⟦
  no_memo;

  fn sum_to(n: Field) -> Field {
    match n {
      0 => 0,
      _ => n + sum_to(n - 1)
    }
  }

  fn fib(n: Field) -> Field {
    match n {
      0 => 0,
      1 => 1,
      _ => fib(n - 1) + fib(n - 2)
    }
  }
⟧

def noMemoString : MutProgram Nat := aiur_mut% "
  no_memo;

  fn sum_to(n: Field) -> Field {
    match n {
      0 => 0,
      _ => n + sum_to(n - 1),
    }
  }

  fn fib(n: Field) -> Field {
    match n {
      0 => 0,
      1 => 1,
      _ => fib(n - 1) + fib(n - 2),
    }
  }
"

example : noMemoEmbedded = noMemoString := rfl
example : noMemoEmbedded.noMemoize = true := rfl

/-- Safe width-bucketed `MutSlice<T>` program covering single-word slices, multi-word
`(Field, Field)` slices, subslicing, pure `slice_len`/`slice_sub` helpers, empty slices,
and out-of-bounds access rejection. -/
def sliceEmbedded : MutProgram Nat := aiur_mut⟦
  fn tail_len(s: &mut [Field]) -> Field {
    let sub = slice_sub(s, 1, slice_len(s) - 1);
    slice_len(sub)
  }

  mut fn slice_basic(x: Field, y: Field) -> (Field, Field, Field, Field) {
    let s = alloc_slice(x, 4);
    slice_write(s, 1, y);
    slice_write(s, 2, x + y);
    let sub = slice_sub(s, 1, 2);
    (slice_len(s), slice_len(sub), slice_read(sub, 0), slice_read(sub, 1))
  }

  mut fn slice_pure_helper(x: Field) -> Field {
    let s = alloc_slice(x, 5);
    tail_len(s)
  }

  mut fn slice_pairs(a: Field, b: Field) -> (Field, Field, Field) {
    let ps = alloc_slice((a, b), 3);
    slice_write(ps, 1, (a + 10, b + 20));
    let sub = slice_sub(ps, 1, 2);
    let (p0, p1) = slice_read(sub, 0);
    let (q0, _) = slice_read(sub, 1);
    (p0, p1, q0)
  }

  mut fn slice_empty_ok() -> (Field, Field) {
    let s = alloc_slice(7, 0);
    let sub = slice_sub(s, 0, 0);
    (slice_len(s), slice_len(sub))
  }

  mut fn slice_empty_read() -> Field {
    let s = alloc_slice(7, 0);
    slice_read(s, 0)
  }

  mut fn slice_oob_read() -> Field {
    let s = alloc_slice(1, 2);
    slice_read(s, 2)
  }

  mut fn slice_oob_write() -> () {
    let s = alloc_slice(1, 2);
    slice_write(s, 2, 9);
  }

  mut fn slice_oob_sub() -> Field {
    let s = alloc_slice(1, 3);
    let sub = slice_sub(s, 2, 2);
    slice_len(sub)
  }
⟧

def sliceString : MutProgram Nat := aiur_mut% "
  fn tail_len(s: &mut [Field]) -> Field {
    let sub = slice_sub(s, 1, slice_len(s) - 1);
    slice_len(sub)
  }

  mut fn slice_basic(x: Field, y: Field) -> (Field, Field, Field, Field) {
    let s = alloc_slice(x, 4);
    slice_write(s, 1, y);
    slice_write(s, 2, x + y);
    let sub = slice_sub(s, 1, 2);
    (slice_len(s), slice_len(sub), slice_read(sub, 0), slice_read(sub, 1))
  }

  mut fn slice_pure_helper(x: Field) -> Field {
    let s = alloc_slice(x, 5);
    tail_len(s)
  }

  mut fn slice_pairs(a: Field, b: Field) -> (Field, Field, Field) {
    let ps = alloc_slice((a, b), 3);
    slice_write(ps, 1, (a + 10, b + 20));
    let sub = slice_sub(ps, 1, 2);
    let (p0, p1) = slice_read(sub, 0);
    let (q0, _) = slice_read(sub, 1);
    (p0, p1, q0)
  }

  mut fn slice_empty_ok() -> (Field, Field) {
    let s = alloc_slice(7, 0);
    let sub = slice_sub(s, 0, 0);
    (slice_len(s), slice_len(sub))
  }

  mut fn slice_empty_read() -> Field {
    let s = alloc_slice(7, 0);
    slice_read(s, 0)
  }

  mut fn slice_oob_read() -> Field {
    let s = alloc_slice(1, 2);
    slice_read(s, 2)
  }

  mut fn slice_oob_write() -> () {
    let s = alloc_slice(1, 2);
    slice_write(s, 2, 9);
  }

  mut fn slice_oob_sub() -> Field {
    let s = alloc_slice(1, 3);
    let sub = slice_sub(s, 2, 2);
    slice_len(sub)
  }
"

example : sliceEmbedded = sliceString := rfl

def pureMemoOnly : MutProgram Nat := aiur_mut⟦
  fn id(x: Field) -> Field { x }
⟧

def nestedMutPtrEntry : MutProgram Nat := aiur_mut⟦
  mut fn take_pair(p: (Field, &mut Field)) -> Field { p.0 }
⟧

def nestedMutSliceEntry : MutProgram Nat := aiur_mut⟦
  mut fn take_slice_pair(p: (Field, &mut [Field])) -> Field { p.0 }
⟧

-- Compile-time elaboration rejects effect violations and pointer/slice boundary misuse.
/-- error: mutable RAM operation not allowed in pure function 'bad_alloc' -/
#guard_msgs in
#check (aiur_mut% "fn bad_alloc(x: Field) -> &mut Field { alloc(x) }" : MutProgram Nat)

/-- error: mutable RAM operation not allowed in pure function 'bad_no_memo_read' -/
#guard_msgs in
#check (aiur_mut% "no_memo; fn bad_no_memo_read(p: &mut Field) -> Field { read(p) }" : MutProgram Nat)

/-- error: pure function 'bad_call' cannot call mutable function 'm' -/
#guard_msgs in
#check (aiur_mut% "mut fn m(x: Field) -> Field { let p = alloc(x); read(p) } fn bad_call(x: Field) -> Field { m(x) }" : MutProgram Nat)

/-- error: mutable RAM operation not allowed in pure function 'bad_alloc_slice' -/
#guard_msgs in
#check (aiur_mut% "fn bad_alloc_slice(x: Field) -> &mut [Field] { alloc_slice(x, 2) }" : MutProgram Nat)

/-- error: hint in 'bad_hint' requires a pointer-free type; got Aiur.Mutable.MutTy.mutPtr (Aiur.Mutable.MutTy.field) -/
#guard_msgs in
#check (aiur_mut% "mut fn bad_hint(x: Field) -> &mut Field { hint::<&mut Field>(x) }" : MutProgram Nat)

/-- error: assert_eq! requires a pointer-free type; got Aiur.Mutable.MutTy.mutPtr (Aiur.Mutable.MutTy.field) -/
#guard_msgs in
#check (aiur_mut% "mut fn bad_assert(x: Field) -> () { let p = alloc(x); assert_eq!(p, p) }" : MutProgram Nat)

/-- error: assert_eq! requires a pointer-free type; got Aiur.Mutable.MutTy.mutSlice (Aiur.Mutable.MutTy.field) -/
#guard_msgs in
#check (aiur_mut% "mut fn bad_slice_assert(x: Field) -> () { let s = alloc_slice(x, 1); assert_eq!(s, s) }" : MutProgram Nat)

-- Static effect-checker negative tests exercised directly via `parseMutString` + `typecheck`.
run_cmd do
  let env ← Lean.getEnv
  let cases : List (String × MutCheckError) := [
    ("fn bad_alloc(x: Field) -> &mut Field { alloc(x) }",
      .mutableOpInPure "bad_alloc"),
    ("fn bad_read(p: &mut Field) -> Field { read(p) }",
      .mutableOpInPure "bad_read"),
    ("fn bad_write(p: &mut Field, x: Field) -> () { write(p, x) }",
      .mutableOpInPure "bad_write"),
    ("mut fn m(x: Field) -> Field { let p = alloc(x); read(p) } fn bad_call(x: Field) -> Field { m(x) }",
      .mutableCallInPure "bad_call" "m"),
    ("no_memo; fn nm_alloc(x: Field) -> &mut Field { alloc(x) }",
      .mutableOpInPure "nm_alloc"),
    ("no_memo; fn nm_read(p: &mut Field) -> Field { read(p) }",
      .mutableOpInPure "nm_read"),
    ("no_memo; fn nm_write(p: &mut Field, x: Field) -> () { write(p, x) }",
      .mutableOpInPure "nm_write"),
    ("no_memo; mut fn m(x: Field) -> Field { let p = alloc(x); read(p) } fn nm_call(x: Field) -> Field { m(x) }",
      .mutableCallInPure "nm_call" "m"),
    ("fn bad_alloc_slice(x: Field) -> &mut [Field] { alloc_slice(x, 2) }",
      .mutableOpInPure "bad_alloc_slice"),
    ("fn bad_slice_read(s: &mut [Field]) -> Field { slice_read(s, 0) }",
      .mutableOpInPure "bad_slice_read"),
    ("fn bad_slice_write(s: &mut [Field], x: Field) -> () { slice_write(s, 0, x) }",
      .mutableOpInPure "bad_slice_write"),
    ("mut fn bad_hint_res(x: Field) -> &mut Field { hint::<&mut Field>(x) }",
      .pointerType "hint in 'bad_hint_res'" (.mutPtr .field)),
    ("mut fn bad_hint_key(x: Field) -> Field { let p = alloc(x); hint::<Field>(p) }",
      .pointerType "hint key in 'bad_hint_key'" (.mutPtr .field)),
    ("mut fn bad_slice_hint(x: Field) -> &mut [Field] { hint::<&mut [Field]>(x) }",
      .pointerType "hint in 'bad_slice_hint'" (.mutSlice .field)),
    ("mut fn bad_assert(x: Field) -> () { let p = alloc(x); assert_eq!(p, p) }",
      .pointerType "assert_eq!" (.mutPtr .field)),
    ("mut fn bad_constrain(x: Field) -> () { let p = alloc(x); constrain_eq!(p, p) }",
      .pointerType "assert_eq!" (.mutPtr .field)),
    ("mut fn bad_slice_constrain(x: Field) -> () { let s = alloc_slice(x, 1); constrain_eq!(s, s) }",
      .pointerType "assert_eq!" (.mutSlice .field))
  ]
  for (source, expected) in cases do
    let parsed ← match parseMutString env source with
      | .ok p => pure p
      | .error err => throwError "failed to parse negative test '{source}': {err}"
    match typecheck parsed with
    | .error err =>
        unless err == expected do
          throwError "source '{source}': expected {repr expected}, got {repr err}"
    | .ok () =>
        throwError "typecheck unexpectedly accepted invalid source: {source}"

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do
    throw (IO.userError s!"AiurMutableTests: {message}")

private def checkEqual [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"AiurMutableTests ({label}): expected {repr expected}, got {repr actual}")

private def evalTestsRat : List (String × Except MutEvalError (MutSourceValue Rat) × Except MutEvalError (MutSourceValue Rat)) :=
  let prog := sampleEmbedded.toField Rat
  [
    ("counter_swap aliasing",
      eval prog "counter_swap" [.field 10, .field 20],
      .ok (.tuple [.field 20, .field 20, .field 11])),
    ("alloc_identity distinct vs same",
      eval prog "alloc_identity" [],
      .ok (.tuple [.field 1, .field 0, .field 0])),
    ("accum_loop recursive n=5",
      eval prog "accum_loop" [.field 5],
      .ok (.field 15)),
    ("accum_loop base n=0",
      eval prog "accum_loop" [.field 0],
      .ok (.field 0)),
    ("mixed_rom_ram",
      eval prog "mixed_rom_ram" [.field 4, .field 7],
      .ok (.tuple [.field 16, .field 1])),
    ("mut fn bump_once",
      eval prog "bump_once" [.field 41],
      .ok (.field 42)),
    ("pure memoized entry",
      eval prog "double" [.field 9],
      .ok (.field 18)),
    ("pure helper entry",
      eval prog "fast_inc" [.field 9],
      .ok (.field 10)),
    ("entry MutPtr argument rejected",
      eval prog "swap_cells" [.mutPtr .field 0, .mutPtr .field 1],
      .error (.invalidProgram (.pointerType "entry argument 0" (.mutPtr .field))))
  ]

private def runStoreTests : IO Unit := do
  let prog := sampleEmbedded.toField Rat
  checkEqual "run counter_swap store"
    (run prog "counter_swap" [.field 10, .field 20])
    (.ok (.tuple [.field 20, .field 20, .field 11], ([], [.field 20, .field 11])))
  checkEqual "run alloc_identity store"
    (run prog "alloc_identity" [])
    (.ok (.tuple [.field 1, .field 0, .field 0], ([], [.field 0, .field 0])))
  checkEqual "run accum_loop store"
    (run prog "accum_loop" [.field 5])
    (.ok (.field 15, ([], [.field 15])))
  checkEqual "run mixed_rom_ram store"
    (run prog "mixed_rom_ram" [.field 4, .field 7])
    (.ok (.tuple [.field 16, .field 1], ([.tuple [.field 4, .field 7]], [.field 16])))
  checkEqual "run pure entry leaves RAM empty"
    (run prog "double" [.field 6])
    (.ok (.field 12, ([], [])))
  checkEqual "checkEntry rejects direct MutPtr"
    (checkEntry sampleEmbedded "swap_cells")
    (.error (.pointerType "entry argument 0" (.mutPtr .field)))
  checkEqual "checkEntry rejects pure fn taking MutPtr"
    (checkEntry sampleEmbedded "check_same_mut")
    (.error (.pointerType "entry argument 0" (.mutPtr .field)))
  checkEqual "checkEntry rejects tuple containing MutPtr"
    (checkEntry nestedMutPtrEntry "take_pair")
    (.error (.pointerType "entry argument 0" (.tuple [.field, .mutPtr .field])))
  checkEqual "checkEntry rejects direct MutSlice"
    (checkEntry sliceEmbedded "tail_len")
    (.error (.pointerType "entry argument 0" (.mutSlice .field)))
  checkEqual "checkEntry rejects tuple containing MutSlice"
    (checkEntry nestedMutSliceEntry "take_slice_pair")
    (.error (.pointerType "entry argument 0" (.tuple [.field, .mutSlice .field])))

private def runGoldilocksTests : IO Unit := do
  let progGF := sampleEmbedded.toField GF
  checkEqual "GF counter_swap"
    (eval progGF "counter_swap" [.field 10, .field 20])
    (.ok (.tuple [.field 20, .field 20, .field 11]))
  checkEqual "GF alloc_identity"
    (eval progGF "alloc_identity" [])
    (.ok (.tuple [.field 1, .field 0, .field 0]))
  checkEqual "GF accum_loop"
    (eval progGF "accum_loop" [.field 6])
    (.ok (.field 21))
  checkEqual "GF mixed_rom_ram"
    (eval progGF "mixed_rom_ram" [.field 4, .field 7])
    (.ok (.tuple [.field 16, .field 1]))

private def runNoMemoTests : IO Unit := do
  checkEqual "noMemo typecheck" (typecheck noMemoEmbedded) (.ok ())
  let progRat := noMemoEmbedded.toField Rat
  checkEqual "no_memo sum_to(5) Rat"
    (eval progRat "sum_to" [.field 5]) (.ok (.field 15))
  checkEqual "no_memo fib(7) Rat"
    (eval progRat "fib" [.field 7]) (.ok (.field 13))
  let progGF := noMemoEmbedded.toField GF
  checkEqual "no_memo sum_to(6) GF"
    (eval progGF "sum_to" [.field 6]) (.ok (.field 21))
  checkEqual "no_memo fib(7) GF"
    (eval progGF "fib" [.field 7]) (.ok (.field 13))
  let sys ← match Circuit.compile progGF with
    | .ok s => pure s
    | .error err => throw (IO.userError s!"no_memo Circuit.compile failed: {repr err}")
  checkEqual "no_memo system.noMemoize" sys.noMemoize true
  for chip in sys.chips do
    check chip.wellFormed s!"no_memo chip '{chip.name}' not wellFormed"
    checkEqual s!"no_memo usesFixedActiveReceive for '{chip.name}'"
      (sys.usesFixedActiveReceive chip) true
  let bc ← IO.ofExcept (compileBytecode progGF ["sum_to", "fib"])
  checkEqual "no_memo bc.noMemoize" bc.noMemoize true
  checkEqual "no_memo bytecode version is 3" (mutBytecodeVersion bc) 3
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let encode (x : GF) : Nat := x.val
  let ixaBytes ← IO.ofExcept (encodeProgramBytes bc modulus encode)
  checkEqual "no_memo .ixa package magic"
    (ixaBytes.extract 0 8).toList Aiur.Artifact.packageMagic.toList
  checkEqual "no_memo .ixa program version byte (v3)" (ixaBytes.get! 9) 3
  let jsonStr ← IO.ofExcept (toJsonString bc modulus encode)
  let parsedJson ← IO.ofExcept (Lean.Json.parse jsonStr)
  let versionJson ← IO.ofExcept (parsedJson.getObjVal? "version")
  checkEqual "no_memo JSON version is 3" versionJson.compress "3"
  let hasSubstr (needle : String) : Bool := (jsonStr.splitOn needle).length > 1
  check (hasSubstr "\"no_memoize\":true") "no_memo JSON missing no_memoize:true"

private def runSliceTests : IO Unit := do
  checkEqual "slice typecheck" (typecheck sliceEmbedded) (.ok ())
  let decRat : MutNatDecoder Rat := MutNatDecoder.ofBounded 64
  let decGF : MutNatDecoder GF := MutNatDecoder.ofBounded 64
  let progRat := sliceEmbedded.toField Rat
  let progGF := sliceEmbedded.toField GF

  checkEqual "slice_basic Rat"
    (eval progRat "slice_basic" [.field 3, .field 10] 1024 MutHintProvider.unavailable decRat)
    (.ok (.tuple [.field 4, .field 2, .field 10, .field 13]))
  checkEqual "slice_basic GF"
    (eval progGF "slice_basic" [.field 3, .field 10] 1024 MutHintProvider.unavailable decGF)
    (.ok (.tuple [.field 4, .field 2, .field 10, .field 13]))
  checkEqual "slice_basic store Rat"
    (run progRat "slice_basic" [.field 3, .field 10] 1024 MutHintProvider.unavailable decRat)
    (.ok (.tuple [.field 4, .field 2, .field 10, .field 13],
      ([], [.field 3, .field 10, .field 13, .field 3])))
  checkEqual "slice_pure_helper Rat"
    (eval progRat "slice_pure_helper" [.field 9] 1024 MutHintProvider.unavailable decRat)
    (.ok (.field 4))
  checkEqual "slice_pairs multi-word Rat"
    (eval progRat "slice_pairs" [.field 1, .field 2] 1024 MutHintProvider.unavailable decRat)
    (.ok (.tuple [.field 11, .field 22, .field 1]))
  checkEqual "slice_pairs multi-word GF"
    (eval progGF "slice_pairs" [.field 1, .field 2] 1024 MutHintProvider.unavailable decGF)
    (.ok (.tuple [.field 11, .field 22, .field 1]))
  checkEqual "slice_empty_ok Rat"
    (eval progRat "slice_empty_ok" [] 1024 MutHintProvider.unavailable decRat)
    (.ok (.tuple [.field 0, .field 0]))
  checkEqual "slice_empty_ok leaves RAM empty"
    (run progRat "slice_empty_ok" [] 1024 MutHintProvider.unavailable decRat)
    (.ok (.tuple [.field 0, .field 0], ([], [])))
  checkEqual "slice_empty_read OOB rejected"
    (eval progRat "slice_empty_read" [] 1024 MutHintProvider.unavailable decRat)
    (.error (.sliceBoundsExceeded 0 0))
  checkEqual "slice_oob_read rejected"
    (eval progRat "slice_oob_read" [] 1024 MutHintProvider.unavailable decRat)
    (.error (.sliceBoundsExceeded 2 2))
  checkEqual "slice_oob_write rejected"
    (eval progRat "slice_oob_write" [] 1024 MutHintProvider.unavailable decRat)
    (.error (.sliceBoundsExceeded 2 2))
  checkEqual "slice_oob_sub rejected"
    (eval progRat "slice_oob_sub" [] 1024 MutHintProvider.unavailable decRat)
    (.error (.sliceBoundsExceeded 4 3))

  let sys ← match Circuit.compile progGF with
    | .ok s => pure s
    | .error err => throw (IO.userError s!"slice Circuit.compile failed: {repr err}")
  for chip in sys.chips do
    check chip.wellFormed s!"slice chip '{chip.name}' not wellFormed"
  let names := sys.chips.map (·.name)
  let callableId (name : String) : Nat := names.idxOf name
  let lowered := MultiStark.lowerMutSystem callableId sys [] [1, 2] [1, 2]
  -- Expect: function chips + 2 ALLOC + 2 RAM_FINAL + 2 SLICE_INIT + 1 RANGE16.
  checkEqual "slice lowerMutSystem circuit count" lowered.length (sys.chips.length + 7)
  let compiled := MultiStark.lowerMutSystemCompiled callableId sys [] [1, 2] [1, 2]
  checkEqual "slice lowerMutSystemCompiled circuit count" compiled.length lowered.length
  for c in compiled do
    check (c.mainWidth > 0) s!"slice compiled circuit '{c.name}' has zero mainWidth"

  let bc ← IO.ofExcept (compileBytecode progGF
    ["slice_basic", "slice_pure_helper", "slice_pairs", "slice_empty_ok"])
  checkEqual "slice bytecode version is 3" (mutBytecodeVersion bc) 3
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let encode (x : GF) : Nat := x.val
  let ixaBytes ← IO.ofExcept (encodeProgramBytes bc modulus encode)
  checkEqual "slice .ixa package magic"
    (ixaBytes.extract 0 8).toList Aiur.Artifact.packageMagic.toList
  checkEqual "slice .ixa program version byte (v3)" (ixaBytes.get! 9) 3
  let jsonStr ← IO.ofExcept (toJsonString bc modulus encode)
  let parsedJson ← IO.ofExcept (Lean.Json.parse jsonStr)
  let versionJson ← IO.ofExcept (parsedJson.getObjVal? "version")
  checkEqual "slice JSON version is 3" versionJson.compress "3"
  let hasSubstr (needle : String) : Bool := (jsonStr.splitOn needle).length > 1
  check (hasSubstr "\"kind\":\"mut_slice\"") "slice JSON missing mut_slice type"
  check (hasSubstr "\"op\":\"alloc_slice\"") "slice JSON missing alloc_slice opcode"
  check (hasSubstr "\"op\":\"slice_len\"") "slice JSON missing slice_len opcode"
  check (hasSubstr "\"op\":\"slice_read\"") "slice JSON missing slice_read opcode"
  check (hasSubstr "\"op\":\"slice_write\"") "slice JSON missing slice_write opcode"
  check (hasSubstr "\"op\":\"slice_sub\"") "slice JSON missing slice_sub opcode"

private def runCircuitAndMultiStarkTests : IO Unit := do
  let progGF := sampleEmbedded.toField GF
  let system ← match Circuit.compile progGF with
    | .ok sys => pure sys
    | .error err => throw (IO.userError s!"Circuit.compile failed: {repr err}")
  checkEqual "compiled chip count" system.chips.length sampleEmbedded.functions.length
  checkEqual "sample system.noMemoize" system.noMemoize false
  for chip in system.chips do
    check chip.wellFormed s!"chip '{chip.name}' is not wellFormed"
    checkEqual s!"usesFixedActiveReceive for '{chip.name}'"
      (system.usesFixedActiveReceive chip) (chip.isMutable || system.noMemoize)
    if chip.isMutable then
      check (chip.tIn.isSome && chip.tOut.isSome)
        s!"mutable chip '{chip.name}' missing timing columns"
    else
      check (chip.tIn.isNone && chip.tOut.isNone && chip.ramOps.isEmpty)
        s!"pure chip '{chip.name}' unexpectedly has timing or RAM ops"
  let names := system.chips.map (·.name)
  let callableId (name : String) : Nat := names.idxOf name
  let lowered := MultiStark.lowerMutSystem callableId system [2] [1]
  -- Expect: function chips + 1 ROM width + 1 ALLOC width + 1 RAM_FINAL width + 1 RANGE16 chip.
  checkEqual "lowerMutSystem circuit count" lowered.length (system.chips.length + 4)
  let compiled := MultiStark.lowerMutSystemCompiled callableId system [2] [1]
  checkEqual "lowerMutSystemCompiled circuit count" compiled.length lowered.length
  for c in compiled do
    check (c.mainWidth > 0) s!"compiled circuit '{c.name}' has zero mainWidth"

private def runBytecodeAndExportTests : IO Unit := do
  let progGF := sampleEmbedded.toField GF
  let entries := ["counter_swap", "alloc_identity", "accum_loop", "mixed_rom_ram",
    "bump_once", "double", "fast_inc"]
  let bc ← IO.ofExcept (compileBytecode progGF entries)
  checkEqual "bytecode function count" bc.functions.length sampleEmbedded.functions.length
  checkEqual "mutable bytecode version is 3" (mutBytecodeVersion bc) 3
  checkEqual "sample bc.noMemoize" bc.noMemoize false
  let flagOf (name : String) : IO UInt8 := do
    match bc.functions.find? (·.name == name) with
    | some f => pure (mutFunctionFlags f)
    | none => throw (IO.userError s!"missing compiled function '{name}'")
  checkEqual "flags pure" (← flagOf "double") 0
  checkEqual "flags mutable" (← flagOf "counter_swap") 1
  checkEqual "flags pure fast_inc" (← flagOf "fast_inc") 0
  checkEqual "flags mutable bump_once" (← flagOf "bump_once") 1

  let pureBc ← IO.ofExcept (compileBytecode (pureMemoOnly.toField GF) ["id"])
  checkEqual "pure memoized bytecode version is 2" (mutBytecodeVersion pureBc) 2

  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let encode (x : GF) : Nat := x.val
  let ixaBytes ← IO.ofExcept (encodeProgramBytes bc modulus encode)
  check (ixaBytes.size > 10) "encoded .ixa package is unexpectedly small"
  checkEqual ".ixa package magic"
    (ixaBytes.extract 0 8).toList Aiur.Artifact.packageMagic.toList
  checkEqual ".ixa formatVersion byte" (ixaBytes.get! 8) 2
  checkEqual ".ixa program version byte (v3)" (ixaBytes.get! 9) 3

  let pureIxaBytes ← IO.ofExcept (encodeProgramBytes pureBc modulus encode)
  checkEqual "pure .ixa package magic"
    (pureIxaBytes.extract 0 8).toList Aiur.Artifact.packageMagic.toList
  checkEqual "pure .ixa program version byte (v2)" (pureIxaBytes.get! 9) 2

  let jsonStr ← IO.ofExcept (toJsonString bc modulus encode)
  let parsedJson ← IO.ofExcept (Lean.Json.parse jsonStr)
  let versionJson ← IO.ofExcept (parsedJson.getObjVal? "version")
  checkEqual "JSON version is 3" versionJson.compress "3"
  let modulusJson ← IO.ofExcept (parsedJson.getObjVal? "modulus")
  checkEqual "JSON modulus" modulusJson.compress (toString modulus)
  let hasSubstr (needle : String) : Bool := (jsonStr.splitOn needle).length > 1
  check (hasSubstr "\"is_mutable\":true") "JSON missing is_mutable flag"
  check (hasSubstr "\"op\":\"alloc\"") "JSON missing alloc opcode"
  check (hasSubstr "\"op\":\"read\"") "JSON missing read opcode"
  check (hasSubstr "\"op\":\"write\"") "JSON missing write opcode"
  check (hasSubstr "\"op\":\"mut_ptr_eq\"") "JSON missing mut_ptr_eq opcode"
  check (hasSubstr "\"kind\":\"mut_ptr\"") "JSON missing mut_ptr type"

def run : IO Unit := do
  for (label, actual, expected) in evalTestsRat do
    checkEqual label actual expected
  runStoreTests
  runGoldilocksTests
  runNoMemoTests
  runSliceTests
  runCircuitAndMultiStarkTests
  runBytecodeAndExportTests
  IO.println s!"Passed {evalTestsRat.length} Mutable Aiur evaluation checks plus store, Goldilocks, no_memo, MutSlice, circuit, Multi-STARK, and .ixa/JSON export suites."

end AiurMutableTests
