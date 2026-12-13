import IxCCAiur.Backward
import Aiur.Generic.LawfulBEq

/-! # The world hypothesis, checked

`Backward.LoweredWorld P prog world` says three things about the Aiur source
a lowered program is evaluated in: `prog` is `lowerProgram P`; the `UInt64`
library's contracts hold in `world`; and every function of `prog` is bound in
`world` under `Prog::<name>` with its qualified body. `Backward` and
`Compose` take it as a hypothesis.

Here it follows from a Boolean evaluated on the prepared source
(`checkWorld`, with `loweredWorld_of_check`):

* `checkTables`: the three `UInt8` maps are tables and not functions, each
  reads the two tables it should, and the five tables have the rows the
  contracts are proved from (`Gadgets.U8TablesMatch`);
* `Gadgets.checkU64Functions`: the seventeen `UInt8`/`UInt64` functions the
  contracts are proved about are in the source with exactly the bodies the
  proofs invert, and `UInt8::BYTE_0` is the literal `0`
  (`Gadgets.U64LibraryWorld`);
* `checkFunctions`: every lowered function is in the source under its
  qualified name, without type parameters, with the same parameter names and
  with the body `Lower.qualifyExprF` predicts.

The comparisons of bodies are `==` on `Aiur.Generic.Expr`, which is equality
(`Aiur/Aiur/Generic/LawfulBEq.lean`). The driver evaluates `checkWorld` on
what `Aiur.Modules.prepare` returns before it writes a package
(`IxCCAiur.Main`), so the hypothesis is a computed fact about each program
that is proved, not an assumption about the linker and the elaborator. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.World

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets IxCC.AiurBackend.Backward

variable {F : Type} [Field F] [DecidableEq F]

/-! ## The `UInt8` tables -/

/-- `name` is not a function of the source (so a call of it is a table lookup). -/
def checkNoFunction (s : Generic.Source F) (name : String) : Bool :=
  (s.program.sourceFunction? name).isNone

/-- The static map `name` reads table `input` and answers from table `output`. -/
def checkMap (s : Generic.Source F) (name input output : String) : Bool :=
  match s.tables.findMap? name with
  | some m => decide (m.input = input) && decide (m.output = output)
  | none => false

/-- The static table `name` has exactly the rows `rows`. -/
def checkTable (s : Generic.Source F) (name : String) (rows : List (Constant F)) : Bool :=
  match s.tables.findTable? name with
  | some t => decide (t.rows = rows)
  | none => false

/-- The three `UInt8` maps and their five tables are the ones
`Gadgets.u8MapSpec_of_source` reads (`Gadgets.U8TablesMatch`). -/
def checkTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_xor" &&
  checkNoFunction s "UInt8::raw_sum_byte" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_xor" "UInt8::pair_inputs" "UInt8::pair_xors" &&
  checkMap s "UInt8::raw_sum_byte" "UInt8::sum_inputs" "UInt8::sum_bytes" &&
  checkTable s "UInt8::pair_inputs"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun (a, b) => .tuple [.field (a : F), .field (b : F)]) &&
  checkTable s "UInt8::pair_units"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun _ => .tuple []) &&
  checkTable s "UInt8::pair_xors"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun (a, b) => .field ((Nat.xor a b : Nat) : F)) &&
  checkTable s "UInt8::sum_inputs"
    ((Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : F)]) &&
  checkTable s "UInt8::sum_bytes"
    ((Carry.rows 256 768).map fun (_, b) => .field (b : F))

/-! ## The lowered functions -/

/-- The lowered function `g` is in the source as `Prog::<name>`, without type
parameters, with `g`'s parameter names and its qualified body. -/
def checkFunction (s : Generic.Source F) (g : Fn) : Bool :=
  match s.program.findFunction? (qualified g.name) with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == g.params.map Prod.fst) &&
      (f.body == qualifyExprF F g.body)
  | none => false

/-- Every function of the lowered program passes `checkFunction`. -/
def checkFunctions (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.functions.all (checkFunction s)

/-- The lowered functions that fail `checkFunction` (for a report; empty
exactly when `checkFunctions` holds). -/
def failing (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : List String :=
  (prog.functions.filter fun g => !checkFunction s g).map (·.name)

/-- **The world check**: the tables, the library's functions and the lowered
functions. -/
def checkWorld (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  checkTables s && checkU64Functions s && checkFunctions s prog

/-! ## Soundness of the checks -/

omit [Field F] in
theorem checkNoFunction_sound {s : Generic.Source F} {name : String}
    (h : checkNoFunction s name = true) : s.program.sourceFunction? name = none :=
  Option.isNone_iff_eq_none.mp h

omit [Field F] in
theorem checkMap_sound {s : Generic.Source F} {name input output : String}
    (h : checkMap s name input output = true) :
    ∃ m, s.tables.findMap? name = some m ∧ m.input = input ∧ m.output = output := by
  unfold checkMap at h
  cases hm : s.tables.findMap? name with
  | none => rw [hm] at h; simp at h
  | some m =>
    rw [hm] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨m, rfl, h.1, h.2⟩

omit [Field F] in
theorem checkTable_sound {s : Generic.Source F} {name : String} {rows : List (Constant F)}
    (h : checkTable s name rows = true) :
    ∃ t, s.tables.findTable? name = some t ∧ t.rows = rows := by
  unfold checkTable at h
  cases ht : s.tables.findTable? name with
  | none => rw [ht] at h; simp at h
  | some t =>
    rw [ht] at h
    simp only [decide_eq_true_eq] at h
    exact ⟨t, rfl, h⟩

/-- **The table check is sound**: a source that passes it has the tables the
`UInt8` map contracts are proved from. -/
theorem u8TablesMatch_of_check {s : Generic.Source F} (h : checkTables s = true) :
    U8TablesMatch s := by
  simp only [checkTables, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact
    { noFn_range_pair := checkNoFunction_sound h1
      noFn_raw_xor := checkNoFunction_sound h2
      noFn_raw_sum_byte := checkNoFunction_sound h3
      map_range_pair := checkMap_sound h4
      map_raw_xor := checkMap_sound h5
      map_raw_sum_byte := checkMap_sound h6
      tbl_pair_inputs := checkTable_sound h7
      tbl_pair_units := checkTable_sound h8
      tbl_pair_xors := checkTable_sound h9
      tbl_sum_inputs := checkTable_sound h10
      tbl_sum_bytes := checkTable_sound h11 }

omit [Field F] in
/-- One conjunct of `Gadgets.checkU64Functions`: a function found in the
source with no type parameters, the given parameter names and the given body
is bound so in the source's world. The body comparison is `==` on
`Aiur.Generic.Expr`, which is equality (`Aiur.Generic.LawfulBEq`). -/
theorem worldHasFn_of_check (s : Generic.Source F) {name : String} {params : List String}
    {body : Aiur.Generic.Expr F} (hname : name.toList.head? ≠ some '$')
    (h : (match s.program.findFunction? name with
          | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == params) && (f.body == body)
          | none => false) = true) :
    WorldHasFn s.world name params body := by
  cases hf : s.program.findFunction? name with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    have hw := worldHasFn_of_findFunction? s hname hf h.1.1
    rw [h.1.2, h.2] at hw
    exact hw

/-- A library name does not begin with `$` (the marker of an instantiated
symbol, `Aiur.Generic.Instance.ofSymbol`). -/
local macro "library_name" : tactic => `(tactic| first | decide | simp)

/-- **The library check is sound**: a source with the `UInt8` tables that
passes `Gadgets.checkU64Functions` is a `Gadgets.U64LibraryWorld`, the
hypothesis the `UInt64` contracts are proved under. -/
theorem u64LibraryWorld_of_check (s : Generic.Source F) (tables : U8TablesMatch s)
    (h : checkU64Functions s = true) : U64LibraryWorld s.world := by
  simp only [checkU64Functions, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  have byte0 : s.world.constant "UInt8::BYTE_0" .field = .ok (.literal (0 : F)) := by
    cases hc : elaborateConst s.program "UInt8::BYTE_0" .field with
    | error e => rw [hc] at h0; simp at h0
    | ok p =>
      rw [hc] at h0
      simp only [beq_iff_eq] at h0
      simp [Generic.Source.world, sourceWorld, hc, h0, Except.mapError]
  exact
    { maps := u8MapSpec_of_source s tables
      constDepth_pos := Nat.succ_pos _
      const_byte0 := byte0
      u8_to_field := worldHasFn_of_check s (by library_name) h1
      u8_from_fields := worldHasFn_of_check s (by library_name) h2
      u8_split_sum := worldHasFn_of_check s (by library_name) h3
      u8_raw_and := worldHasFn_of_check s (by library_name) h4
      u8_raw_or := worldHasFn_of_check s (by library_name) h5
      u8_and := worldHasFn_of_check s (by library_name) h6
      u8_or := worldHasFn_of_check s (by library_name) h7
      u8_xor := worldHasFn_of_check s (by library_name) h8
      u64_to_field := worldHasFn_of_check s (by library_name) h9
      u64_from_field := worldHasFn_of_check s (by library_name) h10
      u64_is_zero := worldHasFn_of_check s (by library_name) h11
      u64_sub_with_borrow := worldHasFn_of_check s (by library_name) h12
      u64_mul_column := worldHasFn_of_check s (by library_name) h13
      u64_mul := worldHasFn_of_check s (by library_name) h14
      u64_and := worldHasFn_of_check s (by library_name) h15
      u64_or := worldHasFn_of_check s (by library_name) h16
      u64_xor := worldHasFn_of_check s (by library_name) h17 }

theorem checkFunction_sound {s : Generic.Source F} {g : Fn} (h : checkFunction s g = true) :
    ∃ f, s.program.findFunction? (qualified g.name) = some f ∧ f.typeParams = [] ∧
      f.params.map Prod.fst = g.params.map Prod.fst ∧ f.body = qualifyExprF F g.body := by
  unfold checkFunction at h
  cases hf : s.program.findFunction? (qualified g.name) with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨f, rfl, h.1.1, h.1.2, h.2⟩

/-- **The world check is sound.** For a program the lowering accepts, a
prepared source that passes `checkWorld` gives the world hypothesis of the
backward simulation, over any field in which natural numbers below `2^57` are
distinct. -/
theorem loweredWorld_of_check (fc : FieldCompatible F) {P : Fir.Program}
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram P = .ok prog)
    (s : Generic.Source F) (h : checkWorld s prog = true) : LoweredWorld P prog s.world := by
  simp only [checkWorld, Bool.and_eq_true] at h
  obtain ⟨⟨htables, hlibrary⟩, hfunctions⟩ := h
  have tables := u8TablesMatch_of_check htables
  have hall : ∀ g ∈ prog.functions, checkFunction s g = true := List.all_eq_true.mp hfunctions
  exact LoweredWorld.ofSource hlow s
    (U64Contracts.ofLibraryWorld (u64LibraryWorld_of_check s tables hlibrary) fc)
    fun g hg => checkFunction_sound (hall g hg)

/-- `failing` is empty exactly when every lowered function passes (it is what
the driver prints when the check fails). -/
theorem failing_eq_nil_iff (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) :
    failing s prog = [] ↔ checkFunctions s prog = true := by
  simp [failing, checkFunctions, List.filter_eq_nil_iff]

/-! ## Typed World Checks: Core Parameter Types, Return Types & Enum Declarations (`S6-04`)

`checkFunction`, `checkWorld`, and `Gadgets.checkU64Functions` check parameter
*names* and elaborated *bodies*, which suffices for backward simulation
(`WorldHasFn`), because backward simulation inverts an existing `world.prepare`
derivation. Forward simulation, however, must *construct* a `world.prepare`
derivation through `Aiur.Generic.SourceFunction.prepare`, which requires:
1. Exact core parameter types (`f.params.map (fun (n, t) => (n, t.toCore))`),
2. Exact core return types (`f.result.toCore`), and
3. Matching enum declarations in `s.program.enum?` (for `Aiur.Generic.wellFormed`).

Below we provide the typed constructive predicate `WorldHasTypedFn`, computable
typed checkers (`checkTypedFn`, `checkTypedFunction`, `checkTypedFunctions`,
`checkEnumDecl`, `checkEnumDecls`, `checkU64FunctionsTyped`, `checkTypedWorldBase`),
complete soundness and backward-compatibility proofs, and compile-time positive
and negative controls demonstrating the exact `S6-04` gap closed. -/

section TypedChecks

/-- Typed constructive counterpart of `WorldHasFn`, matching
`Aiur.Generic.SourceFunction.prepare` verbatim: `world` prepares non-generic
function `name` on any argument list whose core types match `params.map Prod.snd`
and whose values are `Aiur.Generic.wellFormed enums`. -/
def WorldHasTypedFn (enums : String → Option Aiur.EnumDecl)
    (world : Aiur.Generic.SourceSemantics.World F)
    (name : String) (params : List (String × Aiur.Ty))
    (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args,
    args.map Aiur.Value.type = params.map Prod.snd →
    (args.map (Aiur.Generic.wellFormed enums)).all id = true →
    world.prepare name args = .ok ([], (params.map Prod.fst).zip args, body)

omit [Field F] in
/-- Any non-generic function found in a prepared `Generic.Source` satisfies
`WorldHasTypedFn s.program.enum? s.world` for its core parameter types and body. -/
theorem worldHasTypedFn_of_findFunction? (s : Generic.Source F) {name : String}
    {f : Generic.Function F} {params : List (String × Aiur.Ty)}
    {body : Aiur.Generic.Expr F}
    (hnoDollar : name.toList.head? ≠ some '$')
    (hfind : s.program.findFunction? name = some f)
    (htp : f.typeParams = [])
    (hparams : f.params.map (fun (n, t) => (n, t.toCore)) = params)
    (hbody : f.body = body) :
    WorldHasTypedFn s.program.enum? s.world name params body := by
  intro args hty hwf
  have hsym : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : name.toList with
    | nil => rfl
    | cons c cs =>
      rw [hl] at hnoDollar
      have hc : c ≠ '$' := by simpa using hnoDollar
      simp [hc]
  have hparams' : List.map (fun x => (x.1, x.2.toCore)) f.params = params := by
    simpa using hparams
  have hsf : s.program.sourceFunction? name =
      some { types := [], params := params, body := body } := by
    unfold Program.sourceFunction?
    rw [hsym]
    simp [Except.toOption, hfind, arguments, htp, hparams', hbody,
      pure, Except.pure, bind, Except.bind]
  have hty' : params.map Prod.snd = args.map Aiur.Value.type := hty.symm
  simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare, hty', hwf,
    and_self, ↓reduceIte]

omit [Field F] in
/-- Companion backward `WorldHasFn` extraction under the same hypotheses as
`worldHasTypedFn_of_findFunction?`. -/
theorem worldHasFn_of_findFunction?_typed (s : Generic.Source F) {name : String}
    {f : Generic.Function F} {params : List (String × Aiur.Ty)}
    {body : Aiur.Generic.Expr F}
    (hnoDollar : name.toList.head? ≠ some '$')
    (hfind : s.program.findFunction? name = some f)
    (htp : f.typeParams = [])
    (hparams : f.params.map (fun (n, t) => (n, t.toCore)) = params)
    (hbody : f.body = body) :
    WorldHasFn s.world name (params.map Prod.fst) body := by
  have hw := worldHasFn_of_findFunction? s hnoDollar hfind htp
  have hnames : f.params.map Prod.fst = params.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hparams
    simpa [List.map_map, Function.comp_def] using this
  rw [hnames, hbody] at hw
  exact hw

/-- Core Aiur type corresponding to a lowered `Prog` `Aiur.Generic.Ty` after
module qualification (`Prog::*`) and library type-alias expansion
(`UInt8::U8 = Field`, `UInt8::Parts4 = (Field, Field)`,
`UInt8::Parts7 = (Field, Field)`, `UInt32::U32 = [Field; 4]`,
`UInt32::Compact = Field`, `UInt64::U64 = [Field; 8]`). -/
def qualifyTyToCore : Aiur.Generic.Ty → Aiur.Ty
  | .field => .field
  | .tuple ts => .tuple (ts.map qualifyTyToCore)
  | .array t n => .tuple (List.replicate n (qualifyTyToCore t))
  | .ptr t => .ptr (qualifyTyToCore t)
  | .param nm => .enum ("$param:" ++ nm)
  | .named nm args =>
    if nm == "UInt8::U8" && args.isEmpty then .field
    else if (nm == "UInt8::Parts4" || nm == "UInt8::Parts7") && args.isEmpty then
      .tuple [.field, .field]
    else if nm == "UInt32::U32" && args.isEmpty then .tuple (List.replicate 4 .field)
    else if nm == "UInt32::Compact" && args.isEmpty then .field
    else if nm == "UInt64::U64" && args.isEmpty then .tuple (List.replicate 8 .field)
    else .enum (Instance.symbol ⟨qualifyName nm, args.map qualifyTy⟩)
termination_by t => sizeOf t

/-- Computable typed function checker: verifies non-generic status, exact core
parameter names and types `params`, exact core return type `result`, and exact
elaborated body `body`. -/
def checkTypedFn (s : Generic.Source F) (name : String)
    (params : List (String × Aiur.Ty)) (result : Aiur.Ty)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? name with
  | some f =>
    f.typeParams.isEmpty &&
    (f.params.map (fun (n, t) => (n, t.toCore)) == params) &&
    (f.result.toCore == result) &&
    (f.body == body)
  | none => false

/-- Computable signature-only checker: verifies non-generic status, exact core
parameter names and types `params`, and exact core return type `result`. -/
def checkFnSignature (s : Generic.Source F) (name : String)
    (params : List (String × Aiur.Ty)) (result : Aiur.Ty) : Bool :=
  match s.program.findFunction? name with
  | some f =>
    f.typeParams.isEmpty &&
    (f.params.map (fun (n, t) => (n, t.toCore)) == params) &&
    (f.result.toCore == result)
  | none => false

/-- Typed lowered function checker: verifies `Prog::<g.name>` has no type
parameters, exact qualified/alias-expanded core parameter types, exact core
return type, and exact qualified body `qualifyExprF F g.body`. -/
def checkTypedFunction (s : Generic.Source F) (g : Fn) : Bool :=
  checkTypedFn s (qualified g.name)
    (g.params.map fun (n, t) => (n, qualifyTyToCore t))
    (qualifyTyToCore g.result)
    (qualifyExprF F g.body)

/-- Every function of the lowered program passes `checkTypedFunction`. -/
def checkTypedFunctions (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.functions.all (checkTypedFunction s)

/-- Expected core `Aiur.EnumDecl` of a lowered `Prog` enum declaration `ed`
after module qualification (`Prog::*`) and library alias expansion. -/
def expectedCoreEnumDecl (ed : Aiur.Generic.EnumDecl) : Aiur.EnumDecl :=
  { name := qualified ed.name
    constructors := ed.constructors.map fun c =>
      { name := c.name, fields := c.fields.map qualifyTyToCore } }

/-- Computable enum declaration checker: verifies `ed` is monomorphic and
`s.program.enum? (qualified ed.name)` equals `expectedCoreEnumDecl ed`. -/
def checkEnumDecl (s : Generic.Source F) (ed : Aiur.Generic.EnumDecl) : Bool :=
  ed.typeParams.isEmpty &&
  decide (s.program.enum? (qualified ed.name) = some (expectedCoreEnumDecl ed))

/-- Every enum declaration of the lowered program passes `checkEnumDecl`. -/
def checkEnumDecls (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.enums.all (checkEnumDecl s)

private def u64WordCoreTy : Aiur.Ty := .tuple (List.replicate 8 .field)

/-- Computable typed checker for all `UInt8`/`UInt64` library functions checked
by `Gadgets.checkU64Functions` (the 17 core functions plus
`UInt64::{from_fields, add, eq}`) and `UInt8::BYTE_0`: verifies bodies,
`UInt8::BYTE_0`, core parameter types, and core return types. -/
def checkU64FunctionsTyped (s : Generic.Source F) : Bool :=
  checkU64Functions s &&
  checkFnSignature s "UInt8::to_field" [("byte", .field)] .field &&
  checkFnSignature s "UInt8::from_fields" [("a", .field), ("b", .field)]
    (.tuple [.field, .field]) &&
  checkFnSignature s "UInt8::split_sum" [("sum", .field)]
    (.tuple [.field, .field]) &&
  checkFnSignature s "UInt8::raw_and" [("a", .field), ("b", .field)] .field &&
  checkFnSignature s "UInt8::raw_or" [("a", .field), ("b", .field)] .field &&
  checkFnSignature s "UInt8::and" [("a", .field), ("b", .field)] .field &&
  checkFnSignature s "UInt8::or" [("a", .field), ("b", .field)] .field &&
  checkFnSignature s "UInt8::xor" [("a", .field), ("b", .field)] .field &&
  checkFnSignature s "UInt64::to_field" [("x", u64WordCoreTy)] .field &&
  checkFnSignature s "UInt64::from_field" [("value", .field)] u64WordCoreTy &&
  checkFnSignature s "UInt64::is_zero" [("x", u64WordCoreTy)] .field &&
  checkFnSignature s "UInt64::sub_with_borrow" [("a", u64WordCoreTy), ("b", u64WordCoreTy)]
    (.tuple [u64WordCoreTy, .field]) &&
  checkFnSignature s "UInt64::mul_column" [("x", .field)]
    (.tuple [.tuple [.field, .field], .tuple [.field, .field, .field]]) &&
  checkFnSignature s "UInt64::mul" [("a", u64WordCoreTy), ("b", u64WordCoreTy)]
    (.tuple [u64WordCoreTy, u64WordCoreTy]) &&
  checkFnSignature s "UInt64::and" [("a", u64WordCoreTy), ("b", u64WordCoreTy)] u64WordCoreTy &&
  checkFnSignature s "UInt64::or" [("a", u64WordCoreTy), ("b", u64WordCoreTy)] u64WordCoreTy &&
  checkFnSignature s "UInt64::xor" [("a", u64WordCoreTy), ("b", u64WordCoreTy)] u64WordCoreTy &&
  checkFnSignature s "UInt64::from_fields" [("raw", u64WordCoreTy)] u64WordCoreTy &&
  checkFnSignature s "UInt64::add" [("a", u64WordCoreTy), ("b", u64WordCoreTy)]
    (.tuple [u64WordCoreTy, .field]) &&
  checkFnSignature s "UInt64::eq" [("a", u64WordCoreTy), ("b", u64WordCoreTy)] .field

/-- **Typed base world check**: tables, typed `UInt8`/`UInt64` library checks,
enum declarations, and typed lowered function checks. -/
def checkTypedWorldBase (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  checkTables s && checkU64FunctionsTyped s && checkEnumDecls s prog && checkTypedFunctions s prog

/-! ### Soundness & Backward-Compatibility Proofs -/

theorem qualified_noDollar (nm : String) : (qualified nm).toList.head? ≠ some '$' := by
  simp [qualified, moduleName]

omit [Field F] in
theorem checkTypedFn_sound {s : Generic.Source F} {name : String}
    {params : List (String × Aiur.Ty)} {result : Aiur.Ty} {body : Aiur.Generic.Expr F}
    (h : checkTypedFn s name params result body = true) :
    ∃ f, s.program.findFunction? name = some f ∧
      f.typeParams = [] ∧
      f.params.map (fun (n, t) => (n, t.toCore)) = params ∧
      f.result.toCore = result ∧
      f.body = body := by
  unfold checkTypedFn at h
  cases hf : s.program.findFunction? name with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨f, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

omit [Field F] in
theorem checkFnSignature_sound {s : Generic.Source F} {name : String}
    {params : List (String × Aiur.Ty)} {result : Aiur.Ty}
    (h : checkFnSignature s name params result = true) :
    ∃ f, s.program.findFunction? name = some f ∧
      f.typeParams = [] ∧
      f.params.map (fun (n, t) => (n, t.toCore)) = params ∧
      f.result.toCore = result := by
  unfold checkFnSignature at h
  cases hf : s.program.findFunction? name with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨f, rfl, h.1.1, h.1.2, h.2⟩

omit [Field F] in
theorem worldHasTypedFn_of_checkTypedFn {s : Generic.Source F} {name : String}
    {params : List (String × Aiur.Ty)} {result : Aiur.Ty} {body : Aiur.Generic.Expr F}
    (hnoDollar : name.toList.head? ≠ some '$')
    (h : checkTypedFn s name params result body = true) :
    WorldHasTypedFn s.program.enum? s.world name params body := by
  obtain ⟨f, hf, htp, hparams, _, hbody⟩ := checkTypedFn_sound h
  exact worldHasTypedFn_of_findFunction? s hnoDollar hf htp hparams hbody

omit [Field F] in
theorem worldHasFn_of_checkTypedFn {s : Generic.Source F} {name : String}
    {params : List (String × Aiur.Ty)} {result : Aiur.Ty} {body : Aiur.Generic.Expr F}
    (hnoDollar : name.toList.head? ≠ some '$')
    (h : checkTypedFn s name params result body = true) :
    WorldHasFn s.world name (params.map Prod.fst) body := by
  obtain ⟨f, hf, htp, hparams, _, hbody⟩ := checkTypedFn_sound h
  exact worldHasFn_of_findFunction?_typed s hnoDollar hf htp hparams hbody

omit [Field F] in
/-- Any function passing `checkTypedFn` also passes the legacy untyped
name-and-body check used by `checkU32Functions` / `checkU64Functions`. -/
theorem checkTypedFn_implies_legacy {s : Generic.Source F} {name : String}
    {params : List (String × Aiur.Ty)} {result : Aiur.Ty} {body : Aiur.Generic.Expr F}
    (h : checkTypedFn s name params result body = true) :
    (match s.program.findFunction? name with
     | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == params.map Prod.fst) && (f.body == body)
     | none => false) = true := by
  obtain ⟨f, hf, htp, hparams, _, hbody⟩ := checkTypedFn_sound h
  have hnames : f.params.map Prod.fst = params.map Prod.fst := by
    have h1 := congrArg (List.map Prod.fst) hparams
    simpa [List.map_map, Function.comp_def] using h1
  rw [hf]
  simp [htp, hnames, hbody]

theorem checkTypedFunction_sound {s : Generic.Source F} {g : Fn}
    (h : checkTypedFunction s g = true) :
    ∃ f, s.program.findFunction? (qualified g.name) = some f ∧
      f.typeParams = [] ∧
      f.params.map (fun (n, t) => (n, t.toCore)) =
        g.params.map (fun (n, t) => (n, qualifyTyToCore t)) ∧
      f.result.toCore = qualifyTyToCore g.result ∧
      f.body = qualifyExprF F g.body :=
  checkTypedFn_sound h

theorem worldHasTypedFn_of_checkTypedFunction {s : Generic.Source F} {g : Fn}
    (h : checkTypedFunction s g = true) :
    WorldHasTypedFn s.program.enum? s.world (qualified g.name)
      (g.params.map fun (n, t) => (n, qualifyTyToCore t)) (qualifyExprF F g.body) :=
  worldHasTypedFn_of_checkTypedFn (qualified_noDollar g.name) h

theorem checkTypedFunction_implies_checkFunction {s : Generic.Source F} {g : Fn}
    (h : checkTypedFunction s g = true) : checkFunction s g = true := by
  obtain ⟨f, hf, htp, hparams, _, hbody⟩ := checkTypedFunction_sound h
  have hnames : f.params.map Prod.fst = g.params.map Prod.fst := by
    have h1 := congrArg (List.map Prod.fst) hparams
    simpa [List.map_map, Function.comp_def] using h1
  unfold checkFunction
  rw [hf]
  simp [htp, hnames, hbody]

theorem checkTypedFunctions_implies_checkFunctions {s : Generic.Source F}
    {prog : Aiur.Generic.Program Nat}
    (h : checkTypedFunctions s prog = true) : checkFunctions s prog = true := by
  rw [checkFunctions, List.all_eq_true]
  intro g hg
  exact checkTypedFunction_implies_checkFunction (List.all_eq_true.mp h g hg)

omit [Field F] in
theorem checkEnumDecl_sound {s : Generic.Source F} {ed : Aiur.Generic.EnumDecl}
    (h : checkEnumDecl s ed = true) :
    ed.typeParams = [] ∧
    s.program.enum? (qualified ed.name) = some (expectedCoreEnumDecl ed) := by
  unfold checkEnumDecl at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  exact h

omit [Field F] in
theorem checkEnumDecls_sound {s : Generic.Source F} {prog : Aiur.Generic.Program Nat}
    (h : checkEnumDecls s prog = true) :
    ∀ ed ∈ prog.enums,
      ed.typeParams = [] ∧
      s.program.enum? (qualified ed.name) = some (expectedCoreEnumDecl ed) :=
  fun ed hed => checkEnumDecl_sound (List.all_eq_true.mp h ed hed)

theorem checkU64FunctionsTyped_implies_checkU64Functions {s : Generic.Source F}
    (h : checkU64FunctionsTyped s = true) : checkU64Functions s = true := by
  simp only [checkU64FunctionsTyped, Bool.and_eq_true, and_assoc] at h
  exact h.1

theorem checkTypedWorldBase_implies_checkWorld {s : Generic.Source F}
    {prog : Aiur.Generic.Program Nat}
    (h : checkTypedWorldBase s prog = true) : checkWorld s prog = true := by
  simp only [checkTypedWorldBase, checkWorld, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1, checkU64FunctionsTyped_implies_checkU64Functions h.1.1.2⟩,
    checkTypedFunctions_implies_checkFunctions h.2⟩

theorem loweredWorld_of_checkTypedWorldBase (fc : FieldCompatible F) {P : Fir.Program}
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram P = .ok prog)
    (s : Generic.Source F) (h : checkTypedWorldBase s prog = true) :
    LoweredWorld P prog s.world :=
  loweredWorld_of_check fc hlow s (checkTypedWorldBase_implies_checkWorld h)

/-! ### Compile-Time `S6-04` Negative & Positive Controls -/

section S604Controls

private abbrev ctrlF := Aiur.Library.U32.Goldilocks.F

private def ctrlFn : Fn :=
  { name := "f"
    params := [("x", objTy)]
    result := objTy
    body := .var "x" }

private def ctrlObjEnum : Aiur.Generic.EnumDecl :=
  { name := objName
    constructors := [
      { name := "N", fields := [.field] },
      { name := "E", fields := [] },
      { name := "S", fields := [bytesTy] }
    ] }

private def ctrlProg : Aiur.Generic.Program Nat :=
  { functions := [ctrlFn]
    enums := [bytesEnumDecl, ctrlObjEnum] }

private def mkCtrlSource (paramTy resTy : Aiur.Generic.Ty)
    (enums : List Aiur.Generic.EnumDecl) : Generic.Source ctrlF :=
  { program :=
      { functions := [{
          name := "Prog::f"
          params := [("x", paramTy)]
          result := resTy
          body := .var "x" }]
        enums := enums }
    tables := { functions := [] }
    tablesChecked := by rfl }

private def ctrlGoodEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "Prog::Bytes"
      constructors := [
        { name := "Nil", fields := [] },
        { name := "Cons", fields := [.field, .ptr (.named "Prog::Bytes" [])] }
      ] },
    { name := "Prog::Obj"
      constructors := [
        { name := "N", fields := [.field] },
        { name := "E", fields := [] },
        { name := "S", fields := [.named "Prog::Bytes" []] }
      ] } ]

private def ctrlGoodSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) (.named "Prog::Obj" []) ctrlGoodEnums

/-- Exact `S6-04` counterexample: `Prog::f` has parameter `("x", .named "WrongEnum" [])`
instead of `("x", .named "Prog::Obj" [])`. Legacy `checkFunction` returns `true`, while
`checkTypedFunction` catches the mismatch and returns `false`. -/
private def ctrlWrongParamSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "WrongEnum" []) (.named "Prog::Obj" []) ctrlGoodEnums

/-- Counterexample with wrong return core type: legacy `checkFunction` returns `true`,
while `checkTypedFunction` returns `false`. -/
private def ctrlWrongResultSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) .field ctrlGoodEnums

/-- Counterexample with missing `Prog::Obj` enum declaration. -/
private def ctrlMissingEnumSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) (.named "Prog::Obj" [])
    [ { name := "Prog::Bytes"
        constructors := [
          { name := "Nil", fields := [] },
          { name := "Cons", fields := [.field, .ptr (.named "Prog::Bytes" [])] }
        ] } ]

/-- Counterexample with altered constructor field type on `Prog::Obj::N`. -/
private def ctrlAlteredEnumSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) (.named "Prog::Obj" [])
    [ { name := "Prog::Bytes"
        constructors := [
          { name := "Nil", fields := [] },
          { name := "Cons", fields := [.field, .ptr (.named "Prog::Bytes" [])] }
        ] },
      { name := "Prog::Obj"
        constructors := [
          { name := "N", fields := [.tuple []] },
          { name := "E", fields := [] },
          { name := "S", fields := [.named "Prog::Bytes" []] }
        ] } ]

-- Positive controls
#guard checkFunction ctrlGoodSource ctrlFn == true
#guard checkTypedFunction ctrlGoodSource ctrlFn == true
#guard checkTypedFunctions ctrlGoodSource ctrlProg == true
#guard checkEnumDecls ctrlGoodSource ctrlProg == true

-- Negative controls demonstrating the exact S6-04 counterexamples
#guard checkFunction ctrlWrongParamSource ctrlFn == true
#guard checkTypedFunction ctrlWrongParamSource ctrlFn == false
#guard checkTypedFunctions ctrlWrongParamSource ctrlProg == false

#guard checkFunction ctrlWrongResultSource ctrlFn == true
#guard checkTypedFunction ctrlWrongResultSource ctrlFn == false

#guard checkEnumDecls ctrlMissingEnumSource ctrlProg == false
#guard checkEnumDecls ctrlAlteredEnumSource ctrlProg == false

/-- Real-pipeline positive control: lowers a concrete `Fir.Program` (`f0(x) = x + 1`)
with `Lower.lowerProgram`, links it against `Aiur.Library.U64.templates`, runs
`Aiur.Modules.prepare`, and checks `checkU64FunctionsTyped`, `checkEnumDecls`, and
`checkTypedFunctions` on the real elaborated source. -/
private def smokeCheckLoweredTypedBase (_ : Unit) : String :=
  let firProg : IxCC.Fir.Program :=
    { funs := IxCC.Src.NatMap.ofList
        [(0, { key := .const 1 []
               params := [(0, .tobj)]
               body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
               vars := 2
               joins := 0 })]
      size := 1
      ctors := []
      exports := [0]
      known := {} }
  match lowerProgram firProg with
  | .error e => s!"lower_error: {e}"
  | .ok prog =>
    let progMod : Aiur.Modules.Program Nat :=
      { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
    let linked : Aiur.Modules.Program ctrlF :=
      (Aiur.Library.U64.templates.append progMod).toField ctrlF
    match Aiur.Modules.prepare linked ["Prog::main0"] with
    | .error e => s!"prepare_error: {e}"
    | .ok prep =>
      let s := prep.environment.source
      let sTamperU64Param : Generic.Source ctrlF :=
        { s with program := { s.program with functions := s.program.functions.map fun f =>
            if f.name == "UInt64::add" then
              { f with params := f.params.map fun (n, t) =>
                  if n == "a" then (n, .field) else (n, t) }
            else f } }
      let sTamperU64Ret : Generic.Source ctrlF :=
        { s with program := { s.program with functions := s.program.functions.map fun f =>
            if f.name == "UInt64::to_field" then { f with result := .tuple [] } else f } }
      if !checkU64FunctionsTyped s then "fail: checkU64FunctionsTyped"
      else if !checkEnumDecls s prog then "fail: checkEnumDecls"
      else if !checkTypedFunctions s prog then "fail: checkTypedFunctions"
      else if !checkU64Functions sTamperU64Param then "fail: tamper U64 param expected legacy true"
      else if checkU64FunctionsTyped sTamperU64Param then "fail: tamper U64 param passed typed"
      else if !checkU64Functions sTamperU64Ret then "fail: tamper U64 ret expected legacy true"
      else if checkU64FunctionsTyped sTamperU64Ret then "fail: tamper U64 ret passed typed"
      else "ok"

#guard smokeCheckLoweredTypedBase () == "ok"

end S604Controls

section AxiomFences

/-- info: 'IxCC.AiurBackend.World.worldHasTypedFn_of_findFunction?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms worldHasTypedFn_of_findFunction?

/-- info: 'IxCC.AiurBackend.World.worldHasTypedFn_of_checkTypedFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms worldHasTypedFn_of_checkTypedFn

/-- info: 'IxCC.AiurBackend.World.checkTypedFunction_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTypedFunction_sound

/-- info: 'IxCC.AiurBackend.World.checkTypedFunction_implies_checkFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTypedFunction_implies_checkFunction

/-- info: 'IxCC.AiurBackend.World.checkEnumDecls_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEnumDecls_sound

/-- info: 'IxCC.AiurBackend.World.checkU64FunctionsTyped_implies_checkU64Functions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkU64FunctionsTyped_implies_checkU64Functions

/-- info: 'IxCC.AiurBackend.World.checkTypedWorldBase_implies_checkWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTypedWorldBase_implies_checkWorld

/-- info: 'IxCC.AiurBackend.World.loweredWorld_of_checkTypedWorldBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredWorld_of_checkTypedWorldBase

end AxiomFences

end TypedChecks

end IxCC.AiurBackend.World
