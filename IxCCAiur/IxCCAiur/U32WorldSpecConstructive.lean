import IxCCAiur.WorldMask
import IxCCAiur.TypedBackwardCore
import IxCCAiur.Peephole

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseDriverBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward (eval_u32_shl eval_u32_mul)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv evalExprN_call_inv)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof

section U32WorldSpecStruct

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Part 5A: Depth-Bounded `U32WorldSpecBounded` & Constructive `EvalFnN` Builders -/

/-- Depth-bounded extension of `InlineFuseProof.U32WorldSpec`: every constructive forward
builder (`*_mk_N`) produces an `EvalFnN` derivation at depth `u32D` (typically a small
constant such as `40`, independent of trace size or inputs). -/
structure U32WorldSpecBounded (world : World F) (u32D : Nat) : Prop extends U32WorldSpec world where
  compact_mk_N : ∀ n w h, isU32Val n w →
    EvalFnN world u32D "UInt32::compact" [w] h (.field (n : F)) h
  compact_field_mk_N : ∀ (x : F) h,
    EvalFnN world u32D "UInt32::compact_field" [.field x] h (.field x) h
  from_fields_mk_N : ∀ n w h, isU32Val n w →
    EvalFnN world u32D "UInt32::from_fields" [w] h w h
  from_field_mk_N : ∀ n w h, isU32Val n w →
    EvalFnN world u32D "UInt32::from_field" [.field (n : F)] h w h
  u32_of_field_mk_N : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
    EvalFnN world u32D (qualified "u32_of_field") [.field (n : F)] h w h
  add_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val ((a + b) % U32.base) wr →
    EvalFnN world u32D "UInt32::add" [wa, wb] h wr h
  sub_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((U32.base + a - b) % U32.base) wr →
    EvalFnN world u32D "UInt32::sub" [wa, wb] h wr h
  xor_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (Nat.xor a b) wr →
    EvalFnN world u32D "UInt32::xor" [wa, wb] h wr h
  or_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a ||| b) wr →
    EvalFnN world u32D "UInt32::or" [wa, wb] h wr h
  shr_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a >>> (b % 32)) wr →
    EvalFnN world u32D (qualified "u32_shr") [wa, wb] h wr h
  shl_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((a <<< (b % 32)) % U32.base) wr →
    EvalFnN world u32D (qualified "u32_shl") [wa, wb] h wr h

/-- Transfer `U32WorldSpecBounded` at the exact same `u32D` across worlds agreeing on
auxiliary tables, non-`"Prog::"` definitions, and `IsFixedHelper` functions. -/
theorem U32WorldSpecBounded.transfer {w0 w' : World F} {fns : List Fn} {u32D : Nat}
    (spec : U32WorldSpecBounded w0 u32D)
    (hLibN : LibSelfContainedN w0)
    (hHelpN : HelpersSelfContainedN w0 fns)
    (haux : SameAuxWorld w' w0)
    (hNonProg : ∀ m a, isProgQName m = false → w'.prepare m a = w0.prepare m a)
    (hFixed : ∀ f ∈ fns, IsFixedHelper f → ∀ a, w'.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) :
    U32WorldSpecBounded w' u32D := by
  have toW' : ∀ nm args h r h', isProgQName nm = false →
      EvalFnN w0 u32D nm args h r h' → EvalFnN w' u32D nm args h r h' :=
    fun nm args h r h' hnp ev =>
      hLibN w0 w' u32D nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg hnp ev
  have hToW' : ∀ nm args h r h',
      (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
       nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
      EvalFnN w0 u32D nm args h r h' → EvalFnN w' u32D nm args h r h' :=
    fun nm args h r h' hnm ev =>
      hHelpN w0 w' u32D nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg
        (fun _ _ _ _ => rfl) hFixed hnm ev
  refine
    { toU32WorldSpec := spec.toU32WorldSpec.transfer
        hLibN.toLibSelfContained hHelpN.toHelpersSelfContained haux hNonProg hFixed
      compact_mk_N := fun n w h hw => toW' _ _ _ _ _ rfl (spec.compact_mk_N n w h hw)
      compact_field_mk_N := fun x h => toW' _ _ _ _ _ rfl (spec.compact_field_mk_N x h)
      from_fields_mk_N := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_fields_mk_N n w h hw)
      from_field_mk_N := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_field_mk_N n w h hw)
      u32_of_field_mk_N := fun n w h hn hw =>
        hToW' _ _ _ _ _ (Or.inl rfl) (spec.u32_of_field_mk_N n w h hn hw)
      add_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.add_mk_N a b wa wb wr h ha hb hr)
      sub_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.sub_mk_N a b wa wb wr h ha hb hr)
      xor_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.xor_mk_N a b wa wb wr h ha hb hr)
      or_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.or_mk_N a b wa wb wr h ha hb hr)
      shr_mk_N := fun a b wa wb wr h ha hb hr =>
        hToW' _ _ _ _ _ (Or.inr (Or.inl rfl)) (spec.shr_mk_N a b wa wb wr h ha hb hr)
      shl_mk_N := fun a b wa wb wr h ha hb hr =>
        hToW' _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (spec.shl_mk_N a b wa wb wr h ha hb hr) }

end U32WorldSpecStruct

/-! ## Section 6: Constructive `U32WorldSpecBounded` Builders & Non-Vacuity (`S4-05`)

Constructs `U32WorldSpecBounded` at the concrete constant call depth `u32SpecDepth = 16`
directly from computable source checks (`checkU32WorldSpec` on real `Aiur.Generic.Source F`,
plus `unfusedWorld` / `unfusedWorldExcept` variants), and establishes compile-time
non-vacuity on a real concrete `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F`
with strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/

section U32WorldSpecConstructive

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Part 6A: Concrete Depth Bound & Computable Checkers -/

/-- Uniform concrete call-depth bound covering all 11 constructive `U32WorldSpecBounded`
forward builders (`u32_shr`/`u32_shl` require depth 12; all library builders ≤ 4). -/
def u32SpecDepth : Nat := 16

/-- Core Aiur type of `UInt32::U32 = [Field; 4]`. -/
def u32CoreTy : Aiur.Ty := .tuple [.field, .field, .field, .field]

/-- Expected elaborated body of `UInt32::expand(word)`. -/
def u32ExpandBody : Aiur.Generic.Expr F :=
  .call "UInt32::from_field" (some []) [.var "word"]

/-- Expected elaborated body of `UInt32::compact_from_field(value)`. -/
def u32CompactFromFieldBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt32::from_field" (some []) [.var "value"]) (.var "value")

/-- Computable typed function check on a prepared `Generic.Source F`: verifies non-generic
status, exact core parameter names & types, and exact elaborated body. -/
def checkFnTyped (s : Generic.Source F) (nm : String)
    (params : List (String × Aiur.Ty)) (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f =>
    f.typeParams.isEmpty &&
    (f.params.map (fun p => (p.1, (p.2.subst []).toCore)) == params) &&
    (f.body == body)
  | none => false

omit [Field F] in
theorem worldHasFn_of_checkFnTyped {s : Generic.Source F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (h : checkFnTyped s nm params body = true) :
    WorldHasFn s.world nm (params.map Prod.fst) body := by
  unfold checkFnTyped at h
  cases hf : s.program.findFunction? nm with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    have hw := worldHasFn_of_findFunction? s hnoDollar hf h.1.1
    have hnames : f.params.map Prod.fst = params.map Prod.fst := by
      have := congrArg (List.map Prod.fst) h.1.2
      simpa [List.map_map, Function.comp_def] using this
    rw [hnames, h.2] at hw
    exact hw

omit [Field F] in
theorem worldProvidesFnTyped_of_checkFnTyped {s : Generic.Source F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (hef : params.all (fun p => isEnumFreeCoreTy p.2) = true)
    (h : checkFnTyped s nm params body = true) :
    WorldProvidesFnTyped s.world nm params body := by
  unfold checkFnTyped at h
  cases hf : s.program.findFunction? nm with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    have hef' : ∀ p ∈ f.params, isEnumFreeCoreTy (p.2.subst []).toCore = true := by
      intro p hp
      have hmem : (p.1, (p.2.subst []).toCore) ∈ params := by
        rw [← h.1.2]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      exact List.all_eq_true.mp hef _ hmem
    have hw := worldProvidesFnTyped_of_findFunction s hnoDollar hf h.1.1 hef'
    rw [h.1.2, h.2] at hw
    exact hw

/-- Expected 65,536-row `pair_inputs` domain pairs `(a, b)` for `a, b < 256`. -/
def u8PairDomain : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

/-- Computable check for the two split-XOR static maps & tables (`raw_xor_split4`,
`raw_xor_split7`, `pair_xor_parts4`, `pair_xor_parts7`) needed for `xor_rotr12` / `xor_rotr7`. -/
def checkU32ExtraTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::raw_xor_split4" &&
  checkNoFunction s "UInt8::raw_xor_split7" &&
  checkMap s "UInt8::raw_xor_split4" "UInt8::pair_inputs" "UInt8::pair_xor_parts4" &&
  checkMap s "UInt8::raw_xor_split7" "UInt8::pair_inputs" "UInt8::pair_xor_parts7" &&
  checkTable s "UInt8::pair_xor_parts4"
    (u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
              .field (((Nat.xor a b % 16) * 16 : Nat) : F)]) &&
  checkTable s "UInt8::pair_xor_parts7"
    (u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
              .field (((Nat.xor a b % 128) * 2 : Nat) : F)])

/-- Computable typed check for the 17 `UInt8`/`UInt32` library functions whose exact
parameter core types and bodies are required by `U32WorldSpecBounded`. -/
def checkU32LibTyped (s : Generic.Source F) : Bool :=
  checkFnTyped s "UInt8::to_field" [("byte", .field)] u8ToFieldExpr &&
  checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr &&
  checkFnTyped s "UInt8::raw_or" [("a", .field), ("b", .field)] u8RawOrExpr &&
  checkFnTyped s "UInt8::or" [("a", .field), ("b", .field)] u8OrExpr &&
  checkFnTyped s "UInt8::xor" [("a", .field), ("b", .field)] u8XorExpr &&
  checkFnTyped s "UInt32::to_bytes" [("word", u32CoreTy)] u32ToBytesBody &&
  checkFnTyped s "UInt32::compact_field" [("word", .field)] u32CompactFieldBody &&
  checkFnTyped s "UInt32::compact" [("word", u32CoreTy)] u32CompactBody &&
  checkFnTyped s "UInt32::from_fields" [("raw", u32CoreTy)] u32FromFieldsBody &&
  checkFnTyped s "UInt32::from_field" [("value", .field)] u32FromFieldBody &&
  checkFnTyped s "UInt32::add" [("a", u32CoreTy), ("b", u32CoreTy)] u32AddBody &&
  checkFnTyped s "UInt32::sub_borrow" [("a", .field), ("b", .field)] u32SubBorrowBody &&
  checkFnTyped s "UInt32::sub" [("a", u32CoreTy), ("b", u32CoreTy)] u32SubBody &&
  checkFnTyped s "UInt32::xor" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::xor") &&
  checkFnTyped s "UInt32::or" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::or") &&
  checkFnTyped s "UInt32::expand" [("word", .field)] u32ExpandBody &&
  checkFnTyped s "UInt32::compact_from_field" [("value", .field)] u32CompactFromFieldBody

/-- Computable typed check for the 12 `Prog::` arithmetic & `UInt32` helper functions
in `s.program` (with `usePair := true`). -/
def checkU32ProgHelpers (s : Generic.Source F) : Bool :=
  checkFnTyped s (qualified "check_u24") [("x", .field)] (qualifyExprF F (checkU24Fn true).body) &&
  checkFnTyped s (qualified "check_u56") [("x", .field)] (qualifyExprF F (checkU56Fn true).body) &&
  checkFnTyped s (qualified "split_32_24") [("x", .field)] (qualifyExprF F (split32_24Fn true).body) &&
  checkFnTyped s (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
    (qualifyExprF F (subBorrow56Fn true).body) &&
  checkFnTyped s (qualified "mul_56") [("x", .field), ("y", .field)] (qualifyExprF F mul56Fn.body) &&
  checkFnTyped s (qualified "divmod_56") [("x", .field), ("y", .field)] (qualifyExprF F divmod56Fn.body) &&
  checkFnTyped s (qualified "pow_56_loop") [("base", .field), ("exp", .field), ("acc", .field)]
    (qualifyExprF F pow56LoopFn.body) &&
  checkFnTyped s (qualified "pow_56") [("base", .field), ("exp", .field)] (qualifyExprF F pow56Fn.body) &&
  checkFnTyped s (qualified "u32_mul") [("a", u32CoreTy), ("b", u32CoreTy)] (qualifyExprF F u32MulFn.body) &&
  checkFnTyped s (qualified "u32_of_field") [("x", .field)] (qualifyExprF F u32OfFieldFn.body) &&
  checkFnTyped s (qualified "u32_shr") [("a", u32CoreTy), ("b", u32CoreTy)] (qualifyExprF F u32ShrFn.body) &&
  checkFnTyped s (qualified "u32_shl") [("a", u32CoreTy), ("b", u32CoreTy)] (qualifyExprF F u32ShlFn.body)

/-- Complete computable check on a prepared `Generic.Source F` guaranteeing
`U32WorldSpecBounded s.world u32SpecDepth` under `FieldCompatible64 F`. -/
def checkU32WorldSpec (s : Generic.Source F) : Bool :=
  checkTypedTier s .u32 &&
  checkU32ExtraTables s &&
  checkU32LibTyped s &&
  checkU32ProgHelpers s

/-- Check that a lowered function list `fns` contains an exact definition matching `h`. -/
def checkHelperFnInList (fns : List Fn) (h : Fn) : Bool :=
  match fns.find? (fun g => g.name == h.name) with
  | some g => (g.params.map Prod.fst == h.params.map Prod.fst) && (g.body == h.body)
  | none => false

/-- Computable check that `fns` contains all 12 `Prog::` arithmetic & `UInt32` helpers
with exact bodies (used to construct `U32WorldSpecBounded` on `unfusedWorld s.world fns`). -/
def checkU32HelpersInFns (fns : List Fn) : Bool :=
  checkHelperFnInList fns (checkU24Fn true) &&
  checkHelperFnInList fns (checkU56Fn true) &&
  checkHelperFnInList fns (split32_24Fn true) &&
  checkHelperFnInList fns (subBorrow56Fn true) &&
  checkHelperFnInList fns mul56Fn &&
  checkHelperFnInList fns divmod56Fn &&
  checkHelperFnInList fns pow56LoopFn &&
  checkHelperFnInList fns pow56Fn &&
  checkHelperFnInList fns u32MulFn &&
  checkHelperFnInList fns u32OfFieldFn &&
  checkHelperFnInList fns u32ShrFn &&
  checkHelperFnInList fns u32ShlFn

/-! ### Part 6B: Hint Typing & Forward/Backward Static Map Lemmas -/

omit [Field F] in
theorem source_typed_array4 (s : Generic.Source F) (b0 b1 b2 b3 : F) :
    s.world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

omit [Field F] in
theorem source_typed_array8 (s : Generic.Source F) (b0 b1 b2 b3 b4 b5 b6 b7 : F) :
    s.world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

omit [Field F] in
theorem source_typed_tuple2 (s : Generic.Source F) (a b : F) :
    s.world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore
      (.tuple [.field a, .field b]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

private theorem mem_u8PairDomain {a b : Nat} (ha : a < 256) (hb : b < 256) :
    (a, b) ∈ u8PairDomain := by
  simp only [u8PairDomain, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, b, hb, rfl⟩

private theorem mem_zip_map_iff' {α β γ : Type*} {xs : List α} {f : α → β} {g : α → γ}
    {p : β × γ} : p ∈ (xs.map f).zip (xs.map g) ↔ ∃ x ∈ xs, f x = p.1 ∧ g x = p.2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, h1, h2⟩)
      · exact ⟨a, Or.inl rfl, rfl, rfl⟩
      · exact ⟨x, Or.inr hx, h1, h2⟩
    · rintro ⟨x, rfl | hx, h1, h2⟩
      · left; cases p; simp_all
      · exact Or.inr ⟨x, hx, h1, h2⟩

/-- Forward `prepare` for `UInt8::range_pair(a, b)` (`a, b < 256`) from `U8TablesMatch s`. -/
theorem prepare_u8_range_pair_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) :
    s.world.prepare "UInt8::range_pair" [.field (a : F), .field (b : F)] =
      .ok ([], [], .tuple []) := by
  obtain ⟨m, hm, hmIn, hmOut⟩ := tables.map_range_pair
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := tables.tbl_pair_units
  have hmemMap : m ∈ s.tables.maps := List.mem_of_find?_eq_some hm
  have hnameMap : m.name = "UInt8::range_pair" := by simpa using List.find?_some hm
  let entry : MapEntry F := ⟨[.field (a : F), .field (b : F)], .tuple []⟩
  have hrow : entry ∈ s.tables.mapEntries m := by
    rw [Aiur.mapEntry_mem_iff]
    simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows]
    exact mem_zip_map_iff'.mpr ⟨(a, b), mem_u8PairDomain ha hb, rfl, rfl⟩
  have hlook := Aiur.lookupMap_of_entry (A := Nat) s.tablesChecked hmemMap hrow
  rw [hnameMap] at hlook
  have hlook' : lookupMap s.tables "UInt8::range_pair"
      ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.tuple []) := by
    simpa [entry, Constant.toValue, Value.mapAddress] using hlook
  simp [Generic.Source.world, sourceWorld, tables.noFn_range_pair, hlook',
    Generic.constantExpr, bind, Except.bind, pure, Except.pure]

/-- Forward depth-0 derivation of `UInt8::range_pair(a, b)` for `a, b < 256` from
`U8TablesMatch s` and `s.tablesChecked`. -/
theorem evalFnN_u8_range_pair_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN s.world 0 "UInt8::range_pair" [.field (a : F), .field (b : F)] h (.tuple []) h :=
  .intro (prepare_u8_range_pair_source tables ha hb) (.tuple .nil)

/-- Forward `prepare` for `UInt8::raw_xor(a, b)` (`a, b < 256`) from `U8TablesMatch s`. -/
theorem prepare_u8_raw_xor_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) :
    s.world.prepare "UInt8::raw_xor" [.field (a : F), .field (b : F)] =
      .ok ([], [], .literal ((Nat.xor a b : Nat) : F)) := by
  obtain ⟨m, hm, hmIn, hmOut⟩ := tables.map_raw_xor
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := tables.tbl_pair_xors
  have hmemMap : m ∈ s.tables.maps := List.mem_of_find?_eq_some hm
  have hnameMap : m.name = "UInt8::raw_xor" := by simpa using List.find?_some hm
  let entry : MapEntry F := ⟨[.field (a : F), .field (b : F)], .field ((Nat.xor a b : Nat) : F)⟩
  have hrow : entry ∈ s.tables.mapEntries m := by
    rw [Aiur.mapEntry_mem_iff]
    simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows]
    exact mem_zip_map_iff'.mpr ⟨(a, b), mem_u8PairDomain ha hb, rfl, rfl⟩
  have hlook := Aiur.lookupMap_of_entry (A := Nat) s.tablesChecked hmemMap hrow
  rw [hnameMap] at hlook
  have hlook' : lookupMap s.tables "UInt8::raw_xor"
      ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.field ((Nat.xor a b : Nat) : F)) := by
    simpa [entry, Constant.toValue, Value.mapAddress] using hlook
  simp [Generic.Source.world, sourceWorld, tables.noFn_raw_xor, hlook',
    Generic.constantExpr, bind, Except.bind, pure, Except.pure]

/-- Forward depth-0 derivation of `UInt8::raw_xor(a, b)` for `a, b < 256` from
`U8TablesMatch s` and `s.tablesChecked`. -/
theorem evalFnN_u8_raw_xor_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN s.world 0 "UInt8::raw_xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h :=
  .intro (prepare_u8_raw_xor_source tables ha hb) .literal

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_constantExpr' :
    ∀ (c : Constant F), isPlainExpr (Generic.constantExpr c) = true
  | .field _ => by simp [Generic.constantExpr, isPlainExpr]
  | .tuple xs => by
    simp only [Generic.constantExpr, isPlainExpr, Lower.isPlainList_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.tuple.sizeOf_spec]; omega
    exact isPlainExpr_constantExpr' y
  | .construct n ctor xs => by
    simp only [Generic.constantExpr, isPlainExpr, Lower.isPlainList_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.construct n ctor xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.construct.sizeOf_spec]; omega
    exact isPlainExpr_constantExpr' y
  | .ptr _ a => Empty.elim a
termination_by c => sizeOf c

/-- Backward soundness of `UInt8::raw_xor_split4` from `U8TablesMatch` and `checkU32ExtraTables`. -/
theorem eval_u8_raw_xor_split4_source (fc : FieldCompatible64 F) {s : Generic.Source F}
    (tables : U8TablesMatch s) (hextra : checkU32ExtraTables s = true)
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world "UInt8::raw_xor_split4" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                         .field (((Nat.xor a b % 16) * 16 : Nat) : F)] := by
  simp only [checkU32ExtraTables, Bool.and_eq_true, and_assoc] at hextra
  obtain ⟨hNo4, _, hMap4, _, hTbl4, _⟩ := hextra
  have hNoFn := checkNoFunction_sound hNo4
  obtain ⟨m, hm, hmIn, hmOut⟩ := checkMap_sound hMap4
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := checkTable_sound hTbl4
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split4"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows] at hmem
      obtain ⟨⟨a', b'⟩, hab', hkeq, hreq⟩ := mem_zip_map_iff'.mp hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hab'
      obtain ⟨a'', ha'', b'', hb'', hpair⟩ := hab'
      cases hpair
      subst hkeq hreq
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, Value.field.injEq, and_true] at hv
      have haEq : a' = a :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.1
      have hbEq : b' = b :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.2
      subst haEq hbEq
      simp only [Generic.constantExpr, List.map] at body
      obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExpr_tuple2_inv body
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
      exact ⟨rfl, rfl⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split4"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      exact False.elim (no_evalExit_of_plain (isPlainExpr_constantExpr' row) body)

/-- Backward soundness of `UInt8::raw_xor_split7` from `U8TablesMatch` and `checkU32ExtraTables`. -/
theorem eval_u8_raw_xor_split7_source (fc : FieldCompatible64 F) {s : Generic.Source F}
    (tables : U8TablesMatch s) (hextra : checkU32ExtraTables s = true)
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world "UInt8::raw_xor_split7" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                         .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  simp only [checkU32ExtraTables, Bool.and_eq_true, and_assoc] at hextra
  obtain ⟨_, hNo7, _, hMap7, _, hTbl7⟩ := hextra
  have hNoFn := checkNoFunction_sound hNo7
  obtain ⟨m, hm, hmIn, hmOut⟩ := checkMap_sound hMap7
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := checkTable_sound hTbl7
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split7"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows] at hmem
      obtain ⟨⟨a', b'⟩, hab', hkeq, hreq⟩ := mem_zip_map_iff'.mp hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hab'
      obtain ⟨a'', ha'', b'', hb'', hpair⟩ := hab'
      cases hpair
      subst hkeq hreq
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, Value.field.injEq, and_true] at hv
      have haEq : a' = a :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.1
      have hbEq : b' = b :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.2
      subst haEq hbEq
      simp only [Generic.constantExpr, List.map] at body
      obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExpr_tuple2_inv body
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
      exact ⟨rfl, rfl⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split7"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      exact False.elim (no_evalExit_of_plain (isPlainExpr_constantExpr' row) body)

/-! ### Part 6C: Abstract Constructive World & All 11 Bounded `EvalFnN` Builders -/

/-- Minimal typed constructive world interface needed to build all 11 depth-bounded
`EvalFnN` builders of `U32WorldSpecBounded`. Satisfied directly by both `s.world`
and `unfusedWorld` / `unfusedWorldExcept`. -/
structure U32ConstructiveWorld (world : World F) : Prop where
  fc : FieldCompatible64 F
  typed_arr4 : ∀ b0 b1 b2 b3 : F,
    world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3]) = true
  typed_arr8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : F,
    world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]) = true
  typed_tup2 : ∀ a b : F,
    world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore
      (.tuple [.field a, .field b]) = true
  range_pair_mk : ∀ a b : Nat, a < 256 → b < 256 → ∀ h : Heap F,
    EvalFnN world 0 "UInt8::range_pair" [.field (a : F), .field (b : F)] h (.tuple []) h
  raw_xor_mk : ∀ a b : Nat, a < 256 → b < 256 → ∀ h : Heap F,
    EvalFnN world 0 "UInt8::raw_xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h
  p_u8_to_field : WorldProvidesFnTyped world "UInt8::to_field" [("byte", .field)] u8ToFieldExpr
  p_u8_from_fields : WorldProvidesFnTyped world "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr
  p_u8_raw_or : WorldProvidesFnTyped world "UInt8::raw_or" [("a", .field), ("b", .field)] u8RawOrExpr
  p_u8_or : WorldProvidesFnTyped world "UInt8::or" [("a", .field), ("b", .field)] u8OrExpr
  p_u8_xor : WorldProvidesFnTyped world "UInt8::xor" [("a", .field), ("b", .field)] u8XorExpr
  p_u32_to_bytes : WorldProvidesFnTyped world "UInt32::to_bytes" [("word", u32CoreTy)] u32ToBytesBody
  p_u32_compact_field : WorldProvidesFnTyped world "UInt32::compact_field" [("word", .field)] u32CompactFieldBody
  p_u32_compact : WorldProvidesFnTyped world "UInt32::compact" [("word", u32CoreTy)] u32CompactBody
  p_u32_from_fields : WorldProvidesFnTyped world "UInt32::from_fields" [("raw", u32CoreTy)] u32FromFieldsBody
  p_u32_from_field : WorldProvidesFnTyped world "UInt32::from_field" [("value", .field)] u32FromFieldBody
  p_u32_add : WorldProvidesFnTyped world "UInt32::add" [("a", u32CoreTy), ("b", u32CoreTy)] u32AddBody
  p_u32_sub_borrow : WorldProvidesFnTyped world "UInt32::sub_borrow" [("a", .field), ("b", .field)] u32SubBorrowBody
  p_u32_sub : WorldProvidesFnTyped world "UInt32::sub" [("a", u32CoreTy), ("b", u32CoreTy)] u32SubBody
  p_u32_xor : WorldProvidesFnTyped world "UInt32::xor" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::xor")
  p_u32_or : WorldProvidesFnTyped world "UInt32::or" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::or")
  p_check_u24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
    (qualifyExprF F (checkU24Fn true).body)
  p_check_u56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
    (qualifyExprF F (checkU56Fn true).body)
  p_split_32_24 : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
    (qualifyExprF F (split32_24Fn true).body)
  p_sub_borrow_56 : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
    (qualifyExprF F (subBorrow56Fn true).body)
  p_mul_56 : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
    (qualifyExprF F mul56Fn.body)
  p_divmod_56 : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
    (qualifyExprF F divmod56Fn.body)
  p_pow_56_loop : WorldProvidesFnTyped world (qualified "pow_56_loop")
    [("base", .field), ("exp", .field), ("acc", .field)] (qualifyExprF F pow56LoopFn.body)
  p_pow_56 : WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
    (qualifyExprF F pow56Fn.body)
  p_u32_mul : WorldProvidesFnTyped world (qualified "u32_mul") [("a", u32CoreTy), ("b", u32CoreTy)]
    (qualifyExprF F u32MulFn.body)
  p_u32_of_field : WorldProvidesFnTyped world (qualified "u32_of_field") [("x", .field)]
    (qualifyExprF F u32OfFieldFn.body)
  p_u32_shr : WorldProvidesFnTyped world (qualified "u32_shr") [("a", u32CoreTy), ("b", u32CoreTy)]
    (qualifyExprF F u32ShrFn.body)
  p_u32_shl : WorldProvidesFnTyped world (qualified "u32_shl") [("a", u32CoreTy), ("b", u32CoreTy)]
    (qualifyExprF F u32ShlFn.body)

section ConstructiveBuilders

private def byteAtN (k i : Nat) : Nat := (k / 256 ^ i) % 256

private theorem byteAtN_lt (k i : Nat) : byteAtN k i < 256 :=
  Nat.mod_lt _ (by omega)

private theorem byteAtN_eq_zero {k i : Nat} (h : k < 256 ^ i) : byteAtN k i = 0 := by
  unfold byteAtN
  rw [Nat.div_eq_of_lt h]

private def bytes8EnvN (F : Type) [NatCast F] (k : Nat) : Environment F Nat :=
  [("b0", .field (byteAtN k 0 : F)), ("b1", .field (byteAtN k 1 : F)),
   ("b2", .field (byteAtN k 2 : F)), ("b3", .field (byteAtN k 3 : F)),
   ("b4", .field (byteAtN k 4 : F)), ("b5", .field (byteAtN k 5 : F)),
   ("b6", .field (byteAtN k 6 : F)), ("b7", .field (byteAtN k 7 : F))]

private def bytes8ConstN (F : Type) [NatCast F] (k : Nat) : Constant F :=
  .tuple [.field (byteAtN k 0 : F), .field (byteAtN k 1 : F),
          .field (byteAtN k 2 : F), .field (byteAtN k 3 : F),
          .field (byteAtN k 4 : F), .field (byteAtN k 5 : F),
          .field (byteAtN k 6 : F), .field (byteAtN k 7 : F)]

private def u32WordOfNat (F : Type) [NatCast F] (n : Nat) : SourceValue F :=
  .tuple [.field (byteAtN n 0 : F), .field (byteAtN n 1 : F),
          .field (byteAtN n 2 : F), .field (byteAtN n 3 : F)]

omit [DecidableEq F] in
private theorem isU32Val_u32WordOfNat {n : Nat} (hn : n < U32.base) :
    isU32Val n (u32WordOfNat F n) := by
  refine ⟨byteAtN n 0, byteAtN n 1, byteAtN n 2, byteAtN n 3,
    byteAtN_lt n 0, byteAtN_lt n 1, byteAtN_lt n 2, byteAtN_lt n 3, ?_, rfl⟩
  unfold byteAtN U32.pack U32.base at *; omega

private theorem or_pack {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (_ha3 : a3 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (_hb3 : b3 < 256) :
    (U32.pack a0 a1 a2 a3 ||| U32.pack b0 b1 b2 b3) =
      U32.pack (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) := by
  have step : ∀ {x0 y0 x1 y1 : Nat}, x0 < 256 → y0 < 256 →
      ((x0 + 256 * x1) ||| (y0 + 256 * y1)) = (x0 ||| y0) + 256 * (x1 ||| y1) := by
    intro x0 y0 x1 y1 hx0 hy0
    have hlt : (x0 ||| y0) < 2 ^ 8 := TypedWorld.lor_lt_256 hx0 hy0
    apply Nat.eq_of_testBit_eq
    intro i
    have h256 : ∀ z : Nat, 256 * z = z * 2 ^ 8 := fun z => by omega
    rw [Nat.testBit_or, h256 x1, h256 y1, h256 (x1 ||| y1),
      Peephole.testBit_add_mul_two_pow (m := 8) hx0,
      Peephole.testBit_add_mul_two_pow (m := 8) hy0,
      Peephole.testBit_add_mul_two_pow (m := 8) hlt]
    by_cases hi : i < 8
    · simp only [hi, ↓reduceIte]; exact (Nat.testBit_or x0 y0 i).symm
    · simp only [hi, ↓reduceIte]; exact (Nat.testBit_or x1 y1 (i - 8)).symm
  have hrw : ∀ x0 x1 x2 x3 : Nat,
      U32.pack x0 x1 x2 x3 = x0 + 256 * (x1 + 256 * (x2 + 256 * x3)) := by
    intro x0 x1 x2 x3; unfold U32.pack; ring
  rw [hrw a0 a1 a2 a3, hrw b0 b1 b2 b3, hrw, step ha0 hb0, step ha1 hb1, step ha2 hb2]

omit [Field F] in
private theorem matchPat_tuple2 {w : World F} {h : Heap F}
    (x y : String) (vx vy : SourceValue F) :
    w.matchPattern [] h (.tuple [.bind x, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(x, vx), (y, vy)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append]

omit [Field F] in
private theorem matchPat_tuple2_wild1 {w : World F} {h : Heap F}
    (y : String) (vx vy : SourceValue F) :
    w.matchPattern [] h (.tuple [.wildcard, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(y, vy)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.nil_append, List.append_nil]

omit [Field F] in
private theorem matchPat_tuple2_wild2 {w : World F} {h : Heap F}
    (x : String) (vx vy : SourceValue F) :
    w.matchPattern [] h (.tuple [.bind x, .wildcard]) (.tuple [vx, vy]) =
      .ok (some [(x, vx)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.append_nil]

omit [Field F] in
private theorem matchPat_array8 {w : World F} {h : Heap F}
    (n0 n1 n2 n3 n4 n5 n6 n7 : String) (v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F) :
    w.matchPattern [] h
      (.array [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4, .bind n5, .bind n6, .bind n7])
      (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4), (n5, v5), (n6, v6), (n7, v7)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append])

private theorem mkN_let_wild {w : World F} {d : Nat} {loc : Environment F Nat}
    {e b : Aiur.Generic.Expr F} {h : Heap F} {v r : SourceValue F}
    (he : EvalExprN w d [] loc e h v h) (hb : EvalExprN w d [] loc b h r h) :
    EvalExprN w d [] loc (.letValue .wildcard e b) h r h :=
  .letValue (bindings := []) he (by simp [World.matchPattern, matchPatternWith]) hb

private theorem mkN_let_bind {w : World F} {d : Nat} {loc : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {v r : SourceValue F}
    (he : EvalExprN w d [] loc e h v h) (hb : EvalExprN w d [] ((x, v) :: loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.bind x) e b) h r h :=
  .letValue (bindings := [(x, v)]) he (by simp [World.matchPattern, matchPatternWith]) hb

private theorem mkN_let_tuple2 {w : World F} {d : Nat} {loc : Environment F Nat}
    {x y : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {vx vy r : SourceValue F}
    (he : EvalExprN w d [] loc e h (.tuple [vx, vy]) h)
    (hb : EvalExprN w d [] ([(x, vx), (y, vy)] ++ loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.tuple [.bind x, .bind y]) e b) h r h :=
  .letValue (bindings := [(x, vx), (y, vy)]) he (matchPat_tuple2 x y vx vy) hb

private theorem mkN_let_tuple2_wild1 {w : World F} {d : Nat} {loc : Environment F Nat}
    {y : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {vx vy r : SourceValue F}
    (he : EvalExprN w d [] loc e h (.tuple [vx, vy]) h)
    (hb : EvalExprN w d [] ((y, vy) :: loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.tuple [.wildcard, .bind y]) e b) h r h :=
  .letValue (bindings := [(y, vy)]) he (matchPat_tuple2_wild1 y vx vy) hb

private theorem mkN_let_tuple2_wild2 {w : World F} {d : Nat} {loc : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {vx vy r : SourceValue F}
    (he : EvalExprN w d [] loc e h (.tuple [vx, vy]) h)
    (hb : EvalExprN w d [] ((x, vx) :: loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.tuple [.bind x, .wildcard]) e b) h r h :=
  .letValue (bindings := [(x, vx)]) he (matchPat_tuple2_wild2 x vx vy) hb

private theorem mkN_add {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F}
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .add e1 e2) h (.field (a + b)) h :=
  .binary h1 h2 rfl

private theorem mkN_sub {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F}
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .sub e1 e2) h (.field (a - b)) h :=
  .binary h1 h2 rfl

private theorem mkN_mul {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F}
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .mul e1 e2) h (.field (a * b)) h :=
  .binary h1 h2 rfl

private theorem mkN_div {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F} (hb : b ≠ 0)
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .div e1 e2) h (.field (a / b)) h :=
  .binary h1 h2 (by simp [evalBinOp, hb])

private theorem mkN_assertEq_field {w : World F} {d : Nat} {loc : Environment F Nat}
    {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {x y : F}
    (h1 : EvalExprN w d [] loc e1 h (.field x) h)
    (h2 : EvalExprN w d [] loc e2 h (.field y) h)
    (heq : x = y) :
    EvalExprN w d [] loc (.builtin (.assertEq a) [e1, e2]) h (.tuple []) h :=
  .builtin (.cons h1 (.cons h2 .nil))
    (by subst heq; simp [Aiur.Generic.Builtin.apply, Aiur.evalAssertEq, Value.pointerFree])

private theorem mkN_let_bytes8 {w : World F} {d : Nat} {loc : Environment F Nat}
    {keyExpr body : Aiur.Generic.Expr F} {h : Heap F} {kv r : SourceValue F} {n : Nat}
    (htyped : w.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore (bytes8ConstN F n) = true)
    (hkey : EvalExprN w d [] loc keyExpr h kv h)
    (hb : EvalExprN w d [] (bytes8EnvN F n ++ loc) body h r h) :
    EvalExprN w d [] loc
      (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) keyExpr "bytes_le") body) h r h := by
  have hvalEq : ((bytes8ConstN F n).toValue : SourceValue F) =
      .tuple [.field (byteAtN n 0 : F), .field (byteAtN n 1 : F),
              .field (byteAtN n 2 : F), .field (byteAtN n 3 : F),
              .field (byteAtN n 4 : F), .field (byteAtN n 5 : F),
              .field (byteAtN n 6 : F), .field (byteAtN n 7 : F)] := by
    simp [bytes8ConstN, Constant.toValue, Value.mapAddress]
  exact .letValue (hvalEq ▸ EvalExprN.hint hkey htyped)
    (matchPat_array8 "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7" _ _ _ _ _ _ _ _) hb

private theorem mkN_match_lit_hit {w : World F} {d : Nat} {loc : Environment F Nat}
    {scrut e1 e2 : Aiur.Generic.Expr F} {c : F} {h : Heap F} {r : SourceValue F}
    (hs : EvalExprN w d [] loc scrut h (.field c) h)
    (hb : EvalExprN w d [] loc e1 h r h) :
    EvalExprN w d [] loc (.matchValue scrut [(.literal c, e1), (.wildcard, e2)]) h r h := by
  refine .matchValue (bindings := []) hs ?_ hb
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]

private theorem mkN_match_lit_miss {w : World F} {d : Nat} {loc : Environment F Nat}
    {scrut e1 e2 : Aiur.Generic.Expr F} {x c : F} {h : Heap F} {r : SourceValue F}
    (hne : x ≠ c)
    (hs : EvalExprN w d [] loc scrut h (.field x) h)
    (hb : EvalExprN w d [] loc e2 h r h) :
    EvalExprN w d [] loc (.matchValue scrut [(.literal c, e1), (.wildcard, e2)]) h r h := by
  refine .matchValue (bindings := []) hs ?_ hb
  have hne' : c ≠ x := Ne.symm hne
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne']

private theorem mkN_call {w : World F} {d d' : Nat} {loc : Environment F Nat}
    {nm : String} {args : List (Aiur.Generic.Expr F)} {vs : List (SourceValue F)}
    {h : Heap F} {r : SourceValue F}
    (hcal : EvalFnN w d' nm vs h r h)
    (hargs : EvalArgsN w d [] loc args h vs h)
    (hlt : d' < d := by omega) :
    EvalExprN w d [] loc (.call nm (some []) args) h r h :=
  .call hlt hargs (by simpa [instanceName, Instance.symbol] using hcal)

variable {world : World F}

private theorem cw_u8_to_field (cw : U32ConstructiveWorld world) (x : F) (h : Heap F) :
    EvalFnN world 0 "UInt8::to_field" [.field x] h (.field x) h :=
  .intro (cw.p_u8_to_field [.field x] (by simp [Value.type])) (.var (by simp))

private theorem cw_u8_from_fields (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 1 "UInt8::from_fields" [.field (a : F), .field (b : F)] h
      (.tuple [.field (a : F), .field (b : F)]) h := by
  refine .intro (cw.p_u8_from_fields _ (by simp [Value.type])) ?_
  refine mkN_let_wild
    (mkN_call (cw.range_pair_mk a b ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_u8_xor (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 1 "UInt8::xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h := by
  refine .intro (cw.p_u8_xor _ (by simp [Value.type])) ?_
  exact mkN_call (cw.raw_xor_mk a b ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_u8_raw_or (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 1 "UInt8::raw_or" [.field (a : F), .field (b : F)] h
      (.field ((Nat.lor a b : Nat) : F)) h := by
  refine .intro (cw.p_u8_raw_or _ (by simp [Value.type])) ?_
  refine mkN_let_bind
    (mkN_call (cw.raw_xor_mk a b ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  have h2ne : (2 : F) ≠ 0 := cw.fc.toFieldCompatible.two_ne_zero
  have hDivEq : ((a : F) + (b : F) + ((Nat.xor a b : Nat) : F)) / (2 : F) =
      ((Nat.lor a b : Nat) : F) := by
    have hId := congrArg (fun n : Nat => (n : F)) (U8Facts.xor_or_identity a b)
    push_cast at hId
    apply (div_eq_iff h2ne).mpr
    linear_combination -hId
  rw [← hDivEq]
  exact mkN_div h2ne (mkN_add (mkN_add (.var (by simp)) (.var (by simp))) (.var (by simp))) .literal

private theorem cw_u8_or (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 2 "UInt8::or" [.field (a : F), .field (b : F)] h
      (.field ((Nat.lor a b : Nat) : F)) h := by
  refine .intro (cw.p_u8_or _ (by simp [Value.type])) ?_
  exact mkN_call (cw_u8_raw_or cw ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_u32_to_bytes (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 0 "UInt32::to_bytes" [w] h w h := by
  obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
  exact .intro (cw.p_u32_to_bytes _ (by simp [Value.type, u32CoreTy])) (.var (by simp))

/-- Constructive depth-0 builder for `UInt32::compact_field` (`Field -> Field`). -/
theorem cw_compact_field_mkN (cw : U32ConstructiveWorld world) (x : F) (h : Heap F) :
    EvalFnN world 0 "UInt32::compact_field" [.field x] h (.field x) h :=
  .intro (cw.p_u32_compact_field [.field x] (by simp [Value.type])) (.var (by simp))

/-- Constructive depth-1 builder for `UInt32::compact`. -/
theorem cw_compact_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 1 "UInt32::compact" [w] h (.field (n : F)) h := by
  obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
  refine .intro (cw.p_u32_compact _ (by simp [Value.type, u32CoreTy])) ?_
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hvar : EvalExprN world 1 [] [("word", tup)] (.var "word") h tup h := .var (by simp)
  have mkB : ∀ (idx bi : Nat),
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExprN world 1 [] [("word", tup)]
        (.call "UInt8::to_field" (some []) [.index (.var "word") idx]) h (.field (bi : F)) h := by
    intro idx bi hget
    exact mkN_call (cw_u8_to_field cw (bi : F) h)
      (.cons (.index hvar (by simp [tup, projectValue, hget])) .nil)
  refine .binary (.binary (.binary (mkB 0 b0 (by simp))
    (.binary .literal (mkB 1 b1 (by simp)) rfl) rfl)
    (.binary .literal (mkB 2 b2 (by simp)) rfl) rfl)
    (.binary .literal (mkB 3 b3 (by simp)) rfl) ?_
  simp only [evalBinOp, U32.pack, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Constructive depth-2 builder for `UInt32::from_fields`. -/
theorem cw_from_fields_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 2 "UInt32::from_fields" [w] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  refine .intro (cw.p_u32_from_fields _ (by simp [Value.type, u32CoreTy])) ?_
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hraw0 : EvalExprN world 2 [] [("raw", tup)] (.var "raw") h tup h := .var (by simp)
  refine mkN_let_tuple2
    (mkN_call (cw_u8_from_fields cw h0 h1 h)
      (.cons (.index hraw0 (by simp [tup, projectValue]))
        (.cons (.index hraw0 (by simp [tup, projectValue])) .nil))) ?_
  have hraw1 : EvalExprN world 2 []
      ([("b0", .field (b0 : F)), ("b1", .field (b1 : F))] ++ [("raw", tup)])
      (.var "raw") h tup h := .var (by simp)
  refine mkN_let_tuple2
    (mkN_call (cw_u8_from_fields cw h2 h3 h)
      (.cons (.index hraw1 (by simp [tup, projectValue]))
        (.cons (.index hraw1 (by simp [tup, projectValue])) .nil))) ?_
  exact .array (.cons (.var (by simp)) (.cons (.var (by simp))
    (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))

/-- Constructive depth-3 builder for `UInt32::from_field`. -/
theorem cw_from_field_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 3 "UInt32::from_field" [.field (n : F)] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  have hw' : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩
  refine .intro (cw.p_u32_from_field _ (by simp [Value.type])) ?_
  let wit : Constant F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_bind (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (cw.typed_arr4 _ _ _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hw' h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_call (cw_compact_mkN cw hw' h) (.cons (.var (by simp)) .nil))
      (.var (by simp)) rfl) ?_
  exact .var (by simp)

/-- Constructive depth-3 builder for `UInt32::add`. -/
theorem cw_add_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val ((a + b) % U32.base) wr)
    (h : Heap F) :
    EvalFnN world 3 "UInt32::add" [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  have hbLt := isU32Val_lt hb
  have hrLt := isU32Val_lt hr
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, hrEq, rfl⟩ := hr
  have haW : isU32Val (U32.pack a0 a1 a2 a3)
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
    ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  have hrW : isU32Val (U32.pack r0 r1 r2 r3)
      (.tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]) :=
    ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, rfl, rfl⟩
  refine .intro (cw.p_u32_add _ (by simp [Value.type, u32CoreTy])) ?_
  have mkWF : ∀ (vnm : String) (x0 x1 x2 x3 : Nat),
      ([("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
        ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])] :
          Environment F Nat).find? (·.1 == vnm) =
        some (vnm, .tuple [.field (x0 : F), .field (x1 : F), .field (x2 : F), .field (x3 : F)]) →
      EvalExprN world 3 []
        [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
         ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
        (.array [.call "UInt8::to_field" (some []) [.index (.var vnm) 0],
                 .call "UInt8::to_field" (some []) [.index (.var vnm) 1],
                 .call "UInt8::to_field" (some []) [.index (.var vnm) 2],
                 .call "UInt8::to_field" (some []) [.index (.var vnm) 3]]) h
        (.tuple [.field (x0 : F), .field (x1 : F), .field (x2 : F), .field (x3 : F)]) h := by
    intro vnm x0 x1 x2 x3 hlook
    have mkOne : ∀ (idx xi : Nat),
        ([.field (x0 : F), .field (x1 : F), .field (x2 : F), .field (x3 : F)] :
          List (SourceValue F))[idx]? = some (.field (xi : F)) →
        EvalExprN world 3 []
          [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
           ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
          (.call "UInt8::to_field" (some []) [.index (.var vnm) idx]) h (.field (xi : F)) h := by
      intro idx xi hget
      exact mkN_call (cw_u8_to_field cw (xi : F) h)
        (.cons (.index (.var hlook) (by simp [projectValue, hget])) .nil)
    exact .array (.cons (mkOne 0 x0 (by simp)) (.cons (mkOne 1 x1 (by simp))
      (.cons (mkOne 2 x2 (by simp)) (.cons (mkOne 3 x3 (by simp)) .nil))))
  let wit : Constant F := .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_bind
    (hvalEq ▸ EvalExprN.hint
      (.tuple (.cons (mkWF "a" a0 a1 a2 a3 (by simp)) (.cons (mkWF "b" b0 b1 b2 b3 (by simp)) .nil)))
      (cw.typed_arr4 _ _ _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hrW h) (.cons (.var (by simp)) .nil)) ?_
  have hbase : (4294967296 : F) ≠ 0 := by simpa [U32.base] using U32.base_ne_zero cw.fc.toU32Compatible
  let carryF : F :=
    (((U32.pack a0 a1 a2 a3 : Nat) : F) + ((U32.pack b0 b1 b2 b3 : Nat) : F) -
      ((U32.pack r0 r1 r2 r3 : Nat) : F)) / (4294967296 : F)
  refine mkN_let_bind (v := .field carryF)
    (mkN_div hbase
      (mkN_sub
        (mkN_add
          (mkN_call (cw_compact_mkN cw haW h) (.cons (.var (by simp)) .nil))
          (mkN_call (cw_compact_mkN cw hbW h) (.cons (.var (by simp)) .nil)))
        (mkN_call (cw_compact_mkN cw hrW h) (.cons (.var (by simp)) .nil)))
      .literal) ?_
  have hcarry0 : carryF * (carryF - (1 : F)) = (0 : F) := by
    have hchk := (U32.add_words_check_iff cw.fc.toU32Compatible haLt hbLt (hrEq ▸ hrLt)).mpr hrEq.symm
    simpa [carryF, U32.base] using hchk
  refine mkN_let_wild
    (mkN_assertEq_field (mkN_mul (.var (by simp)) (mkN_sub (.var (by simp)) .literal))
      .literal hcarry0) ?_
  exact .var (by simp)

/-- Constructive depth-3 builder for `UInt32::sub_borrow`. -/
theorem cw_sub_borrow_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wr : SourceValue F}
    (haLt : a < U32.base) (hbLt : b < U32.base)
    (hr : isU32Val ((U32.base + a - b) % U32.base) wr) (h : Heap F) :
    ∃ bor : F,
      EvalFnN world 3 "UInt32::sub_borrow" [.field (a : F), .field (b : F)] h
        (.tuple [wr, .field bor]) h := by
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, hrEq, rfl⟩ := hr
  have hrW : isU32Val (U32.pack r0 r1 r2 r3)
      (.tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]) :=
    ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, rfl, rfl⟩
  have hbase : (4294967296 : F) ≠ 0 := by simpa [U32.base] using U32.base_ne_zero cw.fc.toU32Compatible
  let borF : F := (((U32.pack r0 r1 r2 r3 : Nat) : F) + (b : F) - (a : F)) / (4294967296 : F)
  refine ⟨borF, .intro (cw.p_u32_sub_borrow _ (by simp [Value.type])) ?_⟩
  let wit : Constant F := .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_bind
    (hvalEq ▸ EvalExprN.hint
      (.tuple
        (.cons (mkN_call (cw_compact_field_mkN cw (a : F) h) (.cons (.var (by simp)) .nil))
        (.cons (mkN_call (cw_compact_field_mkN cw (b : F) h) (.cons (.var (by simp)) .nil)) .nil)))
      (cw.typed_arr4 _ _ _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hrW h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_bind (v := .field borF)
    (mkN_div hbase
      (mkN_sub
        (mkN_add
          (mkN_call (cw_compact_mkN cw hrW h) (.cons (.var (by simp)) .nil))
          (.var (by simp)))
        (.var (by simp)))
      .literal) ?_
  have hbor0 : borF * (borF - (1 : F)) = (0 : F) := by
    dsimp only [borF]
    by_cases hle : b ≤ a
    · have hnat : U32.pack r0 r1 r2 r3 + b = a := by
        rw [← hrEq]; unfold U32.base at *; omega
      have hcast : ((U32.pack r0 r1 r2 r3 : Nat) : F) + (b : F) = (a : F) := by
        have := congrArg (Nat.cast : Nat → F) hnat
        simpa [Nat.cast_add] using this
      rw [hcast, sub_self, zero_div, zero_mul]
    · have hnat : U32.pack r0 r1 r2 r3 + b = a + 4294967296 := by
        rw [← hrEq]; unfold U32.base at *; omega
      have hcast : ((U32.pack r0 r1 r2 r3 : Nat) : F) + (b : F) - (a : F) = (4294967296 : F) := by
        have := congrArg (Nat.cast : Nat → F) hnat
        push_cast at this
        linear_combination this
      rw [hcast, div_self hbase, sub_self, mul_zero]
  refine mkN_let_wild
    (mkN_assertEq_field (mkN_mul (.var (by simp)) (mkN_sub (.var (by simp)) .literal))
      .literal hbor0) ?_
  exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

/-- Constructive depth-4 builder for `UInt32::sub`. -/
theorem cw_sub_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (hr : isU32Val ((U32.base + a - b) % U32.base) wr) (h : Heap F) :
    EvalFnN world 4 "UInt32::sub" [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  have hbLt := isU32Val_lt hb
  obtain ⟨bor, hsb⟩ := cw_sub_borrow_mkN cw haLt hbLt hr h
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have haW : isU32Val (U32.pack a0 a1 a2 a3)
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
    ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  refine .intro (cw.p_u32_sub _ (by simp [Value.type, u32CoreTy])) ?_
  refine .project
    (mkN_call hsb
      (.cons (mkN_call (cw_compact_mkN cw haW h) (.cons (.var (by simp)) .nil))
      (.cons (mkN_call (cw_compact_mkN cw hbW h) (.cons (.var (by simp)) .nil)) .nil)))
    (by simp [projectValue])

/-- Constructive depth-2 builder for `UInt32::xor`. -/
theorem cw_xor_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val (Nat.xor a b) wr) (h : Heap F) :
    EvalFnN world 2 "UInt32::xor" [wa, wb] h wr h := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hresW : isU32Val (Nat.xor (U32.pack a0 a1 a2 a3) (U32.pack b0 b1 b2 b3))
      (.tuple [.field ((Nat.xor a0 b0 : Nat) : F), .field ((Nat.xor a1 b1 : Nat) : F),
               .field ((Nat.xor a2 b2 : Nat) : F), .field ((Nat.xor a3 b3 : Nat) : F)]) :=
    ⟨_, _, _, _, U8Facts.xor_lt_256 ha0 hb0, U8Facts.xor_lt_256 ha1 hb1,
      U8Facts.xor_lt_256 ha2 hb2, U8Facts.xor_lt_256 ha3 hb3,
      Peephole.xor_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3, rfl⟩
  have hwr : wr = .tuple [.field ((Nat.xor a0 b0 : Nat) : F), .field ((Nat.xor a1 b1 : Nat) : F),
      .field ((Nat.xor a2 b2 : Nat) : F), .field ((Nat.xor a3 b3 : Nat) : F)] :=
    Peephole.isU32Val_val_unique hr hresW
  rw [hwr]
  refine .intro (cw.p_u32_xor _ (by simp [Value.type, u32CoreTy])) ?_
  let env : Environment F Nat :=
    [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
     ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
  have mkB : ∀ (idx ai bi : Nat), ai < 256 → bi < 256 →
      ([.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)] :
        List (SourceValue F))[idx]? = some (.field (ai : F)) →
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExprN world 2 [] env
        (.call "UInt8::xor" (some []) [.index (.var "a") idx, .index (.var "b") idx]) h
        (.field ((Nat.xor ai bi : Nat) : F)) h := by
    intro idx ai bi hai hbi hga hgb
    exact mkN_call (cw_u8_xor cw hai hbi h)
      (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hga]))
        (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hgb])) .nil))
  exact .array (.cons (mkB 0 a0 b0 ha0 hb0 (by simp) (by simp))
    (.cons (mkB 1 a1 b1 ha1 hb1 (by simp) (by simp))
    (.cons (mkB 2 a2 b2 ha2 hb2 (by simp) (by simp))
    (.cons (mkB 3 a3 b3 ha3 hb3 (by simp) (by simp)) .nil))))

/-- Constructive depth-3 builder for `UInt32::or`. -/
theorem cw_or_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val (a ||| b) wr) (h : Heap F) :
    EvalFnN world 3 "UInt32::or" [wa, wb] h wr h := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hresW : isU32Val (U32.pack a0 a1 a2 a3 ||| U32.pack b0 b1 b2 b3)
      (.tuple [.field ((Nat.lor a0 b0 : Nat) : F), .field ((Nat.lor a1 b1 : Nat) : F),
               .field ((Nat.lor a2 b2 : Nat) : F), .field ((Nat.lor a3 b3 : Nat) : F)]) :=
    ⟨_, _, _, _, TypedWorld.lor_lt_256 ha0 hb0, TypedWorld.lor_lt_256 ha1 hb1,
      TypedWorld.lor_lt_256 ha2 hb2, TypedWorld.lor_lt_256 ha3 hb3,
      or_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3, rfl⟩
  have hwr : wr = .tuple [.field ((Nat.lor a0 b0 : Nat) : F), .field ((Nat.lor a1 b1 : Nat) : F),
      .field ((Nat.lor a2 b2 : Nat) : F), .field ((Nat.lor a3 b3 : Nat) : F)] :=
    Peephole.isU32Val_val_unique hr hresW
  rw [hwr]
  refine .intro (cw.p_u32_or _ (by simp [Value.type, u32CoreTy])) ?_
  let env : Environment F Nat :=
    [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
     ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
  have mkB : ∀ (idx ai bi : Nat), ai < 256 → bi < 256 →
      ([.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)] :
        List (SourceValue F))[idx]? = some (.field (ai : F)) →
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExprN world 3 [] env
        (.call "UInt8::or" (some []) [.index (.var "a") idx, .index (.var "b") idx]) h
        (.field ((Nat.lor ai bi : Nat) : F)) h := by
    intro idx ai bi hai hbi hga hgb
    exact mkN_call (cw_u8_or cw hai hbi h)
      (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hga]))
        (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hgb])) .nil))
  exact .array (.cons (mkB 0 a0 b0 ha0 hb0 (by simp) (by simp))
    (.cons (mkB 1 a1 b1 ha1 hb1 (by simp) (by simp))
    (.cons (mkB 2 a2 b2 ha2 hb2 (by simp) (by simp))
    (.cons (mkB 3 a3 b3 ha3 hb3 (by simp) (by simp)) .nil))))

private theorem mkN_check_pair {cw : U32ConstructiveWorld world}
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm1 nm2 : String} {i j : Nat}
    (hl1 : loc.find? (·.1 == nm1) = some (nm1, .field (byteAtN k i : F)))
    (hl2 : loc.find? (·.1 == nm2) = some (nm2, .field (byteAtN k j : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExprN world 2 [] loc body h v h) :
    EvalExprN world 2 [] loc
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var nm1, .var nm2]) body) h v h :=
  mkN_let_wild
    (mkN_call (cw_u8_from_fields cw (byteAtN_lt k i) (byteAtN_lt k j) h)
      (.cons (.var hl1) (.cons (.var hl2) .nil)))
    evb

private theorem mkN_check_single {cw : U32ConstructiveWorld world}
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm : String} {i : Nat}
    (hl : loc.find? (·.1 == nm) = some (nm, .field (byteAtN k i : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExprN world 2 [] loc body h v h) :
    EvalExprN world 2 [] loc
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var nm, .literal (0 : F)]) body) h v h :=
  mkN_let_wild
    (mkN_call (by simpa using cw_u8_from_fields cw (byteAtN_lt k i) (by omega : 0 < 256) h)
      (.cons (.var hl) (.cons .literal .nil)))
    evb

private theorem mkN_check_7bytes (cw : U32ConstructiveWorld world)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {tail : Aiur.Generic.Expr F}
    (evTail : EvalExprN world 2 [] (bytes8EnvN F k ++ loc) tail h v h) :
    EvalExprN world 2 [] (bytes8EnvN F k ++ loc)
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal (0 : F)])
              tail)))) h v h := by
  refine mkN_check_pair (cw := cw) (k := k) (i := 0) (j := 1) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  refine mkN_check_pair (cw := cw) (k := k) (i := 2) (j := 3) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  refine mkN_check_pair (cw := cw) (k := k) (i := 4) (j := 5) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  exact mkN_check_single (cw := cw) (k := k) (i := 6) (by simp [bytes8EnvN]) evTail

private def recompose7ExprFN (F : Type) [NatCast F] : Aiur.Generic.Expr F :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
      (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
        (.binary .add (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3"))
          (.binary .add (.binary .mul (.literal ((4294967296 : Nat) : F)) (.var "b4"))
            (.binary .add (.binary .mul (.literal ((1099511627776 : Nat) : F)) (.var "b5"))
              (.binary .mul (.literal ((281474976710656 : Nat) : F)) (.var "b6")))))))

private def recompose7ExprNatN : Expr :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal 256) (.var "b1"))
      (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
        (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
          (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
            (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
              (.binary .mul (.literal 281474976710656) (.var "b6")))))))

private theorem evalN_recompose7 {d k : Nat} {loc : Environment F Nat} {h : Heap F} :
    EvalExprN world d [] (bytes8EnvN F k ++ loc) (recompose7ExprFN F) h
      (.field ((k % natLimit : Nat) : F)) h := by
  have hnat :
      byteAtN k 0 + (256 * byteAtN k 1 + (65536 * byteAtN k 2 + (16777216 * byteAtN k 3 +
        (4294967296 * byteAtN k 4 + (1099511627776 * byteAtN k 5 + 281474976710656 * byteAtN k 6))))) =
      k % natLimit := by unfold byteAtN natLimit; omega
  have hF :
      (byteAtN k 0 : F) + (((256 : Nat) : F) * (byteAtN k 1 : F) +
        (((65536 : Nat) : F) * (byteAtN k 2 : F) +
          (((16777216 : Nat) : F) * (byteAtN k 3 : F) +
            (((4294967296 : Nat) : F) * (byteAtN k 4 : F) +
              (((1099511627776 : Nat) : F) * (byteAtN k 5 : F) +
                ((281474976710656 : Nat) : F) * (byteAtN k 6 : F)))))) =
      ((k % natLimit : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [← hF]; unfold recompose7ExprFN
  exact mkN_add (.var (by simp [bytes8EnvN]))
    (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
      (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
        (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
          (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
            (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
              (mkN_mul .literal (.var (by simp [bytes8EnvN]))))))))

private theorem cw_check_u24_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < 16777216) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u24") [.field (k : F)] h (.tuple []) h := by
  refine .intro (cw.p_check_u24 _ (by simp [Value.type])) ?_
  have hb3 : byteAtN k 3 = 0 := byteAtN_eq_zero (by omega)
  have hb4 : byteAtN k 4 = 0 := byteAtN_eq_zero (by omega)
  have hb5 : byteAtN k 5 = 0 := byteAtN_eq_zero (by omega)
  have hb6 : byteAtN k 6 = 0 := byteAtN_eq_zero (by omega)
  have hb7 : byteAtN k 7 = 0 := byteAtN_eq_zero (by omega)
  have hrec : (byteAtN k 0 : F) + (((256 : Nat) : F) * (byteAtN k 1 : F) +
      ((65536 : Nat) : F) * (byteAtN k 2 : F)) = (k : F) := by
    have hnat : byteAtN k 0 + (256 * byteAtN k 1 + 65536 * byteAtN k 2) = k := by
      unfold byteAtN; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [show (checkU24Fn true).body =
    .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .literal 0])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b3", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b4", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b5", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b6", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b7", .literal 0])
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "u24: bytes do not recompose"))
                        [.binary .add (.var "b0")
                          (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                            (.binary .mul (.literal 65536) (.var "b2"))), .var "x"])
                      (.tuple []))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bytes8 (n := k) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_pair (cw := cw) (k := k) (i := 0) (j := 1) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  refine mkN_check_single (cw := cw) (k := k) (i := 2) (by simp [bytes8EnvN]) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb3])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb4])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb5])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb6])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb7])) ?_
  refine mkN_let_wild (mkN_assertEq_field
    (mkN_add (.var (by simp [bytes8EnvN]))
      (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
        (mkN_mul .literal (.var (by simp [bytes8EnvN])))))
    (.var (by simp [bytes8EnvN])) hrec) (.tuple .nil)

private theorem cw_check_u56_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u56") [.field (k : F)] h (.tuple []) h := by
  refine .intro (cw.p_check_u56 _ (by simp [Value.type])) ?_
  have hb7 : byteAtN k 7 = 0 := byteAtN_eq_zero (by unfold natLimit at hk; omega)
  have hmod : k % natLimit = k := Nat.mod_eq_of_lt hk
  rw [show (checkU56Fn true).body =
    .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: top byte must be zero")) [.var "b7", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: bytes do not recompose"))
                  [recompose7ExprNatN, .var "x"]) (.tuple []))))))) from rfl]
  simp only [recompose7ExprNatN, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bytes8 (n := k) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_7bytes cw ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb7])) ?_
  refine mkN_let_wild (mkN_assertEq_field (evalN_recompose7 (world := world) (d := 2))
    (.var (by simp [bytes8EnvN]; rfl)) (by simp [hmod])) (.tuple .nil)

private theorem cw_split_32_24_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "split_32_24") [.field (k : F)] h
      (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h := by
  refine .intro (cw.p_split_32_24 _ (by simp [Value.type])) ?_
  have hb7 : byteAtN k 7 = 0 := byteAtN_eq_zero (by unfold natLimit at hk; omega)
  have hloF :
      (byteAtN k 0 : F) + (((256 : Nat) : F) * (byteAtN k 1 : F) +
        (((65536 : Nat) : F) * (byteAtN k 2 : F) + ((16777216 : Nat) : F) * (byteAtN k 3 : F))) =
      ((k % 4294967296 : Nat) : F) := by
    have hnat : byteAtN k 0 + (256 * byteAtN k 1 + (65536 * byteAtN k 2 + 16777216 * byteAtN k 3)) =
        k % 4294967296 := by unfold byteAtN; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hhiF :
      (byteAtN k 4 : F) + (((256 : Nat) : F) * (byteAtN k 5 : F) + ((65536 : Nat) : F) * (byteAtN k 6 : F)) =
      ((k / 4294967296 : Nat) : F) := by
    have hnat : byteAtN k 4 + (256 * byteAtN k 5 + 65536 * byteAtN k 6) = k / 4294967296 := by
      unfold byteAtN natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp :
      ((k % 4294967296 : Nat) : F) + ((2 ^ 32 : Nat) : F) * ((k / 4294967296 : Nat) : F) = (k : F) := by
    have hnat : k % 4294967296 + 2 ^ 32 * (k / 4294967296) = k := by omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [show (split32_24Fn true).body =
    .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "split_32_24: top byte must be zero"))
                [.var "b7", .literal 0])
                (.letValue (.bind "lo")
                  (.binary .add (.var "b0")
                    (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                      (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                        (.binary .mul (.literal 16777216) (.var "b3")))))
                  (.letValue (.bind "hi")
                    (.binary .add (.var "b4")
                      (.binary .add (.binary .mul (.literal 256) (.var "b5"))
                        (.binary .mul (.literal 65536) (.var "b6"))))
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "split_32_24: recomposition failed"))
                        [.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "hi")), .var "x"])
                      (.tuple [.var "lo", .var "hi"]))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bytes8 (n := k) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_7bytes cw ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb7])) ?_
  refine mkN_let_bind (v := .field ((k % 4294967296 : Nat) : F)) ?_ ?_
  · rw [← hloF]
    exact mkN_add (.var (by simp [bytes8EnvN]))
      (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
        (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
          (mkN_mul .literal (.var (by simp [bytes8EnvN])))))
  · refine mkN_let_bind (v := .field ((k / 4294967296 : Nat) : F)) ?_ ?_
    · rw [← hhiF]
      exact mkN_add (.var (by simp [bytes8EnvN]))
        (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
          (mkN_mul .literal (.var (by simp [bytes8EnvN]))))
    · refine mkN_let_wild (mkN_assertEq_field
        (mkN_add (.var (by simp)) (mkN_mul .literal (.var (by simp))))
        (.var (by simp [bytes8EnvN])) hrecomp) ?_
      exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_sub_borrow_56_mkN (cw : U32ConstructiveWorld world)
    (a b : Nat) (ha : a < natLimit) (hb : b < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "sub_borrow_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  refine .intro (cw.p_sub_borrow_56 _ (by simp [Value.type])) ?_
  let zNat : Nat := a + natLimit - b
  have hzF : (a : F) - (b : F) + (natLimit : F) = (zNat : F) := by
    have hle : b ≤ a + natLimit := by omega
    have hadd : zNat + b = a + natLimit := Nat.sub_add_cancel hle
    have hcast : (zNat : F) + (b : F) = (a : F) + (natLimit : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hb7_eq : byteAtN zNat 7 = if b ≤ a then 1 else 0 := by
    dsimp only [zNat, byteAtN]; unfold natLimit at *; split <;> omega
  have hb7_bool : (byteAtN zNat 7 : F) * ((byteAtN zNat 7 : F) - (1 : F)) = (0 : F) := by
    rw [hb7_eq]; split <;> simp
  have hrecomp :
      ((zNat % natLimit : Nat) : F) + (natLimit : F) * (byteAtN zNat 7 : F) = (zNat : F) := by
    have hnat : zNat % natLimit + natLimit * byteAtN zNat 7 = zNat := by
      dsimp only [zNat, byteAtN]; unfold natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (byteAtN zNat 7 : F) * ((zNat % natLimit : Nat) : F) = ((a - b : Nat) : F) := by
    rw [hb7_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have hmod : zNat % natLimit = a - b := by dsimp only [zNat]; unfold natLimit at *; omega
      rw [hmod]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  rw [show (subBorrow56Fn true).body =
    .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal natLimit))
      (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "z") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard
                  (.builtin (.assertEq (Lower.assertion "sub_borrow_56: b7 not boolean"))
                    [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal 1)), .literal 0])
                  (.letValue (.bind "lo") recompose7ExprNatN
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "sub_borrow_56: recomposition failed"))
                        [.binary .add (.var "lo") (.binary .mul (.literal natLimit) (.var "b7")), .var "z"])
                      (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"]))))))))) from rfl]
  simp only [recompose7ExprNatN, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    Nat.cast_one, TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bind (v := .field (zNat : F))
    (by rw [← hzF]; exact mkN_add (mkN_sub (.var (by simp)) (.var (by simp))) .literal) ?_
  refine mkN_let_bytes8 (n := zNat) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_7bytes cw ?_
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_mul (.var (by simp [bytes8EnvN])) (mkN_sub (.var (by simp [bytes8EnvN])) .literal))
      .literal hb7_bool) ?_
  refine mkN_let_bind (evalN_recompose7 (world := world) (d := 2)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_add (.var (by simp)) (mkN_mul .literal (.var (by simp [bytes8EnvN]))))
      (.var (by simp [bytes8EnvN])) hrecomp) ?_
  refine .tuple (.cons (middle := h) ?_ (.cons ?_ .nil))
  · rw [← hres0]; exact mkN_mul (.var (by simp [bytes8EnvN])) (.var (by simp))
  · rw [← hb7_eq]; exact .var (by simp [bytes8EnvN])

private theorem cw_mul_56_mkN (cw : U32ConstructiveWorld world)
    (a b : Nat) (ha : a < natLimit) (hb : b < natLimit) (hab : a * b < natLimit) (h : Heap F) :
    EvalFnN world 3 (qualified "mul_56") [.field (a : F), .field (b : F)] h
      (.field ((a * b : Nat) : F)) h := by
  refine .intro (cw.p_mul_56 _ (by simp [Value.type])) ?_
  rw [show mul56Fn.body =
    .letValue (.tuple [.bind "xlo", .bind "xhi"]) (.call "split_32_24" (some []) [.var "x"])
      (.letValue (.tuple [.bind "ylo", .bind "yhi"]) (.call "split_32_24" (some []) [.var "y"])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "mul_56: high product overflow"))
          [.binary .mul (.var "xhi") (.var "yhi"), .literal 0])
          (.letValue (.bind "mid")
            (.binary .add (.binary .mul (.var "xlo") (.var "yhi")) (.binary .mul (.var "xhi") (.var "ylo")))
            (.letValue .wildcard (.call "check_u24" (some []) [.var "mid"])
              (.letValue (.bind "lo") (.binary .mul (.var "xlo") (.var "ylo"))
                (.letValue .wildcard (.call "check_u56" (some []) [.var "lo"])
                  (.letValue (.bind "prod")
                    (.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "mid")))
                    (.letValue .wildcard (.call "check_u56" (some []) [.var "prod"]) (.var "prod"))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    Option.map_some, List.map, Nat.cast_zero, TypedGadgets.qualifyName_split_32_24,
    TypedGadgets.qualifyName_check_u24, TypedGadgets.qualifyName_check_u56, List.zip, List.zipWith]
  let alo : Nat := a % 4294967296
  let ahi : Nat := a / 4294967296
  let blo : Nat := b % 4294967296
  let bhi : Nat := b / 4294967296
  have ha_eq : a = alo + 4294967296 * ahi := by dsimp only [alo, ahi]; omega
  have hb_eq : b = blo + 4294967296 * bhi := by dsimp only [blo, bhi]; omega
  have hprod_eq : a * b = alo * blo + 4294967296 * (alo * bhi + ahi * blo) +
      4294967296 * 4294967296 * (ahi * bhi) := by rw [ha_eq, hb_eq]; ring
  have hhi0 : ahi * bhi = 0 := by
    by_contra hne
    have hge1 : 1 ≤ ahi * bhi := Nat.pos_of_ne_zero hne
    have hbig : 4294967296 * 4294967296 ≤ a * b := by
      have h1 := Nat.mul_le_mul_left (4294967296 * 4294967296) hge1
      omega
    unfold natLimit at hab; omega
  let mid : Nat := alo * bhi + ahi * blo
  let lo : Nat := alo * blo
  have hprod_ab : lo + 4294967296 * mid = a * b := by
    dsimp only [lo, mid]; rw [hprod_eq, hhi0]; ring
  have hmid_lt : mid < 16777216 := by unfold natLimit at hab; omega
  have hlo_lt : lo < natLimit := by omega
  have hhi0F : (ahi : F) * (bhi : F) = (0 : F) := by
    have := congrArg (Nat.cast : Nat → F) hhi0; simpa [Nat.cast_mul] using this
  have hmidF : (alo : F) * (bhi : F) + (ahi : F) * (blo : F) = (mid : F) := by
    simp [mid, Nat.cast_add, Nat.cast_mul]
  have hloF : (alo : F) * (blo : F) = (lo : F) := by simp [lo, Nat.cast_mul]
  have hprodF : (lo : F) + ((2 ^ 32 : Nat) : F) * (mid : F) = ((a * b : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hprod_ab
    simpa [Nat.cast_add, Nat.cast_mul] using this
  refine mkN_let_tuple2
    (mkN_call (cw_split_32_24_mkN cw a ha h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_tuple2
    (mkN_call (cw_split_32_24_mkN cw b hb h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field (mkN_mul (.var (by simp [ahi])) (.var (by simp [bhi])))
      .literal hhi0F) ?_
  refine mkN_let_bind (v := .field (mid : F)) ?_ ?_
  · rw [← hmidF]
    exact mkN_add (mkN_mul (.var (by simp [alo])) (.var (by simp [bhi])))
      (mkN_mul (.var (by simp [ahi])) (.var (by simp [blo])))
  refine mkN_let_wild
    (mkN_call (cw_check_u24_mkN cw mid hmid_lt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_bind (v := .field (lo : F)) ?_ ?_
  · rw [← hloF]
    exact mkN_mul (.var (by simp [alo])) (.var (by simp [blo]))
  refine mkN_let_wild
    (mkN_call (cw_check_u56_mkN cw lo hlo_lt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_bind (v := .field ((a * b : Nat) : F)) ?_ ?_
  · rw [← hprodF]
    exact mkN_add (.var (by simp)) (mkN_mul .literal (.var (by simp)))
  refine mkN_let_wild
    (mkN_call (cw_check_u56_mkN cw (a * b) hab h) (.cons (.var (by simp)) .nil)) ?_
  exact .var (by simp)

private theorem cw_divmod_56_mkN (cw : U32ConstructiveWorld world)
    (a b : Nat) (ha : a < natLimit) (hbPos : 0 < b) (hb : b < natLimit) (h : Heap F) :
    EvalFnN world 4 (qualified "divmod_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h := by
  refine .intro (cw.p_divmod_56 _ (by simp [Value.type])) ?_
  rw [show divmod56Fn.body =
    .letValue (.tuple [.bind "q", .bind "r"])
      (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
      (.letValue (.bind "p") (.call "mul_56" (some []) [.var "q", .var "y"])
        (.letValue .wildcard (.call "check_u56" (some []) [.var "r"])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "divmod_56: q*y + r = x"))
            [.binary .add (.var "p") (.var "r"), .var "x"])
            (.letValue (.tuple [.wildcard, .bind "ge"]) (.call "sub_borrow_56" (some []) [.var "r", .var "y"])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "divmod_56: r < y")) [.var "ge", .literal 0])
                (.tuple [.var "q", .var "r"])))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_mul_56, TypedGadgets.qualifyName_check_u56,
    TypedGadgets.qualifyName_sub_borrow_56, List.zip, List.zipWith]
  let q : Nat := a / b
  let r : Nat := a % b
  have hqLt : q < natLimit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < natLimit := Nat.lt_trans hrLtB hb
  have hdiv : q * b + r = a := by dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hqbLt : q * b < natLimit := by omega
  have hdivF : ((q * b : Nat) : F) + (r : F) = (a : F) := by
    have := congrArg (Nat.cast : Nat → F) hdiv; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hsubR : EvalFnN world 2 (qualified "sub_borrow_56") [.field (r : F), .field (b : F)] h
      (.tuple [.field ((r - b : Nat) : F), .field (0 : F)]) h := by
    have hnot : ¬ (b ≤ r) := by omega
    simpa [hnot] using cw_sub_borrow_56_mkN cw r b hrLt hb h
  let wit : Constant F := .tuple [.field (q : F), .field (r : F)]
  have hvalEq : (wit.toValue : SourceValue F) = .tuple [.field (q : F), .field (r : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_tuple2
    (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
      (cw.typed_tup2 _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_mul_56_mkN cw q b hqLt hb hqbLt h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  refine mkN_let_wild
    (mkN_call (cw_check_u56_mkN cw r hrLt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_wild (mkN_assertEq_field (mkN_add (.var (by simp)) (.var (by simp))) (.var (by simp)) hdivF) ?_
  refine mkN_let_tuple2_wild1
    (mkN_call hsubR (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp)) .literal rfl) ?_
  exact .tuple (.cons (.var (by simp [q])) (.cons (.var (by simp [r])) .nil))

private theorem cw_pow_56_loop_mkN (cw : U32ConstructiveWorld world) :
    ∀ (m : Nat) (base exp acc : Nat) (h : Heap F),
      exp < 2 ^ m → exp < natLimit → 0 < base → 0 < acc → acc * base ^ exp < natLimit →
      EvalFnN world (5 + m) (qualified "pow_56_loop")
        [.field (base : F), .field (exp : F), .field (acc : F)] h
        (.field ((acc * base ^ exp : Nat) : F)) h := by
  intro m
  induction m with
  | zero =>
    intro base exp acc h hexp _ _ _ _
    have he0 : exp = 0 := by omega
    subst he0
    refine .intro (cw.p_pow_56_loop _ (by simp [Value.type])) ?_
    rw [show pow56LoopFn.body =
      .matchValue (.var "exp")
        [(.literal 0, .var "acc"),
         (.wildcard,
          .letValue (.tuple [.bind "half", .bind "bit"])
            (.call "divmod_56" (some []) [.var "exp", .literal 2])
            (.letValue (.bind "acc2")
              (.matchValue (.var "bit")
                [(.literal 0, .var "acc"),
                 (.wildcard, .call "mul_56" (some []) [.var "acc", .var "base"])])
              (.matchValue (.var "half")
                [(.literal 0, .var "acc2"),
                 (.wildcard,
                  .letValue (.bind "b2") (.call "mul_56" (some []) [.var "base", .var "base"])
                    (.call "pow_56_loop" (some []) [.var "b2", .var "half", .var "acc2"]))])))] from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_divmod_56, TypedGadgets.qualifyName_mul_56,
      TypedGadgets.qualifyName_pow_56_loop, List.zip, List.zipWith, Nat.pow_zero, Nat.mul_one]
    exact mkN_match_lit_hit (.var (by simp)) (.var (by simp))
  | succ m ih =>
    intro base exp acc h hexp hexpLt hbasePos haccPos hbound
    refine .intro (cw.p_pow_56_loop _ (by simp [Value.type])) ?_
    rw [show pow56LoopFn.body =
      .matchValue (.var "exp")
        [(.literal 0, .var "acc"),
         (.wildcard,
          .letValue (.tuple [.bind "half", .bind "bit"])
            (.call "divmod_56" (some []) [.var "exp", .literal 2])
            (.letValue (.bind "acc2")
              (.matchValue (.var "bit")
                [(.literal 0, .var "acc"),
                 (.wildcard, .call "mul_56" (some []) [.var "acc", .var "base"])])
              (.matchValue (.var "half")
                [(.literal 0, .var "acc2"),
                 (.wildcard,
                  .letValue (.bind "b2") (.call "mul_56" (some []) [.var "base", .var "base"])
                    (.call "pow_56_loop" (some []) [.var "b2", .var "half", .var "acc2"]))])))] from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_divmod_56, TypedGadgets.qualifyName_mul_56,
      TypedGadgets.qualifyName_pow_56_loop, List.zip, List.zipWith]
    by_cases he0 : exp = 0
    · subst he0
      simp only [Nat.pow_zero, Nat.mul_one]
      exact mkN_match_lit_hit (.var (by simp)) (.var (by simp))
    · have hexpPos : 0 < exp := Nat.pos_of_ne_zero he0
      have hexpNeF : (exp : F) ≠ (0 : F) := cw.fc.ne_zero_of_pos56 hexpPos hexpLt
      refine mkN_match_lit_miss hexpNeF (.var (by simp)) ?_
      refine mkN_let_tuple2
        (mkN_call (cw_divmod_56_mkN cw exp 2 hexpLt (by omega) (by unfold natLimit; omega) h)
          (.cons (.var (by simp)) (.cons .literal .nil))) ?_
      let half : Nat := exp / 2
      let bit : Nat := exp % 2
      let acc2 : Nat := if bit = 0 then acc else acc * base
      have haccLt : acc < natLimit := by
        have h1 : 1 ≤ base ^ exp := Nat.one_le_pow exp base hbasePos
        have h2 : acc ≤ acc * base ^ exp := Nat.le_mul_of_pos_right acc h1
        omega
      have hbaseLt : base < natLimit := by
        have h1 : base ≤ base ^ exp := Nat.le_self_pow he0 base
        have h2 : base ^ exp ≤ acc * base ^ exp := Nat.le_mul_of_pos_left _ haccPos
        omega
      have haccBaseLt : acc * base < natLimit := by
        have h1 : base ≤ base ^ exp := Nat.le_self_pow he0 base
        have h2 : acc * base ≤ acc * base ^ exp := Nat.mul_le_mul_left acc h1
        omega
      have hacc2Pos : 0 < acc2 := by
        dsimp only [acc2]; split
        · exact haccPos
        · exact Nat.mul_pos haccPos hbasePos
      have evAcc2 : EvalExprN world (5 + (m + 1)) []
          ([("half", .field (half : F)), ("bit", .field (bit : F))] ++
            [("base", .field (base : F)), ("exp", .field (exp : F)), ("acc", .field (acc : F))])
          (.matchValue (.var "bit")
            [(.literal (0 : F), .var "acc"),
             (.wildcard, .call (qualified "mul_56") (some []) [.var "acc", .var "base"])])
          h (.field (acc2 : F)) h := by
        by_cases hbit : bit = 0
        · have hacc2Eq : acc2 = acc := by simp [acc2, hbit]
          rw [hacc2Eq]
          exact mkN_match_lit_hit (by rw [show (0 : F) = (bit : F) by simp [hbit]]; exact .var (by simp))
            (.var (by simp))
        · have hbit1 : bit = 1 := by dsimp only [bit] at *; omega
          have hacc2Eq : acc2 = acc * base := by simp [acc2, hbit]
          rw [hacc2Eq]
          refine mkN_match_lit_miss (x := (bit : F)) (by rw [hbit1]; simp)
            (.var (by simp)) ?_
          exact mkN_call (cw_mul_56_mkN cw acc base haccLt hbaseLt haccBaseLt h)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
      refine mkN_let_bind evAcc2 ?_
      by_cases hhalf0 : half = 0
      · have hexp1 : exp = 1 := by dsimp only [half] at hhalf0; omega
        have hbit1 : bit = 1 := by dsimp only [bit]; omega
        have hresEq : acc2 = acc * base ^ exp := by simp [acc2, hbit1, hexp1]
        rw [← hresEq]
        exact mkN_match_lit_hit (by rw [show (0 : F) = (half : F) by simp [hhalf0]]; exact .var (by simp [half]))
          (.var (by simp))
      · have hhalfPos : 0 < half := Nat.pos_of_ne_zero hhalf0
        have hhalfLtM : half < 2 ^ m := by
          dsimp only [half]; rw [Nat.pow_succ] at hexp; omega
        have hhalfLt : half < natLimit := lt_of_le_of_lt (Nat.div_le_self exp 2) hexpLt
        have hhalfNeF : (half : F) ≠ (0 : F) := cw.fc.ne_zero_of_pos56 hhalfPos hhalfLt
        have hexpGe2 : 2 ≤ exp := by dsimp only [half] at hhalfPos; omega
        have hbbLt : base * base < natLimit := by
          have h1 : base * base = base ^ 2 := by ring
          have h2 : base ^ 2 ≤ base ^ exp := Nat.pow_le_pow_right hbasePos hexpGe2
          have h3 : base ^ exp ≤ acc * base ^ exp := Nat.le_mul_of_pos_left _ haccPos
          omega
        have hinv : acc2 * (base * base) ^ half = acc * base ^ exp := by
          have hpow2 : (base * base) ^ half = base ^ (2 * half) := by
            rw [Nat.pow_mul, Nat.pow_two]
          rw [hpow2]
          by_cases hbit : bit = 0
          · have h2h : 2 * half = exp := by dsimp only [half, bit] at *; omega
            simp [acc2, hbit, h2h]
          · have hbit1 : bit = 1 := by dsimp only [bit] at *; omega
            have h2h : 2 * half + 1 = exp := by dsimp only [half, bit] at *; omega
            simp only [acc2, hbit, ↓reduceIte]
            calc acc * base * base ^ (2 * half)
                = acc * (base ^ (2 * half) * base) := by ring
              _ = acc * base ^ (2 * half + 1) := by rw [← Nat.pow_succ]
              _ = acc * base ^ exp := by rw [h2h]
        refine mkN_match_lit_miss hhalfNeF (.var (by simp [half])) ?_
        refine mkN_let_bind
          (mkN_call (cw_mul_56_mkN cw base base hbaseLt hbaseLt hbbLt h)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
        rw [← hinv]
        have hrecCall := ih (base * base) half acc2 h hhalfLtM hhalfLt
          (Nat.mul_pos hbasePos hbasePos) hacc2Pos (by rw [hinv]; exact hbound)
        exact mkN_call hrecCall
          (.cons (.var (by simp)) (.cons (.var (by simp [half])) (.cons (.var (by simp)) .nil)))

private theorem cw_pow_56_two_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < 32) (h : Heap F) :
    EvalFnN world 11 (qualified "pow_56") [.field (2 : F), .field (k : F)] h
      (.field ((2 ^ k : Nat) : F)) h := by
  refine .intro (cw.p_pow_56 _ (by simp [Value.type])) ?_
  rw [show pow56Fn.body = .call "pow_56_loop" (some []) [.var "base", .var "exp", .literal 1] from rfl]
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
    Nat.cast_one, TypedGadgets.qualifyName_pow_56_loop, List.zip, List.zipWith]
  have hpowLt : 1 * 2 ^ k < natLimit := by
    have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold natLimit; omega
  have hloop := cw_pow_56_loop_mkN cw 5 2 k 1 h (by omega) (by unfold natLimit; omega)
    (by omega) (by omega) hpowLt
  exact mkN_call (by simpa [Nat.one_mul] using hloop)
    (.cons (.var (by simp)) (.cons (.var (by simp)) (.cons .literal .nil)))

private theorem cw_u32_mul_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val ((a * b) % U32.base) wr)
    (h : Heap F) :
    EvalFnN world 3 (qualified "u32_mul") [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  have hbLt := isU32Val_lt hb
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have haW : isU32Val (U32.pack a0 a1 a2 a3)
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
    ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  set p : Nat := U32.pack a0 a1 a2 a3 * U32.pack b0 b1 b2 b3
  set lo : Nat := p % U32.base
  set hi : Nat := p / U32.base
  have hpBound : p ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    have h1 : U32.pack a0 a1 a2 a3 ≤ 2 ^ 32 - 1 := by unfold U32.base at haLt; omega
    have h2 : U32.pack b0 b1 b2 b3 ≤ 2 ^ 32 - 1 := by unfold U32.base at hbLt; omega
    exact Nat.mul_le_mul h1 h2
  have hloPack : lo = U32.pack (byteAtN p 0) (byteAtN p 1) (byteAtN p 2) (byteAtN p 3) := by
    unfold lo byteAtN U32.pack U32.base; omega
  have hhiPack : hi = U32.pack (byteAtN p 4) (byteAtN p 5) (byteAtN p 6) (byteAtN p 7) := by
    have hpLt64 : p < 2 ^ 64 := lt_of_le_of_lt hpBound (by decide)
    unfold hi byteAtN U32.pack U32.base; omega
  have hhiLt : hi < 2 ^ 32 - 1 := by
    have : p < (2 ^ 32 - 1) * U32.base := lt_of_le_of_lt hpBound (by unfold U32.base; decide)
    unfold hi U32.base at *; omega
  have hloW : isU32Val lo
      (.tuple [.field (byteAtN p 0 : F), .field (byteAtN p 1 : F),
               .field (byteAtN p 2 : F), .field (byteAtN p 3 : F)]) :=
    ⟨byteAtN p 0, byteAtN p 1, byteAtN p 2, byteAtN p 3,
      byteAtN_lt p 0, byteAtN_lt p 1, byteAtN_lt p 2, byteAtN_lt p 3, hloPack, rfl⟩
  have hhiW : isU32Val hi
      (.tuple [.field (byteAtN p 4 : F), .field (byteAtN p 5 : F),
               .field (byteAtN p 6 : F), .field (byteAtN p 7 : F)]) :=
    ⟨byteAtN p 4, byteAtN p 5, byteAtN p 6, byteAtN p 7,
      byteAtN_lt p 4, byteAtN_lt p 5, byteAtN_lt p 6, byteAtN_lt p 7, hhiPack, rfl⟩
  have hwrEq : wr = .tuple [.field (byteAtN p 0 : F), .field (byteAtN p 1 : F),
      .field (byteAtN p 2 : F), .field (byteAtN p 3 : F)] :=
    Peephole.isU32Val_val_unique hr hloW
  rw [hwrEq]
  refine .intro (cw.p_u32_mul _ (by simp [Value.type, u32CoreTy])) ?_
  rw [show u32MulFn.body =
    .letValue (.bind "p")
      (.binary .mul
        (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "a"]])
        (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "b"]]))
      (.letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                          .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
        (.hint (.array .field 8) (.var "p") "bytes_le")
        (.letValue (.bind "lo")
          (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
          (.letValue (.bind "hi")
            (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
            (.letValue (.bind "hif")
              (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])
              (.letValue .wildcard
                (.builtin (.assertEq (Lower.assertion "u32_mul: recomposition failed"))
                  [.binary .add
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                    (.binary .mul (.literal (2 ^ 32)) (.var "hif")),
                   .var "p"])
                (.matchValue (.var "hif")
                  [(.literal (2 ^ 32 - 1),
                    .letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "u32_mul: hi = 2^32 - 1 overflow"))
                        [.literal 0, .literal 1])
                      (.var "lo")),
                   (.wildcard, .var "lo")])))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_compact_field, TypedGadgets.qualifyName_u32_compact,
    TypedGadgets.qualifyName_u32_from_fields, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, List.zip, List.zipWith]
  have hpCast : ((U32.pack a0 a1 a2 a3 : Nat) : F) * ((U32.pack b0 b1 b2 b3 : Nat) : F) = (p : F) := by
    simp [p, Nat.cast_mul]
  refine mkN_let_bind (v := .field (p : F))
    (by
      rw [← hpCast]
      exact mkN_mul
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw haW h) (.cons (.var (by simp)) .nil)) .nil))
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw hbW h) (.cons (.var (by simp)) .nil)) .nil))) ?_
  have hvalEq : ((bytes8ConstN F p).toValue : SourceValue F) =
      .tuple [.field (byteAtN p 0 : F), .field (byteAtN p 1 : F),
              .field (byteAtN p 2 : F), .field (byteAtN p 3 : F),
              .field (byteAtN p 4 : F), .field (byteAtN p 5 : F),
              .field (byteAtN p 6 : F), .field (byteAtN p 7 : F)] := by
    simp [bytes8ConstN, Constant.toValue, Value.mapAddress]
  refine .letValue (bindings :=
      [("h0", .field (byteAtN p 0 : F)), ("h1", .field (byteAtN p 1 : F)),
       ("h2", .field (byteAtN p 2 : F)), ("h3", .field (byteAtN p 3 : F)),
       ("h4", .field (byteAtN p 4 : F)), ("h5", .field (byteAtN p 5 : F)),
       ("h6", .field (byteAtN p 6 : F)), ("h7", .field (byteAtN p 7 : F))])
    (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (cw.typed_arr8 _ _ _ _ _ _ _ _))
    (matchPat_array8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hloW h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hhiW h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_bind
    (mkN_call (cw_compact_field_mkN cw _ h)
      (.cons (mkN_call (cw_compact_mkN cw hhiW h) (.cons (.var (by simp)) .nil)) .nil)) ?_
  have hrec : (lo : F) + ((2 ^ 32 : Nat) : F) * (hi : F) = (p : F) := by
    have hnat : lo + 2 ^ 32 * hi = p := by unfold lo hi U32.base; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_add
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw hloW h) (.cons (.var (by simp)) .nil)) .nil))
        (mkN_mul .literal (.var (by simp))))
      (.var (by simp)) hrec) ?_
  have hhiNeF : (hi : F) ≠ ((2 ^ 32 - 1 : Nat) : F) := by
    intro heq
    have hEqNat : hi = 2 ^ 32 - 1 :=
      cw.fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) heq
    omega
  exact mkN_match_lit_miss hhiNeF (.var (by simp)) (.var (by simp))

/-- Constructive depth-3 builder for `Prog::u32_of_field`. -/
theorem cw_u32_of_field_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} (hn : n < natLimit) {w : SourceValue F} (hw : isU32Val (n % U32.base) w)
    (h : Heap F) :
    EvalFnN world 3 (qualified "u32_of_field") [.field (n : F)] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, hloPack, rfl⟩ := hw
  set hi := n / U32.base
  have hhiLt : hi < 2 ^ 24 := by unfold hi U32.base natLimit at *; omega
  set b4 := hi % 256
  set b5 := (hi / 256) % 256
  set b6 := (hi / 65536) % 256
  have h4 : b4 < 256 := Nat.mod_lt _ (by omega)
  have h5 : b5 < 256 := Nat.mod_lt _ (by omega)
  have h6 : b6 < 256 := Nat.mod_lt _ (by omega)
  have hhiPack : hi = U32.pack b4 b5 b6 0 := by
    have h6eq : b6 = hi / 65536 := Nat.mod_eq_of_lt (by omega)
    unfold b4 b5 U32.pack; omega
  have hrecomp : U32.pack b0 b1 b2 b3 + 2 ^ 32 * U32.pack b4 b5 b6 0 = n := by
    rw [← hloPack, ← hhiPack]; unfold hi U32.base; omega
  have hloVal : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩
  have hhiVal : isU32Val (U32.pack b4 b5 b6 0)
      (.tuple [.field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)]) :=
    ⟨b4, b5, b6, 0, h4, h5, h6, by omega, rfl, rfl⟩
  refine .intro (cw.p_u32_of_field _ (by simp [Value.type])) ?_
  rw [show u32OfFieldFn.body =
    .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                       .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue (.bind "lo")
        (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
        (.letValue (.bind "hi")
          (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
          (.letValue .wildcard
            (.builtin (.assertEq (Lower.assertion "u32_of_field: top byte zero")) [.var "h7", .literal 0])
            (.letValue .wildcard
              (.builtin (.assertEq (Lower.assertion "u32_of_field: recomposition"))
                [.binary .add
                  (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                  (.binary .mul (.literal (2 ^ 32))
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])),
                 .var "x"])
              (.var "lo"))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_from_fields, TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, List.zip, List.zipWith]
  let wit : Constant F := Value.tuple
    [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
     .field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                   .field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine .letValue (bindings :=
      [("h0", .field (b0 : F)), ("h1", .field (b1 : F)), ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
       ("h4", .field (b4 : F)), ("h5", .field (b5 : F)), ("h6", .field (b6 : F)), ("h7", .field ((0 : Nat) : F))])
    (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (cw.typed_arr8 _ _ _ _ _ _ _ _))
    (matchPat_array8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hloVal h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hhiVal h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field (.var (by simp; rfl)) .literal (by simp)) ?_
  have hcast : ((U32.pack b0 b1 b2 b3 : Nat) : F) +
      ((4294967296 : Nat) : F) * ((U32.pack b4 b5 b6 0 : Nat) : F) = (n : F) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact congrArg Nat.cast hrecomp
  have hcast' : ((U32.pack b0 b1 b2 b3 : Nat) : F) +
      (4294967296 : F) * ((U32.pack b4 b5 b6 0 : Nat) : F) = (n : F) := by
    simpa only [Nat.cast_ofNat] using hcast
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_add
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw hloVal h) (.cons (.var (by simp)) .nil)) .nil))
        (mkN_mul .literal
          (mkN_call (cw_compact_field_mkN cw _ h)
            (.cons (mkN_call (cw_compact_mkN cw hhiVal h) (.cons (.var (by simp)) .nil)) .nil))))
      (.var (by simp)) hcast') ?_
  exact .var (by simp)

/-- Constructive depth-12 builder for `Prog::u32_shr`. -/
theorem cw_shr_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val (a >>> (b % 32)) wr) (h : Heap F) :
    EvalFnN world 12 (qualified "u32_shr") [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  have haTy : wa.type = u32CoreTy := by
    obtain ⟨a0, a1, a2, a3, _, _, _, _, _, rfl⟩ := ha
    simp [Value.type, u32CoreTy]
  refine .intro (cw.p_u32_shr _ (by simp [Value.type, u32CoreTy, haTy])) ?_
  rw [show u32ShrFn.body =
    .letValue (.bind "s")
      (.call "UInt8::to_field" (some [])
        [.index (.call "UInt32::to_bytes" (some []) [.var "b"]) 0])
      (.letValue (.tuple [.wildcard, .bind "k"])
        (.call "divmod_56" (some []) [.var "s", .literal 32])
        (.letValue (.bind "p")
          (.call "pow_56" (some []) [.literal 2, .var "k"])
          (.letValue (.tuple [.bind "q", .wildcard])
            (.call "divmod_56" (some [])
              [.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "a"]],
               .var "p"])
            (.call "UInt32::from_field" (some []) [.var "q"])))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, TypedGadgets.qualifyName_u8_to_field,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_divmod_56,
    TypedGadgets.qualifyName_pow_56, TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact, TypedGadgets.qualifyName_u32_from_field,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    List.zip, List.zipWith]
  refine mkN_let_bind (v := .field (b0 : F))
    (mkN_call (cw_u8_to_field cw (b0 : F) h)
      (.cons (.index
        (mkN_call (cw_u32_to_bytes cw hbW h) (.cons (.var (by simp)) .nil))
        (by simp [projectValue])) .nil)) ?_
  refine mkN_let_tuple2_wild1
    (mkN_call (cw_divmod_56_mkN cw b0 32 (by unfold natLimit; omega) (by omega) (by unfold natLimit; omega) h)
      (.cons (.var (by simp)) (.cons .literal .nil))) ?_
  have hkLt : b0 % 32 < 32 := Nat.mod_lt b0 (by omega)
  have hkMod : b0 % 32 = U32.pack b0 b1 b2 b3 % 32 := by unfold U32.pack; omega
  refine mkN_let_bind
    (mkN_call (cw_pow_56_two_mkN cw (b0 % 32) hkLt h)
      (.cons .literal (.cons (.var (by simp)) .nil))) ?_
  have hpowPos : 0 < 2 ^ (b0 % 32) := Nat.two_pow_pos _
  have hpowLt : 2 ^ (b0 % 32) < natLimit := by
    have h1 : 2 ^ (b0 % 32) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold natLimit; omega
  have haLt56 : a < natLimit := lt_trans haLt (by unfold U32.base natLimit; omega)
  refine mkN_let_tuple2_wild2
    (mkN_call (cw_divmod_56_mkN cw a (2 ^ (b0 % 32)) haLt56 hpowPos hpowLt h)
      (.cons (mkN_call (cw_compact_field_mkN cw _ h)
        (.cons (mkN_call (cw_compact_mkN cw ha h) (.cons (.var (by simp)) .nil)) .nil))
      (.cons (.var (by simp)) .nil))) ?_
  have hqEq : a / 2 ^ (b0 % 32) = a >>> (U32.pack b0 b1 b2 b3 % 32) := by
    rw [Nat.shiftRight_eq_div_pow, hkMod]
  exact mkN_call (by rw [← hqEq] at hr; exact cw_from_field_mkN cw hr h) (.cons (.var (by simp)) .nil)

/-- Constructive depth-12 builder for `Prog::u32_shl`. -/
theorem cw_shl_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (hr : isU32Val ((a <<< (b % 32)) % U32.base) wr) (h : Heap F) :
    EvalFnN world 12 (qualified "u32_shl") [wa, wb] h wr h := by
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  have haTy : wa.type = u32CoreTy := by
    obtain ⟨a0, a1, a2, a3, _, _, _, _, _, rfl⟩ := ha
    simp [Value.type, u32CoreTy]
  refine .intro (cw.p_u32_shl _ (by simp [Value.type, u32CoreTy, haTy])) ?_
  rw [show u32ShlFn.body =
    .letValue (.bind "s")
      (.call "UInt8::to_field" (some [])
        [.index (.call "UInt32::to_bytes" (some []) [.var "b"]) 0])
      (.letValue (.tuple [.wildcard, .bind "k"])
        (.call "divmod_56" (some []) [.var "s", .literal 32])
        (.letValue (.bind "p")
          (.call "pow_56" (some []) [.literal 2, .var "k"])
          (.call "u32_mul" (some [])
            [.var "a", .call "UInt32::from_field" (some []) [.var "p"]]))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, TypedGadgets.qualifyName_u8_to_field,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_divmod_56,
    TypedGadgets.qualifyName_pow_56, TypedGadgets.qualifyName_u32_mul,
    TypedGadgets.qualifyName_u32_from_field, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, List.zip, List.zipWith]
  refine mkN_let_bind (v := .field (b0 : F))
    (mkN_call (cw_u8_to_field cw (b0 : F) h)
      (.cons (.index
        (mkN_call (cw_u32_to_bytes cw hbW h) (.cons (.var (by simp)) .nil))
        (by simp [projectValue])) .nil)) ?_
  refine mkN_let_tuple2_wild1
    (mkN_call (cw_divmod_56_mkN cw b0 32 (by unfold natLimit; omega) (by omega) (by unfold natLimit; omega) h)
      (.cons (.var (by simp)) (.cons .literal .nil))) ?_
  have hkLt : b0 % 32 < 32 := Nat.mod_lt b0 (by omega)
  have hkMod : b0 % 32 = U32.pack b0 b1 b2 b3 % 32 := by unfold U32.pack; omega
  refine mkN_let_bind
    (mkN_call (cw_pow_56_two_mkN cw (b0 % 32) hkLt h)
      (.cons .literal (.cons (.var (by simp)) .nil))) ?_
  have hpowLt32 : 2 ^ (b0 % 32) < U32.base := by
    have h1 : 2 ^ (b0 % 32) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold U32.base; omega
  have hpW : isU32Val (2 ^ (b0 % 32)) (u32WordOfNat F (2 ^ (b0 % 32))) :=
    isU32Val_u32WordOfNat hpowLt32
  have hshlEq : (a * 2 ^ (b0 % 32)) % U32.base = (a <<< (U32.pack b0 b1 b2 b3 % 32)) % U32.base := by
    rw [Nat.shiftLeft_eq, hkMod]
  exact mkN_call (cw_u32_mul_mkN cw ha hpW (hshlEq ▸ hr) h)
    (.cons (.var (by simp))
      (.cons (mkN_call (cw_from_field_mkN cw hpW h) (.cons (.var (by simp)) .nil)) .nil))

end ConstructiveBuilders

/-! ### Part 6D: Remaining Soundness Specs & `u32WorldSpecBounded_of_check` -/

section SoundnessAssembly

variable {world : World F}

private theorem eval_u32_from_fields_any_of_lib (lib : U32LibraryWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_fields" [v] h r h') :
    (∃ n, isU32Val n r) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv lib.u32_from_fields rfl ev
  obtain ⟨vb0, vb1, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vr0, vr1, _, _, evr0, evr1, cal1⟩ := evalExpr_call2_inv ev1
  obtain ⟨_, evx0, _⟩ := evalExpr_index_inv evr0
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv evx0; simp at hl0; subst hl0
  obtain ⟨_, evx1, _⟩ := evalExpr_index_inv evr1
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv evx1; simp at hl1; subst hl1
  have hu8 : ∀ v1 v2 h1 r1 h2, EvalFn world "UInt8::from_fields" [v1, v2] h1 r1 h2 →
      r1 = .tuple [v1, v2] ∧ h2 = h1 ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) := by
    intro v1 v2 h1 r1 h2 e
    obtain ⟨_, b⟩ := evalFn_plain_inv lib.u8_from_fields rfl e
    obtain ⟨_, _, hcall, hret⟩ := evalExpr_let_wildcard_inv b
    obtain ⟨va, vb, _, _, eva, evb, hcal⟩ := evalExpr_call2_inv hcall
    obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva; simp at hla; subst hla
    obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb; simp at hlb; subst hlb
    obtain ⟨_, rfl, a, b', ha, hb, rfl, rfl⟩ := lib.maps.range_pair _ _ _ _ _ hcal
    obtain ⟨va', vb', _, eva', evb', rfl⟩ := evalExpr_tuple2_inv hret
    obtain ⟨hla', rfl⟩ := evalExpr_var_inv eva'; simp at hla'; subst hla'
    obtain ⟨hlb', rfl⟩ := evalExpr_var_inv evb'; simp at hlb'; subst hlb'
    exact ⟨rfl, rfl, a, b', ha, hb, rfl, rfl⟩
  obtain ⟨heq1, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := hu8 _ _ _ _ _ cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl⟩ := heq1
  obtain ⟨vb2, vb3, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨vr2, vr3, _, _, evr2, evr3, cal2⟩ := evalExpr_call2_inv ev2
  obtain ⟨_, evx2, _⟩ := evalExpr_index_inv evr2
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv evx2; simp at hl2; subst hl2
  obtain ⟨_, evx3, _⟩ := evalExpr_index_inv evr3
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv evx3; simp at hl3; subst hl3
  obtain ⟨heq2, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := hu8 _ _ _ _ _ cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl⟩ := heq2
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv k2
  obtain ⟨hlu0, rfl⟩ := evalExpr_var_inv e0; simp at hlu0; subst hlu0
  obtain ⟨hlu1, rfl⟩ := evalExpr_var_inv e1; simp at hlu1; subst hlu1
  obtain ⟨hlu2, rfl⟩ := evalExpr_var_inv e2; simp at hlu2; subst hlu2
  obtain ⟨hlu3, rfl⟩ := evalExpr_var_inv e3; simp at hlu3; subst hlu3
  exact ⟨⟨U32.pack b0 b1 b2 b3, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, rfl⟩

private theorem eval_u32_of_field_any (fc : FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (hfn : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified "u32_of_field") [v] h r h') :
    (∃ k : Nat, k < natLimit ∧ v = .field (k : F) ∧ isU32Val (k % U32.base) r) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn
    (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_u32OfFieldFn) ev
  rw [show u32OfFieldFn.body =
    .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                       .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue (.bind "lo")
        (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
        (.letValue (.bind "hi")
          (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
          (.letValue .wildcard
            (.builtin (.assertEq (Lower.assertion "u32_of_field: top byte zero")) [.var "h7", .literal 0])
            (.letValue .wildcard
              (.builtin (.assertEq (Lower.assertion "u32_of_field: recomposition"))
                [.binary .add
                  (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                  (.binary .mul (.literal (2 ^ 32))
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])),
                 .var "x"])
              (.var "lo"))))) from rfl] at body
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_from_fields, TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, evh, k1⟩ := evalExpr_let_array8_inv body
  obtain ⟨_, evx⟩ := evalExpr_hint_inv evh
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evx
  obtain ⟨vlo, _, evlo, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨va1, _, eva1, cff1⟩ := evalExpr_call1_inv evlo
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv eva1
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv e1; simp at hl1; subst hl1
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv e2; simp at hl2; subst hl2
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv e3; simp at hl3; subst hl3
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl, rfl, rfl, hloVal, rfl⟩ :=
    u32.from_fields _ _ _ _ _ _ _ cff1
  obtain ⟨vhi, _, evhi, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨va2, _, eva2, cff2⟩ := evalExpr_call1_inv evhi
  obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := TypedGadgets.evalExpr_array4_inv eva2
  obtain ⟨hl4, rfl⟩ := evalExpr_var_inv e4; simp at hl4; subst hl4
  obtain ⟨hl5, rfl⟩ := evalExpr_var_inv e5; simp at hl5; subst hl5
  obtain ⟨hl6, rfl⟩ := evalExpr_var_inv e6; simp at hl6; subst hl6
  obtain ⟨hl7, rfl⟩ := evalExpr_var_inv e7; simp at hl7; subst hl7
  obtain ⟨b4, b5, b6, b7, hb4, hb5, hb6, hb7, rfl, rfl, rfl, rfl, hhiVal, rfl⟩ :=
    u32.from_fields _ _ _ _ _ _ _ cff2
  obtain ⟨_, _, hass0, k4⟩ := evalExpr_let_wildcard_inv k3
  obtain ⟨vh7, vz0, _, evh7, evz0, hh7Eq, _⟩ := evalExpr_assertEq_inv hass0
  obtain ⟨hlh7, rfl⟩ := evalExpr_var_inv evh7; simp at hlh7; subst hlh7
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evz0
  have hb7_0 : b7 = 0 :=
    fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega)
      (by simpa using Value.field.inj hh7Eq)
  obtain ⟨_, _, hass, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨vl, vr, _, evl, evr, hrecEq, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨va, vb, _, eva, evb, hadd⟩ := evalExpr_binary_inv evl
  obtain ⟨vc1, _, evc1, ccf1⟩ := evalExpr_call1_inv eva
  obtain ⟨vw1, _, evw1, cc1⟩ := evalExpr_call1_inv evc1
  obtain ⟨hlw1, rfl⟩ := evalExpr_var_inv evw1; simp at hlw1; subst hlw1
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hloVal cc1
  obtain ⟨rfl, rfl⟩ := u32.compact_field _ _ _ _ ccf1
  obtain ⟨vm1, vm2, _, evm1, evm2, hmul⟩ := evalExpr_binary_inv evb
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evm1
  obtain ⟨vc2, _, evc2, ccf2⟩ := evalExpr_call1_inv evm2
  obtain ⟨vw2, _, evw2, cc2⟩ := evalExpr_call1_inv evc2
  obtain ⟨hlw2, rfl⟩ := evalExpr_var_inv evw2; simp at hlw2; subst hlw2
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hhiVal cc2
  obtain ⟨rfl, rfl⟩ := u32.compact_field _ _ _ _ ccf2
  simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
  simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
  obtain ⟨hlr, rfl⟩ := evalExpr_var_inv evr; simp at hlr; subst hlr
  obtain ⟨hlret, rfl⟩ := evalExpr_var_inv k5; simp at hlret; subst hlret
  set k : Nat := U32.pack b0 b1 b2 b3 + 2 ^ 32 * U32.pack b4 b5 b6 b7
  have hloLt : U32.pack b0 b1 b2 b3 < U32.base := U32.pack_lt hb0 hb1 hb2 hb3
  have hhiLt : U32.pack b4 b5 b6 b7 < 2 ^ 24 := by unfold U32.pack; subst hb7_0; omega
  have hkLt : k < natLimit := by unfold k U32.base natLimit at *; omega
  have hvEq : v = .field (k : F) := by
    rw [← hrecEq]; simp [k, Nat.cast_add, Nat.cast_mul]
  have hmod : k % U32.base = U32.pack b0 b1 b2 b3 := by
    unfold k U32.base at *; omega
  exact ⟨⟨k, hkLt, hvEq, hmod ▸ hloVal⟩, rfl⟩

private theorem eval_u32_expand_of_fn (fc : FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (hfn : WorldHasFn world "UInt32::expand" ["word"] u32ExpandBody)
    {a : Nat} (ha : a < U32.base) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt32::expand" [.field (a : F)] h r h') :
    isU32Val a r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨vw, _, evw, cff⟩ := evalExpr_call1_inv body
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evw; simp at hl; subst hl
  obtain ⟨n, hn, heq, hnW, rfl⟩ := u32.from_field _ _ _ _ cff
  have hna : a = n :=
    fc.natCast_inj (by unfold U32.base fieldBound64 at *; omega)
      (by unfold U32.base fieldBound64 at *; omega) (Value.field.inj heq)
  subst hna
  exact ⟨hnW, rfl⟩

private theorem eval_u32_compact_from_field_of_fn
    (u32 : TypedGadgets.U32Contracts world)
    (hfn : WorldHasFn world "UInt32::compact_from_field" ["value"] u32CompactFromFieldBody)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact_from_field" [v] h r h') :
    (∃ n : Nat, n < U32.base ∧ r = .field (n : F)) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨_, _, evff, evret⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨vv, _, evv, cff⟩ := evalExpr_call1_inv evff
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evv; simp at hl; subst hl
  obtain ⟨n, hn, hvEq, _, rfl⟩ := u32.from_field _ _ _ _ cff
  obtain ⟨hlr, rfl⟩ := evalExpr_var_inv evret; simp at hlr; subst hlr
  exact ⟨⟨n, hn, hvEq⟩, rfl⟩

private theorem eval_u8_join_of_fn {nm : String}
    (hfn : WorldHasFn world nm ["high", "low"] u8JoinBody)
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world nm [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]] h r h') :
    h' = h ∧ r = .field (x0 + y1) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨vl, vr, _, evl, evr, hadd⟩ := evalExpr_binary_inv body
  cases evl with
  | project evh hph =>
    obtain ⟨hlh, rfl⟩ := evalExpr_var_inv evh; simp at hlh; subst hlh
    simp [projectValue] at hph; subst hph
    cases evr with
    | project evl2 hpl =>
      obtain ⟨hll, rfl⟩ := evalExpr_var_inv evl2; simp at hll; subst hll
      simp [projectValue] at hpl; subst hpl
      simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
      exact ⟨rfl, rfl⟩

private theorem eval_u8_xor_split4_of_raw
    (hfn : WorldHasFn world "UInt8::xor_split4" ["a", "b"] u8XorSplit4Body)
    (hraw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split4" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                           .field (((Nat.xor a b % 16) * 16 : Nat) : F)])
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt8::xor_split4" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                         .field (((Nat.xor a b % 16) * 16 : Nat) : F)] := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva; simp at hla; subst hla
  obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb; simp at hlb; subst hlb
  exact hraw a b ha hb _ _ _ cal

private theorem eval_u8_xor_split7_of_raw
    (hfn : WorldHasFn world "UInt8::xor_split7" ["a", "b"] u8XorSplit7Body)
    (hraw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split7" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                           .field (((Nat.xor a b % 128) * 2 : Nat) : F)])
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt8::xor_split7" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                         .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva; simp at hla; subst hla
  obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb; simp at hlb; subst hlb
  exact hraw a b ha hb _ _ _ cal

/-- General assembly of `U32WorldSpecBounded world u32SpecDepth` from library/helper
soundness worlds + `U32ConstructiveWorld world`. -/
theorem u32WorldSpecBounded_of_worlds
    (lib : U32LibraryWorld world)
    (cw : U32ConstructiveWorld world)
    (hsplit4Raw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split4" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                           .field (((Nat.xor a b % 16) * 16 : Nat) : F)])
    (hsplit7Raw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split7" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                           .field (((Nat.xor a b % 128) * 2 : Nat) : F)])
    (hexpand : WorldHasFn world "UInt32::expand" ["word"] u32ExpandBody)
    (hcompFromField : WorldHasFn world "UInt32::compact_from_field" ["value"] u32CompactFromFieldBody)
    (hsplit32 : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn true).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn true).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn true).body))
    (hsub56 : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn true).body))
    (hmul56 : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm56 : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hpowL : WorldHasFn world (qualified "pow_56_loop") ["base", "exp", "acc"] (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (qualified "pow_56") ["base", "exp"] (qualifyExprF F pow56Fn.body))
    (hu32Mul : WorldHasFn world (qualified "u32_mul") ["a", "b"] (qualifyExprF F u32MulFn.body))
    (hu32Of : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    (hu32Shr : WorldHasFn world (qualified "u32_shr") ["a", "b"] (qualifyExprF F u32ShrFn.body))
    (hu32Shl : WorldHasFn world (qualified "u32_shl") ["a", "b"] (qualifyExprF F u32ShlFn.body)) :
    U32WorldSpecBounded world u32SpecDepth := by
  have c : U32LibraryContracts world := U32LibraryContracts.ofLibraryWorld lib cw.fc.toU32Compatible
  have tg : TypedGadgets.U32Contracts world :=
    { u8_to_field := c.u8_to_field
      to_bytes := c.to_bytes
      compact := c.compact
      compact_field := c.compact_field
      from_fields := c.from_fields
      from_field := c.from_field }
  have hbc : ByteCheckSpec world true := c.u8_from_fields
  have hcompactN : ∀ n w h, isU32Val n w → EvalFnN world u32SpecDepth "UInt32::compact" [w] h (.field (n : F)) h :=
    fun _ _ h hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_compact_mkN cw hw h)
  have hcfN : ∀ (x : F) h, EvalFnN world u32SpecDepth "UInt32::compact_field" [.field x] h (.field x) h :=
    fun x h => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_compact_field_mkN cw x h)
  have hffsN : ∀ n w h, isU32Val n w → EvalFnN world u32SpecDepth "UInt32::from_fields" [w] h w h :=
    fun _ _ h hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_from_fields_mkN cw hw h)
  have hffN : ∀ n w h, isU32Val n w → EvalFnN world u32SpecDepth "UInt32::from_field" [.field (n : F)] h w h :=
    fun _ _ h hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_from_field_mkN cw hw h)
  have hofN : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
      EvalFnN world u32SpecDepth (qualified "u32_of_field") [.field (n : F)] h w h :=
    fun _ _ h hn hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_u32_of_field_mkN cw hn hw h)
  have haddN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val ((a + b) % U32.base) wr →
      EvalFnN world u32SpecDepth "UInt32::add" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_add_mkN cw ha hb hr h)
  have hsubN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
      isU32Val ((U32.base + a - b) % U32.base) wr →
      EvalFnN world u32SpecDepth "UInt32::sub" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_sub_mkN cw ha hb hr h)
  have hxorN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (Nat.xor a b) wr →
      EvalFnN world u32SpecDepth "UInt32::xor" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_xor_mkN cw ha hb hr h)
  have horN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a ||| b) wr →
      EvalFnN world u32SpecDepth "UInt32::or" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_or_mkN cw ha hb hr h)
  have hshrN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a >>> (b % 32)) wr →
      EvalFnN world u32SpecDepth (qualified "u32_shr") [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_shr_mkN cw ha hb hr h)
  have hshlN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
      isU32Val ((a <<< (b % 32)) % U32.base) wr →
      EvalFnN world u32SpecDepth (qualified "u32_shl") [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_shl_mkN cw ha hb hr h)
  refine
    { toU32WorldSpec :=
        { fc := cw.fc
          peep :=
            { add := c.add
              add3 := c.add3
              xor := c.xor
              or := c.or
              rotr8 := fun _ _ _ _ _ ha ev => Peephole.u32Rotr8_contract_of_body lib.u32_rotr8 ha ev
              rotr16 := fun _ _ _ _ _ ha ev => Peephole.u32Rotr16_contract_of_body lib.u32_rotr16 ha ev
              xor_rotr7 := fun _ _ _ _ _ _ _ ha hb ev =>
                Peephole.u32XorRotr7_contract_of_body lib.u32_xor_rotr7
                  (fun a b _ _ _ ha' hb' e => eval_u8_xor_split7_of_raw lib.u8_xor_split7 hsplit7Raw ha' hb' e)
                  (fun x y _ _ _ _ _ e => by
                    obtain ⟨rfl, rfl⟩ := eval_u8_join_of_fn lib.u8_join7 e
                    exact ⟨rfl, by simp [Nat.cast_add]⟩)
                  ha hb ev
              xor_rotr12 := fun _ _ _ _ _ _ _ ha hb ev =>
                Peephole.u32XorRotr12_contract_of_body lib.u32_xor_rotr12
                  (fun a b _ _ _ ha' hb' e => eval_u8_xor_split4_of_raw lib.u8_xor_split4 hsplit4Raw ha' hb' e)
                  (fun x y _ _ _ _ _ e => by
                    obtain ⟨rfl, rfl⟩ := eval_u8_join_of_fn lib.u8_join4 e
                    exact ⟨rfl, by simp [Nat.cast_add]⟩)
                  ha hb ev
              to_bytes := c.to_bytes
              from_bytes := c.from_bytes
              u8_from_fields := fun v1 v2 h r h' ev => by
                obtain ⟨hr, rfl, a, b, ha, hb, hv1, hv2⟩ := c.u8_from_fields v1 v2 h r h' ev
                exact ⟨rfl, a, b, ha, hb, hv1, hv2, hr⟩
              shr := fun _ _ _ _ _ _ _ ha hb ev =>
                (eval_u32_shr cw.fc hbc tg hsplit32 hu24 hu56 hsub56 hmul56 hdm56 hpowL hpow hu32Shr ha hb ev).symm
              shl := fun _ _ _ _ _ _ _ ha hb ev =>
                (eval_u32_shl cw.fc hbc tg hsplit32 hu24 hu56 hsub56 hmul56 hdm56 hpowL hpow hu32Mul hu32Shl ha hb ev).symm }
          tg := tg
          from_fields_any := fun _ _ _ _ ev => eval_u32_from_fields_any_of_lib lib ev
          sub := fun a b wa wb h r h' ha hb ev => by
            have h1 := c.sub a b wa wb h r h' ha hb ev
            exact ⟨by rw [Nat.add_comm U32.base a]; exact h1.1, h1.2⟩
          and := c.and
          u32_of_field := fun _ _ _ _ ev => eval_u32_of_field_any cw.fc tg hu32Of ev
          u32_mul := fun _ _ _ _ _ _ _ ha hb ev =>
            (eval_u32_mul cw.fc tg hu32Mul ha hb ev).symm
          u32_sub_borrow := fun a b h r h' ha hb ev => by
            obtain ⟨wd, hwd, rfl, rfl⟩ := c.sub_borrow a b h r h' ha hb ev
            exact ⟨⟨wd, _, rfl, _, hwd⟩, rfl⟩
          u32_expand := fun _ _ _ _ ha ev => eval_u32_expand_of_fn cw.fc tg hexpand ha ev
          u32_compact_from_field := fun _ _ _ _ ev =>
            eval_u32_compact_from_field_of_fn tg hcompFromField ev
          u8_xor := fun a b h r h' ha hb ev => by
            obtain ⟨rfl, rfl⟩ := c.u8_xor a b h r h' ha hb ev
            exact ⟨⟨Nat.xor a b, U8Facts.xor_lt_256 ha hb, rfl⟩, rfl⟩
          u8_and := fun a b h r h' ha hb ev => by
            obtain ⟨rfl, rfl⟩ := c.u8_and a b h r h' ha hb ev
            exact ⟨⟨Nat.land a b, TypedWorld.land_lt_256 ha hb, rfl⟩, rfl⟩
          u8_or := fun a b h r h' ha hb ev => by
            obtain ⟨rfl, rfl⟩ := c.u8_or a b h r h' ha hb ev
            exact ⟨⟨Nat.lor a b, TypedWorld.lor_lt_256 ha hb, rfl⟩, rfl⟩
          compact_mk := fun n w h hw => (hcompactN n w h hw).toEvalFn
          compact_field_mk := fun x h => (hcfN x h).toEvalFn
          from_fields_mk := fun n w h hw => (hffsN n w h hw).toEvalFn
          from_field_mk := fun n w h hw => (hffN n w h hw).toEvalFn
          u32_of_field_mk := fun n w h hn hw => (hofN n w h hn hw).toEvalFn
          add_mk := fun a b wa wb wr h ha hb hr => (haddN a b wa wb wr h ha hb hr).toEvalFn
          sub_mk := fun a b wa wb wr h ha hb hr => (hsubN a b wa wb wr h ha hb hr).toEvalFn
          xor_mk := fun a b wa wb wr h ha hb hr => (hxorN a b wa wb wr h ha hb hr).toEvalFn
          or_mk := fun a b wa wb wr h ha hb hr => (horN a b wa wb wr h ha hb hr).toEvalFn
          shr_mk := fun a b wa wb wr h ha hb hr => (hshrN a b wa wb wr h ha hb hr).toEvalFn
          shl_mk := fun a b wa wb wr h ha hb hr => (hshlN a b wa wb wr h ha hb hr).toEvalFn }
      compact_mk_N := hcompactN
      compact_field_mk_N := hcfN
      from_fields_mk_N := hffsN
      from_field_mk_N := hffN
      u32_of_field_mk_N := hofN
      add_mk_N := haddN
      sub_mk_N := hsubN
      xor_mk_N := hxorN
      or_mk_N := horN
      shr_mk_N := hshrN
      shl_mk_N := hshlN }

end SoundnessAssembly

local macro "u32_spec_name" : tactic => `(tactic| first | decide | simp)

/-- **Base Constructor for `U32WorldSpecBounded` on Real `Aiur.Generic.Source F` (`S4-05`):**
any prepared `Generic.Source F` over a `FieldCompatible64 F` field passing
`checkU32WorldSpec s = true` (comprising `checkTypedTier s .u32`, `checkU32ExtraTables s`,
`checkU32LibTyped s`, and `checkU32ProgHelpers s`) constructively satisfies
`U32WorldSpecBounded s.world u32SpecDepth` at concrete call depth `u32SpecDepth = 16`. -/
theorem u32WorldSpecBounded_of_check (fc : FieldCompatible64 F) {s : Generic.Source F}
    (hchk : checkU32WorldSpec s = true) :
    U32WorldSpecBounded s.world u32SpecDepth := by
  simp only [checkU32WorldSpec, checkTypedTier, Bool.and_eq_true, and_assoc] at hchk
  obtain ⟨htables, hu32Fns, hextra, hlibT, hprog⟩ := hchk
  have tables := u8TablesMatch_of_check htables
  have lib := u32LibraryWorld_of_check s tables hu32Fns
  simp only [checkU32LibTyped, Bool.and_eq_true, and_assoc] at hlibT
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := hlibT
  simp only [checkU32ProgHelpers, Bool.and_eq_true, and_assoc] at hprog
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := hprog
  have cw : U32ConstructiveWorld s.world :=
    { fc := fc
      typed_arr4 := source_typed_array4 s
      typed_arr8 := source_typed_array8 s
      typed_tup2 := source_typed_tuple2 s
      range_pair_mk := fun _ _ ha hb h => evalFnN_u8_range_pair_source tables ha hb h
      raw_xor_mk := fun _ _ ha hb h => evalFnN_u8_raw_xor_source tables ha hb h
      p_u8_to_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l1
      p_u8_from_fields := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l2
      p_u8_raw_or := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l3
      p_u8_or := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l4
      p_u8_xor := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l5
      p_u32_to_bytes := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l6
      p_u32_compact_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l7
      p_u32_compact := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l8
      p_u32_from_fields := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l9
      p_u32_from_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l10
      p_u32_add := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l11
      p_u32_sub_borrow := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l12
      p_u32_sub := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l13
      p_u32_xor := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l14
      p_u32_or := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l15
      p_check_u24 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p1
      p_check_u56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p2
      p_split_32_24 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p3
      p_sub_borrow_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p4
      p_mul_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p5
      p_divmod_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p6
      p_pow_56_loop := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p7
      p_pow_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p8
      p_u32_mul := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p9
      p_u32_of_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p10
      p_u32_shr := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p11
      p_u32_shl := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p12 }
  exact u32WorldSpecBounded_of_worlds lib cw
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split4_source fc tables hextra ha hb ev)
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split7_source fc tables hextra ha hb ev)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) l16)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) l17)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p3)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p1)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p2)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p4)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p5)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p6)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p7)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p8)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p9)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p10)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p11)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p12)

private theorem checkHelperFnInList_sound {fns : List Fn} {h : Fn}
    (hc : checkHelperFnInList fns h = true) :
    ∃ g ∈ fns, g.name = h.name ∧ g.params.map Prod.fst = h.params.map Prod.fst ∧ g.body = h.body := by
  unfold checkHelperFnInList at hc
  cases hf : fns.find? (fun g => g.name == h.name) with
  | none => rw [hf] at hc; cases hc
  | some g =>
    rw [hf] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨g, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hc.1, hc.2⟩

omit [Field F] [DecidableEq F] in
private theorem worldHasFn_of_prepare_eq {w1 w2 : World F} {nm : String}
    {ps : List String} {body : Aiur.Generic.Expr F}
    (heq : ∀ a, w2.prepare nm a = w1.prepare nm a)
    (h : WorldHasFn w1 nm ps body) : WorldHasFn w2 nm ps body :=
  fun a ts locs e hp => h a ts locs e (by rw [← heq a]; exact hp)

omit [Field F] [DecidableEq F] in
private theorem worldProvidesFnTyped_of_prepare_eq {w1 w2 : World F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (heq : ∀ a, w2.prepare nm a = w1.prepare nm a)
    (h : WorldProvidesFnTyped w1 nm params body) : WorldProvidesFnTyped w2 nm params body :=
  fun a hty => by rw [heq a]; exact h a hty

omit [Field F] [DecidableEq F] in
private theorem stripProgWorld_prepare_plain_nonProg (w : World F) {nm : String}
    (hnd : nm.toList.head? ≠ some '$') (hnp : isProgQName nm = false)
    (a : List (SourceValue F)) :
    (stripProgWorld w).prepare nm a = w.prepare nm a := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  simp [stripProgWorld, hsym, Except.toOption, hnp]

omit [Field F] [DecidableEq F] in
private theorem stripProgAndSkipWorld_prepare_plain_nonProg (skip : List String) (w : World F)
    {nm : String} (hnd : nm.toList.head? ≠ some '$') (hnp : isProgQName nm = false)
    (hns : skip.contains nm = false) (a : List (SourceValue F)) :
    (stripProgAndSkipWorld skip w).prepare nm a = w.prepare nm a := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  simp only [stripProgAndSkipWorld, hsym, Except.toOption, hnp, hns,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- Pure `List Char` check for `"UInt8::"` or `"UInt32::"` library names
(reduces definitionally by `rfl`/`decide`). -/
def isU32LibQName (nm : String) : Bool :=
  nm.toList.take 7 == "UInt8::".toList || nm.toList.take 8 == "UInt32::".toList

private theorem head?_ne_dollar_of_u32Lib {nm : String} (h : isU32LibQName nm = true) :
    nm.toList.head? ≠ some '$' := by
  unfold isU32LibQName at h
  cases hl : nm.toList with
  | nil => simp
  | cons c cs =>
    rw [hl] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hc : c = 'U' := by
      rcases h with h8 | h32
      · have := congrArg List.head? h8; simpa [List.take] using this
      · have := congrArg List.head? h32; simpa [List.take] using this
    simp [hc]

private theorem isProgQName_false_of_u32Lib {nm : String} (h : isU32LibQName nm = true) :
    isProgQName nm = false := by
  unfold isU32LibQName at h
  unfold isProgQName
  cases hl : nm.toList with
  | nil => decide
  | cons c cs =>
    rw [hl] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hc : c = 'U' := by
      rcases h with h8 | h32
      · have := congrArg List.head? h8; simpa [List.take] using this
      · have := congrArg List.head? h32; simpa [List.take] using this
    subst hc
    simp [List.take]

private theorem u32LibraryWorld_map_prepare {w1 w2 : World F}
    (hprep : ∀ nm, isU32LibQName nm = true → ∀ a, w2.prepare nm a = w1.prepare nm a)
    (hback : ∀ nm args h r h', isU32LibQName nm = true →
      EvalFn w2 nm args h r h' → EvalFn w1 nm args h r h')
    (lib0 : U32LibraryWorld w1) : U32LibraryWorld w2 :=
  { maps :=
      { range_pair := fun v1 v2 h r h' ev => lib0.maps.range_pair v1 v2 h r h' (hback _ _ _ _ _ rfl ev)
        raw_xor := fun v1 v2 h r h' ev => lib0.maps.raw_xor v1 v2 h r h' (hback _ _ _ _ _ rfl ev)
        raw_sum_byte := fun v h r h' ev => lib0.maps.raw_sum_byte v h r h' (hback _ _ _ _ _ rfl ev) }
    u8_to_field := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_to_field
    u8_from_fields := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_from_fields
    u8_raw_and := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_raw_and
    u8_raw_or := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_raw_or
    u8_and := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_and
    u8_or := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_or
    u8_xor := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_xor
    u8_xor_split4 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_xor_split4
    u8_xor_split7 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_xor_split7
    u8_join4 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_join4
    u8_join7 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_join7
    u32_from_bytes := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_from_bytes
    u32_to_bytes := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_to_bytes
    u32_compact_field := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_compact_field
    u32_compact := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_compact
    u32_from_fields := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_from_fields
    u32_from_field := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_from_field
    u32_add := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_add
    u32_add3 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_add3
    u32_sub_borrow := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_sub_borrow
    u32_sub := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_sub
    u32_compact_less_than := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_compact_less_than
    u32_less_than := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_less_than
    u32_xor := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_xor
    u32_and := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_and
    u32_or := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_or
    u32_rotr8 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_rotr8
    u32_rotr16 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_rotr16
    u32_xor_rotr7 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_xor_rotr7
    u32_xor_rotr12 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_xor_rotr12 }

private theorem u32ConstructiveWorld_overlay (fc : FieldCompatible64 F)
    {base : World F} {s : Generic.Source F} {fns : List Fn}
    (tables : U8TablesMatch s)
    (haux : SameAuxWorld (overlayWorld base fns) s.world)
    (hprep : ∀ nm, isU32LibQName nm = true → ∀ a, (overlayWorld base fns).prepare nm a = s.world.prepare nm a)
    (hlibT : checkU32LibTyped s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32ConstructiveWorld (overlayWorld base fns) := by
  simp only [checkU32LibTyped, Bool.and_eq_true, and_assoc] at hlibT
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, _, _⟩ := hlibT
  simp only [checkU32HelpersInFns, Bool.and_eq_true, and_assoc] at hhelpers
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hhelpers
  have hProvAll := overlayWorld_providesFns base hnd
  have mkProv : ∀ {h : Fn} {params : List (String × Aiur.Ty)},
      params.map Prod.fst = h.params.map Prod.fst →
      checkHelperFnInList fns h = true →
      WorldProvidesFnTyped (overlayWorld base fns) (qualified h.name) params
        (qualifyExprF F h.body) := by
    intro h params hpm hc
    obtain ⟨g, hg, hn, hp, hb⟩ := checkHelperFnInList_sound hc
    have hw := hProvAll g hg
    rw [hn, hp, ← hpm, hb] at hw
    exact hw.toTyped
  have mkLibP : ∀ {nm : String} {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F},
      isU32LibQName nm = true →
      (params.all fun p => isEnumFreeCoreTy p.2) = true →
      checkFnTyped s nm params body = true →
      WorldProvidesFnTyped (overlayWorld base fns) nm params body :=
    fun hnm hef hc =>
      worldProvidesFnTyped_of_prepare_eq (hprep _ hnm)
        (worldProvidesFnTyped_of_checkFnTyped (head?_ne_dollar_of_u32Lib hnm) hef hc)
  exact
    { fc := fc
      typed_arr4 := fun b0 b1 b2 b3 => by rw [haux.typed_eq]; exact source_typed_array4 s b0 b1 b2 b3
      typed_arr8 := fun b0 b1 b2 b3 b4 b5 b6 b7 => by
        rw [haux.typed_eq]; exact source_typed_array8 s b0 b1 b2 b3 b4 b5 b6 b7
      typed_tup2 := fun a b => by rw [haux.typed_eq]; exact source_typed_tuple2 s a b
      range_pair_mk := fun _ _ ha hb _ =>
        .intro (by rw [hprep _ rfl]; exact prepare_u8_range_pair_source tables ha hb) (.tuple .nil)
      raw_xor_mk := fun _ _ ha hb _ =>
        .intro (by rw [hprep _ rfl]; exact prepare_u8_raw_xor_source tables ha hb) .literal
      p_u8_to_field := mkLibP rfl (by decide) l1
      p_u8_from_fields := mkLibP rfl (by decide) l2
      p_u8_raw_or := mkLibP rfl (by decide) l3
      p_u8_or := mkLibP rfl (by decide) l4
      p_u8_xor := mkLibP rfl (by decide) l5
      p_u32_to_bytes := mkLibP rfl (by decide) l6
      p_u32_compact_field := mkLibP rfl (by decide) l7
      p_u32_compact := mkLibP rfl (by decide) l8
      p_u32_from_fields := mkLibP rfl (by decide) l9
      p_u32_from_field := mkLibP rfl (by decide) l10
      p_u32_add := mkLibP rfl (by decide) l11
      p_u32_sub_borrow := mkLibP rfl (by decide) l12
      p_u32_sub := mkLibP rfl (by decide) l13
      p_u32_xor := mkLibP rfl (by decide) l14
      p_u32_or := mkLibP rfl (by decide) l15
      p_check_u24 := mkProv rfl q1
      p_check_u56 := mkProv rfl q2
      p_split_32_24 := mkProv rfl q3
      p_sub_borrow_56 := mkProv rfl q4
      p_mul_56 := mkProv rfl q5
      p_divmod_56 := mkProv rfl q6
      p_pow_56_loop := mkProv rfl q7
      p_pow_56 := mkProv rfl q8
      p_u32_mul := mkProv rfl q9
      p_u32_of_field := mkProv rfl q10
      p_u32_shr := mkProv rfl q11
      p_u32_shl := mkProv rfl q12 }

private theorem u32WorldSpecBounded_overlay_of_check (fc : FieldCompatible64 F)
    {base : World F} {s : Generic.Source F} {fns : List Fn}
    (haux : SameAuxWorld (overlayWorld base fns) s.world)
    (hprep : ∀ nm, isU32LibQName nm = true → ∀ a, (overlayWorld base fns).prepare nm a = s.world.prepare nm a)
    (hback : ∀ nm args h r h', isU32LibQName nm = true →
      EvalFn (overlayWorld base fns) nm args h r h' → EvalFn s.world nm args h r h')
    (htier : checkTypedTier s .u32 = true)
    (hextra : checkU32ExtraTables s = true)
    (hlibT : checkU32LibTyped s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32WorldSpecBounded (overlayWorld base fns) u32SpecDepth := by
  simp only [checkTypedTier, Bool.and_eq_true] at htier
  obtain ⟨htables, hu32Fns⟩ := htier
  have tables := u8TablesMatch_of_check htables
  have libU := u32LibraryWorld_map_prepare hprep hback (u32LibraryWorld_of_check s tables hu32Fns)
  have cw := u32ConstructiveWorld_overlay fc tables haux hprep hlibT hnd hhelpers
  simp only [checkU32LibTyped, Bool.and_eq_true, and_assoc] at hlibT
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l16, l17⟩ := hlibT
  simp only [checkU32HelpersInFns, Bool.and_eq_true, and_assoc] at hhelpers
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hhelpers
  have hHasAll := overlayWorld_hasFns base hnd
  have mkHas : ∀ {h : Fn}, checkHelperFnInList fns h = true →
      WorldHasFn (overlayWorld base fns) (qualified h.name) (h.params.map Prod.fst)
        (qualifyExprF F h.body) := by
    intro h hc
    obtain ⟨g, hg, hn, hp, hb⟩ := checkHelperFnInList_sound hc
    have hw := hHasAll g hg
    rw [hn, hp, hb] at hw
    exact hw
  exact u32WorldSpecBounded_of_worlds libU cw
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split4_source fc tables hextra ha hb (hback _ _ _ _ _ rfl ev))
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split7_source fc tables hextra ha hb (hback _ _ _ _ _ rfl ev))
    (worldHasFn_of_prepare_eq (hprep _ rfl) (worldHasFn_of_checkFnTyped (head?_ne_dollar_of_u32Lib rfl) l16))
    (worldHasFn_of_prepare_eq (hprep _ rfl) (worldHasFn_of_checkFnTyped (head?_ne_dollar_of_u32Lib rfl) l17))
    (mkHas q3) (mkHas q1) (mkHas q2) (mkHas q4) (mkHas q5) (mkHas q6)
    (mkHas q7) (mkHas q8) (mkHas q9) (mkHas q10) (mkHas q11) (mkHas q12)

/-- **Constructive `U32WorldSpecBounded` on `unfusedWorld s.world fns`:**
discharges `spec0 : U32WorldSpecBounded (unfusedWorld s.world fns) u32SpecDepth`
directly from library checks on `s` (`checkTypedTier s .u32`, `checkU32ExtraTables s`,
`checkU32LibTyped s`, `checkLibNoProgCalls s`) plus `checkU32HelpersInFns fns`. -/
theorem u32WorldSpecBounded_unfusedWorld_of_check (fc : FieldCompatible64 F)
    {s : Generic.Source F} {fns : List Fn}
    (htier : checkTypedTier s .u32 = true)
    (hextra : checkU32ExtraTables s = true)
    (hlibT : checkU32LibTyped s = true)
    (hlibNoProg : checkLibNoProgCalls s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32WorldSpecBounded (unfusedWorld s.world fns) u32SpecDepth :=
  u32WorldSpecBounded_overlay_of_check fc (sameAuxWorld_unfusedWorld s.world fns)
    (fun nm hnm a => by
      rw [overlayWorld_prepare_nonProg _ _ (isProgQName_false_of_u32Lib hnm) a,
        stripProgWorld_prepare_plain_nonProg s.world (head?_ne_dollar_of_u32Lib hnm)
          (isProgQName_false_of_u32Lib hnm) a])
    (fun _ _ _ _ _ hnm ev =>
      evalFn_unfusedWorld_to_source hlibNoProg fns (isProgQName_false_of_u32Lib hnm) ev)
    htier hextra hlibT hnd hhelpers

/-- **Constructive `U32WorldSpecBounded` on `unfusedWorldExcept skip s.world fns`:**
discharges `spec0 : U32WorldSpecBounded (unfusedWorldExcept skip s.world fns) u32SpecDepth`
whenever `skip` contains no `"UInt8::"` or `"UInt32::"` names (`!isU32LibQName nm`). -/
theorem u32WorldSpecBounded_unfusedWorldExcept_of_check (fc : FieldCompatible64 F)
    {skip : List String} {s : Generic.Source F} {fns : List Fn}
    (hskipU32 : skip.all (fun nm => !isU32LibQName nm) = true)
    (htier : checkTypedTier s .u32 = true)
    (hextra : checkU32ExtraTables s = true)
    (hlibT : checkU32LibTyped s = true)
    (hlibNoProg : checkLibNoProgCallsExcept skip s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32WorldSpecBounded (unfusedWorldExcept skip s.world fns) u32SpecDepth :=
  u32WorldSpecBounded_overlay_of_check fc (sameAuxWorld_unfusedWorldExcept skip s.world fns)
    (fun nm hnm a => by
      have hnotSkip : skip.contains nm = false := by
        cases hc : skip.contains nm with
        | false => rfl
        | true =>
          have h1 := List.all_eq_true.mp hskipU32 nm (List.contains_iff_mem.mp hc)
          simp [hnm] at h1
      rw [overlayWorld_prepare_nonProg _ _ (isProgQName_false_of_u32Lib hnm) a,
        stripProgAndSkipWorld_prepare_plain_nonProg skip s.world (head?_ne_dollar_of_u32Lib hnm)
          (isProgQName_false_of_u32Lib hnm) hnotSkip a])
    (fun _ _ _ _ _ hnm ev =>
      evalFn_unfusedWorldExcept_to_source hlibNoProg fns (isProgQName_false_of_u32Lib hnm) ev)
    htier hextra hlibT hnd hhelpers

/-! ### Part 6E: Concrete Real `Generic.Source Goldilocks.F` Non-Vacuity Witness (`S4-05`) -/

section NonVacuityWitness

private def tblPairInputs (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_inputs"
    rowType := .tuple [.field, .field]
    rows := u8PairDomain.map fun (a, b) => .tuple [.field (a : F), .field (b : F)] }

private def tblPairUnits (F : Type) : Aiur.Table F :=
  { name := "UInt8::pair_units"
    rowType := .tuple []
    rows := u8PairDomain.map fun _ => .tuple [] }

private def tblPairXors (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_xors"
    rowType := .field
    rows := u8PairDomain.map fun (a, b) => .field ((Nat.xor a b : Nat) : F) }

private def tblPairXorParts4 (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_xor_parts4"
    rowType := .tuple [.field, .field]
    rows := u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
              .field (((Nat.xor a b % 16) * 16 : Nat) : F)] }

private def tblPairXorParts7 (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_xor_parts7"
    rowType := .tuple [.field, .field]
    rows := u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
              .field (((Nat.xor a b % 128) * 2 : Nat) : F)] }

private def tblSumInputs (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::sum_inputs"
    rowType := .tuple [.field]
    rows := (Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : F)] }

private def tblSumBytes (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::sum_bytes"
    rowType := .field
    rows := (Carry.rows 256 768).map fun (_, b) => .field (b : F) }

/-- Static tables and maps for the concrete `U32WorldSpecBounded` witness source over `F`. -/
def u32SpecWitnessTables (F : Type) [Field F] [DecidableEq F] : Aiur.Program F :=
  { functions := []
    enums := []
    tables :=
      [ tblPairInputs F, tblPairUnits F, tblPairXors F,
        tblPairXorParts4 F, tblPairXorParts7 F,
        tblSumInputs F, tblSumBytes F ]
    maps :=
      [ { name := "UInt8::range_pair"
          params := [("a", .field), ("b", .field)]
          result := .tuple []
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_units" }
      , { name := "UInt8::raw_xor"
          params := [("a", .field), ("b", .field)]
          result := .field
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_xors" }
      , { name := "UInt8::raw_xor_split4"
          params := [("a", .field), ("b", .field)]
          result := .tuple [.field, .field]
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_xor_parts4" }
      , { name := "UInt8::raw_xor_split7"
          params := [("a", .field), ("b", .field)]
          result := .tuple [.field, .field]
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_xor_parts7" }
      , { name := "UInt8::raw_sum_byte"
          params := [("sum", .field)]
          result := .field
          input := "UInt8::sum_inputs"
          output := "UInt8::sum_bytes" } ] }

private theorem fst_mem_of_mem_zipIdx {α : Type} :
    ∀ {xs : List α} {k : Nat} {e : α × Nat}, e ∈ xs.zipIdx k → e.1 ∈ xs
  | [], _, _, h => by simp [List.zipIdx] at h
  | x :: xs, k, e, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fst_mem_of_mem_zipIdx htl)

private theorem forIn_list_ok {α ε : Type} (xs : List α) (f : α → Except ε Unit)
    (hall : ∀ x ∈ xs, f x = Except.ok ()) :
    forIn xs PUnit.unit (fun x _ => do f x; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.forIn_cons, hall hd List.mem_cons_self]
    simp only [bind, Except.bind, pure, Except.pure]
    exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem u8PairDomain_nodup : u8PairDomain.Nodup := by
  unfold u8PairDomain
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij p hp1 hp2
  simp only [List.mem_map, List.mem_range] at hp1 hp2
  obtain ⟨b1, _, rfl⟩ := hp1
  obtain ⟨b2, _, hEq⟩ := hp2
  have h1 := (Prod.mk.inj hEq).1
  simp only [List.getElem_range] at h1
  omega

omit [DecidableEq F] in
private theorem pairInputs_nodup (fc : FieldCompatible64 F) :
    (tblPairInputs F).rows.Nodup := by
  simp only [tblPairInputs]
  rw [List.nodup_map_iff_inj_on u8PairDomain_nodup]
  intro p1 hp1 p2 hp2 hEq
  rcases p1 with ⟨a1, b1⟩
  rcases p2 with ⟨a2, b2⟩
  simp only [u8PairDomain, List.mem_flatMap, List.mem_map, List.mem_range] at hp1 hp2
  obtain ⟨a1', ha1, b1', hb1, h1⟩ := hp1; cases h1
  obtain ⟨a2', ha2, b2', hb2, h2⟩ := hp2; cases h2
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hEq
  have ea : a1 = a2 := fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq.1
  have eb : b1 = b2 := fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq.2
  subst ea eb; rfl

omit [DecidableEq F] in
private theorem sumInputs_nodup (fc : FieldCompatible64 F) :
    (tblSumInputs F).rows.Nodup := by
  have hrw : (tblSumInputs F).rows =
      (List.range 768).map (fun n : Nat => (Value.tuple [.field (n : F)] : Constant F)) := by
    simp only [tblSumInputs, Carry.rows, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [hrw, List.nodup_map_iff_inj_on List.nodup_range]
  intro n1 hn1 n2 hn2 hEq
  have h1 := List.mem_range.mp hn1
  have h2 := List.mem_range.mp hn2
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hEq
  exact fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq

private theorem list_find?_cons_false {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : p a = false) : (a :: xs).find? p = xs.find? p := by
  simp [List.find?, h]

private theorem list_find?_cons_true {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : p a = true) : (a :: xs).find? p = some a := by
  simp [List.find?, h]

private theorem map_eq_of_eq {α β : Type} {xs ys : List α} {f g : α → β}
    (hxs : xs = ys) (hfg : ∀ x, f x = g x) : xs.map f = ys.map g := by
  subst hxs; exact List.map_congr_left fun x _ => hfg x

omit [Field F] in
private theorem checkTable_of_find {s : Generic.Source F} {nm : String} {t : Aiur.Table F}
    {rows : List (Constant F)}
    (hf : s.tables.findTable? nm = some t) (hr : t.rows = rows) :
    World.checkTable s nm rows = true := by
  simp only [World.checkTable, hf, hr, decide_true]

private theorem u32SpecWitnessTables_findTable?_0 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_inputs" = some (tblPairInputs F) :=
  list_find?_cons_true (by simp only [tblPairInputs]; decide)

private theorem u32SpecWitnessTables_findTable?_1 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_units" = some (tblPairUnits F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairUnits]; decide))

private theorem u32SpecWitnessTables_findTable?_2 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_xors" = some (tblPairXors F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairXors]; decide))

private theorem u32SpecWitnessTables_findTable?_3 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_xor_parts4" = some (tblPairXorParts4 F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairXorParts4]; decide))

private theorem u32SpecWitnessTables_findTable?_4 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_xor_parts7" = some (tblPairXorParts7 F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts4]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairXorParts7]; decide))

private theorem u32SpecWitnessTables_findTable?_5 :
    (u32SpecWitnessTables F).findTable? "UInt8::sum_inputs" = some (tblSumInputs F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts4]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts7]; decide)).trans
  (list_find?_cons_true (by simp only [tblSumInputs]; decide))

private theorem u32SpecWitnessTables_findTable?_6 :
    (u32SpecWitnessTables F).findTable? "UInt8::sum_bytes" = some (tblSumBytes F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts4]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts7]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblSumInputs]; decide)).trans
  (list_find?_cons_true (by simp only [tblSumBytes]; decide))

private theorem witness_checkNames_field : Aiur.Ty.checkNames [] .field = .ok () := by
  simp [Aiur.Ty.checkNames]

private theorem witness_checkNames_tup0 : Aiur.Ty.checkNames [] (.tuple []) = .ok () := by
  simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]

private theorem witness_checkNames_tup1 : Aiur.Ty.checkNames [] (.tuple [.field]) = .ok () := by
  simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]

private theorem witness_checkNames_tup2 :
    Aiur.Ty.checkNames [] (.tuple [.field, .field]) = .ok () := by
  simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_field : Aiur.Ty.pointerFree [] .field = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_field,
    bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_tup0 : Aiur.Ty.pointerFree [] (.tuple []) = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_tup0,
    List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_tup1 : Aiur.Ty.pointerFree [] (.tuple [.field]) = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_tup1,
    List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_tup2 :
    Aiur.Ty.pointerFree [] (.tuple [.field, .field]) = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_tup2,
    List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]

private theorem witness_checkTable_ok (t : Aiur.Table F)
    (ht : t ∈ (u32SpecWitnessTables F).tables)
    (hall : ∀ r ∈ t.rows, r.type = t.rowType ∧ r.wellFormed [] = true) :
    Aiur.checkTable (u32SpecWitnessTables F) t = .ok () := by
  let P := u32SpecWitnessTables F
  have hPE : P.enums = [] := rfl
  have hbasic : (t.rowType.checkNames P.enums).mapError Aiur.CheckError.invalidDeclarations = .ok () ∧
      Aiur.requirePointerFree P.enums s!"table '{t.name}'" t.rowType = .ok () := by
    rw [hPE]
    simp only [u32SpecWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tblPairInputs, tblPairUnits, tblPairXors, tblPairXorParts4, tblPairXorParts7,
        tblSumInputs, tblSumBytes, Aiur.requirePointerFree, Except.mapError,
        witness_checkNames_field, witness_checkNames_tup0, witness_checkNames_tup1, witness_checkNames_tup2,
        witness_pointerFree_field, witness_pointerFree_tup0, witness_pointerFree_tup1, witness_pointerFree_tup2,
        ↓reduceIte, and_self]
  unfold Aiur.checkTable
  rw [hbasic.1, hbasic.2]
  have hrows := forIn_list_ok (t.rows.zipIdx) (Aiur.checkTableRow P t) fun e he => by
    have h1 := hall e.1 (fst_mem_of_mem_zipIdx he)
    simp [Aiur.checkTableRow, hPE, h1.1, h1.2]
  show (do
    Except.ok ()
    Except.ok ()
    forIn (t.rows.zipIdx) PUnit.unit (fun entry _ => do Aiur.checkTableRow P t entry; pure (ForInStep.yield PUnit.unit))
    pure PUnit.unit) = Except.ok ()
  rw [hrows]; rfl

private theorem witness_forIn_tables_ok :
    forIn (u32SpecWitnessTables F).tables PUnit.unit
      (fun table _ => do Aiur.checkTable (u32SpecWitnessTables F) table; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  refine forIn_list_ok (u32SpecWitnessTables F).tables (Aiur.checkTable (u32SpecWitnessTables F)) fun t ht => ?_
  refine witness_checkTable_ok t ht ?_
  simp only [u32SpecWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro r hr
      simp only [tblPairInputs, tblPairUnits, tblPairXors, tblPairXorParts4, tblPairXorParts7,
        tblSumInputs, tblSumBytes, List.mem_map] at hr ⊢
      obtain ⟨⟨_, _⟩, _, rfl⟩ := hr
      simp [Value.type, Value.wellFormed]

omit [Field F] in
private theorem checkMap_ok_generic (P : Aiur.Program F) (m : Aiur.MapDecl)
    (tIn tOut : Aiur.Table F)
    (hPE : P.enums = [])
    (hParams : ∀ p ∈ m.params, p.2.checkNames [] = .ok ())
    (hRes : m.result.checkNames [] = .ok ())
    (hPfIn : Aiur.Ty.pointerFree [] (.tuple (m.params.map Prod.snd)) = true)
    (hPfOut : Aiur.Ty.pointerFree [] m.result = true)
    (hDup : Aiur.findDuplicate (m.params.map Prod.fst) [] = none)
    (hIn : P.findTable? m.input = some tIn)
    (hOut : P.findTable? m.output = some tOut)
    (hRtIn : tIn.rowType = .tuple (m.params.map Prod.snd))
    (hRtOut : tOut.rowType = m.result)
    (hLen : tIn.rows.length = tOut.rows.length)
    (hNd : Aiur.tableRowsNodup tIn.rows = true) :
    Aiur.checkMap P m = .ok () := by
  unfold Aiur.checkMap
  rw [hPE]
  have hfor := forIn_list_ok m.params
    (fun p => (p.2.checkNames []).mapError Aiur.CheckError.invalidDeclarations)
    (fun p hp => by rw [hParams p hp]; rfl)
  simp only [bind, Except.bind, pure, Except.pure] at hfor ⊢
  rw [hfor, hRes, hDup, hIn, hOut]
  dsimp only
  rw [hRtIn, hRtOut, hLen, hNd]
  simp only [Aiur.requireType, Aiur.requirePointerFree, hPfIn, hPfOut,
    Except.mapError, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem witness_forIn_maps_ok (fc : FieldCompatible64 F) :
    forIn (u32SpecWitnessTables F).maps PUnit.unit
      (fun map _ => do Aiur.checkMap (u32SpecWitnessTables F) map; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  let P := u32SpecWitnessTables F
  have hPE : P.enums = [] := rfl
  have hpnd : Aiur.tableRowsNodup (tblPairInputs F).rows = true := by
    rw [Aiur.tableRowsNodup_eq]; exact decide_eq_true (pairInputs_nodup fc)
  have hsnd : Aiur.tableRowsNodup (tblSumInputs F).rows = true := by
    rw [Aiur.tableRowsNodup_eq]; exact decide_eq_true (sumInputs_nodup fc)
  have hlen01 : (tblPairInputs F).rows.length = (tblPairUnits F).rows.length := by
    simp only [tblPairInputs, tblPairUnits, List.length_map]
  have hlen02 : (tblPairInputs F).rows.length = (tblPairXors F).rows.length := by
    simp only [tblPairInputs, tblPairXors, List.length_map]
  have hlen03 : (tblPairInputs F).rows.length = (tblPairXorParts4 F).rows.length := by
    simp only [tblPairInputs, tblPairXorParts4, List.length_map]
  have hlen04 : (tblPairInputs F).rows.length = (tblPairXorParts7 F).rows.length := by
    simp only [tblPairInputs, tblPairXorParts7, List.length_map]
  have hlen56 : (tblSumInputs F).rows.length = (tblSumBytes F).rows.length := by
    simp only [tblSumInputs, tblSumBytes, List.length_map]
  have hdup2 : Aiur.findDuplicate ["a", "b"] [] = none := by decide
  have hdup1 : Aiur.findDuplicate ["sum"] [] = none := by decide
  refine forIn_list_ok P.maps (Aiur.checkMap P) fun m hm => ?_
  simp only [P, u32SpecWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairUnits F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_tup0 witness_pointerFree_tup2 witness_pointerFree_tup0 hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_1 rfl rfl hlen01 hpnd
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairXors F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_field witness_pointerFree_tup2 witness_pointerFree_field hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_2 rfl rfl hlen02 hpnd
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairXorParts4 F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_tup2 witness_pointerFree_tup2 witness_pointerFree_tup2 hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_3 rfl rfl hlen03 hpnd
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairXorParts7 F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_tup2 witness_pointerFree_tup2 witness_pointerFree_tup2 hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_4 rfl rfl hlen04 hpnd
  · exact checkMap_ok_generic P _ (tblSumInputs F) (tblSumBytes F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl; exact witness_checkNames_field)
      witness_checkNames_field witness_pointerFree_tup1 witness_pointerFree_field hdup1
      u32SpecWitnessTables_findTable?_5 u32SpecWitnessTables_findTable?_6 rfl rfl hlen56 hsnd

omit [Field F] in
private theorem checkTables_ok_generic (P : Aiur.Program F)
    (hnd : Aiur.findDuplicate (P.tables.map (·.name)) [] = none)
    (hT : forIn P.tables PUnit.unit (fun t _ => do Aiur.checkTable P t; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit)
    (hM : forIn P.maps PUnit.unit (fun m _ => do Aiur.checkMap P m; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit) :
    Aiur.checkTables P = .ok () := by
  unfold Aiur.checkTables
  rw [hnd]
  simp only [bind, Except.bind, pure, Except.pure] at hT hM ⊢
  rw [hT, hM]

omit [Field F] in
private theorem typecheck_noFns_ok_generic (P : Aiur.Program F)
    (hPE : P.enums = [])
    (hPF : P.functions = [])
    (hnd : Aiur.findDuplicate (P.functions.map (·.name) ++ P.maps.map (·.name)) [] = none)
    (hts : Aiur.checkTables P = .ok ()) :
    Aiur.typecheck P = .ok () := by
  unfold Aiur.typecheck
  have hdecls : (Aiur.checkDeclarations ([] : Aiur.Declarations)).mapError
      Aiur.CheckError.invalidDeclarations = .ok () := by
    simp [Aiur.checkDeclarations, Aiur.duplicateName, Except.mapError, forIn, bind, Except.bind, pure, Except.pure]
  rw [hPE, hdecls, hnd, hts, hPF]
  simp [forIn, bind, Except.bind, pure, Except.pure]

/-- Symbolic kernel proof that `Aiur.typecheck (u32SpecWitnessTables F) = .ok ()` over
any `FieldCompatible64 F` field (no 65,536-row kernel expansion!). -/
theorem u32SpecWitnessTables_typecheck (fc : FieldCompatible64 F) :
    Aiur.typecheck (u32SpecWitnessTables F) = .ok () := by
  have hTnames : (u32SpecWitnessTables F).tables.map (·.name) =
      ["UInt8::pair_inputs", "UInt8::pair_units", "UInt8::pair_xors",
       "UInt8::pair_xor_parts4", "UInt8::pair_xor_parts7",
       "UInt8::sum_inputs", "UInt8::sum_bytes"] := by
    simp only [u32SpecWitnessTables, List.map, tblPairInputs, tblPairUnits, tblPairXors,
      tblPairXorParts4, tblPairXorParts7, tblSumInputs, tblSumBytes]
  have hndT : Aiur.findDuplicate ((u32SpecWitnessTables F).tables.map (·.name)) [] = none := by
    rw [hTnames]; decide
  have hMnames : (u32SpecWitnessTables F).functions.map (·.name) ++ (u32SpecWitnessTables F).maps.map (·.name) =
      ["UInt8::range_pair", "UInt8::raw_xor", "UInt8::raw_xor_split4",
       "UInt8::raw_xor_split7", "UInt8::raw_sum_byte"] := rfl
  have hndF : Aiur.findDuplicate ((u32SpecWitnessTables F).functions.map (·.name) ++
      (u32SpecWitnessTables F).maps.map (·.name)) [] = none := by
    rw [hMnames]; decide
  exact typecheck_noFns_ok_generic (u32SpecWitnessTables F) rfl rfl hndF
    (checkTables_ok_generic (u32SpecWitnessTables F) hndT witness_forIn_tables_ok (witness_forIn_maps_ok fc))

private def u32ArrTy : Aiur.Generic.Ty := .array .field 4
private def pairFieldTy : Aiur.Generic.Ty := .tuple [.field, .field]

private def mkWitnessProgFn (F : Type) [NatCast F] (f : Fn) : Aiur.Generic.Function F :=
  { name := qualified f.name
    params := f.params.map fun (n, t) => (n, if t == u32Ty then u32ArrTy else t)
    result := if f.result == u32Ty then u32ArrTy else f.result
    body := qualifyExprF F f.body
    isInline := f.isInline }

/-- Concrete `Generic.Program F` containing all 32 elaborated `UInt8`/`UInt32` library
functions plus the 12 elaborated `Prog::` arithmetic & `UInt32` helpers. -/
def u32SpecWitnessProgram (F : Type) [Field F] : Aiur.Generic.Program F :=
  { functions :=
      [ { name := "UInt8::to_field", params := [("byte", .field)], result := .field, body := u8ToFieldExpr }
      , { name := "UInt8::from_fields", params := [("a", .field), ("b", .field)], result := pairFieldTy, body := u8FromFieldsExpr }
      , { name := "UInt8::raw_and", params := [("a", .field), ("b", .field)], result := .field, body := u8RawAndExpr }
      , { name := "UInt8::raw_or", params := [("a", .field), ("b", .field)], result := .field, body := u8RawOrExpr }
      , { name := "UInt8::and", params := [("a", .field), ("b", .field)], result := .field, body := u8AndExpr }
      , { name := "UInt8::or", params := [("a", .field), ("b", .field)], result := .field, body := u8OrExpr }
      , { name := "UInt8::xor", params := [("a", .field), ("b", .field)], result := .field, body := u8XorExpr }
      , { name := "UInt8::xor_split4", params := [("a", .field), ("b", .field)], result := pairFieldTy, body := u8XorSplit4Body }
      , { name := "UInt8::xor_split7", params := [("a", .field), ("b", .field)], result := pairFieldTy, body := u8XorSplit7Body }
      , { name := "UInt8::join4", params := [("high", pairFieldTy), ("low", pairFieldTy)], result := .field, body := u8JoinBody }
      , { name := "UInt8::join7", params := [("high", pairFieldTy), ("low", pairFieldTy)], result := .field, body := u8JoinBody }
      , { name := "UInt32::from_bytes", params := [("bytes", u32ArrTy)], result := u32ArrTy, body := u32FromBytesBody }
      , { name := "UInt32::to_bytes", params := [("word", u32ArrTy)], result := u32ArrTy, body := u32ToBytesBody }
      , { name := "UInt32::compact_field", params := [("word", .field)], result := .field, body := u32CompactFieldBody }
      , { name := "UInt32::compact", params := [("word", u32ArrTy)], result := .field, body := u32CompactBody }
      , { name := "UInt32::from_fields", params := [("raw", u32ArrTy)], result := u32ArrTy, body := u32FromFieldsBody }
      , { name := "UInt32::from_field", params := [("value", .field)], result := u32ArrTy, body := u32FromFieldBody }
      , { name := "UInt32::add", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32AddBody }
      , { name := "UInt32::add3", params := [("a", u32ArrTy), ("b", u32ArrTy), ("c", u32ArrTy)], result := u32ArrTy, body := u32Add3Body }
      , { name := "UInt32::sub_borrow", params := [("a", .field), ("b", .field)], result := .tuple [u32ArrTy, .field], body := u32SubBorrowBody }
      , { name := "UInt32::sub", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32SubBody }
      , { name := "UInt32::compact_less_than", params := [("a", .field), ("b", .field)], result := .field, body := u32CompactLessThanBody }
      , { name := "UInt32::less_than", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := .field, body := u32LessThanBody }
      , { name := "UInt32::xor", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32BitwiseBody "UInt8::xor" }
      , { name := "UInt32::and", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32BitwiseBody "UInt8::and" }
      , { name := "UInt32::or", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32BitwiseBody "UInt8::or" }
      , { name := "UInt32::rotr8", params := [("a", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32Rotr8Body }
      , { name := "UInt32::rotr16", params := [("a", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32Rotr16Body }
      , { name := "UInt32::xor_rotr7", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32XorRotr7Body }
      , { name := "UInt32::xor_rotr12", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32XorRotr12Body }
      , { name := "UInt32::expand", params := [("word", .field)], result := u32ArrTy, body := u32ExpandBody }
      , { name := "UInt32::compact_from_field", params := [("value", .field)], result := .field, body := u32CompactFromFieldBody }
      , mkWitnessProgFn F (checkU24Fn true)
      , mkWitnessProgFn F (checkU56Fn true)
      , mkWitnessProgFn F (split32_24Fn true)
      , mkWitnessProgFn F (subBorrow56Fn true)
      , mkWitnessProgFn F mul56Fn
      , mkWitnessProgFn F divmod56Fn
      , mkWitnessProgFn F pow56LoopFn
      , mkWitnessProgFn F pow56Fn
      , mkWitnessProgFn F u32MulFn
      , mkWitnessProgFn F u32OfFieldFn
      , mkWitnessProgFn F u32ShrFn
      , mkWitnessProgFn F u32ShlFn ] }

/-- Real concrete `Aiur.Generic.Source F` inhabiting `U32WorldSpecBounded` over any
`FieldCompatible64 F` field (including `Aiur.Library.U32.Goldilocks.F`). -/
def u32SpecWitnessSource (F : Type) [Field F] [DecidableEq F] (fc : FieldCompatible64 F) :
    Generic.Source F :=
  ⟨u32SpecWitnessProgram F, u32SpecWitnessTables F, u32SpecWitnessTables_typecheck fc⟩

omit [Field F] [DecidableEq F] in
private theorem findFunction?_none_of_not_mem_names {p : Aiur.Generic.Program F} {nm : String}
    (h : nm ∉ p.functions.map (·.name)) : p.findFunction? nm = none := by
  unfold Generic.Program.findFunction?
  cases hf : p.functions.find? (fun f => f.name == nm) with
  | none => rfl
  | some f =>
    exfalso
    apply h
    have hm := List.mem_of_find?_eq_some hf
    have hnm : f.name = nm := by simpa using List.find?_some hf
    exact hnm ▸ List.mem_map_of_mem hm

theorem u32SpecWitnessSource_check (fc : FieldCompatible64 F) :
    checkU32WorldSpec (u32SpecWitnessSource F fc) = true := by
  have hFnNames : (u32SpecWitnessProgram F).functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "Prog::check_u24", "Prog::check_u56", "Prog::split_32_24", "Prog::sub_borrow_56",
       "Prog::mul_56", "Prog::divmod_56", "Prog::pow_56_loop", "Prog::pow_56",
       "Prog::u32_mul", "Prog::u32_of_field", "Prog::u32_shr", "Prog::u32_shl"] := rfl
  have hNoFn : ∀ nm : String, nm.toList.head? ≠ some '$' →
      nm ∉ (u32SpecWitnessProgram F).functions.map (·.name) →
      World.checkNoFunction (u32SpecWitnessSource F fc) nm = true := by
    intro nm hnd hnot
    have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
      unfold Instance.ofSymbol
      cases hl : nm.toList with
      | nil => rfl
      | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
    have hff := findFunction?_none_of_not_mem_names hnot
    unfold World.checkNoFunction u32SpecWitnessSource Program.sourceFunction?
    dsimp only
    rw [hsym]
    simp only [Except.toOption, bind, Option.bind, hff, Option.isNone]
  have h1 : World.checkTables (u32SpecWitnessSource F fc) = true := by
    unfold World.checkTables
    have nf1 := hNoFn "UInt8::range_pair" (by u32_spec_name) (by rw [hFnNames]; decide)
    have nf2 := hNoFn "UInt8::raw_xor" (by u32_spec_name) (by rw [hFnNames]; decide)
    have nf3 := hNoFn "UInt8::raw_sum_byte" (by u32_spec_name) (by rw [hFnNames]; decide)
    have m1 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have m2 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_xor" "UInt8::pair_inputs" "UInt8::pair_xors" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have m3 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_sum_byte" "UInt8::sum_inputs" "UInt8::sum_bytes" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have hdom : u8PairDomain = ((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)) := rfl
    have t1 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_inputs"
        (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
          fun (a, b) => .tuple [.field (a : F), .field (b : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_0
        (by simp only [tblPairInputs]; exact map_eq_of_eq hdom fun ⟨_, _⟩ => rfl)
    have t2 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_units"
        (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
          fun _ => .tuple []) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_1
        (by simp only [tblPairUnits]; exact map_eq_of_eq hdom fun _ => rfl)
    have t3 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_xors"
        (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
          fun (a, b) => .field ((Nat.xor a b : Nat) : F)) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_2
        (by simp only [tblPairXors]; exact map_eq_of_eq hdom fun ⟨_, _⟩ => rfl)
    have t4 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::sum_inputs"
        ((Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_5 (by simp only [tblSumInputs])
    have t5 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::sum_bytes"
        ((Carry.rows 256 768).map fun (_, b) => .field (b : F)) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_6 (by simp only [tblSumBytes])
    simp only [nf1, nf2, nf3, m1, m2, m3, t1, t2, t3, t4, t5, Bool.and_self]
  have h2 : TypedWorld.checkU32Functions (u32SpecWitnessSource F fc) = true := by
    simp [TypedWorld.checkU32Functions, u32SpecWitnessSource, u32SpecWitnessProgram,
      Generic.Program.findFunction?]
  have h3 : checkU32ExtraTables (u32SpecWitnessSource F fc) = true := by
    unfold checkU32ExtraTables
    have nf4 := hNoFn "UInt8::raw_xor_split4" (by u32_spec_name) (by rw [hFnNames]; decide)
    have nf7 := hNoFn "UInt8::raw_xor_split7" (by u32_spec_name) (by rw [hFnNames]; decide)
    have m4 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_xor_split4" "UInt8::pair_inputs" "UInt8::pair_xor_parts4" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have m7 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_xor_split7" "UInt8::pair_inputs" "UInt8::pair_xor_parts7" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have t4 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_xor_parts4"
        (u8PairDomain.map fun (a, b) =>
          .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                  .field (((Nat.xor a b % 16) * 16 : Nat) : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_3 (by simp only [tblPairXorParts4])
    have t7 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_xor_parts7"
        (u8PairDomain.map fun (a, b) =>
          .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                  .field (((Nat.xor a b % 128) * 2 : Nat) : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_4 (by simp only [tblPairXorParts7])
    simp only [nf4, nf7, m4, m7, t4, t7, Bool.and_self]
  have h4 : checkU32LibTyped (u32SpecWitnessSource F fc) = true := by
    simp [checkU32LibTyped, checkFnTyped, u32SpecWitnessSource, u32SpecWitnessProgram,
      Generic.Program.findFunction?, u32ArrTy, u32CoreTy, Aiur.Generic.Ty.toCore]
  have h5 : checkU32ProgHelpers (u32SpecWitnessSource F fc) = true := by
    simp [checkU32ProgHelpers, checkFnTyped, u32SpecWitnessSource, u32SpecWitnessProgram,
      Generic.Program.findFunction?, mkWitnessProgFn, u32ArrTy, u32CoreTy, u32Ty,
      checkU24Fn, checkU56Fn, split32_24Fn, subBorrow56Fn, mul56Fn, divmod56Fn,
      pow56LoopFn, pow56Fn, u32MulFn, u32OfFieldFn, u32ShrFn, u32ShlFn,
      qualified, moduleName, Aiur.Generic.Ty.toCore]
  simp [checkU32WorldSpec, checkTypedTier, h1, h2, h3, h4, h5]

/-- **Generic Non-Vacuity Theorem (`S4-05` + `S5-03`):**
over ANY `FieldCompatible64 F` field, there exists a real prepared `Generic.Source F`
passing `checkU32WorldSpec` and constructively inhabiting `U32WorldSpecBounded s.world u32SpecDepth`. -/
theorem u32WorldSpecBounded_nonvacuous (fc : FieldCompatible64 F) :
    ∃ s : Generic.Source F,
      checkU32WorldSpec s = true ∧ U32WorldSpecBounded s.world u32SpecDepth :=
  ⟨u32SpecWitnessSource F fc, u32SpecWitnessSource_check fc,
   u32WorldSpecBounded_of_check fc (u32SpecWitnessSource_check fc)⟩

/-- **Goldilocks Compile-Time Non-Vacuity Theorem (`S4-05` + `S5-03`):**
constructively inhabits `U32WorldSpecBounded` on a real concrete
`Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` at depth `u32SpecDepth = 16`,
with strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem u32WorldSpecBounded_nonvacuous_goldilocks :
    ∃ s : Generic.Source U32.Goldilocks.F,
      checkU32WorldSpec s = true ∧ U32WorldSpecBounded s.world u32SpecDepth :=
  u32WorldSpecBounded_nonvacuous fieldCompatible64_goldilocks

/-- Compile-time non-vacuity `example` directly inhabiting `U32WorldSpecBounded`
on `u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks`. -/
example : U32WorldSpecBounded
    (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).world u32SpecDepth :=
  u32WorldSpecBounded_of_check fieldCompatible64_goldilocks
    (u32SpecWitnessSource_check fieldCompatible64_goldilocks)

/-- End-to-end elaboration check via real `Aiur.Modules.prepare` on `Aiur.Library.U32.declarations`
+ all 12 `Prog::` arithmetic & `UInt32` helpers, confirming that every elaborated parameter core
type and body checked by `checkU32Functions`, `checkU32LibTyped`, and `checkU32ProgHelpers`
matches `Aiur.Modules.prepare` verbatim. -/
private def smokeCheckU32SpecPrepare : String :=
  let dummyEntry : Fn :=
    { name := "main0"
      params := [("x", .field)]
      result := .field
      isInline := false
      body :=
        letE "w" (callE "u32_of_field" [vE "x"]) <|
        letE "s1" (callE "u32_shr" [vE "w", vE "w"]) <|
        letE "s2" (callE "u32_shl" [vE "s1", vE "w"]) <|
        callE "UInt32::compact_field" [callE "UInt32::compact" [vE "s2"]] }
  let progFns : List Fn :=
    [dummyEntry, checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
     mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn, u32MulFn, u32OfFieldFn, u32ShrFn, u32ShlFn]
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := { functions := progFns } } }] }
  let u8Lite : Aiur.Modules.Program Nat :=
    { Aiur.Library.U8.templates with
      modules := Aiur.Library.U8.templates.modules.map fun m =>
        { m with
          body := match m.body with
            | .definitions d =>
              .definitions { d with
                program.tables :=
                  [ ⟨"byte_inputs", .tuple [.field], [.tuple [.literal 0]]⟩
                  , ⟨"byte_values", .named "U8" [], [.literal 0]⟩
                  , ⟨"byte_bits", .array .field 8, [.array (List.replicate 8 (.literal 0))]⟩
                  , ⟨"pair_inputs", .tuple [.field, .field], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_units", .tuple [], [.tuple []]⟩
                  , ⟨"pair_xors", .named "U8" [], [.literal 0]⟩
                  , ⟨"pair_adds", .tuple [.named "U8" [], .named "U8" []], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_subs", .tuple [.named "U8" [], .named "U8" []], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_muls", .tuple [.named "U8" [], .named "U8" []], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_xor_parts4", .named "Parts4" [], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_xor_parts7", .named "Parts7" [], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"sum_inputs", .tuple [.field], [.tuple [.literal 0]]⟩
                  , ⟨"sum_bytes", .named "U8" [], [.literal 0]⟩ ] }
            | b => b } }
  let modProg : Aiur.Modules.Program U32.Goldilocks.F :=
    ((u8Lite.append Aiur.Library.U32.declarations).append progMod).toField _
  match Aiur.Modules.prepare modProg ["Prog::main0"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !TypedWorld.checkU32Functions s then "fail: checkU32Functions"
    else if !checkU32LibTyped s then "fail: checkU32LibTyped"
    else if !checkU32ProgHelpers s then "fail: checkU32ProgHelpers"
    else if !checkHelpersSelfContained progFns then "fail: checkHelpersSelfContained"
    else "ok"


end NonVacuityWitness

end U32WorldSpecConstructive

end IxCC.AiurBackend.InlineFuseDriverBridge
