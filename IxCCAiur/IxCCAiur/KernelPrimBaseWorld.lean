import IxCCAiur.KernelPrimCore
import Batteries.Tactic.OpenPrivate

/-! # KernelPrim Base World Soundness & Helper Chips (`IxCCAiur.KernelPrimBaseWorld`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.KernelPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE assertion
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible isU64Val
   WorldHasFn U8MapSpec U8TablesMatch U64LibraryWorld U64Contracts
   u8MapSpec_of_source checkU64Functions
   evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array8_inv evalExpr_let_wildcard_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable checkTables
   checkNoFunction_sound checkMap_sound checkTable_sound
   u8TablesMatch_of_check worldHasFn_of_check u64LibraryWorld_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_store_inv
   evalExprN_load_inv evalExprN_binary_inv)

open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl byteStreamEnum bv w4 wv u64v u64b
   u64b_toNat isU64Val_u64v byte_lt toNat_ofNat_lt bv_ofNat
   evalExpr_var_eq evalExpr_project_inv evalExpr_match_inv selectArm_nil_inv
   selectArm_cons_inv binop_add binop_sub binop_mul binop_div)
open IxCC.AiurBackend.WitnessIO
  (u8Ty u32Ty byteStreamTy ByteStreamRel)
open IxCC.AiurBackend.TypedRep (u64Ty)
open IxCC.AiurBackend.TypedWorld (isU32Word)

open private evalFn_to_evalFnN evalFnN_to_evalFn u8f u64AddStepExpr elabBody limbTyF from IxCCAiur.KernelPrimCore

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Base Library Contract Proofs (`UInt8::from_field`, `UInt64::{add,eq}`, `UInt32::less_than_fields`) -/

private theorem mem_zip_map_iff {α β γ : Type*} {f : α → β} {g : α → γ}
    {l : List α} {b : β} {c : γ} :
    (b, c) ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, f x = b ∧ g x = c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨a, .inl rfl, rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl, rfl⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨x, hx, rfl, rfl⟩

private theorem u8_from_field_of_check {s : Generic.Source F}
    (hNoFn : checkNoFunction s "UInt8::from_field" = true)
    (hMap : checkMap s "UInt8::from_field" "UInt8::byte_inputs" "UInt8::byte_values" = true)
    (hIn : checkTable s "UInt8::byte_inputs"
      ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) = true)
    (hOut : checkTable s "UInt8::byte_values"
      ((List.range 256).map fun (x : Nat) => .field (x : F)) = true) :
    ∀ v h r h', EvalFn s.world "UInt8::from_field" [v] h r h' →
      r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) := by
  have hNoFn' := checkNoFunction_sound hNoFn
  obtain ⟨m0, hm0, hin, hout⟩ := checkMap_sound hMap
  obtain ⟨ti, hti, hti_rows⟩ := checkTable_sound hIn
  obtain ⟨to_, hto, hto_rows⟩ := checkTable_sound hOut
  intro v h r h' ev
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::from_field" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨x, hx, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      have hxlt : x < 256 := List.mem_range.mp hx
      subst hkeq hreq
      simp only [Generic.constantExpr] at body
      cases body
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, and_true] at hv
      exact ⟨hv, rfl, x, hxlt, hv.symm⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::from_field" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, _, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨x, _, _, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      subst hreq
      simp only [Generic.constantExpr] at body
      cases body

private theorem eval_u64_add_of_lib {world : World F} (fc : FieldCompatible F)
    (lib : U64LibraryWorld world)
    (hAdd : WorldHasFn world "UInt64::add" ["a", "b"] u64AddBody)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : isU64Val a wa) (hb : isU64Val b wb)
    (ev : EvalFn world "UInt64::add" [wa, wb] h r h') :
    ∃ ws, isU64Val ((a + b) % U64.base) ws ∧
      r = .tuple [ws, .field (((a + b) / U64.base : Nat) : F)] ∧ h' = h := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hb
  obtain ⟨_, body⟩ := evalFn_plain_inv hAdd rfl ev
  set va : SourceValue F := .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
    .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]
  set vb : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
    .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]
  have hstep : ∀ {locals : Environment F Nat} (i ai bi ci : Nat) (cin : String)
      {h1 h2 : Heap F} {rv : SourceValue F},
      ai < 256 → bi < 256 → ci < 2 →
      locals.find? (·.1 == "a") = some ("a", va) →
      locals.find? (·.1 == "b") = some ("b", vb) →
      locals.find? (·.1 == cin) = some (cin, .field (ci : F)) →
      projectValue va i = .ok (.field (ai : F)) →
      projectValue vb i = .ok (.field (bi : F)) →
      EvalExpr world [] locals (u64AddStepExpr i cin) h1 rv h2 →
      rv = .tuple [.field (((ai + bi + ci) % 256 : Nat) : F),
                   .field (((ai + bi + ci) / 256 : Nat) : F)] ∧ h2 = h1 := by
    intro locals i ai bi ci cin h1 h2 rv hai hbi hci hla hlb hlc hpa hpb e
    obtain ⟨vsum, _, evSum, calSS⟩ := evalExpr_call1_inv e
    obtain ⟨vab, vc, _, evAB, evC, op2⟩ := evalExpr_binary_inv evSum
    obtain ⟨va', vb', _, evA, evB, op1⟩ := evalExpr_binary_inv evAB
    obtain ⟨via, _, evIa, calA⟩ := evalExpr_call1_inv evA
    obtain ⟨vta, evTa, pra⟩ := evalExpr_index_inv evIa
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla evTa
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calA
    obtain ⟨vib, _, evIb, calB⟩ := evalExpr_call1_inv evB
    obtain ⟨vtb, evTb, prb⟩ := evalExpr_index_inv evIb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evTb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calB
    obtain rfl := binop_add op1
    obtain ⟨vic, _, evIc, calC⟩ := evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlc evIc
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calC
    obtain rfl := binop_add op2
    have hcast : ((ai : F) + (bi : F)) + (ci : F) = ((ai + bi + ci : Nat) : F) := by push_cast; ring
    rw [hcast] at calSS
    exact Gadgets.u8_split_sum_spec lib fc (by omega) calSS
  -- Step 0
  obtain ⟨vs0, vc1, _, ev0, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vsum0, _, evSum0, calSS0⟩ := evalExpr_call1_inv ev0
  obtain ⟨va0, vb0, _, evA0, evB0, op0⟩ := evalExpr_binary_inv evSum0
  obtain ⟨via0, _, evIa0, calA0⟩ := evalExpr_call1_inv evA0
  obtain ⟨vta0, evTa0, pra0⟩ := evalExpr_index_inv evIa0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evTa0
  obtain rfl := Except.ok.inj ((show projectValue va 0 = .ok (.field (a0 : F)) from rfl).symm.trans pra0)
  obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calA0
  obtain ⟨vib0, _, evIb0, calB0⟩ := evalExpr_call1_inv evB0
  obtain ⟨vtb0, evTb0, prb0⟩ := evalExpr_index_inv evIb0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evTb0
  obtain rfl := Except.ok.inj ((show projectValue vb 0 = .ok (.field (b0 : F)) from rfl).symm.trans prb0)
  obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calB0
  obtain rfl := binop_add op0
  have hc0 : (a0 : F) + (b0 : F) = ((a0 + b0 : Nat) : F) := by push_cast; ring
  rw [hc0] at calSS0
  obtain ⟨ht0, rfl⟩ := Gadgets.u8_split_sum_spec lib fc (by omega) calSS0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht0
  obtain ⟨rfl, rfl⟩ := ht0
  -- Steps 1..7
  obtain ⟨vs1, vc2, _, ev1, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨ht1, rfl⟩ := hstep 1 a1 b1 ((a0 + b0) / 256) "c1" ha1 hb1 (by omega)
    (by simp) (by simp) (by simp) rfl rfl ev1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht1; obtain ⟨rfl, rfl⟩ := ht1
  obtain ⟨vs2, vc3, _, ev2, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨ht2, rfl⟩ := hstep 2 a2 b2 ((a1 + b1 + (a0 + b0) / 256) / 256) "c2" ha2 hb2 (by omega)
    (by simp) (by simp) (by simp) rfl rfl ev2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht2; obtain ⟨rfl, rfl⟩ := ht2
  obtain ⟨vs3, vc4, _, ev3, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨ht3, rfl⟩ := hstep 3 a3 b3 ((a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) "c3" ha3 hb3 (by omega)
    (by simp) (by simp) (by simp) rfl rfl ev3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht3; obtain ⟨rfl, rfl⟩ := ht3
  obtain ⟨vs4, vc5, _, ev4, k5⟩ := evalExpr_let_tuple2_inv k4
  obtain ⟨ht4, rfl⟩ := hstep 4 a4 b4 ((a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) "c4"
    ha4 hb4 (by omega) (by simp) (by simp) (by simp) rfl rfl ev4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4; obtain ⟨rfl, rfl⟩ := ht4
  obtain ⟨vs5, vc6, _, ev5, k6⟩ := evalExpr_let_tuple2_inv k5
  obtain ⟨ht5, rfl⟩ := hstep 5 a5 b5 ((a4 + b4 + (a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) / 256) "c5"
    ha5 hb5 (by omega) (by simp) (by simp) (by simp) rfl rfl ev5
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht5; obtain ⟨rfl, rfl⟩ := ht5
  obtain ⟨vs6, vc7, _, ev6, k7⟩ := evalExpr_let_tuple2_inv k6
  obtain ⟨ht6, rfl⟩ := hstep 6 a6 b6 ((a5 + b5 + (a4 + b4 + (a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) / 256) / 256) "c6"
    ha6 hb6 (by omega) (by simp) (by simp) (by simp) rfl rfl ev6
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht6; obtain ⟨rfl, rfl⟩ := ht6
  obtain ⟨vs7, vc8, _, ev7, k8⟩ := evalExpr_let_tuple2_inv k7
  obtain ⟨ht7, rfl⟩ := hstep 7 a7 b7 ((a6 + b6 + (a5 + b5 + (a4 + b4 + (a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) / 256) / 256) / 256) "c7"
    ha7 hb7 (by omega) (by simp) (by simp) (by simp) rfl rfl ev7
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht7; obtain ⟨rfl, rfl⟩ := ht7
  obtain ⟨vArr, vC8, _, evArr, evC8, rfl⟩ := evalExpr_tuple2_inv k8
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ :=
    evalExpr_array8_inv evArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evC8
  set c1 := (a0 + b0) / 256
  set c2 := (a1 + b1 + c1) / 256
  set c3 := (a2 + b2 + c2) / 256
  set c4 := (a3 + b3 + c3) / 256
  set c5 := (a4 + b4 + c4) / 256
  set c6 := (a5 + b5 + c5) / 256
  set c7 := (a6 + b6 + c6) / 256
  set c8 := (a7 + b7 + c7) / 256
  have hsound := U64.add_sound
    (s0 := (a0 + b0) % 256) (s1 := (a1 + b1 + c1) % 256)
    (s2 := (a2 + b2 + c2) % 256) (s3 := (a3 + b3 + c3) % 256)
    (s4 := (a4 + b4 + c4) % 256) (s5 := (a5 + b5 + c5) % 256)
    (s6 := (a6 + b6 + c6) % 256) (s7 := (a7 + b7 + c7) % 256)
    (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    (c5 := c5) (c6 := c6) (c7 := c7) (c8 := c8)
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, ⟨_, _, _, _, _, _, _, _,
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    hsound.1.symm, rfl⟩, ?_, rfl⟩
  rw [← hsound.2.1]

private theorem evalExpr_let_array8_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExpr world types
        ([(x0, v0), (x1, v1), (x2, v2), (x3, v3),
          (x4, v4), (x5, v5), (x6, v6), (x7, v7)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem match_zero8_iff {world : World F} {h : Heap F}
    (x0 x1 x2 x3 x4 x5 x6 x7 : F) :
    world.matchPattern [] h (.array (List.replicate 8 (.literal (0 : F))))
      (.tuple [.field x0, .field x1, .field x2, .field x3,
               .field x4, .field x5, .field x6, .field x7]) =
    .ok (if x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0
         then some [] else none) := by
  have hm : ∀ x : F, world.matchPattern [] h (.literal (0 : F)) (.field x) =
      .ok (if x = 0 then some [] else none) := by
    intro x
    simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  have hpat : world.matchPattern [] h (.array (List.replicate 8 (.literal (0 : F))))
      (.tuple [.field x0, .field x1, .field x2, .field x3,
               .field x4, .field x5, .field x6, .field x7]) =
      matchListWith (fun pat value => world.matchPattern [] h pat.val value)
        (List.replicate 8 (.literal (0 : F))).attach
        [.field x0, .field x1, .field x2, .field x3,
         .field x4, .field x5, .field x6, .field x7] := by
    simp [World.matchPattern, matchPatternWith, List.replicate, bind, Except.bind, pure, Except.pure]
  rw [hpat]
  simp only [List.replicate, List.attach, List.attachWith, List.pmap, matchListWith,
    hm, bind, Except.bind, pure, Except.pure]
  by_cases h0 : x0 = 0 <;> simp only [h0, ↓reduceIte, true_and, false_and]
  · by_cases h1 : x1 = 0 <;> simp only [h1, ↓reduceIte, true_and, false_and]
    · by_cases h2 : x2 = 0 <;> simp only [h2, ↓reduceIte, true_and, false_and]
      · by_cases h3 : x3 = 0 <;> simp only [h3, ↓reduceIte, true_and, false_and]
        · by_cases h4 : x4 = 0 <;> simp only [h4, ↓reduceIte, true_and, false_and]
          · by_cases h5 : x5 = 0 <;> simp only [h5, ↓reduceIte, true_and, false_and]
            · by_cases h6 : x6 = 0 <;> simp only [h6, ↓reduceIte, true_and, false_and]
              · by_cases h7 : x7 = 0 <;> simp [h7]

private theorem eval_u64_eq_of_lib {world : World F} (fc : FieldCompatible F)
    (lib : U64LibraryWorld world)
    (hEq : WorldHasFn world "UInt64::eq" ["a", "b"] u64EqBody)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : isU64Val a wa) (hb : isU64Val b wb)
    (ev : EvalFn world "UInt64::eq" [wa, wb] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hb
  obtain ⟨_, body⟩ := evalFn_plain_inv hEq rfl ev
  obtain ⟨va0, va1, va2, va3, va4, va5, va6, va7, _, eva, k1⟩ := evalExpr_let_array8_inv body
  obtain ⟨hva, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hva
  obtain ⟨vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7, _, evb, k2⟩ := evalExpr_let_array8_inv k1
  obtain ⟨hvb, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hvb
  obtain ⟨vscr, _, bs, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv k2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, _, _, _, _, _, _, _,
    ed0, ed1, ed2, ed3, ed4, ed5, ed6, ed7, rfl⟩ := evalExpr_array8_inv evScr
  have hsub : ∀ {locals : Environment F Nat} {na nb : String} {xa xb : Nat}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == na) = some (na, .field (xa : F)) →
      locals.find? (·.1 == nb) = some (nb, .field (xb : F)) →
      EvalExpr world [] locals (.binary .sub (u8f (.var na)) (u8f (.var nb))) h1 rv h2 →
      rv = .field ((xa : F) - (xb : F)) ∧ h2 = h1 := by
    intro locals na nb xa xb h1 h2 rv hna hnb e
    obtain ⟨vl, vr, _, evl, evr, op⟩ := evalExpr_binary_inv e
    obtain ⟨vla, _, evla, cala⟩ := evalExpr_call1_inv evl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hna evla
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib cala
    obtain ⟨vrb, _, evrb, calb⟩ := evalExpr_call1_inv evr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hnb evrb
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calb
    exact ⟨binop_sub op, rfl⟩
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed0
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed1
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed2
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed3
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed4
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed5
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed6
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed7
  have hiff := U64.eq_sound fc.u64 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, hsel2⟩
  · rw [match_zero8_iff] at hmatch
    have hall : (a0 : F) - (b0 : F) = 0 ∧ (a1 : F) - (b1 : F) = 0 ∧
        (a2 : F) - (b2 : F) = 0 ∧ (a3 : F) - (b3 : F) = 0 ∧
        (a4 : F) - (b4 : F) = 0 ∧ (a5 : F) - (b5 : F) = 0 ∧
        (a6 : F) - (b6 : F) = 0 ∧ (a7 : F) - (b7 : F) = 0 := by
      by_contra hnot; simp [hnot] at hmatch
    have heq := hiff.mp hall
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evArm
    exact ⟨by simp [heq], rfl⟩
  · rcases selectArm_cons_inv hsel2 with ⟨_, rfl⟩ | ⟨_, hsel3⟩
    · rw [match_zero8_iff] at hnomatch
      have hne : U64.pack a0 a1 a2 a3 a4 a5 a6 a7 ≠ U64.pack b0 b1 b2 b3 b4 b5 b6 b7 := by
        intro heq
        have hall := hiff.mpr heq
        simp [hall] at hnomatch
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evArm
      exact ⟨by simp [hne], rfl⟩
    · exact False.elim (selectArm_nil_inv hsel3)

private theorem eval_u32_compact_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hCompact : WorldHasFn world "UInt32::compact" ["word"] TypedWorld.u32CompactBody)
    {n : Nat} {w r : SourceValue F} {h h' : Heap F}
    (hw : isU32Word n w)
    (ev : EvalFn world "UInt32::compact" [w] h r h') :
    r = .field (n : F) ∧ h' = h := by
  obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
  obtain ⟨_, body⟩ := evalFn_plain_inv hCompact rfl ev
  have hbyte : ∀ (i bi : Nat) (h1 h2 : Heap F) (rv : SourceValue F),
      projectValue (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] : SourceValue F) i =
        .ok (.field (bi : F)) →
      EvalExpr world [] [("word", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
        (u8f (.index (.var "word") i)) h1 rv h2 →
      rv = .field (bi : F) ∧ h2 = h1 := by
    intro i bi h1 h2 rv hp e
    obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv e
    obtain ⟨vw, evw, pr⟩ := evalExpr_index_inv evi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw
    obtain rfl := Except.ok.inj (hp.symm.trans pr)
    exact Gadgets.u8_to_field_spec lib cal
  obtain ⟨v012, v3, _, ev012, ev3, op3⟩ := evalExpr_binary_inv body
  obtain ⟨v01, v2, _, ev01, ev2, op2⟩ := evalExpr_binary_inv ev012
  obtain ⟨v0, v1, _, ev0, ev1, op1⟩ := evalExpr_binary_inv ev01
  obtain ⟨rfl, rfl⟩ := hbyte 0 b0 _ _ _ rfl ev0
  obtain ⟨vc1, vb1, _, evc1, evb1, opm1⟩ := evalExpr_binary_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc1
  obtain ⟨rfl, rfl⟩ := hbyte 1 b1 _ _ _ rfl evb1
  obtain rfl := binop_mul opm1
  obtain rfl := binop_add op1
  obtain ⟨vc2, vb2, _, evc2, evb2, opm2⟩ := evalExpr_binary_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc2
  obtain ⟨rfl, rfl⟩ := hbyte 2 b2 _ _ _ rfl evb2
  obtain rfl := binop_mul opm2
  obtain rfl := binop_add op2
  obtain ⟨vc3, vb3, _, evc3, evb3, opm3⟩ := evalExpr_binary_inv ev3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc3
  obtain ⟨rfl, rfl⟩ := hbyte 3 b3 _ _ _ rfl evb3
  obtain rfl := binop_mul opm3
  obtain rfl := binop_add op3
  refine ⟨?_, rfl⟩
  unfold U32.pack; push_cast; rfl

private theorem eval_u32_from_fields_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hFF : WorldHasFn world "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_fields" [v] h r h') :
    ∃ n, n < U32.base ∧ isU32Word n r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFF rfl ev
  obtain ⟨vb0, vb1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨v0, v1, _, _, e0, e1, cal01⟩ := evalExpr_call2_inv ev01
  obtain ⟨vw0, evw0, _⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw0
  obtain ⟨vw1, evw1, _⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01
  obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vb2, vb3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨v2, v3, _, _, e2, e3, cal23⟩ := evalExpr_call2_inv ev23
  obtain ⟨vw2, evw2, _⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw2
  obtain ⟨vw3, evw3, _⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23
  obtain ⟨rfl, rfl⟩ := ht23
  cases k2 with
  | array hargs =>
    cases hargs with | cons p0 t0 =>
    cases t0 with | cons p1 t1 =>
    cases t1 with | cons p2 t2 =>
    cases t2 with | cons p3 t3 =>
    cases t3
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p3
    exact ⟨U32.pack b0 b1 b2 b3, U32.pack_lt hb0 hb1 hb2 hb3,
      ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, rfl⟩

private theorem eval_u32_from_field_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hCompact : WorldHasFn world "UInt32::compact" ["word"] TypedWorld.u32CompactBody)
    (hFF : WorldHasFn world "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody)
    (hFromField : WorldHasFn world "UInt32::from_field" ["value"] TypedWorld.u32FromFieldBody)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_field" [v] h r h') :
    ∃ n, n < U32.base ∧ v = .field (n : F) ∧ isU32Word n r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFromField rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vword, _, evWord, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evWord
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
  obtain ⟨n, hn, hw, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calFF
  obtain ⟨_, _, evAss, k3⟩ := evalExpr_let_wildcard_inv k2
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vw', _, evw', calC⟩ := evalExpr_call1_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hw calC
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k3
  exact ⟨n, hn, heq.symm, hw, rfl⟩

private theorem eval_u32_less_than_fields_of_lib {world : World F} (fc : FieldCompatible F)
    (lib : U64LibraryWorld world)
    (hCompact : WorldHasFn world "UInt32::compact" ["word"] TypedWorld.u32CompactBody)
    (hFF : WorldHasFn world "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody)
    (hLtf : WorldHasFn world "UInt32::less_than_fields" ["a", "b"] u32LessThanFieldsBody)
    {va vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::less_than_fields" [va, vb] h r h') :
    ∃ a b : Nat, a < U32.base ∧ b < U32.base ∧
      va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .field (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hLtf rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨va', vb', _, eva', evb', _⟩ := evalExpr_tuple2_inv evKey
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  obtain ⟨vleft, _, evLeft, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vp0, _, evp0, calL⟩ := evalExpr_call1_inv evLeft
  obtain ⟨vr0, evr0, _⟩ := evalExpr_project_inv evp0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr0
  obtain ⟨a, ha, hwa, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calL
  obtain ⟨vdiff, _, evDiff, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vp1, _, evp1, calD⟩ := evalExpr_call1_inv evDiff
  obtain ⟨vr1, evr1, _⟩ := evalExpr_project_inv evp1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr1
  obtain ⟨diff, hdiff, hwd, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calD
  obtain ⟨vright, _, evRight, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vp2, _, evp2, calR⟩ := evalExpr_call1_inv evRight
  obtain ⟨vr2, evr2, _⟩ := evalExpr_project_inv evp2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr2
  obtain ⟨b, hb, hwb, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calR
  obtain ⟨_, _, evAss1, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨vl1, vr1', _, evl1, evr1', heq1, _⟩ := evalExpr_assertEq_inv evAss1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evl1
  obtain ⟨vwl, _, evwl, calCL⟩ := evalExpr_call1_inv evr1'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evwl
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hwa calCL
  subst heq1
  obtain ⟨_, _, evAss2, k6⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨vl2, vr2', _, evl2, evr2', heq2, _⟩ := evalExpr_assertEq_inv evAss2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evl2
  obtain ⟨vwr, _, evwr, calCR⟩ := evalExpr_call1_inv evr2'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evwr
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hwb calCR
  subst heq2
  obtain ⟨vbr, _, evBr, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evBr
  obtain ⟨vadd, vsub, _, evAdd, evSub, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vcd, vbf, _, evCD, evBF, opAdd⟩ := evalExpr_binary_inv evAdd
  obtain ⟨vwd', _, evwd', calCD⟩ := evalExpr_call1_inv evCD
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evwd'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hwd calCD
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evBF
  obtain rfl := binop_add opAdd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evSub
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero (Blake3Spec.u32Compat_of_fieldCompatible fc)
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss3, k8⟩ := evalExpr_let_wildcard_inv k7
  obtain ⟨vl3, vr3', _, evl3, evr3', heq3, _⟩ := evalExpr_assertEq_inv evAss3
  obtain ⟨vm1, vm2, _, evm1, evm2, opMul⟩ := evalExpr_binary_inv evl3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evm1
  obtain ⟨vm3, v1, _, evm3, ev1, opSub1⟩ := evalExpr_binary_inv evm2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evm3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr3'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k8
  have hbr := (U32.sub_sound (Blake3Spec.u32Compat_of_fieldCompatible fc) ha hb hdiff
    (by simpa [U32.base] using Value.field.inj heq3)).2
  exact ⟨a, b, ha, hb, rfl, rfl,
    by simpa [U32.base] using congrArg (Value.field : F → SourceValue F) hbr, rfl⟩

private theorem eval_u64_from_fields_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hFF : WorldHasFn world "UInt64::from_fields" ["raw"] u64FromFieldsBody)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt64::from_fields" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
      v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
      v4 = .field (b4 : F) ∧ v5 = .field (b5 : F) ∧
      v6 = .field (b6 : F) ∧ v7 = .field (b7 : F) ∧
      isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7) r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFF rfl ev
  obtain ⟨vb0, vb1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨x0, x1, _, _, e0, e1, cal01⟩ := evalExpr_call2_inv ev01
  obtain ⟨vw0, evw0, pr0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw0
  change Except.ok v0 = Except.ok x0 at pr0
  obtain rfl := Except.ok.inj pr0
  obtain ⟨vw1, evw1, pr1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw1
  change Except.ok v1 = Except.ok x1 at pr1
  obtain rfl := Except.ok.inj pr1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01
  obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vb2, vb3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨x2, x3, _, _, e2, e3, cal23⟩ := evalExpr_call2_inv ev23
  obtain ⟨vw2, evw2, pr2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw2
  change Except.ok v2 = Except.ok x2 at pr2
  obtain rfl := Except.ok.inj pr2
  obtain ⟨vw3, evw3, pr3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw3
  change Except.ok v3 = Except.ok x3 at pr3
  obtain rfl := Except.ok.inj pr3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23
  obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨vb4, vb5, _, ev45, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨x4, x5, _, _, e4, e5, cal45⟩ := evalExpr_call2_inv ev45
  obtain ⟨vw4, evw4, pr4⟩ := evalExpr_index_inv e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw4
  change Except.ok v4 = Except.ok x4 at pr4
  obtain rfl := Except.ok.inj pr4
  obtain ⟨vw5, evw5, pr5⟩ := evalExpr_index_inv e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw5
  change Except.ok v5 = Except.ok x5 at pr5
  obtain rfl := Except.ok.inj pr5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht45
  obtain ⟨rfl, rfl⟩ := ht45
  obtain ⟨vb6, vb7, _, ev67, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨x6, x7, _, _, e6, e7, cal67⟩ := evalExpr_call2_inv ev67
  obtain ⟨vw6, evw6, pr6⟩ := evalExpr_index_inv e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw6
  change Except.ok v6 = Except.ok x6 at pr6
  obtain rfl := Except.ok.inj pr6
  obtain ⟨vw7, evw7, pr7⟩ := evalExpr_index_inv e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw7
  change Except.ok v7 = Except.ok x7 at pr7
  obtain rfl := Except.ok.inj pr7
  obtain ⟨ht67, rfl, b6, b7, hb6, hb7, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht67
  obtain ⟨rfl, rfl⟩ := ht67
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, _, _, _, _, _, _, _,
    p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := evalExpr_array8_inv k4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p7
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩, rfl⟩

/-- Soundness of `checkKernelPrimWorld`: builds `KernelPrimWorld s.world` from the
computable Boolean checks. -/
theorem kernelPrimWorld_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimWorld s.world := by
  simp only [checkKernelPrimWorld, checkKernelPrimBaseTables, checkKernelPrimBaseFns,
    checkKernelPrimFunctions, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hTabs, hNoFF, hMapFF, hInFF, hOutFF,
    hU64, hU64FF, hAdd, hEq, hU32FromB, hU32ToB, hU32Comp, hU32FF, hU32FromF, hU32Ltf, hKP⟩ := h
  have tables := u8TablesMatch_of_check hTabs
  have u64Lib := u64LibraryWorld_of_check s tables hU64
  have u64C := U64Contracts.ofLibraryWorld u64Lib fc
  have hwU64FF := worldHasFn_of_check s (by decide) hU64FF
  have hwAdd := worldHasFn_of_check s (by decide) hAdd
  have hwEq := worldHasFn_of_check s (by decide) hEq
  have hwFromB := worldHasFn_of_check s (by decide) hU32FromB
  have hwToB := worldHasFn_of_check s (by decide) hU32ToB
  have hwComp := worldHasFn_of_check s (by decide) hU32Comp
  have hwFF := worldHasFn_of_check s (by decide) hU32FF
  have hwFromF := worldHasFn_of_check s (by decide) hU32FromF
  have hwLtf := worldHasFn_of_check s (by decide) hU32Ltf
  refine ⟨{
    u64 := u64C
    u8_to_field := fun _ _ _ _ ev => Gadgets.u8_to_field_spec u64Lib ev
    u8_from_field := u8_from_field_of_check hNoFF hMapFF hInFF hOutFF
    u64_from_fields := fun _ _ _ _ _ _ _ _ _ _ _ ev =>
      eval_u64_from_fields_of_lib u64Lib hwU64FF ev
    u64_add := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_add_of_lib fc u64Lib hwAdd ha hb ev
    u64_eq := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_eq_of_lib fc u64Lib hwEq ha hb ev
    u32_from_bytes := fun _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwFromB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_to_bytes := fun _ _ _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwToB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_from_field := fun _ _ _ _ ev => eval_u32_from_field_of_lib u64Lib hwComp hwFF hwFromF ev
    u32_less_than_fields := fun _ _ _ _ _ ev =>
      eval_u32_less_than_fields_of_lib fc u64Lib hwComp hwFF hwLtf ev
  }, ?_⟩
  intro entry hmem
  have hent := (List.all_eq_true.mp hKP) entry hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
  exact worldHasFn_of_check s hent.1 hent.2

/-- Soundness of the base checks alone (`checkKernelPrimBaseTables` + `checkKernelPrimBaseFns`):
builds `KernelPrimBaseContracts s.world` (including `UInt64::{add,from_fields,eq}`) without
requiring any `KernelPrim::*` function. Used for typed word programs, whose lowering emits
`UInt64::add` / `UInt64::from_fields`, which `TypedWorld.checkTypedWorld` does not pin. -/
theorem kernelPrimBaseContracts_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (hT : checkKernelPrimBaseTables s = true) (hF : checkKernelPrimBaseFns s = true) :
    KernelPrimBaseContracts s.world := by
  simp only [checkKernelPrimBaseTables, checkKernelPrimBaseFns, Bool.and_eq_true, and_assoc] at hT hF
  obtain ⟨hTabs, hNoFF, hMapFF, hInFF, hOutFF⟩ := hT
  obtain ⟨hU64, hU64FF, hAdd, hEq, hU32FromB, hU32ToB, hU32Comp, hU32FF, hU32FromF, hU32Ltf⟩ := hF
  have tables := u8TablesMatch_of_check hTabs
  have u64Lib := u64LibraryWorld_of_check s tables hU64
  have u64C := U64Contracts.ofLibraryWorld u64Lib fc
  have hwU64FF := worldHasFn_of_check s (by decide) hU64FF
  have hwAdd := worldHasFn_of_check s (by decide) hAdd
  have hwEq := worldHasFn_of_check s (by decide) hEq
  have hwFromB := worldHasFn_of_check s (by decide) hU32FromB
  have hwToB := worldHasFn_of_check s (by decide) hU32ToB
  have hwComp := worldHasFn_of_check s (by decide) hU32Comp
  have hwFF := worldHasFn_of_check s (by decide) hU32FF
  have hwFromF := worldHasFn_of_check s (by decide) hU32FromF
  have hwLtf := worldHasFn_of_check s (by decide) hU32Ltf
  exact {
    u64 := u64C
    u8_to_field := fun _ _ _ _ ev => Gadgets.u8_to_field_spec u64Lib ev
    u8_from_field := u8_from_field_of_check hNoFF hMapFF hInFF hOutFF
    u64_from_fields := fun _ _ _ _ _ _ _ _ _ _ _ ev =>
      eval_u64_from_fields_of_lib u64Lib hwU64FF ev
    u64_add := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_add_of_lib fc u64Lib hwAdd ha hb ev
    u64_eq := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_eq_of_lib fc u64Lib hwEq ha hb ev
    u32_from_bytes := fun _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwFromB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_to_bytes := fun _ _ _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwToB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_from_field := fun _ _ _ _ ev => eval_u32_from_field_of_lib u64Lib hwComp hwFF hwFromF ev
    u32_less_than_fields := fun _ _ _ _ _ ev =>
      eval_u32_less_than_fields_of_lib fc u64Lib hwComp hwFF hwLtf ev }

end WorldAndChecker

/-! ## Section 4: Complete Operational `EvalFn` Contracts for All 55 `KernelPrim` Chips -/

section StructuralMapF

variable {F : Type} [Field F]

mutual
private def mapPatF : Generic.Pattern Nat → Generic.Pattern F
  | .literal 0 => .literal 0
  | .literal 1 => .literal 1
  | .literal x => .literal (x : F)
  | .wildcard => .wildcard
  | .bind n => .bind n
  | .global n t => .global n t
  | .orElse l r ns => .orElse (mapPatF l) (mapPatF r) ns
  | .load p => .load (mapPatF p)
  | .record head xs => .record head (mapPatListF xs)
  | .tuple xs => .tuple (mapPatListF xs)
  | .array xs => .array (mapPatListF xs)
  | .repeat p n => .repeat (mapPatF p) n
  | .construct t c xs => .construct t c (mapPatListF xs)
  | .constructAs ps t c xs => .constructAs ps t c (mapPatListF xs)

private def mapPatListF : List (Generic.Pattern Nat) → List (Generic.Pattern F)
  | [] => []
  | p :: ps => mapPatF p :: mapPatListF ps
end

mutual
private theorem mapPatF_eq_map : ∀ p : Generic.Pattern Nat,
    mapPatF (F := F) p = p.map (Nat.cast : Nat → F)
  | .literal 0 => by simp [mapPatF, Generic.Pattern.map]
  | .literal 1 => by simp [mapPatF, Generic.Pattern.map]
  | .literal (x + 2) => by simp [mapPatF, Generic.Pattern.map]
  | .wildcard => by simp [mapPatF, Generic.Pattern.map]
  | .bind _ => by simp [mapPatF, Generic.Pattern.map]
  | .global _ _ => by simp [mapPatF, Generic.Pattern.map]
  | .orElse l r _ => by simp [mapPatF, Generic.Pattern.map, mapPatF_eq_map l, mapPatF_eq_map r]
  | .load p => by simp [mapPatF, Generic.Pattern.map, mapPatF_eq_map p]
  | .record _ xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .tuple xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .array xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .repeat p _ => by simp [mapPatF, Generic.Pattern.map, mapPatF_eq_map p]
  | .construct _ _ xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .constructAs _ _ _ xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]

private theorem mapPatListF_eq_map : ∀ ps : List (Generic.Pattern Nat),
    mapPatListF (F := F) ps = ps.map (Generic.Pattern.map (Nat.cast : Nat → F))
  | [] => rfl
  | p :: ps => by simp [mapPatListF, mapPatF_eq_map p, mapPatListF_eq_map ps]
end

mutual
private def mapExprF : Generic.Expr Nat → Generic.Expr F
  | .literal 0 => .literal 0
  | .literal 1 => .literal 1
  | .literal x => .literal (x : F)
  | .var n => .var n
  | .global n t => .global n t
  | .tuple xs => .tuple (mapExprListF xs)
  | .array xs => .array (mapExprListF xs)
  | .repeat x n => .repeat (mapExprF x) n
  | .index x i => .index (mapExprF x) i
  | .slice x s e => .slice (mapExprF x) s e
  | .construct n ts c xs => .construct n ts c (mapExprListF xs)
  | .constructAs ps t c xs => .constructAs ps t c (mapExprListF xs)
  | .record head xs => .record head (mapExprListF xs)
  | .update ps xs => .update ps (mapExprListF xs)
  | .builtin op xs => .builtin op (mapExprListF xs)
  | .member x f => .member (mapExprF x) f
  | .project x i => .project (mapExprF x) i
  | .letValue p x b => .letValue (mapPatF p) (mapExprF x) (mapExprF b)
  | .store x => .store (mapExprF x)
  | .load x => .load (mapExprF x)
  | .hint t k ch => .hint t (mapExprF k) ch
  | .neg x => .neg (mapExprF x)
  | .binary op x y => .binary op (mapExprF x) (mapExprF y)
  | .call n ts xs => .call n ts (mapExprListF xs)
  | .matchValue x arms => .matchValue (mapExprF x) (mapArmListF arms)
  | .control kind b => .control kind (mapExprF b)

private def mapExprListF : List (Generic.Expr Nat) → List (Generic.Expr F)
  | [] => []
  | x :: xs => mapExprF x :: mapExprListF xs

private def mapArmListF : List (Generic.Pattern Nat × Generic.Expr Nat) →
    List (Generic.Pattern F × Generic.Expr F)
  | [] => []
  | (p, b) :: rest => (mapPatF p, mapExprF b) :: mapArmListF rest
end

mutual
private theorem mapExprF_eq_map : ∀ e : Generic.Expr Nat,
    mapExprF (F := F) e = e.map (Nat.cast : Nat → F)
  | .literal 0 => by simp [mapExprF, Generic.Expr.map]
  | .literal 1 => by simp [mapExprF, Generic.Expr.map]
  | .literal (x + 2) => by simp [mapExprF, Generic.Expr.map]
  | .var _ => by simp [mapExprF, Generic.Expr.map]
  | .global _ _ => by simp [mapExprF, Generic.Expr.map]
  | .tuple xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .array xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .repeat x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .index x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .slice x _ _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .construct _ _ _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .constructAs _ _ _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .record _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .update _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .builtin _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .member x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .project x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .letValue p x b => by
    simp [mapExprF, Generic.Expr.map, mapPatF_eq_map p, mapExprF_eq_map x, mapExprF_eq_map b]
  | .store x => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .load x => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .hint _ k _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map k]
  | .neg x => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .binary _ x y => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x, mapExprF_eq_map y]
  | .call _ _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .matchValue x arms => by
    simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x, mapArmListF_eq_map arms]
  | .control _ b => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map b]

private theorem mapExprListF_eq_map : ∀ xs : List (Generic.Expr Nat),
    mapExprListF (F := F) xs = xs.map (Generic.Expr.map (Nat.cast : Nat → F))
  | [] => rfl
  | x :: xs => by simp [mapExprListF, mapExprF_eq_map x, mapExprListF_eq_map xs]

private theorem mapArmListF_eq_map : ∀ arms : List (Generic.Pattern Nat × Generic.Expr Nat),
    mapArmListF (F := F) arms =
      arms.map (fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F)))
  | [] => rfl
  | (p, b) :: rest => by
    simp [mapArmListF, mapPatF_eq_map p, mapExprF_eq_map b, mapArmListF_eq_map rest]
end

end StructuralMapF

section ChipProofs

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

omit [DecidableEq F] in
private theorem kpPlain {e : Expr} (hp : isPlainExpr e = true) :
    isPlainExpr (e.map (Nat.cast : Nat → F)) = true := by
  rw [isPlainExpr_map]; exact hp

private theorem kpEvalFn_inv (w : KernelPrimWorld world) {nm : String} {ps : List String}
    {body : Expr} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world nm args h r h')
    (hmem : (nm, ps, body) ∈ expectedKernelPrimFnsNat)
    (hplain : isPlainExpr body = true) :
    args.length = ps.length ∧
    EvalExpr world [] (ps.zip args) (mapExprF (F := F) body) h r h' := by
  have hfn : WorldHasFn world nm ps (elabBody body) :=
    w.hasFn (nm, ps, elabBody body)
      (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)
  have hres := evalFn_plain_inv hfn (kpPlain hplain) ev
  dsimp only [elabBody] at hres
  rw [← mapExprF_eq_map body] at hres
  exact hres

private theorem kpEvalFnN_inv (w : KernelPrimWorld world) {d : Nat} {nm : String}
    {ps : List String} {body : Expr} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d nm args h r h')
    (hmem : (nm, ps, body) ∈ expectedKernelPrimFnsNat)
    (hplain : isPlainExpr body = true) :
    args.length = ps.length ∧
    EvalExprN world d [] (ps.zip args) (mapExprF (F := F) body) h r h' := by
  have hfn : WorldHasFn world nm ps (elabBody body) :=
    w.hasFn (nm, ps, elabBody body)
      (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)
  have hres := evalFnN_plain_inv hfn (kpPlain hplain) ev
  dsimp only [elabBody] at hres
  rw [← mapExprF_eq_map body] at hres
  exact hres

private theorem u64_add_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::add" [vx, vy] h r h') :
    ∃ ws, RepU64 h (u64Mk ((x.toNat + y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))) ws ∧
      r = .tuple [ws, .field (((x.toNat + y.toNat) / U64.base : Nat) : F)] ∧ h' = h := by
  obtain ⟨ws, hws, rfl, rfl⟩ :=
    w.base.u64_add x.toNat y.toNat vx vy h r h'
      ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨ws, ?_, rfl, rfl⟩
  rw [repU64_iff_isU64Val, u64Mk_toNat]
  exact hws

private theorem u64_sub_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::sub_with_borrow" [vx, vy] h r h') :
    ∃ wd, RepU64 h (u64Mk ((x.toNat + U64.base - y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))) wd ∧
      r = .tuple [wd, .field (if x.toNat < y.toNat then 1 else 0)] ∧ h' = h := by
  obtain ⟨wd, hwd, rfl, rfl⟩ :=
    w.base.u64.sub_with_borrow x.toNat y.toNat vx vy h r h'
      ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨wd, ?_, rfl, rfl⟩
  rw [repU64_iff_isU64Val, u64Mk_toNat]
  exact hwd

private theorem u64_mul_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::mul" [vx, vy] h r h') :
    ∃ wlo whi,
      RepU64 h (u64Mk ((x.toNat * y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))) wlo ∧
      RepU64 h (u64Mk ((x.toNat * y.toNat) / U64.base) (by
        have hx' : x.toNat < U64.base := u64_toNat_lt_base x
        have hy' : y.toNat < U64.base := u64_toNat_lt_base y
        exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx' hy'))) whi ∧
      r = .tuple [wlo, whi] ∧ h' = h := by
  obtain ⟨wlo, whi, hlo, hhi, rfl, rfl⟩ :=
    w.base.u64.mul x.toNat y.toNat vx vy h r h'
      ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨wlo, whi, ?_, ?_, rfl, rfl⟩
  · rw [repU64_iff_isU64Val, u64Mk_toNat]; exact hlo
  · rw [repU64_iff_isU64Val, u64Mk_toNat]; exact hhi

private theorem u64_is_zero_rep (w : KernelPrimWorld world) {x : UInt64} {vx r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (ev : EvalFn world "UInt64::is_zero" [vx] h r h') :
    r = .field (if x.toNat = 0 then 1 else 0) ∧ h' = h :=
  w.base.u64.is_zero x.toNat vx h r h' ((repU64_iff_isU64Val h x vx).mp hx) ev

private theorem u64_eq_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::eq" [vx, vy] h r h') :
    r = .field (if x = y then 1 else 0) ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64_eq x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [hr]; by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt64.toNat_inj.mp h)
    simp [hxy, hne]

private theorem u64_and_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::and" [vx, vy] h r h') :
    RepU64 h (x &&& y) r ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64.and x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [repU64_iff_isU64Val, UInt64.toNat_and]; exact hr

private theorem u64_or_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::or" [vx, vy] h r h') :
    RepU64 h (x ||| y) r ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64.or x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [repU64_iff_isU64Val, UInt64.toNat_or]; exact hr

private theorem u64_xor_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::xor" [vx, vy] h r h') :
    RepU64 h (x ^^^ y) r ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64.xor x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [repU64_iff_isU64Val, UInt64.toNat_xor]; exact hr

/-! ### 4.1 Helper Chips (`u64_byte`, `klimbs_nil`, `klimbs_cons`, `klimbs_step`) -/

theorem eval_u64_byte (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b : Nat} (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::u64_byte" [.field (b : F)] h r h') :
    RepU64 h (u64Mk b (by unfold U64.base; omega)) r ∧ h' = h := by
  obtain ⟨_, body⟩ := kpEvalFn_inv w ev (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vz, _, evz, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨v0, _, ev0, cal0⟩ := evalExpr_call1_inv evz
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
  obtain ⟨rfl, rfl, b0, hb0, heq0⟩ := w.base.u8_from_field _ _ _ _ cal0
  have hb0z : b0 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using (Value.field.inj heq0).symm)
  subst hb0z
  obtain ⟨v0', v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExpr_array8_inv k1
  obtain ⟨vb, _, evb, calb⟩ := evalExpr_call1_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl, _, _, _⟩ := w.base.u8_from_field _ _ _ _ calb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  exact ⟨repU64_of_u8_byte _ hb, rfl⟩

private theorem eval_u64_byte_lit (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b : Nat} (hb : b < 256) {v : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::u64_byte" [.field v] h r h')
    (hv : v = (b : F) := by simp) :
    RepU64 h (u64Mk b (by unfold U64.base; omega)) r ∧ h' = h := by
  subst hv; exact eval_u64_byte fc w hb ev

private theorem eval_const_single_limb (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {d : Nat} {locals : Environment F Nat} {b : Nat} (hbpos : 0 < b) (hb : b < 256)
    {v : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [limbTyF]) "Cons"
        [.call "KernelPrim::u64_byte" (some []) [.literal v],
         .store (.construct "Lists::Node" (some [limbTyF]) "Nil" [])])) h r h')
    (hv : v = (b : F) := by simp) :
    Heap.Extends h h' ∧ RepLimbsC h' b r := by
  obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
    evalExprN_store_listCons_inv ty_subst_nil_arr8 ev
  obtain ⟨_, vbl, _, _, evbl, calb⟩ := evalExprN_call1_inv evhd
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evbl
  obtain ⟨hwb, rfl⟩ := eval_u64_byte_lit fc w hb (evalFnN_to_evalFn calb) hv
  obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
  exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
    [u64Mk b (by unfold U64.base; omega)], lrep_allocCons hwb (lrep_allocNil _),
    by simp [limbsVal_cons, limbsVal_nil, u64Mk_toNat],
    canonLimbs_cons_of_pos canonLimbs_nil (by simp [limbsVal_cons, u64Mk_toNat]; omega)⟩

theorem eval_klimbs_nil (w : KernelPrimWorld world) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_nil" [] h r h') :
    Heap.Extends h h' ∧ LRep h' [] r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 body
  exact ⟨Heap.Extends.snoc _ _, lrep_allocNil _⟩

theorem eval_klimbs_cons (w : KernelPrimWorld world)
    {l : UInt64} {ls : List UInt64} {vw vp r : SourceValue F} {h h' : Heap F}
    (hw : RepU64 h l vw) (hp : LRep h ls vp)
    (ev : EvalFn world "KernelPrim::klimbs_cons" [vw, vp] h r h') :
    Heap.Extends h h' ∧ LRep h' (l :: ls) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_arr8 body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
  exact ⟨Heap.Extends.snoc _ _, lrep_allocCons hw hp⟩

theorem eval_klimbs_step (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {ls : List UInt64} {p r : SourceValue F} {h h' : Heap F}
    (hp : LRep h ls p)
    (ev : EvalFn world "KernelPrim::klimbs_step" [p] h r h') :
    h' = h ∧
    ((ls = [] ∧ ∃ wz, RepU64 h 0 wz ∧ r = .tuple [.field 0, wz, p]) ∨
     (∃ l rest vl vr, ls = l :: rest ∧ RepU64 h l vl ∧ LRep h rest vr ∧
       r = .tuple [.field 1, vl, vr])) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hp body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
  · obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExprN_tuple3_inv evNil
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨_, vz, _, _, evz, calz⟩ := evalExprN_call1_inv e1
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evz
    obtain ⟨hwz, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn calz)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    exact ⟨rfl, .inl ⟨rfl, _, hwz, rfl⟩⟩
  · obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExprN_tuple3_inv evCons
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    exact ⟨rfl, .inr ⟨l, rest, vl, vr, rfl, hvl, hvr, rfl⟩⟩


end ChipProofs

end IxCC.AiurBackend.KernelPrimSpec
