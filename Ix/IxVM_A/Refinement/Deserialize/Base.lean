import IxVM_A.Mirrors.Deserialize
import Ix.IxVM_A.Refinement.TagNWide
import Ix.IxVM_A.Refinement.Address64

/-! # The Deserialize slice: `UInt64` and `IxonDeserialize` primitives

On top of the generated
mirrors in `IxVM.Mirrors.Deserialize`, this module establishes:

* `fromField_mapCall_inv` and `u64BytesMeasure_dec`: the decreasing measure on
  8-byte `UInt64` tuples for every count-recursive `IxonDeserialize` function
  guarded by `UInt64::is_zero` and decremented by `UInt64::saturating_pred`;
* `buildSuccChain_complete` and `getU64List_complete`: completeness of the two
  recursive mirrors `IxonDeserialize::build_succ_chain` and
  `IxonDeserialize::get_u64_list`;
* `*_run` and refinement theorems for the `UInt64` and `IxonDeserialize`
  leaf primitives (`UInt64::is_zero`, `UInt64::eq`, `UInt64::saturating_pred`,
  `UInt64::to_field`, `IxonDeserialize::read_byte`,
  `IxonDeserialize::assert_wire_bool`, `IxonDeserialize::get_quot_kind`,
  `IxonDeserialize::unpack_def_kind_safety`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace IxVM.Refinement.Deserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.TagN

set_option linter.unusedSimpArgs false

@[simp] theorem value_type_construct (name ctor : String) (args : List (SourceValue F)) :
    (Value.construct name ctor args).type = .enum name := by
  rw [Value.type]

/-! ## Inversion of `UInt8::from_field` and the `UInt64` count measure -/

theorem mem_zip_map_iff {α β γ : Type} {l : List α} {f : α → β} {g : α → γ} {p : β × γ} :
    p ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, p = (f x, g x) := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, .inl rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨x, hx, rfl⟩

theorem find_fromFieldMap :
    IxVM_A.coreTables.findMap? "UInt8::from_field" = some fromFieldMap := by
  decide +kernel

/-- **Any successful `UInt8::from_field` map call** returns its input unchanged,
leaves the heap unchanged, and witnesses that the input is a byte `< 256`. -/
theorem fromField_mapCall_inv {v w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A.source.tables "UInt8::from_field" [v] h = some (w, h')) :
    w = v ∧ h' = h ∧ ∃ x : Nat, x < 256 ∧ v = .field (x : F) := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A.source.tables "UInt8::from_field" [v] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::from_field" = some map at found
    rw [find_fromFieldMap, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows fromFieldMap =
        IxVM_A.byteInputsTable.rows.zip IxVM_A.byteValuesTable.rows := by
      simp only [Aiur.Program.mapRows, show fromFieldMap.input = "UInt8::byte_inputs" from rfl,
        show fromFieldMap.output = "UInt8::byte_values" from rfl, IxVM_A.find_byteInputs,
        IxVM_A.find_byteValues]
    change (key, row) ∈ IxVM_A.coreTables.mapRows fromFieldMap at mem
    rw [rows] at mem
    simp only [IxVM_A.byteInputsTable, IxVM_A.byteValuesTable, List.map_map] at mem
    obtain ⟨x, hx, hkr⟩ := mem_zip_map_iff.mp mem
    simp only [List.mem_range] at hx
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp [Constant.toValue, Value.mapAddress] at hv
    subst hv
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl, x, hx, rfl⟩

theorem saturatingPred_step {b v w : SourceValue F} {h h' : Heap F} (hb : b ≠ .field 0)
    (op : evalBinOp .sub b (.field 1) = .ok v)
    (hm : mapCall IxVM_A.source.tables "UInt8::from_field" [v] h = some (w, h')) :
    u64Measure w < u64Measure b ∧ h' = h := by
  obtain ⟨rfl, rfl, -⟩ := fromField_mapCall_inv hm
  exact ⟨u64Measure_dec hb op, rfl⟩

/-- **Measure of an 8-byte `UInt64` value** for count-recursive deserializers:
the base-256 weighted sum of the 8 limbs' `u64Measure`s. -/
def u64BytesMeasure : SourceValue F → Nat
  | .tuple [b0, b1, b2, b3, b4, b5, b6, b7] =>
    u64Measure b0 + 256 * (u64Measure b1 + 256 * (u64Measure b2 + 256 * (u64Measure b3 +
      256 * (u64Measure b4 + 256 * (u64Measure b5 + 256 * (u64Measure b6 + 256 * u64Measure b7))))))
  | _ => 0

@[simp] theorem u64Measure_zero : u64Measure (.field 0 : SourceValue F) = 0 := rfl

@[simp] theorem u64Measure_255 : u64Measure (.field 255 : SourceValue F) = 255 := by
  decide +kernel

theorem saturatingPred_bind_inv {b : SourceValue F} {h : Heap F}
    {f : SourceValue F × Heap F → Option α} {res : α}
    (hb : b ≠ .field 0)
    (hrun : Option.bind
      (Option.bind
        (match evalBinOp .sub b (.field 1) with
          | .ok z => some (z, h)
          | .error _ => none)
        (fun x => mapCall IxVM_A.source.tables "UInt8::from_field" [x.1] x.2))
      f = some res) :
    ∃ w, u64Measure w < u64Measure b ∧ f (w, h) = some res := by
  cases op : evalBinOp .sub b (.field 1) with
  | error _ => simp [op, Option.bind] at hrun
  | ok v =>
    simp only [op, Option.bind] at hrun
    cases hm : mapCall IxVM_A.source.tables "UInt8::from_field" [v] h with
    | none => simp [hm, Option.bind] at hrun
    | some wh =>
      simp only [hm, Option.bind] at hrun
      rcases wh with ⟨w, h'⟩
      obtain ⟨hlt, rfl⟩ := saturatingPred_step hb op hm
      exact ⟨w, hlt, hrun⟩

/-- **When `UInt64::is_zero` returns `0`, `UInt64::saturating_pred` strictly
decreases `u64BytesMeasure`.** -/
theorem u64BytesMeasure_dec {x y : SourceValue F} {h1 h2 h3 h4 : Heap F}
    (hiz : EvalFn W "UInt64::is_zero" [x] h1 (.field 0) h2)
    (hsp : EvalFn W "UInt64::saturating_pred" [x] h3 y h4) :
    u64BytesMeasure y < u64BytesMeasure x := by
  obtain ⟨k1, hk1⟩ := Mirrors.«UInt64::is_zero».of_eval hiz
  have hiz_run := hk1 (k1 + 1) (by omega)
  have hne : x ≠ .tuple [.field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0] := by
    intro heq
    subst heq
    simp [Mirrors.«UInt64::is_zero»] at hiz_run
  obtain ⟨k2, hk2⟩ := Mirrors.«UInt64::saturating_pred».of_eval hsp
  have hsp_run := hk2 (k2 + 2) (by omega)
  dsimp only [Mirrors.«UInt64::saturating_pred»] at hsp_run
  split at hsp_run
  · simp only [Mirrors.«UInt8::to_field», bind, Option.bind] at hsp_run
    split_ifs at hsp_run
    · subst_vars; exact (hne rfl).elim
    all_goals {
      obtain ⟨w, hlt, hsp_run⟩ := saturatingPred_bind_inv (by assumption) hsp_run
      simp only [Option.some.injEq, Prod.mk.injEq] at hsp_run
      rcases hsp_run with ⟨rfl, rfl⟩
      subst_vars
      simp only [u64BytesMeasure, u64Measure_zero, u64Measure_255]
      omega
    }
  · cases hsp_run

/-! ## Completeness of the recursive mirrors -/

/-- **Every derivation of `IxonDeserialize::build_succ_chain` is a run of its
mirror**, by strong induction on `u64BytesMeasure x_count`. -/
theorem buildSuccChain_complete : Mirrors.«IxonDeserialize::build_succ_chain».Complete := by
  suffices H : ∀ m, ∀ {x_base x_count : SourceValue F} {h h' : Heap F} {r : SourceValue F},
      u64BytesMeasure x_count = m →
      EvalFn W "IxonDeserialize::build_succ_chain" [x_base, x_count] h r h' →
      ∃ k0, ∀ k ≥ k0, Mirrors.«IxonDeserialize::build_succ_chain» k h x_base x_count = some (r, h') by
    intro x_base x_count h h' r ev
    exact H _ rfl ev
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x_base x_count h h' r hm ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.build_succ_chain.lookup
    (by simp [IxVM_A.IxonDeserialize.build_succ_chain, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.build_succ_chain] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv
  simp at l15
  subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨k16, hk17⟩ := Mirrors.«UInt64::is_zero».of_eval callee9
  rw [matchPattern_bind] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
  obtain ⟨l25, rfl⟩ := d22.var_inv
  simp at l25
  subst l25
  rcases selectArm_literal_inv sel23 with ⟨hc26, rfl, rfl⟩ | ⟨hc26, sel27⟩
  · obtain ⟨l28, rfl⟩ := d24.var_inv
    simp at l28
    subst l28
    refine ⟨k16 + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp (config := { decide := true, maxSteps := 10000000 })
      [Mirrors.«IxonDeserialize::build_succ_chain», hk17 k' (by omega), hc26]
  · rcases selectArm_literal_inv sel27 with ⟨hc28, rfl, rfl⟩ | ⟨hc28, sel29⟩
    · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
      obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv
      simp at l45
      subst l45
      obtain ⟨v46, vs47, m48, rfl, d49, args50⟩ := args44.cons_inv
      obtain ⟨vs51, m52, args53, callee54⟩ := d49.call_inv
      obtain ⟨v55, vs56, m57, rfl, d58, args59⟩ := args53.cons_inv
      obtain ⟨l60, rfl⟩ := d58.var_inv
      simp at l60
      subst l60
      obtain ⟨rfl, rfl⟩ := args59.nil_inv
      rw [instanceName_plain_some] at callee54
      obtain ⟨k61, hk62⟩ := Mirrors.«UInt64::saturating_pred».of_eval callee54
      obtain ⟨rfl, rfl⟩ := args50.nil_inv
      rw [instanceName_plain_some] at callee39
      have hdec : u64BytesMeasure v46 < m := hm ▸ u64BytesMeasure_dec (hc28 ▸ callee9) callee54
      obtain ⟨k63, hk64⟩ := ih (u64BytesMeasure v46) hdec rfl callee39
      rw [matchPattern_bind] at mt34
      simp only [Except.ok.injEq, Option.some.injEq] at mt34
      subst mt34
      obtain ⟨vs65, args66, rfl⟩ := d35.construct_inv
      obtain ⟨v67, vs68, m69, rfl, d70, args71⟩ := args66.cons_inv
      obtain ⟨v72, m73, d74, rfl, rfl⟩ := d70.store_inv
      obtain ⟨l75, rfl⟩ := d74.var_inv
      simp at l75
      subst l75
      obtain ⟨rfl, rfl⟩ := args71.nil_inv
      refine ⟨k16 + k61 + k63 + 1, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp (config := { decide := true, maxSteps := 10000000 })
        [Mirrors.«IxonDeserialize::build_succ_chain», hk17 k' (by omega), hc26, hc28,
          hk62 k' (by omega), hk64 k' (by omega)]
    · simp [SourceSemantics.selectArm] at sel29

/-- **Every derivation of `IxonDeserialize::get_u64_list` is a run of its
mirror**, by strong induction on `u64BytesMeasure x_count`. -/
theorem getU64List_complete : Mirrors.«IxonDeserialize::get_u64_list».Complete := by
  suffices H : ∀ m, ∀ {x_stream x_count : SourceValue F} {h h' : Heap F} {r : SourceValue F},
      u64BytesMeasure x_count = m →
      EvalFn W "IxonDeserialize::get_u64_list" [x_stream, x_count] h r h' →
      ∃ k0, ∀ k ≥ k0, Mirrors.«IxonDeserialize::get_u64_list» k h x_stream x_count = some (r, h') by
    intro x_stream x_count h h' r ev
    exact H _ rfl ev
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x_stream x_count h h' r hm ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_u64_list.lookup
    (by simp [IxVM_A.IxonDeserialize.get_u64_list, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_u64_list] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv
  simp at l15
  subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨k16, hk17⟩ := Mirrors.«UInt64::is_zero».of_eval callee9
  rw [matchPattern_bind] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
  obtain ⟨l25, rfl⟩ := d22.var_inv
  simp at l25
  subst l25
  rcases selectArm_literal_inv sel23 with ⟨hc26, rfl, rfl⟩ | ⟨hc26, sel27⟩
  · obtain ⟨vs28, args29, rfl⟩ := d24.tuple_inv
    obtain ⟨v30, vs31, m32, rfl, d33, args34⟩ := args29.cons_inv
    obtain ⟨v35, m36, d37, rfl, rfl⟩ := d33.store_inv
    obtain ⟨vs38, args39, rfl⟩ := d37.construct_inv
    obtain ⟨rfl, rfl⟩ := args39.nil_inv
    obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args34.cons_inv
    obtain ⟨l45, rfl⟩ := d43.var_inv
    simp at l45
    subst l45
    obtain ⟨rfl, rfl⟩ := args44.nil_inv
    refine ⟨k16 + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp (config := { decide := true, maxSteps := 10000000 })
      [Mirrors.«IxonDeserialize::get_u64_list», hk17 k' (by omega), hc26]
  · rcases selectArm_literal_inv sel27 with ⟨hc28, rfl, rfl⟩ | ⟨hc28, sel29⟩
    · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
      obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv
      simp at l45
      subst l45
      obtain ⟨rfl, rfl⟩ := args44.nil_inv
      rw [instanceName_plain_some] at callee39
      obtain ⟨k46, hk47⟩ := Mirrors.«IxonDeserialize::get_tagn0».of_eval getU64le_complete callee39
      obtain ⟨ys48, hp49, hl50, ml51⟩ := matchPattern_tuple_inv mt34
      rcases ys48 with _ | ⟨y52, _ | ⟨y53, _ | ⟨_, _⟩⟩⟩ <;> simp at hl50
      simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at ml51
      subst ml51
      obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
      obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
      obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
      obtain ⟨l69, rfl⟩ := d67.var_inv
      simp at l69
      subst l69
      obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
      obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
      obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
      obtain ⟨l84, rfl⟩ := d82.var_inv
      simp at l84
      subst l84
      obtain ⟨rfl, rfl⟩ := args83.nil_inv
      rw [instanceName_plain_some] at callee78
      obtain ⟨k85, hk86⟩ := Mirrors.«UInt64::saturating_pred».of_eval callee78
      obtain ⟨rfl, rfl⟩ := args74.nil_inv
      rw [instanceName_plain_some] at callee63
      have hdec : u64BytesMeasure v70 < m := hm ▸ u64BytesMeasure_dec (hc28 ▸ callee9) callee78
      obtain ⟨k87, hk88⟩ := ih (u64BytesMeasure v70) hdec rfl callee63
      obtain ⟨ys89, hp90, hl91, ml92⟩ := matchPattern_tuple_inv mt58
      rcases ys89 with _ | ⟨y93, _ | ⟨y94, _ | ⟨_, _⟩⟩⟩ <;> simp at hl91
      simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at ml92
      subst ml92
      obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
      obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
      obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
      obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
      obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
      obtain ⟨l112, rfl⟩ := d110.var_inv
      simp at l112
      subst l112
      obtain ⟨v113, vs114, m115, rfl, d116, args117⟩ := args111.cons_inv
      obtain ⟨l118, rfl⟩ := d116.var_inv
      simp at l118
      subst l118
      obtain ⟨rfl, rfl⟩ := args117.nil_inv
      obtain ⟨v119, vs120, m121, rfl, d122, args123⟩ := args101.cons_inv
      obtain ⟨l124, rfl⟩ := d122.var_inv
      simp at l124
      subst l124
      obtain ⟨rfl, rfl⟩ := args123.nil_inv
      refine ⟨k16 + k46 + k85 + k87 + 1, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp (config := { decide := true, maxSteps := 10000000 })
        [Mirrors.«IxonDeserialize::get_u64_list», hk17 k' (by omega), hc26, hc28,
          hk47 k' (by omega), hp49, hk86 k' (by omega), hk88 k' (by omega), hp90]
    · simp [SourceSemantics.selectArm] at sel29

/-! ## `UInt64` mirror behavior -/

private def bytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private theorem mod256_add_mul {a b : Nat} (ha : a < 256) : (a + 256 * b) % 256 = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem div256_add_mul {a b : Nat} (ha : a < 256) : (a + 256 * b) / 256 = b := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem bytes8_lt {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    bytes8 b0 b1 b2 b3 b4 b5 b6 b7 < 18446744073709551616 := by
  have step : ∀ {a m bound : Nat}, a < 256 → m < bound → a + 256 * m < 256 * bound := by
    intro a m bound ha hm
    have : 256 * (m + 1) ≤ 256 * bound := Nat.mul_le_mul_left 256 hm
    calc a + 256 * m < 256 + 256 * m := Nat.add_lt_add_right ha _
      _ = 256 * (m + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ 256 * bound := this
  unfold bytes8
  exact step h0 (step h1 (step h2 (step h3 (step h4 (step h5 (step h6 h7))))))

private theorem eq_bytes8 {n : Nat} (hn : n < 18446744073709551616) :
    n = bytes8 (n % 256) (n / 256 % 256) (n / 65536 % 256) (n / 16777216 % 256)
      (n / 4294967296 % 256) (n / 1099511627776 % 256) (n / 281474976710656 % 256)
      (n / 72057594037927936 % 256) := by
  unfold bytes8
  have h7 : n / 72057594037927936 % 256 = n / 72057594037927936 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn)
  have d6 : n / 281474976710656 % 256 + 256 * (n / 72057594037927936) = n / 281474976710656 := by
    rw [show (72057594037927936 : Nat) = 281474976710656 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.div_add_mod]
  have d5 : n / 1099511627776 % 256 + 256 * (n / 281474976710656) = n / 1099511627776 := by
    rw [show (281474976710656 : Nat) = 1099511627776 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.div_add_mod]
  have d4 : n / 4294967296 % 256 + 256 * (n / 1099511627776) = n / 4294967296 := by
    rw [show (1099511627776 : Nat) = 4294967296 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.div_add_mod]
  have d3 : n / 16777216 % 256 + 256 * (n / 4294967296) = n / 16777216 := by
    rw [show (4294967296 : Nat) = 16777216 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.div_add_mod]
  have d2 : n / 65536 % 256 + 256 * (n / 16777216) = n / 65536 := by
    rw [show (16777216 : Nat) = 65536 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.div_add_mod]
  have d1 : n / 256 % 256 + 256 * (n / 65536) = n / 256 := by
    rw [show (65536 : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.div_add_mod]
  have d0 : n % 256 + 256 * (n / 256) = n := by
    rw [Nat.add_comm, Nat.div_add_mod]
  rw [h7, d6, d5, d4, d3, d2, d1, d0]

private theorem u64Value_bytes8 {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    u64Value (bytes8 b0 b1 b2 b3 b4 b5 b6 b7) =
      .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
              .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] := by
  let x := bytes8 b0 b1 b2 b3 b4 b5 b6 b7
  have q1 : x / 256 = b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))) :=
    div256_add_mul h0
  have q2 : x / 65536 = b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))) := by
    rw [show (65536 : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul, q1]; exact div256_add_mul h1
  have q3 : x / 16777216 = b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))) := by
    rw [show (16777216 : Nat) = 65536 * 256 from rfl, ← Nat.div_div_eq_div_mul, q2]; exact div256_add_mul h2
  have q4 : x / 4294967296 = b4 + 256 * (b5 + 256 * (b6 + 256 * b7)) := by
    rw [show (4294967296 : Nat) = 16777216 * 256 from rfl, ← Nat.div_div_eq_div_mul, q3]; exact div256_add_mul h3
  have q5 : x / 1099511627776 = b5 + 256 * (b6 + 256 * b7) := by
    rw [show (1099511627776 : Nat) = 4294967296 * 256 from rfl, ← Nat.div_div_eq_div_mul, q4]; exact div256_add_mul h4
  have q6 : x / 281474976710656 = b6 + 256 * b7 := by
    rw [show (281474976710656 : Nat) = 1099511627776 * 256 from rfl, ← Nat.div_div_eq_div_mul, q5]; exact div256_add_mul h5
  have q7 : x / 72057594037927936 = b7 := by
    rw [show (72057594037927936 : Nat) = 281474976710656 * 256 from rfl, ← Nat.div_div_eq_div_mul, q6]; exact div256_add_mul h6
  have q0 : x % 256 = b0 := mod256_add_mul h0
  change u64Value x = _
  unfold u64Value
  rw [q0, q1, q2, q3, q4, q5, q6, q7, mod256_add_mul h1, mod256_add_mul h2,
    mod256_add_mul h3, mod256_add_mul h4, mod256_add_mul h5, mod256_add_mul h6, Nat.mod_eq_of_lt h7]

private theorem add_mul_sub_one_of_ne {a m : Nat} (ha : a ≠ 0) :
    (a + 256 * m) - 1 = (a - 1) + 256 * m := by
  cases a with
  | zero => exact (ha rfl).elim
  | succ a' => rw [Nat.succ_add, Nat.add_sub_cancel]; rfl

private theorem zero_add_mul_sub_one {m : Nat} (hm : m ≠ 0) :
    (0 + 256 * m) - 1 = 255 + 256 * (m - 1) := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ m' => rw [Nat.zero_add, Nat.mul_succ, Nat.add_sub_cancel]; omega

private theorem add_mul_ne_zero_of_right {a m : Nat} (hm : m ≠ 0) : a + 256 * m ≠ 0 := by
  intro h; have : 256 * m = 0 := Nat.eq_zero_of_add_eq_zero_left h; omega

private theorem add_mul_ne_zero_of_left {a m : Nat} (ha : a ≠ 0) : a + 256 * m ≠ 0 := by
  intro h; exact ha (Nat.eq_zero_of_add_eq_zero_right h)

private theorem add_mul_add_one {a m : Nat} : (a + 256 * m) + 1 = (a + 1) + 256 * m := by
  omega

private theorem full_add_mul_add_one {m : Nat} : (255 + 256 * m) + 1 = 0 + 256 * (m + 1) := by
  rw [Nat.zero_add, Nat.mul_succ]; omega

/-- **`u64Value` is injective** on 64-bit naturals. -/
theorem u64Value_inj {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    u64Value a = u64Value b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [u64Value, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e0 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h0
  have e1 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h1
  have e2 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h2
  have e3 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h3
  have e4 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h4
  have e5 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h5
  have e6 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h6
  have e7 := IxVM_A.natCast_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) h7
  rw [eq_bytes8 ha, eq_bytes8 hb, e0, e1, e2, e3, e4, e5, e6, e7]

theorem u64Value_zero :
    u64Value 0 = .tuple [.field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0] := by
  simp [u64Value]

/-- **`UInt64::is_zero` on `u64Value n`** returns `1` if `n = 0` and `0` otherwise. -/
theorem u64IsZero_run {n : Nat} (hn : n < 18446744073709551616) (k : Nat) (h : Heap F) :
    Mirrors.«UInt64::is_zero» (k + 1) h (u64Value n) =
      some (.field (if n = 0 then 1 else 0), h) := by
  have heq : (u64Value n = .tuple [.field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0]) ↔ n = 0 := by
    rw [← u64Value_zero, u64Value_inj hn (by decide)]
  simp only [Mirrors.«UInt64::is_zero», heq]
  split <;> rfl

/-- **`UInt64::eq` on `u64Value a` and `u64Value b`** returns `1` if `a = b` and `0` otherwise. -/
theorem u64Eq_run {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (k : Nat) (h : Heap F) :
    Mirrors.«UInt64::eq» (k + 2) h (u64Value a) (u64Value b) =
      some (.field (if a = b then 1 else 0), h) := by
  have heq : (Value.tuple [
      .field (((a % 256 : Nat) : F) - ((b % 256 : Nat) : F)),
      .field (((a / 256 % 256 : Nat) : F) - ((b / 256 % 256 : Nat) : F)),
      .field (((a / 65536 % 256 : Nat) : F) - ((b / 65536 % 256 : Nat) : F)),
      .field (((a / 16777216 % 256 : Nat) : F) - ((b / 16777216 % 256 : Nat) : F)),
      .field (((a / 4294967296 % 256 : Nat) : F) - ((b / 4294967296 % 256 : Nat) : F)),
      .field (((a / 1099511627776 % 256 : Nat) : F) - ((b / 1099511627776 % 256 : Nat) : F)),
      .field (((a / 281474976710656 % 256 : Nat) : F) - ((b / 281474976710656 % 256 : Nat) : F)),
      .field (((a / 72057594037927936 % 256 : Nat) : F) - ((b / 72057594037927936 % 256 : Nat) : F))] :
        SourceValue F) =
      Value.tuple [.field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0] ↔
      a = b := by
    simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, sub_eq_zero, and_true]
    rw [← u64Value_inj ha hb]
    simp [u64Value]
  simp only [Mirrors.«UInt64::eq», u64Value, Mirrors.«UInt8::to_field», evalBinOp, bind, Option.bind, heq]
  split <;> rfl

/-- **`UInt64::to_field` on `u64Value n` for `n < 2^56`** returns `.field (n : F)`. -/
theorem u64ToField_run {n : Nat} (hn : n < 72057594037927936) (k : Nat) (h : Heap F) :
    Mirrors.«UInt64::to_field» (k + 2) h (u64Value n) = some (.field (n : F), h) := by
  have hb7 : n / 72057594037927936 % 256 = 0 := by rw [Nat.div_eq_of_lt hn]
  have hsum : n % 256 + 256 * (n / 256 % 256) + 65536 * (n / 65536 % 256) +
      16777216 * (n / 16777216 % 256) + 4294967296 * (n / 4294967296 % 256) +
      1099511627776 * (n / 1099511627776 % 256) + 281474976710656 * (n / 281474976710656 % 256) = n := by
    have h8 := eq_bytes8 (lt_trans hn (by decide))
    unfold bytes8 at h8
    rw [hb7] at h8
    calc _ = n % 256 + 256 * (n / 256 % 256 + 256 * (n / 65536 % 256 + 256 * (n / 16777216 % 256 +
              256 * (n / 4294967296 % 256 + 256 * (n / 1099511627776 % 256 +
              256 * (n / 281474976710656 % 256 + 256 * 0)))))) := by ring
      _ = n := h8.symm
  have hcast := congrArg (Nat.cast (R := F)) hsum
  push_cast at hcast
  simp [Mirrors.«UInt64::to_field», u64Value, hb7, Mirrors.«UInt8::to_field»,
    Builtin.apply, evalAssertEq, Value.pointerFree, evalBinOp, bind, Option.bind]
  exact hcast

/-- **`UInt64::to_field` on `u64Value n` for `2^56 ≤ n < 2^64`** rejects (`none`). -/
theorem u64ToField_none {n : Nat} (hlo : 72057594037927936 ≤ n) (hhi : n < 18446744073709551616)
    (k : Nat) (h : Heap F) :
    Mirrors.«UInt64::to_field» k h (u64Value n) = none := by
  rcases k with _ | _ | k
  · rfl
  · simp [Mirrors.«UInt64::to_field», u64Value, Mirrors.«UInt8::to_field»]
  · have hb7 : ((n / 72057594037927936 % 256 : Nat) : F) ≠ 0 := by
      intro heq
      have hq_lt : n / 72057594037927936 < 256 := Nat.div_lt_of_lt_mul hhi
      have hq_pos : 0 < n / 72057594037927936 := Nat.div_pos hlo (by decide)
      have := IxVM_A.natCast_inj (a := n / 72057594037927936 % 256) (b := 0)
        (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide) (by simpa using heq)
      rw [Nat.mod_eq_of_lt hq_lt] at this
      exact Nat.ne_of_gt hq_pos this
    simp [Mirrors.«UInt64::to_field», u64Value, Mirrors.«UInt8::to_field», Builtin.apply,
      evalAssertEq, Value.pointerFree, hb7]

theorem natCast_eq_iff {a b : Nat} (ha : a < 256) (hb : b < 256) :
    ((a : F) = (b : F)) ↔ a = b :=
  ⟨IxVM_A.natCast_inj (lt_trans ha (by decide)) (lt_trans hb (by decide)),
    fun e => congrArg Nat.cast e⟩

theorem natCast_eq_zero_iff {a : Nat} (ha : a < 256) :
    ((a : F) = 0) ↔ a = 0 := by
  rw [← Nat.cast_zero]
  exact natCast_eq_iff ha (by decide)

theorem natCast_eq_one_iff {a : Nat} (ha : a < 256) :
    ((a : F) = 1) ↔ a = 1 := by
  rw [← Nat.cast_one]
  exact natCast_eq_iff ha (by decide)

theorem natCast_eq_ofNat_iff {a n : Nat} [n.AtLeastTwo] (ha : a < 256) (hn : n < 256) :
    ((a : F) = (OfNat.ofNat n : F)) ↔ a = n := by
  rw [← Nat.cast_ofNat (n := n)]
  exact natCast_eq_iff ha hn

theorem natCast_eq_255_iff {a : Nat} (ha : a < 256) :
    ((a : F) = 255) ↔ a = 255 :=
  natCast_eq_ofNat_iff (n := 255) ha (by decide)

theorem fromField_sub_one {b : Nat} (hb : b < 256) (hne : b ≠ 0) (h : Heap F) :
    mapCall IxVM_A.source.tables "UInt8::from_field" [.field ((b : F) - 1)] h =
      some (.field ((b - 1 : Nat) : F), h) := by
  rcases b with _ | b
  · exact (hne rfl).elim
  · have hsub : ((b + 1 : Nat) : F) - 1 = (b : F) := by push_cast; ring
    rw [hsub]
    exact fromField_one (by omega) h

theorem fromField_add_one {b : Nat} (hb : b < 256) (hne : b ≠ 255) (h : Heap F) :
    mapCall IxVM_A.source.tables "UInt8::from_field" [.field ((b : F) + 1)] h =
      some (.field ((b + 1 : Nat) : F), h) := by
  have hadd : (b : F) + 1 = ((b + 1 : Nat) : F) := by push_cast; ring
  rw [hadd]
  exact fromField_one (by omega) h

/-- **`UInt64::saturating_pred` on `u64Value n`** returns `u64Value (n - 1)`. -/
theorem u64SaturatingPred_run {n : Nat} (hn : n < 18446744073709551616) (k : Nat) (h : Heap F) :
    Mirrors.«UInt64::saturating_pred» (k + 2) h (u64Value n) =
      some (u64Value (n - 1), h) := by
  have h0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  have h1 : n / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : n / 65536 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h3 : n / 16777216 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h4 : n / 4294967296 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h5 : n / 1099511627776 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h6 : n / 281474976710656 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h7 : n / 72057594037927936 % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [eq_bytes8 hn]
  generalize n % 256 = b0 at h0
  generalize n / 256 % 256 = b1 at h1
  generalize n / 65536 % 256 = b2 at h2
  generalize n / 16777216 % 256 = b3 at h3
  generalize n / 4294967296 % 256 = b4 at h4
  generalize n / 1099511627776 % 256 = b5 at h5
  generalize n / 281474976710656 % 256 = b6 at h6
  generalize n / 72057594037927936 % 256 = b7 at h7
  clear hn
  rw [u64Value_bytes8 h0 h1 h2 h3 h4 h5 h6 h7]
  unfold Mirrors.«UInt64::saturating_pred»
  simp only [Mirrors.«UInt8::to_field», bind, Option.bind, evalBinOp, Value.field.injEq,
    natCast_eq_zero_iff h0, natCast_eq_zero_iff h1, natCast_eq_zero_iff h2, natCast_eq_zero_iff h3,
    natCast_eq_zero_iff h4, natCast_eq_zero_iff h5, natCast_eq_zero_iff h6, natCast_eq_zero_iff h7]
  have h255 : (255 : F) = ((255 : Nat) : F) := by norm_num
  have h255lt : (255 : Nat) < 256 := by decide
  have h0lt : (0 : Nat) < 256 := by decide
  by_cases c0 : b0 = 0
  · subst c0
    simp only [↓reduceIte]
    by_cases c1 : b1 = 0
    · subst c1
      simp only [↓reduceIte]
      by_cases c2 : b2 = 0
      · subst c2
        simp only [↓reduceIte]
        by_cases c3 : b3 = 0
        · subst c3
          simp only [↓reduceIte]
          by_cases c4 : b4 = 0
          · subst c4
            simp only [↓reduceIte]
            by_cases c5 : b5 = 0
            · subst c5
              simp only [↓reduceIte]
              by_cases c6 : b6 = 0
              · subst c6
                simp only [↓reduceIte]
                by_cases c7 : b7 = 0
                · subst c7
                  simp only [↓reduceIte]
                  rw [show bytes8 0 0 0 0 0 0 0 0 - 1 = bytes8 0 0 0 0 0 0 0 0 from rfl,
                    u64Value_bytes8 h0lt h0lt h0lt h0lt h0lt h0lt h0lt h0lt, Nat.cast_zero]
                · simp only [c7, ↓reduceIte, fromField_sub_one h7 c7, h255]
                  have heq : bytes8 0 0 0 0 0 0 0 b7 - 1 = bytes8 255 255 255 255 255 255 255 (b7 - 1) := by
                    unfold bytes8
                    rw [zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                          (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                            (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right c7)))))),
                      zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                          (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                            (add_mul_ne_zero_of_right c7))))),
                      zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                          (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right c7)))),
                      zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                          (add_mul_ne_zero_of_right c7))),
                      zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right c7)),
                      zero_add_mul_sub_one (add_mul_ne_zero_of_right c7),
                      zero_add_mul_sub_one c7]
                  rw [heq, u64Value_bytes8 h255lt h255lt h255lt h255lt h255lt h255lt h255lt (by omega)]
              · simp only [c6, ↓reduceIte, fromField_sub_one h6 c6, h255]
                have heq : bytes8 0 0 0 0 0 0 b6 b7 - 1 = bytes8 255 255 255 255 255 255 (b6 - 1) b7 := by
                  unfold bytes8
                  rw [zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                        (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                          (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c6)))))),
                    zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                        (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                          (add_mul_ne_zero_of_left c6))))),
                    zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                        (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c6)))),
                    zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                        (add_mul_ne_zero_of_left c6))),
                    zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c6)),
                    zero_add_mul_sub_one (add_mul_ne_zero_of_left c6),
                    add_mul_sub_one_of_ne c6]
                rw [heq, u64Value_bytes8 h255lt h255lt h255lt h255lt h255lt h255lt (by omega) h7]
            · simp only [c5, ↓reduceIte, fromField_sub_one h5 c5, h255]
              have heq : bytes8 0 0 0 0 0 b5 b6 b7 - 1 = bytes8 255 255 255 255 255 (b5 - 1) b6 b7 := by
                unfold bytes8
                rw [zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                      (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c5))))),
                  zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                      (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c5)))),
                  zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                      (add_mul_ne_zero_of_left c5))),
                  zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c5)),
                  zero_add_mul_sub_one (add_mul_ne_zero_of_left c5),
                  add_mul_sub_one_of_ne c5]
              rw [heq, u64Value_bytes8 h255lt h255lt h255lt h255lt h255lt (by omega) h6 h7]
          · simp only [c4, ↓reduceIte, fromField_sub_one h4 c4, h255]
            have heq : bytes8 0 0 0 0 b4 b5 b6 b7 - 1 = bytes8 255 255 255 255 (b4 - 1) b5 b6 b7 := by
              unfold bytes8
              rw [zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                    (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c4)))),
                zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                    (add_mul_ne_zero_of_left c4))),
                zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c4)),
                zero_add_mul_sub_one (add_mul_ne_zero_of_left c4),
                add_mul_sub_one_of_ne c4]
            rw [heq, u64Value_bytes8 h255lt h255lt h255lt h255lt (by omega) h5 h6 h7]
        · simp only [c3, ↓reduceIte, fromField_sub_one h3 c3, h255]
          have heq : bytes8 0 0 0 b3 b4 b5 b6 b7 - 1 = bytes8 255 255 255 (b3 - 1) b4 b5 b6 b7 := by
            unfold bytes8
            rw [zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_right
                  (add_mul_ne_zero_of_left c3))),
              zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c3)),
              zero_add_mul_sub_one (add_mul_ne_zero_of_left c3),
              add_mul_sub_one_of_ne c3]
          rw [heq, u64Value_bytes8 h255lt h255lt h255lt (by omega) h4 h5 h6 h7]
      · simp only [c2, ↓reduceIte, fromField_sub_one h2 c2, h255]
        have heq : bytes8 0 0 b2 b3 b4 b5 b6 b7 - 1 = bytes8 255 255 (b2 - 1) b3 b4 b5 b6 b7 := by
          unfold bytes8
          rw [zero_add_mul_sub_one (add_mul_ne_zero_of_right (add_mul_ne_zero_of_left c2)),
            zero_add_mul_sub_one (add_mul_ne_zero_of_left c2),
            add_mul_sub_one_of_ne c2]
        rw [heq, u64Value_bytes8 h255lt h255lt (by omega) h3 h4 h5 h6 h7]
    · simp only [c1, ↓reduceIte, fromField_sub_one h1 c1, h255]
      have heq : bytes8 0 b1 b2 b3 b4 b5 b6 b7 - 1 = bytes8 255 (b1 - 1) b2 b3 b4 b5 b6 b7 := by
        unfold bytes8
        rw [zero_add_mul_sub_one (add_mul_ne_zero_of_left c1), add_mul_sub_one_of_ne c1]
      rw [heq, u64Value_bytes8 h255lt (by omega) h2 h3 h4 h5 h6 h7]
  · simp only [c0, ↓reduceIte, fromField_sub_one h0 c0]
    have heq : bytes8 b0 b1 b2 b3 b4 b5 b6 b7 - 1 = bytes8 (b0 - 1) b1 b2 b3 b4 b5 b6 b7 := by
      unfold bytes8; exact add_mul_sub_one_of_ne c0
    rw [heq, u64Value_bytes8 (by omega) h1 h2 h3 h4 h5 h6 h7]

/-- **`UInt64::wrapping_succ` on `u64Value n`** returns `u64Value ((n + 1) % 2^64)`. -/
theorem u64WrappingSucc_run {n : Nat} (hn : n < 18446744073709551616) (k : Nat) (h : Heap F) :
    Mirrors.«UInt64::wrapping_succ» (k + 2) h (u64Value n) =
      some (u64Value ((n + 1) % 18446744073709551616), h) := by
  have h0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  have h1 : n / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : n / 65536 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h3 : n / 16777216 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h4 : n / 4294967296 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h5 : n / 1099511627776 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h6 : n / 281474976710656 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h7 : n / 72057594037927936 % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [eq_bytes8 hn]
  generalize n % 256 = b0 at h0
  generalize n / 256 % 256 = b1 at h1
  generalize n / 65536 % 256 = b2 at h2
  generalize n / 16777216 % 256 = b3 at h3
  generalize n / 4294967296 % 256 = b4 at h4
  generalize n / 1099511627776 % 256 = b5 at h5
  generalize n / 281474976710656 % 256 = b6 at h6
  generalize n / 72057594037927936 % 256 = b7 at h7
  clear hn
  conv_lhs => rw [u64Value_bytes8 h0 h1 h2 h3 h4 h5 h6 h7]
  unfold Mirrors.«UInt64::wrapping_succ»
  simp only [Mirrors.«UInt8::to_field», bind, Option.bind, evalBinOp, Value.field.injEq,
    natCast_eq_255_iff h0, natCast_eq_255_iff h1, natCast_eq_255_iff h2, natCast_eq_255_iff h3,
    natCast_eq_255_iff h4, natCast_eq_255_iff h5, natCast_eq_255_iff h6, natCast_eq_255_iff h7]
  have h0lt : (0 : Nat) < 256 := by decide
  by_cases c0 : b0 = 255
  · subst c0
    simp only [↓reduceIte]
    by_cases c1 : b1 = 255
    · subst c1
      simp only [↓reduceIte]
      by_cases c2 : b2 = 255
      · subst c2
        simp only [↓reduceIte]
        by_cases c3 : b3 = 255
        · subst c3
          simp only [↓reduceIte]
          by_cases c4 : b4 = 255
          · subst c4
            simp only [↓reduceIte]
            by_cases c5 : b5 = 255
            · subst c5
              simp only [↓reduceIte]
              by_cases c6 : b6 = 255
              · subst c6
                simp only [↓reduceIte]
                by_cases c7 : b7 = 255
                · subst c7
                  simp only [↓reduceIte]
                  rw [show (bytes8 255 255 255 255 255 255 255 255 + 1) % 18446744073709551616 =
                      bytes8 0 0 0 0 0 0 0 0 from rfl,
                    u64Value_bytes8 h0lt h0lt h0lt h0lt h0lt h0lt h0lt h0lt, Nat.cast_zero]
                · simp only [c7, ↓reduceIte, fromField_add_one h7 c7]
                  have heq : bytes8 255 255 255 255 255 255 255 b7 + 1 =
                      bytes8 0 0 0 0 0 0 0 (b7 + 1) := by
                    unfold bytes8
                    rw [full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one,
                      full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one,
                      full_add_mul_add_one]
                  rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt h0lt h0lt h0lt h0lt h0lt h0lt (by omega)),
                    u64Value_bytes8 h0lt h0lt h0lt h0lt h0lt h0lt h0lt (by omega), Nat.cast_zero]
              · simp only [c6, ↓reduceIte, fromField_add_one h6 c6]
                have heq : bytes8 255 255 255 255 255 255 b6 b7 + 1 =
                    bytes8 0 0 0 0 0 0 (b6 + 1) b7 := by
                  unfold bytes8
                  rw [full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one,
                    full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one, add_mul_add_one]
                rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt h0lt h0lt h0lt h0lt h0lt (by omega) h7),
                  u64Value_bytes8 h0lt h0lt h0lt h0lt h0lt h0lt (by omega) h7, Nat.cast_zero]
            · simp only [c5, ↓reduceIte, fromField_add_one h5 c5]
              have heq : bytes8 255 255 255 255 255 b5 b6 b7 + 1 =
                  bytes8 0 0 0 0 0 (b5 + 1) b6 b7 := by
                unfold bytes8
                rw [full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one,
                  full_add_mul_add_one, full_add_mul_add_one, add_mul_add_one]
              rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt h0lt h0lt h0lt h0lt (by omega) h6 h7),
                u64Value_bytes8 h0lt h0lt h0lt h0lt h0lt (by omega) h6 h7, Nat.cast_zero]
          · simp only [c4, ↓reduceIte, fromField_add_one h4 c4]
            have heq : bytes8 255 255 255 255 b4 b5 b6 b7 + 1 =
                bytes8 0 0 0 0 (b4 + 1) b5 b6 b7 := by
              unfold bytes8
              rw [full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one,
                full_add_mul_add_one, add_mul_add_one]
            rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt h0lt h0lt h0lt (by omega) h5 h6 h7),
              u64Value_bytes8 h0lt h0lt h0lt h0lt (by omega) h5 h6 h7, Nat.cast_zero]
        · simp only [c3, ↓reduceIte, fromField_add_one h3 c3]
          have heq : bytes8 255 255 255 b3 b4 b5 b6 b7 + 1 =
              bytes8 0 0 0 (b3 + 1) b4 b5 b6 b7 := by
            unfold bytes8
            rw [full_add_mul_add_one, full_add_mul_add_one, full_add_mul_add_one, add_mul_add_one]
          rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt h0lt h0lt (by omega) h4 h5 h6 h7),
            u64Value_bytes8 h0lt h0lt h0lt (by omega) h4 h5 h6 h7, Nat.cast_zero]
      · simp only [c2, ↓reduceIte, fromField_add_one h2 c2]
        have heq : bytes8 255 255 b2 b3 b4 b5 b6 b7 + 1 =
            bytes8 0 0 (b2 + 1) b3 b4 b5 b6 b7 := by
          unfold bytes8
          rw [full_add_mul_add_one, full_add_mul_add_one, add_mul_add_one]
        rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt h0lt (by omega) h3 h4 h5 h6 h7),
          u64Value_bytes8 h0lt h0lt (by omega) h3 h4 h5 h6 h7, Nat.cast_zero]
    · simp only [c1, ↓reduceIte, fromField_add_one h1 c1]
      have heq : bytes8 255 b1 b2 b3 b4 b5 b6 b7 + 1 =
          bytes8 0 (b1 + 1) b2 b3 b4 b5 b6 b7 := by
        unfold bytes8
        rw [full_add_mul_add_one, add_mul_add_one]
      rw [heq, Nat.mod_eq_of_lt (bytes8_lt h0lt (by omega) h2 h3 h4 h5 h6 h7),
        u64Value_bytes8 h0lt (by omega) h2 h3 h4 h5 h6 h7, Nat.cast_zero]
  · simp only [c0, ↓reduceIte, fromField_add_one h0 c0]
    have heq : bytes8 b0 b1 b2 b3 b4 b5 b6 b7 + 1 =
        bytes8 (b0 + 1) b1 b2 b3 b4 b5 b6 b7 := by
      unfold bytes8; exact add_mul_add_one
    rw [heq, Nat.mod_eq_of_lt (bytes8_lt (by omega) h1 h2 h3 h4 h5 h6 h7),
      u64Value_bytes8 (by omega) h1 h2 h3 h4 h5 h6 h7]

/-! ## `IxonDeserialize` leaf primitives -/

/-- **`IxonDeserialize::read_byte` on a non-empty byte stream** returns the head
byte and advances the stream pointer. -/
theorem readByte_run {b : UInt8} {rest : List UInt8} {stream : SourceValue F} {h : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (b :: rest) stream) :
    ∃ restPtr, Aiur.Library.Bytes.RepByteStream byteStreamEnum h rest restPtr ∧
      ∀ k, Mirrors.«IxonDeserialize::read_byte» (k + 1) h stream =
        some (.tuple [.field (b.toNat : F), restPtr], h) := by
  cases rep with
  | @cons _ _ addr headVal tailPtr cell headRep tailRep =>
    simp only [Aiur.Library.RepU8] at headRep
    subst headRep
    refine ⟨tailPtr, tailRep, fun k => ?_⟩
    simp [Mirrors.«IxonDeserialize::read_byte», loadValue_cell cell, node_ctor]

/-- **`IxonDeserialize::read_byte` on an empty byte stream** fails (`none`). -/
theorem readByte_nil {stream : SourceValue F} {h : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h [] stream) (k : Nat) :
    Mirrors.«IxonDeserialize::read_byte» k h stream = none := by
  cases k with
  | zero => rfl
  | succ k =>
    cases rep with
    | nil cell =>
      simp [Mirrors.«IxonDeserialize::read_byte», loadValue_cell cell]

/-- **`IxonDeserialize::assert_wire_bool`** accepts bytes `< 2` and rejects
bytes `≥ 2`. -/
theorem assertWireBool_run {b : Nat} (hb : b < 256) (k : Nat) (h : Heap F) :
    Mirrors.«IxonDeserialize::assert_wire_bool» (k + 3) h (.field (b : F)) =
      if b < 2 then some (.tuple [], h) else none := by
  have hlt := lessThan_run (a := b) (b := 2) hb (by norm_num) k h
  simp only [Nat.cast_ofNat] at hlt
  by_cases hb2 : b < 2
  · simp [Mirrors.«IxonDeserialize::assert_wire_bool», hlt, hb2, Builtin.apply, evalAssertEq,
      Value.pointerFree]
  · simp [Mirrors.«IxonDeserialize::assert_wire_bool», hlt, hb2, Builtin.apply, evalAssertEq,
      Value.pointerFree]

theorem natCast_ne_of_ne {a b : Nat} (ha : a < 256) (hb : b < 256) (hne : a ≠ b) :
    (a : F) ≠ (b : F) :=
  fun e => hne (IxVM_A.natCast_inj (by omega) (by omega) e)

/-- **`IxonDeserialize::get_quot_kind`** on a byte `b < 256`. -/
theorem getQuotKind_run {b : Nat} (hb : b < 256) (k : Nat) (h : Heap F) :
    Mirrors.«IxonDeserialize::get_quot_kind» (k + 2) h (.field (b : F)) =
      match b with
      | 0 => some (.construct "Ixon::QuotKind" "Typ" [], h)
      | 1 => some (.construct "Ixon::QuotKind" "Ctor" [], h)
      | 2 => some (.construct "Ixon::QuotKind" "Lift" [], h)
      | 3 => some (.construct "Ixon::QuotKind" "Ind" [], h)
      | _ => none := by
  simp only [Mirrors.«IxonDeserialize::get_quot_kind», Mirrors.«UInt8::to_field»,
    bind, Option.bind, Value.field.injEq,
    natCast_eq_zero_iff hb, natCast_eq_one_iff hb,
    natCast_eq_ofNat_iff (n := 2) hb (by omega),
    natCast_eq_ofNat_iff (n := 3) hb (by omega)]
  rcases b with _ | _ | _ | _ | b <;> simp

/-- The `DefKind` constructor of a kind and safety nibble `b` (`b / 4`). -/
def defKindName (b : Nat) : String :=
  match b / 4 with | 0 => "Definition" | 1 => "Opaque" | _ => "Theorem"

/-- The `DefinitionSafety` constructor of a kind and safety nibble `b` (`b % 4`). -/
def defSafetyName (b : Nat) : String :=
  match b % 4 with | 0 => "Unsafe" | 1 => "Safe" | _ => "Partial"

/-- **`IxonDeserialize::unpack_def_kind_safety`** on one of the nine bytes of a
definition without assertions (`b < 11`, `b % 4 < 3`): its kind, its safety and
the assertion code 0. -/
theorem unpackDefKindSafety_run {b : Nat} (hb : b < 11) (hb3 : b % 4 < 3) (k : Nat) (h : Heap F) :
    Mirrors.«IxonDeserialize::unpack_def_kind_safety» (k + 2) h (.field (b : F)) =
      some (.tuple [.construct "Ixon::DefKind" (defKindName b) [],
        .construct "Ixon::DefinitionSafety" (defSafetyName b) [], .field 0], h) := by
  have hb256 : b < 256 := by omega
  simp only [Mirrors.«IxonDeserialize::unpack_def_kind_safety», Mirrors.«UInt8::to_field»,
    bind, Option.bind, Value.field.injEq,
    natCast_eq_zero_iff hb256, natCast_eq_one_iff hb256,
    natCast_eq_ofNat_iff (n := 2) hb256 (by omega),
    natCast_eq_ofNat_iff (n := 4) hb256 (by omega),
    natCast_eq_ofNat_iff (n := 5) hb256 (by omega),
    natCast_eq_ofNat_iff (n := 6) hb256 (by omega),
    natCast_eq_ofNat_iff (n := 8) hb256 (by omega),
    natCast_eq_ofNat_iff (n := 9) hb256 (by omega),
    natCast_eq_ofNat_iff (n := 10) hb256 (by omega)]
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b
  all_goals first | omega | simp [defKindName, defSafetyName]

/-- **Pure heap-allocating specification of `IxonDeserialize::build_succ_chain`.** -/
def buildSuccChainSpec (base : SourceValue F) : Nat → Heap F → SourceValue F × Heap F
  | 0, h => (base, h)
  | count + 1, h =>
    let (inner, h') := buildSuccChainSpec base count h
    (.construct "Ixon::Univ" "Succ" [.ptr inner.type h'.length], h' ++ [inner])

/-- **`IxonDeserialize::build_succ_chain` on `u64Value count`** computes
`buildSuccChainSpec base count h`. -/
theorem buildSuccChain_run (base : SourceValue F) {count : Nat}
    (hcount : count < 18446744073709551616) (k : Nat) (h : Heap F) :
    Mirrors.«IxonDeserialize::build_succ_chain» (k + count + 2) h base (u64Value count) =
      some (buildSuccChainSpec base count h) := by
  induction count generalizing k h with
  | zero =>
    simp [Mirrors.«IxonDeserialize::build_succ_chain», u64IsZero_run hcount (k + 0) h, buildSuccChainSpec]
  | succ count ih =>
    have hiz := u64IsZero_run hcount (k + count + 1) h
    have hsp := u64SaturatingPred_run hcount (k + count) h
    have hrec := ih (by omega) k h
    have h10 : (0 : F) ≠ 1 := by decide
    rw [show k + (count + 1) + 2 = (k + count + 2) + 1 by omega]
    unfold Mirrors.«IxonDeserialize::build_succ_chain»
    simp only [hiz, bind, Option.bind, Value.field.injEq, h10, ite_false, ite_true,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, hsp, Nat.add_sub_cancel, hrec,
      instanceName_plain_some, buildSuccChainSpec]

/-! ## `EvalFn` refinement theorems -/

/-- **Every terminating derivation of `IxonDeserialize::read_byte` on a valid
byte stream** requires the stream to be non-empty (`bytes = b :: rest`),
returns `(.tuple [.field (b.toNat : F), restPtr], h)`, and leaves the heap
unchanged. -/
theorem readByte_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::read_byte" [stream] h r h') :
    h' = h ∧ ∃ (b : UInt8) (rest : List UInt8) (restPtr : SourceValue F),
      bytes = b :: rest ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h rest restPtr ∧
      r = .tuple [.field (b.toNat : F), restPtr] := by
  obtain ⟨k0, hk0⟩ := Mirrors.«IxonDeserialize::read_byte».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  cases bytes with
  | nil =>
    rw [readByte_nil rep (k0 + 1)] at run
    cases run
  | cons b rest =>
    obtain ⟨restPtr, tailRep, hread⟩ := readByte_run rep
    rw [hread k0] at run
    simp only [Option.some.injEq, Prod.mk.injEq] at run
    rcases run with ⟨rfl, rfl⟩
    exact ⟨rfl, b, rest, restPtr, rfl, tailRep, rfl⟩

/-- **Every terminating derivation of `IxonDeserialize::assert_wire_bool` on a
byte `< 256`** witnesses `b < 2`, returns `(.tuple [], h)`, and leaves the
heap unchanged. -/
theorem assertWireBool_refines {b : Nat} (hb : b < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "IxonDeserialize::assert_wire_bool" [.field (b : F)] h r h') :
    b < 2 ∧ r = .tuple [] ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«IxonDeserialize::assert_wire_bool».of_eval ev
  have run := hk0 (k0 + 3) (by omega)
  rw [assertWireBool_run hb k0 h] at run
  by_cases hlt : b < 2
  · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at run
    exact ⟨hlt, run.1.symm, run.2.symm⟩
  · simp [hlt] at run

/-- **Every terminating derivation of `IxonDeserialize::get_quot_kind` on a
byte `< 256`** witnesses `b < 4`, returns the matching `Ixon::QuotKind`
constructor, and leaves the heap unchanged. -/
theorem getQuotKind_refines {b : Nat} (hb : b < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "IxonDeserialize::get_quot_kind" [.field (b : F)] h r h') :
    b < 4 ∧ h' = h ∧
      r = .construct "Ixon::QuotKind"
        (match b with | 0 => "Typ" | 1 => "Ctor" | 2 => "Lift" | _ => "Ind") [] := by
  obtain ⟨k0, hk0⟩ := Mirrors.«IxonDeserialize::get_quot_kind».of_eval ev
  have run := hk0 (k0 + 2) (by omega)
  rw [getQuotKind_run hb k0 h] at run
  rcases b with _ | _ | _ | _ | b <;> simp at run
  all_goals {
    rcases run with ⟨rfl, rfl⟩
    exact ⟨by omega, rfl, rfl⟩
  }

/-- **Every terminating derivation of `IxonDeserialize::unpack_def_kind_safety`
on one of the nine bytes without assertions** returns that byte's kind, its
safety and the assertion code 0, and leaves the heap unchanged. -/
theorem unpackDefKindSafety_refines {b : Nat} (hb : b < 11) (hb3 : b % 4 < 3)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "IxonDeserialize::unpack_def_kind_safety" [.field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.construct "Ixon::DefKind" (defKindName b) [],
      .construct "Ixon::DefinitionSafety" (defSafetyName b) [], .field 0] := by
  obtain ⟨k0, hk0⟩ := Mirrors.«IxonDeserialize::unpack_def_kind_safety».of_eval ev
  have run := hk0 (k0 + 2) (by omega)
  rw [unpackDefKindSafety_run hb hb3 k0 h, Option.some.injEq, Prod.mk.injEq] at run
  exact ⟨run.2.symm, run.1.symm⟩


/-- **Every terminating derivation of `IxonDeserialize::build_succ_chain` on
`u64Value count`** computes `buildSuccChainSpec base count h`. -/
theorem buildSuccChain_refines (base : SourceValue F) {count : Nat}
    (hcount : count < 18446744073709551616) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "IxonDeserialize::build_succ_chain" [base, u64Value count] h r h') :
    (r, h') = buildSuccChainSpec base count h := by
  obtain ⟨k0, hk0⟩ := buildSuccChain_complete ev
  have run := hk0 (k0 + count + 2) (by omega)
  rw [buildSuccChain_run base hcount k0 h] at run
  exact Option.some.inj run.symm

/-! ## `UInt32::less_than_fields` completeness -/

/-- The static map `UInt8::range_pair`. -/
def rangePairMap : Aiur.MapDecl := IxVM_A.coreTables.maps[2]'(by decide)

theorem find_rangePairMap :
    IxVM_A.coreTables.findMap? "UInt8::range_pair" = some rangePairMap := by
  decide +kernel

/-- **Any successful `UInt8::range_pair` map call** returns `.tuple []`, leaves
the heap unchanged, and witnesses that both inputs are bytes `< 256`. -/
theorem rangePair_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A.source.tables "UInt8::range_pair" [v1, v2] h = some (w, h')) :
    w = .tuple [] ∧ h' = h ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A.source.tables "UInt8::range_pair" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::range_pair" = some map at found
    rw [find_rangePairMap, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rangePairMap =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairUnitsTable.rows := by
      simp only [Aiur.Program.mapRows, show rangePairMap.input = "UInt8::pair_inputs" from rfl,
        show rangePairMap.output = "UInt8::pair_units" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairUnits]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rangePairMap at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairUnitsTable, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl, a, b, ha, hb, rfl, rfl⟩

theorem u8FromFields_eval_inv {x_a x_b r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_fields" [x_a, x_b] h r h') :
    r = .tuple [x_a, x_b] ∧ h' = h ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ x_a = .field (a : F) ∧ x_b = .field (b : F) := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt8::from_fields».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  simp only [Mirrors.«UInt8::from_fields», bind, Option.bind] at run
  cases hm : mapCall IxVM_A.source.tables "UInt8::range_pair" [x_a, x_b] h with
  | none => simp [hm] at run
  | some wh =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at run
    rcases wh with ⟨w, h1⟩
    obtain ⟨_, rfl, a, b, ha, hb, rfl, rfl⟩ := rangePair_mapCall_inv hm
    exact ⟨run.1.symm, run.2.symm, a, b, ha, hb, rfl, rfl⟩

theorem u32FromFields_eval_inv {raw r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::from_fields" [raw] h r h') :
    h' = h ∧ ∃ b0 b1 b2 b3 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      r = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] := by
  have body := ev.function_inv IxVM_A.UInt32.from_fields.lookup
    (by simp [IxVM_A.UInt32.from_fields, ControlLower.hasControl])
  simp only [IxVM_A.UInt32.from_fields] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨_, d15, _⟩ := d13.index_inv
  obtain ⟨_, rfl⟩ := d15.var_inv
  obtain ⟨v16, vs17, m18, rfl, d19, args20⟩ := args14.cons_inv
  obtain ⟨_, d21, _⟩ := d19.index_inv
  obtain ⟨_, rfl⟩ := d21.var_inv
  obtain ⟨rfl, rfl⟩ := args20.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := u8FromFields_eval_inv callee9
  obtain ⟨ys22, hp23, hl24, ml25⟩ := matchPattern_tuple_inv mt4
  rcases ys22 with _ | ⟨y26, _ | ⟨y27, _ | ⟨_, _⟩⟩⟩ <;> simp at hl24
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp23
  rcases hp23 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml25
  subst ml25
  obtain ⟨v28, m29, bs30, d31, mt32, d33⟩ := d5.letValue_inv
  obtain ⟨vs34, m35, args36, callee37⟩ := d31.call_inv
  obtain ⟨v38, vs39, m40, rfl, d41, args42⟩ := args36.cons_inv
  obtain ⟨_, d43, _⟩ := d41.index_inv
  obtain ⟨_, rfl⟩ := d43.var_inv
  obtain ⟨v44, vs45, m46, rfl, d47, args48⟩ := args42.cons_inv
  obtain ⟨_, d49, _⟩ := d47.index_inv
  obtain ⟨_, rfl⟩ := d49.var_inv
  obtain ⟨rfl, rfl⟩ := args48.nil_inv
  rw [instanceName_plain_some] at callee37
  obtain ⟨rfl, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := u8FromFields_eval_inv callee37
  obtain ⟨ys50, hp51, hl52, ml53⟩ := matchPattern_tuple_inv mt32
  rcases ys50 with _ | ⟨y54, _ | ⟨y55, _ | ⟨_, _⟩⟩⟩ <;> simp at hl52
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp51
  rcases hp51 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml53
  subst ml53
  obtain ⟨vs56, args57, rfl⟩ := d33.array_inv
  obtain ⟨v58, vs59, m60, rfl, d61, args62⟩ := args57.cons_inv
  obtain ⟨l63, rfl⟩ := d61.var_inv; simp at l63; subst l63
  obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
  obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
  obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
  obtain ⟨l75, rfl⟩ := d73.var_inv; simp at l75; subst l75
  obtain ⟨v76, vs77, m78, rfl, d79, args80⟩ := args74.cons_inv
  obtain ⟨l81, rfl⟩ := d79.var_inv; simp at l81; subst l81
  obtain ⟨rfl, rfl⟩ := args80.nil_inv
  exact ⟨rfl, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl⟩

theorem u32Compact_eval_inv {b0 b1 b2 b3 : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::compact"
      [.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]] h r h') :
    r = .field ((Aiur.Library.U32.pack b0 b1 b2 b3 : Nat) : F) ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt32::compact».of_eval ev
  have run := hk0 (k0 + 2) (by omega)
  simp [Mirrors.«UInt32::compact», Mirrors.«UInt8::to_field», projectValue, evalBinOp] at run
  rcases run with ⟨rfl, rfl⟩
  refine ⟨?_, rfl⟩
  congr 1
  unfold Aiur.Library.U32.pack
  push_cast
  ring

theorem zmod_val_natCast_of_lt {n : Nat} (hn : n < 4294967296) :
    ((n : F)).val = n := by
  have hm : n < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  exact ZMod.val_natCast_of_lt hm

/-- **Every derivation of `UInt32::less_than_fields` is a run of its
specification mirror**, using `Aiur.Library.U32.compare_fields_sound`. -/
theorem u32LessThanFields_complete : Mirrors.«UInt32::less_than_fields».Complete := by
  intro x_a x_b h h' r ev
  have body := ev.function_inv IxVM_A.UInt32.less_than_fields.lookup
    (by simp [IxVM_A.UInt32.less_than_fields, ControlLower.hasControl])
  simp only [IxVM_A.UInt32.less_than_fields] at body
  obtain ⟨v_raw, m0, bs0, d_hint, mt0, d1⟩ := body.letValue_inv
  obtain ⟨_, _, d_key, _, _⟩ := d_hint.hint_inv
  obtain ⟨_, args_key, _⟩ := d_key.tuple_inv
  obtain ⟨_, _, _, _, d_ka, args_key1⟩ := args_key.cons_inv
  obtain ⟨_, rfl⟩ := d_ka.var_inv
  obtain ⟨_, _, _, _, d_kb, args_key2⟩ := args_key1.cons_inv
  obtain ⟨_, rfl⟩ := d_kb.var_inv
  obtain ⟨_, rfl⟩ := args_key2.nil_inv
  rw [matchPattern_bind] at mt0
  simp only [Except.ok.injEq, Option.some.injEq] at mt0
  subst mt0
  obtain ⟨v_left, m1, bs1, d_left, mt1, d2⟩ := d1.letValue_inv
  obtain ⟨_, _, args_l, call_l⟩ := d_left.call_inv
  obtain ⟨_, _, _, rfl, d_arg_l, nil_l⟩ := args_l.cons_inv
  obtain ⟨_, d_var_l, _⟩ := d_arg_l.project_inv
  obtain ⟨_, rfl⟩ := d_var_l.var_inv
  obtain ⟨rfl, rfl⟩ := nil_l.nil_inv
  rw [instanceName_plain_some] at call_l
  obtain ⟨rfl, a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl⟩ := u32FromFields_eval_inv call_l
  rw [matchPattern_bind] at mt1
  simp only [Except.ok.injEq, Option.some.injEq] at mt1
  subst mt1
  obtain ⟨v_diff, m2, bs2, d_diff, mt2, d3⟩ := d2.letValue_inv
  obtain ⟨_, _, args_d, call_d⟩ := d_diff.call_inv
  obtain ⟨_, _, _, rfl, d_arg_d, nil_d⟩ := args_d.cons_inv
  obtain ⟨_, d_var_d, _⟩ := d_arg_d.project_inv
  obtain ⟨_, rfl⟩ := d_var_d.var_inv
  obtain ⟨rfl, rfl⟩ := nil_d.nil_inv
  rw [instanceName_plain_some] at call_d
  obtain ⟨rfl, d0, d1_b, d2_b, d3_b, hd0, hd1, hd2, hd3, rfl⟩ := u32FromFields_eval_inv call_d
  rw [matchPattern_bind] at mt2
  simp only [Except.ok.injEq, Option.some.injEq] at mt2
  subst mt2
  obtain ⟨v_right, m3, bs3, d_right, mt3, d4⟩ := d3.letValue_inv
  obtain ⟨_, _, args_r, call_r⟩ := d_right.call_inv
  obtain ⟨_, _, _, rfl, d_arg_r, nil_r⟩ := args_r.cons_inv
  obtain ⟨_, d_var_r, _⟩ := d_arg_r.project_inv
  obtain ⟨_, rfl⟩ := d_var_r.var_inv
  obtain ⟨rfl, rfl⟩ := nil_r.nil_inv
  rw [instanceName_plain_some] at call_r
  obtain ⟨rfl, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl⟩ := u32FromFields_eval_inv call_r
  rw [matchPattern_bind] at mt3
  simp only [Except.ok.injEq, Option.some.injEq] at mt3
  subst mt3
  obtain ⟨_, m4, bs4, d_eq_l, mt4, d5⟩ := d4.letValue_inv
  obtain ⟨vs_eq_l, args_eq_l, app_eq_l⟩ := d_eq_l.builtin_inv
  obtain ⟨v_el1, _, _, rfl, d_el1, args_el1⟩ := args_eq_l.cons_inv
  obtain ⟨l_el1, rfl⟩ := d_el1.var_inv; simp at l_el1; subst l_el1
  obtain ⟨v_el2, _, _, rfl, d_el2, nil_el⟩ := args_el1.cons_inv
  obtain ⟨_, _, args_cl, call_cl⟩ := d_el2.call_inv
  obtain ⟨_, _, _, rfl, d_var_cl, nil_cl⟩ := args_cl.cons_inv
  obtain ⟨l_cl, rfl⟩ := d_var_cl.var_inv; simp at l_cl; subst l_cl
  obtain ⟨rfl, rfl⟩ := nil_cl.nil_inv
  rw [instanceName_plain_some] at call_cl
  obtain ⟨rfl, rfl⟩ := u32Compact_eval_inv call_cl
  obtain ⟨rfl, rfl⟩ := nil_el.nil_inv
  simp only [Builtin.apply, evalAssertEq, Value.pointerFree, Bool.and_self,
    ↓reduceIte] at app_eq_l
  split_ifs at app_eq_l with h_pf_a h_xa
  subst h_xa
  rw [matchPattern_wildcard] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  obtain ⟨_, m5, bs5, d_eq_r, mt5, d6⟩ := d5.letValue_inv
  obtain ⟨vs_eq_r, args_eq_r, app_eq_r⟩ := d_eq_r.builtin_inv
  obtain ⟨v_er1, _, _, rfl, d_er1, args_er1⟩ := args_eq_r.cons_inv
  obtain ⟨l_er1, rfl⟩ := d_er1.var_inv; simp at l_er1; subst l_er1
  obtain ⟨v_er2, _, _, rfl, d_er2, nil_er⟩ := args_er1.cons_inv
  obtain ⟨_, _, args_cr, call_cr⟩ := d_er2.call_inv
  obtain ⟨_, _, _, rfl, d_var_cr, nil_cr⟩ := args_cr.cons_inv
  obtain ⟨l_cr, rfl⟩ := d_var_cr.var_inv; simp at l_cr; subst l_cr
  obtain ⟨rfl, rfl⟩ := nil_cr.nil_inv
  rw [instanceName_plain_some] at call_cr
  obtain ⟨rfl, rfl⟩ := u32Compact_eval_inv call_cr
  obtain ⟨rfl, rfl⟩ := nil_er.nil_inv
  simp only [Builtin.apply, evalAssertEq, Value.pointerFree, Bool.and_self,
    ↓reduceIte] at app_eq_r
  split_ifs at app_eq_r with h_pf_b h_xb
  subst h_xb
  rw [matchPattern_wildcard] at mt5
  simp only [Except.ok.injEq, Option.some.injEq] at mt5
  subst mt5
  obtain ⟨v_borrow, m6, bs6, d_borrow, mt6, d7⟩ := d6.letValue_inv
  obtain ⟨x_num, y_den, _, d_num, d_den, op_div⟩ := d_borrow.binary_inv
  obtain ⟨x_add, y_sub, _, d_add, d_sub, op_sub⟩ := d_num.binary_inv
  obtain ⟨x_cd, y_add, _, d_cd, d_b, op_add⟩ := d_add.binary_inv
  obtain ⟨_, _, args_cd, call_cd⟩ := d_cd.call_inv
  obtain ⟨_, _, _, rfl, d_var_cd, nil_cd⟩ := args_cd.cons_inv
  obtain ⟨l_cd, rfl⟩ := d_var_cd.var_inv; simp at l_cd; subst l_cd
  obtain ⟨rfl, rfl⟩ := nil_cd.nil_inv
  rw [instanceName_plain_some] at call_cd
  obtain ⟨rfl, rfl⟩ := u32Compact_eval_inv call_cd
  obtain ⟨l_b, rfl⟩ := d_b.var_inv; simp at l_b; subst l_b
  obtain ⟨l_a, rfl⟩ := d_sub.var_inv; simp at l_a; subst l_a
  obtain ⟨rfl, rfl⟩ := d_den.literal_inv
  simp only [evalBinOp, Except.ok.injEq] at op_add
  subst op_add
  simp only [evalBinOp, Except.ok.injEq] at op_sub
  subst op_sub
  have hden_ne : (4294967296 : F) ≠ 0 := by decide
  simp only [evalBinOp, hden_ne, ↓reduceIte, Except.ok.injEq] at op_div
  subst op_div
  rw [matchPattern_bind] at mt6
  simp only [Except.ok.injEq, Option.some.injEq] at mt6
  subst mt6
  obtain ⟨_, m7, bs7, d_eq_b, mt7, d8⟩ := d7.letValue_inv
  obtain ⟨_, args_eq_b, app_eq_b⟩ := d_eq_b.builtin_inv
  obtain ⟨_, _, _, rfl, d_mul_b, args_eb1⟩ := args_eq_b.cons_inv
  obtain ⟨_, _, _, d_b1, d_b2, op_mul_b⟩ := d_mul_b.binary_inv
  obtain ⟨l_b1, rfl⟩ := d_b1.var_inv; simp at l_b1; subst l_b1
  obtain ⟨_, _, _, d_b21, d_b22, op_sub_b⟩ := d_b2.binary_inv
  obtain ⟨l_b21, rfl⟩ := d_b21.var_inv; simp at l_b21; subst l_b21
  obtain ⟨rfl, rfl⟩ := d_b22.literal_inv
  simp only [evalBinOp, Except.ok.injEq] at op_sub_b
  subst op_sub_b
  simp only [evalBinOp, Except.ok.injEq] at op_mul_b
  subst op_mul_b
  obtain ⟨_, _, _, rfl, d_zero_b, nil_eb⟩ := args_eb1.cons_inv
  obtain ⟨rfl, rfl⟩ := d_zero_b.literal_inv
  obtain ⟨rfl, rfl⟩ := nil_eb.nil_inv
  simp only [Builtin.apply, evalAssertEq, Value.pointerFree, Value.field.injEq] at app_eq_b
  split_ifs at app_eq_b with _ h_valid
  rw [matchPattern_wildcard] at mt7
  simp only [Except.ok.injEq, Option.some.injEq] at mt7
  subst mt7
  obtain ⟨l_ret, rfl⟩ := d8.var_inv; simp at l_ret; subst l_ret
  have ha_lt := Aiur.Library.U32.pack_lt ha0 ha1 ha2 ha3
  have hb_lt := Aiur.Library.U32.pack_lt hb0 hb1 hb2 hb3
  have hd_lt := Aiur.Library.U32.pack_lt hd0 hd1 hd2 hd3
  have hbase_cast : ((Aiur.Library.U32.base : Nat) : F) = (4294967296 : F) := by
    unfold Aiur.Library.U32.base; norm_num
  have hvalid' :
      let borrow := (((Aiur.Library.U32.pack d0 d1_b d2_b d3_b : Nat) : F) +
        ((Aiur.Library.U32.pack b0 b1 b2 b3 : Nat) : F) -
        ((Aiur.Library.U32.pack a0 a1 a2 a3 : Nat) : F)) / (Aiur.Library.U32.base : F)
      borrow * (borrow - 1) = 0 := by
    rw [hbase_cast]; exact h_valid
  have hcmp := Aiur.Library.U32.compare_fields_sound
    Aiur.Library.U32.Goldilocks.compatible
    ((Aiur.Library.U32.pack a0 a1 a2 a3 : Nat) : F)
    ((Aiur.Library.U32.pack b0 b1 b2 b3 : Nat) : F)
    ha_lt hb_lt hd_lt rfl rfl hvalid'
  rw [hbase_cast] at hcmp
  have ha_val : ((Aiur.Library.U32.pack a0 a1 a2 a3 : Nat) : F).val =
      Aiur.Library.U32.pack a0 a1 a2 a3 :=
    zmod_val_natCast_of_lt (by unfold Aiur.Library.U32.base at ha_lt; omega)
  have hb_val : ((Aiur.Library.U32.pack b0 b1 b2 b3 : Nat) : F).val =
      Aiur.Library.U32.pack b0 b1 b2 b3 :=
    zmod_val_natCast_of_lt (by unfold Aiur.Library.U32.base at hb_lt; omega)
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Mirrors.«UInt32::less_than_fields», ha_val, hb_val]
  have ha_lt' : Aiur.Library.U32.pack a0 a1 a2 a3 < 4294967296 := ha_lt
  have hb_lt' : Aiur.Library.U32.pack b0 b1 b2 b3 < 4294967296 := hb_lt
  simp [ha_lt', hb_lt', hcmp]

/-! ## `IxonDeserialize::get_address`, `get_address_list`, and projection deserializers -/

/-- **Every derivation of `IxonDeserialize::get_address_list` is a run of its
mirror**, by strong induction on `u64BytesMeasure x_count`. -/
theorem getAddressList_complete : Mirrors.«IxonDeserialize::get_address_list».Complete := by
  suffices H : ∀ m, ∀ {x_stream x_count : SourceValue F} {h h' : Heap F} {r : SourceValue F},
      u64BytesMeasure x_count = m →
      EvalFn W "IxonDeserialize::get_address_list" [x_stream, x_count] h r h' →
      ∃ k0, ∀ k ≥ k0, Mirrors.«IxonDeserialize::get_address_list» k h x_stream x_count = some (r, h') by
    intro x_stream x_count h h' r ev
    exact H _ rfl ev
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x_stream x_count h h' r hm ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_address_list.lookup
    (by simp [IxVM_A.IxonDeserialize.get_address_list, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_address_list] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv
  simp at l15
  subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨k16, hk17⟩ := Mirrors.«UInt64::is_zero».of_eval callee9
  rw [matchPattern_bind] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
  obtain ⟨l25, rfl⟩ := d22.var_inv
  simp at l25
  subst l25
  rcases selectArm_literal_inv sel23 with ⟨hc26, rfl, rfl⟩ | ⟨hc26, sel27⟩
  · obtain ⟨vs28, args29, rfl⟩ := d24.tuple_inv
    obtain ⟨v30, vs31, m32, rfl, d33, args34⟩ := args29.cons_inv
    obtain ⟨v35, m36, d37, rfl, rfl⟩ := d33.store_inv
    obtain ⟨vs38, args39, rfl⟩ := d37.construct_inv
    obtain ⟨rfl, rfl⟩ := args39.nil_inv
    obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args34.cons_inv
    obtain ⟨l45, rfl⟩ := d43.var_inv
    simp at l45
    subst l45
    obtain ⟨rfl, rfl⟩ := args44.nil_inv
    refine ⟨k16 + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp (config := { decide := true, maxSteps := 10000000 })
      [Mirrors.«IxonDeserialize::get_address_list», hk17 k' (by omega), hc26]
  · rcases selectArm_literal_inv sel27 with ⟨hc28, rfl, rfl⟩ | ⟨hc28, sel29⟩
    · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
      obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv
      simp at l45
      subst l45
      obtain ⟨rfl, rfl⟩ := args44.nil_inv
      rw [instanceName_plain_some] at callee39
      obtain ⟨k46, hk47⟩ := Mirrors.«IxonDeserialize::get_address».of_eval callee39
      obtain ⟨ys48, hp49, hl50, ml51⟩ := matchPattern_tuple_inv mt34
      rcases ys48 with _ | ⟨y52, _ | ⟨y53, _ | ⟨_, _⟩⟩⟩ <;> simp at hl50
      simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at ml51
      subst ml51
      obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
      obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
      obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
      obtain ⟨l69, rfl⟩ := d67.var_inv
      simp at l69
      subst l69
      obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
      obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
      obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
      obtain ⟨l84, rfl⟩ := d82.var_inv
      simp at l84
      subst l84
      obtain ⟨rfl, rfl⟩ := args83.nil_inv
      rw [instanceName_plain_some] at callee78
      obtain ⟨k85, hk86⟩ := Mirrors.«UInt64::saturating_pred».of_eval callee78
      obtain ⟨rfl, rfl⟩ := args74.nil_inv
      rw [instanceName_plain_some] at callee63
      have hdec : u64BytesMeasure v70 < m := hm ▸ u64BytesMeasure_dec (hc28 ▸ callee9) callee78
      obtain ⟨k87, hk88⟩ := ih (u64BytesMeasure v70) hdec rfl callee63
      obtain ⟨ys89, hp90, hl91, ml92⟩ := matchPattern_tuple_inv mt58
      rcases ys89 with _ | ⟨y93, _ | ⟨y94, _ | ⟨_, _⟩⟩⟩ <;> simp at hl91
      simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at ml92
      subst ml92
      obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
      obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
      obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
      obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
      obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
      obtain ⟨l112, rfl⟩ := d110.var_inv
      simp at l112
      subst l112
      obtain ⟨v113, vs114, m115, rfl, d116, args117⟩ := args111.cons_inv
      obtain ⟨l118, rfl⟩ := d116.var_inv
      simp at l118
      subst l118
      obtain ⟨rfl, rfl⟩ := args117.nil_inv
      obtain ⟨v119, vs120, m121, rfl, d122, args123⟩ := args101.cons_inv
      obtain ⟨l124, rfl⟩ := d122.var_inv
      simp at l124
      subst l124
      obtain ⟨rfl, rfl⟩ := args123.nil_inv
      refine ⟨k16 + k46 + k85 + k87 + 1, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp (config := { decide := true, maxSteps := 10000000 })
        [Mirrors.«IxonDeserialize::get_address_list», hk17 k' (by omega), hc26, hc28,
          hk47 k' (by omega), hp49, hk86 k' (by omega), hk88 k' (by omega), hp90]
    · simp [SourceSemantics.selectArm] at sel29

/-- **`readStreamBytes n` on a byte stream of length `≥ n`** returns the first
`n` bytes as field values and a stream pointer to `bytes.drop n`. -/
theorem readStreamBytes_run :
    ∀ (n : Nat) {bytes : List UInt8} {stream : SourceValue F} {h : Heap F},
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream →
      n ≤ bytes.length →
      ∃ restPtr, Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop n) restPtr ∧
        readStreamBytes n h stream =
          some ((bytes.take n).map (fun b => (.field (b.toNat : F) : SourceValue F)), restPtr)
  | 0, _, stream, _, rep, _ => ⟨stream, rep, rfl⟩
  | n + 1, _, _, h, rep, hlen => by
    cases rep with
    | nil _ => simp at hlen
    | @cons b rest addr headVal tailPtr cell headRep tailRep =>
      simp only [Aiur.Library.RepU8] at headRep
      subst headRep
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      obtain ⟨restPtr, dropRep, hread⟩ := readStreamBytes_run n tailRep hlen
      refine ⟨restPtr, dropRep, ?_⟩
      simp [readStreamBytes_succ, loadValue_cell cell, node_ctor, hread]

/-- **`readStreamBytes n` on a byte stream of length `< n`** returns `none`. -/
theorem readStreamBytes_short :
    ∀ (n : Nat) {bytes : List UInt8} {stream : SourceValue F} {h : Heap F},
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream →
      bytes.length < n →
      readStreamBytes n h stream = none
  | 0, _, _, _, _, hlt => by omega
  | n + 1, _, _, h, rep, hlt => by
    cases rep with
    | nil cell =>
      simp [readStreamBytes_succ, loadValue_cell cell, node_ctor]
    | @cons b rest addr headVal tailPtr cell headRep tailRep =>
      simp only [Aiur.Library.RepU8] at headRep
      subst headRep
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
      have hread := readStreamBytes_short n tailRep hlt
      simp [readStreamBytes_succ, loadValue_cell cell, node_ctor, hread]

/-- Canonical `Aiur.Ty` of a 64-byte `Bytes::Address` cell (`[UInt8::U8; 64]`). -/
abbrev addressTy : Aiur.Ty := IxVM.Refinement.addrTy64

/-- Extract the 64-byte `IxVM.Refinement.Address64` (`Vector UInt8 64`) prefix
from a byte list of length `≥ 64`. -/
def takeAddress (bytes : List UInt8) (hlen : 64 ≤ bytes.length) : IxVM.Refinement.Address64 :=
  ⟨(bytes.take 64).toArray, by simp [Nat.min_eq_left hlen]⟩

/-- **`IxonDeserialize::get_bytes16` on a byte stream of length `≥ 16`** returns
the first 16 bytes as a 16-tuple of field values and advances the stream by 16
bytes without allocating. -/
theorem getBytes16_run {bytes : List UInt8} {stream : SourceValue F} {h : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (hlen : 16 ≤ bytes.length) :
    ∃ restPtr,
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop 16) restPtr ∧
      ∀ k, Mirrors.«IxonDeserialize::get_bytes16» (k + 1) h stream =
        some (.tuple [.tuple ((bytes.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F))),
          restPtr], h) := by
  obtain ⟨restPtr, dropRep, hread⟩ := readStreamBytes_run 16 rep hlen
  exact ⟨restPtr, dropRep, fun k => by rw [Mirrors.«IxonDeserialize::get_bytes16», hread]; rfl⟩

/-- **`IxonDeserialize::get_bytes16` on a byte stream of length `< 16`** fails (`none`). -/
theorem getBytes16_short {bytes : List UInt8} {stream : SourceValue F} {h : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (hlt : bytes.length < 16) (k : Nat) :
    Mirrors.«IxonDeserialize::get_bytes16» k h stream = none := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Mirrors.«IxonDeserialize::get_bytes16», readStreamBytes_short 16 rep hlt]
    rfl

/-- **Every terminating derivation of `IxonDeserialize::get_bytes16`** requires
`16 ≤ bytes.length`, leaves the heap unchanged, and returns the 16-byte tuple
and stream pointer to `bytes.drop 16`. -/
theorem getBytes16_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_bytes16" [stream] h r h') :
    h' = h ∧
    ∃ (_hlen : 16 ≤ bytes.length) (restPtr : SourceValue F),
      r = .tuple [.tuple ((bytes.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F))),
        restPtr] ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop 16) restPtr := by
  obtain ⟨k0, hk0⟩ := Mirrors.«IxonDeserialize::get_bytes16».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  by_cases hlen : 16 ≤ bytes.length
  · obtain ⟨restPtr, dropRep, hrun⟩ := getBytes16_run rep hlen
    rw [hrun k0] at run
    simp only [Option.some.injEq, Prod.mk.injEq] at run
    rcases run with ⟨rfl, rfl⟩
    exact ⟨rfl, hlen, restPtr, rfl, dropRep⟩
  · rw [getBytes16_short rep (by omega) (k0 + 1)] at run
    cases run

private theorem evalIdx16_step {locals : Environment F Nat} {var : String}
    {xs : List UInt8} (h16 : 16 ≤ xs.length) (j : Nat) (hj : j < 16)
    (hl : locals.find? (·.1 == var) =
      some (var, .tuple ((xs.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F)))))
    {r : SourceValue F} {h h' : Heap F}
    (d : EvalExpr W [] locals (.index (.var var) j) h r h') :
    r = .field ((xs[j]'(by omega)).toNat : F) ∧ h' = h := by
  obtain ⟨inp, dv, hpr⟩ := d.index_inv
  obtain ⟨l, hh⟩ := dv.var_inv
  have hin : inp = .tuple ((xs.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F))) :=
    ((Prod.mk.inj (Option.some.inj (hl.symm.trans l))).2).symm
  subst hin
  have hlen : j < ((xs.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F))).length := by
    simp [Nat.min_eq_left h16, hj]
  simp only [projectValue, List.getElem?_eq_getElem hlen, List.getElem_map, List.getElem_take] at hpr
  exact ⟨(Except.ok.inj hpr).symm, hh⟩

private theorem evalIdx16_chunk {locals : Environment F Nat} {var : String}
    {xs : List UInt8} (h16 : 16 ≤ xs.length)
    (hl : locals.find? (·.1 == var) =
      some (var, .tuple ((xs.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F)))))
    {restEs : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    (d : EvalArgs W [] locals
      ((List.range' 0 16).map (fun j => Generic.Expr.index (.var var) j) ++ restEs) h vs h') :
    ∃ vs', vs = ((xs.take 16).map (fun b => (.field (b.toNat : F) : SourceValue F))) ++ vs' ∧
      EvalArgs W [] locals restEs h vs' h' := by
  suffices ∀ (k : Nat) (hk : k ≤ 16) {vs : List (SourceValue F)} {h h' : Heap F},
      EvalArgs W [] locals
        ((List.range' (16 - k) k).map (fun j => Generic.Expr.index (.var var) j) ++ restEs) h vs h' →
      ∃ vs', vs = (((xs.drop (16 - k)).take k).map
          (fun b => (.field (b.toNat : F) : SourceValue F))) ++ vs' ∧
        EvalArgs W [] locals restEs h vs' h' by
    simpa using this 16 (Nat.le_refl 16) d
  intro k
  induction k with
  | zero =>
    intro _ vs h h' d0
    exact ⟨vs, rfl, d0⟩
  | succ k ih =>
    intro hk vs h h' ds
    have hstep : 16 - (k + 1) + 1 = 16 - k := by omega
    rw [List.range'_succ, List.map_cons, List.cons_append] at ds
    obtain ⟨v, vs1, m1, rfl, dv, dtail⟩ := ds.cons_inv
    obtain ⟨rfl, rfl⟩ := evalIdx16_step h16 (16 - (k + 1)) (by omega) hl dv
    rw [hstep] at dtail
    obtain ⟨vs', rfl, drest⟩ := ih (by omega) dtail
    refine ⟨vs', ?_, drest⟩
    have hdrop : (xs.drop (16 - (k + 1))).take (k + 1) =
        xs[16 - (k + 1)]'(by omega) :: (xs.drop (16 - k)).take k := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, hstep]
    rw [hdrop, List.map_cons, List.cons_append]

private theorem take64_split4 (bytes : List UInt8) :
    bytes.take 16 ++ (bytes.drop 16).take 16 ++ (bytes.drop 32).take 16 ++
      (bytes.drop 48).take 16 = bytes.take 64 := by
  rw [List.append_assoc, List.append_assoc,
      show bytes.drop 48 = (bytes.drop 32).drop 16 by rw [List.drop_drop],
      ← List.take_add,
      show bytes.drop 32 = (bytes.drop 16).drop 16 by rw [List.drop_drop],
      ← List.take_add, ← List.take_add]

/-- **`IxonDeserialize::get_address` on a byte stream of length `≥ 64`** reads
64 bytes directly, stores them as a 64-byte tuple cell on the heap, and returns
the cell pointer and the stream pointer to `bytes.drop 64`. -/
theorem getAddress_run {bytes : List UInt8} {stream : SourceValue F} {h : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (hlen : 64 ≤ bytes.length) :
    ∃ restPtr,
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop 64) restPtr ∧
      ∀ k, Mirrors.«IxonDeserialize::get_address» (k + 1) h stream =
        some (
          let v : SourceValue F :=
            .tuple ((bytes.take 64).map (fun b => (.field (b.toNat : F) : SourceValue F)))
          (.tuple [.ptr v.type h.length, restPtr], h ++ [v])) := by
  obtain ⟨restPtr, dropRep, hread⟩ := readStreamBytes_run 64 rep hlen
  exact ⟨restPtr, dropRep, fun k => by rw [Mirrors.«IxonDeserialize::get_address», hread]; rfl⟩

/-- **`IxonDeserialize::get_address` on a byte stream of length `< 64`** fails (`none`). -/
theorem getAddress_short {bytes : List UInt8} {stream : SourceValue F} {h : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (hlt : bytes.length < 64) (k : Nat) :
    Mirrors.«IxonDeserialize::get_address» k h stream = none := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Mirrors.«IxonDeserialize::get_address», readStreamBytes_short 64 rep hlt]
    rfl

/-- **Every terminating derivation of `IxonDeserialize::get_address` on a
valid byte stream** requires `64 ≤ bytes.length`, extends the heap with a
64-byte `RepAddress64Ref` cell for `takeAddress bytes`, and returns a stream pointer
to `bytes.drop 64`. -/
theorem getAddress_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_address" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (hlen : 64 ≤ bytes.length) (addrPtr restPtr : SourceValue F),
      r = .tuple [addrPtr, restPtr] ∧
      IxVM.Refinement.RepAddress64Ref addressTy h' (takeAddress bytes hlen) addrPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop 64) restPtr := by
  obtain ⟨k0, hk0⟩ := Mirrors.«IxonDeserialize::get_address».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  by_cases hlen : 64 ≤ bytes.length
  · obtain ⟨restPtr, dropRep, hrun⟩ := getAddress_run rep hlen
    rw [hrun k0] at run
    simp only [Option.some.injEq, Prod.mk.injEq] at run
    rcases run with ⟨rfl, rfl⟩
    have hcell_eq :
        (Value.tuple ((bytes.take 64).map (fun b => (.field (b.toNat : F) : SourceValue F))) :
          SourceValue F) =
        Value.tuple (IxVM.Refinement.addrCell64 (takeAddress bytes hlen)) := by
      simp only [IxVM.Refinement.addrCell64, takeAddress, Vector.toList_mk, List.toList_toArray]
    rw [hcell_eq]
    have ext : Heap.Extends h (h ++ [.tuple (IxVM.Refinement.addrCell64 (takeAddress bytes hlen))]) :=
      Heap.Extends.snoc h _
    have htype : (Value.tuple (IxVM.Refinement.addrCell64 (takeAddress bytes hlen)) : SourceValue F).type =
        addressTy := IxVM.Refinement.addrCell64_type (takeAddress bytes hlen)
    have hrepAddr : IxVM.Refinement.RepAddress64Ref addressTy
        (h ++ [.tuple (IxVM.Refinement.addrCell64 (takeAddress bytes hlen))])
        (takeAddress bytes hlen)
        (.ptr (Value.tuple (IxVM.Refinement.addrCell64 (takeAddress bytes hlen))).type h.length) := by
      refine ⟨h.length, .tuple (IxVM.Refinement.addrCell64 (takeAddress bytes hlen)),
        congrArg (Value.ptr · h.length) htype, by simp, rfl⟩
    exact ⟨ext, hlen, _, restPtr, rfl, hrepAddr,
      Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext dropRep⟩
  · rw [getAddress_short rep (by omega) (k0 + 1)] at run
    cases run

/-- **Every terminating derivation of `IxonDeserialize::get_definition_proj` on
a valid byte stream** reads a TagN0 index `t` followed by a 64-byte block
address and returns `Ixon::DefinitionProj::Mk(u64Value t.value.toNat, addrPtr)`
with the remaining stream. -/
theorem getDefinitionProj_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_definition_proj" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n : Nat) (hlen : 64 ≤ (bytes.drop n).length) (addrPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      IxVM.Refinement.RepAddress64Ref addressTy h' (takeAddress (bytes.drop n) hlen) addrPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' ((bytes.drop n).drop 64) restPtr ∧
      r = .tuple [.construct "Ixon::DefinitionProj" "Mk" [u64Value t.value.toNat, addrPtr], restPtr] := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_definition_proj.lookup
    (by simp [IxVM_A.IxonDeserialize.get_definition_proj, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_definition_proj] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n, restPtr1, hok, hflag, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain ⟨ys18, hp19, hl20, ml21⟩ := matchPattern_tuple_inv mt4
  rcases ys18 with _ | ⟨y22, _ | ⟨y23, _ | ⟨_, _⟩⟩⟩ <;> simp at hl20
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp19
  rcases hp19 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml21
  subst ml21
  obtain ⟨v24, m25, bs26, d27, mt28, d29⟩ := d5.letValue_inv
  obtain ⟨vs30, m31, args32, callee33⟩ := d27.call_inv
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee33
  obtain ⟨ext, hlen, addrPtr, restPtr2, rfl, addrRep, dropRep⟩ := getAddress_refines hrep1 callee33
  obtain ⟨ys42, hp43, hl44, ml45⟩ := matchPattern_tuple_inv mt28
  rcases ys42 with _ | ⟨y46, _ | ⟨y47, _ | ⟨_, _⟩⟩⟩ <;> simp at hl44
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp43
  rcases hp43 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml45
  subst ml45
  obtain ⟨vs48, args49, rfl⟩ := d29.tuple_inv
  obtain ⟨v50, vs51, m52, rfl, d53, args54⟩ := args49.cons_inv
  obtain ⟨vs55, args56, rfl⟩ := d53.construct_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args56.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv; simp at l62; subst l62
  obtain ⟨v63, vs64, m65, rfl, d66, args67⟩ := args61.cons_inv
  obtain ⟨l68, rfl⟩ := d66.var_inv; simp at l68; subst l68
  obtain ⟨rfl, rfl⟩ := args67.nil_inv
  obtain ⟨v69, vs70, m71, rfl, d72, args73⟩ := args54.cons_inv
  obtain ⟨l74, rfl⟩ := d72.var_inv; simp at l74; subst l74
  obtain ⟨rfl, rfl⟩ := args73.nil_inv
  exact ⟨ext, t, n, hlen, addrPtr, restPtr2, hok, hflag, addrRep, dropRep, rfl⟩

/-- **Every terminating derivation of `IxonDeserialize::get_inductive_proj` on
a valid byte stream** reads a TagN0 index `t` followed by a 64-byte block
address and returns `Ixon::InductiveProj::Mk(u64Value t.value.toNat, addrPtr)`
with the remaining stream. -/
theorem getInductiveProj_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_inductive_proj" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n : Nat) (hlen : 64 ≤ (bytes.drop n).length) (addrPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      IxVM.Refinement.RepAddress64Ref addressTy h' (takeAddress (bytes.drop n) hlen) addrPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' ((bytes.drop n).drop 64) restPtr ∧
      r = .tuple [.construct "Ixon::InductiveProj" "Mk" [u64Value t.value.toNat, addrPtr], restPtr] := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_inductive_proj.lookup
    (by simp [IxVM_A.IxonDeserialize.get_inductive_proj, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_inductive_proj] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n, restPtr1, hok, hflag, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain ⟨ys18, hp19, hl20, ml21⟩ := matchPattern_tuple_inv mt4
  rcases ys18 with _ | ⟨y22, _ | ⟨y23, _ | ⟨_, _⟩⟩⟩ <;> simp at hl20
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp19
  rcases hp19 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml21
  subst ml21
  obtain ⟨v24, m25, bs26, d27, mt28, d29⟩ := d5.letValue_inv
  obtain ⟨vs30, m31, args32, callee33⟩ := d27.call_inv
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee33
  obtain ⟨ext, hlen, addrPtr, restPtr2, rfl, addrRep, dropRep⟩ := getAddress_refines hrep1 callee33
  obtain ⟨ys42, hp43, hl44, ml45⟩ := matchPattern_tuple_inv mt28
  rcases ys42 with _ | ⟨y46, _ | ⟨y47, _ | ⟨_, _⟩⟩⟩ <;> simp at hl44
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp43
  rcases hp43 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml45
  subst ml45
  obtain ⟨vs48, args49, rfl⟩ := d29.tuple_inv
  obtain ⟨v50, vs51, m52, rfl, d53, args54⟩ := args49.cons_inv
  obtain ⟨vs55, args56, rfl⟩ := d53.construct_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args56.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv; simp at l62; subst l62
  obtain ⟨v63, vs64, m65, rfl, d66, args67⟩ := args61.cons_inv
  obtain ⟨l68, rfl⟩ := d66.var_inv; simp at l68; subst l68
  obtain ⟨rfl, rfl⟩ := args67.nil_inv
  obtain ⟨v69, vs70, m71, rfl, d72, args73⟩ := args54.cons_inv
  obtain ⟨l74, rfl⟩ := d72.var_inv; simp at l74; subst l74
  obtain ⟨rfl, rfl⟩ := args73.nil_inv
  exact ⟨ext, t, n, hlen, addrPtr, restPtr2, hok, hflag, addrRep, dropRep, rfl⟩

/-- **Every terminating derivation of `IxonDeserialize::get_recursor_proj` on
a valid byte stream** reads a TagN0 index `t` followed by a 64-byte block
address and returns `Ixon::RecursorProj::Mk(u64Value t.value.toNat, addrPtr)`
with the remaining stream. -/
theorem getRecursorProj_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_recursor_proj" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n : Nat) (hlen : 64 ≤ (bytes.drop n).length) (addrPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      IxVM.Refinement.RepAddress64Ref addressTy h' (takeAddress (bytes.drop n) hlen) addrPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' ((bytes.drop n).drop 64) restPtr ∧
      r = .tuple [.construct "Ixon::RecursorProj" "Mk" [u64Value t.value.toNat, addrPtr], restPtr] := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_recursor_proj.lookup
    (by simp [IxVM_A.IxonDeserialize.get_recursor_proj, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_recursor_proj] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n, restPtr1, hok, hflag, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain ⟨ys18, hp19, hl20, ml21⟩ := matchPattern_tuple_inv mt4
  rcases ys18 with _ | ⟨y22, _ | ⟨y23, _ | ⟨_, _⟩⟩⟩ <;> simp at hl20
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp19
  rcases hp19 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml21
  subst ml21
  obtain ⟨v24, m25, bs26, d27, mt28, d29⟩ := d5.letValue_inv
  obtain ⟨vs30, m31, args32, callee33⟩ := d27.call_inv
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee33
  obtain ⟨ext, hlen, addrPtr, restPtr2, rfl, addrRep, dropRep⟩ := getAddress_refines hrep1 callee33
  obtain ⟨ys42, hp43, hl44, ml45⟩ := matchPattern_tuple_inv mt28
  rcases ys42 with _ | ⟨y46, _ | ⟨y47, _ | ⟨_, _⟩⟩⟩ <;> simp at hl44
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp43
  rcases hp43 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml45
  subst ml45
  obtain ⟨vs48, args49, rfl⟩ := d29.tuple_inv
  obtain ⟨v50, vs51, m52, rfl, d53, args54⟩ := args49.cons_inv
  obtain ⟨vs55, args56, rfl⟩ := d53.construct_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args56.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv; simp at l62; subst l62
  obtain ⟨v63, vs64, m65, rfl, d66, args67⟩ := args61.cons_inv
  obtain ⟨l68, rfl⟩ := d66.var_inv; simp at l68; subst l68
  obtain ⟨rfl, rfl⟩ := args67.nil_inv
  obtain ⟨v69, vs70, m71, rfl, d72, args73⟩ := args54.cons_inv
  obtain ⟨l74, rfl⟩ := d72.var_inv; simp at l74; subst l74
  obtain ⟨rfl, rfl⟩ := args73.nil_inv
  exact ⟨ext, t, n, hlen, addrPtr, restPtr2, hok, hflag, addrRep, dropRep, rfl⟩

/-- **Every terminating derivation of `IxonDeserialize::get_constructor_proj` on
a valid byte stream** reads two TagN0 indices `t1`, `t2` followed by a 64-byte
block address and returns
`Ixon::ConstructorProj::Mk(u64Value t1.value.toNat, u64Value t2.value.toNat, addrPtr)`
with the remaining stream. -/
theorem getConstructorProj_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_constructor_proj" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t1 t2 : Ixon.TagN) (n1 n2 : Nat) (hlen : 64 ≤ ((bytes.drop n1).drop n2).length) (addrPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t1 { idx := n1, bytes := ⟨bytes.toArray⟩ } ∧
      t1.flag = 0 ∧
      Ixon.getTagN 0 (start (bytes.drop n1)) =
        .ok t2 { idx := n2, bytes := ⟨(bytes.drop n1).toArray⟩ } ∧
      t2.flag = 0 ∧
      IxVM.Refinement.RepAddress64Ref addressTy h' (takeAddress ((bytes.drop n1).drop n2) hlen) addrPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (((bytes.drop n1).drop n2).drop 64) restPtr ∧
      r = .tuple [
        .construct "Ixon::ConstructorProj" "Mk"
          [u64Value t1.value.toNat, u64Value t2.value.toNat, addrPtr],
        restPtr] := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_constructor_proj.lookup
    (by simp [IxVM_A.IxonDeserialize.get_constructor_proj, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_constructor_proj] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t1, n1, restPtr1, hok1, hflag1, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain ⟨ys18, hp19, hl20, ml21⟩ := matchPattern_tuple_inv mt4
  rcases ys18 with _ | ⟨y22, _ | ⟨y23, _ | ⟨_, _⟩⟩⟩ <;> simp at hl20
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp19
  rcases hp19 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml21
  subst ml21
  obtain ⟨v24, m25, bs26, d27, mt28, d29⟩ := d5.letValue_inv
  obtain ⟨vs30, m31, args32, callee33⟩ := d27.call_inv
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee33
  obtain ⟨rfl, t2, n2, restPtr2, hok2, hflag2, hrep2, rfl⟩ := getTagN0_refines hrep1 callee33
  obtain ⟨ys42, hp43, hl44, ml45⟩ := matchPattern_tuple_inv mt28
  rcases ys42 with _ | ⟨y46, _ | ⟨y47, _ | ⟨_, _⟩⟩⟩ <;> simp at hl44
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp43
  rcases hp43 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml45
  subst ml45
  obtain ⟨v48, m49, bs50, d51, mt52, d53⟩ := d29.letValue_inv
  obtain ⟨vs54, m55, args56, callee57⟩ := d51.call_inv
  obtain ⟨v58, vs59, m60, rfl, d61, args62⟩ := args56.cons_inv
  obtain ⟨l63, rfl⟩ := d61.var_inv; simp at l63; subst l63
  obtain ⟨rfl, rfl⟩ := args62.nil_inv
  rw [instanceName_plain_some] at callee57
  obtain ⟨ext, hlen, addrPtr, restPtr3, rfl, addrRep, dropRep⟩ := getAddress_refines hrep2 callee57
  obtain ⟨ys66, hp67, hl68, ml69⟩ := matchPattern_tuple_inv mt52
  rcases ys66 with _ | ⟨y70, _ | ⟨y71, _ | ⟨_, _⟩⟩⟩ <;> simp at hl68
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp67
  rcases hp67 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml69
  subst ml69
  obtain ⟨vs72, args73, rfl⟩ := d53.tuple_inv
  obtain ⟨v74, vs75, m76, rfl, d77, args78⟩ := args73.cons_inv
  obtain ⟨vs79, args80, rfl⟩ := d77.construct_inv
  obtain ⟨v81, vs82, m83, rfl, d84, args85⟩ := args80.cons_inv
  obtain ⟨l86, rfl⟩ := d84.var_inv; simp at l86; subst l86
  obtain ⟨v87, vs88, m89, rfl, d90, args91⟩ := args85.cons_inv
  obtain ⟨l92, rfl⟩ := d90.var_inv; simp at l92; subst l92
  obtain ⟨v93, vs94, m95, rfl, d96, args97⟩ := args91.cons_inv
  obtain ⟨l98, rfl⟩ := d96.var_inv; simp at l98; subst l98
  obtain ⟨rfl, rfl⟩ := args97.nil_inv
  obtain ⟨v99, vs100, m101, rfl, d102, args103⟩ := args78.cons_inv
  obtain ⟨l104, rfl⟩ := d102.var_inv; simp at l104; subst l104
  obtain ⟨rfl, rfl⟩ := args103.nil_inv
  exact ⟨ext, t1, t2, n1, n2, hlen, addrPtr, restPtr3, hok1, hflag1, hok2, hflag2, addrRep, dropRep, rfl⟩

/-! ## `IxonDeserialize::get_u64_list`, `get_address_list`, and `get_refs` refinements -/

/-- **Every terminating derivation of `UInt64::is_zero` on `u64Value n`**
returns `1` if `n = 0` and `0` otherwise, leaving the heap unchanged. -/
theorem u64IsZero_refines {n : Nat} (hn : n < 18446744073709551616) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::is_zero" [u64Value n] h r h') :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt64::is_zero».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  rw [u64IsZero_run hn k0 h, Option.some.injEq, Prod.mk.injEq] at run
  exact ⟨run.1.symm, run.2.symm⟩

/-- **Every terminating derivation of `UInt64::saturating_pred` on `u64Value n`**
returns `u64Value (n - 1)` and leaves the heap unchanged. -/
theorem u64SaturatingPred_refines {n : Nat} (hn : n < 18446744073709551616) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::saturating_pred" [u64Value n] h r h') :
    r = u64Value (n - 1) ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt64::saturating_pred».of_eval ev
  have run := hk0 (k0 + 2) (by omega)
  rw [u64SaturatingPred_run hn k0 h, Option.some.injEq, Prod.mk.injEq] at run
  exact ⟨run.1.symm, run.2.symm⟩

/-- `u64Value w.toNat` is the canonical `RepU64` representation of `w : UInt64`. -/
theorem repU64_u64Value (h : Heap F) (w : UInt64) :
    Aiur.Library.RepU64 h w (u64Value w.toNat) := by
  simp [Aiur.Library.RepU64, u64Value, List.range_succ]

/-- The prepared enum symbol for `Lists::Node<UInt64::U64>`. -/
abbrev u64ListEnum : String :=
  instanceName [] "Lists::Node" (some [(.array .field 8)])

/-- The prepared enum symbol for `Lists::Node<&Bytes::Address>`. -/
abbrev addressListEnum : String :=
  instanceName [] "Lists::Node" (some [(.ptr (.array .field 64))])

/-- **Every terminating derivation of `IxonDeserialize::get_u64_list` at reader
offset `i`** refines `Ixon.getTagN0Values count` at `i`, allocating a
`RepList u64ListEnum RepU64` of the decoded `UInt64`s and advancing the stream
pointer by the consumed bytes. -/
theorem getU64List_refines_at (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_u64_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (vals : List UInt64) (n : Nat) (listPtr restPtr : SourceValue F),
      Ixon.getTagN0Values count { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok vals { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      vals.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList u64ListEnum Aiur.Library.RepU64 h' vals listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count generalizing i stream r h h' with
  | zero =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_u64_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_u64_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_u64_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨_, rfl, rfl⟩ | ⟨hc26, _⟩
    · obtain ⟨vs28, args29, rfl⟩ := d24.tuple_inv
      obtain ⟨v30, vs31, m32, rfl, d33, args34⟩ := args29.cons_inv
      obtain ⟨v35, m36, d37, rfl, rfl⟩ := d33.store_inv
      obtain ⟨vs38, args39, rfl⟩ := d37.construct_inv
      obtain ⟨rfl, rfl⟩ := args39.nil_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args34.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
      obtain ⟨rfl, rfl⟩ := args44.nil_inv
      rw [value_type_construct]
      have ext := Aiur.Library.List.allocNil_extends u64ListEnum m36
      refine ⟨ext, [], 0, (Aiur.Library.List.allocNil u64ListEnum m36).1, stream,
        by simp [Ixon.getTagN0Values, pure, EStateM.pure], rfl, rfl,
        Aiur.Library.List.allocNil_rep u64ListEnum Aiur.Library.RepU64 m36,
        Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext rep⟩
    · exact (hc26 rfl).elim
  | succ count ih =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_u64_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_u64_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_u64_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨hc26, _, _⟩ | ⟨_, sel27⟩
    · simp at hc26
    · rcases selectArm_literal_inv sel27 with ⟨_, rfl, rfl⟩ | ⟨hc28, _⟩
      · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨rfl, t, n1, restPtr1, hok1, _, hrep1, rfl⟩ := getTagN0_refines_at rep callee39
        obtain ⟨ys48, hp49, hl50, ml51⟩ := matchPattern_tuple_inv mt34
        rcases ys48 with _ | ⟨y52, _ | ⟨y53, _ | ⟨_, _⟩⟩⟩ <;> simp at hl50
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp49
        rcases hp49 with ⟨rfl, rfl⟩
        simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml51
        subst ml51
        obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
        obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
        obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
        obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
        obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
        obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
        obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
        obtain ⟨l84, rfl⟩ := d82.var_inv; simp at l84; subst l84
        obtain ⟨rfl, rfl⟩ := args83.nil_inv
        rw [instanceName_plain_some] at callee78
        obtain ⟨hsp, rfl⟩ := u64SaturatingPred_refines hcount callee78
        simp only [Nat.add_sub_cancel] at hsp; subst hsp
        obtain ⟨rfl, rfl⟩ := args74.nil_inv
        rw [instanceName_plain_some] at callee63
        obtain ⟨ext1, tailVals, n2, tailListPtr, restPtr2, hok2, hlen2, rfl, tailListRep, hrep2⟩ :=
          ih (by omega) hrep1 callee63
        obtain ⟨ys89, hp90, hl91, ml92⟩ := matchPattern_tuple_inv mt58
        rcases ys89 with _ | ⟨y93, _ | ⟨y94, _ | ⟨_, _⟩⟩⟩ <;> simp at hl91
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp90
        rcases hp90 with ⟨rfl, rfl⟩
        simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml92
        subst ml92
        obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
        obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
        obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
        obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
        obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
        obtain ⟨l112, rfl⟩ := d110.var_inv; simp at l112; subst l112
        obtain ⟨v113, vs114, m115, rfl, d116, args117⟩ := args111.cons_inv
        obtain ⟨l118, rfl⟩ := d116.var_inv; simp at l118; subst l118
        obtain ⟨rfl, rfl⟩ := args117.nil_inv
        obtain ⟨v119, vs120, m121, rfl, d122, args123⟩ := args101.cons_inv
        obtain ⟨l124, rfl⟩ := d122.var_inv; simp at l124; subst l124
        obtain ⟨rfl, rfl⟩ := args123.nil_inv
        rw [value_type_construct]
        have ext2 := Aiur.Library.List.allocCons_extends u64ListEnum (u64Value t.value.toNat) tailListPtr m103
        refine ⟨ext1.trans ext2, t.value :: tailVals, n1 + n2,
          (Aiur.Library.List.allocCons u64ListEnum (u64Value t.value.toNat) tailListPtr m103).1, restPtr2,
          ?_, by simp [hlen2], rfl,
          Aiur.Library.List.allocCons_rep u64ListEnum Aiur.Library.repU64_heapMono₂
            (repU64_u64Value m103 t.value) tailListRep,
          by rw [← Nat.add_assoc]; exact Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext2 hrep2⟩
        simp [Ixon.getTagN0Values, bind, EStateM.bind, hok1, hok2, pure, EStateM.pure, Nat.add_assoc]
      · exact (hc28 rfl).elim

/-- **Every terminating derivation of `IxonDeserialize::get_u64_list` from the
start of `bytes`** refines `Ixon.getTagN0Values count (start bytes)`. -/
theorem getU64List_refines (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_u64_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (vals : List UInt64) (n : Nat) (listPtr restPtr : SourceValue F),
      Ixon.getTagN0Values count (start bytes) =
        .ok vals { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      vals.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList u64ListEnum Aiur.Library.RepU64 h' vals listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr := by
  simpa [start] using getU64List_refines_at count hcount (i := 0) (by simpa using rep) ev

/-- **Every terminating derivation of `IxonDeserialize::get_address_list` on a
valid byte stream** requires `64 * count ≤ bytes.length`, allocates a
`RepList addressListEnum (RepAddress64Ref addressTy)` of `count` 64-byte
addresses, and advances the stream by `64 * count` bytes. -/
theorem getAddressList_refines (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_address_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    64 * count ≤ bytes.length ∧
    ∃ (addrs : List IxVM.Refinement.Address64) (listPtr restPtr : SourceValue F),
      addrs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList addressListEnum
        (IxVM.Refinement.RepAddress64Ref addressTy) h' addrs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (64 * count)) restPtr := by
  induction count generalizing bytes stream r h h' with
  | zero =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_address_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_address_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_address_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨_, rfl, rfl⟩ | ⟨hc26, _⟩
    · obtain ⟨vs28, args29, rfl⟩ := d24.tuple_inv
      obtain ⟨v30, vs31, m32, rfl, d33, args34⟩ := args29.cons_inv
      obtain ⟨v35, m36, d37, rfl, rfl⟩ := d33.store_inv
      obtain ⟨vs38, args39, rfl⟩ := d37.construct_inv
      obtain ⟨rfl, rfl⟩ := args39.nil_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args34.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
      obtain ⟨rfl, rfl⟩ := args44.nil_inv
      rw [value_type_construct]
      have ext := Aiur.Library.List.allocNil_extends addressListEnum m36
      refine ⟨ext, by omega, [], (Aiur.Library.List.allocNil addressListEnum m36).1, stream,
        rfl, rfl,
        Aiur.Library.List.allocNil_rep addressListEnum (IxVM.Refinement.RepAddress64Ref addressTy) m36,
        Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext rep⟩
    · exact (hc26 rfl).elim
  | succ count ih =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_address_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_address_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_address_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨hc26, _, _⟩ | ⟨_, sel27⟩
    · simp at hc26
    · rcases selectArm_literal_inv sel27 with ⟨_, rfl, rfl⟩ | ⟨hc28, _⟩
      · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨ext1, hlen1, addrPtr, restPtr1, rfl, addrRep, hrep1⟩ := getAddress_refines rep callee39
        obtain ⟨ys48, hp49, hl50, ml51⟩ := matchPattern_tuple_inv mt34
        rcases ys48 with _ | ⟨y52, _ | ⟨y53, _ | ⟨_, _⟩⟩⟩ <;> simp at hl50
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp49
        rcases hp49 with ⟨rfl, rfl⟩
        simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml51
        subst ml51
        obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
        obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
        obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
        obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
        obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
        obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
        obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
        obtain ⟨l84, rfl⟩ := d82.var_inv; simp at l84; subst l84
        obtain ⟨rfl, rfl⟩ := args83.nil_inv
        rw [instanceName_plain_some] at callee78
        obtain ⟨hsp, rfl⟩ := u64SaturatingPred_refines hcount callee78
        simp only [Nat.add_sub_cancel] at hsp; subst hsp
        obtain ⟨rfl, rfl⟩ := args74.nil_inv
        rw [instanceName_plain_some] at callee63
        obtain ⟨ext2, hlen2, tailAddrs, tailListPtr, restPtr2, hlenAddrs, rfl, tailListRep, hrep2⟩ :=
          ih (by omega) hrep1 callee63
        obtain ⟨ys89, hp90, hl91, ml92⟩ := matchPattern_tuple_inv mt58
        rcases ys89 with _ | ⟨y93, _ | ⟨y94, _ | ⟨_, _⟩⟩⟩ <;> simp at hl91
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp90
        rcases hp90 with ⟨rfl, rfl⟩
        simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml92
        subst ml92
        obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
        obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
        obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
        obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
        obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
        obtain ⟨l112, rfl⟩ := d110.var_inv; simp at l112; subst l112
        obtain ⟨v113, vs114, m115, rfl, d116, args117⟩ := args111.cons_inv
        obtain ⟨l118, rfl⟩ := d116.var_inv; simp at l118; subst l118
        obtain ⟨rfl, rfl⟩ := args117.nil_inv
        obtain ⟨v119, vs120, m121, rfl, d122, args123⟩ := args101.cons_inv
        obtain ⟨l124, rfl⟩ := d122.var_inv; simp at l124; subst l124
        obtain ⟨rfl, rfl⟩ := args123.nil_inv
        rw [value_type_construct]
        have ext3 := Aiur.Library.List.allocCons_extends addressListEnum addrPtr tailListPtr m103
        have addrRep61 := IxVM.Refinement.repAddress64Ref_heapMono₂ addressTy ext2 addrRep
        have hlenTotal : 64 * (count + 1) ≤ bytes.length := by
          simp only [List.length_drop] at hlen2
          omega
        have hdropTotal : (bytes.drop 64).drop (64 * count) = bytes.drop (64 * (count + 1)) := by
          rw [List.drop_drop, show 64 + 64 * count = 64 * (count + 1) by omega]
        rw [hdropTotal] at hrep2
        exact ⟨(ext1.trans ext2).trans ext3, hlenTotal, takeAddress bytes hlen1 :: tailAddrs,
          (Aiur.Library.List.allocCons addressListEnum addrPtr tailListPtr m103).1, restPtr2,
          by simp [hlenAddrs], rfl,
          Aiur.Library.List.allocCons_rep addressListEnum
            (IxVM.Refinement.repAddress64Ref_heapMono₂ addressTy) addrRep61 tailListRep,
          Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext3 hrep2⟩
      · exact (hc28 rfl).elim

/-- **Every terminating derivation of `IxonDeserialize::get_refs` on a valid
byte stream** reads a TagN0 count `t` followed by `t.value.toNat` 64-byte
addresses into a `RepList addressListEnum (RepAddress64Ref addressTy)`. -/
theorem getRefs_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_refs" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n : Nat) (addrs : List IxVM.Refinement.Address64) (listPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      64 * t.value.toNat ≤ (bytes.drop n).length ∧
      addrs.length = t.value.toNat ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList addressListEnum
        (IxVM.Refinement.RepAddress64Ref addressTy) h' addrs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' ((bytes.drop n).drop (64 * t.value.toNat)) restPtr := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_refs.lookup
    (by simp [IxVM_A.IxonDeserialize.get_refs, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_refs] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n, restPtr1, hok, hflag, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain ⟨ys18, hp19, hl20, ml21⟩ := matchPattern_tuple_inv mt4
  rcases ys18 with _ | ⟨y22, _ | ⟨y23, _ | ⟨_, _⟩⟩⟩ <;> simp at hl20
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp19
  rcases hp19 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml21
  subst ml21
  obtain ⟨vs24, m25, args26, callee27⟩ := d5.call_inv
  obtain ⟨v28, vs29, m30, rfl, d31, args32⟩ := args26.cons_inv
  obtain ⟨l33, rfl⟩ := d31.var_inv; simp at l33; subst l33
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee27
  obtain ⟨ext, hlen, addrs, listPtr, restPtr2, hlenAddrs, rfl, listRep, dropRep⟩ :=
    getAddressList_refines t.value.toNat t.value.toNat_lt hrep1 callee27
  exact ⟨ext, t, n, addrs, listPtr, restPtr2, hok, hflag, hlen, hlenAddrs, rfl, listRep, dropRep⟩

/-! ## `getTag0_refines`, `getVecLen_refines`, and stream-progress helpers -/

/-- **`IxonDeserialize::get_tagn0` refines `Ixon.getTagN 0` at reader offset `i`.** -/
theorem getTag0_refines_at {stream r : SourceValue F} {heap h' : Heap F} {bytes : List UInt8}
    {i : Nat} (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum heap (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_tagn0" [stream] heap r h') :
    h' = heap ∧ ∃ (t : Ixon.TagN) (n : Nat) (restPtr : SourceValue F),
      Ixon.getTagN 0 { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok t { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum heap (bytes.drop (i + n)) restPtr ∧
      r = .tuple [u64Value t.value.toNat, restPtr] :=
  getTagN0_refines_at rep ev

/-- **`IxonDeserialize::get_tagn0` refines `Ixon.getTagN 0`** from the start of
`bytes`, returning `(u64Value t.value.toNat, restPtr)` with `t.flag = 0`. -/
theorem getTag0_refines {stream r : SourceValue F} {heap h' : Heap F} {bytes : List UInt8}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum heap bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_tagn0" [stream] heap r h') :
    h' = heap ∧ ∃ (t : Ixon.TagN) (n : Nat) (restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum heap (bytes.drop n) restPtr ∧
      r = .tuple [u64Value t.value.toNat, restPtr] :=
  getTagN0_refines rep ev

/-- **`IxonDeserialize::get_tagn0` refines vector-length prefix decoding** at
reader offset `i`, returning the decoded count `t.value.toNat < 2^64` as
`u64Value t.value.toNat` together with the advanced stream pointer. -/
theorem getVecLen_refines_at {stream r : SourceValue F} {heap h' : Heap F} {bytes : List UInt8}
    {i : Nat} (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum heap (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_tagn0" [stream] heap r h') :
    h' = heap ∧ ∃ (t : Ixon.TagN) (n : Nat) (restPtr : SourceValue F),
      Ixon.getTagN 0 { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok t { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      t.value.toNat < 18446744073709551616 ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum heap (bytes.drop (i + n)) restPtr ∧
      r = .tuple [u64Value t.value.toNat, restPtr] := by
  obtain ⟨rfl, t, n, restPtr, hok, hflag, hrep, hr⟩ := getTagN0_refines_at rep ev
  exact ⟨rfl, t, n, restPtr, hok, hflag, t.value.toNat_lt, hrep, hr⟩

/-- **`IxonDeserialize::get_tagn0` refines vector-length prefix decoding** from
the start of `bytes`. -/
theorem getVecLen_refines {stream r : SourceValue F} {heap h' : Heap F} {bytes : List UInt8}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum heap bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_tagn0" [stream] heap r h') :
    h' = heap ∧ ∃ (t : Ixon.TagN) (n : Nat) (restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      t.value.toNat < 18446744073709551616 ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum heap (bytes.drop n) restPtr ∧
      r = .tuple [u64Value t.value.toNat, restPtr] := by
  obtain ⟨rfl, t, n, restPtr, hok, hflag, hrep, hr⟩ := getTagN0_refines rep ev
  exact ⟨rfl, t, n, restPtr, hok, hflag, t.value.toNat_lt, hrep, hr⟩

theorem getTagNWide_pos {f : Nat} {flag : UInt8} {c : Nat} {bytes : List UInt8} {j n : Nat}
    {t : Ixon.TagN}
    (h : Ixon.getTagNWide f flag c { idx := j, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := n, bytes := ⟨bytes.toArray⟩ }) :
    j < n := by
  have h' : Ixon.getTagNWide f flag c { idx := j, bytes := ⟨(bytes.drop 0).toArray⟩ } =
      .ok t { idx := n, bytes := ⟨(bytes.drop 0).toArray⟩ } := h
  unfold Ixon.getTagNWide at h'
  by_cases h0 : c = 0
  · rw [ite_eq_left h0] at h'
    obtain ⟨x, s1, hx, h'⟩ := Ixon.Verify.TagN.bind_ok_inv h'
    obtain ⟨rfl, hidx⟩ := Ixon.Verify.TagN.pure_ok_inv h'
    obtain ⟨hs1, _⟩ := getTrimmed_drop 2 hx
    rw [hs1] at hidx; cases hidx; omega
  rw [ite_eq_right h0] at h'
  by_cases h1 : c = 1
  · rw [ite_eq_left h1] at h'
    obtain ⟨x, s1, hx, h'⟩ := Ixon.Verify.TagN.bind_ok_inv h'
    obtain ⟨rfl, hidx⟩ := Ixon.Verify.TagN.pure_ok_inv h'
    obtain ⟨hs1, _⟩ := getTrimmed_drop 3 hx
    rw [hs1] at hidx; cases hidx; omega
  rw [ite_eq_right h1] at h'
  by_cases h2 : c = 2
  · rw [ite_eq_left h2] at h'
    obtain ⟨x, s1, hx, h'⟩ := Ixon.Verify.TagN.bind_ok_inv h'
    obtain ⟨rfl, hidx⟩ := Ixon.Verify.TagN.pure_ok_inv h'
    obtain ⟨hs1, _⟩ := getTrimmed_drop 4 hx
    rw [hs1] at hidx; cases hidx; omega
  rw [ite_eq_right h2] at h'
  by_cases h3 : c = 3
  · rw [ite_eq_left h3] at h'
    obtain ⟨x, s1, hx, h'⟩ := Ixon.Verify.TagN.bind_ok_inv h'
    obtain ⟨hs1, _⟩ := getTrimmed_drop 8 hx
    by_cases hlt : Ixon.tagNEnd5 f + x.toNat < 2 ^ 64
    · rw [ite_eq_left hlt] at h'
      obtain ⟨rfl, hidx⟩ := Ixon.Verify.TagN.pure_ok_inv h'
      rw [hs1] at hidx; cases hidx; omega
    · rw [ite_eq_right hlt] at h'
      exact (Ixon.Verify.TagN.throw_ok_false h').elim
  · rw [ite_eq_right h3] at h'
    exact (Ixon.Verify.TagN.throw_ok_false h').elim

/-- **Every successful `Ixon.getTagN` read consumes at least 1 byte** from a
non-empty buffer. -/
theorem getTagN_pos {f : Nat} {bytes : List UInt8} {n : Nat} {t : Ixon.TagN}
    (h : Ixon.getTagN f (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ }) :
    0 < n ∧ 0 < bytes.length := by
  unfold start Ixon.getTagN at h
  obtain ⟨b, s1, hb, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
  have hlen : 0 < bytes.length := by
    unfold Ixon.getU8 at hb
    change EStateM.bind EStateM.get _ _ = _ at hb
    simp only [EStateM.bind, EStateM.get] at hb
    split at hb
    · rename_i hlt; simpa [ByteArray.size] using hlt
    · cases hb
  obtain ⟨hs1, _⟩ := getU8_drop (i := 0) hb
  simp only [List.drop_zero, Nat.zero_add] at hs1
  subst hs1
  simp only at h
  by_cases h1 : b.toNat % 2 ^ (8 - f) < 2 ^ (8 - f - 1)
  · rw [ite_eq_left h1] at h
    obtain ⟨rfl, hidx⟩ := Ixon.Verify.TagN.pure_ok_inv h
    cases hidx
    exact ⟨by omega, hlen⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : b.toNat % 2 ^ (8 - f) - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2)
  · rw [ite_eq_left h2] at h
    obtain ⟨lo, s2, hlo, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨rfl, hidx⟩ := Ixon.Verify.TagN.pure_ok_inv h
    obtain ⟨hs2, _⟩ := getU8_drop (i := 0) hlo
    simp only [List.drop_zero] at hs2
    rw [hs2] at hidx
    cases hidx
    exact ⟨by omega, hlen⟩
  · rw [ite_eq_right h2] at h
    have hlt := getTagNWide_pos h
    exact ⟨by omega, hlen⟩

/-- **Dropping the `n` bytes consumed by `Ixon.getTagN` strictly decreases the
stream length.** -/
theorem drop_length_lt_of_getTagN {f : Nat} {bytes : List UInt8} {n : Nat} {t : Ixon.TagN}
    (h : Ixon.getTagN f (start bytes) = .ok t { idx := n, bytes := ⟨bytes.toArray⟩ }) :
    (bytes.drop n).length < bytes.length := by
  obtain ⟨hn, hlen⟩ := getTagN_pos h
  simp only [List.length_drop]
  omega

theorem matchPattern_tuple2_bind {types : Types} {heap : Heap F}
    {x y : String} {v v1 v2 : SourceValue F} {bs : Environment F Nat}
    (hv : v = .tuple [v1, v2])
    (mt : W.matchPattern types heap (.tuple [.bind x, .bind y]) v = .ok (some bs)) :
    bs = [(x, v1), (y, v2)] := by
  subst hv
  obtain ⟨ys, hp, hl, ml⟩ := matchPattern_tuple_inv mt
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨_, _⟩⟩⟩ <;> simp at hl
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp
  rcases hp with ⟨rfl, rfl⟩
  simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at ml
  exact ml.symm

theorem evalExpr_assertEq_zero_one_false {types : Types} {locals : Environment F Nat}
    {msg : Option String} {rest : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    (ev : EvalExpr W types locals
      (.letValue .wildcard
        (.builtin (.assertEq { message := msg, runtimeCheck := true }) [(.literal 0), (.literal 1)])
        rest)
      before result after) : False := by
  obtain ⟨v0, m1, bs2, d3, _, _⟩ := ev.letValue_inv
  obtain ⟨vs4, args5, app6⟩ := d3.builtin_inv
  obtain ⟨v7, vs8, m9, rfl, d10, args11⟩ := args5.cons_inv
  obtain ⟨rfl, rfl⟩ := d10.literal_inv
  obtain ⟨v12, vs13, m14, rfl, d15, args16⟩ := args11.cons_inv
  obtain ⟨rfl, rfl⟩ := d15.literal_inv
  obtain ⟨rfl, rfl⟩ := args16.nil_inv
  simp [Builtin.apply, evalAssertEq, Value.pointerFree] at app6

theorem u8ToField_refines {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [x] h r h') :
    r = x ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt8::to_field».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  rw [toField_run k0 h x, Option.some.injEq, Prod.mk.injEq] at run
  exact ⟨run.1.symm, run.2.symm⟩

theorem evalExpr_toField_var {types : Types} {locals : Environment F Nat}
    {name : String} {before after : Heap F} {result : SourceValue F}
    (ev : EvalExpr W types locals (.call "UInt8::to_field" (some []) [.var name]) before result after) :
    locals.find? (·.1 == name) = some (name, result) ∧ after = before := by
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v, vs', m', rfl, d_var, args'⟩ := args.cons_inv
  obtain ⟨l, rfl⟩ := d_var.var_inv
  obtain ⟨rfl, rfl⟩ := args'.nil_inv
  rw [instanceName_plain_some] at callee
  obtain ⟨rfl, rfl⟩ := u8ToField_refines callee
  exact ⟨l, rfl⟩

theorem u8LessThan_refines {a b : Nat} (ha : a < 256) (hb : b < 256)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::less_than" [.field (a : F), .field (b : F)] h r h') :
    r = .field ((if a < b then 1 else 0 : Nat) : F) ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt8::less_than».of_eval ev
  have run := hk0 (k0 + 2) (by omega)
  rw [lessThan_run ha hb k0 h, Option.some.injEq, Prod.mk.injEq] at run
  exact ⟨run.1.symm, run.2.symm⟩

theorem u8BitDecomposition_refines {x : Nat} (hx : x < 256)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::bit_decomposition" [.field (x : F)] h r h') :
    r = .tuple [.field ((x % 2 : Nat) : F), .field ((x / 2 % 2 : Nat) : F),
      .field ((x / 4 % 2 : Nat) : F), .field ((x / 8 % 2 : Nat) : F),
      .field ((x / 16 % 2 : Nat) : F), .field ((x / 32 % 2 : Nat) : F),
      .field ((x / 64 % 2 : Nat) : F), .field ((x / 128 % 2 : Nat) : F)] ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt8::bit_decomposition».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  rw [bitDecomp_run hx k0 h, Option.some.injEq, Prod.mk.injEq] at run
  exact ⟨run.1.symm, run.2.symm⟩

theorem evalExpr_assert_u64_nonZero {types : Types} {locals : Environment F Nat}
    {sz : Nat} (hsz : sz < 18446744073709551616)
    (hlookup : locals.find? (·.1 == "size") = some ("size", u64Value sz))
    {msg : Option String} {rest : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    (ev : EvalExpr W types locals
      (.letValue .wildcard
        (.builtin (.assertEq { message := msg, runtimeCheck := true })
          [(.call "UInt64::is_zero" (some []) [(.var "size")]), (.literal 0)])
        rest)
      before result after) :
    sz ≠ 0 ∧ EvalExpr W types locals rest before result after := by
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := ev.letValue_inv
  obtain ⟨vs6, args7, app8⟩ := d3.builtin_inv
  obtain ⟨v9, vs10, m11, rfl, d12, args13⟩ := args7.cons_inv
  obtain ⟨vs14, m15, args16, callee17⟩ := d12.call_inv
  obtain ⟨v18, vs19, m20, rfl, d21, args22⟩ := args16.cons_inv
  obtain ⟨l23, rfl⟩ := d21.var_inv
  rw [hlookup, Option.some.injEq, Prod.mk.injEq] at l23
  rcases l23 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args22.nil_inv
  rw [instanceName_plain_some] at callee17
  obtain ⟨rfl, rfl⟩ := u64IsZero_refines hsz callee17
  obtain ⟨v24, vs25, m26, rfl, d27, args28⟩ := args13.cons_inv
  obtain ⟨rfl, rfl⟩ := d27.literal_inv
  obtain ⟨rfl, rfl⟩ := args28.nil_inv
  have hne : sz ≠ 0 := by
    intro h0
    subst h0
    simp [Builtin.apply, evalAssertEq, Value.pointerFree] at app8
  rw [matchPattern_wildcard] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  exact ⟨hne, d5⟩

theorem u64ToField_refines {n : Nat} (hn : n < 18446744073709551616)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::to_field" [u64Value n] h r h') :
    n < 72057594037927936 ∧ r = .field (n : F) ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := Mirrors.«UInt64::to_field».of_eval ev
  have run := hk0 (k0 + 2) (by omega)
  by_cases hlt : n < 72057594037927936
  · rw [u64ToField_run hlt k0 h, Option.some.injEq, Prod.mk.injEq] at run
    exact ⟨hlt, run.1.symm, run.2.symm⟩
  · rw [u64ToField_none (by omega) hn (k0 + 2) h] at run
    cases run

theorem fieldsIsZero_refines {n : Nat} (hn : n < 72057594037927936)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field (n : F)] h r h') :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  have body := ev.function_inv IxVM_A.Fields.is_zero.lookup
    (by simp [IxVM_A.Fields.is_zero, ControlLower.hasControl])
  simp only [IxVM_A.Fields.is_zero] at body
  obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
  obtain ⟨l7, rfl⟩ := d4.var_inv
  simp only [List.map, List.zip, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l7
  rcases l7 with ⟨_, rfl⟩
  have hmod : (72057594037927936 : Nat) < Aiur.Library.U32.Goldilocks.modulus := by decide
  rcases selectArm_literal_inv sel5 with ⟨hc0, rfl, rfl⟩ | ⟨hneq0, sel1⟩
  · obtain ⟨rfl, rfl⟩ := d6.literal_inv
    have h0 : n = 0 := by
      have hv := congrArg ZMod.val (Value.field.inj hc0)
      rw [ZMod.val_natCast_of_lt (Nat.lt_trans hn hmod), ZMod.val_zero] at hv
      exact hv
    subst h0
    exact ⟨rfl, rfl⟩
  · rcases selectArm_wildcard_inv sel1 with ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := d6.literal_inv
    have hne : n ≠ 0 := fun h0 => by subst h0; exact hneq0 rfl
    simp [hne]

theorem evalExpr_let_u64_to_field_nonZero {types : Types} {locals : Environment F Nat}
    {sz : Nat} (hsz : sz < 18446744073709551616)
    (hlookup : locals.find? (·.1 == "size") = some ("size", u64Value sz))
    {msg : Option String} {rest : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    (ev : EvalExpr W types locals
      (.letValue (.bind "n") (.call "UInt64::to_field" (some []) [(.var "size")])
        (.letValue .wildcard
          (.builtin (.assertEq { message := msg, runtimeCheck := true })
            [(.call "Fields::is_zero" (some []) [(.var "n")]), (.literal 0)])
          rest))
      before result after) :
    sz < 72057594037927936 ∧ sz ≠ 0 ∧
      EvalExpr W types (("n", .field (sz : F)) :: locals) rest before result after := by
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := ev.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv
  rw [hlookup, Option.some.injEq, Prod.mk.injEq] at l15
  rcases l15 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨hlt, rfl, rfl⟩ := u64ToField_refines hsz callee9
  rw [matchPattern_bind] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  obtain ⟨v16, m17, bs18, d19, mt20, d21⟩ := d5.letValue_inv
  obtain ⟨vs22, args23, app24⟩ := d19.builtin_inv
  obtain ⟨v25, vs26, m27, rfl, d28, args29⟩ := args23.cons_inv
  obtain ⟨vs30, m31, args32, callee33⟩ := d28.call_inv
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l39
  rcases l39 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee33
  obtain ⟨rfl, rfl⟩ := fieldsIsZero_refines hlt callee33
  obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args29.cons_inv
  obtain ⟨rfl, rfl⟩ := d43.literal_inv
  obtain ⟨rfl, rfl⟩ := args44.nil_inv
  have hne : sz ≠ 0 := by
    intro h0
    subst h0
    simp [Builtin.apply, evalAssertEq, Value.pointerFree] at app24
  rw [matchPattern_wildcard] at mt20
  simp only [Except.ok.injEq, Option.some.injEq] at mt20
  subst mt20
  exact ⟨hlt, hne, d21⟩

theorem evalExpr_store_unary_expr {types : Types} {locals : Environment F Nat}
    {ctor : String} {szVal sVal : SourceValue F}
    (hsz : locals.find? (·.1 == "size") = some ("size", szVal))
    (hs : locals.find? (·.1 == "s") = some ("s", sVal))
    {before after : Heap F} {result : SourceValue F}
    (ev : EvalExpr W types locals
      (.tuple [(.store (.construct "Ixon::Expr" (some []) ctor [(.var "size")])), (.var "s")])
      before result after) :
    let cell : SourceValue F := Value.construct (instanceName types "Ixon::Expr" (some [])) ctor [szVal]
    after = before ++ [cell] ∧
    result = .tuple [.ptr (.enum (instanceName types "Ixon::Expr" (some []))) before.length, sVal] := by
  obtain ⟨vs0, args1, rfl⟩ := ev.tuple_inv
  obtain ⟨v2, vs3, m4, rfl, d5, args6⟩ := args1.cons_inv
  obtain ⟨v7, m8, d9, rfl, rfl⟩ := d5.store_inv
  obtain ⟨vs10, args11, rfl⟩ := d9.construct_inv
  obtain ⟨v12, vs13, m14, rfl, d15, args16⟩ := args11.cons_inv
  obtain ⟨l17, rfl⟩ := d15.var_inv
  rw [hsz, Option.some.injEq, Prod.mk.injEq] at l17
  rcases l17 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args16.nil_inv
  obtain ⟨v18, vs19, m20, rfl, d21, args22⟩ := args6.cons_inv
  obtain ⟨l23, rfl⟩ := d21.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l23
  rcases l23 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args22.nil_inv
  rw [value_type_construct]
  exact ⟨rfl, rfl⟩

end IxVM.Refinement.Deserialize
