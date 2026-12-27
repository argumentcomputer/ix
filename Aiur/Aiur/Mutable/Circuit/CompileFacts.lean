import Aiur.Mutable.Circuit.Compile
import Aiur.Mutable.EvalCorrectness
import Aiur.Circuit.PatternFacts
import Aiur.Scalar.Circuit.Selectors
import Aiur.Scalar.Circuit.WitnessBasic

set_option backward.do.legacy false

/-! # Certified Compiler Invariants, Timing Bridge, and Local Soundness/Completeness
(`Aiur.Mutable.Circuit.CompileFacts`)

Main results:
1. `compile_wellFormed`: every compiled chip and its activated form are well-formed.
2. `compile_enables_boolean`: on any valid row of a compiled chip, every send, ROM,
   RAM, timestamp-check, 48-bit range-check, and `<SLICE_INIT:w>` enable evaluates to
   `0` or `1` (and every `TsRangeCheck` and `Range48Check` has 3 limbs).
3. `compile_mutable_validTiming`: every valid row of a compiled mutable chip satisfies
   `Telescoping.ActiveMutRow.ValidTiming`, `ownTicks ≤ 1 + c.ramOps.length`,
   `toActiveMutRow.mutCalls` is a permutation of enabled mutable sends plus enabled
   `<SLICE_INIT:w>` claims, `MutEvent.activeRamOps` equals enabled ops in `c.ramOps`,
   and `MutEvent.activeSliceInits` equals enabled ops in `c.sliceInits`.
4. `compile_pure_no_ram` & `compile_noMemoize`: every compiled pure chip has
   `ramOps = []`, `tsChecks = []`, `sliceInits = []`, `events = []`, and `s.timing = none`
   for every send; global `system.noMemoize = program.noMemoize`.
5. `lowerExpr_sound` (and `lowerFunction_sound`): single-row local soundness from
   compiled expression constraints + ROM + `Range48Check`s + pure calls + chronological
   `EventsOracle` to big-step `EvalExpr` / `EvalFn`.
6. `lowerExpr_complete` (and `lowerFunction_complete`): single-row local witness
   construction from `TimedEvalExpr` / `ExactEvalExpr` with concrete `(heap, ram)`
   encodings and starting clock `tStart` satisfying all constraints, ROM lookups,
   RAM ops, `TsRangeCheck`s, `Range48Check`s, `SliceInitOp`s, and `ValidTiming`.
-/

namespace Aiur.Mutable.Circuit

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Compiler

/-! ## 1. Build Monad Lemmas and State Monotonicity -/

theorem bind_ok {first : Build F α} {next : α → Build F β}
    {before after : BuildState F} {result : β} :
    (first >>= next) before = .ok (result, after) ↔
      ∃ value middle, first before = .ok (value, middle) ∧
        next value middle = .ok (result, after) := by
  cases run : first before with
  | error error => simp [StateT.bind, bind, Except.bind, run]
  | ok output =>
      rcases output with ⟨value, middle⟩
      simp [StateT.bind, bind, Except.bind, run]

@[simp] theorem pure_ok {value result : α} {before after : BuildState F} :
    (pure value : Build F α) before = .ok (result, after) ↔ value = result ∧ before = after := by
  simp [pure, StateT.pure, Except.pure]

@[simp] theorem lift_ok (value : α) (state : BuildState F) :
    (liftM (.ok value : Except MutCompileError α) : Build F α) state = .ok (value, state) := rfl

@[simp] theorem lift_error (error : MutCompileError) (state : BuildState F) :
    (liftM (.error error : Except MutCompileError α) : Build F α) state = .error error := rfl

@[simp] theorem throw_apply (error : MutCompileError) (state : BuildState F) :
    (throw error : Build F α) state = .error error := rfl

private theorem array_drop_size_toList (xs : Array α) : xs.toList.drop xs.size = [] := by
  rw [← Array.length_toList]
  exact List.drop_length

@[simp] theorem throw_bind (error : MutCompileError) (f : α → Build F β) (state : BuildState F) :
    ((throw error : Build F α) >>= f) state = .error error := rfl

@[simp] theorem except_throw_bind (error : MutCompileError) (f : α → Except MutCompileError β) :
    ((throw error : Except MutCompileError α) >>= f) = .error error := rfl

theorem lift_eq_ok {computation : Except MutCompileError α} {value : α}
    {before after : BuildState F}
    (compiled : (liftM computation : Build F α) before = .ok (value, after)) :
    computation = .ok value ∧ before = after := by
  cases computation with
  | error error => simp [lift_error] at compiled
  | ok result =>
      simp only [lift_ok, Except.ok.injEq, Prod.mk.injEq] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact ⟨rfl, rfl⟩

@[simp] theorem fresh_apply (state : BuildState F) :
    fresh state = .ok (state.nextVar, { state with nextVar := state.nextVar + 1 }) := rfl

@[simp] theorem constrain_apply (polynomial : ArithExpr F) (state : BuildState F) :
    constrain polynomial state =
      .ok ((), { state with constraints := state.constraints.push polynomial }) := rfl

@[simp] theorem guarded_apply (enable polynomial : ArithExpr F) (state : BuildState F) :
    guarded enable polynomial state =
      .ok ((), { state with constraints := state.constraints.push (.mul enable polynomial) }) := rfl

@[simp] theorem boolean_apply [Field F] (selector : ArithExpr F) (state : BuildState F) :
    boolean selector state = .ok ((), { state with
      constraints := state.constraints.push (.mul selector (.sub selector (.const 1))) }) := rfl

@[simp] theorem requireCell_apply (enable address : ArithExpr F) (value : Symbolic F)
    (state : BuildState F) :
    requireCell enable address value state = .ok ((),
      { state with memory := state.memory.push ⟨address, value, enable⟩ }) := rfl

@[simp] theorem emitRamOp_apply (op : RamOp F) (state : BuildState F) :
    emitRamOp op state = .ok ((), { state with ramOps := state.ramOps.push op }) := rfl

@[simp] theorem emitTsCheck_apply (chk : TsRangeCheck F) (state : BuildState F) :
    emitTsCheck chk state = .ok ((), { state with tsChecks := state.tsChecks.push chk }) := rfl

@[simp] theorem emitRangeCheck_apply (chk : Range48Check F) (state : BuildState F) :
    emitRangeCheck chk state = .ok ((), { state with rangeChecks := state.rangeChecks.push chk }) := rfl

@[simp] theorem emitSliceInit_apply (op : SliceInitOp F) (state : BuildState F) :
    emitSliceInit op state = .ok ((), { state with sliceInits := state.sliceInits.push op }) := rfl

@[simp] theorem emitSend_apply (send : MutSend F) (state : BuildState F) :
    emitSend send state = .ok ((), { state with sends := state.sends.push send }) := rfl

@[simp] theorem freshWords_apply (count : Nat) (state : BuildState F) :
    freshWords count state = .ok (List.range' state.nextVar count,
      { state with nextVar := state.nextVar + count }) := rfl

theorem getLayout_eq {decls : MutDeclarations} {type : MutTy} {layout : MutLayout}
    {before after : BuildState F}
    (compiled : getLayout decls type before = .ok (layout, after)) :
    decls.layout type = .ok layout ∧ before = after := by
  cases expanded : decls.layout type with
  | error error => simp [getLayout, expanded, Except.mapError] at compiled
  | ok result =>
      simp only [getLayout, expanded, Except.mapError, lift_ok, Except.ok.injEq,
        Prod.mk.injEq] at compiled
      rcases compiled with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem freshValue_eq {decls : MutDeclarations} {type : MutTy} {value : MutWireValue Var}
    {before after : BuildState F}
    (compiled : freshValue decls type before = .ok (value, after)) :
    ∃ layout, decls.layout type = .ok layout ∧
      value = ⟨type, List.range' before.nextVar layout.width⟩ ∧
      after = { before with nextVar := before.nextVar + layout.width } := by
  simp only [freshValue] at compiled
  obtain ⟨layout, middle, expanded, rest⟩ := bind_ok.mp compiled
  obtain ⟨layoutEq, rfl⟩ := getLayout_eq expanded
  obtain ⟨words, last, allocated, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  simp only [freshWords_apply, Except.ok.injEq, Prod.mk.injEq] at allocated
  rcases allocated with ⟨rfl, rfl⟩
  exact ⟨layout, layoutEq, rfl, rfl⟩

theorem freshValue_spec {decls : MutDeclarations} {type : MutTy} {value : MutWireValue Var}
    {before after : BuildState F}
    (compiled : freshValue decls type before = .ok (value, after)) :
    after.constraints = before.constraints ∧ after.sends = before.sends ∧
      value.type = type ∧ after.memory = before.memory ∧
      after.ramOps = before.ramOps ∧ after.tsChecks = before.tsChecks := by
  obtain ⟨_, _, rfl, rfl⟩ := freshValue_eq compiled
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem freshValues_spec {decls : MutDeclarations} {types : List MutTy}
    {values : List (MutWireValue Var)} {before after : BuildState F}
    (compiled : freshValues decls types before = .ok (values, after)) :
    after.constraints = before.constraints ∧ after.sends = before.sends ∧
      values.map MutWireValue.type = types ∧ after.memory = before.memory ∧
      after.ramOps = before.ramOps ∧ after.tsChecks = before.tsChecks := by
  induction types generalizing before values with
  | nil =>
      simp only [freshValues, List.mapM_nil, pure_ok] at compiled
      rcases compiled with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons type types ih =>
      simp only [freshValues, List.mapM_cons] at compiled
      obtain ⟨value, middle, head, rest⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨hc, hs, ht, hm, hr, hts⟩ := freshValue_spec head
      obtain ⟨tc, ts, tt, tm, tr, tts⟩ := ih tailRun
      exact ⟨tc.trans hc, ts.trans hs, by simp [ht, tt], tm.trans hm, tr.trans hr, tts.trans hts⟩

theorem asField_ok {value : Symbolic F} {polynomial : ArithExpr F}
    {before after : BuildState F}
    (compiled : asField value before = .ok (polynomial, after)) :
    value = .field polynomial ∧ before = after := by
  rcases value with ⟨type, words⟩
  cases type with
  | tuple _ | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [asField] at compiled
  | field =>
      cases words with
      | nil => simp [asField] at compiled
      | cons word rest =>
          cases rest with
          | cons => simp [asField] at compiled
          | nil => simpa [asField, MutWireValue.field, pure_ok] using compiled

theorem splitValues_spec {decls : MutDeclarations} {types : List MutTy} {words : List α}
    {values : List (MutWireValue α)} {before after : BuildState F}
    (compiled : splitValues decls types words before = .ok (values, after)) :
    after = before ∧ values.map MutWireValue.type = types ∧
      values.flatMap MutWireValue.words = words ∧
      ∀ value ∈ values, value.Sized decls := by
  induction types generalizing words values before with
  | nil =>
      cases words with
      | nil =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp compiled
          exact ⟨rfl, rfl, rfl, by simp⟩
      | cons => simp [splitValues] at compiled
  | cons type types ih =>
      simp only [splitValues] at compiled
      obtain ⟨layout, middle, expanded, rest⟩ := bind_ok.mp compiled
      obtain ⟨expansion, rfl⟩ := getLayout_eq expanded
      split at rest
      · simp at rest
      · rename_i width
        obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨rfl, typesEq, wordsEq, shaped⟩ := ih tailRun
        refine ⟨rfl, by simp [typesEq], ?_, ?_⟩
        · simp [wordsEq]
        · intro value member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨layout, expansion, by
              change (words.take layout.width).length = layout.width
              rw [List.length_take, Nat.min_eq_left (by omega)]⟩
          · exact shaped value member

/-- Monotonicity of `BuildState`: compiler helpers only allocate variables and append entries. -/
structure StateMono (before after : BuildState F) : Prop where
  vars : before.nextVar ≤ after.nextVar
  constraints : before.constraints.toList <+: after.constraints.toList
  sends : before.sends.toList <+: after.sends.toList
  memory : before.memory.toList <+: after.memory.toList
  ramOps : before.ramOps.toList <+: after.ramOps.toList
  tsChecks : before.tsChecks.toList <+: after.tsChecks.toList
  rangeChecks : before.rangeChecks.toList <+: after.rangeChecks.toList
  sliceInits : before.sliceInits.toList <+: after.sliceInits.toList

theorem StateMono.refl (s : BuildState F) : StateMono s s :=
  ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
   List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem StateMono.trans {s₁ s₂ s₃ : BuildState F}
    (h₁ : StateMono s₁ s₂) (h₂ : StateMono s₂ s₃) : StateMono s₁ s₃ :=
  ⟨h₁.vars.trans h₂.vars, h₁.constraints.trans h₂.constraints,
   h₁.sends.trans h₂.sends, h₁.memory.trans h₂.memory,
   h₁.ramOps.trans h₂.ramOps, h₁.tsChecks.trans h₂.tsChecks,
   h₁.rangeChecks.trans h₂.rangeChecks, h₁.sliceInits.trans h₂.sliceInits⟩

theorem StateMono.satisfies [Field F] {s₁ s₂ : BuildState F} {a : Var → F}
    (h : StateMono s₁ s₂) (hsat : Satisfies s₂.constraints.toList a) :
    Satisfies s₁.constraints.toList a :=
  fun p hp => hsat p (h.constraints.subset hp)

/-- Pure helpers (which emit no sends, ROM lookups, RAM ops, timestamp checks,
range checks, or slice-init ops) only grow `nextVar` and `constraints`. -/
structure PureStep (before after : BuildState F) : Prop where
  vars : before.nextVar ≤ after.nextVar
  constraints : before.constraints.toList <+: after.constraints.toList
  sends : after.sends = before.sends
  memory : after.memory = before.memory
  ramOps : after.ramOps = before.ramOps
  tsChecks : after.tsChecks = before.tsChecks
  rangeChecks : after.rangeChecks = before.rangeChecks
  sliceInits : after.sliceInits = before.sliceInits

theorem PureStep.refl (s : BuildState F) : PureStep s s :=
  ⟨le_rfl, List.prefix_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PureStep.trans {s₁ s₂ s₃ : BuildState F}
    (h₁ : PureStep s₁ s₂) (h₂ : PureStep s₂ s₃) : PureStep s₁ s₃ :=
  ⟨h₁.vars.trans h₂.vars, h₁.constraints.trans h₂.constraints,
   h₂.sends.trans h₁.sends, h₂.memory.trans h₁.memory,
   h₂.ramOps.trans h₁.ramOps, h₂.tsChecks.trans h₁.tsChecks,
   h₂.rangeChecks.trans h₁.rangeChecks, h₂.sliceInits.trans h₁.sliceInits⟩

theorem PureStep.toMono {s₁ s₂ : BuildState F} (h : PureStep s₁ s₂) : StateMono s₁ s₂ :=
  ⟨h.vars, h.constraints, h.sends ▸ List.prefix_refl _, h.memory ▸ List.prefix_refl _,
   h.ramOps ▸ List.prefix_refl _, h.tsChecks ▸ List.prefix_refl _,
   h.rangeChecks ▸ List.prefix_refl _, h.sliceInits ▸ List.prefix_refl _⟩

theorem fresh_pure {before after : BuildState F} {v : Var}
    (h : fresh before = .ok (v, after)) : PureStep before after := by
  simp only [fresh_apply, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨Nat.le_succ _, List.prefix_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem freshValue_pure {decls : MutDeclarations} {ty : MutTy} {v : MutWireValue Var}
    {before after : BuildState F} (h : freshValue decls ty before = .ok (v, after)) :
    PureStep before after := by
  obtain ⟨_, _, rfl, rfl⟩ := freshValue_eq h
  exact ⟨Nat.le_add_right _ _, List.prefix_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem freshValues_pure {decls : MutDeclarations} {tys : List MutTy}
    {vs : List (MutWireValue Var)} {before after : BuildState F}
    (h : freshValues decls tys before = .ok (vs, after)) : PureStep before after := by
  induction tys generalizing before vs with
  | nil =>
      simp only [freshValues, List.mapM_nil, pure_ok] at h
      rcases h with ⟨rfl, rfl⟩
      exact .refl _
  | cons ty tys ih =>
      simp only [freshValues, List.mapM_cons] at h
      obtain ⟨_, _, h1, rest⟩ := bind_ok.mp h
      obtain ⟨_, _, h2, fin⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      exact (freshValue_pure h1).trans (ih h2)

theorem constrain_pure {p : ArithExpr F} {before after : BuildState F}
    (h : constrain p before = .ok ((), after)) : PureStep before after := by
  simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst after
  exact ⟨le_rfl, ⟨[p], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem guarded_pure {e p : ArithExpr F} {before after : BuildState F}
    (h : guarded e p before = .ok ((), after)) : PureStep before after :=
  constrain_pure h

theorem boolean_pure [Field F] {s : ArithExpr F} {before after : BuildState F}
    (h : boolean s before = .ok ((), after)) : PureStep before after :=
  constrain_pure h

theorem equalIndicator_pure [Field F] {d t : ArithExpr F} {before after : BuildState F}
    (h : equalIndicator d before = .ok (t, after)) : PureStep before after := by
  simp only [equalIndicator, bind_ok, pure_ok] at h
  rcases h with ⟨_, _, h1, _, _, h2, ⟨⟩, _, h3, ⟨⟩, _, h4, ⟨⟩, _, h5, rfl, rfl⟩
  exact ((((fresh_pure h1).trans (fresh_pure h2)).trans (boolean_pure h3)).trans
    (constrain_pure h4)).trans (constrain_pure h5)

theorem zeroWords_pure {e : ArithExpr F} {ws : List (ArithExpr F)}
    {before after : BuildState F} (h : zeroWords e ws before = .ok ((), after)) :
    PureStep before after := by
  induction ws generalizing before with
  | nil => obtain ⟨_, rfl⟩ := pure_ok.mp h; exact .refl _
  | cons w ws ih =>
      simp only [zeroWords] at h
      obtain ⟨⟨⟩, _, h1, h2⟩ := bind_ok.mp h
      exact (guarded_pure h1).trans (ih h2)

mutual
  theorem validate_pure [Field F] {l : MutLayout} {e : ArithExpr F} {ws : List (ArithExpr F)}
      {before after : BuildState F} (h : validate l e ws before = .ok ((), after)) :
      PureStep before after := by
    cases l with
    | field | ptr _ | mutPtr _ =>
        cases ws with
        | nil => simp [validate] at h
        | cons w rest => cases rest with
          | cons => simp [validate] at h
          | nil =>
              obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validate] using h)
              exact .refl _
    | mutSlice _ =>
        cases ws with
        | nil => simp [validate] at h
        | cons w1 rest => cases rest with
          | nil => simp [validate] at h
          | cons w2 rest2 => cases rest2 with
            | cons => simp [validate] at h
            | nil =>
                obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validate] using h)
                exact .refl _
    | tuple ls => exact validateList_pure (by simpa only [validate] using h)
    | «enum» _ ctors =>
        simp only [validate] at h
        cases hp : MutLayout.enumParts ctors.length (.const 0) ws with
        | none => simp [hp] at h
        | some pair =>
            rcases pair with ⟨tag, payload⟩
            simp only [hp] at h
            split at h
            · simp at h
            · obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
              exact (validateConstructors_pure h1).trans (guarded_pure h2)
  termination_by sizeOf l

  theorem validateList_pure [Field F] {ls : List MutLayout} {e : ArithExpr F}
      {ws : List (ArithExpr F)} {before after : BuildState F}
      (h : validateList ls e ws before = .ok ((), after)) : PureStep before after := by
    cases ls with
    | nil =>
        cases ws with
        | nil =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validateList] using h)
            exact .refl _
        | cons => simp [validateList] at h
    | cons l ls =>
        simp only [validateList] at h
        split at h
        · simp at h
        · obtain ⟨⟨⟩, _, h1, h2⟩ := bind_ok.mp h
          exact (validate_pure h1).trans (validateList_pure h2)
  termination_by sizeOf ls

  theorem validateConstructors_pure [Field F] {ctors : List (String × MutLayout)}
      {e tag : ArithExpr F} {payload ts : List (ArithExpr F)} {idx : Nat}
      {before after : BuildState F}
      (h : validateConstructors ctors e tag payload idx before = .ok (ts, after)) :
      PureStep before after := by
    match ctors with
    | [] =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [validateConstructors] using h)
        exact .refl _
    | (_, l) :: rest =>
        simp only [validateConstructors] at h
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h4, fin⟩ := bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        exact (((equalIndicator_pure h1).trans (validate_pure h2)).trans
          (zeroWords_pure h3)).trans (validateConstructors_pure h4)
  termination_by sizeOf ctors
end

theorem validateValue_pure [Field F] {decls : MutDeclarations} {e : ArithExpr F} {v : Symbolic F}
    {before after : BuildState F} (h : validateValue decls e v before = .ok ((), after)) :
    PureStep before after := by
  simp only [validateValue] at h
  obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
  obtain ⟨_, rfl⟩ := getLayout_eq h1
  exact validate_pure h2

theorem validateValues_pure [Field F] {decls : MutDeclarations} {e : ArithExpr F}
    {vs : List (Symbolic F)} {before after : BuildState F}
    (h : validateValues decls e vs before = .ok ((), after)) : PureStep before after := by
  induction vs generalizing before with
  | nil => obtain ⟨_, rfl⟩ := pure_ok.mp h; exact .refl _
  | cons v vs ih =>
      simp only [validateValues] at h
      obtain ⟨⟨⟩, _, h1, h2⟩ := bind_ok.mp h
      exact (validateValue_pure h1).trans (ih h2)

mutual
  theorem lowerPattern_pure [Field F] {decls : MutDeclarations} {pat : MutPattern F}
      {v : Symbolic F} {res : ArithExpr F × Locals F} {before after : BuildState F}
      (h : lowerPattern decls pat v before = .ok (res, after)) : PureStep before after := by
    cases pat with
    | wildcard | bind _ =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerPattern] using h)
        exact .refl _
    | literal _ =>
        rcases v with ⟨ty, ws⟩
        cases ty with
        | tuple _ | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at h
        | field =>
            cases ws with
            | nil => simp [lowerPattern] at h
            | cons w rest => cases rest with
              | cons => simp [lowerPattern] at h
              | nil =>
                  simp only [lowerPattern] at h
                  obtain ⟨_, _, h1, fin⟩ := bind_ok.mp h
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  exact equalIndicator_pure h1
    | tuple pats =>
        rcases v with ⟨ty, ws⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at h
        | tuple tys =>
            simp only [lowerPattern] at h
            obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
            obtain ⟨rfl, _, _, _⟩ := splitValues_spec h1
            exact lowerPatterns_pure h2
    | construct name ctor pats =>
        simp only [lowerPattern] at h
        split at h
        · simp at h
        · cases hf : decls.findEnum? name with
          | none => simp [hf] at h
          | some defn =>
              simp only [hf] at h
              cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
              | none => simp [hi] at h
              | some c =>
                  simp only [hi] at h
                  cases hp : MutLayout.enumParts defn.constructors.length (.const 0) v.words with
                  | none => simp [hp] at h
                  | some pair =>
                      rcases pair with ⟨tag, payload⟩
                      simp only [hp] at h
                      obtain ⟨_, _, hl, r1⟩ := bind_ok.mp h
                      obtain ⟨_, rfl⟩ := getLayout_eq hl
                      obtain ⟨_, _, hs, r2⟩ := bind_ok.mp r1
                      obtain ⟨rfl, _, _, _⟩ := splitValues_spec hs
                      obtain ⟨_, _, ht, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, _, hp2, fin⟩ := bind_ok.mp r3
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                      exact (equalIndicator_pure ht).trans (lowerPatterns_pure hp2)
  termination_by sizeOf pat

  theorem lowerPatterns_pure [Field F] {decls : MutDeclarations} {pats : List (MutPattern F)}
      {vs : List (Symbolic F)} {res : ArithExpr F × Locals F} {before after : BuildState F}
      (h : lowerPatterns decls pats vs before = .ok (res, after)) : PureStep before after := by
    cases pats with
    | nil =>
        cases vs with
        | nil =>
            obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerPatterns] using h)
            exact .refl _
        | cons => simp [lowerPatterns] at h
    | cons p pats =>
        cases vs with
        | nil => simp [lowerPatterns] at h
        | cons v vs =>
            simp only [lowerPatterns] at h
            obtain ⟨_, _, h1, r1⟩ := bind_ok.mp h
            obtain ⟨_, _, h2, fin⟩ := bind_ok.mp r1
            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
            exact (lowerPattern_pure h1).trans (lowerPatterns_pure h2)
  termination_by sizeOf pats
end

theorem constrainWords_pure {e : ArithExpr F} {xs ys : List (ArithExpr F)}
    {before after : BuildState F} (h : constrainWords e xs ys before = .ok ((), after)) :
    PureStep before after := by
  induction xs generalizing ys before with
  | nil =>
      cases ys with
      | nil => obtain ⟨_, rfl⟩ := pure_ok.mp h; exact .refl _
      | cons => simp [constrainWords] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [constrainWords] at h
      | cons y ys =>
          simp only [constrainWords] at h
          obtain ⟨⟨⟩, _, h1, h2⟩ := bind_ok.mp h
          exact (guarded_pure h1).trans (ih h2)

theorem constrainValue_pure {e : ArithExpr F} {l r : Symbolic F}
    {before after : BuildState F} (h : constrainValue e l r before = .ok ((), after)) :
    PureStep before after := by
  simp only [constrainValue] at h
  split at h
  · simp at h
  · exact constrainWords_pure h

private theorem forIn_exclude_pure (sel : ArithExpr F) (rest : List (ArithExpr F))
    {before after : BuildState F}
    (hfor : (forIn rest PUnit.unit (fun other _ => do
      constrain (.mul sel other)
      pure (ForInStep.yield PUnit.unit)) : Build F PUnit) before = .ok (PUnit.unit, after)) :
    PureStep before after := by
  induction rest generalizing before with
  | nil =>
      have : before = after := by
        simpa [List.forIn_nil, pure, StateT.pure, Except.pure] using hfor
      subst after; exact .refl _
  | cons other rest ih =>
      simp only [List.forIn_cons, StateT.bind, bind, Except.bind,
        StateT.pure, pure, Except.pure, constrain_apply] at hfor
      have hstep : PureStep before
          { before with constraints := before.constraints.push (.mul sel other) } :=
        ⟨le_rfl, ⟨[.mul sel other], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact hstep.trans (ih hfor)

theorem excludePairs_pure {selectors : List (ArithExpr F)} {before after : BuildState F}
    (h : excludePairs selectors before = .ok ((), after)) : PureStep before after := by
  induction selectors generalizing before with
  | nil =>
      obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [excludePairs] using h)
      exact .refl _
  | cons sel rest ih =>
      simp only [excludePairs] at h
      obtain ⟨⟨⟩, mid, hfor, hrest⟩ := bind_ok.mp h
      exact (forIn_exclude_pure sel rest hfor).trans (ih hrest)

/-- `emitRange48` only grows `nextVar`, `constraints`, and `rangeChecks`. -/
theorem emitRange48_mono [Field F] {enable val : ArithExpr F} {before after : BuildState F}
    (h : emitRange48 enable val before = .ok ((), after)) :
    StateMono before after ∧ after.sends = before.sends ∧ after.memory = before.memory ∧
    after.ramOps = before.ramOps ∧ after.tsChecks = before.tsChecks ∧
    after.sliceInits = before.sliceInits := by
  simp only [emitRange48] at h
  obtain ⟨l0, s1, h1, r1⟩ := bind_ok.mp h
  obtain ⟨l1, s2, h2, r2⟩ := bind_ok.mp r1
  obtain ⟨l2, s3, h3, r3⟩ := bind_ok.mp r2
  obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
  obtain ⟨⟨⟩, s5, h5, h6⟩ := bind_ok.mp r4
  have hp := ((((fresh_pure h1).trans (fresh_pure h2)).trans (fresh_pure h3)).trans
    (boolean_pure h4)).trans (guarded_pure h5)
  simp only [emitRangeCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
  subst after
  have hmono6 : StateMono s5
      { s5 with rangeChecks := s5.rangeChecks.push ⟨val, [l0, l1, l2], enable⟩ } :=
    ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
     List.prefix_refl _, List.prefix_refl _, ⟨[⟨val, [l0, l1, l2], enable⟩], by simp⟩,
     List.prefix_refl _⟩
  exact ⟨hp.toMono.trans hmono6, hp.sends, hp.memory, hp.ramOps, hp.tsChecks, hp.sliceInits⟩

/-- All emitted `sends`, `memory`, `ramOps`, `tsChecks`, `rangeChecks`, and `sliceInits`
carry an explicit Boolean constraint on their `enable` expression, and all `tsChecks` and
`rangeChecks` have exactly 3 limbs. -/
structure EnablesConstrained [Field F] (state : BuildState F) : Prop where
  sends : ∀ s ∈ state.sends.toList,
    .mul s.enable (.sub s.enable (.const 1)) ∈ state.constraints.toList
  memory : ∀ m ∈ state.memory.toList,
    .mul m.enable (.sub m.enable (.const 1)) ∈ state.constraints.toList
  ramOps : ∀ op ∈ state.ramOps.toList,
    .mul op.enable (.sub op.enable (.const 1)) ∈ state.constraints.toList
  tsChecks : ∀ chk ∈ state.tsChecks.toList,
    .mul chk.enable (.sub chk.enable (.const 1)) ∈ state.constraints.toList ∧
    chk.limbs.length = 3
  rangeChecks : ∀ rc ∈ state.rangeChecks.toList,
    .mul rc.enable (.sub rc.enable (.const 1)) ∈ state.constraints.toList ∧
    rc.limbs.length = 3
  sliceInits : ∀ op ∈ state.sliceInits.toList,
    .mul op.enable (.sub op.enable (.const 1)) ∈ state.constraints.toList

theorem EnablesConstrained.empty [Field F] : EnablesConstrained ({} : BuildState F) :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem EnablesConstrained.of_pureStep [Field F] {s₁ s₂ : BuildState F}
    (hp : PureStep s₁ s₂) (h : EnablesConstrained s₁) : EnablesConstrained s₂ :=
  ⟨fun s hs => hp.constraints.subset (h.sends s (by rwa [← hp.sends])),
   fun m hm => hp.constraints.subset (h.memory m (by rwa [← hp.memory])),
   fun op hop => hp.constraints.subset (h.ramOps op (by rwa [← hp.ramOps])),
   fun chk hchk =>
     let ⟨hc, hl⟩ := h.tsChecks chk (by rwa [← hp.tsChecks])
     ⟨hp.constraints.subset hc, hl⟩,
   fun rc hrc =>
     let ⟨hc, hl⟩ := h.rangeChecks rc (by rwa [← hp.rangeChecks])
     ⟨hp.constraints.subset hc, hl⟩,
   fun op hop => hp.constraints.subset (h.sliceInits op (by rwa [← hp.sliceInits]))⟩

theorem emitRange48_enables [Field F] {enable val : ArithExpr F} {before after : BuildState F}
    (h : emitRange48 enable val before = .ok ((), after))
    (hbefore : EnablesConstrained before) : EnablesConstrained after := by
  simp only [emitRange48] at h
  obtain ⟨l0, s1, h1, r1⟩ := bind_ok.mp h
  obtain ⟨l1, s2, h2, r2⟩ := bind_ok.mp r1
  obtain ⟨l2, s3, h3, r3⟩ := bind_ok.mp r2
  obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
  obtain ⟨⟨⟩, s5, h5, h6⟩ := bind_ok.mp r4
  have hp13 := ((fresh_pure h1).trans (fresh_pure h2)).trans (fresh_pure h3)
  have he5 := ((hbefore.of_pureStep hp13).of_pureStep (boolean_pure h4)).of_pureStep (guarded_pure h5)
  have hbool4 : .mul enable (.sub enable (.const 1)) ∈ s4.constraints.toList := by
    simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
    subst s4; simp
  have hbool5 := (guarded_pure h5).constraints.subset hbool4
  simp only [emitRangeCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
  subst after
  refine ⟨he5.sends, he5.memory, he5.ramOps, he5.tsChecks, ?_, he5.sliceInits⟩
  intro rc hrc
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hrc
  rcases hrc with hrc | rfl
  · exact he5.rangeChecks rc hrc
  · exact ⟨hbool5, rfl⟩

mutual
  theorem lowerExpr_enables [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F} {enable curTs : ArithExpr F}
      {expr : MutExpr F} {res : Lowered F} {before after : BuildState F}
      (compiled : lowerExpr program function isMutable locals enable curTs expr before =
        .ok (res, after))
      (hbefore : EnablesConstrained before) : EnablesConstrained after := by
    cases expr with
    | literal _ =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled)
        exact hbefore
    | var name =>
        cases hf : locals.find? (·.1 == name) with
        | none => simp [lowerExpr, hf] at compiled
        | some pair =>
            obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr, hf] using compiled)
            exact hbefore
    | tuple items =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, hargs, fin⟩ := bind_ok.mp compiled
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        exact lowerArgs_enables hargs hbefore
    | construct name ctor args =>
        cases hf : program.enums.findEnum? name with
        | none => simp [lowerExpr, hf] at compiled
        | some defn =>
            cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
            | none => simp [lowerExpr, hf, hi] at compiled
            | some c =>
                simp only [lowerExpr, hf, hi] at compiled
                obtain ⟨_, _, hargs, r1⟩ := bind_ok.mp compiled
                split at r1
                · simp at r1
                · obtain ⟨_, _, hl, r3⟩ := bind_ok.mp r1
                  obtain ⟨_, rfl⟩ := getLayout_eq hl
                  split at r3
                  · simp at r3
                  · obtain ⟨rfl, rfl⟩ := pure_ok.mp r3
                    exact lowerArgs_enables hargs hbefore
    | project e idx =>
        simp only [lowerExpr] at compiled
        obtain ⟨v, _, he, r1⟩ := bind_ok.mp compiled
        rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | tuple tys =>
            dsimp only at r1
            obtain ⟨items, _, hs, r2⟩ := bind_ok.mp r1
            obtain ⟨rfl, _, _, _⟩ := splitValues_spec hs
            cases hp : items[idx]? with
            | none => simp [hp] at r2
            | some _ =>
                obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [hp] using r2)
                exact lowerExpr_enables he hbefore
    | letValue pat val body =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, _, h3, h4⟩ := bind_ok.mp r2
        obtain ⟨_, _, h5, fin⟩ := bind_ok.mp h4
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        exact lowerExpr_enables h5
          (((lowerExpr_enables h1 hbefore).of_pureStep (lowerPattern_pure h2)).of_pureStep
            (guarded_pure h3))
    | store operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨addr, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have he4 := (((lowerExpr_enables h1 hbefore).of_pureStep (fresh_pure h2)).of_pureStep
          (boolean_pure h3)).of_pureStep (validateValue_pure h4)
        have hbool3 : .mul enable (.sub enable (.const 1)) ∈ s3.constraints.toList := by
          simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
          subst s3; simp
        have hbool4 := (validateValue_pure h4).constraints.subset hbool3
        simp only [requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
        subst s5
        refine ⟨he4.sends, ?_, he4.ramOps, he4.tsChecks, he4.rangeChecks, he4.sliceInits⟩
        intro m hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact he4.memory m hm
        · exact hbool4
    | load operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨resV, s2, h2, r2⟩ := bind_ok.mp r1
                  obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
                  obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
                  obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  have he4 := (((lowerExpr_enables h1 hbefore).of_pureStep
                    (freshValue_pure h2)).of_pureStep (boolean_pure h3)).of_pureStep
                    (validateValue_pure h4)
                  have hbool3 : .mul enable (.sub enable (.const 1)) ∈ s3.constraints.toList := by
                    simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
                    subst s3; simp
                  have hbool4 := (validateValue_pure h4).constraints.subset hbool3
                  simp only [requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
                  subst s5
                  refine ⟨he4.sends, ?_, he4.ramOps, he4.tsChecks, he4.rangeChecks, he4.sliceInits⟩
                  intro m hm
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hm | rfl
                  · exact he4.memory m hm
                  · exact hbool4
    | alloc operand =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
          obtain ⟨addr, s2, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
          obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
          obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          have he4 := (((lowerExpr_enables h1 hbefore).of_pureStep (fresh_pure h2)).of_pureStep
            (boolean_pure h3)).of_pureStep (validateValue_pure h4)
          have hbool3 : .mul enable (.sub enable (.const 1)) ∈ s3.constraints.toList := by
            simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
            subst s3; simp
          have hbool4 := (validateValue_pure h4).constraints.subset hbool3
          simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
          subst s5
          refine ⟨he4.sends, he4.memory, ?_, he4.tsChecks, he4.rangeChecks, he4.sliceInits⟩
          intro op hop
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
          rcases hop with hop | rfl
          · exact he4.ramOps op hop
          · exact hbool4
    | read operand =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
          cases ty with
          | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
          | mutPtr target =>
              cases ws with
              | nil => simp at r1
              | cons addr ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨val, s2, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨tPrev, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨l0, s4, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨l1, s5, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨l2, s6, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, fin⟩ := bind_ok.mp r10
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    have hp26 : PureStep s1 s6 :=
                      ((((freshValue_pure h2).trans (fresh_pure h3)).trans (fresh_pure h4)).trans
                        (fresh_pure h5)).trans (fresh_pure h6)
                    have he7 := ((lowerExpr_enables h1 hbefore).of_pureStep hp26).of_pureStep
                      (boolean_pure h7)
                    have he9 := (he7.of_pureStep (validateValue_pure h8)).of_pureStep
                      (guarded_pure h9)
                    have hbool7 : .mul enable (.sub enable (.const 1)) ∈ s7.constraints.toList := by
                      simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                      subst s7; simp
                    have hbool9 := ((validateValue_pure h8).trans (guarded_pure h9)).constraints.subset hbool7
                    simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h10
                    simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                    subst s10; subst s11
                    refine ⟨he9.sends, he9.memory, ?_, ?_, he9.rangeChecks, he9.sliceInits⟩
                    · intro op hop
                      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                      rcases hop with hop | rfl
                      · exact he9.ramOps op hop
                      · exact hbool9
                    · intro chk hchk
                      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hchk
                      rcases hchk with hchk | rfl
                      · exact he9.tsChecks chk hchk
                      · exact ⟨hbool9, rfl⟩
    | write ptrExpr valExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
          cases ty with
          | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
          | mutPtr target =>
              cases ws with
              | nil => simp at r1
              | cons addr ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨vRes, s2, h2, r2⟩ := bind_ok.mp r1
                    split at r2
                    · simp at r2
                    · obtain ⟨oldVal, s3, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨tPrev, s4, h4, r4⟩ := bind_ok.mp r3
                      obtain ⟨l0, s5, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨l1, s6, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨l2, s7, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, fin⟩ := bind_ok.mp r11
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                      have he2 := lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)
                      have hp37 : PureStep s2 s7 :=
                        ((((freshValue_pure h3).trans (fresh_pure h4)).trans (fresh_pure h5)).trans
                          (fresh_pure h6)).trans (fresh_pure h7)
                      have he10 := (((he2.of_pureStep hp37).of_pureStep (boolean_pure h8)).of_pureStep
                        (validateValue_pure h9)).of_pureStep (guarded_pure h10)
                      have hbool8 : .mul enable (.sub enable (.const 1)) ∈ s8.constraints.toList := by
                        simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h8
                        subst s8; simp
                      have hbool10 := ((validateValue_pure h9).trans (guarded_pure h10)).constraints.subset hbool8
                      simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                      simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                      subst s11; subst s12
                      refine ⟨he10.sends, he10.memory, ?_, ?_, he10.rangeChecks, he10.sliceInits⟩
                      · intro op hop
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                        rcases hop with hop | rfl
                        · exact he10.ramOps op hop
                        · exact hbool10
                      · intro chk hchk
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hchk
                        rcases hchk with hchk | rfl
                        · exact he10.tsChecks chk hchk
                        · exact ⟨hbool10, rfl⟩
    | allocSlice initExpr lenExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨iRes, s1, h1, r1⟩ := bind_ok.mp compiled
          obtain ⟨lRes, s2, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨lenField, s3, h3, r3⟩ := bind_ok.mp r2
          obtain ⟨_, rfl⟩ := asField_ok h3
          obtain ⟨isZeroVar, s4, h4, r4⟩ := bind_ok.mp r3
          obtain ⟨nonEmptyVar, s5, h5, r5⟩ := bind_ok.mp r4
          obtain ⟨invLenVar, s6, h6, r6⟩ := bind_ok.mp r5
          obtain ⟨baseVar, s7, h7, r7⟩ := bind_ok.mp r6
          obtain ⟨tAfterVar, s8, h8, r8⟩ := bind_ok.mp r7
          obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
          obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
          obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
          obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
          obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
          obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
          obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
          obtain ⟨⟨⟩, s16, h16, r16⟩ := bind_ok.mp r15
          obtain ⟨⟨⟩, s17, h17, r17⟩ := bind_ok.mp r16
          obtain ⟨⟨⟩, s18, h18, r18⟩ := bind_ok.mp r17
          obtain ⟨⟨⟩, s19, h19, fin⟩ := bind_ok.mp r18
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          have he2 := lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)
          have hp2_14 : PureStep s2 s14 :=
            ((((((((((fresh_pure h4).trans (fresh_pure h5)).trans (fresh_pure h6)).trans
              (fresh_pure h7)).trans (fresh_pure h8)).trans (boolean_pure h9)).trans
              (validateValue_pure h10)).trans (boolean_pure h11)).trans (guarded_pure h12)).trans
              (constrain_pure h13)).trans (boolean_pure h14)
          have hp14_18 : PureStep s14 s18 :=
            (((constrain_pure h15).trans (constrain_pure h16)).trans
              (constrain_pure h17)).trans (constrain_pure h18)
          have he18 := he2.of_pureStep (hp2_14.trans hp14_18)
          have hbool14 :
              .mul (.var nonEmptyVar) (.sub (.var nonEmptyVar) (.const 1)) ∈ s14.constraints.toList := by
            simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
            subst s14; simp
          have hbool18 := hp14_18.constraints.subset hbool14
          simp only [emitSliceInit_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h19
          subst s19
          refine ⟨he18.sends, he18.memory, he18.ramOps, he18.tsChecks, he18.rangeChecks, ?_⟩
          intro op hop
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
          rcases hop with hop | rfl
          · exact he18.sliceInits op hop
          · exact hbool18
    | sliceLen sliceExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp r1
                    exact lowerExpr_enables h1 hbefore
    | sliceRead sliceExpr idxExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
          cases ty with
          | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
          | mutSlice target =>
              cases ws with
              | nil => simp at r1
              | cons base ws => cases ws with
                | nil => simp at r1
                | cons len ws => cases ws with
                  | cons => simp at r1
                  | nil =>
                      dsimp only at r1
                      obtain ⟨iRes, s2, h2, r2⟩ := bind_ok.mp r1
                      obtain ⟨idx, s3, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, rfl⟩ := asField_ok h3
                      obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
                      obtain ⟨⟨⟩, s5, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨val, s6, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨tPrev, s7, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨l0, s8, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨l1, s9, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨l2, s10, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                      obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                      obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                      obtain ⟨⟨⟩, s15, h15, fin⟩ := bind_ok.mp r14
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                      have he5 := emitRange48_enables h5
                        (emitRange48_enables h4 (lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)))
                      have hp5_10 : PureStep s5 s10 :=
                        ((((freshValue_pure h6).trans (fresh_pure h7)).trans (fresh_pure h8)).trans
                          (fresh_pure h9)).trans (fresh_pure h10)
                      have he13 := (((he5.of_pureStep hp5_10).of_pureStep (boolean_pure h11)).of_pureStep
                        (validateValue_pure h12)).of_pureStep (guarded_pure h13)
                      have hbool11 : .mul enable (.sub enable (.const 1)) ∈ s11.constraints.toList := by
                        simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                        subst s11; simp
                      have hbool13 := ((validateValue_pure h12).trans (guarded_pure h13)).constraints.subset hbool11
                      simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                      simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                      subst s14; subst s15
                      refine ⟨he13.sends, he13.memory, ?_, ?_, he13.rangeChecks, he13.sliceInits⟩
                      · intro op hop
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                        rcases hop with hop | rfl
                        · exact he13.ramOps op hop
                        · exact hbool13
                      · intro chk hchk
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hchk
                        rcases hchk with hchk | rfl
                        · exact he13.tsChecks chk hchk
                        · exact ⟨hbool13, rfl⟩
    | sliceWrite sliceExpr idxExpr valExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
          cases ty with
          | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
          | mutSlice target =>
              cases ws with
              | nil => simp at r1
              | cons base ws => cases ws with
                | nil => simp at r1
                | cons len ws => cases ws with
                  | cons => simp at r1
                  | nil =>
                      dsimp only at r1
                      obtain ⟨iRes, s2, h2, r2⟩ := bind_ok.mp r1
                      obtain ⟨idx, s3, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, rfl⟩ := asField_ok h3
                      obtain ⟨vRes, s4, h4, r4⟩ := bind_ok.mp r3
                      split at r4
                      · simp at r4
                      · obtain ⟨⟨⟩, s5, h5, r5⟩ := bind_ok.mp r4
                        obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
                        obtain ⟨oldVal, s7, h7, r7⟩ := bind_ok.mp r6
                        obtain ⟨tPrev, s8, h8, r8⟩ := bind_ok.mp r7
                        obtain ⟨l0, s9, h9, r9⟩ := bind_ok.mp r8
                        obtain ⟨l1, s10, h10, r10⟩ := bind_ok.mp r9
                        obtain ⟨l2, s11, h11, r11⟩ := bind_ok.mp r10
                        obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                        obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                        obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                        obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
                        obtain ⟨⟨⟩, s16, h16, fin⟩ := bind_ok.mp r15
                        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                        have he6 := emitRange48_enables h6
                          (emitRange48_enables h5
                            (lowerExpr_enables h4 (lowerExpr_enables h2 (lowerExpr_enables h1 hbefore))))
                        have hp6_11 : PureStep s6 s11 :=
                          ((((freshValue_pure h7).trans (fresh_pure h8)).trans (fresh_pure h9)).trans
                            (fresh_pure h10)).trans (fresh_pure h11)
                        have he14 := (((he6.of_pureStep hp6_11).of_pureStep (boolean_pure h12)).of_pureStep
                          (validateValue_pure h13)).of_pureStep (guarded_pure h14)
                        have hbool12 : .mul enable (.sub enable (.const 1)) ∈ s12.constraints.toList := by
                          simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                          subst s12; simp
                        have hbool14 := ((validateValue_pure h13).trans (guarded_pure h14)).constraints.subset hbool12
                        simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                        simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                        subst s15; subst s16
                        refine ⟨he14.sends, he14.memory, ?_, ?_, he14.rangeChecks, he14.sliceInits⟩
                        · intro op hop
                          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                          rcases hop with hop | rfl
                          · exact he14.ramOps op hop
                          · exact hbool14
                        · intro chk hchk
                          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hchk
                          rcases hchk with hchk | rfl
                          · exact he14.tsChecks chk hchk
                          · exact ⟨hbool14, rfl⟩
    | sliceSub sliceExpr startExpr newLenExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨stRes, s2, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨start, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨_, rfl⟩ := asField_ok h3
                    obtain ⟨nlRes, s4, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨newLen, s5, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨_, rfl⟩ := asField_ok h5
                    obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨_, s9, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨_, s10, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨_, s11, h11, r11⟩ := bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                    obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                    obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                    obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
                    obtain ⟨⟨⟩, s16, h16, fin⟩ := bind_ok.mp r15
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    have he8 := emitRange48_enables h8 (emitRange48_enables h7
                      (emitRange48_enables h6
                        (lowerExpr_enables h4 (lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)))))
                    have hp8_16 : PureStep s8 s16 :=
                      (((((((fresh_pure h9).trans (fresh_pure h10)).trans (fresh_pure h11)).trans
                        (boolean_pure h12)).trans (guarded_pure h13)).trans (guarded_pure h14)).trans
                        (guarded_pure h15)).trans (guarded_pure h16)
                    exact he8.of_pureStep hp8_16
    | neg e =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := asField_ok h2
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        exact lowerExpr_enables h1 hbefore
    | hint type key _ =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        split at r1
        · simp at r1
        · obtain ⟨_, _, h2, r3⟩ := bind_ok.mp r1
          obtain ⟨⟨⟩, _, h3, fin⟩ := bind_ok.mp r3
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          exact ((lowerExpr_enables h1 hbefore).of_pureStep (freshValue_pure h2)).of_pureStep
            (validateValue_pure h3)
    | assertEq _ left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        split at r2
        · simp at r2
        · obtain ⟨⟨⟩, _, h3, fin⟩ := bind_ok.mp r2
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          exact (lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)).of_pureStep
            (constrainValue_pure h3)
    | ptrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, _, _⟩
        cases t1 with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr target1 =>
            cases ws1 with
            | nil => simp at r1
            | cons a1 ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, _, _⟩
                  cases t2 with
                  | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                  | ptr target2 =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons a2 ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨_, _, h3, fin⟩ := bind_ok.mp r2
                              obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                              exact (lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)).of_pureStep
                                (equalIndicator_pure h3)
    | mutPtrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, _, _⟩
        cases t1 with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target1 =>
            cases ws1 with
            | nil => simp at r1
            | cons a1 ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, _, _⟩
                  cases t2 with
                  | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                  | mutPtr target2 =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons a2 ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨_, _, h3, fin⟩ := bind_ok.mp r2
                              obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                              exact (lowerExpr_enables h2 (lowerExpr_enables h1 hbefore)).of_pureStep
                                (equalIndicator_pure h3)
    | binary op left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := asField_ok h2
        obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨_, rfl⟩ := asField_ok h4
        cases op with
        | add | sub | mul =>
            obtain ⟨rfl, rfl⟩ := pure_ok.mp r4
            exact lowerExpr_enables h3 (lowerExpr_enables h1 hbefore)
        | div =>
            obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
            obtain ⟨⟨⟩, _, h6, fin⟩ := bind_ok.mp r5
            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
            exact ((lowerExpr_enables h3 (lowerExpr_enables h1 hbefore)).of_pureStep
              (fresh_pure h5)).of_pureStep (guarded_pure h6)
    | call name args =>
        cases hf : program.findSignature? name with
        | none => simp [lowerExpr, hf] at compiled
        | some callee =>
            simp only [lowerExpr, hf] at compiled
            split at compiled
            · simp at compiled
            · obtain ⟨_, s1, h1, r1⟩ := bind_ok.mp compiled
              split at r1
              · simp at r1
              · obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r1
                obtain ⟨⟨⟩, s3, h3, r4⟩ := bind_ok.mp r3
                obtain ⟨⟨⟩, s4, h4, r5⟩ := bind_ok.mp r4
                obtain ⟨⟨⟩, s5, h5, r6⟩ := bind_ok.mp r5
                have he5 := ((((lowerArgs_enables h1 hbefore).of_pureStep
                  (freshValue_pure h2)).of_pureStep (boolean_pure h3)).of_pureStep
                  (validateValues_pure h4)).of_pureStep (validateValue_pure h5)
                have hbool3 : .mul enable (.sub enable (.const 1)) ∈ s3.constraints.toList := by
                  simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
                  subst s3; simp
                have hbool5 := ((validateValues_pure h4).trans (validateValue_pure h5)).constraints.subset hbool3
                split at r6
                · obtain ⟨tAfter, s6, h6, r7⟩ := bind_ok.mp r6
                  obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  have he6 := he5.of_pureStep (fresh_pure h6)
                  have hbool6 := (fresh_pure h6).constraints.subset hbool5
                  simp only [emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                  subst s7
                  refine ⟨?_, he6.memory, he6.ramOps, he6.tsChecks, he6.rangeChecks, he6.sliceInits⟩
                  intro s hs
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hs
                  rcases hs with hs | rfl
                  · exact he6.sends s hs
                  · exact hbool6
                · obtain ⟨⟨⟩, s6, h6, fin⟩ := bind_ok.mp r6
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  simp only [emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
                  subst s6
                  refine ⟨?_, he5.memory, he5.ramOps, he5.tsChecks, he5.rangeChecks, he5.sliceInits⟩
                  intro s hs
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hs
                  rcases hs with hs | rfl
                  · exact he5.sends s hs
                  · exact hbool5
    | matchValue scrutinee arms =>
        simp only [lowerExpr] at compiled
        obtain ⟨⟨⟩, _, hc, r0⟩ := bind_ok.mp compiled
        obtain ⟨_, rfl⟩ := lift_eq_ok hc
        obtain ⟨_, _, ht, r1⟩ := bind_ok.mp r0
        obtain ⟨_, rfl⟩ := lift_eq_ok ht
        obtain ⟨_, _, h1, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, h2, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, _, h3, r4⟩ := bind_ok.mp r3
        have he3 := ((lowerExpr_enables h1 hbefore).of_pureStep (freshValue_pure h2)).of_pureStep
          (validateValue_pure h3)
        split at r4
        · obtain ⟨_, _, h4, r5⟩ := bind_ok.mp r4
          obtain ⟨_, _, h5, r6⟩ := bind_ok.mp r5
          obtain ⟨⟨⟩, _, h6, r7⟩ := bind_ok.mp r6
          obtain ⟨⟨⟩, _, h7, fin⟩ := bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          exact ((lowerArms_enables h5 (he3.of_pureStep (fresh_pure h4))).of_pureStep
            (excludePairs_pure h6)).of_pureStep (constrain_pure h7)
        · obtain ⟨_, _, h5, r6⟩ := bind_ok.mp r4
          obtain ⟨⟨⟩, _, h6, r7⟩ := bind_ok.mp r6
          obtain ⟨⟨⟩, _, h7, fin⟩ := bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          exact ((lowerArms_enables h5 he3).of_pureStep
            (excludePairs_pure h6)).of_pureStep (constrain_pure h7)
  termination_by sizeOf expr

  theorem lowerArgs_enables [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F} {enable curTs : ArithExpr F}
      {args : List (MutExpr F)} {res : List (Symbolic F) × ArithExpr F × List (MutEvent F)}
      {before after : BuildState F}
      (compiled : lowerArgs program function isMutable locals enable curTs args before =
        .ok (res, after))
      (hbefore : EnablesConstrained before) : EnablesConstrained after := by
    cases args with
    | nil =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
        exact hbefore
    | cons arg rest =>
        simp only [lowerArgs] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        exact lowerArgs_enables h2 (lowerExpr_enables h1 hbefore)
  termination_by sizeOf args

  theorem lowerArms_enables [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F}
      {scrutinee : Symbolic F} {scrutTs : ArithExpr F} {result : Symbolic F}
      {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
      {arms : List (MutPattern F × MutExpr F)}
      {res : List (ArithExpr F × List (MutEvent F))} {before after : BuildState F}
      (compiled : lowerArms program function isMutable locals scrutinee scrutTs result
        tJoinOpt remaining arms before = .ok (res, after))
      (hbefore : EnablesConstrained before) : EnablesConstrained after := by
    match arms with
    | [] =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
        exact hbefore
    | (pat, body) :: rest =>
        simp only [lowerArms] at compiled
        obtain ⟨⟨test, bindings⟩, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨selVar, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, _, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨bRes, s5, h5, r5⟩ := bind_ok.mp r4
        obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
        have hp14 := (((lowerPattern_pure h1).trans (fresh_pure h2)).trans
          (boolean_pure h3)).trans (constrain_pure h4)
        have he5 := lowerExpr_enables h5 (hbefore.of_pureStep hp14)
        have he6 := he5.of_pureStep (constrainValue_pure h6)
        have finish : ∀ {s7 : BuildState F},
            (if pat.irrefutable program.enums = true then
                pure [(.var selVar, bRes.events)]
             else do
                let restInfo ← lowerArms program function isMutable locals scrutinee scrutTs result
                  tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                pure ((.var selVar, bRes.events) :: restInfo) : Build F _) s7 = .ok (res, after) →
            EnablesConstrained s7 → EnablesConstrained after := by
          intro s7 hr7 he7
          split at hr7
          · obtain ⟨rfl, rfl⟩ := pure_ok.mp hr7
            exact he7
          · obtain ⟨_, _, h8, fin⟩ := bind_ok.mp hr7
            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
            exact lowerArms_enables h8 he7
        cases hopt : tJoinOpt with
        | none =>
            rw [hopt] at r6
            exact finish (by simpa [hopt] using r6) he6
        | some tJoin =>
            rw [hopt] at r6
            obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
            exact finish (by simpa [hopt] using r7) (he6.of_pureStep (guarded_pure h7))
  termination_by sizeOf arms
end

end Compiler

/-! ## 2. Compilation Stage Lemmas, Well-Formedness, Pure No-RAM, and Boolean Enables -/

theorem Compiler.lowerFunction_stages_mut [Field F] [DecidableEq F]
    {program : MutProgram F} {func : MutFunction F} {chip : MutChip F}
    (hmut : func.isMutable = true)
    (compiled : Compiler.lowerFunction program func = .ok chip) :
    ∃ inputs output tInVar s₁ s₂ s₃ s₄ s₅ lowered s₆ s₇,
      Compiler.freshValues program.enums (func.params.map Prod.snd) {} = .ok (inputs, s₁) ∧
      Compiler.freshValue program.enums func.result s₁ = .ok (output, s₂) ∧
      Compiler.fresh s₂ = .ok (tInVar, s₃) ∧
      Compiler.validateValues program.enums (.const 1)
        (inputs.map (MutWireValue.map ArithExpr.var)) s₃ = .ok ((), s₄) ∧
      Compiler.validateValue program.enums (.const 1) (output.map ArithExpr.var) s₄ = .ok ((), s₅) ∧
      Compiler.lowerExpr program func.name true
        ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var)))
        (.const 1) (.add (.var tInVar) (.const 1)) func.body s₅ = .ok (lowered, s₆) ∧
      Compiler.constrainValue (.const 1) (output.map ArithExpr.var) lowered.value s₆ = .ok ((), s₇) ∧
      chip = {
        name := func.name
        isMutable := true
        inputs := inputs
        output := output.map ArithExpr.var
        tIn := some tInVar
        tOut := some lowered.nextTs
        numVars := s₇.nextVar
        constraints := s₇.constraints.toList
        sends := s₇.sends.toList
        memory := s₇.memory.toList
        ramOps := s₇.ramOps.toList
        tsChecks := s₇.tsChecks.toList
        rangeChecks := s₇.rangeChecks.toList
        sliceInits := s₇.sliceInits.toList
        events := lowered.events
      } := by
  unfold Compiler.lowerFunction at compiled
  simp only [hmut, ↓reduceIte] at compiled
  obtain ⟨⟨⟨inputs0, output0, tInVar0, lowered0⟩, state0⟩, run, finished⟩ :=
    Aiur.except_bind_ok.mp compiled
  obtain rfl := Aiur.except_pure_ok.mp finished
  obtain ⟨inputs, s₁, h1, rest⟩ := Compiler.bind_ok.mp run
  obtain ⟨output, s₂, h2, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨tInVar, s₃, h3, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨⟨⟩, s₄, h4, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨⟨⟩, s₅, h5, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨lowered, s₆, h6, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨⟨⟩, s₇, h7, fin⟩ := Compiler.bind_ok.mp rest
  obtain ⟨hEq, rfl⟩ := Compiler.pure_ok.mp fin
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
    h1, h2, h3, h4, h5, h6, h7, rfl⟩

theorem Compiler.lowerFunction_stages_pure [Field F] [DecidableEq F]
    {program : MutProgram F} {func : MutFunction F} {chip : MutChip F}
    (hpure : func.isMutable = false)
    (compiled : Compiler.lowerFunction program func = .ok chip) :
    ∃ inputs output s₁ s₂ s₃ s₄ lowered s₅ s₆,
      Compiler.freshValues program.enums (func.params.map Prod.snd) {} = .ok (inputs, s₁) ∧
      Compiler.freshValue program.enums func.result s₁ = .ok (output, s₂) ∧
      Compiler.validateValues program.enums (.const 1)
        (inputs.map (MutWireValue.map ArithExpr.var)) s₂ = .ok ((), s₃) ∧
      Compiler.validateValue program.enums (.const 1) (output.map ArithExpr.var) s₃ = .ok ((), s₄) ∧
      Compiler.lowerExpr program func.name false
        ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var)))
        (.const 1) (.const 0) func.body s₄ = .ok (lowered, s₅) ∧
      Compiler.constrainValue (.const 1) (output.map ArithExpr.var) lowered.value s₅ = .ok ((), s₆) ∧
      chip = {
        name := func.name
        isMutable := false
        inputs := inputs
        output := output.map ArithExpr.var
        tIn := none
        tOut := none
        numVars := s₆.nextVar
        constraints := s₆.constraints.toList
        sends := s₆.sends.toList
        memory := s₆.memory.toList
        ramOps := s₆.ramOps.toList
        tsChecks := s₆.tsChecks.toList
        rangeChecks := s₆.rangeChecks.toList
        sliceInits := s₆.sliceInits.toList
        events := lowered.events
      } := by
  unfold Compiler.lowerFunction at compiled
  simp only [hpure, Bool.false_eq_true, ↓reduceIte] at compiled
  obtain ⟨⟨⟨inputs0, output0, lowered0⟩, state0⟩, run, finished⟩ :=
    Aiur.except_bind_ok.mp compiled
  obtain rfl := Aiur.except_pure_ok.mp finished
  obtain ⟨inputs, s₁, h1, rest⟩ := Compiler.bind_ok.mp run
  obtain ⟨output, s₂, h2, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨⟨⟩, s₃, h3, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨⟨⟩, s₄, h4, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨lowered, s₅, h5, rest⟩ := Compiler.bind_ok.mp rest
  obtain ⟨⟨⟩, s₆, h6, fin⟩ := Compiler.bind_ok.mp rest
  obtain ⟨hEq, rfl⟩ := Compiler.pure_ok.mp fin
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl⟩
  exact ⟨inputs, output, s₁, s₂, s₃, s₄, lowered, s₅, s₆, h1, h2, h3, h4, h5, h6, rfl⟩

theorem Compiler.lowerFunction_interface [Field F] [DecidableEq F]
    {program : MutProgram F} {func : MutFunction F} {chip : MutChip F}
    (compiled : Compiler.lowerFunction program func = .ok chip) :
    chip.name = func.name ∧ chip.isMutable = func.isMutable ∧
      chip.inputs.map MutWireValue.type = func.params.map Prod.snd ∧
      chip.output.type = func.result := by
  cases hm : func.isMutable with
  | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _, _, rfl⟩ :=
        lowerFunction_stages_mut hm compiled
      exact ⟨rfl, rfl, (freshValues_spec h1).2.2.1, (freshValue_spec h2).2.2.1⟩
  | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _, rfl⟩ :=
        lowerFunction_stages_pure hm compiled
      exact ⟨rfl, rfl, (freshValues_spec h1).2.2.1, (freshValue_spec h2).2.2.1⟩

theorem Compiler.lowerFunction_enables_constrained [Field F] [DecidableEq F]
    {program : MutProgram F} {func : MutFunction F} {chip : MutChip F}
    (compiled : Compiler.lowerFunction program func = .ok chip) :
    (∀ s ∈ chip.sends, .mul s.enable (.sub s.enable (.const 1)) ∈ chip.constraints) ∧
    (∀ m ∈ chip.memory, .mul m.enable (.sub m.enable (.const 1)) ∈ chip.constraints) ∧
    (∀ op ∈ chip.ramOps, .mul op.enable (.sub op.enable (.const 1)) ∈ chip.constraints) ∧
    (∀ chk ∈ chip.tsChecks,
      .mul chk.enable (.sub chk.enable (.const 1)) ∈ chip.constraints ∧
      chk.limbs.length = 3) ∧
    (∀ rc ∈ chip.rangeChecks,
      .mul rc.enable (.sub rc.enable (.const 1)) ∈ chip.constraints ∧
      rc.limbs.length = 3) ∧
    (∀ op ∈ chip.sliceInits,
      .mul op.enable (.sub op.enable (.const 1)) ∈ chip.constraints) := by
  cases hm : func.isMutable with
  | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :=
        lowerFunction_stages_mut hm compiled
      have h0 : EnablesConstrained ({} : BuildState F) := .empty
      have h5' := h0.of_pureStep
        (((((freshValues_pure h1).trans (freshValue_pure h2)).trans
          (fresh_pure h3)).trans (validateValues_pure h4)).trans (validateValue_pure h5))
      have h7' := (lowerExpr_enables h6 h5').of_pureStep (constrainValue_pure h7)
      exact ⟨h7'.sends, h7'.memory, h7'.ramOps, h7'.tsChecks, h7'.rangeChecks, h7'.sliceInits⟩
  | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩ :=
        lowerFunction_stages_pure hm compiled
      have h0 : EnablesConstrained ({} : BuildState F) := .empty
      have h4' := h0.of_pureStep
        ((((freshValues_pure h1).trans (freshValue_pure h2)).trans
          (validateValues_pure h3)).trans (validateValue_pure h4))
      have h6' := (lowerExpr_enables h5 h4').of_pureStep (constrainValue_pure h6)
      exact ⟨h6'.sends, h6'.memory, h6'.ramOps, h6'.tsChecks, h6'.rangeChecks, h6'.sliceInits⟩

theorem compile_stages [Field F] [DecidableEq F] {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system) :
    typecheck program = .ok () ∧ program.enums.tagsValid F = true ∧
      program.functions.mapM (Compiler.lowerFunction program) = .ok system.chips ∧
      checkMutChips [] system.chips = .ok () ∧
      system.enums = program.enums ∧ system.tables = program.tables ∧
      system.maps = program.maps ∧ system.noMemoize = program.noMemoize := by
  unfold compile at compiled
  obtain ⟨⟨⟩, checked, rest⟩ := Aiur.except_bind_ok.mp compiled
  have checked : typecheck program = .ok () := by
    cases h : typecheck program with
    | error _ => simp [h, Except.mapError] at checked
    | ok u => cases u; rfl
  obtain ⟨⟨⟩, tags, rest⟩ := Aiur.except_bind_ok.mp rest
  obtain ⟨chips, mapped, rest⟩ := Aiur.except_bind_ok.mp rest
  obtain ⟨⟨⟩, chipsOk, finished⟩ := Aiur.except_bind_ok.mp rest
  obtain rfl := Aiur.except_pure_ok.mp finished
  refine ⟨checked, ?_, mapped, chipsOk, rfl, rfl, rfl, rfl⟩
  apply (MutDeclarations.tagsValid_spec program.enums).mpr
  have each := Aiur.forIn_ok (items := program.enums) (action := checkMutEnumTags F) (by
    have combined := congrArg (fun r : Except MutCompileError PUnit => r >>= fun _ =>
      (pure () : Except MutCompileError Unit)) tags
    simpa only [bind, Except.bind, pure, Except.pure] using combined)
  intro decl member
  have accepted := each decl member
  unfold checkMutEnumTags at accepted
  split at accepted
  · assumption
  · cases accepted

theorem compile_noMemoize [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system) :
    system.noMemoize = program.noMemoize ∧
    ∀ chip ∈ system.chips,
      system.usesFixedActiveReceive chip = (chip.isMutable || program.noMemoize) := by
  have hnm := (compile_stages compiled).2.2.2.2.2.2.2
  exact ⟨hnm, fun chip _ => by simp [MutSystem.usesFixedActiveReceive,
    MutChip.usesFixedActiveReceive, hnm]⟩

private theorem forall₂_of_mapM_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (mapped : xs.mapM f = .ok ys) : List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => simp only [List.mapM_nil] at mapped; cases mapped; exact .nil
  | cons x xs ih =>
      cases hx : f x with
      | error _ => simp [hx] at mapped; cases mapped
      | ok y =>
          cases hxs : xs.mapM f with
          | error _ => simp [hx, hxs] at mapped; cases mapped
          | ok rest =>
              simp [hx, hxs] at mapped
              cases mapped
              exact .cons hx (ih hxs)

theorem compile_functions [Field F] [DecidableEq F] {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system) :
    List.Forall₂ (fun func chip => Compiler.lowerFunction program func = .ok chip)
      program.functions system.chips :=
  forall₂_of_mapM_ok (compile_stages compiled).2.2.1

private theorem forall₂_mem_right {R : α → β → Prop} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction hrel with
  | nil => cases hy
  | cons head _ ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, List.mem_cons_self, head⟩
      · obtain ⟨x, hx, hr⟩ := ih hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem compile_chip_lowered [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {chip : MutChip F} (hmem : chip ∈ system.chips) :
    ∃ func ∈ program.functions, Compiler.lowerFunction program func = .ok chip :=
  forall₂_mem_right (compile_functions compiled) hmem

private theorem checkMutChips_wellFormed {seen : List String} {chips : List (MutChip F)}
    (hok : checkMutChips seen chips = .ok ()) :
    ∀ chip ∈ chips, chip.wellFormed = true := by
  induction chips generalizing seen with
  | nil => intro _ h; cases h
  | cons chip chips ih =>
      simp only [checkMutChips] at hok
      split at hok
      · simp [bind, Except.bind] at hok
      · split at hok
        · simp [bind, Except.bind] at hok
        · rename_i hwf
          have hwf' : chip.wellFormed = true := by simpa using hwf
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hwf'
          · exact ih hok c hc

/-- Theorem 1 (`compile_wellFormed`): every compiled chip in `compile program = .ok system`
satisfies `chip.wellFormed = true` and `chip.activate.wellFormed = true`. -/
theorem compile_wellFormed [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {chip : MutChip F} (hmem : chip ∈ system.chips) :
    chip.wellFormed = true ∧ chip.activate.wellFormed = true := by
  have hwf := checkMutChips_wellFormed (compile_stages compiled).2.2.2.1 chip hmem
  exact ⟨hwf, MutChip.activate_wellFormed hwf⟩

/-- Theorem 4 (`compile_pure_no_ram`): every compiled pure chip (`c.isMutable = false`) has
`tIn = none`, `tOut = none`, `ramOps = []`, `tsChecks = []`, `sliceInits = []`, `events = []`,
and every send `s ∈ c.sends` has `s.timing = none`. -/
theorem compile_pure_no_ram [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {c : MutChip F} (hmem : c ∈ system.chips) (hpure : c.isMutable = false) :
    c.tIn = none ∧ c.tOut = none ∧ c.ramOps = [] ∧ c.tsChecks = [] ∧ c.sliceInits = [] ∧
      c.events = [] ∧ ∀ s ∈ c.sends, s.timing = none := by
  have hwf := (compile_wellFormed compiled hmem).1
  simp only [MutChip.wellFormed, hpure, Bool.and_eq_true, List.all_eq_true] at hwf
  have hmut := hwf.1.1.1.1.1.1.1.1.2
  cases htIn : c.tIn with
  | some _ => simp [htIn] at hmut
  | none =>
      cases htOut : c.tOut with
      | some _ => simp [htIn, htOut] at hmut
      | none =>
          simp only [htIn, htOut, Bool.and_eq_true, List.isEmpty_iff,
            List.all_eq_true, Option.isNone_iff_eq_none] at hmut
          exact ⟨rfl, rfl, hmut.1.1.1.1, hmut.1.1.1.2, hmut.1.1.2, hmut.1.2, hmut.2⟩

/-- Theorem 2 (`compile_enables_boolean`): on any row assignment satisfying `c.constraints`
of a compiled chip `c`, every send, ROM lookup, RAM op, timestamp check, 48-bit range check,
and `<SLICE_INIT:w>` enable evaluates to `0` or `1` (and every `TsRangeCheck` and
`Range48Check` has exactly 3 limbs). -/
theorem compile_enables_boolean [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {c : MutChip F} (hmem : c ∈ system.chips) {a : Var → F}
    (hsat : Satisfies c.constraints a) :
    (∀ s ∈ c.sends, s.enable.denote a = 0 ∨ s.enable.denote a = 1) ∧
    (∀ m ∈ c.memory, m.enable.denote a = 0 ∨ m.enable.denote a = 1) ∧
    (∀ op ∈ c.ramOps, op.enable.denote a = 0 ∨ op.enable.denote a = 1) ∧
    (∀ chk ∈ c.tsChecks, (chk.enable.denote a = 0 ∨ chk.enable.denote a = 1) ∧
      chk.limbs.length = 3) ∧
    (∀ rc ∈ c.rangeChecks, (rc.enable.denote a = 0 ∨ rc.enable.denote a = 1) ∧
      rc.limbs.length = 3) ∧
    (∀ op ∈ c.sliceInits, op.enable.denote a = 0 ∨ op.enable.denote a = 1) := by
  obtain ⟨func, _, hlow⟩ := compile_chip_lowered compiled hmem
  obtain ⟨hs, hm, hr, hts, hrc, hsi⟩ := Compiler.lowerFunction_enables_constrained hlow
  refine ⟨fun s h => Scalar.Circuit.selector_boolean (hsat _ (hs s h)),
    fun m h => Scalar.Circuit.selector_boolean (hsat _ (hm m h)),
    fun op h => Scalar.Circuit.selector_boolean (hsat _ (hr op h)),
    fun chk h => ⟨Scalar.Circuit.selector_boolean (hsat _ (hts chk h).1), (hts chk h).2⟩,
    fun rc h => ⟨Scalar.Circuit.selector_boolean (hsat _ (hrc rc h).1), (hrc rc h).2⟩,
    fun op h => Scalar.Circuit.selector_boolean (hsat _ (hsi op h))⟩

/-! ## 3. Telescoping Timing Bridge (`compile_mutable_validTiming`) -/

namespace Compiler

private theorem drop_append_of_prefix {xs ys zs : List α}
    (h1 : xs <+: ys) (h2 : ys <+: zs) :
    zs.drop xs.length = ys.drop xs.length ++ zs.drop ys.length := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  simp [List.append_assoc]

private theorem filterMap_active_mutCalls_append [Field F] [DecidableEq F]
    (a : Var → F) (xs ys : List (MutSend F)) :
    (xs ++ ys).filterMap (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) =
      xs.filterMap (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) ++
      ys.filterMap (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) :=
  List.filterMap_append

private theorem forIn_exclude_sat [Field F] (sel : ArithExpr F) (rest : List (ArithExpr F))
    {before after : BuildState F}
    (hfor : (forIn rest PUnit.unit (fun other _ => do
      constrain (.mul sel other)
      pure (ForInStep.yield PUnit.unit)) : Build F PUnit) before = .ok (PUnit.unit, after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
    ∀ other ∈ rest, sel.denote a * other.denote a = 0 := by
  induction rest generalizing before with
  | nil => intro _ h; cases h
  | cons head tail ih =>
      simp only [List.forIn_cons, StateT.bind, bind, Except.bind,
        StateT.pure, pure, Except.pure, constrain_apply] at hfor
      intro other hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have hp := forIn_exclude_pure sel tail hfor
        exact hsat (.mul sel other) (hp.constraints.subset (by simp))
      · exact ih hfor other hmem

private theorem excludePairs_pairwise [Field F] {selectors : List (ArithExpr F)}
    {before after : BuildState F}
    (compiled : excludePairs selectors before = .ok ((), after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
    (selectors.map (ArithExpr.denote a)).Pairwise (fun x y => x * y = 0) := by
  induction selectors generalizing before with
  | nil => simp
  | cons sel rest ih =>
      simp only [excludePairs] at compiled
      obtain ⟨⟨⟩, mid, hfor, hrest⟩ := bind_ok.mp compiled
      have hmidSat := (excludePairs_pure hrest).toMono.satisfies hsat
      refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
      intro y hy
      obtain ⟨other, hmem, rfl⟩ := List.mem_map.mp hy
      exact forIn_exclude_sat sel rest hfor hmidSat other hmem

private theorem perm_append_interleave {α : Type} {a₁ a₂ s₁ s₂ i₁ i₂ : List α}
    (h₁ : a₁.Perm (s₁ ++ i₁)) (h₂ : a₂.Perm (s₂ ++ i₂)) :
    (a₁ ++ a₂).Perm ((s₁ ++ s₂) ++ (i₁ ++ i₂)) := by
  refine (h₁.append h₂).trans ?_
  have h1 : (s₁ ++ i₁) ++ (s₂ ++ i₂) = s₁ ++ (i₁ ++ s₂) ++ i₂ := by simp [List.append_assoc]
  have h2 : (s₁ ++ (i₁ ++ s₂) ++ i₂).Perm (s₁ ++ (s₂ ++ i₁) ++ i₂) :=
    ((List.Perm.refl s₁).append List.perm_append_comm).append (List.Perm.refl i₂)
  have h3 : s₁ ++ (s₂ ++ i₁) ++ i₂ = (s₁ ++ s₂) ++ (i₁ ++ i₂) := by simp [List.append_assoc]
  rw [h1, ← h3]
  exact h2

private theorem filterMap_active_sliceInitClaims_append [Field F] [DecidableEq F]
    (a : Var → F) (xs ys : List (SliceInitOp F)) :
    (xs ++ ys).filterMap (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none) =
      xs.filterMap (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none) ++
      ys.filterMap (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none) :=
  List.filterMap_append

/-- Structural timing, active RAM op, active `<SLICE_INIT:w>` op, and active mutable send
invariant for `lowerExpr`. -/
structure ExprTimingInv [Field F] [DecidableEq F] (isMutable : Bool)
    (enable curTs : ArithExpr F) (res : Lowered F) (before after : BuildState F)
    (a : Var → F) : Prop where
  mono : StateMono before after
  validSteps : isMutable = true → enable.denote a = 1 →
    Telescoping.ValidSteps (curTs.denote a) (MutEvent.activeSteps a res.events) (res.nextTs.denote a)
  inactiveSteps : enable.denote a = 0 →
    MutEvent.activeSteps a res.events = [] ∧
    MutEvent.activeRamOps a res.events = [] ∧
    MutEvent.activeSliceInits a res.events = [] ∧
    MutEvent.activeEvents a res.events = [] ∧
    (∀ op ∈ after.ramOps.toList.drop before.ramOps.toList.length, op.enable.denote a = 0) ∧
    (∀ s ∈ after.sends.toList.drop before.sends.toList.length, s.enable.denote a = 0) ∧
    (∀ op ∈ after.sliceInits.toList.drop before.sliceInits.toList.length, op.enable.denote a = 0)
  ramOpsEq : isMutable = true → (enable.denote a = 0 ∨ enable.denote a = 1) →
    MutEvent.activeRamOps a res.events =
      (after.ramOps.toList.drop before.ramOps.toList.length).filter
        (fun op => decide (op.enable.denote a = 1))
  sliceInitsEq : isMutable = true → (enable.denote a = 0 ∨ enable.denote a = 1) →
    MutEvent.activeSliceInits a res.events =
      (after.sliceInits.toList.drop before.sliceInits.toList.length).filter
        (fun op => decide (op.enable.denote a = 1))
  mutCallsPerm : isMutable = true → (enable.denote a = 0 ∨ enable.denote a = 1) →
    ((MutEvent.activeSteps a res.events).filterMap Telescoping.MutStep.mutCall?).Perm
      ((after.sends.toList.drop before.sends.toList.length).filterMap
         (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) ++
       (after.sliceInits.toList.drop before.sliceInits.toList.length).filterMap
         (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none))

private theorem exprTimingInv_pureStep [Field F] [DecidableEq F]
    {isMutable : Bool} {enable curTs : ArithExpr F} {res : Lowered F}
    {s₁ s₂ s₃ : BuildState F} {a : Var → F}
    (h : ExprTimingInv isMutable enable curTs res s₁ s₂ a)
    (hp : PureStep s₂ s₃) : ExprTimingInv isMutable enable curTs res s₁ s₃ a := by
  refine ⟨h.mono.trans hp.toMono, h.validSteps, ?_, ?_, ?_, ?_⟩
  · intro hz
    have hi := h.inactiveSteps hz
    rw [hp.ramOps, hp.sends, hp.sliceInits]
    exact hi
  · intro hm hb
    rw [hp.ramOps]
    exact h.ramOpsEq hm hb
  · intro hm hb
    rw [hp.sliceInits]
    exact h.sliceInitsEq hm hb
  · intro hm hb
    rw [hp.sends, hp.sliceInits]
    exact h.mutCallsPerm hm hb

private theorem exprTimingInv_range48 [Field F] [DecidableEq F]
    {isMutable : Bool} {enable curTs val : ArithExpr F} {res : Lowered F}
    {s₁ s₂ s₃ : BuildState F} {a : Var → F}
    (h : ExprTimingInv isMutable enable curTs res s₁ s₂ a)
    (hr : emitRange48 enable val s₂ = .ok ((), s₃)) :
    ExprTimingInv isMutable enable curTs res s₁ s₃ a := by
  obtain ⟨hmono, hsends, _, hram, _, hsi⟩ := emitRange48_mono hr
  refine ⟨h.mono.trans hmono, h.validSteps, ?_, ?_, ?_, ?_⟩
  · intro hz
    have hi := h.inactiveSteps hz
    rw [hram, hsends, hsi]
    exact hi
  · intro hm hb
    rw [hram]
    exact h.ramOpsEq hm hb
  · intro hm hb
    rw [hsi]
    exact h.sliceInitsEq hm hb
  · intro hm hb
    rw [hsends, hsi]
    exact h.mutCallsPerm hm hb

private theorem exprTimingInv_purePrefix [Field F] [DecidableEq F]
    {isMutable : Bool} {enable curTs : ArithExpr F} {res : Lowered F}
    {s₁ s₂ s₃ : BuildState F} {a : Var → F}
    (hp : PureStep s₁ s₂)
    (h : ExprTimingInv isMutable enable curTs res s₂ s₃ a) :
    ExprTimingInv isMutable enable curTs res s₁ s₃ a := by
  refine ⟨hp.toMono.trans h.mono, h.validSteps, ?_, ?_, ?_, ?_⟩
  · intro hz
    have hi := h.inactiveSteps hz
    rw [← hp.ramOps, ← hp.sends, ← hp.sliceInits]
    exact hi
  · intro hm hb
    rw [← hp.ramOps]
    exact h.ramOpsEq hm hb
  · intro hm hb
    rw [← hp.sliceInits]
    exact h.sliceInitsEq hm hb
  · intro hm hb
    rw [← hp.sends, ← hp.sliceInits]
    exact h.mutCallsPerm hm hb

private theorem exprTimingInv_noop [Field F] [DecidableEq F]
    {isMutable : Bool} {enable curTs : ArithExpr F} {v : Symbolic F}
    {s : BuildState F} {a : Var → F} :
    ExprTimingInv isMutable enable curTs ⟨v, curTs, []⟩ s s a := by
  refine ⟨.refl s, fun _ _ => by simp [Telescoping.ValidSteps],
    fun _ => ⟨by simp, by simp, by simp, by simp,
      by simp [array_drop_size_toList], by simp [array_drop_size_toList],
      by simp [array_drop_size_toList]⟩,
    fun _ _ => by simp [array_drop_size_toList],
    fun _ _ => by simp [array_drop_size_toList],
    fun _ _ => by simp [array_drop_size_toList]⟩

private theorem exprTimingInv_seq [Field F] [DecidableEq F]
    {isMutable : Bool} {enable t₀ t₁ t₂ : ArithExpr F}
    {v₁ v₂ vOut : Symbolic F} {evs₁ evs₂ : List (MutEvent F)}
    {s₀ s₁ s₂ : BuildState F} {a : Var → F}
    (h₁ : ExprTimingInv isMutable enable t₀ ⟨v₁, t₁, evs₁⟩ s₀ s₁ a)
    (h₂ : ExprTimingInv isMutable enable t₁ ⟨v₂, t₂, evs₂⟩ s₁ s₂ a) :
    ExprTimingInv isMutable enable t₀ ⟨vOut, t₂, evs₁ ++ evs₂⟩ s₀ s₂ a := by
  have hramSplit := drop_append_of_prefix h₁.mono.ramOps h₂.mono.ramOps
  have hsendSplit := drop_append_of_prefix h₁.mono.sends h₂.mono.sends
  have hsiSplit := drop_append_of_prefix h₁.mono.sliceInits h₂.mono.sliceInits
  refine ⟨h₁.mono.trans h₂.mono, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm hact
    rw [MutEvent.activeSteps_append]
    exact validSteps_append (h₁.validSteps hm hact) (h₂.validSteps hm hact)
  · intro hz
    obtain ⟨hs1, hr1, hsi1, he1, hro1, hso1, hsio1⟩ := h₁.inactiveSteps hz
    obtain ⟨hs2, hr2, hsi2, he2, hro2, hso2, hsio2⟩ := h₂.inactiveSteps hz
    refine ⟨by simp [MutEvent.activeSteps_append, hs1, hs2],
      by simp [MutEvent.activeRamOps_append, hr1, hr2],
      by simp [MutEvent.activeSliceInits_append, hsi1, hsi2],
      by simp [MutEvent.activeEvents_append, he1, he2], ?_, ?_, ?_⟩
    · intro op hop
      rw [hramSplit, List.mem_append] at hop
      rcases hop with hop | hop
      · exact hro1 op hop
      · exact hro2 op hop
    · intro s hs
      rw [hsendSplit, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hso1 s hs
      · exact hso2 s hs
    · intro op hop
      rw [hsiSplit, List.mem_append] at hop
      rcases hop with hop | hop
      · exact hsio1 op hop
      · exact hsio2 op hop
  · intro hm hb
    rw [MutEvent.activeRamOps_append, hramSplit, List.filter_append,
      h₁.ramOpsEq hm hb, h₂.ramOpsEq hm hb]
  · intro hm hb
    rw [MutEvent.activeSliceInits_append, hsiSplit, List.filter_append,
      h₁.sliceInitsEq hm hb, h₂.sliceInitsEq hm hb]
  · intro hm hb
    rw [MutEvent.activeSteps_append, List.filterMap_append, hsendSplit, hsiSplit,
      filterMap_active_mutCalls_append, filterMap_active_sliceInitClaims_append]
    exact perm_append_interleave (h₁.mutCallsPerm hm hb) (h₂.mutCallsPerm hm hb)

private theorem exprTimingInv_ramAppend [Field F] [DecidableEq F]
    {enable curTs : ArithExpr F} {v₁ vOut : Symbolic F} {evs₁ : List (MutEvent F)}
    {op : RamOp F} {s₀ s₁ s₂ : BuildState F} {a : Var → F}
    (h₁ : ExprTimingInv true enable curTs ⟨v₁, op.curTs, evs₁⟩ s₀ s₁ a)
    (hen : op.enable = enable)
    (hs2 : s₂ = { s₁ with ramOps := s₁.ramOps.push op }) :
    ExprTimingInv true enable curTs ⟨vOut, .add op.curTs (.const 1), evs₁ ++ [.ram op]⟩ s₀ s₂ a := by
  subst hs2
  have hmono2 : StateMono s₁ { s₁ with ramOps := s₁.ramOps.push op } :=
    ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
     ⟨[op], by simp⟩, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  have hramSplit := drop_append_of_prefix h₁.mono.ramOps hmono2.ramOps
  have hdrop1 : (s₁.ramOps.push op).toList.drop s₁.ramOps.toList.length = [op] := by simp
  refine ⟨h₁.mono.trans hmono2, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hact
    rw [MutEvent.activeSteps_append]
    apply validSteps_append (h₁.validSteps rfl hact)
    simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil, List.append_nil,
      MutEvent.activeStepsOf, hen, hact, ↓reduceIte]
    exact ⟨rfl, by simp [Telescoping.ValidSteps, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]⟩
  · intro hz
    obtain ⟨hs1, hr1, hsi1, he1, hro1, hso1, hsio1⟩ := h₁.inactiveSteps hz
    refine ⟨by simp [MutEvent.activeSteps_append, hs1, MutEvent.activeStepsOf, hen, hz],
      by simp [MutEvent.activeRamOps_append, hr1, MutEvent.activeRamOpsOf, hen, hz],
      by simp [MutEvent.activeSliceInits_append, hsi1, MutEvent.activeSliceInitsOf],
      by simp [MutEvent.activeEvents_append, he1, MutEvent.activeEventsOf, hen, hz], ?_, hso1, hsio1⟩
    intro op' hop'
    rw [hramSplit, hdrop1, List.mem_append, List.mem_singleton] at hop'
    rcases hop' with hop' | rfl
    · exact hro1 op' hop'
    · simp [hen, hz]
  · intro _ hb
    rw [MutEvent.activeRamOps_append, hramSplit, hdrop1, List.filter_append,
      h₁.ramOpsEq rfl hb]
    simp only [MutEvent.activeRamOps_cons, MutEvent.activeRamOps_nil, List.append_nil,
      MutEvent.activeRamOpsOf, List.filter_cons, List.filter_nil, hen]
    rcases hb with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro _ hb
    rw [MutEvent.activeSliceInits_append, h₁.sliceInitsEq rfl hb]
    simp [MutEvent.activeSliceInitsOf]
  · intro _ hb
    rw [MutEvent.activeSteps_append, List.filterMap_append]
    have hnone : (MutEvent.activeSteps a [.ram op]).filterMap Telescoping.MutStep.mutCall? = [] := by
      simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil, List.append_nil,
        MutEvent.activeStepsOf]
      split <;> simp [Telescoping.MutStep.mutCall?]
    rw [hnone, List.append_nil]
    exact h₁.mutCallsPerm rfl hb

private theorem exprTimingInv_sliceInitAppend [Field F] [DecidableEq F]
    {enable curTs : ArithExpr F} {v₁ vOut : Symbolic F} {evs₁ : List (MutEvent F)}
    {op : SliceInitOp F} {isZeroVar nonEmptyVar tAfterVar : Var}
    {s₀ s₁ s₂ : BuildState F} {a : Var → F}
    (h₁ : ExprTimingInv true enable curTs ⟨v₁, op.tIn, evs₁⟩ s₀ s₁ a)
    (htOut : op.tOut = .var tAfterVar)
    (hen : op.enable = .var nonEmptyVar)
    (hisZeroBool : a isZeroVar = 0 ∨ a isZeroVar = 1)
    (hnonEmptyEq : a nonEmptyVar = enable.denote a * (1 - a isZeroVar))
    (hzeroTs : (enable.denote a - a nonEmptyVar) * (a tAfterVar - op.tIn.denote a) = 0)
    (hs2 : s₂ = { s₁ with sliceInits := s₁.sliceInits.push op }) :
    ExprTimingInv true enable curTs ⟨vOut, .var tAfterVar, evs₁ ++ [.sliceInit op]⟩ s₀ s₂ a := by
  subst hs2
  have hmono2 : StateMono s₁ { s₁ with sliceInits := s₁.sliceInits.push op } :=
    ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
     List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, ⟨[op], by simp⟩⟩
  have hsiSplit := drop_append_of_prefix h₁.mono.sliceInits hmono2.sliceInits
  have hdrop1 : (s₁.sliceInits.push op).toList.drop s₁.sliceInits.toList.length = [op] := by simp
  have hopEn : op.enable.denote a = a nonEmptyVar := by
    simp [hen, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
  refine ⟨h₁.mono.trans hmono2, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hact
    rw [MutEvent.activeSteps_append]
    apply validSteps_append (h₁.validSteps rfl hact)
    rcases hisZeroBool with hz0 | hz1
    · have hne1 : a nonEmptyVar = 1 := by rw [hnonEmptyEq, hact, hz0]; ring
      simp [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil,
        MutEvent.activeStepsOf, hopEn, hne1, SliceInitOp.callClaim, htOut,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, Telescoping.ValidSteps]
    · have hne0 : a nonEmptyVar = 0 := by rw [hnonEmptyEq, hact, hz1]; ring
      have htsEq : a tAfterVar = op.tIn.denote a := by
        rw [hact, hne0, sub_zero, one_mul] at hzeroTs
        exact sub_eq_zero.mp hzeroTs
      simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil, List.append_nil,
        MutEvent.activeStepsOf, hopEn, hne0, ne_eq, not_true_eq_false, ↓reduceIte,
        Telescoping.ValidSteps, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, htsEq]
  · intro hz
    have hne0 : a nonEmptyVar = 0 := by rw [hnonEmptyEq, hz, zero_mul]
    obtain ⟨hs1, hr1, hsi1, he1, hro1, hso1, hsio1⟩ := h₁.inactiveSteps hz
    refine ⟨by simp [MutEvent.activeSteps_append, hs1, MutEvent.activeStepsOf, hopEn, hne0],
      by simp [MutEvent.activeRamOps_append, hr1, MutEvent.activeRamOpsOf],
      by simp [MutEvent.activeSliceInits_append, hsi1, MutEvent.activeSliceInitsOf, hopEn, hne0],
      by simp [MutEvent.activeEvents_append, he1, MutEvent.activeEventsOf, hopEn, hne0],
      hro1, hso1, ?_⟩
    intro op' hop'
    rw [hsiSplit, hdrop1, List.mem_append, List.mem_singleton] at hop'
    rcases hop' with hop' | rfl
    · exact hsio1 op' hop'
    · rw [hopEn, hne0]
  · intro _ hb
    rw [MutEvent.activeRamOps_append, h₁.ramOpsEq rfl hb]
    simp [MutEvent.activeRamOpsOf]
  · intro _ hb
    rw [MutEvent.activeSliceInits_append, hsiSplit, hdrop1, List.filter_append,
      h₁.sliceInitsEq rfl hb]
    have hboolNe : a nonEmptyVar = 0 ∨ a nonEmptyVar = 1 := by
      rcases hb with h0 | h1
      · left; rw [hnonEmptyEq, h0, zero_mul]
      · rcases hisZeroBool with hz0 | hz1
        · right; rw [hnonEmptyEq, h1, hz0]; ring
        · left; rw [hnonEmptyEq, h1, hz1]; ring
    simp only [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInits_nil, List.append_nil,
      MutEvent.activeSliceInitsOf, List.filter_cons, List.filter_nil, hopEn]
    rcases hboolNe with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro _ hb
    rw [MutEvent.activeSteps_append, List.filterMap_append, hsiSplit, hdrop1,
      filterMap_active_sliceInitClaims_append, ← List.append_assoc]
    have hboolNe : a nonEmptyVar = 0 ∨ a nonEmptyVar = 1 := by
      rcases hb with h0 | h1
      · left; rw [hnonEmptyEq, h0, zero_mul]
      · rcases hisZeroBool with hz0 | hz1
        · right; rw [hnonEmptyEq, h1, hz0]; ring
        · left; rw [hnonEmptyEq, h1, hz1]; ring
    have hstepEq :
        (MutEvent.activeSteps a [.sliceInit op]).filterMap Telescoping.MutStep.mutCall? =
        [op].filterMap (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none) := by
      simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil, List.append_nil,
        MutEvent.activeStepsOf, List.filterMap_cons, List.filterMap_nil, hopEn]
      rcases hboolNe with h0 | h1
      · simp [h0]
      · simp [h1, Telescoping.MutStep.mutCall?]
    rw [hstepEq]
    exact (h₁.mutCallsPerm rfl hb).append (List.Perm.refl _)

mutual
  /-- Mutual timing, active RAM ops, and active mutable sends theorem for `lowerExpr`. -/
  theorem lowerExpr_timing [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F} {enable curTs : ArithExpr F}
      {expr : MutExpr F} {res : Lowered F} {before after : BuildState F}
      (compiled : lowerExpr program function isMutable locals enable curTs expr before =
        .ok (res, after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
      ExprTimingInv isMutable enable curTs res before after a := by
    cases expr with
    | literal _ =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled)
        exact exprTimingInv_noop
    | var name =>
        cases hf : locals.find? (·.1 == name) with
        | none => simp [lowerExpr, hf] at compiled
        | some pair =>
            obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr, hf] using compiled)
            exact exprTimingInv_noop
    | tuple items =>
        simp only [lowerExpr] at compiled
        obtain ⟨⟨vals, ts', evs⟩, _, hargs, fin⟩ := bind_ok.mp compiled
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have h := lowerArgs_timing hargs hsat
        exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq, h.sliceInitsEq, h.mutCallsPerm⟩
    | construct name ctor args =>
        cases hf : program.enums.findEnum? name with
        | none => simp [lowerExpr, hf] at compiled
        | some defn =>
            cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
            | none => simp [lowerExpr, hf, hi] at compiled
            | some c =>
                simp only [lowerExpr, hf, hi] at compiled
                obtain ⟨⟨vals, ts', evs⟩, _, hargs, r1⟩ := bind_ok.mp compiled
                split at r1
                · simp at r1
                · obtain ⟨_, _, hl, r3⟩ := bind_ok.mp r1
                  obtain ⟨_, rfl⟩ := getLayout_eq hl
                  split at r3
                  · simp at r3
                  · obtain ⟨rfl, rfl⟩ := pure_ok.mp r3
                    have h := lowerArgs_timing hargs hsat
                    exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq, h.sliceInitsEq, h.mutCallsPerm⟩
    | project e idx =>
        simp only [lowerExpr] at compiled
        obtain ⟨v, _, he, r1⟩ := bind_ok.mp compiled
        rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | tuple tys =>
            dsimp only at r1
            obtain ⟨items, _, hs, r2⟩ := bind_ok.mp r1
            obtain ⟨rfl, _, _, _⟩ := splitValues_spec hs
            cases hp : items[idx]? with
            | none => simp [hp] at r2
            | some _ =>
                obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [hp] using r2)
                have h := lowerExpr_timing he hsat
                exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq, h.sliceInitsEq, h.mutCallsPerm⟩
    | letValue pat val body =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨⟨test, bindings⟩, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨bRes, s4, h4, fin⟩ := bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have hb := lowerExpr_timing h4 hsat
        have hs3Sat := hb.mono.satisfies hsat
        have hp13 := (lowerPattern_pure h2).trans (guarded_pure h3)
        have hs1Sat := hp13.toMono.satisfies hs3Sat
        have hv := lowerExpr_timing h1 hs1Sat
        exact exprTimingInv_seq (exprTimingInv_pureStep hv hp13) hb
    | store operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨addr, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        simp only [requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
        subst s5
        have hp14 := ((fresh_pure h2).trans (boolean_pure h3)).trans (validateValue_pure h4)
        have hv := exprTimingInv_pureStep (lowerExpr_timing h1 (hp14.toMono.satisfies hsat)) hp14
        have hmono5 : StateMono s4 { s4 with memory := s4.memory.push ⟨.var addr, vRes.value, enable⟩ } :=
          ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, ⟨[⟨.var addr, vRes.value, enable⟩], by simp⟩,
           List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
        exact ⟨hv.mono.trans hmono5, hv.validSteps, hv.inactiveSteps, hv.ramOpsEq,
          hv.sliceInitsEq, hv.mutCallsPerm⟩
    | load operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨resV, s2, h2, r2⟩ := bind_ok.mp r1
                  obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
                  obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
                  obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  simp only [requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
                  subst s5
                  have hp14 := ((freshValue_pure h2).trans (boolean_pure h3)).trans (validateValue_pure h4)
                  have hv := exprTimingInv_pureStep (lowerExpr_timing h1 (hp14.toMono.satisfies hsat)) hp14
                  have hmono5 : StateMono s4
                      { s4 with memory := s4.memory.push ⟨addr, resV.map ArithExpr.var, enable⟩ } :=
                    ⟨le_rfl, List.prefix_refl _, List.prefix_refl _,
                     ⟨[⟨addr, resV.map ArithExpr.var, enable⟩], by simp⟩,
                     List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
                  exact ⟨hv.mono.trans hmono5, hv.validSteps, hv.inactiveSteps, hv.ramOpsEq,
                    hv.sliceInitsEq, hv.mutCallsPerm⟩
    | alloc operand =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · rename_i hm
          have hmut : isMutable = true := by simpa using hm
          subst hmut
          obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
          obtain ⟨addr, s2, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
          obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
          obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
          have hp14 := ((fresh_pure h2).trans (boolean_pure h3)).trans (validateValue_pure h4)
          have hs4Sat : Satisfies s4.constraints.toList a := by rw [← h5] at hsat; exact hsat
          have hv := exprTimingInv_pureStep (lowerExpr_timing h1 (hp14.toMono.satisfies hs4Sat)) hp14
          exact exprTimingInv_ramAppend hv rfl h5.symm
    | read operand =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · rename_i hm
          have hmut : isMutable = true := by simpa using hm
          subst hmut
          obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
          cases ty with
          | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
          | mutPtr target =>
              cases ws with
              | nil => simp at r1
              | cons addr ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨val, s2, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨tPrev, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨l0, s4, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨l1, s5, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨l2, s6, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, fin⟩ := bind_ok.mp r10
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h10
                    simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                    have hp19 := (((((((freshValue_pure h2).trans (fresh_pure h3)).trans
                      (fresh_pure h4)).trans (fresh_pure h5)).trans (fresh_pure h6)).trans
                      (boolean_pure h7)).trans (validateValue_pure h8)).trans (guarded_pure h9)
                    have hs9Sat : Satisfies s9.constraints.toList a := by
                      rw [← h11, ← h10] at hsat; exact hsat
                    have hv9 := exprTimingInv_pureStep
                      (lowerExpr_timing h1 (hp19.toMono.satisfies hs9Sat)) hp19
                    have hmono10 : StateMono s9 s10 := by
                      rw [← h10]
                      exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                        List.prefix_refl _, ⟨[⟨ts, .var tPrev, [l0, l1, l2], enable⟩], by simp⟩,
                        List.prefix_refl _, List.prefix_refl _⟩
                    have hv10 : ExprTimingInv true enable curTs ⟨⟨.mutPtr target, [addr]⟩, ts, evs⟩
                        before s10 a := by
                      refine ⟨hv9.mono.trans hmono10, hv9.validSteps, ?_, ?_, ?_, ?_⟩
                      · rw [← h10]; exact hv9.inactiveSteps
                      · rw [← h10]; exact hv9.ramOpsEq
                      · rw [← h10]; exact hv9.sliceInitsEq
                      · rw [← h10]; exact hv9.mutCallsPerm
                    exact exprTimingInv_ramAppend hv10 rfl h11.symm
    | write ptrExpr valExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · rename_i hm
          have hmut : isMutable = true := by simpa using hm
          subst hmut
          obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
          cases ty with
          | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
          | mutPtr target =>
              cases ws with
              | nil => simp at r1
              | cons addr ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨vRes, s2, h2, r2⟩ := bind_ok.mp r1
                    split at r2
                    · simp at r2
                    · obtain ⟨oldVal, s3, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨tPrev, s4, h4, r4⟩ := bind_ok.mp r3
                      obtain ⟨l0, s5, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨l1, s6, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨l2, s7, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, fin⟩ := bind_ok.mp r11
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                      simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                      simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                      have hp210 := (((((((freshValue_pure h3).trans (fresh_pure h4)).trans
                        (fresh_pure h5)).trans (fresh_pure h6)).trans (fresh_pure h7)).trans
                        (boolean_pure h8)).trans (validateValue_pure h9)).trans (guarded_pure h10)
                      have hs10Sat : Satisfies s10.constraints.toList a := by
                        rw [← h12, ← h11] at hsat; exact hsat
                      have hs2Sat := hp210.toMono.satisfies hs10Sat
                      have hv2 := lowerExpr_timing h2 hs2Sat
                      have hv1 := lowerExpr_timing h1 (hv2.mono.satisfies hs2Sat)
                      have hvSeq : ExprTimingInv true enable curTs
                          ⟨vRes.value, vRes.nextTs, evs1 ++ vRes.events⟩ before s2 a :=
                        exprTimingInv_seq hv1 hv2
                      have hv10 := exprTimingInv_pureStep hvSeq hp210
                      have hmono11 : StateMono s10 s11 := by
                        rw [← h11]
                        exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                          List.prefix_refl _, ⟨[⟨vRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩], by simp⟩,
                          List.prefix_refl _, List.prefix_refl _⟩
                      have hv11 : ExprTimingInv true enable curTs
                          ⟨vRes.value, vRes.nextTs, evs1 ++ vRes.events⟩ before s11 a := by
                        refine ⟨hv10.mono.trans hmono11, hv10.validSteps, ?_, ?_, ?_, ?_⟩
                        · rw [← h11]; exact hv10.inactiveSteps
                        · rw [← h11]; exact hv10.ramOpsEq
                        · rw [← h11]; exact hv10.sliceInitsEq
                        · rw [← h11]; exact hv10.mutCallsPerm
                      exact exprTimingInv_ramAppend hv11 rfl h12.symm
    | allocSlice initExpr lenExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · rename_i hm
          have hmut : isMutable = true := by simpa using hm
          subst hmut
          obtain ⟨iRes, s1, h1, r1⟩ := bind_ok.mp compiled
          obtain ⟨lRes, s2, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨lenField, s3, h3, r3⟩ := bind_ok.mp r2
          obtain ⟨_, rfl⟩ := asField_ok h3
          obtain ⟨isZeroVar, s4, h4, r4⟩ := bind_ok.mp r3
          obtain ⟨nonEmptyVar, s5, h5, r5⟩ := bind_ok.mp r4
          obtain ⟨invLenVar, s6, h6, r6⟩ := bind_ok.mp r5
          obtain ⟨baseVar, s7, h7, r7⟩ := bind_ok.mp r6
          obtain ⟨tAfterVar, s8, h8, r8⟩ := bind_ok.mp r7
          obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
          obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
          obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
          obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
          obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
          obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
          obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
          obtain ⟨⟨⟩, s16, h16, r16⟩ := bind_ok.mp r15
          obtain ⟨⟨⟩, s17, h17, r17⟩ := bind_ok.mp r16
          obtain ⟨⟨⟩, s18, h18, r18⟩ := bind_ok.mp r17
          obtain ⟨⟨⟩, s19, h19, fin⟩ := bind_ok.mp r18
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          simp only [emitSliceInit_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h19
          have hp2_11 : PureStep s2 s11 :=
            (((((((fresh_pure h4).trans (fresh_pure h5)).trans (fresh_pure h6)).trans
              (fresh_pure h7)).trans (fresh_pure h8)).trans (boolean_pure h9)).trans
              (validateValue_pure h10)).trans (boolean_pure h11)
          have hp11_13 : PureStep s11 s13 := (guarded_pure h12).trans (constrain_pure h13)
          have hp13_17 : PureStep s13 s17 :=
            (((boolean_pure h14).trans (constrain_pure h15)).trans (constrain_pure h16)).trans
              (constrain_pure h17)
          have hp17_18 : PureStep s17 s18 := constrain_pure h18
          have hp2_18 : PureStep s2 s18 := ((hp2_11.trans hp11_13).trans hp13_17).trans hp17_18
          have hs18Sat : Satisfies s18.constraints.toList a := by rw [← h19] at hsat; exact hsat
          have hs17Sat := hp17_18.toMono.satisfies hs18Sat
          have hs13Sat := hp13_17.toMono.satisfies hs17Sat
          have hs11Sat := hp11_13.toMono.satisfies hs13Sat
          have hs2Sat := hp2_18.toMono.satisfies hs18Sat
          have hv2 := lowerExpr_timing h2 hs2Sat
          have hv1 := lowerExpr_timing h1 (hv2.mono.satisfies hs2Sat)
          have hv18 := exprTimingInv_pureStep
            (exprTimingInv_seq (vOut := .mutSlice iRes.value.type (.var baseVar) lenField) hv1 hv2)
            hp2_18
          have hisZeroBool : a isZeroVar = 0 ∨ a isZeroVar = 1 := by
            simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
            rw [← h11] at hs11Sat
            exact Scalar.Circuit.selector_boolean
              (hs11Sat (.mul (.var isZeroVar) (.sub (.var isZeroVar) (.const 1))) (by simp))
          have hnonEmptyEq : a nonEmptyVar = enable.denote a * (1 - a isZeroVar) := by
            simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h13
            rw [← h13] at hs13Sat
            have h := hs13Sat (.sub (.var nonEmptyVar) (.mul enable (.sub (.const 1) (.var isZeroVar))))
              (by simp)
            change a nonEmptyVar - enable.denote a * (1 - a isZeroVar) = 0 at h
            exact sub_eq_zero.mp h
          have hzeroTs : (enable.denote a - a nonEmptyVar) * (a tAfterVar - lRes.nextTs.denote a) = 0 := by
            simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h17
            rw [← h17] at hs17Sat
            have h := hs17Sat (.mul (.sub enable (.var nonEmptyVar)) (.sub (.var tAfterVar) lRes.nextTs))
              (by simp)
            exact h
          exact exprTimingInv_sliceInitAppend hv18 rfl rfl hisZeroBool hnonEmptyEq hzeroTs h19.symm
    | sliceLen sliceExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp r1
                    have h := lowerExpr_timing h1 hsat
                    exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq,
                      h.sliceInitsEq, h.mutCallsPerm⟩
    | sliceRead sliceExpr idxExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · rename_i hm
          have hmut : isMutable = true := by simpa using hm
          subst hmut
          obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
          cases ty with
          | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
          | mutSlice target =>
              cases ws with
              | nil => simp at r1
              | cons base ws => cases ws with
                | nil => simp at r1
                | cons len ws => cases ws with
                  | cons => simp at r1
                  | nil =>
                      dsimp only at r1
                      obtain ⟨iRes, s2, h2, r2⟩ := bind_ok.mp r1
                      obtain ⟨idx, s3, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, rfl⟩ := asField_ok h3
                      obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
                      obtain ⟨⟨⟩, s5, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨val, s6, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨tPrev, s7, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨l0, s8, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨l1, s9, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨l2, s10, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                      obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                      obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                      obtain ⟨⟨⟩, s15, h15, fin⟩ := bind_ok.mp r14
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                      simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                      simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                      have hp5_13 := (((((((freshValue_pure h6).trans (fresh_pure h7)).trans
                        (fresh_pure h8)).trans (fresh_pure h9)).trans (fresh_pure h10)).trans
                        (boolean_pure h11)).trans (validateValue_pure h12)).trans (guarded_pure h13)
                      have hs13Sat : Satisfies s13.constraints.toList a := by
                        rw [← h15, ← h14] at hsat; exact hsat
                      have hs5Sat := hp5_13.toMono.satisfies hs13Sat
                      have hs4Sat := (emitRange48_mono h5).1.satisfies hs5Sat
                      have hs2Sat := (emitRange48_mono h4).1.satisfies hs4Sat
                      have hv2 := lowerExpr_timing h2 hs2Sat
                      have hv1 := lowerExpr_timing h1 (hv2.mono.satisfies hs2Sat)
                      have hv5 := exprTimingInv_range48
                        (exprTimingInv_range48 (exprTimingInv_seq (vOut := iRes.value) hv1 hv2) h4) h5
                      have hv13 := exprTimingInv_pureStep hv5 hp5_13
                      have hmono14 : StateMono s13 s14 := by
                        rw [← h14]
                        exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                          List.prefix_refl _, ⟨[⟨iRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩], by simp⟩,
                          List.prefix_refl _, List.prefix_refl _⟩
                      have hv14 : ExprTimingInv true enable curTs
                          ⟨iRes.value, iRes.nextTs, evs1 ++ iRes.events⟩ before s14 a := by
                        refine ⟨hv13.mono.trans hmono14, hv13.validSteps, ?_, ?_, ?_, ?_⟩
                        · rw [← h14]; exact hv13.inactiveSteps
                        · rw [← h14]; exact hv13.ramOpsEq
                        · rw [← h14]; exact hv13.sliceInitsEq
                        · rw [← h14]; exact hv13.mutCallsPerm
                      exact exprTimingInv_ramAppend hv14 rfl h15.symm
    | sliceWrite sliceExpr idxExpr valExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · rename_i hm
          have hmut : isMutable = true := by simpa using hm
          subst hmut
          obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
          rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
          cases ty with
          | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
          | mutSlice target =>
              cases ws with
              | nil => simp at r1
              | cons base ws => cases ws with
                | nil => simp at r1
                | cons len ws => cases ws with
                  | cons => simp at r1
                  | nil =>
                      dsimp only at r1
                      obtain ⟨iRes, s2, h2, r2⟩ := bind_ok.mp r1
                      obtain ⟨idx, s3, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, rfl⟩ := asField_ok h3
                      obtain ⟨vRes, s4, h4, r4⟩ := bind_ok.mp r3
                      split at r4
                      · simp at r4
                      · obtain ⟨⟨⟩, s5, h5, r5⟩ := bind_ok.mp r4
                        obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
                        obtain ⟨oldVal, s7, h7, r7⟩ := bind_ok.mp r6
                        obtain ⟨tPrev, s8, h8, r8⟩ := bind_ok.mp r7
                        obtain ⟨l0, s9, h9, r9⟩ := bind_ok.mp r8
                        obtain ⟨l1, s10, h10, r10⟩ := bind_ok.mp r9
                        obtain ⟨l2, s11, h11, r11⟩ := bind_ok.mp r10
                        obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                        obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                        obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                        obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
                        obtain ⟨⟨⟩, s16, h16, fin⟩ := bind_ok.mp r15
                        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                        simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                        simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                        have hp6_14 := (((((((freshValue_pure h7).trans (fresh_pure h8)).trans
                          (fresh_pure h9)).trans (fresh_pure h10)).trans (fresh_pure h11)).trans
                          (boolean_pure h12)).trans (validateValue_pure h13)).trans (guarded_pure h14)
                        have hs14Sat : Satisfies s14.constraints.toList a := by
                          rw [← h16, ← h15] at hsat; exact hsat
                        have hs6Sat := hp6_14.toMono.satisfies hs14Sat
                        have hs5Sat := (emitRange48_mono h6).1.satisfies hs6Sat
                        have hs4Sat := (emitRange48_mono h5).1.satisfies hs5Sat
                        have hv4 := lowerExpr_timing h4 hs4Sat
                        have hs2Sat := hv4.mono.satisfies hs4Sat
                        have hv2 := lowerExpr_timing h2 hs2Sat
                        have hv1 := lowerExpr_timing h1 (hv2.mono.satisfies hs2Sat)
                        have hvSeq := exprTimingInv_seq (vOut := vRes.value)
                          (exprTimingInv_seq (vOut := iRes.value) hv1 hv2) hv4
                        have hv6 := exprTimingInv_range48 (exprTimingInv_range48 hvSeq h5) h6
                        have hv14 := exprTimingInv_pureStep hv6 hp6_14
                        have hmono15 : StateMono s14 s15 := by
                          rw [← h15]
                          exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                            List.prefix_refl _, ⟨[⟨vRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩], by simp⟩,
                            List.prefix_refl _, List.prefix_refl _⟩
                        have hv15 : ExprTimingInv true enable curTs
                            ⟨vRes.value, vRes.nextTs, evs1 ++ iRes.events ++ vRes.events⟩ before s15 a := by
                          refine ⟨hv14.mono.trans hmono15, hv14.validSteps, ?_, ?_, ?_, ?_⟩
                          · rw [← h15]; exact hv14.inactiveSteps
                          · rw [← h15]; exact hv14.ramOpsEq
                          · rw [← h15]; exact hv14.sliceInitsEq
                          · rw [← h15]; exact hv14.mutCallsPerm
                        exact exprTimingInv_ramAppend hv15 rfl h16.symm
    | sliceSub sliceExpr startExpr newLenExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨stRes, s2, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨start, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨_, rfl⟩ := asField_ok h3
                    obtain ⟨nlRes, s4, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨newLen, s5, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨_, rfl⟩ := asField_ok h5
                    obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨_, s9, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨_, s10, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨_, s11, h11, r11⟩ := bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                    obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                    obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                    obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
                    obtain ⟨⟨⟩, s16, h16, fin⟩ := bind_ok.mp r15
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    have hp8_16 : PureStep s8 s16 :=
                      (((((((fresh_pure h9).trans (fresh_pure h10)).trans (fresh_pure h11)).trans
                        (boolean_pure h12)).trans (guarded_pure h13)).trans (guarded_pure h14)).trans
                        (guarded_pure h15)).trans (guarded_pure h16)
                    have hs8Sat := hp8_16.toMono.satisfies hsat
                    have hs7Sat := (emitRange48_mono h8).1.satisfies hs8Sat
                    have hs6Sat := (emitRange48_mono h7).1.satisfies hs7Sat
                    have hs4Sat := (emitRange48_mono h6).1.satisfies hs6Sat
                    have hv4 := lowerExpr_timing h4 hs4Sat
                    have hs2Sat := hv4.mono.satisfies hs4Sat
                    have hv2 := lowerExpr_timing h2 hs2Sat
                    have hv1 := lowerExpr_timing h1 (hv2.mono.satisfies hs2Sat)
                    have hv8 := exprTimingInv_range48
                      (exprTimingInv_range48
                        (exprTimingInv_range48
                          (exprTimingInv_seq (vOut := nlRes.value)
                            (exprTimingInv_seq (vOut := stRes.value) hv1 hv2) hv4) h6) h7) h8
                    have h := exprTimingInv_pureStep hv8 hp8_16
                    exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq,
                      h.sliceInitsEq, h.mutCallsPerm⟩
    | neg e =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := asField_ok h2
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have h := lowerExpr_timing h1 hsat
        exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq, h.sliceInitsEq, h.mutCallsPerm⟩
    | hint type key _ =>
        simp only [lowerExpr] at compiled
        obtain ⟨kRes, s1, h1, r1⟩ := bind_ok.mp compiled
        split at r1
        · simp at r1
        · obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r1
          obtain ⟨⟨⟩, s3, h3, fin⟩ := bind_ok.mp r3
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          have hp := (freshValue_pure h2).trans (validateValue_pure h3)
          have h := exprTimingInv_pureStep (lowerExpr_timing h1 (hp.toMono.satisfies hsat)) hp
          exact ⟨h.mono, h.validSteps, h.inactiveSteps, h.ramOpsEq, h.sliceInitsEq, h.mutCallsPerm⟩
    | assertEq _ left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨rRes, s2, h2, r2⟩ := bind_ok.mp r1
        split at r2
        · simp at r2
        · obtain ⟨⟨⟩, s3, h3, fin⟩ := bind_ok.mp r2
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          have hp := constrainValue_pure h3
          have hs2Sat := hp.toMono.satisfies hsat
          have hr := lowerExpr_timing h2 hs2Sat
          have hl := lowerExpr_timing h1 (hr.mono.satisfies hs2Sat)
          exact exprTimingInv_pureStep (exprTimingInv_seq hl hr) hp
    | ptrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
        cases t1 with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr target1 =>
            cases ws1 with
            | nil => simp at r1
            | cons a1 ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, s2, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                  cases t2 with
                  | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                  | ptr target2 =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons a2 ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨eq, s3, h3, fin⟩ := bind_ok.mp r2
                              obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                              have hp := equalIndicator_pure h3
                              have hs2Sat := hp.toMono.satisfies hsat
                              have hr := lowerExpr_timing h2 hs2Sat
                              have hl := lowerExpr_timing h1 (hr.mono.satisfies hs2Sat)
                              exact exprTimingInv_pureStep (exprTimingInv_seq hl hr) hp
    | mutPtrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
        cases t1 with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target1 =>
            cases ws1 with
            | nil => simp at r1
            | cons a1 ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, s2, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                  cases t2 with
                  | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                  | mutPtr target2 =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons a2 ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨eq, s3, h3, fin⟩ := bind_ok.mp r2
                              obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                              have hp := equalIndicator_pure h3
                              have hs2Sat := hp.toMono.satisfies hsat
                              have hr := lowerExpr_timing h2 hs2Sat
                              have hl := lowerExpr_timing h1 (hr.mono.satisfies hs2Sat)
                              exact exprTimingInv_pureStep (exprTimingInv_seq hl hr) hp
    | binary op left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨lPoly, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := asField_ok h2
        obtain ⟨rRes, s2, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨rPoly, _, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨_, rfl⟩ := asField_ok h4
        cases op with
        | add | sub | mul =>
            obtain ⟨rfl, rfl⟩ := pure_ok.mp r4
            have hr := lowerExpr_timing h3 hsat
            have hl := lowerExpr_timing h1 (hr.mono.satisfies hsat)
            exact exprTimingInv_seq hl hr
        | div =>
            obtain ⟨inv, s3, h5, r5⟩ := bind_ok.mp r4
            obtain ⟨⟨⟩, s4, h6, fin⟩ := bind_ok.mp r5
            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
            have hp := (fresh_pure h5).trans (guarded_pure h6)
            have hs2Sat := hp.toMono.satisfies hsat
            have hr := lowerExpr_timing h3 hs2Sat
            have hl := lowerExpr_timing h1 (hr.mono.satisfies hs2Sat)
            exact exprTimingInv_pureStep (exprTimingInv_seq hl hr) hp
    | call name args =>
        cases hf : program.findSignature? name with
        | none => simp [lowerExpr, hf] at compiled
        | some callee =>
            simp only [lowerExpr, hf] at compiled
            split at compiled
            · simp at compiled
            · rename_i hallow
              obtain ⟨⟨argVals, tArgs, evsArgs⟩, s1, h1, r1⟩ := bind_ok.mp compiled
              split at r1
              · simp at r1
              · obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r1
                obtain ⟨⟨⟩, s3, h3, r4⟩ := bind_ok.mp r3
                obtain ⟨⟨⟩, s4, h4, r5⟩ := bind_ok.mp r4
                obtain ⟨⟨⟩, s5, h5, r6⟩ := bind_ok.mp r5
                have hp15 := (((freshValue_pure h2).trans (boolean_pure h3)).trans
                  (validateValues_pure h4)).trans (validateValue_pure h5)
                cases hcm : callee.isMutable with
                | true =>
                    simp only [hcm, ↓reduceIte] at r6
                    have hmut : isMutable = true := by
                      cases isMutable <;> simp [hcm] at hallow ⊢
                    subst hmut
                    obtain ⟨tAfter, s6, h6, r7⟩ := bind_ok.mp r6
                    obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    simp only [emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                    subst s7
                    have hp16 := hp15.trans (fresh_pure h6)
                    have hargs := exprTimingInv_pureStep
                      (lowerArgs_timing h1 (hp16.toMono.satisfies hsat)) hp16
                    let send : MutSend F := ⟨name, argVals, result, some (tArgs, tAfter), enable⟩
                    have hmono7 : StateMono s6 { s6 with sends := s6.sends.push send } :=
                      ⟨le_rfl, List.prefix_refl _, ⟨[send], by simp⟩,
                       List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                       List.prefix_refl _, List.prefix_refl _⟩
                    have hsendSplit := drop_append_of_prefix hargs.mono.sends hmono7.sends
                    have hdrop1 : (s6.sends.push send).toList.drop s6.sends.toList.length = [send] := by simp
                    refine ⟨hargs.mono.trans hmono7, ?_, ?_, ?_, ?_, ?_⟩
                    · intro _ hact
                      rw [MutEvent.activeSteps_append]
                      apply validSteps_append (hargs.validSteps rfl hact)
                      simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil,
                        List.append_nil, MutEvent.activeStepsOf, hact, ↓reduceIte,
                        MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                        MutMessage.payload]
                      exact ⟨rfl, rfl⟩
                    · intro hz
                      obtain ⟨hs1, hr1, hsi1, he1, hro1, hso1, hsio1⟩ := hargs.inactiveSteps hz
                      refine ⟨by simp [MutEvent.activeSteps_append, hs1, MutEvent.activeStepsOf, hz],
                        by simp [MutEvent.activeRamOps_append, hr1, MutEvent.activeRamOpsOf],
                        by simp [MutEvent.activeSliceInits_append, hsi1, MutEvent.activeSliceInitsOf],
                        by simp [MutEvent.activeEvents_append, he1, MutEvent.activeEventsOf, hz],
                        hro1, ?_, hsio1⟩
                      intro s hs
                      rw [hsendSplit, hdrop1, List.mem_append, List.mem_singleton] at hs
                      rcases hs with hs | rfl
                      · exact hso1 s hs
                      · exact hz
                    · intro _ hb
                      rw [MutEvent.activeRamOps_append, hargs.ramOpsEq rfl hb]
                      simp [MutEvent.activeRamOpsOf]
                    · intro _ hb
                      rw [MutEvent.activeSliceInits_append, hargs.sliceInitsEq rfl hb]
                      simp [MutEvent.activeSliceInitsOf]
                    · intro _ hb
                      rw [MutEvent.activeSteps_append, List.filterMap_append, hsendSplit, hdrop1,
                        filterMap_active_mutCalls_append]
                      have hstepEq :
                          (MutEvent.activeSteps a [.call send]).filterMap Telescoping.MutStep.mutCall? =
                          [send].filterMap (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) := by
                        simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil,
                          List.append_nil, MutEvent.activeStepsOf, List.filterMap_cons,
                          List.filterMap_nil, send]
                        rcases hb with h0 | h1
                        · simp [h0]
                        · simp [h1, MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                            MutMessage.payload, Telescoping.MutStep.mutCall?]
                      rw [hstepEq]
                      simpa [List.append_nil] using
                        perm_append_interleave (i₂ := []) (hargs.mutCallsPerm rfl hb) (List.Perm.refl _)
                | false =>
                    simp only [hcm, Bool.false_eq_true, ↓reduceIte] at r6
                    obtain ⟨⟨⟩, s6, h6, fin⟩ := bind_ok.mp r6
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    simp only [emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
                    subst s6
                    have hargs := exprTimingInv_pureStep
                      (lowerArgs_timing h1 (hp15.toMono.satisfies hsat)) hp15
                    let send : MutSend F := ⟨name, argVals, result, none, enable⟩
                    have hmono6 : StateMono s5 { s5 with sends := s5.sends.push send } :=
                      ⟨le_rfl, List.prefix_refl _, ⟨[send], by simp⟩,
                       List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                       List.prefix_refl _, List.prefix_refl _⟩
                    have hsendSplit := drop_append_of_prefix hargs.mono.sends hmono6.sends
                    have hdrop1 : (s5.sends.push send).toList.drop s5.sends.toList.length = [send] := by simp
                    refine ⟨hargs.mono.trans hmono6, hargs.validSteps, ?_, hargs.ramOpsEq,
                      hargs.sliceInitsEq, ?_⟩
                    · intro hz
                      obtain ⟨hs1, hr1, hsi1, he1, hro1, hso1, hsio1⟩ := hargs.inactiveSteps hz
                      refine ⟨hs1, hr1, hsi1, he1, hro1, ?_, hsio1⟩
                      intro s hs
                      rw [hsendSplit, hdrop1, List.mem_append, List.mem_singleton] at hs
                      rcases hs with hs | rfl
                      · exact hso1 s hs
                      · exact hz
                    · intro hm hb
                      rw [hsendSplit, hdrop1, filterMap_active_mutCalls_append]
                      simpa [send, MutSend.callClaim?, MutSend.message, MutMessage.callClaim?] using
                        hargs.mutCallsPerm hm hb
    | matchValue scrutinee arms =>
        simp only [lowerExpr] at compiled
        obtain ⟨⟨⟩, _, hc, r0⟩ := bind_ok.mp compiled
        obtain ⟨_, rfl⟩ := lift_eq_ok hc
        obtain ⟨_, _, ht, r1⟩ := bind_ok.mp r0
        obtain ⟨_, rfl⟩ := lift_eq_ok ht
        obtain ⟨sRes, s1, h1, r2⟩ := bind_ok.mp r1
        obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, s3, h3, r4⟩ := bind_ok.mp r3
        have hp13 := (freshValue_pure h2).trans (validateValue_pure h3)
        cases isMutable with
        | true =>
            simp only [↓reduceIte] at r4
            obtain ⟨tJoin, s4, h4, r5⟩ := bind_ok.mp r4
            obtain ⟨armInfo, s5, h5, r6⟩ := bind_ok.mp r5
            obtain ⟨⟨⟩, s6, h6, r7⟩ := bind_ok.mp r6
            obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
            have hp57 := (excludePairs_pure h6).trans (constrain_pure h7)
            have hs5Sat := hp57.toMono.satisfies hsat
            have hsumEq : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = enable.denote a := by
              have h0 : (ArithExpr.sub ((armInfo.map Prod.fst).foldl ArithExpr.add (.const 0)) enable).denote a = 0 := by
                simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                rw [← h7] at hsat
                exact hsat _ (by simp)
              simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote_foldl_add, sub_eq_zero] using h0
            have hexcl := excludePairs_pairwise h6 ((constrain_pure h7).toMono.satisfies hsat)
            obtain ⟨harmMono, harmBool, harmValid, harmRam, harmSi, harmCalls, harmInact⟩ :=
              lowerArms_timing h5 hs5Sat
            have hselValid : Scalar.Circuit.SelectorsValid (enable.denote a)
                ((armInfo.map Prod.fst).map (ArithExpr.denote a)) :=
              ⟨by
                intro v hv
                obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hv
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsel
                rcases harmBool p hp with h0 | h1
                · simp [h0]
                · simp [h1],
               hexcl, hsumEq⟩
            have hp14 := hp13.trans (fresh_pure h4)
            have hs1Sat := hp14.toMono.satisfies (harmMono.satisfies hs5Sat)
            have hscrut := exprTimingInv_pureStep (lowerExpr_timing h1 hs1Sat) hp14
            have hramSplit := drop_append_of_prefix hscrut.mono.ramOps harmMono.ramOps
            have hsendSplit := drop_append_of_prefix hscrut.mono.sends harmMono.sends
            have hsiSplit := drop_append_of_prefix hscrut.mono.sliceInits harmMono.sliceInits
            have htot : ExprTimingInv true enable curTs
                ⟨result.map ArithExpr.var, .var tJoin, sRes.events ++ [.choice armInfo]⟩
                before s5 a := by
              refine ⟨hscrut.mono.trans harmMono, ?_, ?_, ?_, ?_, ?_⟩
              · intro _ hact
                rw [MutEvent.activeSteps_append]
                apply validSteps_append (hscrut.validSteps rfl hact)
                simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil, List.append_nil,
                  MutEvent.activeStepsOf]
                rw [hact] at hselValid
                exact harmValid rfl rfl hselValid
              · intro hz
                obtain ⟨hs1, hr1, hsi1, he1, hro1, hso1, hsio1⟩ := hscrut.inactiveSteps hz
                rw [hz] at hselValid
                have hallZero := hselValid.inactive
                have hzeroPair : ∀ p ∈ armInfo, p.1.denote a = 0 := fun p hp =>
                  hallZero (p.1.denote a) (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)
                obtain ⟨has, har, hasi, hae, hro2, hso2, hsio2⟩ := harmInact hzeroPair
                refine ⟨by simp [MutEvent.activeSteps_append, hs1, MutEvent.activeStepsOf, has],
                  by simp [MutEvent.activeRamOps_append, hr1, MutEvent.activeRamOpsOf, har],
                  by simp [MutEvent.activeSliceInits_append, hsi1, MutEvent.activeSliceInitsOf, hasi],
                  by simp [MutEvent.activeEvents_append, he1, MutEvent.activeEventsOf, hae],
                  ?_, ?_, ?_⟩
                · intro op hop
                  rw [hramSplit, List.mem_append] at hop
                  rcases hop with hop | hop
                  · exact hro1 op hop
                  · exact hro2 op hop
                · intro s hs
                  rw [hsendSplit, List.mem_append] at hs
                  rcases hs with hs | hs
                  · exact hso1 s hs
                  · exact hso2 s hs
                · intro op hop
                  rw [hsiSplit, List.mem_append] at hop
                  rcases hop with hop | hop
                  · exact hsio1 op hop
                  · exact hsio2 op hop
              · intro _ hb
                rw [MutEvent.activeRamOps_append, hramSplit, List.filter_append,
                  hscrut.ramOpsEq rfl hb]
                simp only [MutEvent.activeRamOps_cons, MutEvent.activeRamOps_nil, List.append_nil,
                  MutEvent.activeRamOpsOf, harmRam rfl]
              · intro _ hb
                rw [MutEvent.activeSliceInits_append, hsiSplit, List.filter_append,
                  hscrut.sliceInitsEq rfl hb]
                simp only [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInits_nil, List.append_nil,
                  MutEvent.activeSliceInitsOf, harmSi rfl]
              · intro _ hb
                rw [MutEvent.activeSteps_append, List.filterMap_append, hsendSplit, hsiSplit,
                  filterMap_active_mutCalls_append, filterMap_active_sliceInitClaims_append]
                simp only [MutEvent.activeSteps_cons, MutEvent.activeSteps_nil, List.append_nil,
                  MutEvent.activeStepsOf]
                exact perm_append_interleave (hscrut.mutCallsPerm rfl hb) (harmCalls rfl)
            exact exprTimingInv_pureStep htot hp57
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at r4
            obtain ⟨armInfo, s5, h5, r6⟩ := bind_ok.mp r4
            obtain ⟨⟨⟩, s6, h6, r7⟩ := bind_ok.mp r6
            obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
            have hp57 := (excludePairs_pure h6).trans (constrain_pure h7)
            have hs5Sat := hp57.toMono.satisfies hsat
            have hsumEq : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = enable.denote a := by
              have h0 : (ArithExpr.sub ((armInfo.map Prod.fst).foldl ArithExpr.add (.const 0)) enable).denote a = 0 := by
                simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                rw [← h7] at hsat
                exact hsat _ (by simp)
              simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote_foldl_add, sub_eq_zero] using h0
            have hexcl := excludePairs_pairwise h6 ((constrain_pure h7).toMono.satisfies hsat)
            obtain ⟨harmMono, harmBool, _, _, _, _, harmInact⟩ := lowerArms_timing h5 hs5Sat
            have hselValid : Scalar.Circuit.SelectorsValid (enable.denote a)
                ((armInfo.map Prod.fst).map (ArithExpr.denote a)) :=
              ⟨by
                intro v hv
                obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hv
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsel
                rcases harmBool p hp with h0 | h1
                · simp [h0]
                · simp [h1],
               hexcl, hsumEq⟩
            have hs1Sat := hp13.toMono.satisfies (harmMono.satisfies hs5Sat)
            have hscrut := exprTimingInv_pureStep (lowerExpr_timing h1 hs1Sat) hp13
            have hramSplit := drop_append_of_prefix hscrut.mono.ramOps harmMono.ramOps
            have hsendSplit := drop_append_of_prefix hscrut.mono.sends harmMono.sends
            have hsiSplit := drop_append_of_prefix hscrut.mono.sliceInits harmMono.sliceInits
            have htot : ExprTimingInv false enable curTs
                ⟨result.map ArithExpr.var, sRes.nextTs, []⟩ before s5 a := by
              refine ⟨hscrut.mono.trans harmMono, (fun h => by cases h), ?_,
                (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
              intro hz
              obtain ⟨_, _, _, _, hro1, hso1, hsio1⟩ := hscrut.inactiveSteps hz
              rw [hz] at hselValid
              have hallZero := hselValid.inactive
              have hzeroPair : ∀ p ∈ armInfo, p.1.denote a = 0 := fun p hp =>
                hallZero (p.1.denote a) (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)
              obtain ⟨_, _, _, _, hro2, hso2, hsio2⟩ := harmInact hzeroPair
              refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
              · intro op hop
                rw [hramSplit, List.mem_append] at hop
                rcases hop with hop | hop
                · exact hro1 op hop
                · exact hro2 op hop
              · intro s hs
                rw [hsendSplit, List.mem_append] at hs
                rcases hs with hs | hs
                · exact hso1 s hs
                · exact hso2 s hs
              · intro op hop
                rw [hsiSplit, List.mem_append] at hop
                rcases hop with hop | hop
                · exact hsio1 op hop
                · exact hsio2 op hop
            exact exprTimingInv_pureStep htot hp57
  termination_by sizeOf expr

  theorem lowerArgs_timing [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F} {enable curTs : ArithExpr F}
      {args : List (MutExpr F)} {vals : List (Symbolic F)} {nextTs : ArithExpr F}
      {evs : List (MutEvent F)} {before after : BuildState F}
      (compiled : lowerArgs program function isMutable locals enable curTs args before =
        .ok ((vals, nextTs, evs), after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
      ExprTimingInv isMutable enable curTs ⟨.tuple vals, nextTs, evs⟩ before after a := by
    cases args with
    | nil =>
        simp only [lowerArgs, pure_ok, Prod.mk.injEq] at compiled
        rcases compiled with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        exact exprTimingInv_noop
    | cons arg rest =>
        simp only [lowerArgs] at compiled
        obtain ⟨hRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨⟨tVals, tTs, tEvs⟩, s2, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        have ht := lowerArgs_timing h2 hsat
        have hh := lowerExpr_timing h1 (ht.mono.satisfies hsat)
        exact exprTimingInv_seq hh ht
  termination_by sizeOf args

  theorem lowerArms_timing [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F}
      {scrutinee : Symbolic F} {scrutTs : ArithExpr F} {result : Symbolic F}
      {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
      {arms : List (MutPattern F × MutExpr F)}
      {armInfo : List (ArithExpr F × List (MutEvent F))} {before after : BuildState F}
      (compiled : lowerArms program function isMutable locals scrutinee scrutTs result
        tJoinOpt remaining arms before = .ok (armInfo, after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
      StateMono before after ∧
      (∀ p ∈ armInfo, p.1.denote a = 0 ∨ p.1.denote a = 1) ∧
      (∀ {tJoin : ArithExpr F}, isMutable = true → tJoinOpt = some tJoin →
        Scalar.Circuit.SelectorsValid (1 : F) ((armInfo.map Prod.fst).map (ArithExpr.denote a)) →
        Telescoping.ValidSteps (scrutTs.denote a) (MutEvent.activeStepsArms a armInfo) (tJoin.denote a)) ∧
      (isMutable = true →
        MutEvent.activeRamOpsArms a armInfo =
          (after.ramOps.toList.drop before.ramOps.toList.length).filter
            (fun op => decide (op.enable.denote a = 1))) ∧
      (isMutable = true →
        MutEvent.activeSliceInitsArms a armInfo =
          (after.sliceInits.toList.drop before.sliceInits.toList.length).filter
            (fun op => decide (op.enable.denote a = 1))) ∧
      (isMutable = true →
        ((MutEvent.activeStepsArms a armInfo).filterMap Telescoping.MutStep.mutCall?).Perm
          ((after.sends.toList.drop before.sends.toList.length).filterMap
             (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) ++
           (after.sliceInits.toList.drop before.sliceInits.toList.length).filterMap
             (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none))) ∧
      ((∀ p ∈ armInfo, p.1.denote a = 0) →
        MutEvent.activeStepsArms a armInfo = [] ∧
        MutEvent.activeRamOpsArms a armInfo = [] ∧
        MutEvent.activeSliceInitsArms a armInfo = [] ∧
        MutEvent.activeEventsArms a armInfo = [] ∧
        (∀ op ∈ after.ramOps.toList.drop before.ramOps.toList.length, op.enable.denote a = 0) ∧
        (∀ s ∈ after.sends.toList.drop before.sends.toList.length, s.enable.denote a = 0) ∧
        (∀ op ∈ after.sliceInits.toList.drop before.sliceInits.toList.length, op.enable.denote a = 0)) := by
    match arms with
    | [] =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
        refine ⟨.refl _, by simp, ?_,
          fun _ => by simp [MutEvent.activeRamOpsArms, array_drop_size_toList],
          fun _ => by simp [MutEvent.activeSliceInitsArms, array_drop_size_toList],
          fun _ => by simp [MutEvent.activeStepsArms, array_drop_size_toList],
          fun _ => ⟨by simp [MutEvent.activeStepsArms], by simp [MutEvent.activeRamOpsArms],
            by simp [MutEvent.activeSliceInitsArms], by simp [MutEvent.activeEventsArms],
            by simp [array_drop_size_toList], by simp [array_drop_size_toList],
            by simp [array_drop_size_toList]⟩⟩
        intro _ _ _ hsel
        have := hsel.sum
        simp at this
    | (pat, body) :: rest =>
        simp only [lowerArms] at compiled
        obtain ⟨⟨test, bindings⟩, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨selVar, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨bRes, s5, h5, r5⟩ := bind_ok.mp r4
        obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
        have hp14 := (((lowerPattern_pure h1).trans (fresh_pure h2)).trans
          (boolean_pure h3)).trans (constrain_pure h4)
        have hjoinStep : ∃ s7, PureStep s5 s7 ∧
            (∀ {tJoin : ArithExpr F}, tJoinOpt = some tJoin →
              Satisfies s7.constraints.toList a → a selVar = 1 →
              tJoin.denote a = bRes.nextTs.denote a) ∧
            (if pat.irrefutable program.enums = true then
                pure [(.var selVar, bRes.events)]
             else do
                let restInfo ← lowerArms program function isMutable locals scrutinee scrutTs result
                  tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                pure ((.var selVar, bRes.events) :: restInfo) : Build F _) s7 = .ok (armInfo, after) := by
          cases hopt : tJoinOpt with
          | none =>
              rw [hopt] at r6
              exact ⟨s6, constrainValue_pure h6, (fun h => by cases h), by simpa [hopt] using r6⟩
          | some tJoin =>
              rw [hopt] at r6
              obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
              refine ⟨s7, (constrainValue_pure h6).trans (guarded_pure h7), ?_, by simpa [hopt] using r7⟩
              intro tJoin' hopt' hs7Sat h1sel
              have hEq : tJoin = tJoin' := Option.some.inj hopt'
              subst hEq
              simp only [guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
              rw [← h7] at hs7Sat
              have heq := hs7Sat (.mul (.var selVar) (.sub tJoin bRes.nextTs)) (by simp)
              change a selVar * (tJoin.denote a - bRes.nextTs.denote a) = 0 at heq
              simpa [h1sel, sub_eq_zero] using heq
        obtain ⟨s7, hp57, hjoinOf, r7⟩ := hjoinStep
        have headPack : ∀ (hs7Sat : Satisfies s7.constraints.toList a),
            ExprTimingInv isMutable (.var selVar) scrutTs bRes before s7 a ∧
            (a selVar = 0 ∨ a selVar = 1) ∧
            (∀ {tJoin : ArithExpr F}, tJoinOpt = some tJoin → a selVar = 1 →
              tJoin.denote a = bRes.nextTs.denote a) := by
          intro hs7Sat
          have hs5Sat := hp57.toMono.satisfies hs7Sat
          have hb0 := lowerExpr_timing h5 hs5Sat
          have hb := exprTimingInv_pureStep (exprTimingInv_purePrefix hp14 hb0) hp57
          have hs3Sat := (constrain_pure h4).toMono.satisfies (hb0.mono.satisfies hs5Sat)
          have hbool : a selVar = 0 ∨ a selVar = 1 := by
            simp only [boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
            rw [← h3] at hs3Sat
            exact Scalar.Circuit.selector_boolean
              (hs3Sat (.mul (.var selVar) (.sub (.var selVar) (.const 1))) (by simp))
          exact ⟨hb, hbool, fun hopt h1sel => hjoinOf hopt hs7Sat h1sel⟩
        split at r7
        · obtain ⟨rfl, rfl⟩ := pure_ok.mp r7
          obtain ⟨hb, hbool, hjoin⟩ := headPack hsat
          refine ⟨hb.mono, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_singleton] at hp
            subst hp; exact hbool
          · intro tJoin hm hopt hsel
            have h1sel : a selVar = 1 := by
              have hsum := hsel.sum
              simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hsum
            have hjeq := hjoin hopt h1sel
            rw [hjeq]
            simp only [MutEvent.activeStepsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
              h1sel, ↓reduceIte, List.append_nil]
            exact hb.validSteps hm h1sel
          · intro hm
            simp only [MutEvent.activeRamOpsArms, List.append_nil]
            rcases hbool with h0 | h1
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0, zero_ne_one,
                ↓reduceIte]
              have hro := (hb.inactiveSteps h0).2.2.2.2.1
              symm
              apply List.filter_eq_nil_iff.mpr
              intro op hop
              simp [hro op hop]
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1, ↓reduceIte]
              exact hb.ramOpsEq hm (Or.inr h1)
          · intro hm
            simp only [MutEvent.activeSliceInitsArms, List.append_nil]
            rcases hbool with h0 | h1
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0, zero_ne_one,
                ↓reduceIte]
              have hsio := (hb.inactiveSteps h0).2.2.2.2.2.2
              symm
              apply List.filter_eq_nil_iff.mpr
              intro op hop
              simp [hsio op hop]
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1, ↓reduceIte]
              exact hb.sliceInitsEq hm (Or.inr h1)
          · intro hm
            simp only [MutEvent.activeStepsArms, List.append_nil]
            rcases hbool with h0 | h1
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0, zero_ne_one,
                ↓reduceIte, List.filterMap_nil]
              have hso := (hb.inactiveSteps h0).2.2.2.2.2.1
              have hsio := (hb.inactiveSteps h0).2.2.2.2.2.2
              have hnil1 : (s7.sends.toList.drop before.sends.toList.length).filterMap
                  (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) = [] := by
                apply List.filterMap_eq_nil_iff.mpr
                intro s hs; simp [hso s hs]
              have hnil2 : (s7.sliceInits.toList.drop before.sliceInits.toList.length).filterMap
                  (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none) = [] := by
                apply List.filterMap_eq_nil_iff.mpr
                intro op hop; simp [hsio op hop]
              rw [hnil1, hnil2, List.append_nil]
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1, ↓reduceIte]
              exact hb.mutCallsPerm hm (Or.inr h1)
          · intro hall0
            have h0 : a selVar = 0 := hall0 (.var selVar, bRes.events) (by simp)
            obtain ⟨_, _, _, _, hro, hso, hsio⟩ := hb.inactiveSteps h0
            exact ⟨by simp [MutEvent.activeStepsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0],
              by simp [MutEvent.activeRamOpsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0],
              by simp [MutEvent.activeSliceInitsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0],
              by simp [MutEvent.activeEventsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0],
              hro, hso, hsio⟩
        · obtain ⟨tailInfo, s8, h8, fin⟩ := bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          obtain ⟨htMono, htBool, htValid, htRam, htSi, htCalls, htInact⟩ := lowerArms_timing h8 hsat
          obtain ⟨hb, hbool, hjoin⟩ := headPack (htMono.satisfies hsat)
          have hramSplit := drop_append_of_prefix hb.mono.ramOps htMono.ramOps
          have hsendSplit := drop_append_of_prefix hb.mono.sends htMono.sends
          have hsiSplit := drop_append_of_prefix hb.mono.sliceInits htMono.sliceInits
          refine ⟨hb.mono.trans htMono, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hbool
            · exact htBool p hp
          · intro tJoin hm hopt hsel
            simp only [List.map_cons] at hsel
            rcases hbool with h0 | h1
            · have htailSel : Scalar.Circuit.SelectorsValid (1 : F)
                  ((tailInfo.map Prod.fst).map (ArithExpr.denote a)) := by
                have hex := (List.pairwise_cons.mp hsel.exclusive).2
                have hsum : ((tailInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
                  have := hsel.sum
                  simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0] using this
                exact ⟨fun v hv => hsel.boolean v (List.mem_cons_of_mem _ hv), hex, hsum⟩
              simp only [MutEvent.activeStepsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                h0, zero_ne_one, ↓reduceIte, List.nil_append]
              exact htValid hm hopt htailSel
            · have htailZero : ∀ p ∈ tailInfo, p.1.denote a = 0 := by
                intro p hp
                have hex := (List.pairwise_cons.mp hsel.exclusive).1
                  (p.1.denote a) (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)
                simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1] using hex
              have htNil := (htInact htailZero).1
              have hjeq := hjoin hopt h1
              rw [hjeq]
              simp only [MutEvent.activeStepsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                h1, ↓reduceIte, htNil, List.append_nil]
              exact hb.validSteps hm h1
          · intro hm
            rw [hramSplit, List.filter_append]
            simp only [MutEvent.activeRamOpsArms, htRam hm]
            congr 1
            rcases hbool with h0 | h1
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0, zero_ne_one, ↓reduceIte]
              symm
              apply List.filter_eq_nil_iff.mpr
              intro op hop
              simp [(hb.inactiveSteps h0).2.2.2.2.1 op hop]
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1, ↓reduceIte]
              exact hb.ramOpsEq hm (Or.inr h1)
          · intro hm
            rw [hsiSplit, List.filter_append]
            simp only [MutEvent.activeSliceInitsArms, htSi hm]
            congr 1
            rcases hbool with h0 | h1
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0, zero_ne_one, ↓reduceIte]
              symm
              apply List.filter_eq_nil_iff.mpr
              intro op hop
              simp [(hb.inactiveSteps h0).2.2.2.2.2.2 op hop]
            · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1, ↓reduceIte]
              exact hb.sliceInitsEq hm (Or.inr h1)
          · intro hm
            rw [hsendSplit, hsiSplit, filterMap_active_mutCalls_append,
              filterMap_active_sliceInitClaims_append]
            simp only [MutEvent.activeStepsArms, List.filterMap_append]
            have hheadPerm :
                ((if (ArithExpr.var selVar).denote a = 1 then MutEvent.activeSteps a bRes.events else []).filterMap
                    Telescoping.MutStep.mutCall?).Perm
                  ((s7.sends.toList.drop before.sends.toList.length).filterMap
                      (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) ++
                   (s7.sliceInits.toList.drop before.sliceInits.toList.length).filterMap
                      (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none)) := by
              rcases hbool with h0 | h1
              · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0, zero_ne_one,
                  ↓reduceIte, List.filterMap_nil]
                have hso := (hb.inactiveSteps h0).2.2.2.2.2.1
                have hsio := (hb.inactiveSteps h0).2.2.2.2.2.2
                have hnil1 : (s7.sends.toList.drop before.sends.toList.length).filterMap
                    (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) = [] := by
                  apply List.filterMap_eq_nil_iff.mpr
                  intro s hs; simp [hso s hs]
                have hnil2 : (s7.sliceInits.toList.drop before.sliceInits.toList.length).filterMap
                    (fun op => if op.enable.denote a = 1 then some (op.callClaim a) else none) = [] := by
                  apply List.filterMap_eq_nil_iff.mpr
                  intro op hop; simp [hsio op hop]
                rw [hnil1, hnil2, List.append_nil]
              · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1, ↓reduceIte]
                exact hb.mutCallsPerm hm (Or.inr h1)
            exact perm_append_interleave hheadPerm (htCalls hm)
          · intro hall0
            have h0 : a selVar = 0 := hall0 (.var selVar, bRes.events) (by simp)
            have ht0 : ∀ p ∈ tailInfo, p.1.denote a = 0 := fun p hp => hall0 p (by simp [hp])
            obtain ⟨_, _, _, _, hro1, hso1, hsio1⟩ := hb.inactiveSteps h0
            obtain ⟨hts, htr, htsi, hte, hro2, hso2, hsio2⟩ := htInact ht0
            refine ⟨by simp [MutEvent.activeStepsArms, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, h0, hts],
              by simp [MutEvent.activeRamOpsArms, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, h0, htr],
              by simp [MutEvent.activeSliceInitsArms, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, h0, htsi],
              by simp [MutEvent.activeEventsArms, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, h0, hte], ?_, ?_, ?_⟩
            · intro op hop
              rw [hramSplit, List.mem_append] at hop
              rcases hop with hop | hop
              · exact hro1 op hop
              · exact hro2 op hop
            · intro s hs
              rw [hsendSplit, List.mem_append] at hs
              rcases hs with hs | hs
              · exact hso1 s hs
              · exact hso2 s hs
            · intro op hop
              rw [hsiSplit, List.mem_append] at hop
              rcases hop with hop | hop
              · exact hsio1 op hop
              · exact hsio2 op hop
  termination_by sizeOf arms
end

end Compiler

/-- Theorem 3 (`compile_mutable_validTiming`): THE BRIDGE TO `Telescoping.lean`.
For every compiled mutable chip `c` and any row `row` satisfying `c.constraints`:
1. `(c.toActiveMutRow row).ValidTiming` holds;
2. `(c.toActiveMutRow row).ownTicks ≤ 1 + c.ramOps.length`;
3. `(c.toActiveMutRow row).mutCalls` is a permutation of the enabled mutable sends of `c.sends`
   appended with the enabled `<SLICE_INIT:w>` claims of `c.sliceInits`;
4. `MutEvent.activeRamOps row.assignment c.events` equals the enabled RAM ops of `c.ramOps`;
5. `MutEvent.activeSliceInits row.assignment c.events` equals the enabled `<SLICE_INIT:w>` ops
   of `c.sliceInits`. -/
theorem compile_mutable_validTiming [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {c : MutChip F} (hmem : c ∈ system.chips) (hmut : c.isMutable = true)
    {row : Row F} (hsat : Satisfies c.constraints row.assignment) :
    (c.toActiveMutRow row).ValidTiming ∧
    (c.toActiveMutRow row).ownTicks ≤ 1 + c.ramOps.length ∧
    (c.toActiveMutRow row).mutCalls.Perm
      (c.sends.filterMap (fun s =>
         if s.enable.denote row.assignment = 1 then s.callClaim? row.assignment else none) ++
       c.sliceInits.filterMap (fun op =>
         if op.enable.denote row.assignment = 1 then some (op.callClaim row.assignment) else none)) ∧
    MutEvent.activeRamOps row.assignment c.events =
      c.ramOps.filter (fun op => decide (op.enable.denote row.assignment = 1)) ∧
    MutEvent.activeSliceInits row.assignment c.events =
      c.sliceInits.filter (fun op => decide (op.enable.denote row.assignment = 1)) := by
  obtain ⟨func, _, hlow⟩ := compile_chip_lowered compiled hmem
  have hfuncMut : func.isMutable = true := by
    rw [← (Compiler.lowerFunction_interface hlow).2.1, hmut]
  obtain ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
    h1, h2, h3, h4, h5, h6, h7, rfl⟩ := Compiler.lowerFunction_stages_mut hfuncMut hlow
  have hp05 := ((((Compiler.freshValues_pure h1).trans (Compiler.freshValue_pure h2)).trans
    (Compiler.fresh_pure h3)).trans (Compiler.validateValues_pure h4)).trans
    (Compiler.validateValue_pure h5)
  have hp67 := Compiler.constrainValue_pure h7
  have hinv := Compiler.exprTimingInv_pureStep
    (Compiler.exprTimingInv_purePrefix hp05
      (Compiler.lowerExpr_timing h6 (hp67.toMono.satisfies hsat))) hp67
  have hramEq : MutEvent.activeRamOps row.assignment lowered.events =
      s₇.ramOps.toList.filter (fun op => decide (op.enable.denote row.assignment = 1)) := by
    simpa using hinv.ramOpsEq rfl (Or.inr rfl)
  have hsiEq : MutEvent.activeSliceInits row.assignment lowered.events =
      s₇.sliceInits.toList.filter (fun op => decide (op.enable.denote row.assignment = 1)) := by
    simpa using hinv.sliceInitsEq rfl (Or.inr rfl)
  have hcallsPerm : ((MutEvent.activeSteps row.assignment lowered.events).filterMap
        Telescoping.MutStep.mutCall?).Perm
      (s₇.sends.toList.filterMap (fun s =>
         if s.enable.denote row.assignment = 1 then s.callClaim? row.assignment else none) ++
       s₇.sliceInits.toList.filterMap (fun op =>
         if op.enable.denote row.assignment = 1 then some (op.callClaim row.assignment) else none)) := by
    simpa using hinv.mutCallsPerm rfl (Or.inr rfl)
  refine ⟨?_, ?_, hcallsPerm, hramEq, hsiEq⟩
  · simpa [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, Telescoping.ActiveMutRow.ValidTiming,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hinv.validSteps rfl rfl
  · simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
      Telescoping.ActiveMutRow.ownTicks, MutEvent.activeSteps_filter_isRamTick_length, hramEq]
    exact Nat.add_le_add_left (List.length_filter_le _ _) 1

/-! ## 4. Mutable Wire Codec and Gadget Soundness Helpers -/

namespace Compiler

theorem forall₂_append {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hd _ ih => exact .cons hd ih

theorem prefix_push (arr : Array α) (x : α) : arr.toList <+: (arr.push x).toList :=
  ⟨[x], by simp⟩

theorem MutWireValue.map_map (f : α → β) (g : β → γ) (w : MutWireValue α) :
    (w.map f).map g = w.map (g ∘ f) := by
  cases w; simp [MutWireValue.map]

theorem MutWireValue.map_congr {f g : α → β} (w : MutWireValue α)
    (h : ∀ x ∈ w.words, f x = g x) : w.map f = w.map g := by
  cases w; simp only [MutWireValue.map, MutWireValue.mk.injEq, true_and]
  exact List.map_congr_left h

@[simp] theorem MutWireValue.type_map (f : α → β) (w : MutWireValue α) :
    (w.map f).type = w.type := rfl

@[simp] theorem MutWireValue.words_map (f : α → β) (w : MutWireValue α) :
    (w.map f).words = w.words.map f := rfl

@[simp] theorem MutWireValue.map_field (f : α → β) (x : α) :
    (MutWireValue.field x).map f = .field (f x) := rfl

@[simp] theorem MutWireValue.map_ptr (f : α → β) (t : MutTy) (a : α) :
    (MutWireValue.ptr t a).map f = .ptr t (f a) := rfl

@[simp] theorem MutWireValue.map_mutPtr (f : α → β) (t : MutTy) (a : α) :
    (MutWireValue.mutPtr t a).map f = .mutPtr t (f a) := rfl

@[simp] theorem MutWireValue.map_mutSlice (f : α → β) (t : MutTy) (b l : α) :
    (MutWireValue.mutSlice t b l).map f = .mutSlice t (f b) (f l) := rfl

@[simp] theorem MutWireValue.map_tuple (f : α → β) (ws : List (MutWireValue α)) :
    (MutWireValue.tuple ws).map f = .tuple (ws.map (MutWireValue.map f)) := by
  simp [MutWireValue.tuple, MutWireValue.map, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem enumWords_map (count : Nat) (f : α → β) (tag : α) (payload : List α) :
    (MutLayout.enumWords count tag payload).map f =
      MutLayout.enumWords count (f tag) (payload.map f) := by
  unfold MutLayout.enumWords
  split <;> simp

theorem layout_checkNames {decls : MutDeclarations} {ty : MutTy} {l : MutLayout}
    (h : decls.layout ty = .ok l) : ty.checkNames decls = .ok () := by
  unfold MutDeclarations.layout at h
  cases hc : ty.checkNames decls with
  | error _ => simp [hc, bind, Except.bind] at h
  | ok u => cases u; rfl

theorem decode_field [NatCast F] [Zero F] [DecidableEq F]
    (decls : MutDeclarations) (x : F) :
    (MutWireValue.field x).decode decls = some (.field x) := by
  simp [MutWireValue.decode, MutWireValue.field, MutDeclarations.layout, MutTy.checkNames,
    MutDeclarations.expand, MutTy.layoutWith, MutLayout.decode, MutValue.hasType, MutValue.type,
    bind, Except.bind, Except.toOption]

theorem decode_ptr [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {target : MutTy} (hn : target.checkNames decls = .ok ()) (addr : F) :
    (MutWireValue.ptr target addr).decode decls = some (.ptr target addr) := by
  simp [MutWireValue.decode, MutWireValue.ptr, MutDeclarations.layout, MutTy.checkNames, hn,
    MutDeclarations.expand, MutTy.layoutWith, MutLayout.decode, MutValue.hasType, MutValue.type,
    bind, Except.bind, Except.toOption]

theorem decode_mutPtr [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {target : MutTy} (hn : target.checkNames decls = .ok ()) (addr : F) :
    (MutWireValue.mutPtr target addr).decode decls = some (.mutPtr target addr) := by
  simp [MutWireValue.decode, MutWireValue.mutPtr, MutDeclarations.layout, MutTy.checkNames, hn,
    MutDeclarations.expand, MutTy.layoutWith, MutLayout.decode, MutValue.hasType, MutValue.type,
    bind, Except.bind, Except.toOption]

theorem decode_mutSlice [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {target : MutTy} (hn : target.checkNames decls = .ok ())
    (base len : F) :
    (MutWireValue.mutSlice target base len).decode decls = some (.mutSlice target base len) := by
  simp [MutWireValue.decode, MutWireValue.mutSlice, MutDeclarations.layout, MutTy.checkNames, hn,
    MutDeclarations.expand, MutTy.layoutWith, MutLayout.decode, MutValue.hasType, MutValue.type,
    bind, Except.bind, Except.toOption]

theorem ptr_decoded_eq [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {target : MutTy} {addr : F} {v : MutValue F}
    (h : (MutWireValue.ptr target addr).decode decls = some v) :
    v = .ptr target addr := by
  obtain ⟨_, _, l, hl, hdec⟩ := MutWireValue.decode_spec h
  have hd := MutDeclarations.layout_describes hl
  cases hd
  simp only [MutWireValue.ptr, MutLayout.decode, Option.some.injEq] at hdec
  exact hdec.symm

theorem mutPtr_decoded_eq [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {target : MutTy} {addr : F} {v : MutValue F}
    (h : (MutWireValue.mutPtr target addr).decode decls = some v) :
    v = .mutPtr target addr := by
  obtain ⟨_, _, l, hl, hdec⟩ := MutWireValue.decode_spec h
  have hd := MutDeclarations.layout_describes hl
  cases hd
  simp only [MutWireValue.mutPtr, MutLayout.decode, Option.some.injEq] at hdec
  exact hdec.symm

theorem mutSlice_decoded_eq [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {target : MutTy} {base len : F} {v : MutValue F}
    (h : (MutWireValue.mutSlice target base len).decode decls = some v) :
    v = .mutSlice target base len := by
  obtain ⟨_, _, l, hl, hdec⟩ := MutWireValue.decode_spec h
  have hd := MutDeclarations.layout_describes hl
  cases hd
  simp only [MutWireValue.mutSlice, MutLayout.decode, Option.some.injEq] at hdec
  exact hdec.symm

theorem mutLayout_describes_unique {decls : MutDeclarations} {l₁ l₂ : MutLayout} {ty : MutTy}
    (h₁ : l₁.Describes decls ty) (h₂ : l₂.Describes decls ty) : l₁ = l₂ := by
  have key : ∀ l₂, l₂.Describes decls ty → l₁ = l₂ := by
    refine MutLayout.Describes.rec
      (motive_1 := fun l₁ ty _ => ∀ l₂, l₂.Describes decls ty → l₁ = l₂)
      (motive_2 := fun ls₁ tys _ => ∀ ls₂, MutLayoutsDescribe decls ls₂ tys → ls₁ = ls₂)
      (motive_3 := fun cs₁ ctors _ => ∀ cs₂, MutConstructorsDescribe decls cs₂ ctors → cs₁ = cs₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁
    · intro l₂ h₂; cases h₂; rfl
    · intro _ l₂ h₂; cases h₂; rfl
    · intro _ l₂ h₂; cases h₂; rfl
    · intro _ l₂ h₂; cases h₂; rfl
    · intro _ _ _ ih l₂ h₂; cases h₂ with | tuple h => exact congrArg MutLayout.tuple (ih _ h)
    · intro _ _ _ hf _ ih l₂ h₂
      cases h₂ with
      | «enum» hf₂ hc₂ =>
          rw [hf] at hf₂
          cases hf₂
          exact congrArg (MutLayout.enum _) (ih _ hc₂)
    · intro ls₂ h₂; cases h₂; rfl
    · intro _ _ _ _ _ _ ih1 ih2 ls₂ h₂
      cases h₂ with | cons h1 h2 => exact congrArg₂ List.cons (ih1 _ h1) (ih2 _ h2)
    · intro cs₂ h₂; cases h₂; rfl
    · intro _ _ _ _ _ hname _ _ ih1 ih2 cs₂ h₂
      cases h₂ with
      | cons hname₂ h1 h2 =>
          exact congrArg₂ List.cons (Prod.ext (hname.trans hname₂.symm) (ih1 _ h1)) (ih2 _ h2)
  exact key l₂ h₂

theorem mutCtorsDescribe_at {decls : MutDeclarations} {layouts : List (String × MutLayout)}
    {constructors : List MutConstructorDecl}
    (related : MutConstructorsDescribe decls layouts constructors)
    {index : Nat} {ctor : MutConstructorDecl} (found : constructors[index]? = some ctor) :
    ∃ layout, layouts[index]? = some (ctor.name, layout) ∧
      layout.Describes decls (.tuple ctor.fields) := by
  cases related with
  | nil => simp at found
  | cons same described tail =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst ctor
          exact ⟨_, by simp [same], described⟩
      | succ index => exact mutCtorsDescribe_at tail (by simpa using found)
termination_by sizeOf constructors

theorem mutCtorsDescribe_length {decls : MutDeclarations}
    {layouts : List (String × MutLayout)} {constructors : List MutConstructorDecl}
    (related : MutConstructorsDescribe decls layouts constructors) :
    layouts.length = constructors.length := by
  cases related with
  | nil => rfl
  | cons _ _ tail => simp [mutCtorsDescribe_length tail]
termination_by sizeOf constructors

/-- Every enum constructor payload in a described layout is a tuple layout. -/
def TuplePayloads : MutLayout → Prop
  | .field | .ptr _ | .mutPtr _ | .mutSlice _ => True
  | .tuple ls => ∀ l ∈ ls, TuplePayloads l
  | .enum _ ctors => ∀ p ∈ ctors, (∃ ls, p.2 = .tuple ls) ∧ TuplePayloads p.2
termination_by l => sizeOf l
decreasing_by
  all_goals simp_wf
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    first | omega | cases ‹String × MutLayout›; simp_all only [Prod.mk.sizeOf_spec]; omega

theorem describes_tuplePayloads {decls : MutDeclarations} {l : MutLayout} {ty : MutTy}
    (h : l.Describes decls ty) : TuplePayloads l := by
  refine MutLayout.Describes.rec
    (motive_1 := fun l _ _ => TuplePayloads l)
    (motive_2 := fun ls _ _ => ∀ l ∈ ls, TuplePayloads l)
    (motive_3 := fun cs _ _ => ∀ p ∈ cs, (∃ ls, p.2 = .tuple ls) ∧ TuplePayloads p.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · simp [TuplePayloads]
  · intro _; simp [TuplePayloads]
  · intro _; simp [TuplePayloads]
  · intro _; simp [TuplePayloads]
  · intro _ _ _ ih; simpa [TuplePayloads] using ih
  · intro _ _ _ _ _ ih; simpa [TuplePayloads] using ih
  · simp
  · intro _ _ _ _ _ _ h1 h2; simpa using And.intro h1 h2
  · simp
  · intro _ _ _ _ _ _ hd _ ih1 ih2 p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hd with | tuple _ => exact ⟨⟨_, rfl⟩, ih1⟩
    · exact ih2 p hp

mutual
  theorem mutLayout_decode_type [NatCast F] [Zero F] [DecidableEq F]
      {l : MutLayout} {ws : List F} {v : MutValue F}
      (h : l.decode ws = some v) : v.type = l.type := by
    cases l with
    | field =>
        cases ws with
        | nil => simp [MutLayout.decode] at h
        | cons x xs => cases xs with
          | cons => simp [MutLayout.decode] at h
          | nil =>
              simp only [MutLayout.decode, Option.some.injEq] at h
              subst v; simp [MutValue.type, MutLayout.type]
    | ptr t =>
        cases ws with
        | nil => simp [MutLayout.decode] at h
        | cons x xs => cases xs with
          | cons => simp [MutLayout.decode] at h
          | nil =>
              simp only [MutLayout.decode, Option.some.injEq] at h
              subst v; simp [MutValue.type, MutLayout.type]
    | mutPtr t =>
        cases ws with
        | nil => simp [MutLayout.decode] at h
        | cons x xs => cases xs with
          | cons => simp [MutLayout.decode] at h
          | nil =>
              simp only [MutLayout.decode, Option.some.injEq] at h
              subst v; simp [MutValue.type, MutLayout.type]
    | mutSlice t =>
        cases ws with
        | nil => simp [MutLayout.decode] at h
        | cons b xs => cases xs with
          | nil => simp [MutLayout.decode] at h
          | cons l xs => cases xs with
            | cons => simp [MutLayout.decode] at h
            | nil =>
                simp only [MutLayout.decode, Option.some.injEq] at h
                subst v; simp [MutValue.type, MutLayout.type]
    | tuple ls =>
        simp only [MutLayout.decode] at h
        obtain ⟨vs, hv, fin⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at fin
        subst v
        simp only [MutValue.type, MutLayout.type, MutTy.tuple.injEq]
        exact mutLayout_decodeList_type hv
    | «enum» name ctors =>
        simp only [MutLayout.decode] at h
        obtain ⟨⟨tag, payload⟩, _, h1⟩ := Option.bind_eq_some_iff.mp h
        split at h1
        · obtain ⟨⟨ctor, args⟩, _, fin⟩ := Option.bind_eq_some_iff.mp h1
          simp only [Option.pure_def, Option.some.injEq] at fin
          subst v; simp [MutValue.type, MutLayout.type]
        · cases h1
  termination_by sizeOf l

  theorem mutLayout_decodeList_type [NatCast F] [Zero F] [DecidableEq F]
      {ls : List MutLayout} {ws : List F} {vs : List (MutValue F)}
      (h : MutLayout.decodeList ls ws = some vs) :
      vs.map MutValue.type = ls.map MutLayout.type := by
    cases ls with
    | nil =>
        cases ws with
        | nil =>
            simp only [MutLayout.decodeList, Option.some.injEq] at h
            subst vs; rfl
        | cons => simp [MutLayout.decodeList] at h
    | cons l ls =>
        simp only [MutLayout.decodeList] at h
        obtain ⟨v, hv, r1⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, fin⟩ := Option.bind_eq_some_iff.mp r1
        simp only [Option.pure_def, Option.some.injEq] at fin
        subst vs
        simp [mutLayout_decode_type hv, mutLayout_decodeList_type hvs]
  termination_by sizeOf ls
end

theorem decodeConstructor_spec [NatCast F] [Zero F] [DecidableEq F]
    {constructors : List (String × MutLayout)} {tag : F} {payload : List F} {start : Nat}
    {ctor : String} {args : List (MutValue F)}
    (decoded : MutLayout.decodeConstructor constructors tag payload start = some (ctor, args)) :
    ∃ index layout, constructors[index]? = some (ctor, layout) ∧
      tag = ((start + index : Nat) : F) ∧
      layout.decode (payload.take layout.width) = some (.tuple args) := by
  induction constructors generalizing start with
  | nil => simp [MutLayout.decodeConstructor] at decoded
  | cons pair rest ih =>
      rcases pair with ⟨name, layout⟩
      simp only [MutLayout.decodeConstructor] at decoded
      split at decoded
      · rename_i selected
        obtain ⟨value, payloadRun, finished⟩ := Option.bind_eq_some_iff.mp decoded
        cases value with
        | field | ptr | mutPtr | mutSlice | construct => cases finished
        | tuple values =>
            dsimp only at finished
            split at finished
            · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at finished
              rcases finished with ⟨rfl, rfl⟩
              exact ⟨0, layout, by simp, by simpa using selected, payloadRun⟩
            · cases finished
      · obtain ⟨index, chosen, atIndex, tagEq, inner⟩ := ih decoded
        exact ⟨index + 1, chosen, by simpa using atIndex,
          by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tagEq, inner⟩

theorem describes_decode_wellFormed [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {l : MutLayout} {ty : MutTy}
    (checked : checkMutDeclarations decls = .ok ())
    (hd : l.Describes decls ty) :
    ∀ {ws : List F} {v : MutValue F}, l.decode ws = some v →
      v.type = ty ∧ v.wellFormed decls = true := by
  refine MutLayout.Describes.rec
    (motive_1 := fun l ty _ => ∀ {ws : List F} {v : MutValue F},
      l.decode ws = some v → v.type = ty ∧ v.wellFormed decls = true)
    (motive_2 := fun ls tys _ => ∀ {ws : List F} {vs : List (MutValue F)},
      MutLayout.decodeList ls ws = some vs →
      vs.map MutValue.type = tys ∧ ∀ v ∈ vs, v.wellFormed decls = true)
    (motive_3 := fun cs ctors _ => ∀ {idx : Nat} {name : String} {l : MutLayout},
      cs[idx]? = some (name, l) →
      ∃ ctor : MutConstructorDecl, ctors[idx]? = some ctor ∧ ctor.name = name ∧
        ∀ {ws : List F} {vs : List (MutValue F)},
          l.decode ws = some (MutValue.tuple vs) →
          vs.map MutValue.type = ctor.fields ∧ ∀ v ∈ vs, v.wellFormed decls = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd
  · intro ws v h
    cases ws with
    | nil => simp [MutLayout.decode] at h
    | cons x xs => cases xs with
      | cons => simp [MutLayout.decode] at h
      | nil => simp only [MutLayout.decode, Option.some.injEq] at h; subst v; simp [MutValue.type]
  · intro t ws v h
    cases ws with
    | nil => simp [MutLayout.decode] at h
    | cons x xs => cases xs with
      | cons => simp [MutLayout.decode] at h
      | nil => simp only [MutLayout.decode, Option.some.injEq] at h; subst v; simp [MutValue.type]
  · intro t ws v h
    cases ws with
    | nil => simp [MutLayout.decode] at h
    | cons x xs => cases xs with
      | cons => simp [MutLayout.decode] at h
      | nil => simp only [MutLayout.decode, Option.some.injEq] at h; subst v; simp [MutValue.type]
  · intro t ws v h
    cases ws with
    | nil => simp [MutLayout.decode] at h
    | cons b xs => cases xs with
      | nil => simp [MutLayout.decode] at h
      | cons l xs => cases xs with
        | cons => simp [MutLayout.decode] at h
        | nil => simp only [MutLayout.decode, Option.some.injEq] at h; subst v; simp [MutValue.type]
  · intro ls tys _ ih ws v h
    simp only [MutLayout.decode] at h
    obtain ⟨vs, hv, fin⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at fin
    subst v
    obtain ⟨hty, hwf⟩ := ih hv
    exact ⟨by simp [MutValue.type, hty], (MutValue.wellFormed_tuple _ _).mpr hwf⟩
  · intro name defn cs hf _ ih ws v h
    simp only [MutLayout.decode] at h
    obtain ⟨⟨tag, payload⟩, _, h1⟩ := Option.bind_eq_some_iff.mp h
    split at h1
    · obtain ⟨⟨ctorName, args⟩, hctor, fin⟩ := Option.bind_eq_some_iff.mp h1
      simp only [Option.pure_def, Option.some.injEq] at fin
      subst v
      obtain ⟨idx, chosen, hcs, _, hpay⟩ := decodeConstructor_spec hctor
      obtain ⟨ctor, hct, hcname, hwf⟩ := ih hcs
      obtain ⟨hargTys, hargWf⟩ := hwf hpay
      have hnodup := (checkMutDeclarations_names checked).2 defn (List.mem_of_find?_eq_some hf)
      have hfindCtor : defn.constructors.find? (·.name == ctorName) = some ctor := by
        have go : ∀ {xs : List MutConstructorDecl} (k : Nat),
            (xs.map MutConstructorDecl.name).Nodup → xs[k]? = some ctor →
            xs.find? (·.name == ctorName) = some ctor := by
          intro xs
          induction xs with
          | nil => intro _ _ hct; simp at hct
          | cons c xs ih2 =>
              intro k hnd hct
              simp only [List.map_cons, List.nodup_cons] at hnd
              cases k with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hct
                  subst c; simp [hcname]
              | succ k =>
                  simp only [List.getElem?_cons_succ] at hct
                  have hne : c.name ≠ ctorName := by
                    intro heq
                    apply hnd.1
                    rw [heq, ← hcname]
                    exact List.mem_map.mpr ⟨ctor, List.mem_of_getElem? hct, rfl⟩
                  simp [beq_false_of_ne hne, ih2 k hnd.2 hct]
        exact go idx hnodup hct
      refine ⟨by simp [MutValue.type], (MutValue.wellFormed_construct _ _ _ _).mpr
        ⟨ctor, by simp [MutDeclarations.findConstructor?, hf, hfindCtor], hargTys, hargWf⟩⟩
    · cases h1
  · intro ws vs h
    cases ws with
    | nil => simp only [MutLayout.decodeList, Option.some.injEq] at h; subst vs; simp
    | cons => simp [MutLayout.decodeList] at h
  · intro l ty ls tys _ _ ih1 ih2 ws vs h
    simp only [MutLayout.decodeList] at h
    obtain ⟨v, hv, r1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs, fin⟩ := Option.bind_eq_some_iff.mp r1
    simp only [Option.pure_def, Option.some.injEq] at fin
    subst vs
    obtain ⟨hty1, hwf1⟩ := ih1 hv
    obtain ⟨hty2, hwf2⟩ := ih2 hvs
    exact ⟨by simp [hty1, hty2], by simpa [hwf1] using hwf2⟩
  · intro idx _ _ h; simp at h
  · intro name l cs ctors ctor hsame _ _ ih1 ih2 idx n' l' h
    cases idx with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ctor, by simp, hsame.symm, ?_⟩
        intro ws vs hdec
        obtain ⟨hty, hwf⟩ := ih1 hdec
        exact ⟨by simpa [MutValue.type] using hty, (MutValue.wellFormed_tuple _ _).mp hwf⟩
    | succ idx => exact ih2 (by simpa using h)

theorem decode_of_layout [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} (checked : checkMutDeclarations decls = .ok ())
    {wire : MutWireValue F} {layout : MutLayout} {v : MutValue F}
    (hexp : decls.layout wire.type = .ok layout) (hdec : layout.decode wire.words = some v) :
    wire.decode decls = some v := by
  obtain ⟨hty, hwf⟩ := describes_decode_wellFormed checked (MutDeclarations.layout_describes hexp) hdec
  simp [MutWireValue.decode, hexp, Except.toOption, hdec, MutValue.hasType, hty, hwf]

theorem decode_injective [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} (checked : checkMutDeclarations decls = .ok ())
    {w₁ w₂ : MutWireValue F} {v : MutValue F}
    (h₁ : w₁.decode decls = some v) (h₂ : w₂.decode decls = some v) : w₁ = w₂ := by
  have e₁ := decode_encode_roundtrip checked h₁
  have e₂ := decode_encode_roundtrip checked h₂
  exact Option.some.inj (e₁.symm.trans e₂)

theorem decode_sized [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} (checked : checkMutDeclarations decls = .ok ())
    {w : MutWireValue F} {v : MutValue F} (h : w.decode decls = some v) : w.Sized decls := by
  have he := decode_encode_roundtrip checked h
  obtain ⟨_, hty, l, hl, henc⟩ := MutValue.encode_spec he
  exact ⟨l, by rwa [hty], MutLayout.encode_length henc⟩

/-- Componentwise decoding of a list of wire values. -/
abbrev DecodesValues [NatCast F] [Zero F] [DecidableEq F] (decls : MutDeclarations)
    (wires : List (MutWireValue F)) (vals : List (MutValue F)) : Prop :=
  List.Forall₂ (fun w v => w.decode decls = some v) wires vals

/-- Componentwise decoding of a wire environment. -/
abbrev DecodesEnvironment [NatCast F] [Zero F] [DecidableEq F] (decls : MutDeclarations)
    (wires : List (String × MutWireValue F)) (env : MutEnvironment F) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.decode decls = some q.2) wires env

def localsEnvironment [Field F] (locals : Locals F) (a : Var → F) :
    List (String × MutWireValue F) :=
  locals.map fun p => (p.1, p.2.map (ArithExpr.denote a))

@[simp] theorem localsEnvironment_append [Field F] (l₁ l₂ : Locals F) (a : Var → F) :
    localsEnvironment (l₁ ++ l₂) a = localsEnvironment l₁ a ++ localsEnvironment l₂ a :=
  List.map_append

theorem localsEnvironment_find [Field F] {locals : Locals F} {a : Var → F}
    {name : String} {val : Symbolic F}
    (hf : locals.find? (·.1 == name) = some (name, val)) :
    (localsEnvironment locals a).find? (·.1 == name) =
      some (name, val.map (ArithExpr.denote a)) := by
  induction locals with
  | nil => simp at hf
  | cons p ps ih =>
      rcases p with ⟨k, v⟩
      simp only [localsEnvironment, List.map_cons, List.find?_cons] at hf ⊢
      cases hb : (k == name)
      · simp only [hb] at hf ⊢; exact ih hf
      · simp only [hb, Option.some.injEq, Prod.mk.injEq] at hf ⊢
        rcases hf with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩

theorem DecodesValues.getElem [NatCast F] [Zero F] [DecidableEq F] {decls : MutDeclarations}
    {wires : List (MutWireValue F)} {vals : List (MutValue F)}
    (h : DecodesValues decls wires vals) {i : Nat} {w : MutWireValue F}
    (hw : wires[i]? = some w) : ∃ v, vals[i]? = some v ∧ w.decode decls = some v := by
  induction h generalizing i with
  | nil => simp at hw
  | cons head _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
          subst w; exact ⟨_, rfl, head⟩
      | succ i => exact ih (by simpa using hw)

theorem DecodesValues.each [NatCast F] [Zero F] [DecidableEq F] {decls : MutDeclarations}
    {wires : List (MutWireValue F)} {vals : List (MutValue F)}
    (h : DecodesValues decls wires vals) :
    ∀ w ∈ wires, ∃ v, w.decode decls = some v := by
  induction h with
  | nil => simp
  | cons head _ ih => simpa using And.intro ⟨_, head⟩ ih

theorem DecodesEnvironment.find [NatCast F] [Zero F] [DecidableEq F] {decls : MutDeclarations}
    {wires : List (String × MutWireValue F)} {env : MutEnvironment F}
    (h : DecodesEnvironment decls wires env) (name : String) {w : MutWireValue F}
    (hf : wires.find? (·.1 == name) = some (name, w)) :
    ∃ v, env.find? (·.1 == name) = some (name, v) ∧ w.decode decls = some v := by
  induction h with
  | nil => simp at hf
  | @cons p q ps qs head _ ih =>
      rcases p with ⟨n1, w1⟩
      rcases q with ⟨n2, v2⟩
      rcases head with ⟨rfl, hdec⟩
      simp only [List.find?_cons] at hf ⊢
      cases hb : (n1 == name)
      · simp only [hb] at hf ⊢; exact ih hf
      · simp only [hb, Option.some.injEq, Prod.mk.injEq] at hf ⊢
        rcases hf with ⟨rfl, rfl⟩
        exact ⟨v2, ⟨rfl, rfl⟩, hdec⟩

theorem DecodesEnvironment.zip [NatCast F] [Zero F] [DecidableEq F] {decls : MutDeclarations}
    {names : List String} {wires : List (MutWireValue F)} {vals : List (MutValue F)}
    (h : DecodesValues decls wires vals) :
    DecodesEnvironment decls (names.zip wires) (names.zip vals) := by
  induction h generalizing names with
  | nil => simp [List.zip_nil_right]
  | cons hd _ ih =>
      cases names with
      | nil => exact .nil
      | cons n ns => exact .cons ⟨rfl, hd⟩ (ih (names := ns))

theorem layout_tuple {decls : MutDeclarations} {tys : List MutTy}
    {ls : List MutLayout} (h : List.Forall₂ (fun t l => decls.layout t = .ok l) tys ls) :
    decls.layout (.tuple tys) = .ok (.tuple ls) := by
  have hcheck : ∀ {ts : List MutTy} {ls' : List MutLayout},
      List.Forall₂ (fun t l => decls.layout t = .ok l) ts ls' →
      (forIn ts PUnit.unit fun item _ => do
        item.checkNames decls
        pure (ForInStep.yield PUnit.unit) : Except Aiur.DeclError PUnit) = .ok PUnit.unit := by
    intro ts ls' hr
    induction hr with
    | nil => rfl
    | cons hd _ ih =>
        have hc := layout_checkNames hd
        rw [List.forIn_cons]
        simpa [hc, bind, Except.bind, pure, Except.pure] using ih
  have hexpand : ∀ {ts : List MutTy} {ls' : List MutLayout},
      List.Forall₂ (fun t l => decls.layout t = .ok l) ts ls' →
      ts.mapM (decls.expand (decls.length + 1)) = .ok ls' := by
    intro ts ls' hr
    induction hr with
    | nil => rfl
    | @cons t l _ _ hd _ ih =>
        have hc := layout_checkNames hd
        have he : decls.expand (decls.length + 1) t = .ok l := by
          unfold MutDeclarations.layout at hd
          simpa [hc, bind, Except.bind] using hd
        rw [List.mapM_cons]
        simp [he, ih, bind, Except.bind, pure, Except.pure]
  have hcn : (MutTy.tuple tys).checkNames decls = .ok () := by
    unfold MutTy.checkNames
    change ((forIn tys PUnit.unit fun item _ => do
        item.checkNames decls
        pure (ForInStep.yield PUnit.unit)) >>= fun _ => pure ()) = Except.ok ()
    rw [hcheck h]; rfl
  unfold MutDeclarations.layout
  rw [show ((MutTy.tuple tys).checkNames decls >>= fun _ =>
    decls.expand (decls.length + 1) (.tuple tys)) =
    decls.expand (decls.length + 1) (.tuple tys) by simp [hcn, bind, Except.bind]]
  change (MutTy.layoutWith _ (.tuple tys)) = .ok (.tuple ls)
  unfold MutTy.layoutWith
  have hx := hexpand h
  change (tys.mapM (decls.expand (decls.length + 1)) >>= fun xs => pure (MutLayout.tuple xs)) =
    .ok (.tuple ls)
  simp [hx, bind, Except.bind, pure, Except.pure]

theorem decode_tuple [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} (checked : checkMutDeclarations decls = .ok ())
    (tags : decls.tagsValid F = true)
    {wires : List (MutWireValue F)} {vals : List (MutValue F)}
    (h : DecodesValues decls wires vals) :
    (MutWireValue.tuple wires).decode decls = some (.tuple vals) := by
  have hbuild : ∃ ls, List.Forall₂ (fun t l => decls.layout t = .ok l)
      (vals.map MutValue.type) ls ∧
      MutLayout.encodeList ls vals = some (wires.flatMap MutWireValue.words) ∧
      wires.map MutWireValue.type = vals.map MutValue.type ∧
      ∀ v ∈ vals, v.wellFormed decls = true := by
    induction h with
    | nil => exact ⟨[], .nil, by simp [MutLayout.encodeList], rfl, by simp⟩
    | cons hd _ ih =>
        obtain ⟨ls, hls, henc, htys, hwf⟩ := ih
        have h1 := decode_encode_roundtrip checked hd
        obtain ⟨hwf1, hty1, l1, hl1, henc1⟩ := MutValue.encode_spec h1
        exact ⟨l1 :: ls, .cons hl1 hls, by simp [MutLayout.encodeList, henc1, henc],
          by simp [hty1, htys], by simpa [hwf1] using hwf⟩
  obtain ⟨ls, hls, henc, htys, hwf⟩ := hbuild
  have hlTup := layout_tuple hls
  have hencTup : (MutValue.tuple vals).encode decls = some (MutWireValue.tuple wires) := by
    unfold MutValue.encode
    have hwfT : (MutValue.tuple vals).wellFormed decls = true :=
      (MutValue.wellFormed_tuple _ _).mpr hwf
    simp [hwfT, MutValue.type, hlTup, Except.toOption, MutLayout.encode, henc,
      MutWireValue.tuple, htys]
  exact encode_decode_roundtrip tags hencTup

theorem decode_construct [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} (checked : checkMutDeclarations decls = .ok ())
    (tags : decls.tagsValid F = true) {name : String} {defn : MutEnumDecl}
    (hfind : decls.findEnum? name = some defn) {idx : Nat} {ctor : MutConstructorDecl}
    (hat : defn.constructors[idx]? = some ctor) {wires : List (MutWireValue F)}
    {vals : List (MutValue F)} (hdec : DecodesValues decls wires vals)
    (htys : wires.map MutWireValue.type = ctor.fields) {layout : MutLayout}
    (hlay : decls.layout (.enum name) = .ok layout) :
    (MutWireValue.mk (.enum name)
      (MutLayout.enumWords defn.constructors.length (idx : F)
        (wires.flatMap MutWireValue.words ++
          List.replicate (layout.width - MutLayout.tagWidth defn.constructors.length -
            (wires.flatMap MutWireValue.words).length) 0))).decode decls =
      some (.construct name ctor.name vals) := by
  have hdesc := MutDeclarations.layout_describes hlay
  cases hdesc with
  | «enum» hfind' hrel =>
      rename_i defn' cs
      rw [hfind] at hfind'; cases hfind'
      obtain ⟨clayout, hclAt, hclDesc⟩ := mutCtorsDescribe_at hrel hat
      have hbuild : ∃ ls, List.Forall₂ (fun t l => decls.layout t = .ok l)
          (vals.map MutValue.type) ls ∧
          MutLayout.encodeList ls vals = some (wires.flatMap MutWireValue.words) ∧
          wires.map MutWireValue.type = vals.map MutValue.type ∧
          ∀ v ∈ vals, v.wellFormed decls = true := by
        clear htys
        induction hdec with
        | nil => exact ⟨[], .nil, by simp [MutLayout.encodeList], rfl, by simp⟩
        | cons hd _ ih =>
            obtain ⟨ls, hls, henc, ht, hwf⟩ := ih
            have h1 := decode_encode_roundtrip checked hd
            obtain ⟨hwf1, hty1, l1, hl1, henc1⟩ := MutValue.encode_spec h1
            exact ⟨l1 :: ls, .cons hl1 hls, by simp [MutLayout.encodeList, henc1, henc],
              by simp [hty1, ht], by simpa [hwf1] using hwf⟩
      obtain ⟨ls, hls, hencList, hwt, hwfVals⟩ := hbuild
      have hvalTys : vals.map MutValue.type = ctor.fields := hwt.symm.trans htys
      have hlTup := layout_tuple (hvalTys ▸ hls)
      have hclEq : clayout = .tuple ls :=
        mutLayout_describes_unique hclDesc (MutDeclarations.layout_describes hlTup)
      have hencCl : clayout.encode (.tuple vals) = some (wires.flatMap MutWireValue.words) := by
        rw [hclEq]; simp [MutLayout.encode, hencList]
      have hnodup := (checkMutDeclarations_names checked).2 defn (List.mem_of_find?_eq_some hfind)
      have hnamesUnique := (MutDeclarations.layout_describes hlay).namesUnique
        (checkMutDeclarations_names checked).2
      simp only [MutLayout.NamesUnique] at hnamesUnique
      have hencCtor : ∀ {cs : List (String × MutLayout)} (start k : Nat),
          (cs.map Prod.fst).Nodup → cs[k]? = some (ctor.name, clayout) →
          MutLayout.encodeConstructor cs ctor.name vals start =
            some (start + k, wires.flatMap MutWireValue.words) := by
        intro cs
        induction cs with
        | nil => intro _ _ _ hget; simp at hget
        | cons p rest ih =>
            intro start k hnd hget
            rcases p with ⟨n, l⟩
            simp only [List.map_cons, List.nodup_cons] at hnd
            cases k with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
                rcases hget with ⟨rfl, rfl⟩
                simp [MutLayout.encodeConstructor, hencCl]
            | succ k =>
                simp only [List.getElem?_cons_succ] at hget
                have hne : n ≠ ctor.name := by
                  intro heq; apply hnd.1; rw [heq]
                  exact List.mem_map.mpr ⟨(ctor.name, clayout), List.mem_of_getElem? hget, rfl⟩
                simp only [MutLayout.encodeConstructor, hne, ↓reduceIte]
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  ih (start + 1) k hnd.2 hget
      have hencCtor0 := hencCtor 0 idx hnamesUnique.1 hclAt
      simp only [Nat.zero_add] at hencCtor0
      have hfindCtor : defn.constructors.find? (·.name == ctor.name) = some ctor := by
        clear hencCtor hencCtor0 hclAt hrel hnamesUnique hlay
        generalize defn.constructors = xs at hnodup hat
        induction xs generalizing idx with
        | nil => simp at hat
        | cons c xs ih =>
            simp only [List.map_cons, List.nodup_cons] at hnodup
            cases idx with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
                subst c; simp
            | succ idx =>
                simp only [List.getElem?_cons_succ] at hat
                have hne : c.name ≠ ctor.name := by
                  intro heq; apply hnodup.1; rw [heq]
                  exact List.mem_map.mpr ⟨ctor, List.mem_of_getElem? hat, rfl⟩
                simp [beq_false_of_ne hne, ih hnodup.2 hat]
      have hwfCon : (MutValue.construct name ctor.name vals).wellFormed decls = true :=
        (MutValue.wellFormed_construct _ _ _ _).mpr
          ⟨ctor, by simp [MutDeclarations.findConstructor?, hfind, hfindCtor], hvalTys, hwfVals⟩
      have hlenRel := mutCtorsDescribe_length hrel
      have hwidthEq : (MutLayout.enum name cs).width -
          MutLayout.tagWidth defn.constructors.length = MutLayout.payloadWidth cs := by
        simp only [MutLayout.width, MutLayout.payloadWidth, hlenRel]
        omega
      have hencCon : (MutValue.construct name ctor.name vals).encode decls =
          some ⟨.enum name, MutLayout.enumWords defn.constructors.length (idx : F)
            (wires.flatMap MutWireValue.words ++
              List.replicate ((MutLayout.enum name cs).width - MutLayout.tagWidth defn.constructors.length -
                (wires.flatMap MutWireValue.words).length) 0)⟩ := by
        unfold MutValue.encode
        simp only [hwfCon, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MutValue.type, hlay,
          Except.toOption, bind, Option.bind, MutLayout.encode, ne_eq, not_true_eq_false,
          hencCtor0, Option.pure_def, Option.some.injEq, MutWireValue.mk.injEq, true_and]
        rw [hwidthEq, ← hlenRel]
      exact encode_decode_roundtrip tags hencCon

theorem pointerFree_of_type {decls : MutDeclarations} {v : MutValue F A}
    (hpf : v.type.pointerFree decls = true) (hwf : v.wellFormed decls = true) :
    v.pointerFree = true := by
  unfold MutTy.pointerFree at hpf
  cases hl : decls.layout v.type with
  | error _ => simp [hl] at hpf
  | ok l =>
      simp only [hl] at hpf
      have hd := MutDeclarations.layout_describes hl
      have main : l.pointerFree = true → ∀ v' : MutValue F A,
          v'.type = v.type → v'.wellFormed decls = true → v'.pointerFree = true := by
        refine MutLayout.Describes.rec
          (motive_1 := fun l ty _ => l.pointerFree = true → ∀ v' : MutValue F A,
            v'.type = ty → v'.wellFormed decls = true → v'.pointerFree = true)
          (motive_2 := fun ls tys _ => (ls.map MutLayout.pointerFree).all id = true →
            ∀ vs : List (MutValue F A), vs.map MutValue.type = tys →
            (∀ u ∈ vs, u.wellFormed decls = true) → (vs.map MutValue.pointerFree).all id = true)
          (motive_3 := fun cs ctors _ =>
            (cs.map fun p => p.2.pointerFree).all id = true →
            ∀ ctor ∈ ctors, ∀ vs : List (MutValue F A), vs.map MutValue.type = ctor.fields →
            (∀ u ∈ vs, u.wellFormed decls = true) → (vs.map MutValue.pointerFree).all id = true)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd
        · intro _ v' hty _
          cases v' <;> simp [MutValue.type] at hty
          simp [MutValue.pointerFree]
        · intro _ h; simp [MutLayout.pointerFree] at h
        · intro _ h; simp [MutLayout.pointerFree] at h
        · intro _ h; simp [MutLayout.pointerFree] at h
        · intro _ _ _ ih hpf' v' hty hwf'
          cases v' <;> simp [MutValue.type] at hty
          simp only [MutValue.pointerFree]
          exact ih (by simpa [MutLayout.pointerFree] using hpf') _ hty
            ((MutValue.wellFormed_tuple _ _).mp hwf')
        · intro _ _ _ hf _ ih hpf' v' hty hwf'
          cases v' <;> simp [MutValue.type] at hty
          subst hty
          obtain ⟨ctor, hfc, htys, hwfvs⟩ := (MutValue.wellFormed_construct _ _ _ _).mp hwf'
          simp only [MutDeclarations.findConstructor?, hf] at hfc
          simp only [MutValue.pointerFree]
          exact ih (by simpa [MutLayout.pointerFree] using hpf') ctor
            (List.mem_of_find?_eq_some hfc) _ htys hwfvs
        · intro _ vs hty _
          cases vs <;> simp_all
        · intro _ _ _ _ _ _ ih1 ih2 hpf' vs hty hwf'
          cases vs with
          | nil => simp at hty
          | cons u us =>
              simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hpf' ⊢
              simp only [List.map_cons, List.cons.injEq] at hty
              exact ⟨ih1 hpf'.1 u hty.1 (hwf' u (by simp)),
                ih2 hpf'.2 us hty.2 (fun z hz => hwf' z (by simp [hz]))⟩
        · intro _ _ hc; cases hc
        · intro _ _ _ _ _ _ _ _ ih1 ih2 hpf' ctor hc vs htys hwf'
          simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hpf'
          rcases List.mem_cons.mp hc with rfl | hc
          · have h := ih1 hpf'.1 (.tuple vs) (by simp [MutValue.type, htys])
              ((MutValue.wellFormed_tuple _ _).mpr hwf')
            simpa [MutValue.pointerFree] using h
          · exact ih2 hpf'.2 ctor hc vs htys hwf'
      exact main hpf v rfl hwf

theorem exists_constant {v : MutValue F A} (h : v.pointerFree = true) :
    ∃ c : MutConstant F, c.toValue = v := by
  cases v with
  | field x => exact ⟨.field x, by simp [MutConstant.toValue, MutValue.mapAddress]⟩
  | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ => simp [MutValue.pointerFree] at h
  | tuple xs =>
      simp only [MutValue.pointerFree, List.all_eq_true, List.mem_map, id_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
      have go : ∀ {ys : List (MutValue F A)}, (∀ y ∈ ys, sizeOf y < sizeOf (MutValue.tuple xs)) →
          (∀ y ∈ ys, y.pointerFree = true) →
          ∃ cs : List (MutConstant F), cs.map MutConstant.toValue = ys := by
        intro ys hsz hpf
        induction ys with
        | nil => exact ⟨[], rfl⟩
        | cons y ys ih =>
            have _ : sizeOf y < sizeOf (MutValue.tuple xs) := hsz y (by simp)
            obtain ⟨c, hc⟩ := exists_constant (hpf y (by simp))
            obtain ⟨cs, hcs⟩ := ih (fun z hz => hsz z (by simp [hz])) (fun z hz => hpf z (by simp [hz]))
            exact ⟨c :: cs, by simp [hc, hcs]⟩
      obtain ⟨cs, hcs⟩ := go (fun y hy => by
        have := List.sizeOf_lt_of_mem hy; simp_all only [MutValue.tuple.sizeOf_spec]; omega) h
      exact ⟨.tuple cs, by rw [← hcs]; simp [MutConstant.toValue, MutValue.mapAddress]⟩
  | construct name ctor xs =>
      simp only [MutValue.pointerFree, List.all_eq_true, List.mem_map, id_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
      have go : ∀ {ys : List (MutValue F A)},
          (∀ y ∈ ys, sizeOf y < sizeOf (MutValue.construct name ctor xs)) →
          (∀ y ∈ ys, y.pointerFree = true) →
          ∃ cs : List (MutConstant F), cs.map MutConstant.toValue = ys := by
        intro ys hsz hpf
        induction ys with
        | nil => exact ⟨[], rfl⟩
        | cons y ys ih =>
            have _ : sizeOf y < sizeOf (MutValue.construct name ctor xs) := hsz y (by simp)
            obtain ⟨c, hc⟩ := exists_constant (hpf y (by simp))
            obtain ⟨cs, hcs⟩ := ih (fun z hz => hsz z (by simp [hz])) (fun z hz => hpf z (by simp [hz]))
            exact ⟨c :: cs, by simp [hc, hcs]⟩
      obtain ⟨cs, hcs⟩ := go (fun y hy => by
        have := List.sizeOf_lt_of_mem hy; simp_all only [MutValue.construct.sizeOf_spec]; omega) h
      exact ⟨.construct name ctor cs, by rw [← hcs]; simp [MutConstant.toValue, MutValue.mapAddress]⟩
termination_by sizeOf v

theorem enumParts_denote [Field F] {count : Nat} {words payload : List (ArithExpr F)}
    {tag : ArithExpr F}
    (parts : MutLayout.enumParts count (.const 0) words = some (tag, payload)) (a : Var → F) :
    MutLayout.enumParts count (0 : F) (words.map (ArithExpr.denote a)) =
      some (tag.denote a, payload.map (ArithExpr.denote a)) := by
  unfold MutLayout.enumParts at parts ⊢
  by_cases h1 : count = 1
  · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at parts ⊢
    rcases parts with ⟨rfl, rfl⟩
    exact ⟨by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote], rfl⟩
  · simp only [h1, ↓reduceIte] at parts ⊢
    cases words with
    | nil => cases parts
    | cons w ws =>
        simp only [Option.some.injEq, Prod.mk.injEq] at parts
        rcases parts with ⟨rfl, rfl⟩
        rfl

theorem nodup_index {items : List α} (unique : items.Nodup) {i j : Nat} {value : α}
    (left : items[i]? = some value) (right : items[j]? = some value) : i = j := by
  obtain ⟨hi, left⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj, right⟩ := List.getElem?_eq_some_iff.mp right
  exact unique.getElem_inj_iff.mp (left.trans right.symm)

theorem decodeConstructor_match [NatCast F] [Zero F] [DecidableEq F]
    {constructors : List (String × MutLayout)} (names : (constructors.map Prod.fst).Nodup)
    {start : Nat} (tags : MutTagsDistinct F start constructors.length)
    {index : Nat} {ctor : String} {layout : MutLayout}
    (found : constructors[index]? = some (ctor, layout))
    {tag : F} {payload : List F} {actual : String} {args : List (MutValue F)}
    (decoded : MutLayout.decodeConstructor constructors tag payload start = some (actual, args)) :
    (tag = ((start + index : Nat) : F) ↔ actual = ctor) ∧
      (actual = ctor → layout.decode (payload.take layout.width) = some (.tuple args)) := by
  obtain ⟨selected, chosen, atSelected, tagEq, payloadRun⟩ := decodeConstructor_spec decoded
  have hi := (List.getElem?_eq_some_iff.mp found).1
  have hs := (List.getElem?_eq_some_iff.mp atSelected).1
  have sameIndex : actual = ctor → selected = index := by
    intro same
    apply nodup_index names (value := ctor)
    · simp [List.getElem?_map, atSelected, same]
    · simp [List.getElem?_map, found]
  have samePair : selected = index → (actual, chosen) = (ctor, layout) := by
    intro same
    rw [same, found] at atSelected
    exact Option.some.inj atSelected.symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro matchTag
    have sumEq := tags (start + selected) (start + index) (by omega) (by omega)
      (by omega) (by omega) (tagEq.symm.trans matchTag)
    exact (Prod.mk.inj (samePair (by omega))).1
  · intro same; simpa [sameIndex same] using tagEq
  · intro same
    have layoutEq := (Prod.mk.inj (samePair (sameIndex same))).2
    simpa [layoutEq] using payloadRun

theorem splitValues_decodeList [Field F] [DecidableEq F] {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) {types : List MutTy} {layouts : List MutLayout}
    (described : MutLayoutsDescribe decls layouts types)
    {words : List (ArithExpr F)} {wires : List (Symbolic F)} {before after : BuildState F}
    (compiled : splitValues decls types words before = .ok (wires, after))
    {a : Var → F} {values : List (MutValue F)}
    (decoded : MutLayout.decodeList layouts (words.map (ArithExpr.denote a)) = some values) :
    DecodesValues decls (wires.map (MutWireValue.map (ArithExpr.denote a))) values := by
  cases described with
  | nil =>
      cases words with
      | cons => simp [splitValues] at compiled
      | nil =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp compiled
          simp only [List.map_nil, MutLayout.decodeList, Option.some.injEq] at decoded
          subst values; exact .nil
  | cons head tail =>
      simp only [splitValues] at compiled
      obtain ⟨expanded, _, expansionRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨expansion, rfl⟩ := getLayout_eq expansionRun
      have same := mutLayout_describes_unique head (MutDeclarations.layout_describes expansion)
      subst expanded
      split at rest
      · simp at rest
      · obtain ⟨other, _, tailRun, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        simp only [MutLayout.decodeList] at decoded
        obtain ⟨value, headDecode, restDecode⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨values, tailDecode, finished⟩ := Option.bind_eq_some_iff.mp restDecode
        simp only [Option.pure_def, Option.some.injEq] at finished
        subst finished
        exact .cons (decode_of_layout checked expansion (by
          simpa only [MutWireValue.map, List.map_take] using headDecode))
          (splitValues_decodeList checked tail tailRun (by simpa only [List.map_drop] using tailDecode))
termination_by sizeOf types

theorem splitValues_decode [Field F] [DecidableEq F] {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) {types : List MutTy} {words : List (ArithExpr F)}
    {wires : List (Symbolic F)} {before after : BuildState F}
    (compiled : splitValues decls types words before = .ok (wires, after))
    {a : Var → F} {value : MutValue F}
    (decoded : (MutWireValue.mk (.tuple types)
      (words.map (ArithExpr.denote a))).decode decls = some value) :
    ∃ values, value = .tuple values ∧
      DecodesValues decls (wires.map (MutWireValue.map (ArithExpr.denote a))) values := by
  obtain ⟨_, _, layout, expanded, decoded⟩ := MutWireValue.decode_spec decoded
  cases MutDeclarations.layout_describes expanded with
  | tuple relation =>
      simp only [MutLayout.decode] at decoded
      obtain ⟨values, inner, finished⟩ := Option.bind_eq_some_iff.mp decoded
      simp only [Option.pure_def, Option.some.injEq] at finished
      exact ⟨values, finished.symm, splitValues_decodeList checked relation compiled inner⟩

theorem enum_payload_decoded [Field F] [DecidableEq F] {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
    {name : String} {definition : MutEnumDecl} (found : decls.findEnum? name = some definition)
    {index : Nat} {ctor : MutConstructorDecl} (atIndex : definition.constructors[index]? = some ctor)
    {layout : MutLayout} (expanded : decls.layout (.tuple ctor.fields) = .ok layout)
    {tag : ArithExpr F} {payload : List (ArithExpr F)} {wires : List (Symbolic F)}
    {words : List (ArithExpr F)}
    (parts : MutLayout.enumParts definition.constructors.length (.const 0) words = some (tag, payload))
    {before after : BuildState F}
    (splitRun : splitValues decls ctor.fields (payload.take layout.width) before = .ok (wires, after))
    {a : Var → F} {value : MutValue F}
    (decoded : (MutWireValue.mk (.enum name)
      (words.map (ArithExpr.denote a))).decode decls = some value) :
    ∃ actual args, value = .construct name actual args ∧
      (tag.denote a = (index : F) ↔ actual = ctor.name) ∧
      (actual = ctor.name → DecodesValues decls
        (wires.map (MutWireValue.map (ArithExpr.denote a))) args) := by
  obtain ⟨_, _, overall, overallRun, rawDecode⟩ := MutWireValue.decode_spec decoded
  cases MutDeclarations.layout_describes overallRun with
  | «enum» enumFound related =>
      have same := Option.some.inj (found.symm.trans enumFound)
      subst same
      obtain ⟨chosen, chosenAt, chosenDescription⟩ := mutCtorsDescribe_at related atIndex
      have sameLayout :=
        mutLayout_describes_unique chosenDescription (MutDeclarations.layout_describes expanded)
      subst sameLayout
      have hparts := enumParts_denote parts a
      rw [← mutCtorsDescribe_length related] at hparts
      simp only [MutLayout.decode, Nat.cast_zero, hparts, bind, Option.bind] at rawDecode
      split at rawDecode
      · obtain ⟨⟨actual, args⟩, ctorDecode, finished⟩ := Option.bind_eq_some_iff.mp rawDecode
        simp only [Option.pure_def, Option.some.injEq] at finished
        subst value
        have unique := (MutDeclarations.layout_describes overallRun).namesUnique
          (checkMutDeclarations_names checked).2
        have htagsAll : ∀ decl ∈ decls, MutTagsDistinct F 0 decl.constructors.length :=
          fun d hd => mutTagsDistinct_zero ((MutDeclarations.tagsValid_spec decls).mp tags d hd)
        have safe := (MutDeclarations.layout_describes overallRun).tagSafe htagsAll
        simp only [MutLayout.NamesUnique] at unique
        simp only [MutLayout.TagSafe] at safe
        obtain ⟨tagMatch, payloadDecode⟩ :=
          decodeConstructor_match unique.1 safe.1 chosenAt ctorDecode
        refine ⟨actual, args, rfl, by simpa using tagMatch, ?_⟩
        intro matched
        have payloadDecoded := payloadDecode matched
        cases chosenDescription with
        | tuple components =>
            simp only [MutLayout.decode] at payloadDecoded
            obtain ⟨values, valuesDecode, finished⟩ := Option.bind_eq_some_iff.mp payloadDecoded
            simp only [Option.pure_def, Option.some.injEq, MutValue.tuple.injEq] at finished
            subst values
            exact splitValues_decodeList checked components splitRun
              (by simpa only [List.map_take] using valuesDecode)
      · cases rawDecode

/-! ### Constraint-Only Gadget Soundness Lemmas -/

theorem equalIndicator_sound [Field F] [DecidableEq F]
    {difference test : ArithExpr F} {before after : BuildState F}
    (compiled : equalIndicator difference before = .ok (test, after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
    test.denote a = if difference.denote a = 0 then 1 else 0 := by
  simp [equalIndicator, StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure] at compiled
  obtain ⟨rfl, rfl⟩ := compiled
  apply Aiur.Circuit.equality_indicator_sound
  · exact hsat (.mul difference (.var before.nextVar)) (by simp)
  · exact hsat (.sub (.mul difference (.var (before.nextVar + 1)))
      (.sub (.const 1) (.var before.nextVar))) (by simp)

theorem zeroWords_sound [Field F] {enable : ArithExpr F} {words : List (ArithExpr F)}
    {before after : BuildState F} (compiled : zeroWords enable words before = .ok ((), after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a)
    (hact : enable.denote a = 1) :
    ∀ word ∈ words, word.denote a = 0 := by
  induction words generalizing before with
  | nil => simp
  | cons word words ih =>
      simp only [zeroWords] at compiled
      obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
      have hmidSat := (zeroWords_pure h2).toMono.satisfies hsat
      have hw : word.denote a = 0 := by
        simp only [guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h1
        rw [← h1] at hmidSat
        have heq := hmidSat (.mul enable word) (by simp)
        change enable.denote a * word.denote a = 0 at heq
        simpa [hact] using heq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw
      · exact ih h2 x hx

theorem constrainWords_sound [Field F] {enable : ArithExpr F}
    {left right : List (ArithExpr F)} {before after : BuildState F}
    (compiled : constrainWords enable left right before = .ok ((), after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a) (hact : enable.denote a = 1) :
    left.map (ArithExpr.denote a) = right.map (ArithExpr.denote a) := by
  induction left generalizing right before with
  | nil =>
      cases right with
      | nil => rfl
      | cons => simp [constrainWords] at compiled
  | cons x xs ih =>
      cases right with
      | nil => simp [constrainWords] at compiled
      | cons y ys =>
          simp only [constrainWords] at compiled
          obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
          have hmidSat := (constrainWords_pure h2).toMono.satisfies hsat
          have hxy : x.denote a = y.denote a := by
            simp only [guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h1
            rw [← h1] at hmidSat
            have heq := hmidSat (.mul enable (.sub x y)) (by simp)
            change enable.denote a * (x.denote a - y.denote a) = 0 at heq
            simpa [hact, sub_eq_zero] using heq
          simp [hxy, ih h2]

theorem constrainValue_sound [Field F] {enable : ArithExpr F} {left right : Symbolic F}
    {before after : BuildState F}
    (compiled : constrainValue enable left right before = .ok ((), after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a) (hact : enable.denote a = 1) :
    left.map (ArithExpr.denote a) = right.map (ArithExpr.denote a) := by
  simp only [constrainValue] at compiled
  split at compiled
  · simp at compiled
  · rename_i hty
    have hsame : left.type = right.type := by simpa using hty
    have hws := constrainWords_sound compiled hsat hact
    cases left; cases right
    simp_all [MutWireValue.map]

mutual
  theorem validate_sound [Field F] [DecidableEq F] {layout : MutLayout}
      (proper : TuplePayloads layout) {enable : ArithExpr F} {words : List (ArithExpr F)}
      {before after : BuildState F} (compiled : validate layout enable words before = .ok ((), after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) (hact : enable.denote a = 1) :
      ∃ value, layout.decode (words.map (ArithExpr.denote a)) = some value := by
    cases layout with
    | field =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w rest => cases rest with
          | cons => simp [validate] at compiled
          | nil => exact ⟨.field (w.denote a), by simp [MutLayout.decode]⟩
    | ptr target =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w rest => cases rest with
          | cons => simp [validate] at compiled
          | nil => exact ⟨.ptr target (w.denote a), by simp [MutLayout.decode]⟩
    | mutPtr target =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w rest => cases rest with
          | cons => simp [validate] at compiled
          | nil => exact ⟨.mutPtr target (w.denote a), by simp [MutLayout.decode]⟩
    | mutSlice target =>
        cases words with
        | nil => simp [validate] at compiled
        | cons b rest => cases rest with
          | nil => simp [validate] at compiled
          | cons l rest2 => cases rest2 with
            | cons => simp [validate] at compiled
            | nil => exact ⟨.mutSlice target (b.denote a) (l.denote a), by simp [MutLayout.decode]⟩
    | tuple layouts =>
        obtain ⟨vs, hv⟩ := validateList_sound
          (by simpa only [TuplePayloads] using proper)
          (by simpa only [validate] using compiled) hsat hact
        exact ⟨.tuple vs, by simp [MutLayout.decode, hv]⟩
    | «enum» name constructors =>
        simp only [validate] at compiled
        cases parts : MutLayout.enumParts constructors.length (.const 0) words with
        | none => simp [parts] at compiled
        | some pair =>
            rcases pair with ⟨tag, payload⟩
            simp only [parts] at compiled
            split at compiled
            · simp at compiled
            · rename_i hlen
              have hlen' : payload.length = MutLayout.payloadWidth constructors := by simpa using hlen
              obtain ⟨tests, mid, h1, h2⟩ := bind_ok.mp compiled
              have hmidSat := (guarded_pure h2).toMono.satisfies hsat
              have hsumEq : (tests.map (ArithExpr.denote a)).sum = 1 := by
                simp only [guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h2
                rw [← h2] at hsat
                have heq := hsat (.mul enable (.sub (tests.foldl ArithExpr.add (.const 0)) (.const 1)))
                  (by simp)
                simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                  Scalar.Circuit.ArithExpr.denote_foldl_add, hact, sub_eq_zero] using heq
              rcases validateConstructors_sound (by simpa only [TuplePayloads] using proper)
                  h1 hmidSat hact with ⟨⟨ctor, args⟩, hdec⟩ | habsent
              · exact ⟨.construct name ctor args, by
                  simp [MutLayout.decode, enumParts_denote parts a, hlen', hdec]⟩
              · have hzero : (tests.map (ArithExpr.denote a)).sum = 0 :=
                  List.sum_eq_zero (by simpa using habsent)
                exact (zero_ne_one (hzero.symm.trans hsumEq)).elim
  termination_by structural layout

  theorem validateList_sound [Field F] [DecidableEq F] {layouts : List MutLayout}
      (proper : ∀ l ∈ layouts, TuplePayloads l) {enable : ArithExpr F} {words : List (ArithExpr F)}
      {before after : BuildState F}
      (compiled : validateList layouts enable words before = .ok ((), after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) (hact : enable.denote a = 1) :
      ∃ values, MutLayout.decodeList layouts (words.map (ArithExpr.denote a)) = some values := by
    cases layouts with
    | nil =>
        cases words with
        | nil => exact ⟨[], by simp [MutLayout.decodeList]⟩
        | cons => simp [validateList] at compiled
    | cons layout layouts =>
        simp only [validateList] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
          obtain ⟨hd, hhd⟩ := validate_sound (proper layout (by simp)) h1
            ((validateList_pure h2).toMono.satisfies hsat) hact
          obtain ⟨tl, htl⟩ := validateList_sound (fun l hl => proper l (by simp [hl])) h2 hsat hact
          exact ⟨hd :: tl, by simp [MutLayout.decodeList, ← List.map_take, ← List.map_drop, hhd, htl]⟩
  termination_by structural layouts

  theorem validateConstructors_sound [Field F] [DecidableEq F]
      {constructors : List (String × MutLayout)}
      (proper : ∀ p ∈ constructors, (∃ ls, p.2 = .tuple ls) ∧ TuplePayloads p.2)
      {enable tag : ArithExpr F} {payload tests : List (ArithExpr F)} {index : Nat}
      {before after : BuildState F}
      (compiled : validateConstructors constructors enable tag payload index before = .ok (tests, after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) (hact : enable.denote a = 1) :
      (∃ value, MutLayout.decodeConstructor constructors (tag.denote a)
        (payload.map (ArithExpr.denote a)) index = some value) ∨
        (∀ test ∈ tests, test.denote a = 0) := by
    cases constructors with
    | nil =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [validateConstructors] using compiled)
        exact Or.inr (by simp)
    | cons pair constructors =>
        rcases pair with ⟨name, layout⟩
        simp only [validateConstructors] at compiled
        obtain ⟨test, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨⟨⟩, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨tail, s4, h4, fin⟩ := bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have hs3Sat := (validateConstructors_pure h4).toMono.satisfies hsat
        have hs2Sat := (zeroWords_pure h3).toMono.satisfies hs3Sat
        have hs1Sat := (validate_pure h2).toMono.satisfies hs2Sat
        have hind := equalIndicator_sound h1 hs1Sat
        change test.denote a = if tag.denote a - (index : F) = 0 then 1 else 0 at hind
        by_cases htag : tag.denote a = (index : F)
        · have hsel : (ArithExpr.mul enable test).denote a = 1 := by
            simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hact, hind, htag]
          obtain ⟨⟨ls, htup⟩, hprop⟩ := proper (name, layout) (by simp)
          dsimp only at htup hprop
          obtain ⟨val, hval⟩ := validate_sound hprop h2 hs2Sat hsel
          have hty := mutLayout_decode_type hval
          rw [htup, MutLayout.type] at hty
          cases val with
          | field | ptr | mutPtr | mutSlice | construct => simp [MutValue.type] at hty
          | tuple vals =>
              have hpad : ((payload.map (ArithExpr.denote a)).drop layout.width).all
                  (fun x => decide (x = 0)) = true := by
                simpa [← List.map_drop] using zeroWords_sound h3 hs3Sat hsel
              exact Or.inl ⟨(name, vals), by
                simp [MutLayout.decodeConstructor, htag, ← List.map_take, hval, hpad]⟩
        · simp only [sub_eq_zero, htag, ↓reduceIte] at hind
          rcases validateConstructors_sound (fun p hp => proper p (by simp [hp])) h4 hsat hact
            with ⟨val, hval⟩ | habs
          · exact Or.inl ⟨val, by simp [MutLayout.decodeConstructor, htag, hval]⟩
          · exact Or.inr (by simpa [hind] using habs)
  termination_by structural constructors
end

theorem validateValue_sound [Field F] [DecidableEq F] {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) {enable : ArithExpr F} {wire : Symbolic F}
    {before after : BuildState F}
    (compiled : validateValue decls enable wire before = .ok ((), after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a) (hact : enable.denote a = 1) :
    ∃ value, (wire.map (ArithExpr.denote a)).decode decls = some value := by
  simp only [validateValue] at compiled
  obtain ⟨layout, _, h1, h2⟩ := bind_ok.mp compiled
  obtain ⟨hexp, rfl⟩ := getLayout_eq h1
  obtain ⟨v, hv⟩ := validate_sound (describes_tuplePayloads (MutDeclarations.layout_describes hexp))
    h2 hsat hact
  exact ⟨v, decode_of_layout checked hexp hv⟩

def PatternTest [Field F] [DecidableEq F] (decls : MutDeclarations)
    (matched : Option (MutEnvironment F)) (test : F)
    (bindings : List (String × MutWireValue F)) : Prop :=
  (∃ values, matched = some values ∧ test = 1 ∧ DecodesEnvironment decls bindings values) ∨
    (matched = none ∧ test = 0)

mutual
  theorem lowerPattern_sound [Field F] [DecidableEq F] {decls : MutDeclarations}
      (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
      {pattern : MutPattern F} {wire : Symbolic F} {test : ArithExpr F} {bindings : Locals F}
      {before after : BuildState F}
      (compiled : lowerPattern decls pattern wire before = .ok ((test, bindings), after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
      (test.denote a = 0 ∨ test.denote a = 1) ∧
        ∀ value, (wire.map (ArithExpr.denote a)).decode decls = some value →
          PatternTest decls (pattern.bindings value) (test.denote a)
            (localsEnvironment bindings a) := by
    cases pattern with
    | wildcard =>
        obtain ⟨hEq, rfl⟩ := pure_ok.mp (by simpa only [lowerPattern] using compiled)
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨Or.inr rfl, fun _ _ => Or.inl ⟨[], by simp [MutPattern.bindings], rfl, .nil⟩⟩
    | bind name =>
        obtain ⟨hEq, rfl⟩ := pure_ok.mp (by simpa only [lowerPattern] using compiled)
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨Or.inr rfl, fun value hdec => Or.inl
          ⟨[(name, value)], by simp [MutPattern.bindings], rfl, .cons ⟨rfl, hdec⟩ .nil⟩⟩
    | literal lit =>
        rcases wire with ⟨ty, ws⟩
        cases ty with
        | tuple _ | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at compiled
        | field =>
            cases ws with
            | nil => simp [lowerPattern] at compiled
            | cons w rest => cases rest with
              | cons => simp [lowerPattern] at compiled
              | nil =>
                  simp only [lowerPattern] at compiled
                  obtain ⟨ind, _, h1, fin⟩ := bind_ok.mp compiled
                  obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
                  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  have hex := equalIndicator_sound h1 hsat
                  have hex' : ind.denote a = if lit = w.denote a then 1 else 0 := by
                    change ind.denote a = (if w.denote a - lit = 0 then 1 else 0) at hex
                    simp only [sub_eq_zero] at hex
                    simpa only [eq_comm] using hex
                  refine ⟨by rw [hex']; split <;> simp, fun value hdec => ?_⟩
                  have hsame : MutValue.field (w.denote a) = value := by
                    change (MutWireValue.field (w.denote a)).decode decls = some value at hdec
                    simpa only [decode_field, Option.some.injEq] using hdec
                  subst value
                  by_cases hm : lit = w.denote a
                  · exact Or.inl ⟨[], by simp [MutPattern.bindings, hm], by simp [hex', hm], .nil⟩
                  · exact Or.inr ⟨by simp [MutPattern.bindings, hm], by simp [hex', hm]⟩
    | tuple pats =>
        rcases wire with ⟨ty, ws⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at compiled
        | tuple tys =>
            simp only [lowerPattern] at compiled
            obtain ⟨wires, _, h1, h2⟩ := bind_ok.mp compiled
            obtain ⟨rfl, _, _, _⟩ := splitValues_spec h1
            obtain ⟨hbool, hmatch⟩ := lowerPatterns_sound checked tags h2 hsat
            refine ⟨hbool, fun value hdec => ?_⟩
            obtain ⟨vals, rfl, hvs⟩ := splitValues_decode checked h1 hdec
            simpa only [MutPattern.bindings] using hmatch vals hvs
    | construct name ctor pats =>
        simp only [lowerPattern] at compiled
        split at compiled
        · simp at compiled
        · rename_i hty
          have hty' : wire.type = .enum name := by simpa using hty
          cases hf : decls.findEnum? name with
          | none => simp [hf] at compiled
          | some defn =>
              simp only [hf] at compiled
              cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
              | none => simp [hi] at compiled
              | some constructor =>
                  simp only [hi] at compiled
                  have hctorName : constructor.name = ctor := by
                    simpa using List.findIdx_of_getElem?_eq_some hi
                  rcases wire with ⟨ty, ws⟩
                  dsimp only at hty'; subst ty
                  cases hp : MutLayout.enumParts defn.constructors.length (.const 0) ws with
                  | none => simp [hp] at compiled
                  | some pair =>
                      rcases pair with ⟨tag, payload⟩
                      simp only [hp] at compiled
                      obtain ⟨layout, _, hl, r1⟩ := bind_ok.mp compiled
                      obtain ⟨hexp, rfl⟩ := getLayout_eq hl
                      obtain ⟨vals, _, hs, r2⟩ := bind_ok.mp r1
                      obtain ⟨rfl, _, _, _⟩ := splitValues_spec hs
                      obtain ⟨tagTest, _, ht, r3⟩ := bind_ok.mp r2
                      obtain ⟨⟨pTest, pBinds⟩, _, hp2, fin⟩ := bind_ok.mp r3
                      obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
                      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                      obtain ⟨hpBool, hpMatch⟩ := lowerPatterns_sound checked tags hp2 hsat
                      have htagEq := equalIndicator_sound ht ((lowerPatterns_pure hp2).toMono.satisfies hsat)
                      have htagEq' : tagTest.denote a =
                          if tag.denote a = ((defn.constructors.findIdx (·.name == ctor) : Nat) : F)
                          then 1 else 0 := by
                        simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, sub_eq_zero] using htagEq
                      refine ⟨?_, ?_⟩
                      · change tagTest.denote a * pTest.denote a = 0 ∨ tagTest.denote a * pTest.denote a = 1
                        rw [htagEq']; split <;> simp [hpBool]
                      · intro value hdec
                        obtain ⟨actual, args, rfl, htagM, hpayDec⟩ :=
                          enum_payload_decoded checked tags hf hi hexp hp hs hdec
                        rw [hctorName] at htagM hpayDec
                        by_cases hsame : actual = ctor
                        · have hsel := htagM.mpr hsame
                          have hm := hpMatch args (hpayDec hsame)
                          subst actual
                          simpa [PatternTest, MutPattern.bindings, htagEq', hsel,
                            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hm
                        · exact Or.inr ⟨by simp [MutPattern.bindings, Ne.symm hsame],
                            by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, htagEq',
                              mt htagM.mp hsame]⟩
  termination_by sizeOf pattern

  theorem lowerPatterns_sound [Field F] [DecidableEq F] {decls : MutDeclarations}
      (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
      {patterns : List (MutPattern F)} {wires : List (Symbolic F)}
      {test : ArithExpr F} {bindings : Locals F} {before after : BuildState F}
      (compiled : lowerPatterns decls patterns wires before = .ok ((test, bindings), after))
      {a : Var → F} (hsat : Satisfies after.constraints.toList a) :
      (test.denote a = 0 ∨ test.denote a = 1) ∧
        ∀ values, DecodesValues decls (wires.map (MutWireValue.map (ArithExpr.denote a))) values →
          PatternTest decls (MutPattern.bindingsList patterns values) (test.denote a)
            (localsEnvironment bindings a) := by
    cases patterns with
    | nil =>
        cases wires with
        | cons => simp [lowerPatterns] at compiled
        | nil =>
            obtain ⟨hEq, rfl⟩ := pure_ok.mp (by simpa only [lowerPatterns] using compiled)
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            refine ⟨Or.inr rfl, fun values hdec => ?_⟩
            cases hdec
            exact Or.inl ⟨[], by simp [MutPattern.bindingsList], rfl, .nil⟩
    | cons pat pats =>
        cases wires with
        | nil => simp [lowerPatterns] at compiled
        | cons w ws =>
            simp only [lowerPatterns] at compiled
            obtain ⟨⟨hd, hdB⟩, _, h1, r1⟩ := bind_ok.mp compiled
            obtain ⟨⟨tl, tlB⟩, _, h2, fin⟩ := bind_ok.mp r1
            obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            obtain ⟨htBool, htMatch⟩ := lowerPatterns_sound checked tags h2 hsat
            obtain ⟨hhBool, hhMatch⟩ := lowerPattern_sound checked tags h1
              ((lowerPatterns_pure h2).toMono.satisfies hsat)
            refine ⟨?_, ?_⟩
            · change hd.denote a * tl.denote a = 0 ∨ hd.denote a * tl.denote a = 1
              rcases hhBool with h0 | h1'
              · simp [h0]
              · simpa [h1'] using htBool
            · intro values hdec
              cases hdec with
              | cons hhd htl =>
                  rcases hhMatch _ hhd with ⟨hv, hm1, h1', hbd1⟩ | ⟨hm1, h0'⟩ <;>
                    rcases htMatch _ htl with ⟨tv, hm2, h2', hbd2⟩ | ⟨hm2, h0''⟩
                  · exact Or.inl ⟨hv ++ tv, by simp [MutPattern.bindingsList, hm1, hm2],
                      by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h1', h2'],
                      by simpa only [localsEnvironment_append] using forall₂_append hbd1 hbd2⟩
                  · exact Or.inr ⟨by simp [MutPattern.bindingsList, hm1, hm2],
                      by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0'']⟩
                  · exact Or.inr ⟨by simp [MutPattern.bindingsList, hm1],
                      by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0']⟩
                  · exact Or.inr ⟨by simp [MutPattern.bindingsList, hm1],
                      by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, h0']⟩
  termination_by sizeOf patterns
end

mutual
  theorem lowerPattern_matches [Field F] [DecidableEq F] {decls : MutDeclarations}
      (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
      {pattern : MutPattern F} {wire : Symbolic F} {test : ArithExpr F} {bindings : Locals F}
      {before after : BuildState F}
      (compiled : lowerPattern decls pattern wire before = .ok ((test, bindings), after))
      (irref : pattern.irrefutable decls = true) {a : Var → F} {value : MutValue F}
      (decoded : (wire.map (ArithExpr.denote a)).decode decls = some value) :
      ∃ values, pattern.bindings value = some values := by
    cases pattern with
    | wildcard => exact ⟨[], by simp [MutPattern.bindings]⟩
    | bind name => exact ⟨[(name, value)], by simp [MutPattern.bindings]⟩
    | literal _ => simp [MutPattern.irrefutable] at irref
    | tuple pats =>
        rcases wire with ⟨ty, ws⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at compiled
        | tuple tys =>
            simp only [lowerPattern] at compiled
            obtain ⟨wires, _, h1, h2⟩ := bind_ok.mp compiled
            obtain ⟨vals, rfl, hvs⟩ := splitValues_decode checked h1 decoded
            simpa only [MutPattern.bindings] using lowerPatterns_matches checked tags h2
              (by simpa [MutPattern.irrefutable] using irref) hvs
    | construct name ctor pats =>
        simp only [lowerPattern] at compiled
        split at compiled
        · simp at compiled
        · rename_i hty
          have hty' : wire.type = .enum name := by simpa using hty
          cases hf : decls.findEnum? name with
          | none => simp [hf] at compiled
          | some defn =>
              simp only [hf] at compiled
              cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
              | none => simp [hi] at compiled
              | some constructor =>
                  simp only [hi] at compiled
                  have hctorName : constructor.name = ctor := by
                    simpa using List.findIdx_of_getElem?_eq_some hi
                  have honly : defn.constructors = [constructor] ∧
                      (∀ p ∈ pats, p.irrefutable decls = true) := by
                    rcases defn with ⟨dn, ctors⟩
                    cases ctors with
                    | nil => simp [MutPattern.irrefutable, hf] at irref
                    | cons first others => cases others with
                      | cons => simp [MutPattern.irrefutable, hf] at irref
                      | nil =>
                          simp only [MutPattern.irrefutable, hf, Bool.and_eq_true, beq_iff_eq,
                            List.all_eq_true, List.mem_map, forall_exists_index, and_imp] at irref
                          have hsame : first = constructor := by
                            simpa [List.findIdx_cons, irref.1] using hi
                          subst first
                          exact ⟨rfl, by simpa using irref.2⟩
                  rcases wire with ⟨ty, ws⟩
                  dsimp only at hty'; subst ty
                  cases hp : MutLayout.enumParts defn.constructors.length (.const 0) ws with
                  | none => simp [hp] at compiled
                  | some pair =>
                      rcases pair with ⟨tag, payload⟩
                      simp only [hp] at compiled
                      obtain ⟨layout, _, hl, r1⟩ := bind_ok.mp compiled
                      obtain ⟨hexp, rfl⟩ := getLayout_eq hl
                      obtain ⟨vals, _, hs, r2⟩ := bind_ok.mp r1
                      obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, _, hp2, _⟩ := bind_ok.mp r3
                      obtain ⟨actual, args, rfl, _, hpayDec⟩ :=
                        enum_payload_decoded checked tags hf hi hexp hp hs decoded
                      have hwf := (MutWireValue.decode_spec decoded).2.1
                      have hsame : actual = ctor := by
                        by_contra hne
                        simp [MutValue.wellFormed, MutDeclarations.findConstructor?, hf, honly.1,
                          hctorName, Ne.symm hne] at hwf
                      obtain ⟨vs, hm⟩ := lowerPatterns_matches checked tags hp2 honly.2
                        (hpayDec (hsame.trans hctorName.symm))
                      exact ⟨vs, by simpa [MutPattern.bindings, hsame] using hm⟩
  termination_by sizeOf pattern

  theorem lowerPatterns_matches [Field F] [DecidableEq F] {decls : MutDeclarations}
      (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
      {patterns : List (MutPattern F)} {wires : List (Symbolic F)}
      {test : ArithExpr F} {bindings : Locals F} {before after : BuildState F}
      (compiled : lowerPatterns decls patterns wires before = .ok ((test, bindings), after))
      (irref : ∀ p ∈ patterns, p.irrefutable decls = true)
      {a : Var → F} {values : List (MutValue F)}
      (decoded : DecodesValues decls (wires.map (MutWireValue.map (ArithExpr.denote a))) values) :
      ∃ bindings, MutPattern.bindingsList patterns values = some bindings := by
    cases patterns with
    | nil =>
        cases wires with
        | cons => simp [lowerPatterns] at compiled
        | nil => cases decoded; exact ⟨[], by simp [MutPattern.bindingsList]⟩
    | cons pat pats =>
        cases wires with
        | nil => simp [lowerPatterns] at compiled
        | cons w ws =>
            simp only [lowerPatterns] at compiled
            obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
            obtain ⟨_, _, h2, _⟩ := bind_ok.mp r1
            cases decoded with
            | cons hhd htl =>
                obtain ⟨hd, hm1⟩ := lowerPattern_matches checked tags h1 (irref _ (by simp)) hhd
                obtain ⟨tl, hm2⟩ := lowerPatterns_matches checked tags h2
                  (fun p hp => irref p (by simp [hp])) htl
                exact ⟨hd ++ tl, by simp [MutPattern.bindingsList, hm1, hm2]⟩
  termination_by sizeOf patterns
end

theorem lowerPattern_irrefutable [Field F] [DecidableEq F] {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
    {pattern : MutPattern F} {wire : Symbolic F} {test : ArithExpr F} {bindings : Locals F}
    {before after : BuildState F}
    (compiled : lowerPattern decls pattern wire before = .ok ((test, bindings), after))
    (irref : pattern.irrefutable decls = true) {a : Var → F}
    (hsat : Satisfies after.constraints.toList a) {value : MutValue F}
    (decoded : (wire.map (ArithExpr.denote a)).decode decls = some value) :
    test.denote a = 1 := by
  obtain ⟨vs, hm⟩ := lowerPattern_matches checked tags compiled irref decoded
  rcases (lowerPattern_sound checked tags compiled hsat).2 value decoded with ⟨_, _, h1, _⟩ | ⟨hnone, _⟩
  · exact h1
  · rw [hm] at hnone; cases hnone

end Compiler

/-! ## 5. Theorem 5: Single-Row Local Soundness (`lowerExpr_sound` & `lowerFunction_sound`) -/

/-- Schema of wire RAM: maps each allocated RAM index to `(fieldAddress, cellType)`.
Invariant across in-place `write` operations (which preserve cell types) and append-only under `alloc`. -/
def ramSchema (wr : List (F × MutValue F)) : List (F × MutTy) :=
  wr.map fun p => (p.1, p.2.type)

/-- Relation connecting a source value `MutSourceValue F` (with `Nat` heap/RAM indices)
to a decoded wire value `MutValue F` (with `F` addresses) under decoded `rom`, `heap`,
and `schema := ramSchema wr`. -/
inductive Represents [NatCast F] [Add F] [Zero F]
    (rom : MutROM F) (heap : MutHeap F) (schema : List (F × MutTy)) :
    MutSourceValue F → MutValue F → Prop where
  | field (x : F) : Represents rom heap schema (.field x) (.field x)
  | tuple (items : List.Forall₂ (Represents rom heap schema) xs ys) :
      Represents rom heap schema (.tuple xs) (.tuple ys)
  | construct (items : List.Forall₂ (Represents rom heap schema) xs ys) :
      Represents rom heap schema (.construct name ctor xs) (.construct name ctor ys)
  | ptr {target : MutTy} {index : Nat} {addr : F} {source : MutSourceValue F} {wire : MutValue F}
      (inHeap : heap[index]? = some source)
      (inRom : (addr, wire) ∈ rom.entries)
      (targetEq : source.type = target)
      (wireTy : wire.type = target)
      (contents : Represents rom heap schema source wire) :
      Represents rom heap schema (.ptr target index) (.ptr target addr)
  | mutPtr {target : MutTy} {index : Nat} {addr : F}
      (inSchema : schema[index]? = some (addr, target)) :
      Represents rom heap schema (.mutPtr target index) (.mutPtr target addr)
  | mutSlice {target : MutTy} {base len : Nat} {baseF : F}
      (hlen : len < sliceBound)
      (hzero : len = 0 → base = 0 ∧ baseF = 0)
      (hcells : ∀ k < len, schema[base + k]? = some (baseF + (k : F), target)) :
      Represents rom heap schema (.mutSlice target base len) (.mutSlice target baseF (len : F))

/-- Environment-level `Represents` lifting. -/
abbrev RepresentsEnv [NatCast F] [Add F] [Zero F]
    (rom : MutROM F) (heap : MutHeap F) (schema : List (F × MutTy))
    (sEnv : MutEnvironment F Nat) (wEnv : MutEnvironment F) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ Represents rom heap schema p.2 q.2) sEnv wEnv

theorem Represents.type_eq [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap : MutHeap F} {schema : List (F × MutTy)}
    {s : MutSourceValue F} {w : MutValue F} (h : Represents rom heap schema s w) :
    s.type = w.type := by
  induction h using Represents.rec
    (motive_2 := fun xs ys _ => xs.map MutValue.type = ys.map MutValue.type) with
  | field | ptr | mutPtr | mutSlice => simp [MutValue.type]
  | tuple _ ih => simp [MutValue.type, ih]
  | construct _ _ => simp [MutValue.type]
  | nil => rfl
  | cons _ _ h1 h2 => simp [h1, h2]

theorem Represents.wellFormed [NatCast F] [Add F] [Zero F]
    {decls : MutDeclarations} {rom : MutROM F} {heap : MutHeap F}
    {schema : List (F × MutTy)} {s : MutSourceValue F} {w : MutValue F}
    (h : Represents rom heap schema s w) (hwf : w.wellFormed decls = true) :
    s.wellFormed decls = true := by
  have main : w.wellFormed decls = true → s.wellFormed decls = true := by
    refine Represents.rec
      (motive_1 := fun s w _ => w.wellFormed decls = true → s.wellFormed decls = true)
      (motive_2 := fun xs ys _ => (∀ y ∈ ys, y.wellFormed decls = true) →
        ∀ x ∈ xs, x.wellFormed decls = true)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro _ _; simp
    · intro _ _ _ ih hwf'
      exact (MutValue.wellFormed_tuple _ _).mpr (ih ((MutValue.wellFormed_tuple _ _).mp hwf'))
    · intro _ _ _ _ items ih hwf'
      obtain ⟨ctor, hfc, htys, hwfYs⟩ := (MutValue.wellFormed_construct _ _ _ _).mp hwf'
      have htyEq : ∀ {xs : List (MutSourceValue F)} {ys : List (MutValue F)},
          List.Forall₂ (Represents rom heap schema) xs ys →
          xs.map MutValue.type = ys.map MutValue.type := by
        intro xs ys hr
        induction hr with
        | nil => rfl
        | cons hd _ ih' => simp [hd.type_eq, ih']
      exact (MutValue.wellFormed_construct _ _ _ _).mpr
        ⟨ctor, hfc, (htyEq items).trans htys, ih hwfYs⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _; simp
    · intro _ _ _ _ _; simp
    · intro _ _ _ _ _ _ _ _; simp
    · intro _ _ hx; cases hx
    · intro _ _ _ _ _ _ ih1 ih2 hall x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ih1 (hall _ (by simp))
      · exact ih2 (fun y hy => hall y (by simp [hy])) x hx
  exact main hwf

theorem Represents.mono [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap heap' : MutHeap F}
    {schema schema' : List (F × MutTy)} (hHeap : heap <+: heap') (hSchema : schema <+: schema')
    {s : MutSourceValue F} {w : MutValue F}
    (h : Represents rom heap schema s w) : Represents rom heap' schema' s w := by
  induction h using Represents.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (Represents rom heap' schema') xs ys) with
  | field x => exact .field x
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr hH hR ht hwt _ ih =>
      obtain ⟨rest, rfl⟩ := hHeap
      exact .ptr (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hH).1]; exact hH)
        hR ht hwt ih
  | mutPtr hS =>
      obtain ⟨rest, rfl⟩ := hSchema
      exact .mutPtr (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hS).1]; exact hS)
  | mutSlice hlen hzero hcells =>
      obtain ⟨rest, rfl⟩ := hSchema
      exact .mutSlice hlen hzero fun k hk => by
        have hkS := hcells k hk
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hkS).1]
        exact hkS
  | nil => exact .nil
  | cons _ _ h1 h2 => exact .cons h1 h2

theorem RepresentsEnv.mono [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap heap' : MutHeap F}
    {schema schema' : List (F × MutTy)} (hHeap : heap <+: heap') (hSchema : schema <+: schema')
    {sEnv : MutEnvironment F Nat} {wEnv : MutEnvironment F}
    (h : RepresentsEnv rom heap schema sEnv wEnv) :
    RepresentsEnv rom heap' schema' sEnv wEnv :=
  h.imp fun _ _ hp => ⟨hp.1, hp.2.mono hHeap hSchema⟩

theorem RepresentsEnv.find [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap : MutHeap F} {schema : List (F × MutTy)}
    {sEnv : MutEnvironment F Nat} {wEnv : MutEnvironment F}
    (h : RepresentsEnv rom heap schema sEnv wEnv) (name : String) {w : MutValue F}
    (hf : wEnv.find? (·.1 == name) = some (name, w)) :
    ∃ s, sEnv.find? (·.1 == name) = some (name, s) ∧ Represents rom heap schema s w := by
  induction h with
  | nil => simp at hf
  | @cons p q ps qs head _ ih =>
      rcases p with ⟨n1, s1⟩
      rcases q with ⟨n2, w2⟩
      rcases head with ⟨rfl, hrep⟩
      simp only [List.find?_cons] at hf ⊢
      cases hb : (n1 == name)
      · simp only [hb] at hf ⊢; exact ih hf
      · simp only [hb, Option.some.injEq, Prod.mk.injEq] at hf ⊢
        rcases hf with ⟨rfl, rfl⟩
        exact ⟨s1, ⟨rfl, rfl⟩, hrep⟩

theorem RepresentsEnv.zip [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap : MutHeap F} {schema : List (F × MutTy)}
    {names : List String} {sArgs : List (MutSourceValue F)} {wArgs : List (MutValue F)}
    (h : List.Forall₂ (Represents rom heap schema) sArgs wArgs) :
    RepresentsEnv rom heap schema (names.zip sArgs) (names.zip wArgs) := by
  induction h generalizing names with
  | nil => simp [List.zip_nil_right]
  | cons hd _ ih =>
      cases names with
      | nil => exact .nil
      | cons n ns => exact .cons ⟨rfl, hd⟩ (ih (names := ns))

mutual
  theorem Represents.of_constant [NatCast F] [Add F] [Zero F]
      (rom : MutROM F) (heap : MutHeap F) (schema : List (F × MutTy))
      (c : MutConstant F) : Represents rom heap schema c.toValue c.toValue := by
    cases c with
    | field x =>
        simp only [MutConstant.toValue, MutValue.mapAddress]
        exact .field x
    | ptr _ a => exact Empty.elim a
    | mutPtr _ a => exact Empty.elim a
    | mutSlice _ a _ => exact Empty.elim a
    | tuple xs =>
        simp only [MutConstant.toValue, MutValue.mapAddress]
        exact .tuple (Represents.of_constantList rom heap schema xs)
    | construct name ctor xs =>
        simp only [MutConstant.toValue, MutValue.mapAddress]
        exact .construct (Represents.of_constantList rom heap schema xs)
  termination_by sizeOf c

  theorem Represents.of_constantList [NatCast F] [Add F] [Zero F]
      (rom : MutROM F) (heap : MutHeap F)
      (schema : List (F × MutTy)) (cs : List (MutConstant F)) :
      List.Forall₂ (Represents rom heap schema)
        (cs.map (MutValue.mapAddress Empty.elim))
        (cs.map (MutValue.mapAddress Empty.elim)) := by
    cases cs with
    | nil => exact .nil
    | cons c cs =>
        exact .cons (Represents.of_constant rom heap schema c)
          (Represents.of_constantList rom heap schema cs)
  termination_by sizeOf cs
end

theorem Represents.eq_of_pointerFree [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap : MutHeap F}
    {schema : List (F × MutTy)} {s : MutSourceValue F} {w : MutValue F}
    (h : Represents rom heap schema s w) (hpf : w.pointerFree = true) :
    ∃ c : MutConstant F, s = c.toValue ∧ w = c.toValue := by
  have main : w.pointerFree = true → ∃ c : MutConstant F, s = c.toValue ∧ w = c.toValue := by
    refine Represents.rec
      (motive_1 := fun s w _ => w.pointerFree = true →
        ∃ c : MutConstant F, s = c.toValue ∧ w = c.toValue)
      (motive_2 := fun xs ys _ => (∀ y ∈ ys, y.pointerFree = true) →
        ∃ cs : List (MutConstant F),
          xs = cs.map MutConstant.toValue ∧ ys = cs.map MutConstant.toValue)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro x _; exact ⟨.field x, by simp [MutConstant.toValue, MutValue.mapAddress],
        by simp [MutConstant.toValue, MutValue.mapAddress]⟩
    · intro _ _ _ ih hpf'
      obtain ⟨cs, h1, h2⟩ := ih (by simpa [MutValue.pointerFree] using hpf')
      exact ⟨.tuple cs,
        by rw [h1]; simp only [MutConstant.toValue, MutValue.mapAddress]; rfl,
        by rw [h2]; simp only [MutConstant.toValue, MutValue.mapAddress]; rfl⟩
    · intro _ _ _ _ _ ih hpf'
      obtain ⟨cs, h1, h2⟩ := ih (by simpa [MutValue.pointerFree] using hpf')
      exact ⟨.construct _ _ cs,
        by rw [h1]; simp only [MutConstant.toValue, MutValue.mapAddress]; rfl,
        by rw [h2]; simp only [MutConstant.toValue, MutValue.mapAddress]; rfl⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ hpf'; simp [MutValue.pointerFree] at hpf'
    · intro _ _ _ _ hpf'; simp [MutValue.pointerFree] at hpf'
    · intro _ _ _ _ _ _ _ hpf'; simp [MutValue.pointerFree] at hpf'
    · intro _; exact ⟨[], rfl, rfl⟩
    · intro _ _ _ _ _ _ ih1 ih2 hall
      obtain ⟨c, hc1, hc2⟩ := ih1 (hall _ (by simp))
      obtain ⟨cs, hcs1, hcs2⟩ := ih2 (fun y hy => hall y (by simp [hy]))
      exact ⟨c :: cs, by simp [hc1, hcs1], by simp [hc2, hcs2]⟩
  exact main hpf

mutual
  private theorem mutConstant_toValue_injective {a b : MutConstant F}
      (h : (a.toValue : MutValue F) = b.toValue) : a = b := by
    cases a with
    | field x =>
        cases b with
        | field y => simpa [MutConstant.toValue, MutValue.mapAddress] using h
        | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
        | tuple _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at h
    | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
    | tuple xs =>
        cases b with
        | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
        | field _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at h
        | tuple ys =>
            simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.tuple.injEq] at h
            exact congrArg MutValue.tuple (mutConstant_toValueList_injective h)
    | construct n c xs =>
        cases b with
        | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
        | field _ | tuple _ => simp [MutConstant.toValue, MutValue.mapAddress] at h
        | construct n' c' ys =>
            simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.construct.injEq] at h
            rcases h with ⟨rfl, rfl, hxs⟩
            exact congrArg (MutValue.construct n c) (mutConstant_toValueList_injective hxs)
  termination_by sizeOf a

  private theorem mutConstant_toValueList_injective {xs ys : List (MutConstant F)}
      (h : xs.map (MutValue.mapAddress Empty.elim : MutConstant F → MutValue F) =
           ys.map (MutValue.mapAddress Empty.elim : MutConstant F → MutValue F)) : xs = ys := by
    cases xs with
    | nil => cases ys <;> simp_all
    | cons x xs =>
        cases ys with
        | nil => simp at h
        | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at h
            exact congrArg₂ List.cons (mutConstant_toValue_injective h.1)
              (mutConstant_toValueList_injective h.2)
  termination_by sizeOf xs
end

theorem Represents.inv_mutSlice [NatCast F] [Add F] [Zero F]
    {rom : MutROM F} {heap : MutHeap F} {schema : List (F × MutTy)}
    {s : MutSourceValue F} {target : MutTy} {baseF lenF : F}
    (h : Represents rom heap schema s (.mutSlice target baseF lenF)) :
    ∃ sBase sLen,
      s = .mutSlice target sBase sLen ∧
      lenF = (sLen : F) ∧
      sLen < sliceBound ∧
      (sLen = 0 → sBase = 0 ∧ baseF = 0) ∧
      (∀ k < sLen, schema[sBase + k]? = some (baseF + (k : F), target)) := by
  generalize hw : MutValue.mutSlice target baseF lenF = w at h
  cases h with
  | field | tuple | construct | ptr | mutPtr => cases hw
  | @mutSlice _ sBase sLen _ hlen hzero hcells =>
      rcases MutValue.mutSlice.inj hw with ⟨rfl, rfl, hLenEq⟩
      exact ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩

theorem Represents.heapValueEq [Field F] {rom : MutROM F} {heap : MutHeap F}
    {schema : List (F × MutTy)}
    (hrom : rom.Valid) (hnodup : (schema.map Prod.fst).Nodup)
    (hSmall : OfflineRam.SmallCast F sliceBound)
    {s₁ s₂ : MutSourceValue F} {w : MutValue F}
    (h₁ : Represents rom heap schema s₁ w) (h₂ : Represents rom heap schema s₂ w) :
    HeapValueEq heap s₁ s₂ := by
  have main : ∀ s₂, Represents rom heap schema s₂ w → HeapValueEq heap s₁ s₂ := by
    refine Represents.rec
      (motive_1 := fun s₁ w _ => ∀ s₂, Represents rom heap schema s₂ w → HeapValueEq heap s₁ s₂)
      (motive_2 := fun xs₁ ys _ => ∀ xs₂, List.Forall₂ (Represents rom heap schema) xs₂ ys →
        List.Forall₂ (HeapValueEq heap) xs₁ xs₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁
    · intro x s₂ h₂; cases h₂; exact .refl _
    · intro _ _ _ ih s₂ h₂
      cases h₂ with | tuple h2 => exact .tuple (ih _ h2)
    · intro _ _ _ _ _ ih s₂ h₂
      cases h₂ with | construct h2 => exact .construct (ih _ h2)
    · intro target i₁ addr src₁ w₁ hH₁ hR₁ ht₁ hwt₁ _ ih s₂ h₂
      cases h₂ with
      | ptr hH₂ hR₂ ht₂ hwt₂ rep₂ =>
          have hwEq : w₁ = _ := hrom (addr, w₁) hR₁ (addr, _) hR₂ rfl (hwt₁.trans hwt₂.symm)
          subst hwEq
          exact .ptr hH₁ hH₂ ht₁ ht₂ (ih _ rep₂)
    · intro target i₁ addr hS₁ s₂ h₂
      cases h₂ with
      | @mutPtr _ i₂ _ hS₂ =>
          have hi : i₁ = i₂ := Compiler.nodup_index hnodup (i := i₁) (j := i₂) (value := addr)
            (by simp [List.getElem?_map, hS₁]) (by simp [List.getElem?_map, hS₂])
          subst hi
          exact .refl _
    · intro target b₁ l₁ baseF hlen₁ hzero₁ hcells₁ s₂ h₂
      obtain ⟨b₂, l₂, rfl, hLenEq, hlen₂, hzero₂, hcells₂⟩ := h₂.inv_mutSlice
      have hl : l₁ = l₂ := OfflineRam.smallCast_inj hSmall hlen₁ hlen₂ hLenEq
      subst hl
      by_cases h0 : l₁ = 0
      · have hb1 : b₁ = 0 := (hzero₁ h0).1
        have hb2 : b₂ = 0 := (hzero₂ h0).1
        subst hb1; subst hb2
        exact .refl _
      · have hpos : 0 < l₁ := Nat.pos_of_ne_zero h0
        have hS₁ := hcells₁ 0 hpos
        have hS₂ := hcells₂ 0 hpos
        simp only [Nat.add_zero] at hS₁ hS₂
        have hb : b₁ = b₂ := Compiler.nodup_index hnodup (i := b₁) (j := b₂)
          (value := baseF + ((0 : Nat) : F))
          (by simp [List.getElem?_map, hS₁]) (by simp [List.getElem?_map, hS₂])
        subst hb
        exact .refl _
    · intro xs₂ h₂; cases h₂; exact .nil
    · intro _ _ _ _ _ _ ih1 ih2 xs₂ h₂
      cases h₂ with | cons h1 h2 => exact .cons (ih1 _ h1) (ih2 _ h2)
  exact main s₂ h₂

mutual
  theorem Represents.pattern_bindings [NatCast F] [Add F] [Zero F] [DecidableEq F]
      {rom : MutROM F} {heap : MutHeap F}
      {schema : List (F × MutTy)} {pat : MutPattern F} {s : MutSourceValue F} {w : MutValue F}
      (h : Represents rom heap schema s w) :
      (∀ wBinds, pat.bindings w = some wBinds →
        ∃ sBinds, pat.bindings s = some sBinds ∧ RepresentsEnv rom heap schema sBinds wBinds) ∧
      (pat.bindings w = none → pat.bindings s = none) := by
    cases pat with
    | wildcard =>
        exact ⟨fun _ hm => ⟨[], by simp [MutPattern.bindings], by
          simp only [MutPattern.bindings, Option.some.injEq] at hm; subst hm; exact .nil⟩,
          fun hm => by simp [MutPattern.bindings] at hm⟩
    | bind name =>
        exact ⟨fun _ hm => ⟨[(name, s)], by simp [MutPattern.bindings], by
          simp only [MutPattern.bindings, Option.some.injEq] at hm; subst hm
          exact .cons ⟨rfl, h⟩ .nil⟩,
          fun hm => by simp [MutPattern.bindings] at hm⟩
    | literal lit =>
        cases h with
        | field x =>
            constructor
            · intro wBinds hm
              by_cases hx : lit = x
              · simp only [MutPattern.bindings, hx, ↓reduceIte, Option.some.injEq] at hm
                subst wBinds
                exact ⟨[], by simp [MutPattern.bindings, hx], .nil⟩
              · simp [MutPattern.bindings, hx] at hm
            · intro hm
              simpa [MutPattern.bindings] using hm
        | tuple | construct | ptr | mutPtr | mutSlice =>
            exact ⟨fun _ hm => by simp [MutPattern.bindings] at hm,
              fun _ => by simp [MutPattern.bindings]⟩
    | tuple pats =>
        cases h with
        | tuple items =>
            simpa only [MutPattern.bindings] using Represents.pattern_bindingsList items
        | field | construct | ptr | mutPtr | mutSlice =>
            exact ⟨fun _ hm => by simp [MutPattern.bindings] at hm,
              fun _ => by simp [MutPattern.bindings]⟩
    | construct name ctor pats =>
        cases h with
        | @construct xs ys en cn items =>
            by_cases hm : name = en ∧ ctor = cn
            · rcases hm with ⟨rfl, rfl⟩
              simpa [MutPattern.bindings] using Represents.pattern_bindingsList items
            · constructor
              · intro _ h'; simp [MutPattern.bindings, hm] at h'
              · intro _; simp [MutPattern.bindings, hm]
        | field | tuple | ptr | mutPtr | mutSlice =>
            exact ⟨fun _ hm => by simp [MutPattern.bindings] at hm,
              fun _ => by simp [MutPattern.bindings]⟩
  termination_by sizeOf pat

  theorem Represents.pattern_bindingsList [NatCast F] [Add F] [Zero F] [DecidableEq F]
      {rom : MutROM F} {heap : MutHeap F}
      {schema : List (F × MutTy)} {pats : List (MutPattern F)}
      {ss : List (MutSourceValue F)} {ws : List (MutValue F)}
      (h : List.Forall₂ (Represents rom heap schema) ss ws) :
      (∀ wBinds, MutPattern.bindingsList pats ws = some wBinds →
        ∃ sBinds, MutPattern.bindingsList pats ss = some sBinds ∧
          RepresentsEnv rom heap schema sBinds wBinds) ∧
      (MutPattern.bindingsList pats ws = none → MutPattern.bindingsList pats ss = none) := by
    cases pats with
    | nil =>
        cases h with
        | nil =>
            exact ⟨fun _ hm => ⟨[], by simp [MutPattern.bindingsList], by
              simp only [MutPattern.bindingsList, Option.some.injEq] at hm; subst hm; exact .nil⟩,
              fun hm => by simp [MutPattern.bindingsList] at hm⟩
        | cons =>
            exact ⟨fun _ hm => by simp [MutPattern.bindingsList] at hm,
              fun _ => by simp [MutPattern.bindingsList]⟩
    | cons pat pats =>
        cases h with
        | nil =>
            exact ⟨fun _ hm => by simp [MutPattern.bindingsList] at hm,
              fun _ => by simp [MutPattern.bindingsList]⟩
        | @cons sHead wHead sTail wTail hd tl =>
            have h1 := Represents.pattern_bindings (pat := pat) hd
            have h2 := Represents.pattern_bindingsList (pats := pats) tl
            constructor
            · intro wBinds hm
              simp only [MutPattern.bindingsList] at hm ⊢
              obtain ⟨wb1, hwb1, rest⟩ := Option.bind_eq_some_iff.mp hm
              obtain ⟨wb2, hwb2, fin⟩ := Option.bind_eq_some_iff.mp rest
              simp only [Option.pure_def, Option.some.injEq] at fin
              subst wBinds
              obtain ⟨sb1, hsb1, hr1⟩ := h1.1 wb1 hwb1
              obtain ⟨sb2, hsb2, hr2⟩ := h2.1 wb2 hwb2
              exact ⟨sb1 ++ sb2, by simp [hsb1, hsb2], Compiler.forall₂_append hr1 hr2⟩
            · intro hm
              simp only [MutPattern.bindingsList] at hm ⊢
              cases hwb1 : pat.bindings wHead with
              | none => simp [h1.2 hwb1]
              | some wb1 =>
                  simp only [hwb1] at hm
                  obtain ⟨sb1, hsb1, _⟩ := h1.1 wb1 hwb1
                  cases hwb2 : MutPattern.bindingsList pats wTail with
                  | none => simp [hsb1, h2.2 hwb2]
                  | some wb2 => simp [hwb2] at hm
  termination_by sizeOf pats
end

/-- Synchronization invariant between source `ram` and wire RAM `wr = [(addr, wireVal)]`. -/
structure RamSync [NatCast F] [Add F] [Zero F] (rom : MutROM F) (heap : MutHeap F)
    (ram : MutRam F) (wr : List (F × MutValue F)) : Prop where
  nodup : (wr.map Prod.fst).Nodup
  rel : List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2) ram wr

theorem RamSync.schema_nodup [NatCast F] [Add F] [Zero F] {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)} (h : RamSync rom heap ram wr) :
    ((ramSchema wr).map Prod.fst).Nodup := by
  simpa [ramSchema, List.map_map, Function.comp_def] using h.nodup

theorem RamSync.mono_heap [NatCast F] [Add F] [Zero F] {rom : MutROM F} {heap heap' : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    (hHeap : heap <+: heap') (h : RamSync rom heap ram wr) :
    RamSync rom heap' ram wr :=
  ⟨h.nodup, h.rel.imp fun _ _ hr => hr.mono hHeap (List.prefix_refl _)⟩

theorem RamSync.alloc [NatCast F] [Add F] [Zero F] {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {s : MutSourceValue F} {w : MutValue F} {addr : F}
    (hsync : RamSync rom heap ram wr)
    (hrep : Represents rom heap (ramSchema wr) s w)
    (hfresh : addr ∉ wr.map Prod.fst) :
    ramSchema wr <+: ramSchema (wr ++ [(addr, w)]) ∧
    RamSync rom heap (ram ++ [s]) (wr ++ [(addr, w)]) ∧
    Represents rom heap (ramSchema (wr ++ [(addr, w)])) (.mutPtr s.type ram.length) (.mutPtr w.type addr) := by
  have hpref : ramSchema wr <+: ramSchema (wr ++ [(addr, w)]) :=
    ⟨[(addr, w.type)], by simp [ramSchema]⟩
  have hnodup' : ((wr ++ [(addr, w)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hsync.nodup, by simp, fun x hx y hy => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; intro hEq; subst hEq; exact hfresh hx⟩
  have hrel' : List.Forall₂ (fun s' p => Represents rom heap (ramSchema (wr ++ [(addr, w)])) s' p.2)
      (ram ++ [s]) (wr ++ [(addr, w)]) :=
    Compiler.forall₂_append
      (hsync.rel.imp (fun _ _ hr => hr.mono (List.prefix_refl _) hpref))
      (.cons (hrep.mono (List.prefix_refl _) hpref) .nil)
  have hlen : ram.length = wr.length := hsync.rel.length_eq
  have hptr : Represents rom heap (ramSchema (wr ++ [(addr, w)]))
      (.mutPtr s.type ram.length) (.mutPtr w.type addr) := by
    rw [hrep.type_eq]
    refine .mutPtr ?_
    simp [ramSchema, hlen]
  exact ⟨hpref, ⟨hnodup', hrel'⟩, hptr⟩

theorem RamSync.allocSlice [Field F] {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {s : MutSourceValue F} {w : MutValue F} {baseF : F} {len : Nat}
    (hSmall : OfflineRam.SmallCast F sliceBound)
    (hsync : RamSync rom heap ram wr)
    (hrep : Represents rom heap (ramSchema wr) s w)
    (hlenPos : 1 ≤ len) (hlenLt : len < sliceBound)
    (hfresh : ∀ k < len, baseF + (k : F) ∉ wr.map Prod.fst) :
    let ext := (List.range len).map (fun (k : Nat) => (baseF + (k : F), w))
    ramSchema wr <+: ramSchema (wr ++ ext) ∧
    RamSync rom heap (ram ++ List.replicate len s) (wr ++ ext) ∧
    Represents rom heap (ramSchema (wr ++ ext))
      (.mutSlice s.type (if len = 0 then 0 else ram.length) len)
      (.mutSlice w.type baseF (len : F)) := by
  intro ext
  have hpref : ramSchema wr <+: ramSchema (wr ++ ext) :=
    ⟨ramSchema ext, by simp [ramSchema]⟩
  have hmap : ext.map Prod.fst = (List.range len).map (fun (k : Nat) => baseF + (k : F)) := by
    simp [ext, List.map_map, Function.comp_def]
  have hextNodup : (ext.map Prod.fst).Nodup := by
    rw [hmap]
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr ?_
    intro k₁ hk₁ k₂ hk₂ heq
    rw [List.mem_range] at hk₁ hk₂
    have hcast : (k₁ : F) = (k₂ : F) := add_left_cancel heq
    exact OfflineRam.smallCast_inj hSmall (lt_trans hk₁ hlenLt) (lt_trans hk₂ hlenLt) hcast
  have hnodup' : ((wr ++ ext).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hsync.nodup, hextNodup, fun x hx y hy hEq => ?_⟩
    subst hEq
    rw [hmap, List.mem_map] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    rw [List.mem_range] at hk
    exact hfresh k hk hx
  have hextRel : List.Forall₂
      (fun s' p => Represents rom heap (ramSchema (wr ++ ext)) s' p.2)
      (List.replicate len s) ext := by
    have hrep' : Represents rom heap (ramSchema (wr ++ ext)) s w :=
      hrep.mono (List.prefix_refl _) hpref
    have hgen : ∀ (xs : List Nat),
        List.Forall₂ (fun s' p => Represents rom heap (ramSchema (wr ++ ext)) s' p.2)
          (List.replicate xs.length s) (xs.map (fun (k : Nat) => (baseF + (k : F), w))) := by
      intro xs
      induction xs with
      | nil => exact .nil
      | cons _ _ ih => exact .cons hrep' ih
    simpa [ext, List.length_range] using hgen (List.range len)
  have hrel' : List.Forall₂ (fun s' p => Represents rom heap (ramSchema (wr ++ ext)) s' p.2)
      (ram ++ List.replicate len s) (wr ++ ext) :=
    Compiler.forall₂_append
      (hsync.rel.imp (fun _ _ hr => hr.mono (List.prefix_refl _) hpref))
      hextRel
  have hlen : ram.length = wr.length := hsync.rel.length_eq
  have hne0 : len ≠ 0 := by omega
  have hslice : Represents rom heap (ramSchema (wr ++ ext))
      (.mutSlice s.type (if len = 0 then 0 else ram.length) len)
      (.mutSlice w.type baseF (len : F)) := by
    simp only [hne0, ↓reduceIte, hrep.type_eq]
    refine .mutSlice hlenLt (fun h0 => (hne0 h0).elim) ?_
    intro k hk
    rw [ramSchema, List.map_append, List.getElem?_append_right (by simp [hlen])]
    simp only [List.length_map, ← hlen, Nat.add_sub_cancel_left]
    simp [ext, List.getElem?_map, List.getElem?_range hk]
  exact ⟨hpref, ⟨hnodup', hrel'⟩, hslice⟩

theorem RamSync.read [NatCast F] [Add F] [Zero F] {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {target : MutTy} {idx : Nat} {addr : F} {wVal : MutValue F}
    (hsync : RamSync rom heap ram wr)
    (hschema : (ramSchema wr)[idx]? = some (addr, target))
    (hmem : (addr, wVal) ∈ wr) :
    ∃ sCell, readRam ram (.mutPtr target idx) = .ok sCell ∧
      Represents rom heap (ramSchema wr) sCell wVal := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hidxEq : idx = j := Compiler.nodup_index hsync.nodup
    (by
      have h1 := congrArg (Option.map Prod.fst) hschema
      simpa [ramSchema, List.getElem?_map, Option.map_map, Function.comp_def] using h1)
    (by simp [List.getElem?_map, hj])
  subst hidxEq
  have hty : wVal.type = target := by
    simp only [ramSchema, List.getElem?_map, hj, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and] at hschema
    exact hschema
  have getRel : ∀ {xs : List (MutSourceValue F)} {ys : List (F × MutValue F)} {k : Nat}
      {p : F × MutValue F}, List.Forall₂ (fun s q => Represents rom heap (ramSchema wr) s q.2) xs ys →
      ys[k]? = some p → ∃ s, xs[k]? = some s ∧ Represents rom heap (ramSchema wr) s p.2 := by
    intro xs ys k p hr hk
    induction hr generalizing k with
    | nil => simp at hk
    | cons hd _ ih =>
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst p; exact ⟨_, rfl, hd⟩
        | succ k => exact ih (by simpa using hk)
  obtain ⟨sCell, hsCell, hrep⟩ := getRel hsync.rel hj
  refine ⟨sCell, ?_, hrep⟩
  simp [readRam, hsCell, hrep.type_eq, hty]

theorem RamSync.write [NatCast F] [Add F] [Zero F] {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {target : MutTy} {pIdx idx : Nat} {addr : F} {wOld wNew : MutValue F}
    {sNew : MutSourceValue F}
    (hsync : RamSync rom heap ram wr)
    (hschema : (ramSchema wr)[pIdx]? = some (addr, target))
    (hget : wr[idx]? = some (addr, wOld))
    (hty : wOld.type = wNew.type)
    (hrepNew : Represents rom heap (ramSchema wr) sNew wNew) :
    pIdx = idx ∧
    ramSchema (wr.set idx (addr, wNew)) = ramSchema wr ∧
    writeRam ram (.mutPtr target pIdx) sNew = .ok (ram.set idx sNew) ∧
    RamSync rom heap (ram.set idx sNew) (wr.set idx (addr, wNew)) := by
  have hidxEq : pIdx = idx := Compiler.nodup_index hsync.nodup
    (by
      have h1 := congrArg (Option.map Prod.fst) hschema
      simpa [ramSchema, List.getElem?_map, Option.map_map, Function.comp_def] using h1)
    (by simp [List.getElem?_map, hget])
  subst hidxEq
  have htarget : wOld.type = target := by
    simp only [ramSchema, List.getElem?_map, hget, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and] at hschema
    exact hschema
  have hschemaEq : ramSchema (wr.set pIdx (addr, wNew)) = ramSchema wr := by
    unfold ramSchema
    rw [List.map_set]
    have hlt : pIdx < (wr.map fun p => (p.1, p.2.type)).length := by
      simpa [ramSchema] using (List.getElem?_eq_some_iff.mp hschema).1
    have heqAt : (wr.map fun p => (p.1, p.2.type))[pIdx] = (addr, wNew.type) := by
      have h1 := (List.getElem?_eq_some_iff.mp hschema).2
      simpa [ramSchema, ← htarget, hty] using h1
    rw [← heqAt]
    exact List.set_getElem_self hlt
  have hnodup' : ((wr.set pIdx (addr, wNew)).map Prod.fst).Nodup := by
    rw [List.map_set]
    have hlt : pIdx < (wr.map Prod.fst).length := by
      simpa using (List.getElem?_eq_some_iff.mp hget).1
    have heqAt : (wr.map Prod.fst)[pIdx] = addr := by
      have := (List.getElem?_eq_some_iff.mp hget).2
      simp [this]
    rw [← heqAt, List.set_getElem_self hlt]
    exact hsync.nodup
  have hlen : ram.length = wr.length := hsync.rel.length_eq
  have hlt : pIdx < ram.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
  have hwrite : writeRam ram (.mutPtr target pIdx) sNew = .ok (ram.set pIdx sNew) := by
    obtain ⟨sOld, hsOld, hrepOld⟩ :
        ∃ sOld, ram[pIdx]? = some sOld ∧ Represents rom heap (ramSchema wr) sOld wOld := by
      have go : ∀ {xs : List (MutSourceValue F)} {ys : List (F × MutValue F)} {k : Nat}
          {p : F × MutValue F}, List.Forall₂ (fun s q => Represents rom heap (ramSchema wr) s q.2) xs ys →
          ys[k]? = some p → ∃ s, xs[k]? = some s ∧ Represents rom heap (ramSchema wr) s p.2 := by
        intro xs ys k p hr hk
        induction hr generalizing k with
        | nil => simp at hk
        | cons hd _ ih =>
            cases k with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                subst p; exact ⟨_, rfl, hd⟩
            | succ k => exact ih (by simpa using hk)
      exact go hsync.rel hget
    simp [writeRam, hsOld, hrepOld.type_eq, hrepNew.type_eq, htarget, ← hty]
  have hrel' : List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2)
      (ram.set pIdx sNew) (wr.set pIdx (addr, wNew)) := by
    have go : ∀ {xs : List (MutSourceValue F)} {ys : List (F × MutValue F)} {k : Nat},
        List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2) xs ys →
        List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2)
          (xs.set k sNew) (ys.set k (addr, wNew)) := by
      intro xs ys k hr
      induction hr generalizing k with
      | nil => simp
      | cons hd tl ih =>
          cases k with
          | zero => exact .cons hrepNew tl
          | succ k => exact .cons hd (ih (k := k))
    exact go hsync.rel
  refine ⟨rfl, hschemaEq, hwrite, hnodup', ?_⟩
  rw [hschemaEq]
  exact hrel'

/-- Semantic soundness oracle for an enabled pure send (`timing = none`): for any
synchronized `(heap, ram, wr)` and source arguments representing the decoded wire arguments,
`EvalFn` succeeds producing a source result representing the decoded wire result,
growing `heap` monotonically and leaving `ram` unchanged. -/
def PureSendSound [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutROM F)
    (a : Var → F) (send : MutSend F) : Prop :=
  send.timing = none → send.enable.denote a = 1 →
    ∀ (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F))
      (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F)),
      RamSync rom heap ram wr →
      Compiler.DecodesValues program.enums
        (send.args.map (MutWireValue.map (ArithExpr.denote a))) wArgs →
      (send.result.map a).decode program.enums = some wRes →
      List.Forall₂ (Represents rom heap (ramSchema wr)) sArgs wArgs →
      ∃ sRes heap',
        EvalFn program send.channel sArgs (heap, ram) sRes (heap', ram) ∧
        heap <+: heap' ∧
        Represents rom heap' (ramSchema wr) sRes wRes

/-- Single-event semantic step for an active mutable event (`ActiveEvent`). -/
def ActiveEventStep [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutROM F)
    (a : Var → F) (ev : ActiveEvent F) (wr wr' : List (F × MutValue F)) : Prop :=
  match ev with
  | .ram op =>
      match op.kind with
      | .alloc =>
          ∃ wNew,
            (op.newValue.map (ArithExpr.denote a)).decode program.enums = some wNew ∧
            op.address.denote a ∉ wr.map Prod.fst ∧
            wr' = wr ++ [(op.address.denote a, wNew)]
      | .read =>
          ∃ wVal,
            (op.oldValue.map (ArithExpr.denote a)).decode program.enums = some wVal ∧
            (op.address.denote a, wVal) ∈ wr ∧
            wr' = wr
      | .write =>
          ∃ idx wOld wNew,
            (op.newValue.map (ArithExpr.denote a)).decode program.enums = some wNew ∧
            wr[idx]? = some (op.address.denote a, wOld) ∧
            wOld.type = wNew.type ∧
            wr' = wr.set idx (op.address.denote a, wNew)
  | .call send =>
      ramSchema wr <+: ramSchema wr' ∧
      ∀ (heap : MutHeap F) (ram : MutRam F)
        (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F)),
        RamSync rom heap ram wr →
        Compiler.DecodesValues program.enums
          (send.args.map (MutWireValue.map (ArithExpr.denote a))) wArgs →
        (send.result.map a).decode program.enums = some wRes →
        List.Forall₂ (Represents rom heap (ramSchema wr)) sArgs wArgs →
        ∃ sRes heap' ram',
          EvalFn program send.channel sArgs (heap, ram) sRes (heap', ram') ∧
          heap <+: heap' ∧
          RamSync rom heap' ram' wr' ∧
          Represents rom heap' (ramSchema wr') sRes wRes
  | .sliceInit op =>
      ∃ (len : Nat) (wInit : MutValue F),
        1 ≤ len ∧ len < sliceBound ∧
        op.len.denote a = (len : F) ∧
        (op.init.map (ArithExpr.denote a)).decode program.enums = some wInit ∧
        (∀ k < len, op.base.denote a + (k : F) ∉ wr.map Prod.fst) ∧
        wr' = wr ++ (List.range len).map (fun (k : Nat) => (op.base.denote a + (k : F), wInit))

/-- Chronological oracle interpreting a stream of active mutable events against wire RAM `wr`. -/
inductive EventsOracle [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutROM F)
    (a : Var → F) : List (ActiveEvent F) →
    List (F × MutValue F) → List (F × MutValue F) → Prop where
  | nil {wr} : EventsOracle program rom a [] wr wr
  | cons {ev rest wr wrMid wr'}
      (step : ActiveEventStep program rom a ev wr wrMid)
      (tail : EventsOracle program rom a rest wrMid wr') :
      EventsOracle program rom a (ev :: rest) wr wr'

theorem EventsOracle.split [Field F] [DecidableEq F] {program : MutProgram F} {rom : MutROM F}
    {a : Var → F} {evs₁ evs₂ : List (ActiveEvent F)} {wr wr' : List (F × MutValue F)}
    (h : EventsOracle program rom a (evs₁ ++ evs₂) wr wr') :
    ∃ wrMid, EventsOracle program rom a evs₁ wr wrMid ∧ EventsOracle program rom a evs₂ wrMid wr' := by
  induction evs₁ generalizing wr with
  | nil => exact ⟨wr, .nil, h⟩
  | cons ev rest ih =>
      cases h with
      | cons step tail =>
          obtain ⟨wrMid, h1, h2⟩ := ih tail
          exact ⟨wrMid, .cons step h1, h2⟩

theorem EventsOracle.append [Field F] [DecidableEq F] {program : MutProgram F} {rom : MutROM F}
    {a : Var → F} {evs₁ evs₂ : List (ActiveEvent F)} {wr wrMid wr' : List (F × MutValue F)}
    (h₁ : EventsOracle program rom a evs₁ wr wrMid)
    (h₂ : EventsOracle program rom a evs₂ wrMid wr') :
    EventsOracle program rom a (evs₁ ++ evs₂) wr wr' := by
  induction h₁ with
  | nil => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

namespace Compiler

/-- Single-row soundness bundle on a compiler `BuildState`: constraints, ROM lookups,
48-bit `<RANGE16>` checks, and pure sends. -/
structure BuildState.SoundValid [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (a : Var → F) (state : BuildState F) : Prop where
  constraints : Satisfies state.constraints.toList a
  memory : ∀ m ∈ state.memory.toList, m.Valid rom a
  rangeChecks : ∀ rc ∈ state.rangeChecks.toList, rc.Valid a
  pureCalls : ∀ s ∈ state.sends.toList, PureSendSound program (rom.decode program.enums) a s

theorem BuildState.SoundValid.of_mono [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {a : Var → F} {s₁ s₂ : BuildState F}
    (hm : StateMono s₁ s₂) (h : BuildState.SoundValid program rom a s₂) :
    BuildState.SoundValid program rom a s₁ :=
  ⟨hm.satisfies h.constraints,
   fun m hmem => h.memory m (hm.memory.subset hmem),
   fun rc hrc => h.rangeChecks rc (hm.rangeChecks.subset hrc),
   fun s hs => h.pureCalls s (hm.sends.subset hs)⟩

theorem emitRange48_sound [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {enable val : ArithExpr F} {before after : BuildState F}
    (compiled : emitRange48 enable val before = .ok ((), after))
    {a : Var → F} (hsound : BuildState.SoundValid program rom a after)
    (hact : enable.denote a = 1) :
    Slice.InRange48 F (val.denote a) := by
  simp only [emitRange48] at compiled
  obtain ⟨l0, _, _, r1⟩ := bind_ok.mp compiled
  obtain ⟨l1, _, _, r2⟩ := bind_ok.mp r1
  obtain ⟨l2, _, _, r3⟩ := bind_ok.mp r2
  obtain ⟨⟨⟩, _, _, r4⟩ := bind_ok.mp r3
  obtain ⟨⟨⟩, _, _, h6⟩ := bind_ok.mp r4
  simp only [emitRangeCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
  subst after
  have hchk := hsound.rangeChecks ⟨val, [l0, l1, l2], enable⟩ (by simp)
  exact Range48Check.valid_implies_inRange48 hchk (by rw [hact]; exact one_ne_zero)

mutual
  /-- Pure lowering (`isMutable = false`) produces zero mutable events. -/
  theorem lowerExpr_pure_events [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {locals : Locals F} {enable curTs : ArithExpr F}
      {expr : MutExpr F} {res : Lowered F} {before after : BuildState F}
      (compiled : lowerExpr program function false locals enable curTs expr before = .ok (res, after)) :
      res.events = [] := by
    cases expr with
    | literal _ =>
        obtain ⟨rfl, _⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled); rfl
    | var name =>
        cases hf : locals.find? (·.1 == name) with
        | none => simp [lowerExpr, hf] at compiled
        | some _ =>
            obtain ⟨rfl, _⟩ := pure_ok.mp (by simpa only [lowerExpr, hf] using compiled); rfl
    | tuple items =>
        simp only [lowerExpr] at compiled
        obtain ⟨⟨_, _, evs⟩, _, h1, fin⟩ := bind_ok.mp compiled
        obtain ⟨rfl, _⟩ := pure_ok.mp fin
        exact lowerArgs_pure_events h1
    | construct name ctor args =>
        cases hf : program.enums.findEnum? name with
        | none => simp [lowerExpr, hf] at compiled
        | some defn =>
            cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
            | none => simp [lowerExpr, hf, hi] at compiled
            | some _ =>
                simp only [lowerExpr, hf, hi] at compiled
                obtain ⟨⟨_, _, evs⟩, _, h1, r1⟩ := bind_ok.mp compiled
                split at r1
                · simp at r1
                · obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
                  split at r2
                  · simp at r2
                  · obtain ⟨rfl, _⟩ := pure_ok.mp r2
                    exact lowerArgs_pure_events h1
    | project e idx =>
        simp only [lowerExpr] at compiled
        obtain ⟨v, _, h1, r1⟩ := bind_ok.mp compiled
        rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | tuple _ =>
            dsimp only at r1
            obtain ⟨items, _, _, r2⟩ := bind_ok.mp r1
            cases hp : items[idx]? with
            | none => simp [hp] at r2
            | some _ =>
                obtain ⟨rfl, _⟩ := pure_ok.mp (by simpa only [hp] using r2)
                dsimp only; exact lowerExpr_pure_events h1
    | letValue pat val body =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
        obtain ⟨bRes, _, h4, fin⟩ := bind_ok.mp r3
        obtain ⟨rfl, _⟩ := pure_ok.mp fin
        simp [lowerExpr_pure_events h1, lowerExpr_pure_events h4]
    | store operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, _, r4⟩ := bind_ok.mp r3
        obtain ⟨_, _, _, fin⟩ := bind_ok.mp r4
        obtain ⟨rfl, _⟩ := pure_ok.mp fin
        dsimp only; exact lowerExpr_pure_events h1
    | load operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨pRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
                  obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
                  obtain ⟨_, _, _, r4⟩ := bind_ok.mp r3
                  obtain ⟨_, _, _, fin⟩ := bind_ok.mp r4
                  obtain ⟨rfl, _⟩ := pure_ok.mp fin
                  dsimp only; exact lowerExpr_pure_events h1
    | alloc _ | read _ | write _ _ | allocSlice _ _ | sliceRead _ _ | sliceWrite _ _ _ =>
        simp [lowerExpr] at compiled
    | sliceLen sliceExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    obtain ⟨rfl, _⟩ := pure_ok.mp (by simpa only [] using r1)
                    dsimp only; exact lowerExpr_pure_events h1
    | sliceSub sliceExpr startExpr newLenExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨stRes, _, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
                    obtain ⟨nlRes, _, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨_, _, _, r5⟩ := bind_ok.mp r4
                    obtain ⟨_, _, _, r6⟩ := bind_ok.mp r5
                    obtain ⟨_, _, _, r7⟩ := bind_ok.mp r6
                    obtain ⟨_, _, _, r8⟩ := bind_ok.mp r7
                    obtain ⟨_, _, _, r9⟩ := bind_ok.mp r8
                    obtain ⟨_, _, _, r10⟩ := bind_ok.mp r9
                    obtain ⟨_, _, _, r11⟩ := bind_ok.mp r10
                    obtain ⟨_, _, _, r12⟩ := bind_ok.mp r11
                    obtain ⟨_, _, _, r13⟩ := bind_ok.mp r12
                    obtain ⟨_, _, _, r14⟩ := bind_ok.mp r13
                    obtain ⟨_, _, _, r15⟩ := bind_ok.mp r14
                    obtain ⟨_, _, _, fin⟩ := bind_ok.mp r15
                    obtain ⟨rfl, _⟩ := pure_ok.mp fin
                    have he1 : evs1 = [] := lowerExpr_pure_events h1
                    have he2 := lowerExpr_pure_events h2
                    have he4 := lowerExpr_pure_events h4
                    simp [he1, he2, he4]
    | neg e =>
        simp only [lowerExpr] at compiled
        obtain ⟨vRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, _, fin⟩ := bind_ok.mp r1
        obtain ⟨rfl, _⟩ := pure_ok.mp fin
        dsimp only; exact lowerExpr_pure_events h1
    | hint _ key _ =>
        simp only [lowerExpr] at compiled
        obtain ⟨kRes, _, h1, r1⟩ := bind_ok.mp compiled
        split at r1
        · simp at r1
        · obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
          obtain ⟨_, _, _, fin⟩ := bind_ok.mp r2
          obtain ⟨rfl, _⟩ := pure_ok.mp fin
          dsimp only; exact lowerExpr_pure_events h1
    | assertEq _ left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
        split at r2
        · simp at r2
        · obtain ⟨_, _, _, fin⟩ := bind_ok.mp r2
          obtain ⟨rfl, _⟩ := pure_ok.mp fin
          simp [lowerExpr_pure_events h1, lowerExpr_pure_events h2]
    | ptrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
        cases t1 with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr _ =>
            cases ws1 with
            | nil => simp at r1
            | cons _ ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                  cases t2 with
                  | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                  | ptr _ =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons _ ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨_, _, _, fin⟩ := bind_ok.mp r2
                              obtain ⟨rfl, _⟩ := pure_ok.mp fin
                              have he1 : evs1 = [] := lowerExpr_pure_events h1
                              have he2 : evs2 = [] := lowerExpr_pure_events h2
                              simp [he1, he2]
    | mutPtrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
        cases t1 with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr _ =>
            cases ws1 with
            | nil => simp at r1
            | cons _ ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                  cases t2 with
                  | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                  | mutPtr _ =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons _ ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨_, _, _, fin⟩ := bind_ok.mp r2
                              obtain ⟨rfl, _⟩ := pure_ok.mp fin
                              have he1 : evs1 = [] := lowerExpr_pure_events h1
                              have he2 : evs2 = [] := lowerExpr_pure_events h2
                              simp [he1, he2]
    | binary op left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
        obtain ⟨rRes, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, _, r4⟩ := bind_ok.mp r3
        cases op with
        | add | sub | mul =>
            obtain ⟨rfl, _⟩ := pure_ok.mp r4
            simp [lowerExpr_pure_events h1, lowerExpr_pure_events h3]
        | div =>
            obtain ⟨_, _, _, r5⟩ := bind_ok.mp r4
            obtain ⟨_, _, _, fin⟩ := bind_ok.mp r5
            obtain ⟨rfl, _⟩ := pure_ok.mp fin
            simp [lowerExpr_pure_events h1, lowerExpr_pure_events h3]
    | call name args =>
        cases hf : program.findSignature? name with
        | none => simp [lowerExpr, hf] at compiled
        | some callee =>
            simp only [lowerExpr, hf] at compiled
            cases hcm : callee.isMutable with
            | true => simp [hcm] at compiled
            | false =>
                simp only [hcm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at compiled
                obtain ⟨⟨_, _, evs⟩, _, h1, r1⟩ := bind_ok.mp compiled
                split at r1
                · simp at r1
                · obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
                  obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
                  obtain ⟨_, _, _, r4⟩ := bind_ok.mp r3
                  obtain ⟨_, _, _, r5⟩ := bind_ok.mp r4
                  obtain ⟨_, _, _, fin⟩ := bind_ok.mp r5
                  obtain ⟨rfl, _⟩ := pure_ok.mp fin
                  exact lowerArgs_pure_events h1
    | matchValue _ _ =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, _, r0⟩ := bind_ok.mp compiled
        obtain ⟨_, _, _, r1⟩ := bind_ok.mp r0
        obtain ⟨_, _, _, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, _, r4⟩ := bind_ok.mp r3
        simp only [Bool.false_eq_true, ↓reduceIte] at r4
        obtain ⟨_, _, _, r5⟩ := bind_ok.mp r4
        obtain ⟨_, _, _, r6⟩ := bind_ok.mp r5
        obtain ⟨_, _, _, fin⟩ := bind_ok.mp r6
        obtain ⟨rfl, _⟩ := pure_ok.mp fin
        rfl
  termination_by sizeOf expr

  theorem lowerArgs_pure_events [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {locals : Locals F} {enable curTs : ArithExpr F}
      {args : List (MutExpr F)} {vals : List (Symbolic F)} {nextTs : ArithExpr F}
      {evs : List (MutEvent F)} {before after : BuildState F}
      (compiled : lowerArgs program function false locals enable curTs args before =
        .ok ((vals, nextTs, evs), after)) :
      evs = [] := by
    cases args with
    | nil =>
        simp only [lowerArgs, pure_ok, Prod.mk.injEq] at compiled
        exact compiled.1.2.2.symm
    | cons arg rest =>
        simp only [lowerArgs] at compiled
        obtain ⟨hRes, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨⟨_, _, tEvs⟩, _, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨hEq, _⟩ := pure_ok.mp fin
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, _, rfl⟩
        simp [lowerExpr_pure_events h1, lowerArgs_pure_events h2]
  termination_by sizeOf args
end

theorem lowerArms_pure_activeEvents [Field F] [DecidableEq F] {program : MutProgram F}
    {function : String} {locals : Locals F} {scrutinee : Symbolic F} {scrutTs : ArithExpr F}
    {result : Symbolic F} {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)} {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : BuildState F}
    (compiled : lowerArms program function false locals scrutinee scrutTs result tJoinOpt
      remaining arms before = .ok (armInfo, after)) (a : Var → F) :
    MutEvent.activeEventsArms a armInfo = [] := by
  match arms with
  | [] =>
      obtain ⟨rfl, _⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
      simp [MutEvent.activeEventsArms]
  | (pat, body) :: rest =>
      simp only [lowerArms] at compiled
      obtain ⟨⟨test, bindings⟩, _, _, r1⟩ := bind_ok.mp compiled
      obtain ⟨selVar, _, _, r2⟩ := bind_ok.mp r1
      obtain ⟨_, _, _, r3⟩ := bind_ok.mp r2
      obtain ⟨_, _, _, r4⟩ := bind_ok.mp r3
      obtain ⟨bRes, _, h5, r5⟩ := bind_ok.mp r4
      obtain ⟨_, _, _, r6⟩ := bind_ok.mp r5
      have hbEvs := lowerExpr_pure_events h5
      have finish : ∀ {s7 : BuildState F},
          (if pat.irrefutable program.enums = true then
              pure [(.var selVar, bRes.events)]
           else do
              let restInfo ← lowerArms program function false locals scrutinee scrutTs result
                tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
              pure ((.var selVar, bRes.events) :: restInfo) : Build F _) s7 = .ok (armInfo, after) →
          MutEvent.activeEventsArms a armInfo = [] := by
        intro s7 hr7
        split at hr7
        · obtain ⟨rfl, _⟩ := pure_ok.mp hr7
          simp [MutEvent.activeEventsArms, hbEvs]
        · obtain ⟨tailInfo, _, h8, fin⟩ := bind_ok.mp hr7
          obtain ⟨rfl, _⟩ := pure_ok.mp fin
          simp [MutEvent.activeEventsArms, hbEvs, lowerArms_pure_activeEvents h8 a]
      cases hopt : tJoinOpt with
      | none =>
          rw [hopt] at r6
          exact finish (by simpa [hopt] using r6)
      | some tJoin =>
          rw [hopt] at r6
          obtain ⟨_, _, _, r7⟩ := bind_ok.mp r6
          exact finish (by simpa [hopt] using r7)
termination_by sizeOf arms

/-- If `remaining` evaluates to `0`, every arm selector emitted by `lowerArms` is `0`
and `activeEventsArms` is empty. -/
theorem lowerArms_remaining_zero [Field F] [DecidableEq F] {program : MutProgram F}
    {function : String} {isMutable : Bool} {locals : Locals F}
    {scrutinee : Symbolic F} {scrutTs : ArithExpr F} {result : Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)} {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : BuildState F}
    (compiled : lowerArms program function isMutable locals scrutinee scrutTs result tJoinOpt
      remaining arms before = .ok (armInfo, after))
    {a : Var → F} (hsat : Satisfies after.constraints.toList a)
    (hrem : remaining.denote a = 0) :
    MutEvent.activeEventsArms a armInfo = [] := by
  match arms with
  | [] =>
      obtain ⟨rfl, _⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
      simp [MutEvent.activeEventsArms]
  | (pat, body) :: rest =>
      simp only [lowerArms] at compiled
      obtain ⟨⟨test, bindings⟩, _, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨selVar, _, h2, r2⟩ := bind_ok.mp r1
      obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
      obtain ⟨_, s4, h4, r4⟩ := bind_ok.mp r3
      obtain ⟨bRes, s5, h5, r5⟩ := bind_ok.mp r4
      obtain ⟨_, s6, h6, r6⟩ := bind_ok.mp r5
      have hsel0 : ∀ (hs4Sat : Satisfies s4.constraints.toList a), a selVar = 0 := by
        intro hs4Sat
        simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
        rw [← h4] at hs4Sat
        have heq := hs4Sat (.sub (.var selVar) (.mul remaining test)) (by simp)
        change a selVar - remaining.denote a * test.denote a = 0 at heq
        simpa [hrem, sub_eq_zero] using heq
      have hstep : ∃ s7, PureStep s5 s7 ∧
          (if pat.irrefutable program.enums = true then
              pure [(.var selVar, bRes.events)]
           else do
              let restInfo ← lowerArms program function isMutable locals scrutinee scrutTs result
                tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
              pure ((.var selVar, bRes.events) :: restInfo) : Build F _) s7 = .ok (armInfo, after) := by
        cases hopt : tJoinOpt with
        | none => rw [hopt] at r6; exact ⟨s6, constrainValue_pure h6, by simpa [hopt] using r6⟩
        | some tJoin =>
            rw [hopt] at r6
            obtain ⟨_, s7, h7, r7⟩ := bind_ok.mp r6
            exact ⟨s7, (constrainValue_pure h6).trans (guarded_pure h7), by simpa [hopt] using r7⟩
      obtain ⟨s7, hp57, r7⟩ := hstep
      split at r7
      · obtain ⟨rfl, rfl⟩ := pure_ok.mp r7
        have hs5Sat := hp57.toMono.satisfies hsat
        have hs4Sat := (lowerExpr_timing h5 hs5Sat).mono.satisfies hs5Sat
        simp [MutEvent.activeEventsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          hsel0 hs4Sat]
      · obtain ⟨tailInfo, _, h8, fin⟩ := bind_ok.mp r7
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have hs7Sat := (lowerArms_timing h8 hsat).1.satisfies hsat
        have hs5Sat := hp57.toMono.satisfies hs7Sat
        have hs4Sat := (lowerExpr_timing h5 hs5Sat).mono.satisfies hs5Sat
        have hrem' : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a = 0 := by
          simp [Scalar.Circuit.ArithExpr.denote, hrem]
        simp [MutEvent.activeEventsArms, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          hsel0 hs4Sat, lowerArms_remaining_zero h8 hsat hrem']
termination_by sizeOf arms

end Compiler

private def LowerExprSoundP [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F},
    sizeOf expr ≤ n →
    Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after) →
    ∀ {a : Var → F}, Compiler.BuildState.SoundValid program rom a after →
    enable.denote a = 1 →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr wr' : List (F × MutValue F)},
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    RamSync (rom.decode program.enums) heap ram wr →
    EventsOracle program (rom.decode program.enums) a
      (MutEvent.activeEvents a res.events) wr wr' →
    ∃ wVal sVal heap' ram',
      (res.value.map (ArithExpr.denote a)).decode program.enums = some wVal ∧
      EvalExpr program sLocals expr (heap, ram) sVal (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sVal wVal

private def LowerArgsSoundP [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Compiler.Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : Compiler.BuildState F},
    sizeOf args ≤ n →
    Compiler.lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after) →
    ∀ {a : Var → F}, Compiler.BuildState.SoundValid program rom a after →
    enable.denote a = 1 →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr wr' : List (F × MutValue F)},
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    RamSync (rom.decode program.enums) heap ram wr →
    EventsOracle program (rom.decode program.enums) a
      (MutEvent.activeEvents a evs) wr wr' →
    ∃ wVals sVals heap' ram',
      Compiler.DecodesValues program.enums (vals.map (MutWireValue.map (ArithExpr.denote a))) wVals ∧
      EvalArgs program sLocals args (heap, ram) sVals (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      List.Forall₂ (Represents (rom.decode program.enums) heap' (ramSchema wr')) sVals wVals

private def LowerArmsSoundP [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {scrutinee : Compiler.Symbolic F} {scrutTs : ArithExpr F} {result : Compiler.Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : Compiler.BuildState F},
    sizeOf arms ≤ n →
    Compiler.lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after) →
    ∀ {a : Var → F}, Compiler.BuildState.SoundValid program rom a after →
    remaining.denote a = 1 →
    ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 →
    ∀ {wScrut : MutValue F} {sScrut : MutSourceValue F},
    (scrutinee.map (ArithExpr.denote a)).decode program.enums = some wScrut →
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr wr' : List (F × MutValue F)},
    Represents (rom.decode program.enums) heap (ramSchema wr) sScrut wScrut →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    RamSync (rom.decode program.enums) heap ram wr →
    EventsOracle program (rom.decode program.enums) a
      (MutEvent.activeEventsArms a armInfo) wr wr' →
    ∃ bindings body wOut sOut heap' ram',
      selectArm sScrut arms = some (bindings, body) ∧
      (result.map (ArithExpr.denote a)).decode program.enums = some wOut ∧
      EvalExpr program (bindings ++ sLocals) body (heap, ram) sOut (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sOut wOut

private theorem lowerExpr_sound_step [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid) {n : Nat}
    (ihExpr : LowerExprSoundP program rom n)
    (ihArgs : LowerArgsSoundP program rom n)
    (ihArms : LowerArmsSoundP program rom n) :
    LowerExprSoundP program rom (n + 1) := by
  intro function isMutable locals enable curTs expr res before after hsz compiled a hsound hact
    sLocals wLocals hdecLoc heap ram wr wr' hrepLoc hsync hevents
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  have hromD : (rom.decode program.enums).Valid := MutWireROM.decode_valid hrom
  cases expr with
  | literal value =>
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerExpr] using compiled)
      simp only [MutEvent.activeEvents_nil] at hevents
      cases hevents
      exact ⟨.field value, .field value, heap, ram,
        Compiler.decode_field program.enums value, .literal,
        List.prefix_refl _, List.prefix_refl _, hsync, .field value⟩
  | var name =>
      cases hf : locals.find? (·.1 == name) with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some pair =>
          rcases pair with ⟨key, val⟩
          have hkey : key = name := by simpa using List.find?_some hf
          subst key
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp
            (by simpa only [Compiler.lowerExpr, hf] using compiled)
          simp only [MutEvent.activeEvents_nil] at hevents
          cases hevents
          obtain ⟨wVal, hwFind, hwDec⟩ :=
            Compiler.DecodesEnvironment.find hdecLoc name (Compiler.localsEnvironment_find hf)
          obtain ⟨sVal, hsFind, hsRep⟩ := RepresentsEnv.find hrepLoc name hwFind
          exact ⟨wVal, sVal, heap, ram, hwDec, .var hsFind,
            List.prefix_refl _, List.prefix_refl _, hsync, hsRep⟩
  | tuple items =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨⟨vals, ts', evs⟩, _, hargs, fin⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      obtain ⟨wVals, sVals, h', r', hdec, heval, hHp, hSp, hSy, hRep⟩ :=
        ihArgs (by simp at hsz; omega) hargs hsound hact hdecLoc hrepLoc hsync hevents
      exact ⟨.tuple wVals, .tuple sVals, h', r',
        by simpa only [Compiler.MutWireValue.map_tuple] using
          Compiler.decode_tuple hdecls htags hdec,
        .tuple heval, hHp, hSp, hSy, .tuple hRep⟩
  | construct name ctor args =>
      cases hf : program.enums.findEnum? name with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some defn =>
          cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
          | none => simp [Compiler.lowerExpr, hf, hi] at compiled
          | some constructor =>
              have hctorName : constructor.name = ctor := by
                simpa using List.findIdx_of_getElem?_eq_some hi
              simp only [Compiler.lowerExpr, hf, hi] at compiled
              obtain ⟨⟨vals, ts', evs⟩, _, hargs, r1⟩ := Compiler.bind_ok.mp compiled
              split at r1
              · simp at r1
              · rename_i htys
                have htys' : vals.map MutWireValue.type = constructor.fields := by simpa using htys
                obtain ⟨layout, _, hl, r2⟩ := Compiler.bind_ok.mp r1
                obtain ⟨hlay, rfl⟩ := Compiler.getLayout_eq hl
                split at r2
                · simp at r2
                · obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r2
                  obtain ⟨wVals, sVals, h', r', hdec, heval, hHp, hSp, hSy, hRep⟩ :=
                    ihArgs (by simp at hsz; omega) hargs hsound hact hdecLoc hrepLoc hsync hevents
                  have hdecCon := Compiler.decode_construct hdecls htags hf hi hdec
                    (by simpa [List.map_map, Function.comp_def] using htys') hlay
                  have hmapWire :
                      (MutWireValue.mk (.enum name)
                        (MutLayout.enumWords defn.constructors.length
                          (.const ((defn.constructors.findIdx (·.name == ctor) : Nat) : F))
                          (vals.flatMap MutWireValue.words ++
                            List.replicate (layout.width -
                              MutLayout.tagWidth defn.constructors.length -
                              (vals.flatMap MutWireValue.words).length) (.const 0)))).map
                        (ArithExpr.denote a) =
                      MutWireValue.mk (.enum name)
                        (MutLayout.enumWords defn.constructors.length
                          ((defn.constructors.findIdx (·.name == ctor) : Nat) : F)
                          ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                            MutWireValue.words ++
                            List.replicate (layout.width -
                              MutLayout.tagWidth defn.constructors.length -
                              ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                                MutWireValue.words).length) 0)) := by
                    have hflat : (vals.flatMap MutWireValue.words).map (ArithExpr.denote a) =
                        (vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                          MutWireValue.words := by
                      simp [List.map_flatMap, List.flatMap_map]
                    have hflatLen :
                        ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                          MutWireValue.words).length =
                        (vals.flatMap MutWireValue.words).length := by
                      rw [← hflat, List.length_map]
                    simp only [MutWireValue.map, Compiler.enumWords_map, List.map_append,
                      List.map_replicate, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                      hflat, hflatLen]
                  rw [hctorName] at hdecCon
                  exact ⟨.construct name ctor wVals, .construct name ctor sVals, h', r',
                    by rw [hmapWire]; exact hdecCon,
                    .construct heval, hHp, hSp, hSy, .construct hRep⟩
  | project e idx =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨v, _, he, r1⟩ := Compiler.bind_ok.mp compiled
      rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | tuple tys =>
          dsimp only at r1
          obtain ⟨items, _, hs, r2⟩ := Compiler.bind_ok.mp r1
          obtain ⟨rfl, _, _, _⟩ := Compiler.splitValues_spec hs
          cases hp : items[idx]? with
          | none => simp [hp] at r2
          | some proj =>
              obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [hp] using r2)
              obtain ⟨wVal, sVal, h', r', hdec, heval, hHp, hSp, hSy, hRep⟩ :=
                ihExpr (by simp at hsz; omega) he hsound hact hdecLoc hrepLoc hsync hevents
              obtain ⟨wVals, rfl, hdecItems⟩ := Compiler.splitValues_decode hdecls hs hdec
              obtain ⟨wItem, hwAt, hwDec⟩ := Compiler.DecodesValues.getElem hdecItems
                (i := idx) (w := proj.map (ArithExpr.denote a)) (by simp [List.getElem?_map, hp])
              cases hRep with
              | tuple hitems =>
                  have getRep : ∀ {xs : List (MutSourceValue F)} {ys : List (MutValue F)} {k : Nat}
                      {y : MutValue F},
                      List.Forall₂ (Represents (rom.decode program.enums) h' (ramSchema wr')) xs ys →
                      ys[k]? = some y →
                      ∃ x, xs[k]? = some x ∧
                        Represents (rom.decode program.enums) h' (ramSchema wr') x y := by
                    intro xs ys k y hr hk
                    induction hr generalizing k with
                    | nil => simp at hk
                    | cons hd _ ih =>
                        cases k with
                        | zero =>
                            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                            subst y; exact ⟨_, rfl, hd⟩
                        | succ k => exact ih (by simpa using hk)
                  obtain ⟨sItem, hsAt, hsRep⟩ := getRep hitems hwAt
                  exact ⟨wItem, sItem, h', r', hwDec,
                    .project heval (by simp [projectValue, hsAt]), hHp, hSp, hSy, hsRep⟩
  | letValue pat val body =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨⟨test, patBinds⟩, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨bRes, s4, h4, fin⟩ := Compiler.bind_ok.mp r3
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have hbMono := (Compiler.lowerExpr_timing h4 hsound.constraints).mono
      have hs3Sound := hsound.of_mono hbMono
      have hs2Sound := hs3Sound.of_mono (Compiler.guarded_pure h3).toMono
      have hs1Sound := hs2Sound.of_mono (Compiler.lowerPattern_pure h2).toMono
      rw [MutEvent.activeEvents_append] at hevents
      obtain ⟨wrMid, hev1, hev2⟩ := hevents.split
      obtain ⟨wVal, sVal, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
      have htest1 : test.denote a = 1 := by
        simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
        have heq := hs3Sound.constraints (.mul enable (.sub test (.const 1))) (by rw [← h3]; simp)
        change enable.denote a * (test.denote a - 1) = 0 at heq
        simpa [hact, sub_eq_zero] using heq
      have hpat := (Compiler.lowerPattern_sound hdecls htags h2 hs2Sound.constraints).2 wVal hdec1
      rw [htest1] at hpat
      rcases hpat with ⟨wBinds, hwMatch, _, hdecBinds⟩ | ⟨_, h01⟩
      · obtain ⟨sBinds, hsMatch, hrepBinds⟩ := (hRep1.pattern_bindings (pat := pat)).1 wBinds hwMatch
        have hdecLoc' : Compiler.DecodesEnvironment program.enums
            (Compiler.localsEnvironment (patBinds ++ locals) a) (wBinds ++ wLocals) := by
          rw [Compiler.localsEnvironment_append]
          exact Compiler.forall₂_append hdecBinds hdecLoc
        have hrepLoc' : RepresentsEnv (rom.decode program.enums) h1' (ramSchema wrMid)
            (sBinds ++ sLocals) (wBinds ++ wLocals) :=
          Compiler.forall₂_append hrepBinds (hrepLoc.mono hHp1 hSp1)
        obtain ⟨wOut, sOut, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
          ihExpr (by simp at hsz; omega) h4 hsound hact hdecLoc' hrepLoc' hSy1 hev2
        exact ⟨wOut, sOut, h2', r2', hdec2, .letValue heval1 hsMatch heval2,
          hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hRep2⟩
      · exact (one_ne_zero h01).elim
  | store operand =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      simp only [Compiler.requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
      have hmono5 : Compiler.StateMono s4 s5 := by
        rw [← h5]
        exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _,
          ⟨[⟨.var addr, vRes.value, enable⟩], by simp⟩, List.prefix_refl _, List.prefix_refl _,
          List.prefix_refl _, List.prefix_refl _⟩
      have hp14 := ((Compiler.fresh_pure h2).trans (Compiler.boolean_pure h3)).trans
        (Compiler.validateValue_pure h4)
      have hs1Sound := (hsound.of_mono hmono5).of_mono hp14.toMono
      obtain ⟨wVal, sVal, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hevents
      have hinRomWire : (a addr, vRes.value.map (ArithExpr.denote a)) ∈ rom.entries := by
        have hm := hsound.memory ⟨.var addr, vRes.value, enable⟩ (by rw [← h5]; simp)
        exact hm hact
      have hinRom : (a addr, wVal) ∈ (rom.decode program.enums).entries :=
        MutWireROM.mem_decode.mpr ⟨_, hinRomWire, hdec1⟩
      obtain ⟨hwTy, _, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
      have hcn : vRes.value.type.checkNames program.enums = .ok () :=
        Compiler.layout_checkNames hlay
      have hHpNew : h1' <+: h1' ++ [sVal] := ⟨[sVal], rfl⟩
      have hSyNew := hSy1.mono_heap hHpNew
      have hRepNew : Represents (rom.decode program.enums) (h1' ++ [sVal]) (ramSchema wr')
          (.ptr sVal.type h1'.length) (.ptr vRes.value.type (a addr)) := by
        rw [hRep1.type_eq, hwTy]
        exact .ptr (by simp) hinRom (hRep1.type_eq.trans hwTy) hwTy
          (hRep1.mono hHpNew (List.prefix_refl _))
      exact ⟨.ptr vRes.value.type (a addr), .ptr sVal.type h1'.length, h1' ++ [sVal], r1',
        Compiler.decode_ptr hcn (a addr), .store heval1,
        hHp1.trans hHpNew, hSp1, hSyNew, hRepNew⟩
  | load operand =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | ptr target =>
          cases ws with
          | nil => simp at r1
          | cons addr ws => cases ws with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨resV, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                simp only [Compiler.requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
                have hmono5 : Compiler.StateMono s4 s5 := by
                  rw [← h5]
                  exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _,
                    ⟨[⟨addr, resV.map ArithExpr.var, enable⟩], by simp⟩,
                    List.prefix_refl _, List.prefix_refl _,
                    List.prefix_refl _, List.prefix_refl _⟩
                have hp14 := ((Compiler.freshValue_pure h2).trans (Compiler.boolean_pure h3)).trans
                  (Compiler.validateValue_pure h4)
                have hs4Sound := hsound.of_mono hmono5
                have hs1Sound := hs4Sound.of_mono hp14.toMono
                obtain ⟨wPtr, sPtr, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                  ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hevents
                have hwPtrEq : wPtr = .ptr target (addr.denote a) :=
                  Compiler.ptr_decoded_eq hdec1
                subst hwPtrEq
                cases hRep1 with
                | ptr hInH hInR hSrcTy hWireTy hCont =>
                    obtain ⟨wLoaded, hwLoaded⟩ :=
                      Compiler.validateValue_sound hdecls h4 hs4Sound.constraints hact
                    have hLoadedTy : wLoaded.type = target := by
                      have hsp := (MutWireValue.decode_spec hwLoaded).1
                      have hresTy := (Compiler.freshValue_spec h2).2.2.1
                      simpa [hresTy] using hsp
                    have hInRomW : (addr.denote a, (resV.map ArithExpr.var).map (ArithExpr.denote a))
                        ∈ rom.entries :=
                      (hsound.memory ⟨addr, resV.map ArithExpr.var, enable⟩ (by rw [← h5]; simp)) hact
                    have hInRomLoaded : (addr.denote a, wLoaded) ∈ (rom.decode program.enums).entries :=
                      MutWireROM.mem_decode.mpr ⟨_, hInRomW, hwLoaded⟩
                    have hEqW : wLoaded = _ :=
                      hromD (addr.denote a, wLoaded) hInRomLoaded (addr.denote a, _) hInR rfl
                        (hLoadedTy.trans hWireTy.symm)
                    subst hEqW
                    exact ⟨wLoaded, _, h1', r1', hwLoaded,
                      .load heval1 (by simp [loadValue, hInH, hSrcTy]), hHp1, hSp1, hSy1, hCont⟩
  | alloc operand =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
        obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
        have hmono5 : Compiler.StateMono s4 s5 := by
          rw [← h5]
          exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
            Compiler.prefix_push _ _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
        have hp14 := ((Compiler.fresh_pure h2).trans (Compiler.boolean_pure h3)).trans
          (Compiler.validateValue_pure h4)
        have hs1Sound := (hsound.of_mono hmono5).of_mono hp14.toMono
        rw [MutEvent.activeEvents_append] at hevents
        obtain ⟨wrMid, hev1, hevOp⟩ := hevents.split
        simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
          MutEvent.activeEventsOf, hact, ↓reduceIte] at hevOp
        cases hevOp with
        | cons hstep hnil =>
            cases hnil
            obtain ⟨wNew, hwNew, hfresh, rfl⟩ := hstep
            obtain ⟨wVal, sVal, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
              ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
            have hEqW : wVal = wNew := Option.some.inj (hdec1.symm.trans hwNew)
            subst hEqW
            obtain ⟨hwTy, _, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
            have hcn : vRes.value.type.checkNames program.enums = .ok () :=
              Compiler.layout_checkNames hlay
            obtain ⟨hSp2, hSy2, hRep2⟩ := hSy1.alloc hRep1 hfresh
            rw [hwTy] at hRep2
            exact ⟨.mutPtr vRes.value.type (a addr), .mutPtr sVal.type r1'.length, h1',
              r1' ++ [sVal], Compiler.decode_mutPtr hcn (a addr), .alloc heval1,
              hHp1, hSp1.trans hSp2, hSy2, hRep2⟩
  | read operand =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨val, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨tPrev, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨l0, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨l1, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨l2, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                  obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                  obtain ⟨⟨⟩, s11, h11, fin⟩ := Compiler.bind_ok.mp r10
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h10
                  simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                  have hmono11 : Compiler.StateMono s9 s11 := by
                    rw [← h11, ← h10]
                    exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                      Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                      List.prefix_refl _, List.prefix_refl _⟩
                  have hp19 := (((((((Compiler.freshValue_pure h2).trans (Compiler.fresh_pure h3)).trans
                    (Compiler.fresh_pure h4)).trans (Compiler.fresh_pure h5)).trans
                    (Compiler.fresh_pure h6)).trans (Compiler.boolean_pure h7)).trans
                    (Compiler.validateValue_pure h8)).trans (Compiler.guarded_pure h9)
                  have hs1Sound := (hsound.of_mono hmono11).of_mono hp19.toMono
                  rw [MutEvent.activeEvents_append] at hevents
                  obtain ⟨wrMid, hev1, hevOp⟩ := hevents.split
                  simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
                    MutEvent.activeEventsOf, hact, ↓reduceIte] at hevOp
                  cases hevOp with
                  | cons hstep hnil =>
                      cases hnil
                      obtain ⟨wVal, hwVal, hmem, rfl⟩ := hstep
                      obtain ⟨wPtr, sPtr, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
                      have hwPtrEq : wPtr = .mutPtr target (addr.denote a) :=
                        Compiler.mutPtr_decoded_eq hdec1
                      subst hwPtrEq
                      cases hRep1 with
                      | mutPtr hInS =>
                          obtain ⟨sCell, hread, hrepCell⟩ := hSy1.read hInS hmem
                          exact ⟨wVal, sCell, h1', r1', hwVal, .read heval1 hread,
                            hHp1, hSp1, hSy1, hrepCell⟩
  | write ptrExpr valExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨vRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  split at r2
                  · simp at r2
                  · obtain ⟨oldVal, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨tPrev, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    obtain ⟨l0, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                    obtain ⟨l1, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                    obtain ⟨l2, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                    obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                    obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, fin⟩ := Compiler.bind_ok.mp r11
                    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                    simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                    simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                    have hmono12 : Compiler.StateMono s10 s12 := by
                      rw [← h12, ← h11]
                      exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                        Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                        List.prefix_refl _, List.prefix_refl _⟩
                    have hp210 := (((((((Compiler.freshValue_pure h3).trans (Compiler.fresh_pure h4)).trans
                      (Compiler.fresh_pure h5)).trans (Compiler.fresh_pure h6)).trans
                      (Compiler.fresh_pure h7)).trans (Compiler.boolean_pure h8)).trans
                      (Compiler.validateValue_pure h9)).trans (Compiler.guarded_pure h10)
                    have hs2Sound := (hsound.of_mono hmono12).of_mono hp210.toMono
                    have hs1Sound := hs2Sound.of_mono
                      (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                    rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hevents
                    obtain ⟨wr2, hev12, hevOp⟩ := hevents.split
                    obtain ⟨wr1, hev1, hev2⟩ := hev12.split
                    simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                      List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte] at hevOp
                    cases hevOp with
                    | cons hstep hnil =>
                        cases hnil
                        obtain ⟨idx, wOld, wNew, hwNew, hget, htyEq, rfl⟩ := hstep
                        obtain ⟨wPtr, sPtr, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
                        have hwPtrEq : wPtr = .mutPtr target (addr.denote a) :=
                          Compiler.mutPtr_decoded_eq hdec1
                        subst hwPtrEq
                        obtain ⟨wVal, sVal, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
                          ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                            (hrepLoc.mono hHp1 hSp1) hSy1 hev2
                        have hEqW : wVal = wNew := Option.some.inj (hdec2.symm.trans hwNew)
                        subst hEqW
                        have hRepPtr2 := hRep1.mono hHp2 hSp2
                        cases hRepPtr2 with
                        | mutPtr hInS =>
                            obtain ⟨_, hSchEq, hwrOk, hSy3⟩ :=
                              hSy2.write hInS hget htyEq hRep2
                            refine ⟨.tuple [], .tuple [], h2', r2'.set idx sVal,
                              by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil] using
                                Compiler.decode_tuple hdecls htags .nil,
                              .write heval1 heval2 hwrOk, hHp1.trans hHp2, ?_, hSy3, .tuple .nil⟩
                            rw [hSchEq]
                            exact hSp1.trans hSp2
  | allocSlice initExpr lenExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨iRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        obtain ⟨lRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
        obtain ⟨lenField, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
        obtain ⟨hlenVal, rfl⟩ := Compiler.asField_ok h3
        obtain ⟨isZeroVar, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
        obtain ⟨nonEmptyVar, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
        obtain ⟨invLenVar, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
        obtain ⟨baseVar, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
        obtain ⟨tAfterVar, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
        obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
        obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
        obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
        obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
        obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
        obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
        obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
        obtain ⟨⟨⟩, s16, h16, r16⟩ := Compiler.bind_ok.mp r15
        obtain ⟨⟨⟩, s17, h17, r17⟩ := Compiler.bind_ok.mp r16
        obtain ⟨⟨⟩, s18, h18, r18⟩ := Compiler.bind_ok.mp r17
        obtain ⟨⟨⟩, s19, h19, fin⟩ := Compiler.bind_ok.mp r18
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        simp only [Compiler.emitSliceInit_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h19
        have hmono19 : Compiler.StateMono s18 s19 := by
          rw [← h19]
          exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
            List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
            Compiler.prefix_push _ _⟩
        have hp11_18 : Compiler.PureStep s11 s18 :=
          ((((((Compiler.guarded_pure h12).trans (Compiler.constrain_pure h13)).trans
            (Compiler.boolean_pure h14)).trans (Compiler.constrain_pure h15)).trans
            (Compiler.constrain_pure h16)).trans (Compiler.constrain_pure h17)).trans
            (Compiler.constrain_pure h18)
        have hp12_18 : Compiler.PureStep s12 s18 :=
          (((((Compiler.constrain_pure h13).trans (Compiler.boolean_pure h14)).trans
            (Compiler.constrain_pure h15)).trans (Compiler.constrain_pure h16)).trans
            (Compiler.constrain_pure h17)).trans (Compiler.constrain_pure h18)
        have hp13_18 : Compiler.PureStep s13 s18 :=
          ((((Compiler.boolean_pure h14).trans (Compiler.constrain_pure h15)).trans
            (Compiler.constrain_pure h16)).trans (Compiler.constrain_pure h17)).trans
            (Compiler.constrain_pure h18)
        have hp16_18 : Compiler.PureStep s16 s18 :=
          (Compiler.constrain_pure h17).trans (Compiler.constrain_pure h18)
        have hp2_18 : Compiler.PureStep s2 s18 :=
          ((((((((Compiler.fresh_pure h4).trans (Compiler.fresh_pure h5)).trans
            (Compiler.fresh_pure h6)).trans (Compiler.fresh_pure h7)).trans
            (Compiler.fresh_pure h8)).trans (Compiler.boolean_pure h9)).trans
            (Compiler.validateValue_pure h10)).trans (Compiler.boolean_pure h11)).trans hp11_18
        have hs18Sat := hmono19.satisfies hsound.constraints
        have hs2Sound := (hsound.of_mono hmono19).of_mono hp2_18.toMono
        have hs1Sound := hs2Sound.of_mono
          (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
        rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hevents
        obtain ⟨wr2, hev12, hevOp⟩ := hevents.split
        obtain ⟨wr1, hev1, hev2⟩ := hev12.split
        obtain ⟨wInit, sInit, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
        obtain ⟨wLen, sLen, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
          ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
            (hrepLoc.mono hHp1 hSp1) hSy1 hev2
        rw [hlenVal] at hdec2
        have hwLenEq : wLen = .field (lenField.denote a) := by
          simpa [Compiler.decode_field] using hdec2.symm
        subst hwLenEq
        cases hRep2
        have hizBool : a isZeroVar = 0 ∨ a isZeroVar = 1 := by
          have hs11Sat := hp11_18.toMono.satisfies hs18Sat
          simp only [Compiler.boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
          have heq := hs11Sat (.mul (.var isZeroVar) (.sub (.var isZeroVar) (.const 1)))
            (by rw [← h11]; simp)
          change a isZeroVar * (a isZeroVar - 1) = 0 at heq
          rcases mul_eq_zero.mp heq with h0 | h1'
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1')
        have hneEq : a nonEmptyVar = 1 - a isZeroVar := by
          have hs13Sat := hp13_18.toMono.satisfies hs18Sat
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h13
          have heq := hs13Sat
            (.sub (.var nonEmptyVar) (.mul enable (.sub (.const 1) (.var isZeroVar))))
            (by rw [← h13]; simp)
          change a nonEmptyVar - enable.denote a * (1 - a isZeroVar) = 0 at heq
          simpa [hact, sub_eq_zero] using heq
        obtain ⟨hwInitTy, _, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
        have hcn : iRes.value.type.checkNames program.enums = .ok () :=
          Compiler.layout_checkNames hlay1
        have hRepInit2 := hRep1.mono hHp2 hSp2
        rcases hizBool with hiz0 | hiz1
        · have hne1 : a nonEmptyVar = 1 := by simp [hneEq, hiz0]
          simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
            MutEvent.activeEventsOf, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
            hne1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hevOp
          cases hevOp with
          | cons hstep hnil =>
              cases hnil
              obtain ⟨lenNat, wInit', hlenPos, hlenLt, hlenEq, hwInit', hfresh, rfl⟩ := hstep
              have hEqW : wInit = wInit' := Option.some.inj (hdec1.symm.trans hwInit')
              subst hEqW
              have hSmall48 : OfflineRam.SmallCast F sliceBound :=
                OfflineRam.smallCast_mono hSmall (by unfold sliceBound; norm_num)
              obtain ⟨hSp3, hSy3, hRep3⟩ :=
                hSy2.allocSlice hSmall48 hRepInit2 hlenPos hlenLt hfresh
              rw [hwInitTy] at hRep3
              rw [hlenEq] at heval2
              exact ⟨.mutSlice iRes.value.type (a baseVar) (lenNat : F),
                .mutSlice sInit.type (if lenNat = 0 then 0 else r2'.length) lenNat,
                h2', r2' ++ List.replicate lenNat sInit,
                by simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                    Scalar.Circuit.ArithExpr.denote, hlenEq]
                   exact Compiler.decode_mutSlice hcn (a baseVar) (lenNat : F),
                .allocSlice heval1 heval2 hlenLt,
                hHp1.trans hHp2, (hSp1.trans hSp2).trans hSp3, hSy3, hRep3⟩
        · have hne0 : a nonEmptyVar = 0 := by simp [hneEq, hiz1]
          have hlenZero : lenField.denote a = 0 := by
            have hs12Sat := hp12_18.toMono.satisfies hs18Sat
            simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
            have heq := hs12Sat (.mul enable (.mul (.var isZeroVar) lenField))
              (by rw [← h12]; simp)
            change enable.denote a * (a isZeroVar * lenField.denote a) = 0 at heq
            simpa [hact, hiz1] using heq
          have hbaseZero : a baseVar = 0 := by
            have hs16Sat := hp16_18.toMono.satisfies hs18Sat
            simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
            have heq := hs16Sat (.mul (.sub enable (.var nonEmptyVar)) (.var baseVar))
              (by rw [← h16]; simp)
            change (enable.denote a - a nonEmptyVar) * a baseVar = 0 at heq
            simpa [hact, hne0] using heq
          simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
            MutEvent.activeEventsOf, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
            hne0, ne_eq, not_true_eq_false, ↓reduceIte] at hevOp
          cases hevOp
          have hlen0' : lenField.denote a = ((0 : Nat) : F) := by simpa using hlenZero
          rw [hlen0'] at heval2
          have htyEq : sInit.type = iRes.value.type := hRep1.type_eq.trans hwInitTy
          refine ⟨.mutSlice iRes.value.type 0 ((0 : Nat) : F),
            .mutSlice sInit.type (if 0 = 0 then 0 else r2'.length) 0,
            h2', r2' ++ List.replicate 0 sInit,
            by simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hbaseZero, hlen0']
               exact Compiler.decode_mutSlice hcn 0 ((0 : Nat) : F),
            .allocSlice heval1 heval2 (by unfold sliceBound; norm_num),
            hHp1.trans hHp2, hSp1.trans hSp2, by simpa using hSy2, ?_⟩
          simp only [↓reduceIte, htyEq]
          exact .mutSlice (by unfold sliceBound; norm_num) (fun _ => ⟨rfl, rfl⟩)
            (fun k hk => (Nat.not_lt_zero k hk).elim)
  | sliceLen sliceExpr =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target =>
          cases ws with
          | nil => simp at r1
          | cons base ws => cases ws with
            | nil => simp at r1
            | cons len ws => cases ws with
              | cons => simp at r1
              | nil =>
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [] using r1)
                  obtain ⟨wSlice, sSlice, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hsound hact hdecLoc hrepLoc hsync hevents
                  have hwEq := Compiler.mutSlice_decoded_eq hdec1
                  subst hwEq
                  obtain ⟨sBase, sLen, rfl, hLenEq, _, _, _⟩ := hRep1.inv_mutSlice
                  exact ⟨.field (sLen : F), .field (sLen : F), h1', r1',
                    by simpa [Compiler.MutWireValue.map_field, hLenEq] using
                      Compiler.decode_field program.enums (sLen : F),
                    .sliceLen heval1, hHp1, hSp1, hSy1, .field _⟩
  | sliceRead sliceExpr idxExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨idx, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                    obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                    obtain ⟨val, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                    obtain ⟨tPrev, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                    obtain ⟨l0, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                    obtain ⟨l1, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                    obtain ⟨l2, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                    obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                    obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                    obtain ⟨⟨⟩, s15, h15, fin⟩ := Compiler.bind_ok.mp r14
                    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                    simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                    simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                    have hmono15 : Compiler.StateMono s13 s15 := by
                      rw [← h15, ← h14]
                      exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                        Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                        List.prefix_refl _, List.prefix_refl _⟩
                    have hp5_13 := (((((((Compiler.freshValue_pure h6).trans (Compiler.fresh_pure h7)).trans
                      (Compiler.fresh_pure h8)).trans (Compiler.fresh_pure h9)).trans
                      (Compiler.fresh_pure h10)).trans (Compiler.boolean_pure h11)).trans
                      (Compiler.validateValue_pure h12)).trans (Compiler.guarded_pure h13)
                    have hs5Sound := (hsound.of_mono hmono15).of_mono hp5_13.toMono
                    have hs4Sound := hs5Sound.of_mono (Compiler.emitRange48_mono h5).1
                    have hs2Sound := hs4Sound.of_mono (Compiler.emitRange48_mono h4).1
                    have hs1Sound := hs2Sound.of_mono
                      (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                    rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hevents
                    obtain ⟨wr2, hev12, hevOp⟩ := hevents.split
                    obtain ⟨wr1, hev1, hev2⟩ := hev12.split
                    simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                      List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte] at hevOp
                    cases hevOp with
                    | cons hstep hnil =>
                        cases hnil
                        obtain ⟨wVal, hwVal, hmem, rfl⟩ := hstep
                        obtain ⟨wSlice, sSlice, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
                        obtain ⟨wIdx, sIdx, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
                          ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                            (hrepLoc.mono hHp1 hSp1) hSy1 hev2
                        have hwSliceEq := Compiler.mutSlice_decoded_eq hdec1
                        subst hwSliceEq
                        rw [hidxVal] at hdec2
                        have hwIdxEq : wIdx = .field (idx.denote a) := by
                          simpa [Compiler.decode_field] using hdec2.symm
                        subst hwIdxEq
                        cases hRep2
                        have hRep1' := hRep1.mono hHp2 hSp2
                        obtain ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩ := hRep1'.inv_mutSlice
                        have hIdxR := Compiler.emitRange48_sound h4 hs4Sound hact
                        have hRemR := Compiler.emitRange48_sound h5 hs5Sound hact
                        change Slice.InRange48 F (len.denote a - 1 - idx.denote a) at hRemR
                        rw [hLenEq] at hRemR
                        obtain ⟨idxNat, hIdxLt, hIdxCast⟩ := Slice.boundsCheck_nat_lt
                          (OfflineRam.smallCast_mono hSmall (by norm_num)) hlen hIdxR hRemR
                        have hAddrEq : ArithExpr.denote a (.add base idx) =
                            base.denote a + (idxNat : F) := by
                          change base.denote a + idx.denote a = _
                          rw [hIdxCast]
                        dsimp only at hmem
                        rw [hAddrEq] at hmem
                        obtain ⟨sCell, hread, hrepCell⟩ := hSy2.read (hcells idxNat hIdxLt) hmem
                        obtain ⟨_, _, hPtrEq, hget, htyCell⟩ := readRam_ok hread
                        rcases MutValue.mutPtr.inj hPtrEq with ⟨rfl, rfl⟩
                        rw [hIdxCast] at heval2
                        exact ⟨wVal, sCell, h2', r2', hwVal,
                          .sliceRead heval1 heval2 (lt_trans hIdxLt hlen) hIdxLt hget htyCell,
                          hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hrepCell⟩
  | sliceWrite sliceExpr idxExpr valExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨idx, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                    obtain ⟨vRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    split at r4
                    · simp at r4
                    · obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                      obtain ⟨oldVal, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                      obtain ⟨tPrev, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                      obtain ⟨l0, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                      obtain ⟨l1, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                      obtain ⟨l2, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                      obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                      obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                      obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
                      obtain ⟨⟨⟩, s16, h16, fin⟩ := Compiler.bind_ok.mp r15
                      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                      simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                      simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                      have hmono16 : Compiler.StateMono s14 s16 := by
                        rw [← h16, ← h15]
                        exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                          Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                          List.prefix_refl _, List.prefix_refl _⟩
                      have hp6_14 := (((((((Compiler.freshValue_pure h7).trans (Compiler.fresh_pure h8)).trans
                        (Compiler.fresh_pure h9)).trans (Compiler.fresh_pure h10)).trans
                        (Compiler.fresh_pure h11)).trans (Compiler.boolean_pure h12)).trans
                        (Compiler.validateValue_pure h13)).trans (Compiler.guarded_pure h14)
                      have hs6Sound := (hsound.of_mono hmono16).of_mono hp6_14.toMono
                      have hs5Sound := hs6Sound.of_mono (Compiler.emitRange48_mono h6).1
                      have hs4Sound := hs5Sound.of_mono (Compiler.emitRange48_mono h5).1
                      have hs2Sound := hs4Sound.of_mono
                        (Compiler.lowerExpr_timing h4 hs4Sound.constraints).mono
                      have hs1Sound := hs2Sound.of_mono
                        (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                      rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append,
                        MutEvent.activeEvents_append] at hevents
                      obtain ⟨wr3, hev123, hevOp⟩ := hevents.split
                      obtain ⟨wr2, hev12, hev3⟩ := hev123.split
                      obtain ⟨wr1, hev1, hev2⟩ := hev12.split
                      simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                        List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte] at hevOp
                      cases hevOp with
                      | cons hstep hnil =>
                          cases hnil
                          obtain ⟨wIdxCell, wOld, wNew, hwNew, hgetW, htyEq, rfl⟩ := hstep
                          obtain ⟨wSlice, sSlice, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
                          obtain ⟨wIdx, sIdx, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
                            ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                              (hrepLoc.mono hHp1 hSp1) hSy1 hev2
                          obtain ⟨wVal, sVal, h3', r3', hdec3, heval3, hHp3, hSp3, hSy3, hRep3⟩ :=
                            ihExpr (by simp at hsz; omega) h4 hs4Sound hact hdecLoc
                              (hrepLoc.mono (hHp1.trans hHp2) (hSp1.trans hSp2)) hSy2 hev3
                          have hwSliceEq := Compiler.mutSlice_decoded_eq hdec1
                          subst hwSliceEq
                          rw [hidxVal] at hdec2
                          have hwIdxEq : wIdx = .field (idx.denote a) := by
                            simpa [Compiler.decode_field] using hdec2.symm
                          subst hwIdxEq
                          cases hRep2
                          have hEqW : wVal = wNew := Option.some.inj (hdec3.symm.trans hwNew)
                          subst hEqW
                          have hRep1' := hRep1.mono (hHp2.trans hHp3) (hSp2.trans hSp3)
                          obtain ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩ := hRep1'.inv_mutSlice
                          have hIdxR := Compiler.emitRange48_sound h5 hs5Sound hact
                          have hRemR := Compiler.emitRange48_sound h6 hs6Sound hact
                          change Slice.InRange48 F (len.denote a - 1 - idx.denote a) at hRemR
                          rw [hLenEq] at hRemR
                          obtain ⟨idxNat, hIdxLt, hIdxCast⟩ := Slice.boundsCheck_nat_lt
                            (OfflineRam.smallCast_mono hSmall (by norm_num)) hlen hIdxR hRemR
                          have hAddrEq : ArithExpr.denote a (.add base idx) =
                              base.denote a + (idxNat : F) := by
                            change base.denote a + idx.denote a = _
                            rw [hIdxCast]
                          dsimp only at hgetW
                          rw [hAddrEq] at hgetW
                          obtain ⟨hCellEq, hSchEq, hwrOk, hSy4⟩ :=
                            hSy3.write (hcells idxNat hIdxLt) hgetW htyEq hRep3
                          obtain ⟨_, _, existing, hPtrEq, hcellAt, hexTy, hvalTy, _⟩ := writeRam_ok hwrOk
                          rcases MutValue.mutPtr.inj hPtrEq with ⟨rfl, rfl⟩
                          rw [hIdxCast] at heval2
                          subst hCellEq
                          refine ⟨.tuple [], .tuple [], h3', r3'.set (sBase + idxNat) sVal,
                            by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil] using
                              Compiler.decode_tuple hdecls htags .nil,
                            .sliceWrite heval1 heval2 heval3 (lt_trans hIdxLt hlen) hIdxLt
                              hcellAt hexTy hvalTy,
                            (hHp1.trans hHp2).trans hHp3, ?_,
                            by dsimp only; rw [hAddrEq]; exact hSy4, .tuple .nil⟩
                          dsimp only
                          rw [hAddrEq, hSchEq]
                          exact (hSp1.trans hSp2).trans hSp3
  | sliceSub sliceExpr startExpr newLenExpr =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target =>
          cases ws with
          | nil => simp at r1
          | cons base ws => cases ws with
            | nil => simp at r1
            | cons len ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨stRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨start, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨hstVal, rfl⟩ := Compiler.asField_ok h3
                  obtain ⟨nlRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨newLen, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨hnlVal, rfl⟩ := Compiler.asField_ok h5
                  obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨isZeroVar, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                  obtain ⟨invNewVar, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                  obtain ⟨outBaseVar, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                  obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                  obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                  obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                  obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
                  obtain ⟨⟨⟩, s16, h16, fin⟩ := Compiler.bind_ok.mp r15
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  have hp12_16 : Compiler.PureStep s12 s16 :=
                    (((Compiler.guarded_pure h13).trans (Compiler.guarded_pure h14)).trans
                      (Compiler.guarded_pure h15)).trans (Compiler.guarded_pure h16)
                  have hp13_16 : Compiler.PureStep s13 s16 :=
                    ((Compiler.guarded_pure h14).trans (Compiler.guarded_pure h15)).trans
                      (Compiler.guarded_pure h16)
                  have hp14_16 : Compiler.PureStep s14 s16 :=
                    (Compiler.guarded_pure h15).trans (Compiler.guarded_pure h16)
                  have hp15_16 : Compiler.PureStep s15 s16 := Compiler.guarded_pure h16
                  have hp8_16 : Compiler.PureStep s8 s16 :=
                    ((((Compiler.fresh_pure h9).trans (Compiler.fresh_pure h10)).trans
                      (Compiler.fresh_pure h11)).trans (Compiler.boolean_pure h12)).trans hp12_16
                  have hs8Sound := hsound.of_mono hp8_16.toMono
                  have hs7Sound := hs8Sound.of_mono (Compiler.emitRange48_mono h8).1
                  have hs6Sound := hs7Sound.of_mono (Compiler.emitRange48_mono h7).1
                  have hs4Sound := hs6Sound.of_mono (Compiler.emitRange48_mono h6).1
                  have hs2Sound := hs4Sound.of_mono
                    (Compiler.lowerExpr_timing h4 hs4Sound.constraints).mono
                  have hs1Sound := hs2Sound.of_mono
                    (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                  rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hevents
                  obtain ⟨wr2, hev12, hev3⟩ := hevents.split
                  obtain ⟨wr1, hev1, hev2⟩ := hev12.split
                  obtain ⟨wSlice, sSlice, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
                  obtain ⟨wStart, sStart, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
                    ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                      (hrepLoc.mono hHp1 hSp1) hSy1 hev2
                  obtain ⟨wNewLen, sNewLen, h3', r3', hdec3, heval3, hHp3, hSp3, hSy3, hRep3⟩ :=
                    ihExpr (by simp at hsz; omega) h4 hs4Sound hact hdecLoc
                      (hrepLoc.mono (hHp1.trans hHp2) (hSp1.trans hSp2)) hSy2 hev3
                  have hwSliceEq := Compiler.mutSlice_decoded_eq hdec1
                  subst hwSliceEq
                  rw [hstVal] at hdec2
                  have hwStartEq : wStart = .field (start.denote a) := by
                    simpa [Compiler.decode_field] using hdec2.symm
                  subst hwStartEq
                  cases hRep2
                  rw [hnlVal] at hdec3
                  have hwNewLenEq : wNewLen = .field (newLen.denote a) := by
                    simpa [Compiler.decode_field] using hdec3.symm
                  subst hwNewLenEq
                  cases hRep3
                  obtain ⟨_, _, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
                  have hcn : target.checkNames program.enums = .ok () := by
                    simpa [MutTy.checkNames] using Compiler.layout_checkNames hlay1
                  have hRep1' := hRep1.mono (hHp2.trans hHp3) (hSp2.trans hSp3)
                  obtain ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩ := hRep1'.inv_mutSlice
                  have hStartR := Compiler.emitRange48_sound h6 hs6Sound hact
                  have hNewLenR := Compiler.emitRange48_sound h7 hs7Sound hact
                  have hRemR := Compiler.emitRange48_sound h8 hs8Sound hact
                  change Slice.InRange48 F (len.denote a - start.denote a - newLen.denote a) at hRemR
                  rw [hLenEq] at hRemR
                  obtain ⟨startNat, newLenNat, hLe, hStartCast, hNewLenCast⟩ :=
                    Slice.subSliceBounds_nat_le hSmall hlen hStartR hNewLenR hRemR
                  have hizBool : a isZeroVar = 0 ∨ a isZeroVar = 1 := by
                    have hs12Sat := hp12_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                    have heq := hs12Sat
                      (.mul (.var isZeroVar) (.sub (.var isZeroVar) (.const 1)))
                      (by rw [← h12]; simp)
                    change a isZeroVar * (a isZeroVar - 1) = 0 at heq
                    rcases mul_eq_zero.mp heq with h0 | h1'
                    · exact Or.inl h0
                    · exact Or.inr (sub_eq_zero.mp h1')
                  have hizZeroNew : a isZeroVar * newLen.denote a = 0 := by
                    have hs13Sat := hp13_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h13
                    have heq := hs13Sat (.mul enable (.mul (.var isZeroVar) newLen))
                      (by rw [← h13]; simp)
                    change enable.denote a * (a isZeroVar * newLen.denote a) = 0 at heq
                    simpa [hact] using heq
                  have hizInv : (1 - a isZeroVar) * (1 - newLen.denote a * a invNewVar) = 0 := by
                    have hs14Sat := hp14_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                    have heq := hs14Sat (.mul enable
                      (.mul (.sub (.const 1) (.var isZeroVar))
                        (.sub (.const 1) (.mul newLen (.var invNewVar)))))
                      (by rw [← h14]; simp)
                    change enable.denote a *
                      ((1 - a isZeroVar) * (1 - newLen.denote a * a invNewVar)) = 0 at heq
                    simpa [hact] using heq
                  have hizBase0 : a isZeroVar * a outBaseVar = 0 := by
                    have hs15Sat := hp15_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                    have heq := hs15Sat (.mul enable (.mul (.var isZeroVar) (.var outBaseVar)))
                      (by rw [← h15]; simp)
                    change enable.denote a * (a isZeroVar * a outBaseVar) = 0 at heq
                    simpa [hact] using heq
                  have hizBaseAdd :
                      (1 - a isZeroVar) * (a outBaseVar - (base.denote a + start.denote a)) = 0 := by
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                    have heq := hsound.constraints (.mul enable
                      (.mul (.sub (.const 1) (.var isZeroVar))
                        (.sub (.var outBaseVar) (.add base start))))
                      (by rw [← h16]; simp)
                    change enable.denote a *
                      ((1 - a isZeroVar) * (a outBaseVar - (base.denote a + start.denote a))) = 0 at heq
                    simpa [hact] using heq
                  have hStartBound : startNat < sliceBound := by omega
                  have hNewLenBound : newLenNat < sliceBound := by omega
                  have hRepOut : Represents (rom.decode program.enums) h3' (ramSchema wr')
                      (.mutSlice target (if newLenNat = 0 then 0 else sBase + startNat) newLenNat)
                      (.mutSlice target (a outBaseVar) (newLenNat : F)) := by
                    refine .mutSlice hNewLenBound ?_ ?_
                    · intro h0
                      have hnl0 : newLen.denote a = 0 := by simpa [h0] using hNewLenCast
                      have hiz1 : a isZeroVar = 1 := by
                        rcases hizBool with hz0 | hz1
                        · simp [hz0, hnl0] at hizInv
                        · exact hz1
                      have hout0 : a outBaseVar = 0 := by simpa [hiz1] using hizBase0
                      simp [h0, hout0]
                    · intro k hk
                      have hne0 : newLenNat ≠ 0 := by omega
                      have hnlNe : newLen.denote a ≠ 0 := by
                        rw [hNewLenCast]
                        intro hz
                        have hSmall48 : OfflineRam.SmallCast F sliceBound :=
                          OfflineRam.smallCast_mono hSmall (by unfold sliceBound; norm_num)
                        exact hne0 (hSmall48 newLenNat hNewLenBound hz)
                      have hiz0 : a isZeroVar = 0 := by
                        rcases hizBool with hz0 | hz1
                        · exact hz0
                        · simp [hz1, hnlNe] at hizZeroNew
                      have houtEq : a outBaseVar = base.denote a + (startNat : F) := by
                        rw [hiz0, sub_zero, one_mul, sub_eq_zero, hStartCast] at hizBaseAdd
                        exact hizBaseAdd
                      simp only [hne0, ↓reduceIte, houtEq]
                      have hcell := hcells (startNat + k) (by omega)
                      rw [Nat.add_assoc]
                      simpa [Nat.cast_add, add_assoc] using hcell
                  rw [hStartCast] at heval2
                  rw [hNewLenCast] at heval3
                  exact ⟨.mutSlice target (a outBaseVar) (newLenNat : F),
                    .mutSlice target (if newLenNat = 0 then 0 else sBase + startNat) newLenNat,
                    h3', r3',
                    by simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                        Scalar.Circuit.ArithExpr.denote, hNewLenCast]
                       exact Compiler.decode_mutSlice hcn (a outBaseVar) (newLenNat : F),
                    .sliceSub heval1 heval2 heval3 hStartBound hNewLenBound hLe,
                    (hHp1.trans hHp2).trans hHp3, (hSp1.trans hSp2).trans hSp3, hSy3, hRepOut⟩
  | neg e =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, _, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨poly, _, h2, fin⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hval, rfl⟩ := Compiler.asField_ok h2
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      obtain ⟨wVal, sVal, h', r', hdec, heval, hHp, hSp, hSy, hRep⟩ :=
        ihExpr (by simp at hsz; omega) h1 hsound hact hdecLoc hrepLoc hsync hevents
      rw [hval] at hdec
      have hwF : wVal = .field (poly.denote a) := by
        simpa [Compiler.decode_field] using hdec.symm
      subst hwF
      cases hRep
      exact ⟨.field (-(poly.denote a)), .field (-(poly.denote a)), h', r',
        by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
          Compiler.decode_field program.enums (-(poly.denote a)),
        .neg heval rfl, hHp, hSp, hSy, .field _⟩
  | hint type key _ =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨kRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      split at r1
      · simp at r1
      · rename_i hpf
        have hpf' : type.pointerFree program.enums = true := by simpa using hpf
        obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hp := (Compiler.freshValue_pure h2).trans (Compiler.validateValue_pure h3)
        obtain ⟨_, _, h', r', _, heval, hHp, hSp, hSy, _⟩ :=
          ihExpr (by simp at hsz; omega) h1 (hsound.of_mono hp.toMono) hact hdecLoc hrepLoc
            hsync hevents
        obtain ⟨wRes, hwRes⟩ :=
          Compiler.validateValue_sound hdecls h3 hsound.constraints hact
        obtain ⟨htyRes, hwfRes, _, _, _⟩ := MutWireValue.decode_spec hwRes
        have hresTy : result.type = type := (Compiler.freshValue_spec h2).2.2.1
        have htyEq : wRes.type = type := by simpa [hresTy] using htyRes
        have hpfVal : wRes.pointerFree = true :=
          Compiler.pointerFree_of_type (htyEq ▸ hpf') hwfRes
        obtain ⟨c, hc⟩ := Compiler.exists_constant hpfVal
        have hcTyped : c.WellTyped program.enums type := by
          simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq]
          have hct : c.type = type := by rw [← MutConstant.toValue_type (A := F), hc, htyEq]
          have hcw : c.wellFormed program.enums = true := by
            rw [← MutConstant.toValue_wellFormed (A := F), hc, hwfRes]
          exact ⟨hct, hcw⟩
        exact ⟨wRes, c.toValue, h', r', hwRes, .hint heval hcTyped, hHp, hSp, hSy,
          hc ▸ Represents.of_constant _ _ _ c⟩
  | assertEq assertion left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      split at r2
      · simp at r2
      · rename_i hpf
        have hpf' : lRes.value.type.pointerFree program.enums = true := by simpa using hpf
        obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hs2Sound := hsound.of_mono (Compiler.constrainValue_pure h3).toMono
        have hs1Sound := hs2Sound.of_mono (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
        rw [MutEvent.activeEvents_append] at hevents
        obtain ⟨wr1, hev1, hev2⟩ := hevents.split
        obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
        obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
          ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
            (hrepLoc.mono hHp1 hSp1) hSy1 hev2
        have hvalEq := Compiler.constrainValue_sound h3 hsound.constraints hact
        have hwEq : w1 = w2 := Option.some.inj (by rw [← hdec1, hvalEq, hdec2])
        subst hwEq
        obtain ⟨hty1, hwf1, _, _, _⟩ := MutWireValue.decode_spec hdec1
        have hpf1 : w1.pointerFree = true :=
          Compiler.pointerFree_of_type (by simpa [hty1] using hpf') hwf1
        obtain ⟨c1, hs1Eq, hw1Eq⟩ := (hRep1.mono hHp2 hSp2).eq_of_pointerFree hpf1
        obtain ⟨c2, hs2Eq, hw2Eq⟩ := hRep2.eq_of_pointerFree hpf1
        have hcEq : c1 = c2 := mutConstant_toValue_injective (hw1Eq.symm.trans hw2Eq)
        subst hcEq
        have hsEq : s1' = s2' := hs1Eq.trans hs2Eq.symm
        subst hsEq
        have hassert : evalAssertEq assertion s1' s1' = .ok (.tuple []) :=
          evalAssertEq_ok.mpr ⟨by rw [hs1Eq]; exact MutConstant.toValue_pointerFree _, rfl, rfl⟩
        exact ⟨.tuple [], .tuple [], h2', r2',
          by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil] using
            Compiler.decode_tuple hdecls htags .nil,
          .assertEq heval1 heval2 hassert, hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .tuple .nil⟩
  | ptrEq left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | ptr target1 =>
          cases ws1 with
          | nil => simp at r1
          | cons a1 ws1 => cases ws1 with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                cases t2 with
                | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                | ptr target2 =>
                    cases ws2 with
                    | nil => simp at r2
                    | cons a2 ws2 => cases ws2 with
                      | cons => simp at r2
                      | nil =>
                          dsimp only at r2
                          split at r2
                          · simp at r2
                          · rename_i ht
                            have htEq : target1 = target2 := by simpa using ht
                            subst htEq
                            obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                            have hs2Sound := hsound.of_mono (Compiler.equalIndicator_pure h3).toMono
                            have hs1Sound := hs2Sound.of_mono
                              (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                            rw [MutEvent.activeEvents_append] at hevents
                            obtain ⟨wr1, hev1, hev2⟩ := hevents.split
                            obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                              ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc
                                hsync hev1
                            obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
                              ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                                (hrepLoc.mono hHp1 hSp1) hSy1 hev2
                            have hw1 := Compiler.ptr_decoded_eq hdec1
                            have hw2 := Compiler.ptr_decoded_eq hdec2
                            subst hw1; subst hw2
                            have hRep1' := hRep1.mono hHp2 hSp2
                            cases hRep1' with
                            | @ptr _ idx1 _ src1 wCell1 hH1 hR1 ht1 hwt1 hC1 =>
                                cases hRep2 with
                                | @ptr _ idx2 _ src2 wCell2 hH2 hR2 ht2 hwt2 hC2 =>
                                    have hind := Compiler.equalIndicator_sound h3 hsound.constraints
                                    change eqE.denote a =
                                      if a1.denote a - a2.denote a = 0 then 1 else 0 at hind
                                    simp only [sub_eq_zero] at hind
                                    let b : Bool := decide (a1.denote a = a2.denote a)
                                    have heqVal : eqE.denote a = if b then 1 else 0 := by
                                      dsimp only [b]; rw [hind]; split <;> simp [*]
                                    refine ⟨.field (if b then 1 else 0),
                                      .field (if b then 1 else 0), h2', r2',
                                      by simpa [heqVal] using Compiler.decode_field program.enums _,
                                      EvalExpr.ptrEq (equal := b) heval1 heval2
                                        (List.getElem?_eq_some_iff.mp hH1).1
                                        (List.getElem?_eq_some_iff.mp hH2).1 ?_,
                                      hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .field _⟩
                                    intro hb
                                    have haEq : a1.denote a = a2.denote a := by simpa [b] using hb
                                    have hR1' : (a2.denote a, wCell1) ∈ (rom.decode program.enums).entries :=
                                      haEq ▸ hR1
                                    exact Represents.heapValueEq hromD hSy2.schema_nodup
                                      (OfflineRam.smallCast_mono hSmall (by unfold sliceBound; norm_num))
                                      (.ptr hH1 hR1' ht1 hwt1 hC1) (.ptr hH2 hR2 ht2 hwt2 hC2)
  | mutPtrEq left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
      | mutPtr target1 =>
          cases ws1 with
          | nil => simp at r1
          | cons a1 ws1 => cases ws1 with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                cases t2 with
                | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                | mutPtr target2 =>
                    cases ws2 with
                    | nil => simp at r2
                    | cons a2 ws2 => cases ws2 with
                      | cons => simp at r2
                      | nil =>
                          dsimp only at r2
                          split at r2
                          · simp at r2
                          · rename_i ht
                            have htEq : target1 = target2 := by simpa using ht
                            subst htEq
                            obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                            have hs2Sound := hsound.of_mono (Compiler.equalIndicator_pure h3).toMono
                            have hs1Sound := hs2Sound.of_mono
                              (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                            rw [MutEvent.activeEvents_append] at hevents
                            obtain ⟨wr1, hev1, hev2⟩ := hevents.split
                            obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
                              ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc
                                hsync hev1
                            obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
                              ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                                (hrepLoc.mono hHp1 hSp1) hSy1 hev2
                            have hw1 := Compiler.mutPtr_decoded_eq hdec1
                            have hw2 := Compiler.mutPtr_decoded_eq hdec2
                            subst hw1; subst hw2
                            have hRep1' := hRep1.mono hHp2 hSp2
                            cases hRep1' with
                            | @mutPtr _ idx1 _ hS1 =>
                                cases hRep2 with
                                | @mutPtr _ idx2 _ hS2 =>
                                    have hlen : r2'.length = wr'.length := hSy2.rel.length_eq
                                    have hlt1 : idx1 < r2'.length := by
                                      rw [hlen]
                                      simpa [ramSchema] using (List.getElem?_eq_some_iff.mp hS1).1
                                    have hlt2 : idx2 < r2'.length := by
                                      rw [hlen]
                                      simpa [ramSchema] using (List.getElem?_eq_some_iff.mp hS2).1
                                    have hiff : a1.denote a = a2.denote a ↔ idx1 = idx2 := by
                                      constructor
                                      · intro heq
                                        exact Compiler.nodup_index hSy2.schema_nodup
                                          (value := a2.denote a)
                                          (by simp [List.getElem?_map, hS1, heq])
                                          (by simp [List.getElem?_map, hS2])
                                      · intro heq
                                        subst heq
                                        rw [hS1] at hS2
                                        exact (Prod.mk.inj (Option.some.inj hS2)).1
                                    have hind := Compiler.equalIndicator_sound h3 hsound.constraints
                                    change eqE.denote a =
                                      if a1.denote a - a2.denote a = 0 then 1 else 0 at hind
                                    have heqVal : eqE.denote a = if idx1 = idx2 then 1 else 0 := by
                                      rw [hind]; simp only [sub_eq_zero, hiff]
                                    exact ⟨.field (if idx1 = idx2 then 1 else 0),
                                      .field (if idx1 = idx2 then 1 else 0), h2', r2',
                                      by simpa [heqVal] using Compiler.decode_field program.enums _,
                                      .mutPtrEq heval1 heval2 hlt1 hlt2,
                                      hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .field _⟩
  | binary op left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨lPoly, _, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hlVal, rfl⟩ := Compiler.asField_ok h2
      obtain ⟨rRes, s2, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨rPoly, _, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨hrVal, rfl⟩ := Compiler.asField_ok h4
      cases op with
      | add =>
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
          rw [MutEvent.activeEvents_append] at hevents
          obtain ⟨wr1, hev1, hev2⟩ := hevents.split
          have hs1Sound := hsound.of_mono (Compiler.lowerExpr_timing h3 hsound.constraints).mono
          obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
          obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hsound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hev2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2
          cases hRep1; cases hRep2
          exact ⟨.field (lPoly.denote a + rPoly.denote a),
            .field (lPoly.denote a + rPoly.denote a), h2', r2',
            Compiler.decode_field program.enums _, .binary heval1 heval2 rfl,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .field _⟩
      | sub =>
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
          rw [MutEvent.activeEvents_append] at hevents
          obtain ⟨wr1, hev1, hev2⟩ := hevents.split
          have hs1Sound := hsound.of_mono (Compiler.lowerExpr_timing h3 hsound.constraints).mono
          obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
          obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hsound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hev2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2
          cases hRep1; cases hRep2
          exact ⟨.field (lPoly.denote a - rPoly.denote a),
            .field (lPoly.denote a - rPoly.denote a), h2', r2',
            Compiler.decode_field program.enums _, .binary heval1 heval2 rfl,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .field _⟩
      | mul =>
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
          rw [MutEvent.activeEvents_append] at hevents
          obtain ⟨wr1, hev1, hev2⟩ := hevents.split
          have hs1Sound := hsound.of_mono (Compiler.lowerExpr_timing h3 hsound.constraints).mono
          obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
          obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hsound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hev2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2
          cases hRep1; cases hRep2
          exact ⟨.field (lPoly.denote a * rPoly.denote a),
            .field (lPoly.denote a * rPoly.denote a), h2', r2',
            Compiler.decode_field program.enums _, .binary heval1 heval2 rfl,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .field _⟩
      | div =>
          obtain ⟨inv, s3, h5, r5⟩ := Compiler.bind_ok.mp r4
          obtain ⟨⟨⟩, s4, h6, fin⟩ := Compiler.bind_ok.mp r5
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          rw [MutEvent.activeEvents_append] at hevents
          obtain ⟨wr1, hev1, hev2⟩ := hevents.split
          have hp := (Compiler.fresh_pure h5).trans (Compiler.guarded_pure h6)
          have hs2Sound := hsound.of_mono hp.toMono
          have hs1Sound := hs2Sound.of_mono (Compiler.lowerExpr_timing h3 hs2Sound.constraints).mono
          obtain ⟨w1, s1', h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
          obtain ⟨w2, s2', h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hs2Sound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hev2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2
          cases hRep1; cases hRep2
          have hmul1 : rPoly.denote a * a inv = 1 := by
            simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
            have heq := hsound.constraints
              (.mul enable (.sub (.mul rPoly (.var inv)) (.const 1))) (by rw [← h6]; simp)
            change enable.denote a * (rPoly.denote a * a inv - 1) = 0 at heq
            simpa [hact, sub_eq_zero] using heq
          have hne : rPoly.denote a ≠ 0 := by
            intro hz; rw [hz, zero_mul] at hmul1; exact zero_ne_one hmul1
          have hdivEq : lPoly.denote a * a inv = lPoly.denote a / rPoly.denote a := by
            rw [eq_div_iff hne, mul_assoc, mul_comm (a inv), hmul1, mul_one]
          exact ⟨.field (lPoly.denote a / rPoly.denote a),
            .field (lPoly.denote a / rPoly.denote a), h2', r2',
            by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hdivEq] using
              Compiler.decode_field program.enums (lPoly.denote a / rPoly.denote a),
            .binary heval1 heval2 (by simp [evalBinOp, hne]),
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .field _⟩
  | call name args =>
      cases hf : program.findSignature? name with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some callee =>
          simp only [Compiler.lowerExpr, hf] at compiled
          split at compiled
          · simp at compiled
          · obtain ⟨⟨argVals, tArgs, evsArgs⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
            split at r1
            · simp at r1
            · obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
              obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
              obtain ⟨⟨⟩, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
              obtain ⟨⟨⟩, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
              have hp15 := (((Compiler.freshValue_pure h2).trans
                (Compiler.boolean_pure h3)).trans
                (Compiler.validateValues_pure h4)).trans
                (Compiler.validateValue_pure h5)
              cases hcm : callee.isMutable with
              | true =>
                  simp only [hcm, ↓reduceIte] at r6
                  obtain ⟨tAfter, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  simp only [Compiler.emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                  have hmono7 : Compiler.StateMono s6 s7 := by
                    rw [← h7]
                    exact ⟨le_rfl, List.prefix_refl _, Compiler.prefix_push _ _,
                      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                      List.prefix_refl _, List.prefix_refl _⟩
                  have hs5Sound := (hsound.of_mono hmono7).of_mono (Compiler.fresh_pure h6).toMono
                  have hs1Sound := hs5Sound.of_mono hp15.toMono
                  obtain ⟨wRes, hwRes⟩ :=
                    Compiler.validateValue_sound hdecls h5 hs5Sound.constraints hact
                  rw [MutEvent.activeEvents_append] at hevents
                  obtain ⟨wrMid, hevArgs, hevCall⟩ := hevents.split
                  simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                    List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte] at hevCall
                  cases hevCall with
                  | cons hstep hnil =>
                      cases hnil
                      obtain ⟨hSpCall, hCallStep⟩ := hstep
                      obtain ⟨wArgs, sArgs, hMid, rMid, hdecArgs, hevalArgs, hHp1, hSp1, hSy1, hRepArgs⟩ :=
                        ihArgs (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hevArgs
                      have hwRes' : (result.map a).decode program.enums = some wRes := by
                        simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hwRes
                      obtain ⟨sRes, hOut, rOut, hevalFn, hHp2, hSy2, hRepRes⟩ :=
                        hCallStep hMid rMid wArgs wRes sArgs hSy1 hdecArgs hwRes' hRepArgs
                      exact ⟨wRes, sRes, hOut, rOut, hwRes, .call hevalArgs hevalFn,
                        hHp1.trans hHp2, hSp1.trans hSpCall, hSy2, hRepRes⟩
              | false =>
                  simp only [hcm, Bool.false_eq_true, ↓reduceIte] at r6
                  obtain ⟨⟨⟩, s6, h6, fin⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  simp only [Compiler.emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
                  have hmono6 : Compiler.StateMono s5 s6 := by
                    rw [← h6]
                    exact ⟨le_rfl, List.prefix_refl _, Compiler.prefix_push _ _,
                      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                      List.prefix_refl _, List.prefix_refl _⟩
                  have hs5Sound := hsound.of_mono hmono6
                  have hs1Sound := hs5Sound.of_mono hp15.toMono
                  obtain ⟨wRes, hwRes⟩ :=
                    Compiler.validateValue_sound hdecls h5 hs5Sound.constraints hact
                  obtain ⟨wArgs, sArgs, hMid, rMid, hdecArgs, hevalArgs, hHp1, hSp1, hSy1, hRepArgs⟩ :=
                    ihArgs (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hevents
                  have hwRes' : (result.map a).decode program.enums = some wRes := by
                    simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hwRes
                  have hpCall := hsound.pureCalls ⟨name, argVals, result, none, enable⟩
                    (by rw [← h6]; simp) rfl hact
                  obtain ⟨sRes, hOut, hevalFn, hHp2, hRepRes⟩ :=
                    hpCall hMid rMid wr' wArgs wRes sArgs hSy1 hdecArgs hwRes' hRepArgs
                  exact ⟨wRes, sRes, hOut, rMid, hwRes, .call hevalArgs hevalFn,
                    hHp1.trans hHp2, hSp1, hSy1.mono_heap hHp2, hRepRes⟩
  | matchValue scrutinee arms =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨⟨⟩, _, hc, r0⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨_, rfl⟩ := Compiler.lift_eq_ok hc
      obtain ⟨_, _, ht, r1⟩ := Compiler.bind_ok.mp r0
      obtain ⟨_, rfl⟩ := Compiler.lift_eq_ok ht
      obtain ⟨sRes, s1, h1, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
      have hp13 := (Compiler.freshValue_pure h2).trans (Compiler.validateValue_pure h3)
      cases isMutable with
      | true =>
          simp only [↓reduceIte] at r4
          obtain ⟨tJoin, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
          obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
          obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
          obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          have hp57 := (Compiler.excludePairs_pure h6).trans (Compiler.constrain_pure h7)
          have hs5Sound := hsound.of_mono hp57.toMono
          have hs4Sound := hs5Sound.of_mono (Compiler.lowerArms_timing h5 hs5Sound.constraints).1
          have hs1Sound := hs4Sound.of_mono (hp13.trans (Compiler.fresh_pure h4)).toMono
          have hsumEq : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
            simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
            have heq := hsound.constraints
              (.sub ((armInfo.map Prod.fst).foldl ArithExpr.add (.const 0)) enable)
              (by rw [← h7]; simp)
            simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote_foldl_add, hact, sub_eq_zero] using heq
          rw [MutEvent.activeEvents_append] at hevents
          obtain ⟨wrMid, hevScrut, hevChoice⟩ := hevents.split
          simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
            MutEvent.activeEventsOf] at hevChoice
          obtain ⟨wScrut, sScrut, hMid, rMid, hdecS, hevalS, hHp1, hSp1, hSy1, hRepS⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hevScrut
          obtain ⟨binds, body, wOut, sOut, hOut, rOut, hsel, hdecOut, hevalB, hHp2, hSp2, hSy2, hRepOut⟩ :=
            ihArms (by simp at hsz; omega) h5 hs5Sound hact hsumEq hdecS hRepS hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hevChoice
          exact ⟨wOut, sOut, hOut, rOut, hdecOut, .matchValue hevalS hsel hevalB,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hRepOut⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at r4
          obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r4
          obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
          obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          simp only [MutEvent.activeEvents_nil] at hevents
          cases hevents
          have hp57 := (Compiler.excludePairs_pure h6).trans (Compiler.constrain_pure h7)
          have hs5Sound := hsound.of_mono hp57.toMono
          have hs3Sound := hs5Sound.of_mono (Compiler.lowerArms_timing h5 hs5Sound.constraints).1
          have hs1Sound := hs3Sound.of_mono hp13.toMono
          have hsumEq : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
            simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
            have heq := hsound.constraints
              (.sub ((armInfo.map Prod.fst).foldl ArithExpr.add (.const 0)) enable)
              (by rw [← h7]; simp)
            simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote_foldl_add, hact, sub_eq_zero] using heq
          have hScrutNil : MutEvent.activeEvents a sRes.events = [] := by
            rw [Compiler.lowerExpr_pure_events h1]; simp
          have hArmsNil : MutEvent.activeEventsArms a armInfo = [] :=
            Compiler.lowerArms_pure_activeEvents h5 a
          obtain ⟨wScrut, sScrut, hMid, rMid, hdecS, hevalS, hHp1, hSp1, hSy1, hRepS⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync
              (by rw [hScrutNil]; exact EventsOracle.nil)
          obtain ⟨binds, body, wOut, sOut, hOut, rOut, hsel, hdecOut, hevalB, hHp2, hSp2, hSy2, hRepOut⟩ :=
            ihArms (by simp at hsz; omega) h5 hs5Sound hact hsumEq hdecS hRepS hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 (by rw [hArmsNil]; exact EventsOracle.nil)
          exact ⟨wOut, sOut, hOut, rOut, hdecOut, .matchValue hevalS hsel hevalB,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hRepOut⟩

private theorem lowerArgs_sound_step [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {n : Nat}
    (ihExpr : LowerExprSoundP program rom n)
    (ihArgs : LowerArgsSoundP program rom n) :
    LowerArgsSoundP program rom (n + 1) := by
  intro function isMutable locals enable curTs args vals nextTs evs before after hsz compiled
    a hsound hact sLocals wLocals hdecLoc heap ram wr wr' hrepLoc hsync hevents
  cases args with
  | nil =>
      simp only [Compiler.lowerArgs, Compiler.pure_ok, Prod.mk.injEq] at compiled
      rcases compiled with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      simp only [MutEvent.activeEvents_nil] at hevents
      cases hevents
      exact ⟨[], [], heap, ram, .nil, .nil, List.prefix_refl _, List.prefix_refl _, hsync, .nil⟩
  | cons arg rest =>
      simp only [Compiler.lowerArgs] at compiled
      obtain ⟨hRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨⟨tVals, tTs, tEvs⟩, s2, h2, fin⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hEq, rfl⟩ := Compiler.pure_ok.mp fin
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      have hs1Sound := hsound.of_mono (Compiler.lowerArgs_timing h2 hsound.constraints).mono
      rw [MutEvent.activeEvents_append] at hevents
      obtain ⟨wr1, hev1, hev2⟩ := hevents.split
      obtain ⟨wH, sH, h1', r1', hdec1, heval1, hHp1, hSp1, hSy1, hRep1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hev1
      obtain ⟨wT, sT, h2', r2', hdec2, heval2, hHp2, hSp2, hSy2, hRep2⟩ :=
        ihArgs (by simp at hsz; omega) h2 hsound hact hdecLoc
          (hrepLoc.mono hHp1 hSp1) hSy1 hev2
      exact ⟨wH :: wT, sH :: sT, h2', r2', .cons hdec1 hdec2, .cons heval1 heval2,
        hHp1.trans hHp2, hSp1.trans hSp2, hSy2, .cons (hRep1.mono hHp2 hSp2) hRep2⟩

private theorem lowerArms_sound_step [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {n : Nat}
    (ihExpr : LowerExprSoundP program rom n)
    (ihArms : LowerArmsSoundP program rom n) :
    LowerArmsSoundP program rom (n + 1) := by
  intro function isMutable locals scrutinee scrutTs result tJoinOpt remaining arms armInfo
    before after hsz compiled a hsound hrem hsum wScrut sScrut hdecScrut heap ram wr wr'
    hrepScrut sLocals wLocals hdecLoc hrepLoc hsync hevents
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  cases arms with
  | nil =>
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerArms] using compiled)
      simp at hsum
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      simp only [Compiler.lowerArms] at compiled
      obtain ⟨⟨test, patBinds⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨selVar, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨bRes, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
      have hp14 := (((Compiler.fresh_pure h2).trans (Compiler.boolean_pure h3)).trans
        (Compiler.constrain_pure h4))
      have hstep6 : ∃ s7, Compiler.PureStep s6 s7 ∧
          (if pat.irrefutable program.enums = true then
              pure [(.var selVar, bRes.events)]
           else do
              let restInfo ← Compiler.lowerArms program function isMutable locals scrutinee
                scrutTs result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
              pure ((.var selVar, bRes.events) :: restInfo) : Compiler.Build F _) s7 =
            .ok (armInfo, after) := by
        cases hopt : tJoinOpt with
        | none =>
            rw [hopt] at r6
            exact ⟨s6, .refl s6, by simpa [hopt] using r6⟩
        | some tJoin =>
            rw [hopt] at r6
            obtain ⟨_, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
            exact ⟨s7, Compiler.guarded_pure h7, by simpa [hopt] using r7⟩
      obtain ⟨s7, hp67, r7⟩ := hstep6
      have hp56 := Compiler.constrainValue_pure h6
      have runHead : ∀ (hs7Sound : Compiler.BuildState.SoundValid program rom a s7)
          (hrestNil : MutEvent.activeEventsArms a armInfo = MutEvent.activeEvents a bRes.events)
          (ht1 : test.denote a = 1),
          ∃ bindings body' wOut sOut heap' ram',
            selectArm sScrut ((pat, body) :: rest) = some (bindings, body') ∧
            (result.map (ArithExpr.denote a)).decode program.enums = some wOut ∧
            EvalExpr program (bindings ++ sLocals) body' (heap, ram) sOut (heap', ram') ∧
            heap <+: heap' ∧
            ramSchema wr <+: ramSchema wr' ∧
            RamSync (rom.decode program.enums) heap' ram' wr' ∧
            Represents (rom.decode program.enums) heap' (ramSchema wr') sOut wOut := by
        intro hs7Sound hrestNil ht1
        have hs6Sound := hs7Sound.of_mono hp67.toMono
        have hs5Sound := hs6Sound.of_mono hp56.toMono
        have hs4Sound := hs5Sound.of_mono
          (Compiler.lowerExpr_timing h5 hs5Sound.constraints).mono
        have hs1Sound := hs4Sound.of_mono hp14.toMono
        have hsel1 : a selVar = 1 := by
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
          have heq := hs4Sound.constraints
            (.sub (.var selVar) (.mul remaining test)) (by rw [← h4]; simp)
          change a selVar - remaining.denote a * test.denote a = 0 at heq
          simpa [hrem, ht1, sub_eq_zero] using heq
        have hpat := (Compiler.lowerPattern_sound hdecls htags h1 hs1Sound.constraints).2
          wScrut hdecScrut
        rw [ht1] at hpat
        rcases hpat with ⟨wBinds, hwMatch, _, hdecBinds⟩ | ⟨_, h01⟩
        · obtain ⟨sBinds, hsMatch, hrepBinds⟩ :=
            (hrepScrut.pattern_bindings (pat := pat)).1 wBinds hwMatch
          have hdecLoc' : Compiler.DecodesEnvironment program.enums
              (Compiler.localsEnvironment (patBinds ++ locals) a) (wBinds ++ wLocals) := by
            rw [Compiler.localsEnvironment_append]
            exact Compiler.forall₂_append hdecBinds hdecLoc
          have hrepLoc' : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr)
              (sBinds ++ sLocals) (wBinds ++ wLocals) :=
            Compiler.forall₂_append hrepBinds hrepLoc
          rw [hrestNil] at hevents
          obtain ⟨wOut, sOut, hOut, rOut, hdecOut, hevalB, hHp, hSp, hSy, hRepOut⟩ :=
            ihExpr (by simp at hsz; omega) h5 hs5Sound hsel1 hdecLoc' hrepLoc' hsync hevents
          have hvalEq := Compiler.constrainValue_sound h6 hs6Sound.constraints hsel1
          exact ⟨sBinds, body, wOut, sOut, hOut, rOut,
            by simp [selectArm, hsMatch], by rwa [hvalEq], hevalB, hHp, hSp, hSy, hRepOut⟩
        · exact (one_ne_zero h01).elim
      split at r7
      · rename_i hirref
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r7
        have hs6Sound := hsound.of_mono hp67.toMono
        have hs5Sound := hs6Sound.of_mono hp56.toMono
        have hs4Sound := hs5Sound.of_mono
          (Compiler.lowerExpr_timing h5 hs5Sound.constraints).mono
        have hs1Sound := hs4Sound.of_mono hp14.toMono
        have ht1 := Compiler.lowerPattern_irrefutable hdecls htags h1 hirref
          hs1Sound.constraints hdecScrut
        have hsel1 : a selVar = 1 := by
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
          have heq := hs4Sound.constraints
            (.sub (.var selVar) (.mul remaining test)) (by rw [← h4]; simp)
          change a selVar - remaining.denote a * test.denote a = 0 at heq
          simpa [hrem, ht1, sub_eq_zero] using heq
        exact runHead hsound (by
          simp [MutEvent.activeEventsArms, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote, hsel1]) ht1
      · obtain ⟨tailInfo, _, h8, fin⟩ := Compiler.bind_ok.mp r7
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hs7Sound := hsound.of_mono (Compiler.lowerArms_timing h8 hsound.constraints).1
        have hs6Sound := hs7Sound.of_mono hp67.toMono
        have hs5Sound := hs6Sound.of_mono hp56.toMono
        have hs4Sound := hs5Sound.of_mono
          (Compiler.lowerExpr_timing h5 hs5Sound.constraints).mono
        have hs1Sound := hs4Sound.of_mono hp14.toMono
        have hselEq : a selVar = test.denote a := by
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
          have heq := hs4Sound.constraints
            (.sub (.var selVar) (.mul remaining test)) (by rw [← h4]; simp)
          change a selVar - remaining.denote a * test.denote a = 0 at heq
          simpa [hrem, sub_eq_zero] using heq
        rcases (Compiler.lowerPattern_sound hdecls htags h1 hs1Sound.constraints).1 with ht0 | ht1
        · have hsel0 : a selVar = 0 := hselEq.trans ht0
          have hpat := (Compiler.lowerPattern_sound hdecls htags h1 hs1Sound.constraints).2
            wScrut hdecScrut
          rw [ht0] at hpat
          rcases hpat with ⟨_, _, h10, _⟩ | ⟨hwNone, _⟩
          · exact (zero_ne_one h10).elim
          · have hsNone := (hrepScrut.pattern_bindings (pat := pat)).2 hwNone
            have hrem' : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a = 1 := by
              simp [Scalar.Circuit.ArithExpr.denote, hrem, ht0]
            have hsum' : ((tailInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
              simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hsel0] using hsum
            have hevTail : EventsOracle program (rom.decode program.enums) a
                (MutEvent.activeEventsArms a tailInfo) wr wr' := by
              simpa [MutEvent.activeEventsArms, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hsel0] using hevents
            obtain ⟨binds, body', wOut, sOut, hOut, rOut, hsel, hdecOut, hevalB, hHp, hSp, hSy, hRepOut⟩ :=
              ihArms (by simp at hsz; omega) h8 hsound hrem' hsum' hdecScrut hrepScrut
                hdecLoc hrepLoc hsync hevTail
            exact ⟨binds, body', wOut, sOut, hOut, rOut,
              by simp [selectArm, hsNone, hsel], hdecOut, hevalB, hHp, hSp, hSy, hRepOut⟩
        · have hsel1 : a selVar = 1 := hselEq.trans ht1
          have hrem' : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a = 0 := by
            simp [Scalar.Circuit.ArithExpr.denote, ht1]
          have htailNil := Compiler.lowerArms_remaining_zero h8 hsound.constraints hrem'
          exact runHead hs7Sound (by
            simp [MutEvent.activeEventsArms, ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote, hsel1, htailNil]) ht1

private theorem lowerSound_aux [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid) :
    ∀ n : Nat, LowerExprSoundP program rom n ∧ LowerArgsSoundP program rom n ∧
      LowerArmsSoundP program rom n
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ expr _ _ _ hsz; cases expr <;> simp at hsz
      · intro _ _ _ _ _ args _ _ _ _ _ hsz; cases args <;> simp at hsz
      · intro _ _ _ _ _ _ _ _ arms _ _ _ hsz; cases arms <;> simp at hsz
  | n + 1 =>
      let ⟨ihE, ihA, ihM⟩ := lowerSound_aux hcheck htags hSmall hrom n
      ⟨lowerExpr_sound_step hcheck htags hSmall hrom ihE ihA ihM,
       lowerArgs_sound_step ihE ihA,
       lowerArms_sound_step hcheck htags ihE ihM⟩

/-- Theorem 5 (`lowerExpr_sound`): Single-row local soundness of `lowerExpr`.
Given an active expression lowering (`enable = 1`) whose constraints, ROM lookups,
48-bit `<RANGE16>` checks, pure sends, and chronological active mutable event oracle all hold,
the lowered expression produces a decoded wire value represented by a big-step `EvalExpr`
derivation ending in a synchronized `(heap', ram', wr')`. -/
theorem lowerExpr_sound [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after))
    {a : Var → F} (hsound : Compiler.BuildState.SoundValid program rom a after)
    (hact : enable.denote a = 1)
    {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F}
    (hdecLoc : Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals)
    {heap : MutHeap F} {ram : MutRam F} {wr wr' : List (F × MutValue F)}
    (hrepLoc : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals)
    (hsync : RamSync (rom.decode program.enums) heap ram wr)
    (hevents : EventsOracle program (rom.decode program.enums) a
      (MutEvent.activeEvents a res.events) wr wr') :
    ∃ wVal sVal heap' ram',
      (res.value.map (ArithExpr.denote a)).decode program.enums = some wVal ∧
      EvalExpr program sLocals expr (heap, ram) sVal (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sVal wVal :=
  (lowerSound_aux hcheck htags hSmall hrom (sizeOf expr)).1 le_rfl compiled hsound hact hdecLoc
    hrepLoc hsync hevents

theorem lowerArgs_sound [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Compiler.Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after))
    {a : Var → F} (hsound : Compiler.BuildState.SoundValid program rom a after)
    (hact : enable.denote a = 1)
    {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F}
    (hdecLoc : Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals)
    {heap : MutHeap F} {ram : MutRam F} {wr wr' : List (F × MutValue F)}
    (hrepLoc : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals)
    (hsync : RamSync (rom.decode program.enums) heap ram wr)
    (hevents : EventsOracle program (rom.decode program.enums) a
      (MutEvent.activeEvents a evs) wr wr') :
    ∃ wVals sVals heap' ram',
      Compiler.DecodesValues program.enums (vals.map (MutWireValue.map (ArithExpr.denote a))) wVals ∧
      EvalArgs program sLocals args (heap, ram) sVals (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      List.Forall₂ (Represents (rom.decode program.enums) heap' (ramSchema wr')) sVals wVals :=
  (lowerSound_aux hcheck htags hSmall hrom (sizeOf args)).2.1 le_rfl compiled hsound hact hdecLoc
    hrepLoc hsync hevents

theorem lowerArms_sound [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {scrutinee : Compiler.Symbolic F} {scrutTs : ArithExpr F} {result : Compiler.Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after))
    {a : Var → F} (hsound : Compiler.BuildState.SoundValid program rom a after)
    (hrem : remaining.denote a = 1)
    (hsum : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1)
    {wScrut : MutValue F} {sScrut : MutSourceValue F}
    (hdecScrut : (scrutinee.map (ArithExpr.denote a)).decode program.enums = some wScrut)
    {heap : MutHeap F} {ram : MutRam F} {wr wr' : List (F × MutValue F)}
    (hrepScrut : Represents (rom.decode program.enums) heap (ramSchema wr) sScrut wScrut)
    {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F}
    (hdecLoc : Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals)
    (hrepLoc : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals)
    (hsync : RamSync (rom.decode program.enums) heap ram wr)
    (hevents : EventsOracle program (rom.decode program.enums) a
      (MutEvent.activeEventsArms a armInfo) wr wr') :
    ∃ bindings body wOut sOut heap' ram',
      selectArm sScrut arms = some (bindings, body) ∧
      (result.map (ArithExpr.denote a)).decode program.enums = some wOut ∧
      EvalExpr program (bindings ++ sLocals) body (heap, ram) sOut (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sOut wOut :=
  (lowerSound_aux hcheck htags hSmall hrom (sizeOf arms)).2.2 le_rfl compiled hsound hrem hsum
    hdecScrut hrepScrut hdecLoc hrepLoc hsync hevents

private theorem findDuplicate_none_nodup {names seen : List String}
    (h : findDuplicate names seen = none) :
    names.Nodup ∧ ∀ x ∈ names, x ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons n ns ih =>
      simp only [findDuplicate] at h
      split at h
      · cases h
      · rename_i hnot
        obtain ⟨hnd, hall⟩ := ih h
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => hall n hmem (by simp), hnd⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnot
        · exact fun hmem => hall x hx (List.mem_cons_of_mem _ hmem)

private theorem typecheck_findFunction_of_mem [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) {func : MutFunction F} (hmem : func ∈ program.functions) :
    program.findFunction? func.name = some func := by
  unfold typecheck at hcheck
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hcheck
  cases hd : findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] with
  | some _ => simp [hd, bind, Except.bind] at rest
  | none =>
      have hnd := (List.nodup_append.mp (findDuplicate_none_nodup hd).1).1
      unfold MutProgram.findFunction?
      generalize program.functions = fns at hnd hmem
      induction fns with
      | nil => cases hmem
      | cons f fs ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp
          · have hne : f.name ≠ func.name := by
              intro heq; apply hnd.1; rw [heq]
              exact List.mem_map.mpr ⟨func, hmem, rfl⟩
            simp [beq_false_of_ne hne, ih hnd.2 hmem]

private theorem prepareCall_of_function [DecidableEq F] {program : MutProgram F}
    {func : MutFunction F} (hfind : program.findFunction? func.name = some func)
    {args : List (MutSourceValue F)}
    (htys : func.params.map Prod.snd = args.map MutValue.type)
    (hwf : ∀ a ∈ args, a.wellFormed program.enums = true) :
    prepareCall program func.name args = .ok ((func.params.map Prod.fst).zip args, func.body) := by
  have hlen : func.params.length = args.length := by
    simpa using congrArg List.length htys
  have hloop : ∀ {ps : List (String × MutTy)} {as : List (MutSourceValue F)},
      ps.map Prod.snd = as.map MutValue.type →
      (∀ a ∈ as, a.wellFormed program.enums = true) →
      (forIn (ps.zip as) PUnit.unit fun x _ =>
          if x.1.2 ≠ x.2.type then do
            throw (MutEvalError.argumentTypeMismatch func.name x.1.2 x.2.type)
            if (!MutValue.wellFormed program.enums x.2) = true then do
                throw (MutEvalError.malformedValue x.2.type)
                pure (ForInStep.yield PUnit.unit)
              else pure (ForInStep.yield PUnit.unit)
          else
            if (!MutValue.wellFormed program.enums x.2) = true then do
              throw (MutEvalError.malformedValue x.2.type)
              pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit) : Except MutEvalError PUnit) = .ok PUnit.unit := by
    intro ps as hts hwf'
    induction ps generalizing as with
    | nil => cases as <;> rfl
    | cons p ps ih =>
        cases as with
        | nil => simp at hts
        | cons a as =>
            simp only [List.map_cons, List.cons.injEq] at hts
            rw [List.zip_cons_cons, List.forIn_cons]
            have hwa := hwf' a (by simp)
            have hrest := ih hts.2 (fun x hx => hwf' x (by simp [hx]))
            simpa [hts.1, hwa, bind, Except.bind, pure, Except.pure] using hrest
  unfold prepareCall
  simp only [hfind, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact congrArg
    (fun m : Except MutEvalError PUnit =>
      m >>= fun _ => pure ((func.params.map Prod.fst).zip args, func.body))
    (hloop htys hwf)

/-- Single-row chip soundness (`lowerFunction_sound`): an active valid row of a compiled chip
whose pure sends satisfy `PureSendSound` and whose chronological active events satisfy
`EventsOracle` implies big-step `EvalFn` producing the exact decoded chip output and
synchronized final `(heap', ram', wr')`. -/
theorem lowerFunction_sound [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {func : MutFunction F} (hmem : func ∈ program.functions)
    {chip : MutChip F} (hlow : Compiler.lowerFunction program func = .ok chip)
    {rom : MutWireROM F} (hrom : rom.Valid)
    {row : Row F} (hvalid : chip.ValidRow rom row)
    (hpure : ∀ s ∈ chip.sends, PureSendSound program (rom.decode program.enums) row.assignment s)
    {wr wr' : List (F × MutValue F)}
    (hevents : EventsOracle program (rom.decode program.enums) row.assignment
      (MutEvent.activeEvents row.assignment chip.events) wr wr')
    {heap : MutHeap F} {ram : MutRam F}
    (hsync : RamSync (rom.decode program.enums) heap ram wr)
    {wArgs : List (MutValue F)} {sArgs : List (MutSourceValue F)}
    (hdecArgs : Compiler.DecodesValues program.enums
      (chip.inputs.map (MutWireValue.map row.assignment)) wArgs)
    (hrepArgs : List.Forall₂ (Represents (rom.decode program.enums) heap (ramSchema wr)) sArgs wArgs) :
    ∃ wRes sRes heap' ram',
      (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums = some wRes ∧
      EvalFn program func.name sArgs (heap, ram) sRes (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      RamSync (rom.decode program.enums) heap' ram' wr' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sRes wRes := by
  have hfind := typecheck_findFunction_of_mem hcheck hmem
  have hArgsPrep : ∀ {inputs : List (MutWireValue Var)},
      inputs.map MutWireValue.type = func.params.map Prod.snd →
      Compiler.DecodesValues program.enums (inputs.map (MutWireValue.map row.assignment)) wArgs →
      prepareCall program func.name sArgs = .ok ((func.params.map Prod.fst).zip sArgs, func.body) ∧
      Compiler.DecodesEnvironment program.enums
        (Compiler.localsEnvironment
          ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var)))
          row.assignment)
        ((func.params.map Prod.fst).zip wArgs) := by
    intro inputs hinTys hdecIn
    have hwtEq : wArgs.map MutValue.type = inputs.map MutWireValue.type := by
      have go : ∀ {ws : List (MutWireValue F)} {vs : List (MutValue F)},
          Compiler.DecodesValues program.enums ws vs →
          vs.map MutValue.type = ws.map MutWireValue.type := by
        intro ws vs h
        induction h with
        | nil => rfl
        | cons hd _ ih => simp [(MutWireValue.decode_spec hd).1, ih]
      simpa [List.map_map, Function.comp_def] using go hdecIn
    have hstEq : sArgs.map MutValue.type = wArgs.map MutValue.type := by
      clear hdecIn hwtEq hinTys hdecArgs
      induction hrepArgs with
      | nil => rfl
      | cons hd _ ih => simp [hd.type_eq, ih]
    have hwfArgs : ∀ s ∈ sArgs, s.wellFormed program.enums = true := by
      have hwWf : ∀ w ∈ wArgs, w.wellFormed program.enums = true := by
        have go : ∀ {ws : List (MutWireValue F)} {vs : List (MutValue F)},
            Compiler.DecodesValues program.enums ws vs →
            ∀ v ∈ vs, v.wellFormed program.enums = true := by
          intro ws vs h
          induction h with
          | nil => simp
          | cons hd _ ih =>
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv
              · exact (MutWireValue.decode_spec hd).2.1
              · exact ih v hv
        exact go hdecIn
      have go2 : ∀ {xs : List (MutSourceValue F)} {ys : List (MutValue F)},
          List.Forall₂ (Represents (rom.decode program.enums) heap (ramSchema wr)) xs ys →
          (∀ y ∈ ys, y.wellFormed program.enums = true) →
          ∀ x ∈ xs, x.wellFormed program.enums = true := by
        intro xs ys hr hall
        induction hr with
        | nil => intro _ hx; cases hx
        | cons hd _ ih =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hd.wellFormed (hall _ (by simp))
            · exact ih (fun y hy => hall y (by simp [hy])) x hx
      exact go2 hrepArgs hwWf
    have hprep := prepareCall_of_function hfind (hinTys.symm.trans (hwtEq.symm.trans hstEq.symm)) hwfArgs
    have hlocEq : Compiler.localsEnvironment
        ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var)))
        row.assignment =
        (func.params.map Prod.fst).zip (inputs.map (MutWireValue.map row.assignment)) := by
      clear hinTys hdecIn hwtEq
      unfold Compiler.localsEnvironment
      generalize func.params.map Prod.fst = names
      induction names generalizing inputs with
      | nil => simp
      | cons n ns ih =>
          cases inputs with
          | nil => simp
          | cons w ws =>
              simp [Compiler.MutWireValue.map_map, Function.comp_def,
                ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ih]
    exact ⟨hprep, hlocEq ▸ Compiler.DecodesEnvironment.zip hdecIn⟩
  cases hmut : func.isMutable with
  | true =>
      obtain ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
        h1, h2, h3, h4, h5, h6, h7, rfl⟩ := Compiler.lowerFunction_stages_mut hmut hlow
      obtain ⟨hprep, hdecLoc⟩ := hArgsPrep (Compiler.freshValues_spec h1).2.2.1 hdecArgs
      have hs7Sound : Compiler.BuildState.SoundValid program rom row.assignment s₇ :=
        ⟨hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.2, hpure⟩
      have hs6Sound := hs7Sound.of_mono (Compiler.constrainValue_pure h7).toMono
      obtain ⟨wRes, sRes, h', r', hdecRes, heval, hHp, hSp, hSy, hRep⟩ :=
        lowerExpr_sound hcheck htags hSmall hrom h6 hs6Sound rfl hdecLoc (RepresentsEnv.zip hrepArgs)
          hsync hevents
      have houtEq := Compiler.constrainValue_sound h7 hs7Sound.constraints rfl
      exact ⟨wRes, sRes, h', r', by rwa [houtEq], .intro hprep heval, hHp, hSp, hSy, hRep⟩
  | false =>
      obtain ⟨inputs, output, s₁, s₂, s₃, s₄, lowered, s₅, s₆,
        h1, h2, h3, h4, h5, h6, rfl⟩ := Compiler.lowerFunction_stages_pure hmut hlow
      obtain ⟨hprep, hdecLoc⟩ := hArgsPrep (Compiler.freshValues_spec h1).2.2.1 hdecArgs
      have hs6Sound : Compiler.BuildState.SoundValid program rom row.assignment s₆ :=
        ⟨hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.2, hpure⟩
      have hs5Sound := hs6Sound.of_mono (Compiler.constrainValue_pure h6).toMono
      obtain ⟨wRes, sRes, h', r', hdecRes, heval, hHp, hSp, hSy, hRep⟩ :=
        lowerExpr_sound hcheck htags hSmall hrom h5 hs5Sound rfl hdecLoc (RepresentsEnv.zip hrepArgs)
          hsync hevents
      have houtEq := Compiler.constrainValue_sound h6 hs6Sound.constraints rfl
      exact ⟨wRes, sRes, h', r', by rwa [houtEq], .intro hprep heval, hHp, hSp, hSy, hRep⟩

/-- Specialization of `lowerFunction_sound` for pure chips (`isMutable = false`),
discharging `EventsOracle` automatically and proving `ram' = ram`. -/
theorem lowerFunction_sound_pure [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {func : MutFunction F} (hmem : func ∈ program.functions) (hpureFn : func.isMutable = false)
    {chip : MutChip F} (hlow : Compiler.lowerFunction program func = .ok chip)
    {rom : MutWireROM F} (hrom : rom.Valid)
    {row : Row F} (hvalid : chip.ValidRow rom row)
    (hpure : ∀ s ∈ chip.sends, PureSendSound program (rom.decode program.enums) row.assignment s)
    {wr : List (F × MutValue F)} {heap : MutHeap F} {ram : MutRam F}
    (hsync : RamSync (rom.decode program.enums) heap ram wr)
    {wArgs : List (MutValue F)} {sArgs : List (MutSourceValue F)}
    (hdecArgs : Compiler.DecodesValues program.enums
      (chip.inputs.map (MutWireValue.map row.assignment)) wArgs)
    (hrepArgs : List.Forall₂ (Represents (rom.decode program.enums) heap (ramSchema wr)) sArgs wArgs) :
    ∃ wRes sRes heap',
      (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums = some wRes ∧
      EvalFn program func.name sArgs (heap, ram) sRes (heap', ram) ∧
      heap <+: heap' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr) sRes wRes := by
  have hevNil : chip.events = [] := by
    obtain ⟨_, _, _, _, _, _, lowered, _, _, _, _, _, _, h5, _, rfl⟩ :=
      Compiler.lowerFunction_stages_pure hpureFn hlow
    exact Compiler.lowerExpr_pure_events h5
  have hevOracle : EventsOracle program (rom.decode program.enums) row.assignment
      (MutEvent.activeEvents row.assignment chip.events) wr wr := by
    rw [hevNil, MutEvent.activeEvents_nil]; exact EventsOracle.nil
  obtain ⟨wRes, sRes, h', r', hdecRes, hevalFn, hHp, _, _, hRep⟩ :=
    lowerFunction_sound hcheck htags hSmall hmem hlow hrom hvalid hpure hevOracle hsync hdecArgs hrepArgs
  have hfind := typecheck_findFunction_of_mem hcheck hmem
  have hramEq : r' = ram := pure_preserves_ram hcheck hfind hpureFn hevalFn
  subst hramEq
  exact ⟨wRes, sRes, h', hdecRes, hevalFn, hHp, hRep⟩

/-! ## 6. Witness Construction Infrastructure & Inactive Expression Witnessing -/

namespace Compiler

/-- Field values of exact enum tag tests in declaration order. -/
def mutTagTests [Zero F] [One F] [NatCast F] [DecidableEq F] : Nat → F → Nat → List F
  | 0, _, _ => []
  | count + 1, tag, start => (if tag = (start : F) then 1 else 0) :: mutTagTests count tag (start + 1)

mutual
  /-- Admissibility conditions enforced by the enum validation gadget for `MutLayout`. -/
  def MutAdmissible [Field F] [DecidableEq F] : MutLayout → List F → Prop
    | .field, [_] | .ptr _, [_] | .mutPtr _, [_] | .mutSlice _, [_, _] => True
    | .tuple layouts, words => MutAdmissibleList layouts words
    | .enum _ constructors, words =>
        match MutLayout.enumParts constructors.length ((0 : Nat) : F) words with
        | none => False
        | some (tag, payload) =>
            payload.length = MutLayout.payloadWidth constructors ∧
            (mutTagTests constructors.length tag 0).sum = 1 ∧
            MutAdmissibleConstructors constructors tag payload 0
    | _, _ => False
  termination_by layout _ => sizeOf layout

  def MutAdmissibleList [Field F] [DecidableEq F] : List MutLayout → List F → Prop
    | [], [] => True
    | layout :: layouts, words =>
        MutAdmissible layout (words.take layout.width) ∧
        MutAdmissibleList layouts (words.drop layout.width)
    | [], _ :: _ => False
  termination_by layouts _ => sizeOf layouts

  def MutAdmissibleConstructors [Field F] [DecidableEq F] :
      List (String × MutLayout) → F → List F → Nat → Prop
    | [], _, _, _ => True
    | (_, layout) :: constructors, tag, payload, start =>
        (tag = (start : F) → MutAdmissible layout (payload.take layout.width) ∧
          ∀ word ∈ payload.drop layout.width, word = 0) ∧
        MutAdmissibleConstructors constructors tag payload (start + 1)
  termination_by constructors _ _ _ => sizeOf constructors
end

private theorem absent_mutTagTests [Field F] [DecidableEq F] {tag : F} {count start : Nat}
    (absent : ∀ i, start ≤ i → i < start + count → tag ≠ (i : F)) :
    mutTagTests count tag start = List.replicate count 0 := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      have diff := absent start le_rfl (by omega)
      simp only [mutTagTests, diff, ↓reduceIte, List.replicate_succ]
      rw [ih (fun i lo hi => absent i (by omega) (by omega))]

private theorem absent_mutConstructors [Field F] [DecidableEq F]
    {constructors : List (String × MutLayout)} {tag : F} {payload : List F} {start : Nat}
    (absent : ∀ i, start ≤ i → i < start + constructors.length → tag ≠ (i : F)) :
    MutAdmissibleConstructors constructors tag payload start := by
  induction constructors generalizing start with
  | nil => simp [MutAdmissibleConstructors]
  | cons pair rest ih =>
      rcases pair with ⟨name, layout⟩
      simp only [MutAdmissibleConstructors]
      exact ⟨fun same => (absent start le_rfl (by simp) same).elim,
        ih (fun i lo hi => absent i (by omega) (by simp only [List.length_cons]; omega))⟩

private theorem mutTagsDistinct_tail [NatCast F] {start count : Nat}
    (h : MutTagsDistinct F start (count + 1)) : MutTagsDistinct F (start + 1) count := by
  intro i j hi1 hi2 hj1 hj2 heq
  exact h i j (by omega) (by omega) (by omega) (by omega) heq

mutual
  theorem mutLayout_decode_admissible [Field F] [DecidableEq F] {layout : MutLayout}
      (safe : layout.TagSafe F) {words : List F} {value : MutValue F}
      (decoded : layout.decode words = some value) : MutAdmissible layout words := by
    cases layout with
    | field => cases words with
      | nil => simp [MutLayout.decode] at decoded
      | cons word rest => cases rest with
        | nil => simp [MutAdmissible]
        | cons => simp [MutLayout.decode] at decoded
    | ptr target => cases words with
      | nil => simp [MutLayout.decode] at decoded
      | cons word rest => cases rest with
        | nil => simp [MutAdmissible]
        | cons => simp [MutLayout.decode] at decoded
    | mutPtr target => cases words with
      | nil => simp [MutLayout.decode] at decoded
      | cons word rest => cases rest with
        | nil => simp [MutAdmissible]
        | cons => simp [MutLayout.decode] at decoded
    | mutSlice target => cases words with
      | nil => simp [MutLayout.decode] at decoded
      | cons w1 rest => cases rest with
        | nil => simp [MutLayout.decode] at decoded
        | cons w2 rest => cases rest with
          | nil => simp [MutAdmissible]
          | cons => simp [MutLayout.decode] at decoded
    | tuple layouts =>
        simp only [MutLayout.decode] at decoded
        obtain ⟨values, inner, _⟩ := Option.bind_eq_some_iff.mp decoded
        simp only [MutAdmissible]
        exact mutLayout_decodeList_admissible (by simpa only [MutLayout.TagSafe] using safe) inner
    | «enum» name constructors =>
        simp only [MutLayout.decode] at decoded
        obtain ⟨⟨tag, payload⟩, parts, decoded⟩ := Option.bind_eq_some_iff.mp decoded
        split at decoded
        · rename_i width
          obtain ⟨pair, inner, _⟩ := Option.bind_eq_some_iff.mp decoded
          simp only [MutLayout.TagSafe] at safe
          simp only [MutAdmissible, parts]
          exact ⟨width, mutLayout_decodeConstructor_admissible safe.1 safe.2 inner⟩
        · cases decoded
  termination_by sizeOf layout

  theorem mutLayout_decodeList_admissible [Field F] [DecidableEq F] {layouts : List MutLayout}
      (safe : ∀ layout ∈ layouts, layout.TagSafe F) {words : List F} {values : List (MutValue F)}
      (decoded : MutLayout.decodeList layouts words = some values) :
      MutAdmissibleList layouts words := by
    cases layouts with
    | nil => cases words <;> simp_all [MutLayout.decodeList, MutAdmissibleList]
    | cons layout layouts =>
        simp only [MutLayout.decodeList] at decoded
        obtain ⟨value, headRun, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨values, tailRun, _⟩ := Option.bind_eq_some_iff.mp rest
        simp only [MutAdmissibleList]
        exact ⟨mutLayout_decode_admissible (safe _ (by simp)) headRun,
          mutLayout_decodeList_admissible (fun l h => safe l (by simp [h])) tailRun⟩
  termination_by sizeOf layouts

  theorem mutLayout_decodeConstructor_admissible [Field F] [DecidableEq F]
      {constructors : List (String × MutLayout)} {tag : F} {payload : List F} {start : Nat}
      (tags : MutTagsDistinct F start constructors.length)
      (safe : ∀ pair ∈ constructors, pair.2.TagSafe F) {value : String × List (MutValue F)}
      (decoded : MutLayout.decodeConstructor constructors tag payload start = some value) :
      (mutTagTests constructors.length tag start).sum = 1 ∧
        MutAdmissibleConstructors constructors tag payload start := by
    cases constructors with
    | nil => simp [MutLayout.decodeConstructor] at decoded
    | cons pair rest =>
        rcases hpair : pair with ⟨name, layout⟩
        rw [hpair] at decoded tags safe
        simp only [MutLayout.decodeConstructor] at decoded
        split at decoded
        · rename_i selected
          obtain ⟨result, payloadRun, finished⟩ := Option.bind_eq_some_iff.mp decoded
          cases result with
          | field | ptr | mutPtr | mutSlice | construct => cases finished
          | tuple args =>
              dsimp only at finished
              split at finished
              · rename_i zeroPadding
                have absent : ∀ i, start + 1 ≤ i → i < start + 1 + rest.length → tag ≠ (i : F) := by
                  intro i lo hi same
                  have equal := tags start i (by omega) (by simp) (by omega)
                    (by simp only [List.length_cons]; omega) (selected.symm.trans same)
                  omega
                simp only [MutAdmissibleConstructors]
                refine ⟨?_, ?_⟩
                · simp only [List.length_cons, mutTagTests, selected, ↓reduceIte]
                  have tailZero := absent_mutTagTests absent
                  rw [selected] at tailZero
                  simp [tailZero]
                · exact ⟨fun _ => ⟨mutLayout_decode_admissible (safe (name, layout) (by simp))
                    payloadRun, by simpa using zeroPadding⟩, absent_mutConstructors absent⟩
              · cases finished
        · rename_i notSelected
          obtain ⟨sum, acceptable⟩ := mutLayout_decodeConstructor_admissible
            (mutTagsDistinct_tail tags) (fun p h => safe p (by simp [h])) decoded
          simp only [MutAdmissibleConstructors]
          exact ⟨by simpa [mutTagTests, notSelected] using sum,
            ⟨fun h => (notSelected h).elim, acceptable⟩⟩
  termination_by sizeOf constructors
  decreasing_by
    all_goals simp_all only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
    all_goals omega
end

private def mutPayloadFormed (decls : MutDeclarations) (fields : List MutTy)
    (args : List (MutValue F)) : Bool :=
  decide (args.map MutValue.type = fields) && (args.map (MutValue.wellFormed decls)).all id

theorem mutLayout_encode_isSome [NatCast F] [Zero F] {decls : MutDeclarations}
    {layout : MutLayout} {ty : MutTy} (described : layout.Describes decls ty) :
    ∀ value : MutValue F, (layout.encode value).isSome = value.hasType decls ty := by
  refine MutLayout.Describes.rec
    (motive_1 := fun layout ty _ => ∀ value : MutValue F,
      (layout.encode value).isSome = value.hasType decls ty)
    (motive_2 := fun layouts types _ => ∀ values : List (MutValue F),
      (MutLayout.encodeList layouts values).isSome = mutPayloadFormed decls types values)
    (motive_3 := fun layouts ctors _ => ∀ name (args : List (MutValue F)) start,
      (MutLayout.encodeConstructor layouts name args start).isSome =
        match ctors.find? (·.name == name) with
        | none => false
        | some ctor => mutPayloadFormed decls ctor.fields args)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ described
  · intro value
    cases value <;> simp [MutLayout.encode, MutValue.hasType, MutValue.type]
  · intro target value
    cases value <;> simp [MutLayout.encode, MutValue.hasType, MutValue.type]
    split <;> simp_all [eq_comm]
  · intro target value
    cases value <;> simp [MutLayout.encode, MutValue.hasType, MutValue.type]
    split <;> simp_all [eq_comm]
  · intro target value
    cases value <;> simp [MutLayout.encode, MutValue.hasType, MutValue.type]
    split <;> simp_all [eq_comm]
  · intro layouts types _ ih value
    cases value <;> simp [MutLayout.encode, MutValue.hasType, MutValue.type]
    rename_i values
    simpa [MutValue.wellFormed, mutPayloadFormed] using ih values
  · intro name definition constructors found _ ih value
    cases value with
    | field | ptr | mutPtr | mutSlice | tuple => simp [MutLayout.encode, MutValue.hasType, MutValue.type]
    | construct actual ctor args =>
        by_cases same : name = actual
        · subst actual
          have inner := ih ctor args 0
          cases result : MutLayout.encodeConstructor constructors ctor args 0 with
          | none =>
              cases lookup : definition.constructors.find? (·.name == ctor) with
              | none =>
                  simp [MutLayout.encode, result, MutValue.hasType, MutValue.type,
                    MutValue.wellFormed, MutDeclarations.findConstructor?, found, lookup]
              | some _ =>
                  simp [MutLayout.encode, result, MutValue.hasType, MutValue.type,
                    MutValue.wellFormed, MutDeclarations.findConstructor?, found,
                    mutPayloadFormed, lookup] at inner ⊢
                  exact inner
          | some pair =>
              cases lookup : definition.constructors.find? (·.name == ctor) with
              | none => simp [result, lookup] at inner
              | some _ =>
                  simp [MutLayout.encode, result, MutValue.hasType, MutValue.type,
                    MutValue.wellFormed, MutDeclarations.findConstructor?, found,
                    mutPayloadFormed, lookup] at inner ⊢
                  exact inner
        · simp [MutLayout.encode, same, MutValue.hasType, MutValue.type, Ne.symm same]
  · intro values
    cases values <;> simp [MutLayout.encodeList, mutPayloadFormed]
  · intro layout type layouts types _ _ headIH tailIH values
    cases values with
    | nil => simp [MutLayout.encodeList, mutPayloadFormed]
    | cons value values =>
        have h := headIH value
        have t := tailIH values
        cases headRun : layout.encode value <;> cases tailRun : MutLayout.encodeList layouts values <;>
          simp_all [MutLayout.encodeList, mutPayloadFormed, MutValue.hasType, Bool.and_assoc]
  · intro name args start; simp [MutLayout.encodeConstructor]
  · intro name layout layouts ctors ctor same _ _ headIH tailIH requested args start
    subst name
    by_cases selected : ctor.name = requested
    · have inner := headIH (.tuple args)
      cases run : layout.encode (.tuple args) <;>
        simp_all [MutLayout.encodeConstructor, MutValue.hasType,
          MutValue.type, MutValue.wellFormed, mutPayloadFormed]
    · simpa [MutLayout.encodeConstructor, List.find?_cons, selected] using
        tailIH requested args (start + 1)

theorem mutLayout_encode_total [NatCast F] [Zero F] {decls : MutDeclarations}
    {layout : MutLayout} {ty : MutTy} (described : layout.Describes decls ty)
    {value : MutValue F} (type : value.type = ty) (formed : value.wellFormed decls = true) :
    ∃ words, layout.encode value = some words := by
  have hsome := mutLayout_encode_isSome (F := F) described value
  rw [MutValue.hasType, type] at hsome
  simp only [decide_true, formed, Bool.and_self] at hsome
  exact Option.isSome_iff_exists.mp hsome

theorem layout_tagSafe [NatCast F] [DecidableEq F] {decls : MutDeclarations}
    (tags : decls.tagsValid F = true) {ty : MutTy} {layout : MutLayout}
    (expanded : decls.layout ty = .ok layout) : layout.TagSafe F := by
  apply (MutDeclarations.layout_describes expanded).tagSafe
  intro decl member
  exact mutTagsDistinct_zero ((MutDeclarations.tagsValid_spec decls).mp tags decl member)

theorem enumParts_all {P : α → Prop} {count : Nat} {zero tag : α} {words payload : List α}
    (parts : MutLayout.enumParts count zero words = some (tag, payload))
    (hzero : P zero) (hall : ∀ w ∈ words, P w) :
    P tag ∧ ∀ w ∈ payload, P w := by
  unfold MutLayout.enumParts at parts
  split at parts
  · simp only [Option.some.injEq, Prod.mk.injEq] at parts
    rcases parts with ⟨rfl, rfl⟩
    exact ⟨hzero, hall⟩
  · cases words with
    | nil => cases parts
    | cons w ws =>
        simp only [Option.some.injEq, Prod.mk.injEq] at parts
        rcases parts with ⟨rfl, rfl⟩
        exact ⟨hall w (by simp), fun x hx => hall x (by simp [hx])⟩

theorem enumWords_all {P : α → Prop} (count : Nat) (tag : α) (payload : List α)
    (htag : P tag) (hpay : ∀ w ∈ payload, P w) :
    ∀ w ∈ MutLayout.enumWords count tag payload, P w := by
  unfold MutLayout.enumWords
  split
  · exact hpay
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact htag
    · exact hpay w hw

/-! ### Variable Bounds, `BuildState.WellFormed`, `BuildState.Valid`, and `Extension` -/

/-- All leaves of a symbolic wire value refer only to variables `< bound`. -/
def Bounded (bound : Nat) (value : Symbolic F) : Prop :=
  ∀ p ∈ value.words, p.inBounds bound = true

@[simp] theorem bounded_field {bound : Nat} {p : ArithExpr F} :
    Bounded bound (.field p) ↔ p.inBounds bound = true := by
  simp [Bounded, MutWireValue.field]

@[simp] theorem bounded_ptr {bound : Nat} {target : MutTy} {addr : ArithExpr F} :
    Bounded bound (.ptr target addr) ↔ addr.inBounds bound = true := by
  simp [Bounded, MutWireValue.ptr]

@[simp] theorem bounded_mutPtr {bound : Nat} {target : MutTy} {addr : ArithExpr F} :
    Bounded bound (.mutPtr target addr) ↔ addr.inBounds bound = true := by
  simp [Bounded, MutWireValue.mutPtr]

@[simp] theorem bounded_mutSlice {bound : Nat} {target : MutTy} {base len : ArithExpr F} :
    Bounded bound (.mutSlice target base len) ↔
      base.inBounds bound = true ∧ len.inBounds bound = true := by
  simp [Bounded, MutWireValue.mutSlice]

@[simp] theorem bounded_tuple {bound : Nat} {values : List (Symbolic F)} :
    Bounded bound (.tuple values) ↔ ∀ value ∈ values, Bounded bound value := by
  simp only [Bounded, MutWireValue.tuple, List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h v hv p hp; exact h p v hv hp
  · intro h p v hv hp; exact h v hv p hp

theorem Bounded.mono {before after : Nat} (h : before ≤ after)
    {value : Symbolic F} (hb : Bounded before value) : Bounded after value :=
  fun p hp => Scalar.Circuit.ArithExpr.inBounds_mono h (hb p hp)

def LocalsBounded (bound : Nat) (locals : Locals F) : Prop :=
  ∀ binding ∈ locals, Bounded bound binding.2

theorem LocalsBounded.mono {before after : Nat} (h : before ≤ after)
    {locals : Locals F} (hb : LocalsBounded before locals) : LocalsBounded after locals :=
  fun b hb' => (hb b hb').mono h

@[simp] theorem localsBounded_append {bound : Nat} {left right : Locals F} :
    LocalsBounded bound (left ++ right) ↔ LocalsBounded bound left ∧ LocalsBounded bound right := by
  simp [LocalsBounded, or_imp, forall_and]

theorem splitValues_bounded {decls : MutDeclarations} {types : List MutTy} {words : List (ArithExpr F)}
    {wires : List (Symbolic F)} {before after : BuildState F}
    (compiled : splitValues decls types words before = .ok (wires, after))
    {bound : Nat} (hb : ∀ w ∈ words, w.inBounds bound = true) :
    ∀ wire ∈ wires, Bounded bound wire := by
  have hflat := (splitValues_spec compiled).2.2.1
  intro wire hwire p hp
  exact hb p (by rw [← hflat]; exact List.mem_flatMap.mpr ⟨wire, hwire, hp⟩)

/-- Every variable reference in `state` is strictly below `state.nextVar`. -/
structure BuildState.WellFormed (state : BuildState F) : Prop where
  constraints : ∀ p ∈ state.constraints.toList, p.inBounds state.nextVar = true
  sends : ∀ s ∈ state.sends.toList, s.inBounds state.nextVar = true
  memory : ∀ m ∈ state.memory.toList, m.inBounds state.nextVar = true
  ramOps : ∀ op ∈ state.ramOps.toList, op.inBounds state.nextVar = true
  tsChecks : ∀ chk ∈ state.tsChecks.toList, chk.inBounds state.nextVar = true
  rangeChecks : ∀ rc ∈ state.rangeChecks.toList, rc.inBounds state.nextVar = true
  sliceInits : ∀ op ∈ state.sliceInits.toList, op.inBounds state.nextVar = true

theorem BuildState.WellFormed.empty : ({} : BuildState F).WellFormed :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem BuildState.WellFormed.grow {state : BuildState F} (hwf : state.WellFormed)
    {bound : Nat} (h : state.nextVar ≤ bound) :
    { state with nextVar := bound }.WellFormed :=
  ⟨fun p hp => Scalar.Circuit.ArithExpr.inBounds_mono h (hwf.constraints p hp),
   fun s hs => MutSend.inBounds_mono h (hwf.sends s hs),
   fun m hm => MutMemoryLookup.inBounds_mono h (hwf.memory m hm),
   fun op hop => RamOp.inBounds_mono h (hwf.ramOps op hop),
   fun chk hchk => TsRangeCheck.inBounds_mono h (hwf.tsChecks chk hchk),
   fun rc hrc => Range48Check.inBounds_mono h (hwf.rangeChecks rc hrc),
   fun op hop => SliceInitOp.inBounds_mono h (hwf.sliceInits op hop)⟩

theorem BuildState.WellFormed.constrain {state : BuildState F} (hwf : state.WellFormed)
    {p : ArithExpr F} (hb : p.inBounds state.nextVar = true) :
    { state with constraints := state.constraints.push p }.WellFormed := by
  refine ⟨?_, hwf.sends, hwf.memory, hwf.ramOps, hwf.tsChecks, hwf.rangeChecks, hwf.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.constraints q hq
  · exact hb

theorem BuildState.WellFormed.requireCell {state : BuildState F} (hwf : state.WellFormed)
    {m : MutMemoryLookup F} (hb : m.inBounds state.nextVar = true) :
    { state with memory := state.memory.push m }.WellFormed := by
  refine ⟨hwf.constraints, hwf.sends, ?_, hwf.ramOps, hwf.tsChecks, hwf.rangeChecks, hwf.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.memory q hq
  · exact hb

theorem BuildState.WellFormed.emitRamOp {state : BuildState F} (hwf : state.WellFormed)
    {op : RamOp F} (hb : op.inBounds state.nextVar = true) :
    { state with ramOps := state.ramOps.push op }.WellFormed := by
  refine ⟨hwf.constraints, hwf.sends, hwf.memory, ?_, hwf.tsChecks, hwf.rangeChecks, hwf.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.ramOps q hq
  · exact hb

theorem BuildState.WellFormed.emitTsCheck {state : BuildState F} (hwf : state.WellFormed)
    {chk : TsRangeCheck F} (hb : chk.inBounds state.nextVar = true) :
    { state with tsChecks := state.tsChecks.push chk }.WellFormed := by
  refine ⟨hwf.constraints, hwf.sends, hwf.memory, hwf.ramOps, ?_, hwf.rangeChecks, hwf.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.tsChecks q hq
  · exact hb

theorem BuildState.WellFormed.emitRangeCheck {state : BuildState F} (hwf : state.WellFormed)
    {rc : Range48Check F} (hb : rc.inBounds state.nextVar = true) :
    { state with rangeChecks := state.rangeChecks.push rc }.WellFormed := by
  refine ⟨hwf.constraints, hwf.sends, hwf.memory, hwf.ramOps, hwf.tsChecks, ?_, hwf.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.rangeChecks q hq
  · exact hb

theorem BuildState.WellFormed.emitSliceInit {state : BuildState F} (hwf : state.WellFormed)
    {op : SliceInitOp F} (hb : op.inBounds state.nextVar = true) :
    { state with sliceInits := state.sliceInits.push op }.WellFormed := by
  refine ⟨hwf.constraints, hwf.sends, hwf.memory, hwf.ramOps, hwf.tsChecks, hwf.rangeChecks, ?_⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.sliceInits q hq
  · exact hb

theorem BuildState.WellFormed.emitSend {state : BuildState F} (hwf : state.WellFormed)
    {s : MutSend F} (hb : s.inBounds state.nextVar = true) :
    { state with sends := state.sends.push s }.WellFormed := by
  refine ⟨hwf.constraints, ?_, hwf.memory, hwf.ramOps, hwf.tsChecks, hwf.rangeChecks, hwf.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hwf.sends q hq
  · exact hb

/-- Full witness validity on a compiler `BuildState`: constraints, ROM lookups,
enabled sends, enabled RAM ops, 48-bit timestamp range checks, 48-bit `<RANGE16>` checks,
and enabled `<SLICE_INIT:w>` operations. -/
structure BuildState.Valid [Field F] (rom : MutWireROM F) (calls : MutMessage F → Prop)
    (ramPred : RamOpEval F → Prop) (sliceInitPred : SliceInitOpEval F → Prop)
    (a : Var → F) (state : BuildState F) : Prop where
  constraints : Satisfies state.constraints.toList a
  sends : ∀ s ∈ state.sends.toList, s.enable.denote a = 1 → calls (s.message a)
  memory : ∀ m ∈ state.memory.toList, m.Valid rom a
  ramOps : ∀ op ∈ state.ramOps.toList, op.enable.denote a = 1 → ramPred (op.eval a)
  tsChecks : ∀ chk ∈ state.tsChecks.toList, chk.Valid a
  rangeChecks : ∀ rc ∈ state.rangeChecks.toList, rc.Valid a
  sliceInits : ∀ op ∈ state.sliceInits.toList, op.enable.denote a = 1 → sliceInitPred (op.eval a)

theorem BuildState.Valid.empty [Field F] (rom : MutWireROM F) (calls : MutMessage F → Prop)
    (ramPred : RamOpEval F → Prop) (sliceInitPred : SliceInitOpEval F → Prop) (a : Var → F) :
    ({} : BuildState F).Valid rom calls ramPred sliceInitPred a :=
  ⟨by simp [Satisfies, Scalar.Circuit.Satisfies], by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem BuildState.Valid.of_agree [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {state : BuildState F} {a b : Var → F}
    (hv : state.Valid rom calls ramPred sliceInitPred a) (hwf : state.WellFormed)
    (agree : ∀ id < state.nextVar, b id = a id) :
    state.Valid rom calls ramPred sliceInitPred b := by
  constructor
  · intro p hp
    rw [Scalar.Circuit.ArithExpr.denote_eq_of_agree agree (hwf.constraints p hp)]
    exact hv.constraints p hp
  · intro s hs hact
    have hb := hwf.sends s hs
    simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    have hen : s.enable.denote b = s.enable.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.2
    have hmsg : s.message b = s.message a := by
      unfold MutSend.message
      have hres : s.result.map b = s.result.map a :=
        MutWireValue.map_congr _ (fun id hi => agree id (hb.1.1.1 id hi))
      have hargs : s.args.map (MutWireValue.map (ArithExpr.denote b)) =
          s.args.map (MutWireValue.map (ArithExpr.denote a)) := by
        apply List.map_congr_left
        intro w hw
        exact MutWireValue.map_congr _ (fun p hp => Scalar.Circuit.ArithExpr.denote_eq_of_agree
          agree (hb.1.2 p (List.mem_flatMap.mpr ⟨w, hw, hp⟩)))
      have htim : s.timing.map (fun p => (p.1.denote b, b p.2)) =
          s.timing.map (fun p => (p.1.denote a, a p.2)) := by
        cases ht : s.timing with
        | none => rfl
        | some pair =>
            rcases pair with ⟨tIn, tOut⟩
            simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hb
            simp [Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.2.1, agree tOut hb.2.2]
      simp only [hargs, hres, htim]
    rw [hmsg]
    exact hv.sends s hs (hen.symm.trans hact)
  · intro m hm hact
    have hb := hwf.memory m hm
    simp only [MutMemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hb
    have hen : m.enable.denote b = m.enable.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.2
    have had : m.address.denote b = m.address.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1
    have hval : m.value.map (ArithExpr.denote b) = m.value.map (ArithExpr.denote a) :=
      MutWireValue.map_congr _ (fun p hp => Scalar.Circuit.ArithExpr.denote_eq_of_agree agree (hb.2 p hp))
    change (m.address.denote b, m.value.map (ArithExpr.denote b)) ∈ rom.entries
    rw [had, hval]
    exact hv.memory m hm (hen.symm.trans hact)
  · intro op hop hact
    have hb := hwf.ramOps op hop
    simp only [RamOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb
    have hen : op.enable.denote b = op.enable.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.2
    have heval : op.eval b = op.eval a := by
      unfold RamOp.eval
      have ha : op.address.denote b = op.address.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.1.1.1
      have hp : op.prevTs.denote b = op.prevTs.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.1.1.2
      have hc : op.curTs.denote b = op.curTs.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.1.2
      have ho : op.oldValue.map (ArithExpr.denote b) = op.oldValue.map (ArithExpr.denote a) :=
        MutWireValue.map_congr op.oldValue
          (fun p h => Scalar.Circuit.ArithExpr.denote_eq_of_agree agree (hb.1.1.2 p h))
      have hn : op.newValue.map (ArithExpr.denote b) = op.newValue.map (ArithExpr.denote a) :=
        MutWireValue.map_congr op.newValue
          (fun p h => Scalar.Circuit.ArithExpr.denote_eq_of_agree agree (hb.1.2 p h))
      simp only [ha, hp, hc, ho, hn]
    rw [heval]
    exact hv.ramOps op hop (hen.symm.trans hact)
  · intro chk hchk hact
    have hb := hwf.tsChecks chk hchk
    simp only [TsRangeCheck.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    have hen : chk.enable.denote b = chk.enable.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.2
    have hcur : chk.curTs.denote b = chk.curTs.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.1
    have hprev : chk.prevTs.denote b = chk.prevTs.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.2
    obtain ⟨hlimbs, heq⟩ := hv.tsChecks chk hchk (hen.symm.trans hact)
    refine ⟨fun v hv' => ?_, ?_⟩
    · rw [agree v (hb.1.2 v hv')]
      exact hlimbs v hv'
    · cases hls : chk.limbs with
      | nil => rw [hls] at heq; exact heq
      | cons l0 r0 => cases r0 with
        | nil => rw [hls] at heq; exact heq
        | cons l1 r1 => cases r1 with
          | nil => rw [hls] at heq; exact heq
          | cons l2 r2 => cases r2 with
            | cons => rw [hls] at heq; exact heq
            | nil =>
                simp only [hls] at heq ⊢
                rw [hcur, hprev, agree l0 (hb.1.2 l0 (by simp [hls])),
                  agree l1 (hb.1.2 l1 (by simp [hls])), agree l2 (hb.1.2 l2 (by simp [hls]))]
                exact heq
  · intro rc hrc hact
    have hb := hwf.rangeChecks rc hrc
    simp only [Range48Check.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    have hen : rc.enable.denote b = rc.enable.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.2
    have hval : rc.value.denote b = rc.value.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1
    obtain ⟨hlimbs, heq⟩ := hv.rangeChecks rc hrc (by rwa [← hen])
    refine ⟨fun v hv' => ?_, ?_⟩
    · rw [agree v (hb.1.2 v hv')]
      exact hlimbs v hv'
    · cases hls : rc.limbs with
      | nil => rw [hls] at heq; exact heq
      | cons l0 r0 => cases r0 with
        | nil => rw [hls] at heq; exact heq
        | cons l1 r1 => cases r1 with
          | nil => rw [hls] at heq; exact heq
          | cons l2 r2 => cases r2 with
            | cons => rw [hls] at heq; exact heq
            | nil =>
                simp only [hls] at heq ⊢
                rw [hval, agree l0 (hb.1.2 l0 (by simp [hls])),
                  agree l1 (hb.1.2 l1 (by simp [hls])), agree l2 (hb.1.2 l2 (by simp [hls]))]
                exact heq
  · intro op hop hact
    have hb := hwf.sliceInits op hop
    simp only [SliceInitOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb
    have hen : op.enable.denote b = op.enable.denote a :=
      Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.2
    have heval : op.eval b = op.eval a := by
      unfold SliceInitOp.eval
      have htIn : op.tIn.denote b = op.tIn.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.1.1.1
      have hlen : op.len.denote b = op.len.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.1.1.2
      have hinit : op.init.map (ArithExpr.denote b) = op.init.map (ArithExpr.denote a) :=
        MutWireValue.map_congr op.init
          (fun p h => Scalar.Circuit.ArithExpr.denote_eq_of_agree agree (hb.1.1.1.2 p h))
      have hbase : op.base.denote b = op.base.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.1.2
      have htOut : op.tOut.denote b = op.tOut.denote a :=
        Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb.1.2
      simp only [htIn, hlen, hinit, hbase, htOut]
    rw [heval]
    exact hv.sliceInits op hop (hen.symm.trans hact)

theorem BuildState.Valid.constrain [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {state : BuildState F} {a : Var → F}
    (hv : state.Valid rom calls ramPred sliceInitPred a) {p : ArithExpr F} (hz : p.denote a = 0) :
    { state with constraints := state.constraints.push p }.Valid
      rom calls ramPred sliceInitPred a := by
  refine ⟨?_, hv.sends, hv.memory, hv.ramOps, hv.tsChecks, hv.rangeChecks, hv.sliceInits⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hv.constraints q hq
  · exact hz

/-- A witness assignment extension preserving all variables `< before.nextVar`. -/
structure Extension [Field F] (rom : MutWireROM F) (calls : MutMessage F → Prop)
    (ramPred : RamOpEval F → Prop) (sliceInitPred : SliceInitOpEval F → Prop)
    (before after : BuildState F) (a b : Var → F) : Prop where
  increase : before.nextVar ≤ after.nextVar
  agree : ∀ id < before.nextVar, b id = a id
  layout : after.WellFormed
  valid : after.Valid rom calls ramPred sliceInitPred b

theorem Extension.refl [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {state : BuildState F} {a : Var → F}
    (hwf : state.WellFormed) (hv : state.Valid rom calls ramPred sliceInitPred a) :
    Extension rom calls ramPred sliceInitPred state state a a :=
  ⟨le_rfl, fun _ _ => rfl, hwf, hv⟩

theorem Extension.trans [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {s₁ s₂ s₃ : BuildState F} {a₁ a₂ a₃ : Var → F}
    (h₁ : Extension rom calls ramPred sliceInitPred s₁ s₂ a₁ a₂)
    (h₂ : Extension rom calls ramPred sliceInitPred s₂ s₃ a₂ a₃) :
    Extension rom calls ramPred sliceInitPred s₁ s₃ a₁ a₃ :=
  ⟨h₁.increase.trans h₂.increase,
   fun id hlt => (h₂.agree id (lt_of_lt_of_le hlt h₁.increase)).trans (h₁.agree id hlt),
   h₂.layout, h₂.valid⟩

theorem Extension.bound [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {p : ArithExpr F}
    (hb : p.inBounds before.nextVar = true) : p.inBounds after.nextVar = true :=
  Scalar.Circuit.ArithExpr.inBounds_mono ext.increase hb

theorem Extension.polynomial [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {p : ArithExpr F}
    (hb : p.inBounds before.nextVar = true) : p.denote b = p.denote a :=
  Scalar.Circuit.ArithExpr.denote_eq_of_agree ext.agree hb

theorem Extension.words [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {words : List (ArithExpr F)}
    (hb : ∀ w ∈ words, w.inBounds before.nextVar = true) :
    words.map (ArithExpr.denote b) = words.map (ArithExpr.denote a) :=
  List.map_congr_left fun w hw => ext.polynomial (hb w hw)

theorem Extension.value [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {val : Symbolic F}
    (hb : Bounded before.nextVar val) :
    val.map (ArithExpr.denote b) = val.map (ArithExpr.denote a) :=
  MutWireValue.map_congr _ fun p hp => ext.polynomial (hb p hp)

theorem Extension.values [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {vals : List (Symbolic F)}
    (hb : ∀ v ∈ vals, Bounded before.nextVar v) :
    vals.map (MutWireValue.map (ArithExpr.denote b)) =
      vals.map (MutWireValue.map (ArithExpr.denote a)) :=
  List.map_congr_left fun v hv => ext.value (hb v hv)

theorem Extension.variables [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {vars : MutWireValue Var}
    (hb : Bounded (F := F) before.nextVar (vars.map ArithExpr.var)) :
    vars.map b = vars.map a := by
  apply MutWireValue.map_congr
  intro v hv
  have hb' := hb (.var v) (by simp [hv])
  simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hb'
  exact ext.agree v hb'

theorem Extension.locals [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {locals : Locals F}
    (hb : LocalsBounded before.nextVar locals) :
    localsEnvironment locals b = localsEnvironment locals a := by
  unfold localsEnvironment
  apply List.map_congr_left
  intro p hp
  exact Prod.ext rfl (ext.value (hb p hp))

theorem Extension.decoded_value [Field F] [DecidableEq F] {decls : MutDeclarations}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b)
    {wire : Symbolic F} {v : MutValue F}
    (hb : Bounded before.nextVar wire)
    (hdec : (wire.map (ArithExpr.denote a)).decode decls = some v) :
    (wire.map (ArithExpr.denote b)).decode decls = some v := by
  rwa [ext.value hb]

theorem Extension.decoded_values [Field F] [DecidableEq F] {decls : MutDeclarations}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b)
    {wires : List (Symbolic F)}
    {vs : List (MutValue F)} (hb : ∀ w ∈ wires, Bounded before.nextVar w)
    (hdec : DecodesValues decls (wires.map (MutWireValue.map (ArithExpr.denote a))) vs) :
    DecodesValues decls (wires.map (MutWireValue.map (ArithExpr.denote b))) vs := by
  rwa [ext.values hb]

theorem Extension.environment [Field F] [DecidableEq F] {decls : MutDeclarations}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {before after : BuildState F} {a b : Var → F}
    (ext : Extension rom calls ramPred sliceInitPred before after a b) {locals : Locals F}
    {env : MutEnvironment F} (hb : LocalsBounded before.nextVar locals)
    (hdec : DecodesEnvironment decls (localsEnvironment locals a) env) :
    DecodesEnvironment decls (localsEnvironment locals b) env := by
  rwa [ext.locals hb]

/-! ### Atomic & Gadget Witness Completeness -/

theorem fresh_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {v : Var} {before after : BuildState F}
    (compiled : fresh before = .ok (v, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial) (val : F) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      v < after.nextVar ∧ a v = val := by
  simp only [fresh_apply, Except.ok.injEq, Prod.mk.injEq] at compiled
  rcases compiled with ⟨rfl, rfl⟩
  let a := Function.update initial before.nextVar val
  have agree : ∀ id < before.nextVar, a id = initial id := fun id hlt =>
    Function.update_of_ne (Nat.ne_of_lt hlt) _ _
  have hv' := hv.of_agree hwf agree
  exact ⟨a, ⟨Nat.le_succ _, agree, hwf.grow (Nat.le_succ _),
    ⟨hv'.constraints, hv'.sends, hv'.memory, hv'.ramOps, hv'.tsChecks,
      hv'.rangeChecks, hv'.sliceInits⟩⟩,
    Nat.lt_succ_self _, by simp [a]⟩

theorem constrain_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {p : ArithExpr F} {before after : BuildState F}
    (compiled : constrain p before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : p.inBounds before.nextVar = true) (hz : p.denote a = 0) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  exact ⟨le_rfl, fun _ _ => rfl, hwf.constrain hb, hv.constrain hz⟩

theorem guarded_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable p : ArithExpr F} {before after : BuildState F}
    (compiled : guarded enable p before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (he : enable.inBounds before.nextVar = true) (hp : p.inBounds before.nextVar = true)
    (hz : enable.denote a = 0 ∨ p.denote a = 0) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  apply constrain_complete compiled hwf hv
  · simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, he, hp]
  · change enable.denote a * p.denote a = 0
    rcases hz with h | h <;> simp [h]

theorem boolean_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {sel : ArithExpr F} {before after : BuildState F}
    (compiled : boolean sel before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hs : sel.inBounds before.nextVar = true) (hb : sel.denote a = 0 ∨ sel.denote a = 1) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  apply constrain_complete compiled hwf hv
  · simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, hs]
  · change sel.denote a * (sel.denote a - 1) = 0
    rcases hb with h | h <;> simp [h]

theorem requireCell_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable addr : ArithExpr F} {val : Symbolic F}
    {before after : BuildState F}
    (compiled : requireCell enable addr val before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (he : enable.inBounds before.nextVar = true) (ha : addr.inBounds before.nextVar = true)
    (hval : Bounded before.nextVar val)
    (hmem : enable.denote a = 1 → (addr.denote a, val.map (ArithExpr.denote a)) ∈ rom.entries) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  refine ⟨le_rfl, fun _ _ => rfl,
    hwf.requireCell (by simp [MutMemoryLookup.inBounds, ha, he, List.all_eq_true]; exact hval),
    ⟨hv.constraints, hv.sends, ?_, hv.ramOps, hv.tsChecks, hv.rangeChecks, hv.sliceInits⟩⟩
  intro m hm
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hv.memory m hm
  · exact hmem

theorem emitRamOp_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {op : RamOp F} {before after : BuildState F}
    (compiled : emitRamOp op before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : op.inBounds before.nextVar = true)
    (hok : op.enable.denote a = 1 → ramPred (op.eval a)) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  refine ⟨le_rfl, fun _ _ => rfl, hwf.emitRamOp hb,
    ⟨hv.constraints, hv.sends, hv.memory, ?_, hv.tsChecks, hv.rangeChecks, hv.sliceInits⟩⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hv.ramOps q hq
  · exact hok

theorem emitTsCheck_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {chk : TsRangeCheck F} {before after : BuildState F}
    (compiled : emitTsCheck chk before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : chk.inBounds before.nextVar = true) (hok : chk.Valid a) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  refine ⟨le_rfl, fun _ _ => rfl, hwf.emitTsCheck hb,
    ⟨hv.constraints, hv.sends, hv.memory, hv.ramOps, ?_, hv.rangeChecks, hv.sliceInits⟩⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hv.tsChecks q hq
  · exact hok

theorem emitRangeCheck_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {rc : Range48Check F} {before after : BuildState F}
    (compiled : emitRangeCheck rc before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : rc.inBounds before.nextVar = true) (hok : rc.Valid a) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [emitRangeCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  refine ⟨le_rfl, fun _ _ => rfl, hwf.emitRangeCheck hb,
    ⟨hv.constraints, hv.sends, hv.memory, hv.ramOps, hv.tsChecks, ?_, hv.sliceInits⟩⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hv.rangeChecks q hq
  · exact hok

theorem emitSliceInit_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {op : SliceInitOp F} {before after : BuildState F}
    (compiled : emitSliceInit op before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : op.inBounds before.nextVar = true)
    (hok : op.enable.denote a = 1 → sliceInitPred (op.eval a)) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [emitSliceInit_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  refine ⟨le_rfl, fun _ _ => rfl, hwf.emitSliceInit hb,
    ⟨hv.constraints, hv.sends, hv.memory, hv.ramOps, hv.tsChecks, hv.rangeChecks, ?_⟩⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hv.sliceInits q hq
  · exact hok

theorem emitSend_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {send : MutSend F} {before after : BuildState F}
    (compiled : emitSend send before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : send.inBounds before.nextVar = true)
    (hok : send.enable.denote a = 1 → calls (send.message a)) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at compiled
  subst after
  refine ⟨le_rfl, fun _ _ => rfl, hwf.emitSend hb,
    ⟨hv.constraints, ?_, hv.memory, hv.ramOps, hv.tsChecks, hv.rangeChecks, hv.sliceInits⟩⟩
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hv.sends q hq
  · exact hok

theorem emitRange48_inactive [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable val : ArithExpr F} {before after : BuildState F}
    (compiled : emitRange48 enable val before = .ok ((), after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds before.nextVar = true) (hval : val.inBounds before.nextVar = true)
    (hz : enable.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
  simp only [emitRange48] at compiled
  obtain ⟨l0, s1, h1, r1⟩ := bind_ok.mp compiled
  obtain ⟨l1, s2, h2, r2⟩ := bind_ok.mp r1
  obtain ⟨l2, s3, h3, r3⟩ := bind_ok.mp r2
  obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
  obtain ⟨⟨⟩, s5, h5, h6⟩ := bind_ok.mp r4
  obtain ⟨a1, e1, bl0, _⟩ := fresh_complete h1 hwf hv 0
  obtain ⟨a2, e2, bl1, _⟩ := fresh_complete h2 e1.layout e1.valid 0
  obtain ⟨a3, e3, bl2, _⟩ := fresh_complete h3 e2.layout e2.valid 0
  have e13 := (e1.trans e2).trans e3
  have hz3 : enable.denote a3 = 0 := (e13.polynomial he).trans hz
  have e4 := boolean_complete h4 e3.layout e3.valid (e13.bound he) (Or.inl hz3)
  have e14 := e13.trans e4
  have bl04 : l0 < s4.nextVar := lt_of_lt_of_le bl0 (((e2.trans e3).trans e4).increase)
  have bl14 : l1 < s4.nextVar := lt_of_lt_of_le bl1 ((e3.trans e4).increase)
  have bl24 : l2 < s4.nextVar := lt_of_lt_of_le bl2 e4.increase
  have hpolyB : (range48Poly val l0 l1 l2).inBounds s4.nextVar = true := by
    simp [range48Poly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      e14.bound hval, bl04, bl14, bl24]
  have e5 := guarded_complete h5 e4.layout e4.valid (e14.bound he) hpolyB
    (Or.inl ((e14.polynomial he).trans hz))
  have e15 := e14.trans e5
  have hchkB : (Range48Check.mk val [l0, l1, l2] enable).inBounds s5.nextVar = true := by
    simp [Range48Check.inBounds, ArithExpr.inBounds,
      e15.bound hval, e15.bound he, lt_of_lt_of_le bl04 e5.increase,
      lt_of_lt_of_le bl14 e5.increase, lt_of_lt_of_le bl24 e5.increase]
  have e6 := emitRangeCheck_complete h6 e5.layout e5.valid hchkB (by
    intro hne; exact (hne ((e15.polynomial he).trans hz)).elim)
  exact ⟨a3, e15.trans e6⟩

theorem emitRange48_active [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable val : ArithExpr F} {before after : BuildState F}
    (compiled : emitRange48 enable val before = .ok ((), after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds before.nextVar = true) (hval : val.inBounds before.nextVar = true)
    (hact : enable.denote initial = 1)
    {n : Nat} (hvalEq : val.denote initial = (n : F)) (hsmall : n < 2 ^ 48) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
  simp only [emitRange48] at compiled
  obtain ⟨l0, s1, h1, r1⟩ := bind_ok.mp compiled
  obtain ⟨l1, s2, h2, r2⟩ := bind_ok.mp r1
  obtain ⟨l2, s3, h3, r3⟩ := bind_ok.mp r2
  obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
  obtain ⟨⟨⟩, s5, h5, h6⟩ := bind_ok.mp r4
  obtain ⟨a1, e1, bl0, ha1⟩ := fresh_complete h1 hwf hv ((n % 2 ^ 16 : Nat) : F)
  obtain ⟨a2, e2, bl1, ha2⟩ := fresh_complete h2 e1.layout e1.valid (((n / 2 ^ 16) % 2 ^ 16 : Nat) : F)
  obtain ⟨a3, e3, bl2, ha3⟩ := fresh_complete h3 e2.layout e2.valid ((n / 2 ^ 32 : Nat) : F)
  have e13 := (e1.trans e2).trans e3
  have e4 := boolean_complete h4 e3.layout e3.valid (e13.bound he)
    (Or.inr ((e13.polynomial he).trans hact))
  have e14 := e13.trans e4
  have e24 := (e2.trans e3).trans e4
  have e34 := e3.trans e4
  have bl04 : l0 < s4.nextVar := lt_of_lt_of_le bl0 e24.increase
  have bl14 : l1 < s4.nextVar := lt_of_lt_of_le bl1 e34.increase
  have bl24 : l2 < s4.nextVar := lt_of_lt_of_le bl2 e4.increase
  have hval4 : val.denote a3 = (n : F) := (e14.polynomial hval).trans hvalEq
  have hl04 : a3 l0 = ((n % 2 ^ 16 : Nat) : F) := (e24.agree l0 bl0).trans ha1
  have hl14 : a3 l1 = (((n / 2 ^ 16) % 2 ^ 16 : Nat) : F) := (e34.agree l1 bl1).trans ha2
  have hl24 : a3 l2 = ((n / 2 ^ 32 : Nat) : F) := (e4.agree l2 bl2).trans ha3
  have hchkValid : (Range48Check.mk val [l0, l1, l2] enable).Valid a3 :=
    Range48Check.valid_of_nat rfl hval4 hsmall hl04 hl14 hl24
  have hpolyB : (range48Poly val l0 l1 l2).inBounds s4.nextVar = true := by
    simp [range48Poly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      e14.bound hval, bl04, bl14, bl24]
  have hpolyZero : (range48Poly val l0 l1 l2).denote a3 = 0 := by
    have heq := (hchkValid (by rw [(e14.polynomial he).trans hact]; exact one_ne_zero)).2
    change val.denote a3 -
      (a3 l0 + ((2 ^ 16 : Nat) : F) * a3 l1 + ((2 ^ 32 : Nat) : F) * a3 l2) = 0
    exact sub_eq_zero.mpr heq
  have e5 := guarded_complete h5 e4.layout e4.valid (e14.bound he) hpolyB (Or.inr hpolyZero)
  have e15 := e14.trans e5
  have hchkB : (Range48Check.mk val [l0, l1, l2] enable).inBounds s5.nextVar = true := by
    simp [Range48Check.inBounds, ArithExpr.inBounds,
      e15.bound hval, e15.bound he, lt_of_lt_of_le bl04 e5.increase,
      lt_of_lt_of_le bl14 e5.increase, lt_of_lt_of_le bl24 e5.increase]
  have e6 := emitRangeCheck_complete h6 e5.layout e5.valid hchkB hchkValid
  exact ⟨a3, e15.trans e6⟩

def zeroValue [Zero F] (decls : MutDeclarations) (type : MutTy) : MutWireValue F :=
  ⟨type, List.replicate (((decls.layout type).toOption.map MutLayout.width).getD 0) 0⟩

theorem zeroValue_sized [Zero F] {decls : MutDeclarations} {type : MutTy} {layout : MutLayout}
    (expanded : decls.layout type = .ok layout) :
    (zeroValue (F := F) decls type).Sized decls :=
  ⟨layout, expanded, by simp [zeroValue, expanded, Except.toOption]⟩

theorem freshValue_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {decls : MutDeclarations} {type : MutTy}
    {vars : MutWireValue Var} {before after : BuildState F}
    (compiled : freshValue decls type before = .ok (vars, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (value : MutWireValue F) (shape : value.type = type) (sized : value.Sized decls) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      Bounded (F := F) after.nextVar (vars.map ArithExpr.var) ∧ vars.map a = value := by
  obtain ⟨expanded, expansion, rfl, rfl⟩ := freshValue_eq compiled
  obtain ⟨other, otherExpansion, width⟩ := sized
  rw [shape, expansion] at otherExpansion
  cases otherExpansion
  let a : Var → F := fun id =>
    if id < before.nextVar then initial id else value.words.getD (id - before.nextVar) 0
  have agree : ∀ id < before.nextVar, a id = initial id := fun id hlt => by simp [a, hlt]
  have assigned : (List.range' before.nextVar expanded.width).map a = value.words := by
    apply List.ext_getElem
    · simp [width]
    · intro i hl hr
      have bound : i < expanded.width := by simpa using hl
      simp [a, List.getElem_range', List.getD, hr,
        Nat.not_lt.mpr (Nat.le_add_right _ _)]
  have hv' := hv.of_agree hwf agree
  refine ⟨a, ⟨by simp, agree, hwf.grow (by simp),
    ⟨hv'.constraints, hv'.sends, hv'.memory, hv'.ramOps, hv'.tsChecks,
      hv'.rangeChecks, hv'.sliceInits⟩⟩, ?_, ?_⟩
  · intro p hp
    simp only [MutWireValue.words_map, List.mem_map] at hp
    obtain ⟨id, hid, rfl⟩ := hp
    have bound : id < before.nextVar + expanded.width := by
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hid
      simpa using Nat.add_lt_add_left hi before.nextVar
    simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bound
  · cases value; simp_all [MutWireValue.map]

theorem freshValue_zero_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {decls : MutDeclarations} {type : MutTy}
    {vars : MutWireValue Var} {before after : BuildState F}
    (compiled : freshValue decls type before = .ok (vars, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      Bounded (F := F) after.nextVar (vars.map ArithExpr.var) := by
  obtain ⟨_, expanded, _⟩ := freshValue_eq compiled
  obtain ⟨a, ext, bound, _⟩ := freshValue_complete compiled hwf hv (zeroValue decls type) rfl
    (zeroValue_sized expanded)
  exact ⟨a, ext, bound⟩

theorem freshValue_decoded_complete [Field F] [DecidableEq F] {rom : MutWireROM F}
    {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
    {type : MutTy} {vars : MutWireValue Var} {before after : BuildState F}
    (compiled : freshValue decls type before = .ok (vars, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (value : MutValue F) (shape : value.type = type) (formed : value.wellFormed decls = true) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      Bounded (F := F) after.nextVar (vars.map ArithExpr.var) ∧
      (vars.map a).decode decls = some value := by
  obtain ⟨typeLayout, expanded, _⟩ := freshValue_eq compiled
  obtain ⟨words, encoded⟩ :=
    mutLayout_encode_total (MutDeclarations.layout_describes expanded) shape formed
  let desired : MutWireValue F := ⟨type, words⟩
  obtain ⟨a, ext, bound, assigned⟩ := freshValue_complete compiled hwf hv desired rfl
    ⟨typeLayout, expanded, MutLayout.encode_length encoded⟩
  refine ⟨a, ext, bound, ?_⟩
  rw [assigned]
  exact decode_of_layout checked expanded
    (MutLayout.decode_encode (layout_tagSafe tags expanded) encoded)

theorem freshValues_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {decls : MutDeclarations} {types : List MutTy}
    {vars : List (MutWireValue Var)} {before after : BuildState F}
    (compiled : freshValues decls types before = .ok (vars, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (values : List (MutWireValue F)) (shape : values.map MutWireValue.type = types)
    (sized : ∀ v ∈ values, v.Sized decls) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ v ∈ vars, Bounded (F := F) after.nextVar (v.map ArithExpr.var)) ∧
      vars.map (MutWireValue.map a) = values := by
  induction values generalizing vars types before initial with
  | nil =>
      subst types
      simp only [freshValues] at compiled
      obtain ⟨rfl, rfl⟩ := pure_ok.mp compiled
      exact ⟨initial, .refl hwf hv, by simp, rfl⟩
  | cons value values ih =>
      subst types
      simp only [List.map_cons, freshValues, List.mapM_cons] at compiled
      obtain ⟨head, mid, h1, rest⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, h2, fin⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      obtain ⟨a, e1, b1, v1⟩ := freshValue_complete h1 hwf hv value rfl (sized _ (by simp))
      obtain ⟨b, e2, b2, v2⟩ := ih h2 e1.layout e1.valid rfl (fun v h => sized v (by simp [h]))
      refine ⟨b, e1.trans e2, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact b1.mono e2.increase
        · exact b2 w hw
      · simp only [List.map_cons, e2.variables b1, v1, v2]

theorem freshValues_decoded_complete [Field F] [DecidableEq F] {rom : MutWireROM F}
    {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) (tags : decls.tagsValid F = true)
    {types : List MutTy} {vars : List (MutWireValue Var)} {before after : BuildState F}
    (compiled : freshValues decls types before = .ok (vars, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (values : List (MutValue F)) (shape : values.map MutValue.type = types)
    (formed : ∀ v ∈ values, v.wellFormed decls = true) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ v ∈ vars, Bounded (F := F) after.nextVar (v.map ArithExpr.var)) ∧
      DecodesValues decls (vars.map (MutWireValue.map a)) values := by
  induction values generalizing vars types before initial with
  | nil =>
      subst types
      simp only [freshValues] at compiled
      obtain ⟨rfl, rfl⟩ := pure_ok.mp compiled
      exact ⟨initial, .refl hwf hv, by simp, .nil⟩
  | cons value values ih =>
      subst types
      simp only [List.map_cons, freshValues, List.mapM_cons] at compiled
      obtain ⟨head, mid, h1, rest⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, h2, fin⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      obtain ⟨a, e1, b1, d1⟩ := freshValue_decoded_complete checked tags h1 hwf hv value rfl
        (formed _ (by simp))
      obtain ⟨b, e2, b2, d2⟩ := ih h2 e1.layout e1.valid rfl (fun v h => formed v (by simp [h]))
      refine ⟨b, e1.trans e2, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact b1.mono e2.increase
        · exact b2 w hw
      · simp only [List.map_cons, e2.variables b1]
        exact .cons d1 d2

theorem equalIndicator_complete [Field F] [DecidableEq F] {rom : MutWireROM F}
    {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    {diff test : ArithExpr F} {before after : BuildState F}
    (compiled : equalIndicator diff before = .ok (test, after)) {initial : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hb : diff.inBounds before.nextVar = true) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      test.inBounds after.nextVar = true := by
  simp [equalIndicator, StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure] at compiled
  obtain ⟨rfl, rfl⟩ := compiled
  let eqVal : F := if diff.denote initial = 0 then 1 else 0
  let a := Function.update (Function.update initial before.nextVar eqVal)
    (before.nextVar + 1) (diff.denote initial)⁻¹
  have agree : ∀ id < before.nextVar, a id = initial id := fun id hlt => by
    simp [a, Function.update_of_ne (by omega : id ≠ before.nextVar + 1),
      Function.update_of_ne (by omega : id ≠ before.nextVar)]
  have dEq : diff.denote a = diff.denote initial :=
    Scalar.Circuit.ArithExpr.denote_eq_of_agree agree hb
  have eEq : a before.nextVar = eqVal := by simp [a]
  have uEq : a (before.nextVar + 1) = (diff.denote initial)⁻¹ := by simp [a]
  have grown := hwf.grow (by omega : before.nextVar ≤ before.nextVar + 1 + 1)
  have db := Scalar.Circuit.ArithExpr.inBounds_mono
    (by omega : before.nextVar ≤ before.nextVar + 1 + 1) hb
  have lo : before.nextVar < before.nextVar + 1 + 1 := by omega
  have hi : before.nextVar + 1 < before.nextVar + 1 + 1 := by omega
  have b1 : (ArithExpr.mul (.var before.nextVar)
      (.sub (.var before.nextVar) (.const (1 : F)))).inBounds (before.nextVar + 1 + 1) = true := by
    simp [Scalar.Circuit.ArithExpr.inBounds, lo]
  have b2 : (ArithExpr.mul diff (.var before.nextVar)).inBounds (before.nextVar + 1 + 1) = true := by
    simp [Scalar.Circuit.ArithExpr.inBounds, lo, db]
  have b3 : (ArithExpr.sub (.mul diff (.var (before.nextVar + 1)))
      (.sub (.const 1) (.var before.nextVar))).inBounds (before.nextVar + 1 + 1) = true := by
    simp [Scalar.Circuit.ArithExpr.inBounds, lo, hi, db]
  have hv' := hv.of_agree hwf agree
  have grownValid : ({ before with nextVar := before.nextVar + 1 + 1 } : BuildState F).Valid
      rom calls ramPred sliceInitPred a :=
    ⟨hv'.constraints, hv'.sends, hv'.memory, hv'.ramOps, hv'.tsChecks,
      hv'.rangeChecks, hv'.sliceInits⟩
  have z1 : (ArithExpr.mul (.var before.nextVar)
      (.sub (.var before.nextVar) (.const (1 : F)))).denote a = 0 := by
    change a before.nextVar * (a before.nextVar - 1) = 0
    rw [eEq]; by_cases h : diff.denote initial = 0 <;> simp [eqVal, h]
  have z2 : (ArithExpr.mul diff (.var before.nextVar)).denote a = 0 := by
    change diff.denote a * a before.nextVar = 0
    rw [dEq, eEq]; by_cases h : diff.denote initial = 0 <;> simp [eqVal, h]
  have z3 : (ArithExpr.sub (.mul diff (.var (before.nextVar + 1)))
      (.sub (.const 1) (.var before.nextVar))).denote a = 0 := by
    change diff.denote a * a (before.nextVar + 1) - (1 - a before.nextVar) = 0
    rw [dEq, uEq, eEq]
    by_cases h : diff.denote initial = 0
    · simp [eqVal, h]
    · simp [eqVal, h]
  exact ⟨a, ⟨by dsimp; omega, agree, ((grown.constrain b1).constrain b2).constrain b3,
    ((grownValid.constrain z1).constrain z2).constrain z3⟩,
    by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, lo]⟩

theorem zeroWords_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {words : List (ArithExpr F)}
    {before after : BuildState F} (compiled : zeroWords enable words before = .ok ((), after))
    {a : Var → F} (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (he : enable.inBounds before.nextVar = true)
    (hb : ∀ w ∈ words, w.inBounds before.nextVar = true)
    (hz : enable.denote a = 0 ∨ ∀ w ∈ words, w.denote a = 0) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  induction words generalizing before with
  | nil =>
      obtain ⟨_, rfl⟩ := pure_ok.mp compiled
      exact .refl hwf hv
  | cons word words ih =>
      simp only [zeroWords] at compiled
      obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
      have e1 := guarded_complete h1 hwf hv he (hb _ (by simp))
        (hz.imp_right fun zs => zs _ (by simp))
      exact e1.trans (ih h2 e1.layout e1.valid (e1.bound he)
        (fun p h => e1.bound (hb p (by simp [h])))
        (hz.imp_right fun zs p h => zs p (by simp [h])))

theorem constrainWords_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {left right : List (ArithExpr F)}
    {before after : BuildState F}
    (compiled : constrainWords enable left right before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (he : enable.inBounds before.nextVar = true)
    (hl : ∀ p ∈ left, p.inBounds before.nextVar = true)
    (hr : ∀ p ∈ right, p.inBounds before.nextVar = true)
    (heq : enable.denote a = 0 ∨ left.map (ArithExpr.denote a) = right.map (ArithExpr.denote a)) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  induction left generalizing right before with
  | nil =>
      cases right with
      | nil =>
          obtain ⟨_, rfl⟩ := pure_ok.mp compiled
          exact .refl hwf hv
      | cons => simp [constrainWords] at compiled
  | cons x xs ih =>
      cases right with
      | nil => simp [constrainWords] at compiled
      | cons y ys =>
          simp only [constrainWords] at compiled
          obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
          have hhd : enable.denote a = 0 ∨ x.denote a - y.denote a = 0 := by
            rcases heq with h | h
            · exact Or.inl h
            · exact Or.inr (sub_eq_zero.mpr (List.cons.inj h).1)
          have e1 := guarded_complete h1 hwf hv he
            (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              hl x (by simp), hr y (by simp)]) hhd
          have htl : enable.denote a = 0 ∨
              xs.map (ArithExpr.denote a) = ys.map (ArithExpr.denote a) := by
            rcases heq with h | h
            · exact Or.inl h
            · exact Or.inr (List.cons.inj h).2
          exact e1.trans (ih h2 e1.layout e1.valid (e1.bound he)
            (fun p h => e1.bound (hl p (by simp [h])))
            (fun p h => e1.bound (hr p (by simp [h]))) htl)

theorem constrainValue_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {left right : Symbolic F}
    {before after : BuildState F}
    (compiled : constrainValue enable left right before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (he : enable.inBounds before.nextVar = true)
    (hl : Bounded before.nextVar left) (hr : Bounded before.nextVar right)
    (heq : enable.denote a = 0 ∨ left.map (ArithExpr.denote a) = right.map (ArithExpr.denote a)) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  simp only [constrainValue] at compiled
  split at compiled
  · simp at compiled
  · exact constrainWords_complete compiled hwf hv he hl hr
      (heq.imp_right fun h => by simpa [MutWireValue.map] using congrArg MutWireValue.words h)

theorem constrainValue_decoded_complete [Field F] [DecidableEq F] {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) {rom : MutWireROM F}
    {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {left right : Symbolic F} {before after : BuildState F}
    (compiled : constrainValue enable left right before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (he : enable.inBounds before.nextVar = true)
    (hl : Bounded before.nextVar left) (hr : Bounded before.nextVar right) {val : MutValue F}
    (h1 : (left.map (ArithExpr.denote a)).decode decls = some val)
    (h2 : (right.map (ArithExpr.denote a)).decode decls = some val) :
    Extension rom calls ramPred sliceInitPred before after a a :=
  constrainValue_complete compiled hwf hv he hl hr (Or.inr (decode_injective checked h1 h2))

mutual
  theorem validate_complete [Field F] [DecidableEq F] {rom : MutWireROM F}
      {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
      {sliceInitPred : SliceInitOpEval F → Prop}
      {layout : MutLayout} {enable : ArithExpr F} {words : List (ArithExpr F)}
      {before after : BuildState F} (compiled : validate layout enable words before = .ok ((), after))
      {initial : Var → F} (hwf : before.WellFormed)
      (hv : before.Valid rom calls ramPred sliceInitPred initial)
      (he : enable.inBounds before.nextVar = true)
      (hb : ∀ w ∈ words, w.inBounds before.nextVar = true)
      (hadm : enable.denote initial = 0 ∨ MutAdmissible layout (words.map (ArithExpr.denote initial))) :
      ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
    cases layout with
    | field =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w rest => cases rest with
          | cons => simp [validate] at compiled
          | nil =>
              obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validate] using compiled)
              exact ⟨initial, .refl hwf hv⟩
    | ptr _ =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w rest => cases rest with
          | cons => simp [validate] at compiled
          | nil =>
              obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validate] using compiled)
              exact ⟨initial, .refl hwf hv⟩
    | mutPtr _ =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w rest => cases rest with
          | cons => simp [validate] at compiled
          | nil =>
              obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validate] using compiled)
              exact ⟨initial, .refl hwf hv⟩
    | mutSlice _ =>
        cases words with
        | nil => simp [validate] at compiled
        | cons w1 rest => cases rest with
          | nil => simp [validate] at compiled
          | cons w2 rest => cases rest with
            | cons => simp [validate] at compiled
            | nil =>
                obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validate] using compiled)
                exact ⟨initial, .refl hwf hv⟩
    | tuple layouts =>
        exact validateList_complete (by simpa only [validate] using compiled) hwf hv he hb
          (by simpa only [MutAdmissible] using hadm)
    | «enum» name constructors =>
        simp only [validate] at compiled
        cases parts : MutLayout.enumParts constructors.length (.const 0) words with
        | none => simp [parts] at compiled
        | some pair =>
            rcases pair with ⟨tag, payload⟩
            simp only [parts] at compiled
            split at compiled
            · simp at compiled
            · obtain ⟨tests, mid, h1, h2⟩ := bind_ok.mp compiled
              obtain ⟨tagBound, payBound⟩ := enumParts_all parts (by rfl) hb
              have hchoices : enable.denote initial = 0 ∨
                  MutAdmissibleConstructors constructors (tag.denote initial)
                    (payload.map (ArithExpr.denote initial)) 0 := by
                rcases hadm with hz | hg
                · exact Or.inl hz
                · simp only [MutAdmissible, Nat.cast_zero, enumParts_denote parts initial] at hg
                  exact Or.inr hg.2.2
              obtain ⟨a, ext, testsBound, testsEq⟩ :=
                validateConstructors_complete h1 hwf hv he tagBound payBound hchoices
              have sumBound : (tests.foldl ArithExpr.add (.const (0 : F))).inBounds mid.nextVar = true :=
                Scalar.Circuit.Compiler.foldl_add_inBounds (by rfl) testsBound
              have hz : enable.denote a = 0 ∨
                  (ArithExpr.sub (tests.foldl ArithExpr.add (.const (0 : F))) (.const 1)).denote a = 0 := by
                rcases hadm with h | h
                · exact Or.inl ((ext.polynomial he).trans h)
                · right
                  simp only [MutAdmissible, Nat.cast_zero, enumParts_denote parts initial] at h
                  simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                    Scalar.Circuit.ArithExpr.denote_foldl_add, testsEq, h.2.1]
              have e2 := guarded_complete h2 ext.layout ext.valid (ext.bound he)
                (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using sumBound) hz
              exact ⟨a, ext.trans e2⟩
  termination_by structural layout

  theorem validateList_complete [Field F] [DecidableEq F] {rom : MutWireROM F}
      {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
      {sliceInitPred : SliceInitOpEval F → Prop}
      {layouts : List MutLayout} {enable : ArithExpr F} {words : List (ArithExpr F)}
      {before after : BuildState F}
      (compiled : validateList layouts enable words before = .ok ((), after))
      {initial : Var → F} (hwf : before.WellFormed)
      (hv : before.Valid rom calls ramPred sliceInitPred initial)
      (he : enable.inBounds before.nextVar = true)
      (hb : ∀ w ∈ words, w.inBounds before.nextVar = true)
      (hadm : enable.denote initial = 0 ∨ MutAdmissibleList layouts (words.map (ArithExpr.denote initial))) :
      ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
    cases layouts with
    | nil => cases words with
      | nil =>
          obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [validateList] using compiled)
          exact ⟨initial, .refl hwf hv⟩
      | cons => simp [validateList] at compiled
    | cons layout layouts =>
        simp only [validateList] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
          have hb1 : ∀ p ∈ words.take layout.width, p.inBounds before.nextVar = true :=
            fun p h => hb p (List.mem_of_mem_take h)
          have hb2 : ∀ p ∈ words.drop layout.width, p.inBounds before.nextVar = true :=
            fun p h => hb p (List.mem_of_mem_drop h)
          have ha1 : enable.denote initial = 0 ∨
              MutAdmissible layout ((words.take layout.width).map (ArithExpr.denote initial)) := by
            rcases hadm with hz | hg
            · exact Or.inl hz
            · simp only [MutAdmissibleList] at hg
              exact Or.inr (by simpa only [List.map_take] using hg.1)
          obtain ⟨a, e1⟩ := validate_complete h1 hwf hv he hb1 ha1
          have ha2 : enable.denote a = 0 ∨
              MutAdmissibleList layouts ((words.drop layout.width).map (ArithExpr.denote a)) := by
            rw [e1.polynomial he, e1.words hb2]
            rcases hadm with hz | hg
            · exact Or.inl hz
            · simp only [MutAdmissibleList] at hg
              exact Or.inr (by simpa only [List.map_drop] using hg.2)
          obtain ⟨b, e2⟩ := validateList_complete h2 e1.layout e1.valid (e1.bound he)
            (fun p h => e1.bound (hb2 p h)) ha2
          exact ⟨b, e1.trans e2⟩
  termination_by structural layouts

  theorem validateConstructors_complete [Field F] [DecidableEq F] {rom : MutWireROM F}
      {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
      {sliceInitPred : SliceInitOpEval F → Prop}
      {constructors : List (String × MutLayout)} {enable tag : ArithExpr F}
      {payload tests : List (ArithExpr F)} {index : Nat} {before after : BuildState F}
      (compiled : validateConstructors constructors enable tag payload index before = .ok (tests, after))
      {initial : Var → F} (hwf : before.WellFormed)
      (hv : before.Valid rom calls ramPred sliceInitPred initial)
      (he : enable.inBounds before.nextVar = true) (ht : tag.inBounds before.nextVar = true)
      (hb : ∀ w ∈ payload, w.inBounds before.nextVar = true)
      (hadm : enable.denote initial = 0 ∨ MutAdmissibleConstructors constructors
        (tag.denote initial) (payload.map (ArithExpr.denote initial)) index) :
      ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
        (∀ test ∈ tests, test.inBounds after.nextVar = true) ∧
        tests.map (ArithExpr.denote a) = mutTagTests constructors.length (tag.denote initial) index := by
    cases constructors with
    | nil =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [validateConstructors] using compiled)
        exact ⟨initial, .refl hwf hv, by simp, rfl⟩
    | cons pair rest =>
        rcases pair with ⟨name, layout⟩
        simp only [validateConstructors] at compiled
        obtain ⟨test, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨⟨⟩, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨tail, s4, h4, fin⟩ := bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        obtain ⟨a, e1, tb1⟩ := equalIndicator_complete h1 hwf hv
          (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using ht)
        have htestEq : test.denote a = if tag.denote initial = (index : F) then 1 else 0 := by
          have hm := equalIndicator_sound h1 e1.valid.constraints
          simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, e1.polynomial ht,
            sub_eq_zero] using hm
        have selB : (ArithExpr.mul enable test).inBounds s1.nextVar = true := by
          simp [Scalar.Circuit.ArithExpr.inBounds, e1.bound he, tb1]
        have hbTake : ∀ p ∈ payload.take layout.width, p.inBounds before.nextVar = true :=
          fun p h => hb p (List.mem_of_mem_take h)
        have hbDrop : ∀ p ∈ payload.drop layout.width, p.inBounds before.nextVar = true :=
          fun p h => hb p (List.mem_of_mem_drop h)
        have hAdm1 : (ArithExpr.mul enable test).denote a = 0 ∨
            MutAdmissible layout ((payload.take layout.width).map (ArithExpr.denote a)) := by
          rw [e1.words hbTake]
          rcases hadm with hz | hg
          · left; simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, e1.polynomial he, hz]
          · simp only [MutAdmissibleConstructors] at hg
            by_cases hsel : tag.denote initial = (index : F)
            · exact Or.inr (by simpa only [List.map_take] using (hg.1 hsel).1)
            · left; simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, htestEq, hsel]
        obtain ⟨b, e2⟩ := validate_complete h2 e1.layout e1.valid selB
          (fun p h => e1.bound (hbTake p h)) hAdm1
        have e12 := e1.trans e2
        have hPad : (ArithExpr.mul enable test).denote b = 0 ∨
            ∀ p ∈ payload.drop layout.width, p.denote b = 0 := by
          change ArithExpr.denote b (.mul enable test) = 0 ∨ _
          rw [e2.polynomial selB]
          rcases hadm with hz | hg
          · left; simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, e1.polynomial he, hz]
          · simp only [MutAdmissibleConstructors] at hg
            by_cases hsel : tag.denote initial = (index : F)
            · right
              intro p hp
              rw [e12.polynomial (hbDrop p hp)]
              exact (hg.1 hsel).2 _ (by rw [← List.map_drop]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
            · left; simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, htestEq, hsel]
        have e3 := zeroWords_complete h3 e2.layout e2.valid (e2.bound selB)
          (fun p h => e12.bound (hbDrop p h)) hPad
        have e123 := e12.trans e3
        have hTail : enable.denote b = 0 ∨ MutAdmissibleConstructors rest
            (tag.denote b) (payload.map (ArithExpr.denote b)) (index + 1) := by
          rw [e123.polynomial he, e123.polynomial ht, e123.words hb]
          exact hadm.imp_right fun hg => by simp only [MutAdmissibleConstructors] at hg; exact hg.2
        obtain ⟨c, e4, tb4, tEq4⟩ := validateConstructors_complete h4 e123.layout e123.valid
          (e123.bound he) (e123.bound ht) (fun p h => e123.bound (hb p h)) hTail
        have esuf := (e2.trans e3).trans e4
        refine ⟨c, e123.trans e4, ?_, ?_⟩
        · simpa using And.intro (esuf.bound tb1) tb4
        · simp only [List.map_cons, esuf.polynomial tb1, htestEq, tEq4, e123.polynomial ht,
            List.length_cons, mutTagTests]
  termination_by structural constructors
end

theorem validateValue_complete [Field F] [DecidableEq F] {decls : MutDeclarations}
    (tags : decls.tagsValid F = true) {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {wire : Symbolic F}
    {before after : BuildState F}
    (compiled : validateValue decls enable wire before = .ok ((), after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds before.nextVar = true) (hb : Bounded before.nextVar wire)
    (hdec : enable.denote initial = 0 ∨
      ∃ v, (wire.map (ArithExpr.denote initial)).decode decls = some v) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
  simp only [validateValue] at compiled
  obtain ⟨layout, _, h1, h2⟩ := bind_ok.mp compiled
  obtain ⟨hexp, rfl⟩ := getLayout_eq h1
  apply validate_complete h2 hwf hv he hb
  rcases hdec with hz | ⟨v, hd⟩
  · exact Or.inl hz
  · obtain ⟨_, _, other, hfound, hraw⟩ := MutWireValue.decode_spec hd
    simp only [MutWireValue.type_map, hexp, Except.ok.injEq] at hfound
    subst other
    exact Or.inr (mutLayout_decode_admissible (layout_tagSafe tags hexp) hraw)

theorem validateValues_complete [Field F] [DecidableEq F] {decls : MutDeclarations}
    (tags : decls.tagsValid F = true) {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {wires : List (Symbolic F)}
    {before after : BuildState F}
    (compiled : validateValues decls enable wires before = .ok ((), after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds before.nextVar = true)
    (hb : ∀ w ∈ wires, Bounded before.nextVar w)
    (hdec : enable.denote initial = 0 ∨
      ∀ w ∈ wires, ∃ v, (w.map (ArithExpr.denote initial)).decode decls = some v) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
  induction wires generalizing before initial with
  | nil =>
      obtain ⟨_, rfl⟩ := pure_ok.mp compiled
      exact ⟨initial, .refl hwf hv⟩
  | cons w ws ih =>
      simp only [validateValues] at compiled
      obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
      obtain ⟨a, e1⟩ := validateValue_complete tags h1 hwf hv he (hb w (by simp))
        (hdec.imp_right fun hall => hall w (by simp))
      obtain ⟨b, e2⟩ := ih h2 e1.layout e1.valid (e1.bound he)
        (fun u hu => (hb u (by simp [hu])).mono e1.increase)
        (by
          rcases hdec with hz | hall
          · exact Or.inl ((e1.polynomial he).trans hz)
          · right
            intro u hu
            obtain ⟨v, hv'⟩ := hall u (by simp [hu])
            exact ⟨v, e1.decoded_value (hb u (by simp [hu])) hv'⟩)
      exact ⟨b, e1.trans e2⟩

theorem validateValue_inactive [Field F] [DecidableEq F] {decls : MutDeclarations}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {wire : Symbolic F} {before after : BuildState F}
    (compiled : validateValue decls enable wire before = .ok ((), after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds before.nextVar = true) (hb : Bounded before.nextVar wire)
    (hz : enable.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
  simp only [validateValue] at compiled
  obtain ⟨layout, _, h1, h2⟩ := bind_ok.mp compiled
  obtain ⟨_, rfl⟩ := getLayout_eq h1
  exact validate_complete h2 hwf hv he hb (Or.inl hz)

theorem validateValues_inactive [Field F] [DecidableEq F] {decls : MutDeclarations}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable : ArithExpr F} {wires : List (Symbolic F)} {before after : BuildState F}
    (compiled : validateValues decls enable wires before = .ok ((), after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds before.nextVar = true)
    (hb : ∀ w ∈ wires, Bounded before.nextVar w) (hz : enable.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a := by
  induction wires generalizing before initial with
  | nil =>
      obtain ⟨_, rfl⟩ := pure_ok.mp compiled
      exact ⟨initial, .refl hwf hv⟩
  | cons w ws ih =>
      simp only [validateValues] at compiled
      obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
      obtain ⟨a, e1⟩ := validateValue_inactive h1 hwf hv he (hb w (by simp)) hz
      obtain ⟨b, e2⟩ := ih h2 e1.layout e1.valid (e1.bound he)
        (fun u hu => (hb u (by simp [hu])).mono e1.increase)
        ((e1.polynomial he).trans hz)
      exact ⟨b, e1.trans e2⟩

mutual
  theorem lowerPattern_complete [Field F] [DecidableEq F] {decls : MutDeclarations}
      {rom : MutWireROM F} {calls : MutMessage F → Prop}
      {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
      {pattern : MutPattern F} {wire : Symbolic F} {test : ArithExpr F} {bindings : Locals F}
      {before after : BuildState F}
      (compiled : lowerPattern decls pattern wire before = .ok ((test, bindings), after))
      {initial : Var → F} (hwf : before.WellFormed)
      (hv : before.Valid rom calls ramPred sliceInitPred initial)
      (hb : Bounded before.nextVar wire) :
      ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
        test.inBounds after.nextVar = true ∧ LocalsBounded after.nextVar bindings := by
    cases pattern with
    | wildcard =>
        obtain ⟨hEq, rfl⟩ := pure_ok.mp (by simpa only [lowerPattern] using compiled)
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨initial, .refl hwf hv, rfl, by simp [LocalsBounded]⟩
    | bind name =>
        obtain ⟨hEq, rfl⟩ := pure_ok.mp (by simpa only [lowerPattern] using compiled)
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨initial, .refl hwf hv, rfl, by simpa [LocalsBounded] using hb⟩
    | literal lit =>
        rcases wire with ⟨ty, ws⟩
        cases ty with
        | tuple _ | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at compiled
        | field =>
            cases ws with
            | nil => simp [lowerPattern] at compiled
            | cons w rest => cases rest with
              | cons => simp [lowerPattern] at compiled
              | nil =>
                  simp only [lowerPattern] at compiled
                  obtain ⟨ind, _, h1, fin⟩ := bind_ok.mp compiled
                  obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
                  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  obtain ⟨a, ext, tb⟩ := equalIndicator_complete h1 hwf hv
                    (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb w (by simp))
                  exact ⟨a, ext, tb, by simp [LocalsBounded]⟩
    | tuple pats =>
        rcases wire with ⟨ty, ws⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp [lowerPattern] at compiled
        | tuple tys =>
            simp only [lowerPattern] at compiled
            obtain ⟨wires, _, h1, h2⟩ := bind_ok.mp compiled
            obtain ⟨rfl, _, _, _⟩ := splitValues_spec h1
            exact lowerPatterns_complete h2 hwf hv (splitValues_bounded h1 hb)
    | construct name ctor pats =>
        simp only [lowerPattern] at compiled
        split at compiled
        · simp at compiled
        · cases hf : decls.findEnum? name with
          | none => simp [hf] at compiled
          | some defn =>
              simp only [hf] at compiled
              cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
              | none => simp [hi] at compiled
              | some constructor =>
                  simp only [hi] at compiled
                  rcases wire with ⟨ty, ws⟩
                  cases hp : MutLayout.enumParts defn.constructors.length (.const 0) ws with
                  | none => simp [hp] at compiled
                  | some pair =>
                      rcases pair with ⟨tag, payload⟩
                      simp only [hp] at compiled
                      obtain ⟨tagB, payB⟩ := enumParts_all hp (by rfl) hb
                      obtain ⟨layout, _, hl, r1⟩ := bind_ok.mp compiled
                      obtain ⟨_, rfl⟩ := getLayout_eq hl
                      obtain ⟨vals, s_mid, hs, r2⟩ := bind_ok.mp r1
                      obtain ⟨hEqB, _, _, _⟩ := splitValues_spec hs
                      subst s_mid
                      obtain ⟨tagTest, _, ht, r3⟩ := bind_ok.mp r2
                      obtain ⟨⟨pTest, pBinds⟩, _, hp2, fin⟩ := bind_ok.mp r3
                      obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
                      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                      obtain ⟨a, e1, tb1⟩ := equalIndicator_complete ht hwf hv
                        (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using tagB)
                      have valsB := splitValues_bounded hs (bound := before.nextVar)
                        (fun p h => payB p (List.mem_of_mem_take h))
                      obtain ⟨b, e2, tb2, lb2⟩ := lowerPatterns_complete hp2 e1.layout e1.valid
                        (fun w hw => (valsB w hw).mono e1.increase)
                      exact ⟨b, e1.trans e2,
                        by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e2.bound tb1, tb2],
                        lb2⟩
  termination_by sizeOf pattern

  theorem lowerPatterns_complete [Field F] [DecidableEq F] {decls : MutDeclarations}
      {rom : MutWireROM F} {calls : MutMessage F → Prop}
      {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
      {patterns : List (MutPattern F)} {wires : List (Symbolic F)}
      {test : ArithExpr F} {bindings : Locals F} {before after : BuildState F}
      (compiled : lowerPatterns decls patterns wires before = .ok ((test, bindings), after))
      {initial : Var → F} (hwf : before.WellFormed)
      (hv : before.Valid rom calls ramPred sliceInitPred initial)
      (hb : ∀ w ∈ wires, Bounded before.nextVar w) :
      ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
        test.inBounds after.nextVar = true ∧ LocalsBounded after.nextVar bindings := by
    cases patterns with
    | nil =>
        cases wires with
        | cons => simp [lowerPatterns] at compiled
        | nil =>
            obtain ⟨hEq, rfl⟩ := pure_ok.mp (by simpa only [lowerPatterns] using compiled)
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨initial, .refl hwf hv, rfl, by simp [LocalsBounded]⟩
    | cons pat pats =>
        cases wires with
        | nil => simp [lowerPatterns] at compiled
        | cons w ws =>
            simp only [lowerPatterns] at compiled
            obtain ⟨⟨t1, b1⟩, _, h1, r1⟩ := bind_ok.mp compiled
            obtain ⟨⟨t2, b2⟩, _, h2, fin⟩ := bind_ok.mp r1
            obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            obtain ⟨a, e1, tb1, lb1⟩ := lowerPattern_complete h1 hwf hv (hb w (by simp))
            obtain ⟨b, e2, tb2, lb2⟩ := lowerPatterns_complete h2 e1.layout e1.valid
              (fun u hu => (hb u (by simp [hu])).mono e1.increase)
            exact ⟨b, e1.trans e2,
              by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e2.bound tb1, tb2],
              localsBounded_append.mpr ⟨lb1.mono e2.increase, lb2⟩⟩
  termination_by sizeOf patterns
end

private theorem excludeHead_complete [Field F] {rom : MutWireROM F}
    {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (sel : ArithExpr F) (rest : List (ArithExpr F)) {before after : BuildState F}
    (compiled : (forIn rest PUnit.unit (fun other _ => do
      constrain (.mul sel other)
      pure (ForInStep.yield PUnit.unit)) : Build F PUnit) before = .ok (PUnit.unit, after))
    {a : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hs : sel.inBounds before.nextVar = true)
    (hr : ∀ o ∈ rest, o.inBounds before.nextVar = true)
    (hz : ∀ o ∈ rest, sel.denote a * o.denote a = 0) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  induction rest generalizing before with
  | nil =>
      have same : before = after := by
        simpa [List.forIn_nil, pure, StateT.pure, Except.pure] using compiled
      subst after
      exact .refl hwf hv
  | cons other rest ih =>
      simp only [List.forIn_cons, StateT.bind, bind, Except.bind,
        StateT.pure, pure, Except.pure, constrain_apply] at compiled
      have hb : (ArithExpr.mul sel other).inBounds before.nextVar = true := by
        simp [Scalar.Circuit.ArithExpr.inBounds, hs, hr other (by simp)]
      have ext := ih compiled (hwf.constrain hb) (hv.constrain (hz other (by simp))) hs
        (fun p h => hr p (by simp [h])) (fun p h => hz p (by simp [h]))
      exact ⟨ext.increase, ext.agree, ext.layout, ext.valid⟩

theorem excludePairs_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {selectors : List (ArithExpr F)} {before after : BuildState F}
    (compiled : excludePairs selectors before = .ok ((), after)) {a : Var → F}
    (hwf : before.WellFormed) (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : ∀ s ∈ selectors, s.inBounds before.nextVar = true)
    (hex : (selectors.map (ArithExpr.denote a)).Pairwise (fun x y => x * y = 0)) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  induction selectors generalizing before with
  | nil =>
      simp only [excludePairs, pure_ok, true_and] at compiled
      subst after
      exact .refl hwf hv
  | cons sel rest ih =>
      simp only [excludePairs] at compiled
      obtain ⟨⟨⟩, mid, h1, h2⟩ := bind_ok.mp compiled
      simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map] at hex
      have e1 := excludeHead_complete sel rest h1 hwf hv (hb sel (by simp))
        (fun p h => hb p (by simp [h])) hex.1
      have e2 := ih h2 e1.layout e1.valid (fun p h => e1.bound (hb p (by simp [h]))) hex.2
      exact e1.trans e2

theorem sum_complete [Field F] {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {selectors : List (ArithExpr F)} {enable : ArithExpr F}
    {before after : BuildState F}
    (compiled : constrain (.sub (selectors.foldl ArithExpr.add (.const 0)) enable) before =
      .ok ((), after))
    {a : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred a)
    (hb : ∀ s ∈ selectors, s.inBounds before.nextVar = true)
    (he : enable.inBounds before.nextVar = true)
    (hsum : (selectors.map (ArithExpr.denote a)).sum = enable.denote a) :
    Extension rom calls ramPred sliceInitPred before after a a := by
  apply constrain_complete compiled hwf hv
  · simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      Scalar.Circuit.Compiler.foldl_add_inBounds (initial := .const (0 : F)) rfl hb, he]
  · simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
      Scalar.Circuit.ArithExpr.denote_foldl_add, zero_add, sub_eq_zero]
    exact hsum

/-- Witness helper for the 3-limb 48-bit timestamp check block shared by `read`, `write`,
`sliceRead`, and `sliceWrite`: allocates `tPrev, l0, l1, l2`, constrains `boolean enable`,
runs `validateValue`, constrains `guarded enable (tsDiffPoly curTs (.var tPrev) l0 l1 l2)`,
and emits `TsRangeCheck`. -/
theorem tsCheckBlock_inactive [Field F] [DecidableEq F] {decls : MutDeclarations}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable curTs : ArithExpr F} {valSym : Symbolic F}
    {tPrev l0 l1 l2 : Var} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : BuildState F}
    (h1 : fresh s0 = .ok (tPrev, s1))
    (h2 : fresh s1 = .ok (l0, s2))
    (h3 : fresh s2 = .ok (l1, s3))
    (h4 : fresh s3 = .ok (l2, s4))
    (h5 : boolean enable s4 = .ok ((), s5))
    (h6 : validateValue decls enable valSym s5 = .ok ((), s6))
    (h7 : guarded enable (tsDiffPoly curTs (.var tPrev) l0 l1 l2) s6 = .ok ((), s7))
    (h8 : emitTsCheck ⟨curTs, .var tPrev, [l0, l1, l2], enable⟩ s7 = .ok ((), s8))
    {initial : Var → F} (hwf : s0.WellFormed)
    (hv : s0.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds s0.nextVar = true) (ht : curTs.inBounds s0.nextVar = true)
    (hval : Bounded s0.nextVar valSym) (hz : enable.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred s0 s8 initial a ∧
      tPrev < s8.nextVar := by
  obtain ⟨a1, e1, btP, _⟩ := fresh_complete h1 hwf hv 0
  obtain ⟨a2, e2, bl0, _⟩ := fresh_complete h2 e1.layout e1.valid 0
  obtain ⟨a3, e3, bl1, _⟩ := fresh_complete h3 e2.layout e2.valid 0
  obtain ⟨a4, e4, bl2, _⟩ := fresh_complete h4 e3.layout e3.valid 0
  have e14 := ((e1.trans e2).trans e3).trans e4
  have hz4 : enable.denote a4 = 0 := (e14.polynomial he).trans hz
  have e5 := boolean_complete h5 e4.layout e4.valid (e14.bound he) (Or.inl hz4)
  have e15 := e14.trans e5
  obtain ⟨a6, e6⟩ := validateValue_inactive h6 e5.layout e5.valid (e15.bound he)
    (hval.mono e15.increase) ((e15.polynomial he).trans hz)
  have e16 := e15.trans e6
  have btP6 : tPrev < s6.nextVar := lt_of_lt_of_le btP (((((e2.trans e3).trans e4).trans e5).trans e6).increase)
  have bl06 : l0 < s6.nextVar := lt_of_lt_of_le bl0 ((((e3.trans e4).trans e5).trans e6).increase)
  have bl16 : l1 < s6.nextVar := lt_of_lt_of_le bl1 (((e4.trans e5).trans e6).increase)
  have bl26 : l2 < s6.nextVar := lt_of_lt_of_le bl2 ((e5.trans e6).increase)
  have hdiffB : (tsDiffPoly curTs (.var tPrev) l0 l1 l2).inBounds s6.nextVar = true := by
    simp [tsDiffPoly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      e16.bound ht, btP6, bl06, bl16, bl26]
  have e7 := guarded_complete h7 e6.layout e6.valid (e16.bound he) hdiffB
    (Or.inl ((e16.polynomial he).trans hz))
  have e17 := e16.trans e7
  have hchkB : (TsRangeCheck.mk curTs (.var tPrev) [l0, l1, l2] enable).inBounds s7.nextVar = true := by
    simp [TsRangeCheck.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      e17.bound ht, e17.bound he, lt_of_lt_of_le btP6 e7.increase,
      lt_of_lt_of_le bl06 e7.increase, lt_of_lt_of_le bl16 e7.increase,
      lt_of_lt_of_le bl26 e7.increase]
  have e8 := emitTsCheck_complete h8 e7.layout e7.valid hchkB (by
    intro hact
    have h0 := (e17.polynomial he).trans hz
    exact (zero_ne_one (h0.symm.trans hact)).elim)
  exact ⟨a6, e17.trans e8, lt_of_lt_of_le btP6 (e7.trans e8).increase⟩

theorem tsCheckBlock_active [Field F] [DecidableEq F] {decls : MutDeclarations}
    (tags : decls.tagsValid F = true)
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {enable curTs : ArithExpr F} {valSym : Symbolic F}
    {tPrev l0 l1 l2 : Var} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : BuildState F}
    (h1 : fresh s0 = .ok (tPrev, s1))
    (h2 : fresh s1 = .ok (l0, s2))
    (h3 : fresh s2 = .ok (l1, s3))
    (h4 : fresh s3 = .ok (l2, s4))
    (h5 : boolean enable s4 = .ok ((), s5))
    (h6 : validateValue decls enable valSym s5 = .ok ((), s6))
    (h7 : guarded enable (tsDiffPoly curTs (.var tPrev) l0 l1 l2) s6 = .ok ((), s7))
    (h8 : emitTsCheck ⟨curTs, .var tPrev, [l0, l1, l2], enable⟩ s7 = .ok ((), s8))
    {initial : Var → F} (hwf : s0.WellFormed)
    (hv : s0.Valid rom calls ramPred sliceInitPred initial)
    (he : enable.inBounds s0.nextVar = true) (ht : curTs.inBounds s0.nextVar = true)
    (hval : Bounded s0.nextVar valSym)
    (hact : enable.denote initial = 1)
    {val : MutValue F} (hdec : (valSym.map (ArithExpr.denote initial)).decode decls = some val)
    {prevN curN : Nat} (hcur : curTs.denote initial = (curN : F))
    (hlt : prevN < curN) (hsmall : curN - prevN - 1 < 2 ^ 48) :
    ∃ a, Extension rom calls ramPred sliceInitPred s0 s8 initial a ∧
      tPrev < s8.nextVar ∧ a tPrev = (prevN : F) := by
  let d := curN - prevN - 1
  obtain ⟨a1, e1, btP, ha1⟩ := fresh_complete h1 hwf hv (prevN : F)
  obtain ⟨a2, e2, bl0, ha2⟩ := fresh_complete h2 e1.layout e1.valid ((d % 2 ^ 16 : Nat) : F)
  obtain ⟨a3, e3, bl1, ha3⟩ := fresh_complete h3 e2.layout e2.valid (((d / 2 ^ 16) % 2 ^ 16 : Nat) : F)
  obtain ⟨a4, e4, bl2, ha4⟩ := fresh_complete h4 e3.layout e3.valid ((d / 2 ^ 32 : Nat) : F)
  have e14 := ((e1.trans e2).trans e3).trans e4
  have e5 := boolean_complete h5 e4.layout e4.valid (e14.bound he)
    (Or.inr ((e14.polynomial he).trans hact))
  have e15 := e14.trans e5
  obtain ⟨a6, e6⟩ := validateValue_complete tags h6 e5.layout e5.valid (e15.bound he)
    (hval.mono e15.increase) (Or.inr ⟨val, e15.decoded_value hval hdec⟩)
  have e16 := e15.trans e6
  have e26 := (((e2.trans e3).trans e4).trans e5).trans e6
  have e36 := ((e3.trans e4).trans e5).trans e6
  have e46 := (e4.trans e5).trans e6
  have e56 := e5.trans e6
  have btP6 : tPrev < s6.nextVar := lt_of_lt_of_le btP e26.increase
  have bl06 : l0 < s6.nextVar := lt_of_lt_of_le bl0 e36.increase
  have bl16 : l1 < s6.nextVar := lt_of_lt_of_le bl1 e46.increase
  have bl26 : l2 < s6.nextVar := lt_of_lt_of_le bl2 e56.increase
  have hcur6 : curTs.denote a6 = (curN : F) := (e16.polynomial ht).trans hcur
  have htP6 : a6 tPrev = (prevN : F) := (e26.agree tPrev btP).trans ha1
  have hl06 : a6 l0 = ((d % 2 ^ 16 : Nat) : F) := (e36.agree l0 bl0).trans ha2
  have hl16 : a6 l1 = (((d / 2 ^ 16) % 2 ^ 16 : Nat) : F) := (e46.agree l1 bl1).trans ha3
  have hl26 : a6 l2 = ((d / 2 ^ 32 : Nat) : F) := (e56.agree l2 bl2).trans ha4
  have hchkValid : (TsRangeCheck.mk curTs (.var tPrev) [l0, l1, l2] enable).Valid a6 :=
    TsRangeCheck.valid_of_nat_diff rfl hcur6 htP6 hlt hsmall hl06 hl16 hl26
  have hdiffB : (tsDiffPoly curTs (.var tPrev) l0 l1 l2).inBounds s6.nextVar = true := by
    simp [tsDiffPoly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      e16.bound ht, btP6, bl06, bl16, bl26]
  have hdiffZero : (tsDiffPoly curTs (.var tPrev) l0 l1 l2).denote a6 = 0 := by
    have heq := (hchkValid ((e16.polynomial he).trans hact)).2
    change curTs.denote a6 - a6 tPrev - 1 -
      (a6 l0 + ((2 ^ 16 : Nat) : F) * a6 l1 + ((2 ^ 32 : Nat) : F) * a6 l2) = 0
    exact sub_eq_zero.mpr heq
  have e7 := guarded_complete h7 e6.layout e6.valid (e16.bound he) hdiffB (Or.inr hdiffZero)
  have e17 := e16.trans e7
  have hchkB : (TsRangeCheck.mk curTs (.var tPrev) [l0, l1, l2] enable).inBounds s7.nextVar = true := by
    simp [TsRangeCheck.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      e17.bound ht, e17.bound he, lt_of_lt_of_le btP6 e7.increase,
      lt_of_lt_of_le bl06 e7.increase, lt_of_lt_of_le bl16 e7.increase,
      lt_of_lt_of_le bl26 e7.increase]
  have e8 := emitTsCheck_complete h8 e7.layout e7.valid hchkB hchkValid
  exact ⟨a6, e17.trans e8, lt_of_lt_of_le btP6 (e7.trans e8).increase, htP6⟩

/-! ### Inactive Expression Witness Construction (`lowerExpr_inactive`) -/

private def LowerExprInactiveP [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Lowered F}
    {before after : BuildState F},
    sizeOf expr ≤ n →
    lowerExpr program function isMutable locals enable curTs expr before = .ok (res, after) →
    ∀ {initial : Var → F}, before.WellFormed →
    before.Valid rom calls ramPred sliceInitPred initial →
    LocalsBounded before.nextVar locals →
    enable.inBounds before.nextVar = true →
    curTs.inBounds before.nextVar = true →
    enable.denote initial = 0 →
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      Bounded after.nextVar res.value ∧
      res.nextTs.inBounds after.nextVar = true

private def LowerArgsInactiveP [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : BuildState F},
    sizeOf args ≤ n →
    lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after) →
    ∀ {initial : Var → F}, before.WellFormed →
    before.Valid rom calls ramPred sliceInitPred initial →
    LocalsBounded before.nextVar locals →
    enable.inBounds before.nextVar = true →
    curTs.inBounds before.nextVar = true →
    enable.denote initial = 0 →
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ v ∈ vals, Bounded after.nextVar v) ∧
      nextTs.inBounds after.nextVar = true

private def LowerArmsInactiveP [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Locals F}
    {scrutinee : Symbolic F} {scrutTs : ArithExpr F} {result : Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : BuildState F},
    sizeOf arms ≤ n →
    lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after) →
    ∀ {initial : Var → F}, before.WellFormed →
    before.Valid rom calls ramPred sliceInitPred initial →
    LocalsBounded before.nextVar locals →
    Bounded before.nextVar scrutinee →
    scrutTs.inBounds before.nextVar = true →
    Bounded before.nextVar result →
    (∀ tJ, tJoinOpt = some tJ → tJ.inBounds before.nextVar = true) →
    remaining.inBounds before.nextVar = true →
    remaining.denote initial = 0 →
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ s ∈ armInfo.map Prod.fst, s.inBounds after.nextVar = true) ∧
      (∀ s ∈ armInfo.map Prod.fst, s.denote a = 0)

private theorem lowerExpr_inactive_step [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {n : Nat}
    (ihExpr : LowerExprInactiveP program rom calls ramPred sliceInitPred n)
    (ihArgs : LowerArgsInactiveP program rom calls ramPred sliceInitPred n)
    (ihArms : LowerArmsInactiveP program rom calls ramPred sliceInitPred n) :
    LowerExprInactiveP program rom calls ramPred sliceInitPred (n + 1) := by
  intro function isMutable locals enable curTs expr res before after hsz compiled
    initial hwf hv hlb he ht hinact
  cases expr with
  | literal _ =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled)
      exact ⟨initial, .refl hwf hv, bounded_field.mpr rfl, ht⟩
  | var name =>
      cases hf : locals.find? (·.1 == name) with
      | none => simp [lowerExpr, hf] at compiled
      | some pair =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr, hf] using compiled)
          exact ⟨initial, .refl hwf hv, hlb _ (List.mem_of_find?_eq_some hf), ht⟩
  | tuple items =>
      simp only [lowerExpr] at compiled
      obtain ⟨⟨vals, ts', evs⟩, _, h1, fin⟩ := bind_ok.mp compiled
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      obtain ⟨a, ext, bs, bt⟩ := ihArgs (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      exact ⟨a, ext, bounded_tuple.mpr bs, bt⟩
  | construct name ctor args =>
      cases hf : program.enums.findEnum? name with
      | none => simp [lowerExpr, hf] at compiled
      | some defn =>
          cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
          | none => simp [lowerExpr, hf, hi] at compiled
          | some _ =>
              simp only [lowerExpr, hf, hi] at compiled
              obtain ⟨⟨vals, ts', evs⟩, _, h1, r1⟩ := bind_ok.mp compiled
              split at r1
              · simp at r1
              · obtain ⟨_, _, hl, r2⟩ := bind_ok.mp r1
                obtain ⟨_, rfl⟩ := getLayout_eq hl
                split at r2
                · simp at r2
                · obtain ⟨rfl, rfl⟩ := pure_ok.mp r2
                  obtain ⟨a, ext, bs, bt⟩ := ihArgs (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                  refine ⟨a, ext, ?_, bt⟩
                  unfold Bounded
                  refine enumWords_all _ _ _ rfl ?_
                  intro p hp
                  simp only [List.mem_append] at hp
                  rcases hp with hp | hp
                  · obtain ⟨w, hw, hl'⟩ := List.mem_flatMap.mp hp
                    exact bs w hw p hl'
                  · have h0 := List.eq_of_mem_replicate hp
                    subst p; rfl
  | project e idx =>
      simp only [lowerExpr] at compiled
      obtain ⟨v, _, h1, r1⟩ := bind_ok.mp compiled
      rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | tuple tys =>
          dsimp only at r1
          obtain ⟨items, _, hs, r2⟩ := bind_ok.mp r1
          obtain ⟨rfl, _, _, _⟩ := splitValues_spec hs
          cases hp : items[idx]? with
          | none => simp [hp] at r2
          | some proj =>
              obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [hp] using r2)
              obtain ⟨a, ext, bv, bt⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
              exact ⟨a, ext, splitValues_bounded hs bv proj (List.mem_of_getElem? hp), bt⟩
  | letValue pat val body =>
      simp only [lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨⟨test, patBinds⟩, s2, h2, r2⟩ := bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
      obtain ⟨bRes, s4, h4, fin⟩ := bind_ok.mp r3
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      obtain ⟨b, e2, tb2, lb2⟩ := lowerPattern_complete h2 e1.layout e1.valid bv1
      have e12 := e1.trans e2
      have e3 := guarded_complete h3 e2.layout e2.valid (e12.bound he)
        (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using tb2)
        (Or.inl ((e12.polynomial he).trans hinact))
      have e13 := e12.trans e3
      obtain ⟨c, e4, bv4, bt4⟩ := ihExpr (by simp at hsz; omega) h4 e3.layout e3.valid
        (localsBounded_append.mpr ⟨lb2.mono e3.increase, hlb.mono e13.increase⟩)
        (e13.bound he) ((e2.trans e3).bound bt1) ((e13.polynomial he).trans hinact)
      exact ⟨c, e13.trans e4, bv4, bt4⟩
  | store operand =>
      simp only [lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨addr, s2, h2, r2⟩ := bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
      obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      obtain ⟨b, e2, baddr, _⟩ := fresh_complete h2 e1.layout e1.valid 0
      have e12 := e1.trans e2
      have e3 := boolean_complete h3 e2.layout e2.valid (e12.bound he)
        (Or.inl ((e12.polynomial he).trans hinact))
      have e13 := e12.trans e3
      obtain ⟨c, e4⟩ := validateValue_inactive h4 e3.layout e3.valid (e13.bound he)
        (bv1.mono (e2.trans e3).increase) ((e13.polynomial he).trans hinact)
      have e14 := e13.trans e4
      have ab : (ArithExpr.var addr : ArithExpr F).inBounds s2.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using baddr
      have e5 := requireCell_complete h5 e4.layout e4.valid (e14.bound he)
        ((e3.trans e4).bound ab) (bv1.mono ((e2.trans e3).trans e4).increase) (by
          intro hact; exact (zero_ne_one (((e14.polynomial he).trans hinact).symm.trans hact)).elim)
      have e25 := ((e2.trans e3).trans e4).trans e5
      exact ⟨c, e14.trans e5, by simpa only [bounded_ptr] using ((e3.trans e4).trans e5).bound ab,
        e25.bound bt1⟩
  | load operand =>
      simp only [lowerExpr] at compiled
      obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
      rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | ptr target =>
          cases ws with
          | nil => simp at r1
          | cons addr ws => cases ws with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨resV, s2, h2, r2⟩ := bind_ok.mp r1
                obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
                obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
                obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
                obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                obtain ⟨b, e2, bres⟩ := freshValue_zero_complete h2 e1.layout e1.valid
                have e12 := e1.trans e2
                have e3 := boolean_complete h3 e2.layout e2.valid (e12.bound he)
                  (Or.inl ((e12.polynomial he).trans hinact))
                have e13 := e12.trans e3
                obtain ⟨c, e4⟩ := validateValue_inactive h4 e3.layout e3.valid (e13.bound he)
                  (bres.mono e3.increase) ((e13.polynomial he).trans hinact)
                have e14 := e13.trans e4
                have e5 := requireCell_complete h5 e4.layout e4.valid (e14.bound he)
                  (((e2.trans e3).trans e4).bound (bv1 addr (by simp)))
                  (bres.mono (e3.trans e4).increase) (by
                    intro hact; exact (zero_ne_one (((e14.polynomial he).trans hinact).symm.trans hact)).elim)
                have e25 := ((e2.trans e3).trans e4).trans e5
                exact ⟨c, e14.trans e5, bres.mono ((e3.trans e4).trans e5).increase, e25.bound bt1⟩
  | alloc operand =>
      simp only [lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨vRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨addr, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨⟨⟩, s5, h5, fin⟩ := bind_ok.mp r4
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
        obtain ⟨b, e2, baddr, _⟩ := fresh_complete h2 e1.layout e1.valid 0
        have e12 := e1.trans e2
        have e3 := boolean_complete h3 e2.layout e2.valid (e12.bound he)
          (Or.inl ((e12.polynomial he).trans hinact))
        have e13 := e12.trans e3
        obtain ⟨c, e4⟩ := validateValue_inactive h4 e3.layout e3.valid (e13.bound he)
          (bv1.mono (e2.trans e3).increase) ((e13.polynomial he).trans hinact)
        have e14 := e13.trans e4
        have e24 := (e2.trans e3).trans e4
        have ab : (ArithExpr.var addr : ArithExpr F).inBounds s2.nextVar = true := by
          simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using baddr
        have hopB : (RamOp.mk .alloc vRes.value.words.length (.var addr) (.const 0) vRes.nextTs
            ⟨vRes.value.type, []⟩ vRes.value enable).inBounds s4.nextVar = true := by
          simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le baddr (e3.trans e4).increase, e24.bound bt1, e14.bound he,
            List.all_eq_true]
          exact bv1.mono e24.increase
        have e5 := emitRamOp_complete h5 e4.layout e4.valid hopB (by
          intro hact; exact (zero_ne_one (((e14.polynomial he).trans hinact).symm.trans hact)).elim)
        have e25 := e24.trans e5
        exact ⟨c, e14.trans e5, by simpa only [bounded_mutPtr] using ((e3.trans e4).trans e5).bound ab,
          by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e25.bound bt1]⟩
  | read operand =>
      simp only [lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨val, s2, h2, r2⟩ := bind_ok.mp r1
                  obtain ⟨tPrev, s3, h3, r3⟩ := bind_ok.mp r2
                  obtain ⟨l0, s4, h4, r4⟩ := bind_ok.mp r3
                  obtain ⟨l1, s5, h5, r5⟩ := bind_ok.mp r4
                  obtain ⟨l2, s6, h6, r6⟩ := bind_ok.mp r5
                  obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                  obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
                  obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
                  obtain ⟨⟨⟩, s11, h11, fin⟩ := bind_ok.mp r10
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                  obtain ⟨b, e2, bval⟩ := freshValue_zero_complete h2 e1.layout e1.valid
                  have e12 := e1.trans e2
                  obtain ⟨c, e310, btP⟩ := tsCheckBlock_inactive h3 h4 h5 h6 h7 h8 h9 h10
                    e2.layout e2.valid (e12.bound he) (e2.bound bt1) bval
                    ((e12.polynomial he).trans hinact)
                  have e110 := e12.trans e310
                  have e210 := e2.trans e310
                  have hopB : (RamOp.mk .read val.words.length addr (.var tPrev) ts
                      (val.map ArithExpr.var) (val.map ArithExpr.var) enable).inBounds s10.nextVar = true := by
                    simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      e210.bound (bv1 addr (by simp)), btP, e210.bound bt1, e110.bound he,
                      List.all_eq_true]
                    intro v hv'
                    have h := (bval.mono e310.increase) (.var v) (by simp [hv'])
                    simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                  have e11 := emitRamOp_complete h11 e310.layout e310.valid hopB (by
                    intro hact; exact (zero_ne_one (((e110.polynomial he).trans hinact).symm.trans hact)).elim)
                  exact ⟨c, e110.trans e11, bval.mono (e310.trans e11).increase,
                    by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      (e210.trans e11).bound bt1]⟩
  | write ptrExpr valExpr =>
      simp only [lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨pRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨vRes, s2, h2, r2⟩ := bind_ok.mp r1
                  split at r2
                  · simp at r2
                  · obtain ⟨oldVal, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨tPrev, s4, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨l0, s5, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨l1, s6, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨l2, s7, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, fin⟩ := bind_ok.mp r11
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                    obtain ⟨b, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                      (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
                    obtain ⟨c, e3, bold⟩ := freshValue_zero_complete h3 e2.layout e2.valid
                    have e13 := (e1.trans e2).trans e3
                    obtain ⟨d, e411, btP⟩ := tsCheckBlock_inactive h4 h5 h6 h7 h8 h9 h10 h11
                      e3.layout e3.valid (e13.bound he) (e3.bound bt2) (bv2.mono e3.increase)
                      ((e13.polynomial he).trans hinact)
                    have e111 := e13.trans e411
                    have e211 := (e2.trans e3).trans e411
                    have e311 := e3.trans e411
                    have hopB : (RamOp.mk .write vRes.value.words.length addr (.var tPrev) vRes.nextTs
                        (oldVal.map ArithExpr.var) vRes.value enable).inBounds s11.nextVar = true := by
                      simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e211.bound (bv1 addr (by simp)), btP, e311.bound bt2, e111.bound he,
                        List.all_eq_true]
                      refine ⟨fun v hv' => ?_, bv2.mono e311.increase⟩
                      have h := (bold.mono e411.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                    have e12 := emitRamOp_complete h12 e411.layout e411.valid hopB (by
                      intro hact; exact (zero_ne_one (((e111.polynomial he).trans hinact).symm.trans hact)).elim)
                    exact ⟨d, e111.trans e12, bounded_tuple.mpr (by simp),
                      by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        (e311.trans e12).bound bt2]⟩
  | allocSlice initExpr lenExpr =>
      simp only [lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨iRes, s1, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨lRes, s2, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨lenField, s3, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨hlenVal, rfl⟩ := asField_ok h3
        obtain ⟨isZeroVar, s4, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨nonEmptyVar, s5, h5, r5⟩ := bind_ok.mp r4
        obtain ⟨invLenVar, s6, h6, r6⟩ := bind_ok.mp r5
        obtain ⟨baseVar, s7, h7, r7⟩ := bind_ok.mp r6
        obtain ⟨tAfterVar, s8, h8, r8⟩ := bind_ok.mp r7
        obtain ⟨⟨⟩, s9, h9, r9⟩ := bind_ok.mp r8
        obtain ⟨⟨⟩, s10, h10, r10⟩ := bind_ok.mp r9
        obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
        obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
        obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
        obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
        obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
        obtain ⟨⟨⟩, s16, h16, r16⟩ := bind_ok.mp r15
        obtain ⟨⟨⟩, s17, h17, r17⟩ := bind_ok.mp r16
        obtain ⟨⟨⟩, s18, h18, r18⟩ := bind_ok.mp r17
        obtain ⟨⟨⟩, s19, h19, fin⟩ := bind_ok.mp r18
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        obtain ⟨a1, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
        obtain ⟨a2, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
          (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
        rw [hlenVal, bounded_field] at bv2
        obtain ⟨a4, e4, bIz, haIz⟩ := fresh_complete h4 e2.layout e2.valid 0
        obtain ⟨a5, e5, bNe, haNe⟩ := fresh_complete h5 e4.layout e4.valid 0
        obtain ⟨a6, e6, bInv, _⟩ := fresh_complete h6 e5.layout e5.valid 0
        obtain ⟨a7, e7, bBase, haBase⟩ := fresh_complete h7 e6.layout e6.valid 0
        obtain ⟨a8, e8, bTA, _⟩ := fresh_complete h8 e7.layout e7.valid 0
        have e48 := (((e4.trans e5).trans e6).trans e7).trans e8
        have e58 := ((e5.trans e6).trans e7).trans e8
        have e68 := (e6.trans e7).trans e8
        have e78 := e7.trans e8
        have e18 := (e1.trans e2).trans e48
        have e28 := e2.trans e48
        have hz8 : enable.denote a8 = 0 := (e18.polynomial he).trans hinact
        have e9 := boolean_complete h9 e8.layout e8.valid (e18.bound he) (Or.inl hz8)
        have e19 := e18.trans e9
        obtain ⟨a10, e10⟩ := validateValue_inactive h10 e9.layout e9.valid (e19.bound he)
          (bv1.mono (e28.trans e9).increase) ((e19.polynomial he).trans hinact)
        have e1_10 := e19.trans e10
        have e4_10 := (e48.trans e9).trans e10
        have e5_10 := (e58.trans e9).trans e10
        have e6_10 := (e68.trans e9).trans e10
        have e7_10 := (e78.trans e9).trans e10
        have e8_10 := (e8.trans e9).trans e10
        have e9_10 := e9.trans e10
        have hz10 : enable.denote a10 = 0 := (e1_10.polynomial he).trans hinact
        have hIz10 : a10 isZeroVar = 0 := (e5_10.agree isZeroVar bIz).trans haIz
        have hNe10 : a10 nonEmptyVar = 0 := (e6_10.agree nonEmptyVar bNe).trans haNe
        have hBase10 : a10 baseVar = 0 := (e8_10.agree baseVar bBase).trans haBase
        have bIz10 : isZeroVar < s10.nextVar := lt_of_lt_of_le bIz e5_10.increase
        have bNe10 : nonEmptyVar < s10.nextVar := lt_of_lt_of_le bNe e6_10.increase
        have bInv10 : invLenVar < s10.nextVar := lt_of_lt_of_le bInv e7_10.increase
        have bBase10 : baseVar < s10.nextVar := lt_of_lt_of_le bBase e8_10.increase
        have bTA10 : tAfterVar < s10.nextVar := lt_of_lt_of_le bTA e9_10.increase
        have e11 := boolean_complete h11 e10.layout e10.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, bIz10]) (Or.inl hIz10)
        have e12 := guarded_complete h12 e11.layout e11.valid
          ((e1_10.trans e11).bound he)
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bIz10 e11.increase, (e4_10.trans e11).bound bv2])
          (Or.inl hz10)
        have e13 := constrain_complete h13 e12.layout e12.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 (e11.trans e12).increase,
            (e1_10.trans (e11.trans e12)).bound he,
            lt_of_lt_of_le bIz10 (e11.trans e12).increase])
          (by change a10 nonEmptyVar - enable.denote a10 * (1 - a10 isZeroVar) = 0
              simp [hNe10, hz10])
        have e14 := boolean_complete h14 e13.layout e13.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 ((e11.trans e12).trans e13).increase])
          (Or.inl hNe10)
        have e11_14 := ((e11.trans e12).trans e13).trans e14
        have e15 := constrain_complete h15 e14.layout e14.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 e11_14.increase, (e4_10.trans e11_14).bound bv2,
            lt_of_lt_of_le bInv10 e11_14.increase])
          (by change a10 nonEmptyVar * (1 - lenField.denote a10 * a10 invLenVar) = 0
              simp [hNe10])
        have e11_15 := e11_14.trans e15
        have e16 := constrain_complete h16 e15.layout e15.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            (e1_10.trans e11_15).bound he, lt_of_lt_of_le bNe10 e11_15.increase,
            lt_of_lt_of_le bBase10 e11_15.increase])
          (by change (enable.denote a10 - a10 nonEmptyVar) * a10 baseVar = 0
              simp [hz10, hNe10])
        have e11_16 := e11_15.trans e16
        have e17 := constrain_complete h17 e16.layout e16.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            (e1_10.trans e11_16).bound he, lt_of_lt_of_le bNe10 e11_16.increase,
            lt_of_lt_of_le bTA10 e11_16.increase, (e4_10.trans e11_16).bound bt2])
          (by change (enable.denote a10 - a10 nonEmptyVar) *
                (a10 tAfterVar - lRes.nextTs.denote a10) = 0
              simp [hz10, hNe10])
        have e11_17 := e11_16.trans e17
        have e18' := constrain_complete h18 e17.layout e17.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 e11_17.increase, lt_of_lt_of_le bTA10 e11_17.increase,
            (e4_10.trans e11_17).bound bt2, (e4_10.trans e11_17).bound bv2])
          (by change a10 nonEmptyVar * (a10 tAfterVar - lRes.nextTs.denote a10 - lenField.denote a10) = 0
              simp [hNe10])
        have e11_18 := e11_17.trans e18'
        have hopB : (SliceInitOp.mk iRes.value.words.length lRes.nextTs lenField iRes.value
            (.var baseVar) (.var tAfterVar) (.var nonEmptyVar)).inBounds s18.nextVar = true := by
          simp [SliceInitOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            (e4_10.trans e11_18).bound bt2, (e4_10.trans e11_18).bound bv2,
            lt_of_lt_of_le bBase10 e11_18.increase, lt_of_lt_of_le bTA10 e11_18.increase,
            lt_of_lt_of_le bNe10 e11_18.increase, List.all_eq_true]
          exact bv1.mono ((e2.trans e4_10).trans e11_18).increase
        have e19' := emitSliceInit_complete h19 e18'.layout e18'.valid hopB (by
          intro hact; exact (zero_ne_one (hNe10.symm.trans hact)).elim)
        have e11_19 := e11_18.trans e19'
        exact ⟨a10, e1_10.trans e11_19,
          bounded_mutSlice.mpr ⟨by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bBase10 e11_19.increase], (e4_10.trans e11_19).bound bv2⟩,
          by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bTA10 e11_19.increase]⟩
  | sliceLen sliceExpr =>
      simp only [lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target =>
          cases ws with
          | nil => simp at r1
          | cons base ws => cases ws with
            | nil => simp at r1
            | cons len ws => cases ws with
              | cons => simp at r1
              | nil =>
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [] using r1)
                  obtain ⟨a, ext, bv, bt⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                  exact ⟨a, ext, bounded_field.mpr (bv len (by simp)), bt⟩
  | sliceRead sliceExpr idxExpr =>
      simp only [lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨idx, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := asField_ok h3
                    obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨⟨⟩, s5, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨val, s6, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨tPrev, s7, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨l0, s8, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨l1, s9, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨l2, s10, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, r11⟩ := bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                    obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                    obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                    obtain ⟨⟨⟩, s15, h15, fin⟩ := bind_ok.mp r14
                    obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                    obtain ⟨a1, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                    obtain ⟨a2, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                      (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
                    rw [hidxVal, bounded_field] at bv2
                    have e12 := e1.trans e2
                    obtain ⟨a4, e4⟩ := emitRange48_inactive h4 e2.layout e2.valid
                      (e12.bound he) bv2 ((e12.polynomial he).trans hinact)
                    have e14 := e12.trans e4
                    have hremB : (ArithExpr.sub (.sub len (.const 1)) idx).inBounds s4.nextVar = true := by
                      simp [Scalar.Circuit.ArithExpr.inBounds,
                        (e2.trans e4).bound (bv1 len (by simp)), e4.bound bv2]
                    obtain ⟨a5, e5⟩ := emitRange48_inactive h5 e4.layout e4.valid
                      (e14.bound he) hremB ((e14.polynomial he).trans hinact)
                    have e15 := e14.trans e5
                    obtain ⟨a6, e6, bval⟩ := freshValue_zero_complete h6 e5.layout e5.valid
                    have e16 := e15.trans e6
                    have e46 := (e4.trans e5).trans e6
                    obtain ⟨a14, e7_14, btP⟩ := tsCheckBlock_inactive h7 h8 h9 h10 h11 h12 h13 h14
                      e6.layout e6.valid (e16.bound he) (e46.bound bt2) bval
                      ((e16.polynomial he).trans hinact)
                    have e1_14 := e16.trans e7_14
                    have e4_14 := e46.trans e7_14
                    have e2_14 := e2.trans e4_14
                    have hopB : (RamOp.mk .read val.words.length (.add base idx) (.var tPrev)
                        iRes.nextTs (val.map ArithExpr.var) (val.map ArithExpr.var) enable).inBounds
                        s14.nextVar = true := by
                      simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e2_14.bound (bv1 base (by simp)), e4_14.bound bv2, btP, e4_14.bound bt2,
                        e1_14.bound he, List.all_eq_true]
                      intro v hv'
                      have h := (bval.mono e7_14.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                    have e15' := emitRamOp_complete h15 e7_14.layout e7_14.valid hopB (by
                      intro hact; exact (zero_ne_one (((e1_14.polynomial he).trans hinact).symm.trans hact)).elim)
                    exact ⟨a14, e1_14.trans e15', bval.mono (e7_14.trans e15').increase,
                      by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        (e4_14.trans e15').bound bt2]⟩
  | sliceWrite sliceExpr idxExpr valExpr =>
      simp only [lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨idx, s3, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := asField_ok h3
                    obtain ⟨vRes, s4, h4, r4⟩ := bind_ok.mp r3
                    split at r4
                    · simp at r4
                    · obtain ⟨⟨⟩, s5, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨oldVal, s7, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨tPrev, s8, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨l0, s9, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨l1, s10, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨l2, s11, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                      obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                      obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                      obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
                      obtain ⟨⟨⟩, s16, h16, fin⟩ := bind_ok.mp r15
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                      obtain ⟨a1, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                      obtain ⟨a2, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
                      rw [hidxVal, bounded_field] at bv2
                      have e12 := e1.trans e2
                      obtain ⟨a4, e4, bv4, bt4⟩ := ihExpr (by simp at hsz; omega) h4 e2.layout e2.valid
                        (hlb.mono e12.increase) (e12.bound he) bt2 ((e12.polynomial he).trans hinact)
                      have e14 := e12.trans e4
                      obtain ⟨a5, e5⟩ := emitRange48_inactive h5 e4.layout e4.valid
                        (e14.bound he) (e4.bound bv2) ((e14.polynomial he).trans hinact)
                      have e15 := e14.trans e5
                      have hremB : (ArithExpr.sub (.sub len (.const 1)) idx).inBounds s5.nextVar = true := by
                        simp [Scalar.Circuit.ArithExpr.inBounds,
                          ((e2.trans e4).trans e5).bound (bv1 len (by simp)),
                          (e4.trans e5).bound bv2]
                      obtain ⟨a6, e6⟩ := emitRange48_inactive h6 e5.layout e5.valid
                        (e15.bound he) hremB ((e15.polynomial he).trans hinact)
                      have e16 := e15.trans e6
                      obtain ⟨a7, e7, bold⟩ := freshValue_zero_complete h7 e6.layout e6.valid
                      have e17 := e16.trans e7
                      have e57 := (e5.trans e6).trans e7
                      obtain ⟨a15, e8_15, btP⟩ := tsCheckBlock_inactive h8 h9 h10 h11 h12 h13 h14 h15
                        e7.layout e7.valid (e17.bound he) (e57.bound bt4) (bv4.mono e57.increase)
                        ((e17.polynomial he).trans hinact)
                      have e1_15 := e17.trans e8_15
                      have e5_15 := e57.trans e8_15
                      have e4_15 := e4.trans e5_15
                      have e2_15 := e2.trans e4_15
                      have hopB : (RamOp.mk .write vRes.value.words.length (.add base idx)
                          (.var tPrev) vRes.nextTs (oldVal.map ArithExpr.var) vRes.value
                          enable).inBounds s15.nextVar = true := by
                        simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                          e2_15.bound (bv1 base (by simp)), e4_15.bound bv2, btP, e5_15.bound bt4,
                          e1_15.bound he, List.all_eq_true]
                        refine ⟨fun v hv' => ?_, bv4.mono e5_15.increase⟩
                        have h := (bold.mono e8_15.increase) (.var v) (by simp [hv'])
                        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                      have e16' := emitRamOp_complete h16 e8_15.layout e8_15.valid hopB (by
                        intro hact; exact (zero_ne_one (((e1_15.polynomial he).trans hinact).symm.trans hact)).elim)
                      exact ⟨a15, e1_15.trans e16', bounded_tuple.mpr (by simp),
                        by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                          (e5_15.trans e16').bound bt4]⟩
  | sliceSub sliceExpr startExpr newLenExpr =>
      simp only [lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target =>
          cases ws with
          | nil => simp at r1
          | cons base ws => cases ws with
            | nil => simp at r1
            | cons len ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨stRes, s2, h2, r2⟩ := bind_ok.mp r1
                  obtain ⟨start, s3, h3, r3⟩ := bind_ok.mp r2
                  obtain ⟨hstVal, rfl⟩ := asField_ok h3
                  obtain ⟨nlRes, s4, h4, r4⟩ := bind_ok.mp r3
                  obtain ⟨newLen, s5, h5, r5⟩ := bind_ok.mp r4
                  obtain ⟨hnlVal, rfl⟩ := asField_ok h5
                  obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
                  obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := bind_ok.mp r7
                  obtain ⟨isZeroVar, s9, h9, r9⟩ := bind_ok.mp r8
                  obtain ⟨invNewVar, s10, h10, r10⟩ := bind_ok.mp r9
                  obtain ⟨outBaseVar, s11, h11, r11⟩ := bind_ok.mp r10
                  obtain ⟨⟨⟩, s12, h12, r12⟩ := bind_ok.mp r11
                  obtain ⟨⟨⟩, s13, h13, r13⟩ := bind_ok.mp r12
                  obtain ⟨⟨⟩, s14, h14, r14⟩ := bind_ok.mp r13
                  obtain ⟨⟨⟩, s15, h15, r15⟩ := bind_ok.mp r14
                  obtain ⟨⟨⟩, s16, h16, fin⟩ := bind_ok.mp r15
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  obtain ⟨a1, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                  obtain ⟨a2, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                    (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
                  rw [hstVal, bounded_field] at bv2
                  have e12 := e1.trans e2
                  obtain ⟨a4, e4, bv4, bt4⟩ := ihExpr (by simp at hsz; omega) h4 e2.layout e2.valid
                    (hlb.mono e12.increase) (e12.bound he) bt2 ((e12.polynomial he).trans hinact)
                  rw [hnlVal, bounded_field] at bv4
                  have e14 := e12.trans e4
                  obtain ⟨a6, e6⟩ := emitRange48_inactive h6 e4.layout e4.valid
                    (e14.bound he) (e4.bound bv2) ((e14.polynomial he).trans hinact)
                  have e16 := e14.trans e6
                  obtain ⟨a7, e7⟩ := emitRange48_inactive h7 e6.layout e6.valid
                    (e16.bound he) (e6.bound bv4) ((e16.polynomial he).trans hinact)
                  have e17 := e16.trans e7
                  have hremB : (ArithExpr.sub (.sub len start) newLen).inBounds s7.nextVar = true := by
                    simp [Scalar.Circuit.ArithExpr.inBounds,
                      (((e2.trans e4).trans e6).trans e7).bound (bv1 len (by simp)),
                      ((e4.trans e6).trans e7).bound bv2, (e6.trans e7).bound bv4]
                  obtain ⟨a8, e8⟩ := emitRange48_inactive h8 e7.layout e7.valid
                    (e17.bound he) hremB ((e17.polynomial he).trans hinact)
                  have e18 := e17.trans e8
                  obtain ⟨a9, e9, bIz, haIz⟩ := fresh_complete h9 e8.layout e8.valid 0
                  obtain ⟨a10, e10, bInv, _⟩ := fresh_complete h10 e9.layout e9.valid 0
                  obtain ⟨a11, e11, bOut, _⟩ := fresh_complete h11 e10.layout e10.valid 0
                  have e9_11 := (e9.trans e10).trans e11
                  have e1_11 := e18.trans e9_11
                  have e6_11 := ((e6.trans e7).trans e8).trans e9_11
                  have e4_11 := e4.trans e6_11
                  have e2_11 := e2.trans e4_11
                  have hz11 : enable.denote a11 = 0 := (e1_11.polynomial he).trans hinact
                  have hIz11 : a11 isZeroVar = 0 := ((e10.trans e11).agree isZeroVar bIz).trans haIz
                  have bIz11 : isZeroVar < s11.nextVar := lt_of_lt_of_le bIz (e10.trans e11).increase
                  have bInv11 : invNewVar < s11.nextVar := lt_of_lt_of_le bInv e11.increase
                  have e12' := boolean_complete h12 e11.layout e11.valid
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, bIz11]) (Or.inl hIz11)
                  have e13' := guarded_complete h13 e12'.layout e12'.valid
                    ((e1_11.trans e12').bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12'.increase, (e6_11.trans e12').bound bv4])
                    (Or.inl hz11)
                  have e12_13 := e12'.trans e13'
                  have e14' := guarded_complete h14 e13'.layout e13'.valid
                    ((e1_11.trans e12_13).bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12_13.increase, (e6_11.trans e12_13).bound bv4,
                      lt_of_lt_of_le bInv11 e12_13.increase])
                    (Or.inl hz11)
                  have e12_14 := e12_13.trans e14'
                  have e15' := guarded_complete h15 e14'.layout e14'.valid
                    ((e1_11.trans e12_14).bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12_14.increase, lt_of_lt_of_le bOut e12_14.increase])
                    (Or.inl hz11)
                  have e12_15 := e12_14.trans e15'
                  have e16' := guarded_complete h16 e15'.layout e15'.valid
                    ((e1_11.trans e12_15).bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12_15.increase, lt_of_lt_of_le bOut e12_15.increase,
                      (e2_11.trans e12_15).bound (bv1 base (by simp)),
                      (e4_11.trans e12_15).bound bv2])
                    (Or.inl hz11)
                  have e12_16 := e12_15.trans e16'
                  exact ⟨a11, e1_11.trans e12_16,
                    bounded_mutSlice.mpr ⟨by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bOut e12_16.increase], (e6_11.trans e12_16).bound bv4⟩,
                    (e6_11.trans e12_16).bound bt4⟩
  | neg e =>
      simp only [lowerExpr] at compiled
      obtain ⟨vRes, _, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨poly, _, h2, fin⟩ := bind_ok.mp r1
      obtain ⟨hval, rfl⟩ := asField_ok h2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
      obtain ⟨a, ext, bv, bt⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      rw [hval] at bv
      exact ⟨a, ext, by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bv, bt⟩
  | hint type key _ =>
      simp only [lowerExpr] at compiled
      obtain ⟨kRes, s1, h1, r1⟩ := bind_ok.mp compiled
      split at r1
      · simp at r1
      · obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, fin⟩ := bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        obtain ⟨a, e1, _, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
        obtain ⟨b, e2, bres⟩ := freshValue_zero_complete h2 e1.layout e1.valid
        have e12 := e1.trans e2
        obtain ⟨c, e3⟩ := validateValue_inactive h3 e2.layout e2.valid (e12.bound he) bres
          ((e12.polynomial he).trans hinact)
        exact ⟨c, e12.trans e3, bres.mono e3.increase, (e2.trans e3).bound bt1⟩
  | assertEq _ left right =>
      simp only [lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨rRes, s2, h2, r2⟩ := bind_ok.mp r1
      split at r2
      · simp at r2
      · obtain ⟨⟨⟩, s3, h3, fin⟩ := bind_ok.mp r2
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
        obtain ⟨b, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
          (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
        have e12 := e1.trans e2
        have e3 := constrainValue_complete h3 e2.layout e2.valid (e12.bound he)
          (bv1.mono e2.increase) bv2 (Or.inl ((e12.polynomial he).trans hinact))
        exact ⟨b, e12.trans e3, bounded_tuple.mpr (by simp), e3.bound bt2⟩
  | ptrEq left right =>
      simp only [lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | ptr target1 =>
          cases ws1 with
          | nil => simp at r1
          | cons a1 ws1 => cases ws1 with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨rRes, s2, h2, r2⟩ := bind_ok.mp r1
                rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                cases t2 with
                | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                | ptr target2 =>
                    cases ws2 with
                    | nil => simp at r2
                    | cons a2 ws2 => cases ws2 with
                      | cons => simp at r2
                      | nil =>
                          dsimp only at r2
                          split at r2
                          · simp at r2
                          · obtain ⟨eqE, s3, h3, fin⟩ := bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                            obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                            obtain ⟨b, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                              (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
                            obtain ⟨c, e3, beq⟩ := equalIndicator_complete h3 e2.layout e2.valid (by
                              simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                                e2.bound (bv1 a1 (by simp)), bv2 a2 (by simp)])
                            exact ⟨c, (e1.trans e2).trans e3, bounded_field.mpr beq, e3.bound bt2⟩
  | mutPtrEq left right =>
      simp only [lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
      | mutPtr target1 =>
          cases ws1 with
          | nil => simp at r1
          | cons a1 ws1 => cases ws1 with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨rRes, s2, h2, r2⟩ := bind_ok.mp r1
                rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                cases t2 with
                | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                | mutPtr target2 =>
                    cases ws2 with
                    | nil => simp at r2
                    | cons a2 ws2 => cases ws2 with
                      | cons => simp at r2
                      | nil =>
                          dsimp only at r2
                          split at r2
                          · simp at r2
                          · obtain ⟨eqE, s3, h3, fin⟩ := bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                            obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
                            obtain ⟨b, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                              (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
                            obtain ⟨c, e3, beq⟩ := equalIndicator_complete h3 e2.layout e2.valid (by
                              simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                                e2.bound (bv1 a1 (by simp)), bv2 a2 (by simp)])
                            exact ⟨c, (e1.trans e2).trans e3, bounded_field.mpr beq, e3.bound bt2⟩
  | binary op left right =>
      simp only [lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨lPoly, _, h2, r2⟩ := bind_ok.mp r1
      obtain ⟨hlVal, rfl⟩ := asField_ok h2
      obtain ⟨rRes, s2, h3, r3⟩ := bind_ok.mp r2
      obtain ⟨rPoly, _, h4, r4⟩ := bind_ok.mp r3
      obtain ⟨hrVal, rfl⟩ := asField_ok h4
      obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      obtain ⟨b, e2, bv2, bt2⟩ := ihExpr (by simp at hsz; omega) h3 e1.layout e1.valid
        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
      rw [hlVal, bounded_field] at bv1
      rw [hrVal, bounded_field] at bv2
      cases op with
      | add | sub | mul =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp r4
          exact ⟨b, e1.trans e2, by
            simp [bounded_field, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              e2.bound bv1, bv2], bt2⟩
      | div =>
          obtain ⟨inv, s3, h5, r5⟩ := bind_ok.mp r4
          obtain ⟨⟨⟩, s4, h6, fin⟩ := bind_ok.mp r5
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          obtain ⟨c, e3, binv, _⟩ := fresh_complete h5 e2.layout e2.valid 0
          have e13 := (e1.trans e2).trans e3
          have e4 := guarded_complete h6 e3.layout e3.valid (e13.bound he) (by
            simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e3.bound bv2, binv])
            (Or.inl ((e13.polynomial he).trans hinact))
          exact ⟨c, e13.trans e4, by
            simp [bounded_field, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              ((e2.trans e3).trans e4).bound bv1, lt_of_lt_of_le binv e4.increase],
            (e3.trans e4).bound bt2⟩
  | call name args =>
      cases hf : program.findSignature? name with
      | none => simp [lowerExpr, hf] at compiled
      | some callee =>
          simp only [lowerExpr, hf] at compiled
          split at compiled
          · simp at compiled
          · obtain ⟨⟨argVals, tArgs, evsArgs⟩, s1, h1, r1⟩ := bind_ok.mp compiled
            split at r1
            · simp at r1
            · obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r1
              obtain ⟨⟨⟩, s3, h3, r4⟩ := bind_ok.mp r3
              obtain ⟨⟨⟩, s4, h4, r5⟩ := bind_ok.mp r4
              obtain ⟨⟨⟩, s5, h5, r6⟩ := bind_ok.mp r5
              obtain ⟨a, e1, bArgs, bt1⟩ := ihArgs (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
              obtain ⟨b, e2, bres⟩ := freshValue_zero_complete h2 e1.layout e1.valid
              have e12 := e1.trans e2
              have e3 := boolean_complete h3 e2.layout e2.valid (e12.bound he)
                (Or.inl ((e12.polynomial he).trans hinact))
              have e13 := e12.trans e3
              obtain ⟨c, e4⟩ := validateValues_inactive h4 e3.layout e3.valid (e13.bound he)
                (fun w hw => (bArgs w hw).mono (e2.trans e3).increase) ((e13.polynomial he).trans hinact)
              have e14 := e13.trans e4
              obtain ⟨d, e5⟩ := validateValue_inactive h5 e4.layout e4.valid (e14.bound he)
                (bres.mono (e3.trans e4).increase) ((e14.polynomial he).trans hinact)
              have e15 := e14.trans e5
              have e25 := ((e2.trans e3).trans e4).trans e5
              have e35 := (e3.trans e4).trans e5
              cases hcm : callee.isMutable with
              | true =>
                  simp only [hcm, ↓reduceIte] at r6
                  obtain ⟨tAfter, s6, h6, r7⟩ := bind_ok.mp r6
                  obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  obtain ⟨e, e6, btA, _⟩ := fresh_complete h6 e5.layout e5.valid 0
                  have e16 := e15.trans e6
                  have e26 := e25.trans e6
                  have e36 := e35.trans e6
                  have hsendB : (MutSend.mk name argVals result (some (tArgs, tAfter)) enable).inBounds
                      s6.nextVar = true := by
                    have hresW : result.words.all (· < s6.nextVar) = true := by
                      rw [List.all_eq_true]
                      intro v hv'
                      have hb' := (bres.mono e36.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb'
                    have hargW : (argVals.flatMap MutWireValue.words).all
                        (ArithExpr.inBounds s6.nextVar) = true := by
                      rw [List.all_eq_true]
                      intro p hp
                      obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                      exact (bArgs w hw).mono e26.increase p hpw
                    simp [MutSend.inBounds, hresW, e16.bound he, hargW, e26.bound bt1, btA]
                  have e7 := emitSend_complete h7 e6.layout e6.valid hsendB (by
                    intro hact; exact (zero_ne_one (((e16.polynomial he).trans hinact).symm.trans hact)).elim)
                  exact ⟨e, e16.trans e7, bres.mono (e36.trans e7).increase,
                    by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
                      lt_of_lt_of_le btA e7.increase⟩
              | false =>
                  simp only [hcm, Bool.false_eq_true, ↓reduceIte] at r6
                  obtain ⟨⟨⟩, s6, h6, fin⟩ := bind_ok.mp r6
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
                  have hsendB : (MutSend.mk name argVals result none enable).inBounds
                      s5.nextVar = true := by
                    have hresW : result.words.all (· < s5.nextVar) = true := by
                      rw [List.all_eq_true]
                      intro v hv'
                      have hb' := (bres.mono e35.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb'
                    have hargW : (argVals.flatMap MutWireValue.words).all
                        (ArithExpr.inBounds s5.nextVar) = true := by
                      rw [List.all_eq_true]
                      intro p hp
                      obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                      exact (bArgs w hw).mono e25.increase p hpw
                    simp [MutSend.inBounds, hresW, e15.bound he, hargW]
                  have e6 := emitSend_complete h6 e5.layout e5.valid hsendB (by
                    intro hact; exact (zero_ne_one (((e15.polynomial he).trans hinact).symm.trans hact)).elim)
                  exact ⟨d, e15.trans e6, bres.mono (e35.trans e6).increase,
                    (e25.trans e6).bound bt1⟩
  | matchValue scrutinee arms =>
      simp only [lowerExpr] at compiled
      obtain ⟨⟨⟩, _, hc, r0⟩ := bind_ok.mp compiled
      obtain ⟨_, rfl⟩ := lift_eq_ok hc
      obtain ⟨_, _, ht', r1⟩ := bind_ok.mp r0
      obtain ⟨_, rfl⟩ := lift_eq_ok ht'
      obtain ⟨sRes, s1, h1, r2⟩ := bind_ok.mp r1
      obtain ⟨result, s2, h2, r3⟩ := bind_ok.mp r2
      obtain ⟨⟨⟩, s3, h3, r4⟩ := bind_ok.mp r3
      obtain ⟨a, e1, bs1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      obtain ⟨b, e2, bres⟩ := freshValue_zero_complete h2 e1.layout e1.valid
      have e12 := e1.trans e2
      obtain ⟨c, e3⟩ := validateValue_inactive h3 e2.layout e2.valid (e12.bound he) bres
        ((e12.polynomial he).trans hinact)
      have e13 := e12.trans e3
      have e23 := e2.trans e3
      cases isMutable with
      | true =>
          simp only [↓reduceIte] at r4
          obtain ⟨tJoin, s4, h4, r5⟩ := bind_ok.mp r4
          obtain ⟨armInfo, s5, h5, r6⟩ := bind_ok.mp r5
          obtain ⟨⟨⟩, s6, h6, r7⟩ := bind_ok.mp r6
          obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          obtain ⟨d, e4, btJ, _⟩ := fresh_complete h4 e3.layout e3.valid 0
          have e14 := e13.trans e4
          have e24 := e23.trans e4
          obtain ⟨e, e5, bSels, zSels⟩ := ihArms (by simp at hsz; omega) h5 e4.layout e4.valid
            (hlb.mono e14.increase) (bs1.mono e24.increase) (e24.bound bt1)
            (bres.mono (e3.trans e4).increase)
            (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, btJ])
            (e14.bound he) ((e14.polynomial he).trans hinact)
          have e15 := e14.trans e5
          have hex : ((armInfo.map Prod.fst).map (ArithExpr.denote e)).Pairwise
              (fun x y => x * y = 0) := by
            have h0 : ∀ x ∈ (armInfo.map Prod.fst).map (ArithExpr.denote e), x = 0 := by
              intro x hx
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact zSels s hs
            exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
              rw [h0 _ (List.getElem_mem hi), zero_mul]
          have e6 := excludePairs_complete h6 e5.layout e5.valid bSels hex
          have hsum0 : ((armInfo.map Prod.fst).map (ArithExpr.denote e)).sum = enable.denote e := by
            rw [(e15.polynomial he).trans hinact]
            exact List.sum_eq_zero fun x hx => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact zSels s hs
          have e7 := sum_complete h7 e6.layout e6.valid (fun s hs => e6.bound (bSels s hs))
            ((e15.trans e6).bound he) hsum0
          exact ⟨e, (e15.trans e6).trans e7,
            bres.mono ((((e3.trans e4).trans e5).trans e6).trans e7).increase,
            by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
              lt_of_lt_of_le btJ ((e5.trans e6).trans e7).increase⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at r4
          obtain ⟨armInfo, s5, h5, r6⟩ := bind_ok.mp r4
          obtain ⟨⟨⟩, s6, h6, r7⟩ := bind_ok.mp r6
          obtain ⟨⟨⟩, s7, h7, fin⟩ := bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
          obtain ⟨e, e5, bSels, zSels⟩ := ihArms (by simp at hsz; omega) h5 e3.layout e3.valid
            (hlb.mono e13.increase) (bs1.mono e23.increase) (e23.bound bt1)
            (bres.mono e3.increase) (by simp)
            (e13.bound he) ((e13.polynomial he).trans hinact)
          have e15 := e13.trans e5
          have hex : ((armInfo.map Prod.fst).map (ArithExpr.denote e)).Pairwise
              (fun x y => x * y = 0) := by
            have h0 : ∀ x ∈ (armInfo.map Prod.fst).map (ArithExpr.denote e), x = 0 := by
              intro x hx
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact zSels s hs
            exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
              rw [h0 _ (List.getElem_mem hi), zero_mul]
          have e6 := excludePairs_complete h6 e5.layout e5.valid bSels hex
          have hsum0 : ((armInfo.map Prod.fst).map (ArithExpr.denote e)).sum = enable.denote e := by
            rw [(e15.polynomial he).trans hinact]
            exact List.sum_eq_zero fun x hx => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact zSels s hs
          have e7 := sum_complete h7 e6.layout e6.valid (fun s hs => e6.bound (bSels s hs))
            ((e15.trans e6).bound he) hsum0
          exact ⟨e, (e15.trans e6).trans e7,
            bres.mono (((e3.trans e5).trans e6).trans e7).increase,
            (((e23.trans e5).trans e6).trans e7).bound bt1⟩

private theorem lowerArgs_inactive_step [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {n : Nat}
    (ihExpr : LowerExprInactiveP program rom calls ramPred sliceInitPred n)
    (ihArgs : LowerArgsInactiveP program rom calls ramPred sliceInitPred n) :
    LowerArgsInactiveP program rom calls ramPred sliceInitPred (n + 1) := by
  intro function isMutable locals enable curTs args vals nextTs evs before after hsz compiled
    initial hwf hv hlb he ht hinact
  cases args with
  | nil =>
      simp only [lowerArgs, pure_ok, Prod.mk.injEq] at compiled
      rcases compiled with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨initial, .refl hwf hv, by simp, ht⟩
  | cons arg rest =>
      simp only [lowerArgs] at compiled
      obtain ⟨hRes, s1, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨⟨tVals, tTs, tEvs⟩, s2, h2, fin⟩ := bind_ok.mp r1
      obtain ⟨hEq, rfl⟩ := pure_ok.mp fin
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      obtain ⟨a, e1, bv1, bt1⟩ := ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hinact
      obtain ⟨b, e2, bvs2, bt2⟩ := ihArgs (by simp at hsz; omega) h2 e1.layout e1.valid
        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hinact)
      refine ⟨b, e1.trans e2, ?_, bt2⟩
      intro v hv'
      rcases List.mem_cons.mp hv' with rfl | hv'
      · exact bv1.mono e2.increase
      · exact bvs2 v hv'

private theorem lowerArms_inactive_step [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {n : Nat}
    (ihExpr : LowerExprInactiveP program rom calls ramPred sliceInitPred n)
    (ihArms : LowerArmsInactiveP program rom calls ramPred sliceInitPred n) :
    LowerArmsInactiveP program rom calls ramPred sliceInitPred (n + 1) := by
  intro function isMutable locals scrutinee scrutTs result tJoinOpt remaining arms armInfo
    before after hsz compiled initial hwf hv hlb hsb ht hrb hj hremB hrem0
  cases arms with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
      exact ⟨initial, .refl hwf hv, by simp, by simp⟩
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      simp only [lowerArms] at compiled
      obtain ⟨⟨test, patBinds⟩, s1, h1, r1⟩ := bind_ok.mp compiled
      obtain ⟨selVar, s2, h2, r2⟩ := bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := bind_ok.mp r3
      obtain ⟨bRes, s5, h5, r5⟩ := bind_ok.mp r4
      obtain ⟨⟨⟩, s6, h6, r6⟩ := bind_ok.mp r5
      obtain ⟨a1, e1, tb1, lb1⟩ := lowerPattern_complete h1 hwf hv hsb
      obtain ⟨a2, e2, bsel, hsel0⟩ := fresh_complete h2 e1.layout e1.valid 0
      have e12 := e1.trans e2
      have bselE : (ArithExpr.var selVar : ArithExpr F).inBounds s2.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bsel
      have e3 := boolean_complete h3 e2.layout e2.valid bselE (Or.inl hsel0)
      have e13 := e12.trans e3
      have hrem0_3 : remaining.denote a2 = 0 := (e13.polynomial hremB).trans hrem0
      have e4 := constrain_complete h4 e3.layout e3.valid (by
        simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bsel e3.increase, e13.bound hremB, (e2.trans e3).bound tb1])
        (by change a2 selVar - remaining.denote a2 * test.denote a2 = 0
            simp [hsel0, hrem0_3])
      have e14 := e13.trans e4
      have e24 := (e2.trans e3).trans e4
      obtain ⟨a5, e5, bv5, bt5⟩ := ihExpr (by simp at hsz; omega) h5 e4.layout e4.valid
        (localsBounded_append.mpr ⟨lb1.mono e24.increase, hlb.mono e14.increase⟩)
        ((e3.trans e4).bound bselE) (e14.bound ht) hsel0
      have e15 := e14.trans e5
      have e35 := (e3.trans e4).trans e5
      have hsel0_5 : a5 selVar = 0 := (e5.agree selVar (lt_of_lt_of_le bsel (e3.trans e4).increase)).trans hsel0
      have e6 := constrainValue_complete h6 e5.layout e5.valid (e35.bound bselE)
        (hrb.mono e15.increase) bv5 (Or.inl hsel0_5)
      have e16 := e15.trans e6
      have e36 := e35.trans e6
      have hstep : ∃ s7, Extension rom calls ramPred sliceInitPred s6 s7 a5 a5 ∧
          (if pat.irrefutable program.enums = true then
              pure [(.var selVar, bRes.events)]
           else do
              let restInfo ← lowerArms program function isMutable locals scrutinee scrutTs result
                tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
              pure ((.var selVar, bRes.events) :: restInfo) : Build F _) s7 = .ok (armInfo, after) := by
        cases hopt : tJoinOpt with
        | none =>
            rw [hopt] at r6
            exact ⟨s6, .refl e6.layout e6.valid, by simpa [hopt] using r6⟩
        | some tJoin =>
            rw [hopt] at r6
            obtain ⟨⟨⟩, s7, h7, r7⟩ := bind_ok.mp r6
            have e7 := guarded_complete h7 e6.layout e6.valid (e36.bound bselE) (by
              simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                e16.bound (hj tJoin hopt), e6.bound bt5]) (Or.inl hsel0_5)
            exact ⟨s7, e7, by simpa [hopt] using r7⟩
      obtain ⟨s7, e7, r7⟩ := hstep
      have e17 := e16.trans e7
      have e37 := e36.trans e7
      split at r7
      · obtain ⟨rfl, rfl⟩ := pure_ok.mp r7
        exact ⟨a5, e17, by simpa using e37.bound bselE,
          by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hsel0_5⟩
      · obtain ⟨tailInfo, s8, h8, fin⟩ := bind_ok.mp r7
        obtain ⟨rfl, rfl⟩ := pure_ok.mp fin
        have hrem'B : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s7.nextVar = true := by
          simp [Scalar.Circuit.ArithExpr.inBounds,
            e17.bound hremB, ((((e2.trans e3).trans e4).trans e5).trans (e6.trans e7)).bound tb1]
        have hrem'0 : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a5 = 0 := by
          change remaining.denote a5 * (1 - test.denote a5) = 0
          rw [(e17.polynomial hremB).trans hrem0, zero_mul]
        obtain ⟨a8, e8, bTail, zTail⟩ := ihArms (by simp at hsz; omega) h8 e7.layout e7.valid
          (hlb.mono e17.increase) (hsb.mono e17.increase) (e17.bound ht)
          (hrb.mono e17.increase) (fun tJ h => e17.bound (hj tJ h)) hrem'B hrem'0
        refine ⟨a8, e17.trans e8, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact (e37.trans e8).bound bselE
          · exact bTail s hs
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · change a8 selVar = 0
            exact (e8.agree selVar (lt_of_lt_of_le bsel e37.increase)).trans hsel0_5
          · exact zTail s hs

private theorem lowerInactive_aux [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop} :
    ∀ n : Nat, LowerExprInactiveP program rom calls ramPred sliceInitPred n ∧
      LowerArgsInactiveP program rom calls ramPred sliceInitPred n ∧
      LowerArmsInactiveP program rom calls ramPred sliceInitPred n
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ expr _ _ _ hsz; cases expr <;> simp at hsz
      · intro _ _ _ _ _ args _ _ _ _ _ hsz; cases args <;> simp at hsz
      · intro _ _ _ _ _ _ _ _ arms _ _ _ hsz; cases arms <;> simp at hsz
  | n + 1 =>
      let ⟨ihE, ihA, ihM⟩ := lowerInactive_aux n
      ⟨lowerExpr_inactive_step ihE ihA ihM,
       lowerArgs_inactive_step ihE ihA,
       lowerArms_inactive_step ihE ihM⟩

/-- Any compiled expression with `enable = 0` admits a valid witness extension
for arbitrary well-typed in-bounds locals and `curTs`. -/
theorem lowerExpr_inactive [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {function : String} {isMutable : Bool} {locals : Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Lowered F}
    {before after : BuildState F}
    (compiled : lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : LocalsBounded before.nextVar locals)
    (he : enable.inBounds before.nextVar = true)
    (ht : curTs.inBounds before.nextVar = true)
    (hinact : enable.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      Bounded after.nextVar res.value ∧
      res.nextTs.inBounds after.nextVar = true :=
  (lowerInactive_aux (sizeOf expr)).1 le_rfl compiled hwf hv hlb he ht hinact

theorem lowerArgs_inactive [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {function : String} {isMutable : Bool} {locals : Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : BuildState F}
    (compiled : lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : LocalsBounded before.nextVar locals)
    (he : enable.inBounds before.nextVar = true)
    (ht : curTs.inBounds before.nextVar = true)
    (hinact : enable.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ v ∈ vals, Bounded after.nextVar v) ∧
      nextTs.inBounds after.nextVar = true :=
  (lowerInactive_aux (sizeOf args)).2.1 le_rfl compiled hwf hv hlb he ht hinact

theorem lowerArms_inactive [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {calls : MutMessage F → Prop}
    {ramPred : RamOpEval F → Prop} {sliceInitPred : SliceInitOpEval F → Prop}
    {function : String} {isMutable : Bool} {locals : Locals F}
    {scrutinee : Symbolic F} {scrutTs : ArithExpr F} {result : Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : BuildState F}
    (compiled : lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : LocalsBounded before.nextVar locals)
    (hsb : Bounded before.nextVar scrutinee)
    (ht : scrutTs.inBounds before.nextVar = true)
    (hrb : Bounded before.nextVar result)
    (hj : ∀ tJ, tJoinOpt = some tJ → tJ.inBounds before.nextVar = true)
    (hremB : remaining.inBounds before.nextVar = true)
    (hrem0 : remaining.denote initial = 0) :
    ∃ a, Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ s ∈ armInfo.map Prod.fst, s.inBounds after.nextVar = true) ∧
      (∀ s ∈ armInfo.map Prod.fst, s.denote a = 0) :=
  (lowerInactive_aux (sizeOf arms)).2.2 le_rfl compiled hwf hv hlb hsb ht hrb hj hremB hrem0

end Compiler

/-! ## 7. Theorem 6: Single-Row Local Witness Construction (`lowerExpr_complete` & `lowerFunction_complete`) -/

/-- Dual-address encoding from source values (with `Nat` heap/RAM indices) to wire values
(with `F` heap and RAM addresses). -/
def mapDualAddress [NatCast F] [Zero F] (heapAddr ramAddr : Nat → F) :
    MutSourceValue F → MutValue F
  | .field x => .field x
  | .tuple items => .tuple (items.map (mapDualAddress heapAddr ramAddr))
  | .ptr target idx => .ptr target (heapAddr idx)
  | .mutPtr target idx => .mutPtr target (ramAddr idx)
  | .mutSlice target base len =>
      .mutSlice target (if len = 0 then 0 else ramAddr base) (len : F)
  | .construct name ctor args =>
      .construct name ctor (args.map (mapDualAddress heapAddr ramAddr))
termination_by v => sizeOf v

@[simp] theorem mapDualAddress_type [NatCast F] [Zero F]
    (heapAddr ramAddr : Nat → F) (v : MutSourceValue F) :
    (mapDualAddress heapAddr ramAddr v).type = v.type := by
  cases v with
  | field | ptr | mutPtr | mutSlice | construct => simp [mapDualAddress, MutValue.type]
  | tuple xs =>
      simp only [mapDualAddress, MutValue.type, List.map_map, MutTy.tuple.injEq]
      apply List.map_congr_left
      intro x hx
      exact mapDualAddress_type heapAddr ramAddr x
termination_by sizeOf v
decreasing_by
  simp_wf; have := List.sizeOf_lt_of_mem hx; omega

@[simp] theorem mapDualAddress_wellFormed [NatCast F] [Zero F] (decls : MutDeclarations)
    (heapAddr ramAddr : Nat → F) (v : MutSourceValue F) :
    (mapDualAddress heapAddr ramAddr v).wellFormed decls = v.wellFormed decls := by
  cases v with
  | field | ptr | mutPtr | mutSlice => simp [mapDualAddress]
  | tuple xs =>
      simp only [mapDualAddress, MutValue.wellFormed, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x hx
      exact mapDualAddress_wellFormed decls heapAddr ramAddr x
  | construct name ctor xs =>
      simp only [mapDualAddress, MutValue.wellFormed]
      cases decls.findConstructor? name ctor with
      | none => rfl
      | some defn =>
          simp only [List.map_map, Function.comp_def, mapDualAddress_type]
          congr 2
          apply List.map_congr_left
          intro x hx
          exact mapDualAddress_wellFormed decls heapAddr ramAddr x
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

theorem mapDualAddress_constant [NatCast F] [Zero F]
    (heapAddr ramAddr : Nat → F) (c : MutConstant F) :
    mapDualAddress heapAddr ramAddr c.toValue = c.toValue := by
  cases c with
  | field x => simp [MutConstant.toValue, MutValue.mapAddress, mapDualAddress]
  | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
  | tuple xs =>
      simp only [MutConstant.toValue, MutValue.mapAddress, mapDualAddress, List.map_map,
        MutValue.tuple.injEq]
      apply List.map_congr_left
      intro x hx
      exact mapDualAddress_constant heapAddr ramAddr x
  | construct name ctor xs =>
      simp only [MutConstant.toValue, MutValue.mapAddress, mapDualAddress, List.map_map,
        MutValue.construct.injEq, true_and]
      apply List.map_congr_left
      intro x hx
      exact mapDualAddress_constant heapAddr ramAddr x
termination_by sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

/-- Map a source environment to a wire environment via `mapDualAddress`. -/
def mapDualEnv [NatCast F] [Zero F] (heapAddr ramAddr : Nat → F) (env : MutEnvironment F Nat) :
    MutEnvironment F :=
  env.map fun p => (p.1, mapDualAddress heapAddr ramAddr p.2)

@[simp] theorem mapDualEnv_append [NatCast F] [Zero F] (heapAddr ramAddr : Nat → F)
    (l₁ l₂ : MutEnvironment F Nat) :
    mapDualEnv heapAddr ramAddr (l₁ ++ l₂) =
      mapDualEnv heapAddr ramAddr l₁ ++ mapDualEnv heapAddr ramAddr l₂ :=
  List.map_append

theorem mapDualEnv_find [NatCast F] [Zero F] (heapAddr ramAddr : Nat → F)
    {env : MutEnvironment F Nat} {name : String} {v : MutSourceValue F}
    (hf : env.find? (·.1 == name) = some (name, v)) :
    (mapDualEnv heapAddr ramAddr env).find? (·.1 == name) =
      some (name, mapDualAddress heapAddr ramAddr v) := by
  induction env with
  | nil => simp at hf
  | cons p ps ih =>
      rcases p with ⟨k, u⟩
      simp only [mapDualEnv, List.map_cons, List.find?_cons] at hf ⊢
      cases hb : (k == name)
      · simp only [hb] at hf ⊢; exact ih hf
      · simp only [hb, Option.some.injEq, Prod.mk.injEq] at hf ⊢
        rcases hf with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩

mutual
  theorem mapDualAddress_pattern_bindings [NatCast F] [Zero F] [DecidableEq F]
      (heapAddr ramAddr : Nat → F) (pat : MutPattern F) (v : MutSourceValue F) :
      (∀ bs, pat.bindings v = some bs →
        pat.bindings (mapDualAddress heapAddr ramAddr v) = some (mapDualEnv heapAddr ramAddr bs)) ∧
      (pat.bindings v = none → pat.bindings (mapDualAddress heapAddr ramAddr v) = none) := by
    cases pat with
    | wildcard =>
        exact ⟨fun _ hm => by
          simp only [MutPattern.bindings, Option.some.injEq] at hm ⊢; subst hm; rfl,
          fun hm => by simp [MutPattern.bindings] at hm⟩
    | bind name =>
        exact ⟨fun _ hm => by
          simp only [MutPattern.bindings, Option.some.injEq] at hm ⊢; subst hm; rfl,
          fun hm => by simp [MutPattern.bindings] at hm⟩
    | literal lit =>
        cases v with
        | field x =>
            simp only [mapDualAddress, MutPattern.bindings]
            by_cases hx : lit = x <;> simp [hx, mapDualEnv]
        | tuple | ptr | mutPtr | mutSlice | construct =>
            simp [mapDualAddress, MutPattern.bindings]
    | tuple pats =>
        cases v with
        | tuple xs =>
            simpa only [mapDualAddress, MutPattern.bindings] using
              mapDualAddress_pattern_bindingsList heapAddr ramAddr pats xs
        | field | ptr | mutPtr | mutSlice | construct =>
            simp [mapDualAddress, MutPattern.bindings]
    | construct name ctor pats =>
        cases v with
        | construct en cn xs =>
            simp only [mapDualAddress, MutPattern.bindings]
            split
            · exact mapDualAddress_pattern_bindingsList heapAddr ramAddr pats xs
            · simp
        | field | tuple | ptr | mutPtr | mutSlice =>
            simp [mapDualAddress, MutPattern.bindings]
  termination_by sizeOf pat

  theorem mapDualAddress_pattern_bindingsList [NatCast F] [Zero F] [DecidableEq F]
      (heapAddr ramAddr : Nat → F) (pats : List (MutPattern F)) (vs : List (MutSourceValue F)) :
      (∀ bs, MutPattern.bindingsList pats vs = some bs →
        MutPattern.bindingsList pats (vs.map (mapDualAddress heapAddr ramAddr)) =
          some (mapDualEnv heapAddr ramAddr bs)) ∧
      (MutPattern.bindingsList pats vs = none →
        MutPattern.bindingsList pats (vs.map (mapDualAddress heapAddr ramAddr)) = none) := by
    cases pats with
    | nil =>
        cases vs with
        | nil =>
            exact ⟨fun _ hm => by
              simp only [MutPattern.bindingsList, List.map_nil, Option.some.injEq] at hm ⊢
              subst hm; rfl,
              fun hm => by simp [MutPattern.bindingsList] at hm⟩
        | cons => simp [MutPattern.bindingsList]
    | cons pat pats =>
        cases vs with
        | nil => simp [MutPattern.bindingsList]
        | cons v vs =>
            have h1 := mapDualAddress_pattern_bindings heapAddr ramAddr pat v
            have h2 := mapDualAddress_pattern_bindingsList heapAddr ramAddr pats vs
            constructor
            · intro bs hm
              simp only [MutPattern.bindingsList, List.map_cons] at hm ⊢
              obtain ⟨b1, hb1, r1⟩ := Option.bind_eq_some_iff.mp hm
              obtain ⟨b2, hb2, fin⟩ := Option.bind_eq_some_iff.mp r1
              simp only [Option.pure_def, Option.some.injEq] at fin
              subst bs
              simp [h1.1 b1 hb1, h2.1 b2 hb2, mapDualEnv_append]
            · intro hm
              simp only [MutPattern.bindingsList, List.map_cons] at hm ⊢
              cases hb1 : pat.bindings v with
              | none => simp [h1.2 hb1]
              | some b1 =>
                  simp only [hb1] at hm
                  cases hb2 : MutPattern.bindingsList pats vs with
                  | none => simp [h1.1 b1 hb1, h2.2 hb2]
                  | some b2 => simp [hb2] at hm
  termination_by sizeOf pats
end

/-! ### Timestamp-Instrumented Exact Big-Step Evaluation (`TimedEvalExpr`) -/

mutual
  /-- Exact big-step evaluation instrumented with logical timestamps `tStart → tEnd`
  and per-cell last-access timestamps `ramTs → ramTs'`. -/
  inductive TimedEvalExpr [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → MutExpr F → MutStore F → Nat → List Nat →
      MutSourceValue F → MutStore F → Nat → List Nat → Prop where
    | literal :
        TimedEvalExpr program locals (.literal value) store t rts (.field value) store t rts
    | var (found : locals.find? (·.1 == name) = some (name, value)) :
        TimedEvalExpr program locals (.var name) store t rts value store t rts
    | tuple (items : TimedEvalArgs program locals exprs before t rts values after t' rts') :
        TimedEvalExpr program locals (.tuple exprs) before t rts (.tuple values) after t' rts'
    | construct (items : TimedEvalArgs program locals exprs before t rts values after t' rts') :
        TimedEvalExpr program locals (.construct name ctor exprs) before t rts
          (.construct name ctor values) after t' rts'
    | project (value : TimedEvalExpr program locals expr before t rts input after t' rts')
        (projected : projectValue input index = .ok result) :
        TimedEvalExpr program locals (.project expr index) before t rts result after t' rts'
    | letValue (value : TimedEvalExpr program locals expr before t rts input mid tm rtsm)
        (matched : pattern.bindings input = some bindings)
        (body : TimedEvalExpr program (bindings ++ locals) rest mid tm rtsm result after t' rts') :
        TimedEvalExpr program locals (.letValue pattern expr rest) before t rts result after t' rts'
    | store (value : TimedEvalExpr program locals expr before t rts input (midHeap, midRam) t' rts') :
        TimedEvalExpr program locals (.store expr) before t rts
          (.ptr input.type midHeap.length) (midHeap ++ [input], midRam) t' rts'
    | load (pointer : TimedEvalExpr program locals expr before t rts input after t' rts')
        (loaded : loadValue after.1 input = .ok result) :
        TimedEvalExpr program locals (.load expr) before t rts result after t' rts'
    | alloc (value : TimedEvalExpr program locals expr before t rts input (midHeap, midRam) t' rts') :
        TimedEvalExpr program locals (.alloc expr) before t rts
          (.mutPtr input.type midRam.length) (midHeap, midRam ++ [input]) (t' + 1) (rts' ++ [t'])
    | read {target : MutTy} {addr prevTs : Nat}
        (pointer : TimedEvalExpr program locals expr before t rts (.mutPtr target addr) after t' rts')
        (loaded : readRam after.2 (.mutPtr target addr) = .ok result)
        (tsAt : rts'[addr]? = some prevTs)
        (tsLt : prevTs < t') :
        TimedEvalExpr program locals (.read expr) before t rts result after (t' + 1) (rts'.set addr t')
    | write {target : MutTy} {addr prevTs : Nat} {oldVal : MutSourceValue F}
        (pointer : TimedEvalExpr program locals ptrExpr before t rts (.mutPtr target addr) mid tm rtsm)
        (value : TimedEvalExpr program locals valExpr mid tm rtsm val after t' rts')
        (oldAt : after.2[addr]? = some oldVal)
        (written : writeRam after.2 (.mutPtr target addr) val = .ok ram')
        (tsAt : rts'[addr]? = some prevTs)
        (tsLt : prevTs < t') :
        TimedEvalExpr program locals (.write ptrExpr valExpr) before t rts
          (.tuple []) (after.1, ram') (t' + 1) (rts'.set addr t')
    | allocSlice {len : Nat}
        (init : TimedEvalExpr program locals initExpr before t rts initVal mid tm rtsm)
        (lenE : TimedEvalExpr program locals lenExpr mid tm rtsm (.field (len : F)) (midHeap, midRam) t' rts')
        (lenBound : len < sliceBound) :
        TimedEvalExpr program locals (.allocSlice initExpr lenExpr) before t rts
          (.mutSlice initVal.type (if len = 0 then 0 else midRam.length) len)
          (midHeap, midRam ++ List.replicate len initVal)
          (t' + len) (rts' ++ (List.range len).map (fun k => t' + k))
    | sliceLen {target : MutTy} {base len : Nat}
        (slice : TimedEvalExpr program locals sliceExpr before t rts (.mutSlice target base len) after t' rts') :
        TimedEvalExpr program locals (.sliceLen sliceExpr) before t rts (.field (len : F)) after t' rts'
    | sliceRead {target : MutTy} {base len idx prevTs : Nat}
        (slice : TimedEvalExpr program locals sliceExpr before t rts (.mutSlice target base len) mid tm rtsm)
        (index : TimedEvalExpr program locals idxExpr mid tm rtsm (.field (idx : F)) after t' rts')
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (loaded : after.2[base + idx]? = some result)
        (typed : result.type = target)
        (tsAt : rts'[base + idx]? = some prevTs)
        (tsLt : prevTs < t') :
        TimedEvalExpr program locals (.sliceRead sliceExpr idxExpr) before t rts
          result after (t' + 1) (rts'.set (base + idx) t')
    | sliceWrite {target : MutTy} {base len idx prevTs : Nat} {existing : MutSourceValue F}
        (slice : TimedEvalExpr program locals sliceExpr before t rts (.mutSlice target base len) mid1 t1 rts1)
        (index : TimedEvalExpr program locals idxExpr mid1 t1 rts1 (.field (idx : F)) mid2 t2 rts2)
        (value : TimedEvalExpr program locals valExpr mid2 t2 rts2 val after t' rts')
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (cell : after.2[base + idx]? = some existing)
        (existingTyped : existing.type = target)
        (valueTyped : val.type = target)
        (tsAt : rts'[base + idx]? = some prevTs)
        (tsLt : prevTs < t') :
        TimedEvalExpr program locals (.sliceWrite sliceExpr idxExpr valExpr) before t rts
          (.tuple []) (after.1, after.2.set (base + idx) val) (t' + 1) (rts'.set (base + idx) t')
    | sliceSub {target : MutTy} {base len start newLen : Nat}
        (slice : TimedEvalExpr program locals sliceExpr before t rts (.mutSlice target base len) mid1 t1 rts1)
        (startE : TimedEvalExpr program locals startExpr mid1 t1 rts1 (.field (start : F)) mid2 t2 rts2)
        (lenE : TimedEvalExpr program locals lenExpr mid2 t2 rts2 (.field (newLen : F)) after t' rts')
        (startBound : start < sliceBound)
        (lenBound : newLen < sliceBound)
        (inBounds : start + newLen ≤ len) :
        TimedEvalExpr program locals (.sliceSub sliceExpr startExpr lenExpr) before t rts
          (.mutSlice target (if newLen = 0 then 0 else base + start) newLen) after t' rts'
    | hint (key : TimedEvalExpr program locals keyExpr before t rts keyValue after t' rts')
        {value : MutConstant F} (typed : value.WellTyped program.enums type) :
        TimedEvalExpr program locals (.hint type keyExpr channel) before t rts value.toValue after t' rts'
    | neg (value : TimedEvalExpr program locals expr before t rts input after t' rts')
        (negated : evalNeg input = .ok result) :
        TimedEvalExpr program locals (.neg expr) before t rts result after t' rts'
    | binary (left : TimedEvalExpr program locals lhs before t rts lv mid tm rtsm)
        (right : TimedEvalExpr program locals rhs mid tm rtsm rv after t' rts')
        (computed : evalBinOp op lv rv = .ok result) :
        TimedEvalExpr program locals (.binary op lhs rhs) before t rts result after t' rts'
    | assertEq (left : TimedEvalExpr program locals lhs before t rts lv mid tm rtsm)
        (right : TimedEvalExpr program locals rhs mid tm rtsm rv after t' rts')
        (equal : evalAssertEq assertion lv rv = .ok result) :
        TimedEvalExpr program locals (.assertEq assertion lhs rhs) before t rts result after t' rts'
    | ptrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : TimedEvalExpr program locals lhs before t rts (.ptr target a₁) mid tm rtsm)
        (right : TimedEvalExpr program locals rhs mid tm rtsm (.ptr target a₂) after t' rts')
        (inBounds₁ : a₁ < after.1.length) (inBounds₂ : a₂ < after.1.length) :
        TimedEvalExpr program locals (.ptrEq lhs rhs) before t rts
          (.field (if a₁ = a₂ then 1 else 0)) after t' rts'
    | mutPtrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : TimedEvalExpr program locals lhs before t rts (.mutPtr target a₁) mid tm rtsm)
        (right : TimedEvalExpr program locals rhs mid tm rtsm (.mutPtr target a₂) after t' rts')
        (inBounds₁ : a₁ < after.2.length) (inBounds₂ : a₂ < after.2.length) :
        TimedEvalExpr program locals (.mutPtrEq lhs rhs) before t rts
          (.field (if a₁ = a₂ then 1 else 0)) after t' rts'
    | call (arguments : TimedEvalArgs program locals args before t rts vals mid tm rtsm)
        (callee : TimedEvalFn program name vals mid tm rtsm result after t' rts') :
        TimedEvalExpr program locals (.call name args) before t rts result after t' rts'
    | matchValue (value : TimedEvalExpr program locals expr before t rts input mid tm rtsm)
        (selected : selectArm input arms = some (bindings, body))
        (branch : TimedEvalExpr program (bindings ++ locals) body mid tm rtsm result after t' rts') :
        TimedEvalExpr program locals (.matchValue expr arms) before t rts result after t' rts'

  inductive TimedEvalArgs [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → List (MutExpr F) → MutStore F → Nat → List Nat →
      List (MutSourceValue F) → MutStore F → Nat → List Nat → Prop where
    | nil : TimedEvalArgs program locals [] store t rts [] store t rts
    | cons (head : TimedEvalExpr program locals expr before t rts v mid tm rtsm)
        (tail : TimedEvalArgs program locals exprs mid tm rtsm vs after t' rts') :
        TimedEvalArgs program locals (expr :: exprs) before t rts (v :: vs) after t' rts'

  inductive TimedEvalFn [Field F] [DecidableEq F] (program : MutProgram F) :
      String → List (MutSourceValue F) → MutStore F → Nat → List Nat →
      MutSourceValue F → MutStore F → Nat → List Nat → Prop where
    | pure {name args heap heap' ram t rts result}
        (hpure : (program.findSignature? name).map (·.isMutable) = some false)
        (eval : ExactEvalFn program name args (heap, ram) result (heap', ram)) :
        TimedEvalFn program name args (heap, ram) t rts result (heap', ram) t rts
    | mutable {name args locals body before t rts result after t' rts'}
        (hmut : (program.findSignature? name).map (·.isMutable) = some true)
        (prepared : prepareCall program name args = .ok (locals, body))
        (bodyEval : TimedEvalExpr program locals body before (t + 1) rts result after t' rts') :
        TimedEvalFn program name args before t rts result after t' rts'
end

theorem ExactEvalExpr.store_mono [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after) :
    before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun _ _ b _ a _ => b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2)
    (motive_3 := fun _ _ b _ a _ => b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2) with
  | literal | var | nil => exact ⟨List.prefix_refl _, MutRam.TypePreserving.refl _⟩
  | tuple _ ih | construct _ ih | project _ _ ih | load _ _ ih | read _ _ ih
  | sliceLen _ ih | hint _ _ ih | neg _ _ ih | intro _ _ ih => exact ih
  | store _ ih => exact ⟨ih.1.trans ⟨[_], rfl⟩, ih.2⟩
  | alloc _ ih => exact ⟨ih.1, ih.2.trans (MutRam.TypePreserving.append_singleton _ _)⟩
  | write _ _ hw pIH vIH =>
      obtain ⟨_, _, _, _, hget, holdTy, hnewTy, rfl⟩ := writeRam_ok hw
      exact ⟨pIH.1.trans vIH.1,
        (pIH.2.trans vIH.2).trans (MutRam.TypePreserving.set_same_type hget (hnewTy.trans holdTy.symm))⟩
  | allocSlice _ _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1,
        (h1.2.trans h2.2).trans (MutRam.TypePreserving.append_replicate _ _ _)⟩
  | sliceRead _ _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  | sliceWrite _ _ _ _ _ hcell hexTy hvalTy h1 h2 h3 =>
      exact ⟨(h1.1.trans h2.1).trans h3.1,
        ((h1.2.trans h2.2).trans h3.2).trans
          (MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm))⟩
  | sliceSub _ _ _ _ _ _ h1 h2 h3 =>
      exact ⟨(h1.1.trans h2.1).trans h3.1, (h1.2.trans h2.2).trans h3.2⟩
  | letValue _ _ _ h1 h2 | binary _ _ _ h1 h2 | assertEq _ _ _ h1 h2
  | ptrEq _ _ _ _ h1 h2 | mutPtrEq _ _ _ _ h1 h2 | call _ _ h1 h2
  | matchValue _ _ _ h1 h2 | cons _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem TimedEvalExpr.toExact [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : TimedEvalExpr program locals expr before t rts result after t' rts') :
    ExactEvalExpr program locals expr before result after := by
  induction h using TimedEvalExpr.rec
    (motive_2 := fun l es b _ _ vs a _ _ _ => ExactEvalArgs program l es b vs a)
    (motive_3 := fun n as b _ _ r a _ _ _ => ExactEvalFn program n as b r a) with
  | literal => exact .literal
  | var hf => exact .var hf
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ hp ih => exact .project ih hp
  | letValue _ hm _ h1 h2 => exact .letValue h1 hm h2
  | store _ ih => exact .store ih
  | load _ hl ih => exact .load ih hl
  | alloc _ ih => exact .alloc ih
  | read _ hr _ _ ih => exact .read ih hr
  | write _ _ _ hw _ _ h1 h2 => exact .write h1 h2 hw
  | allocSlice _ _ hb h1 h2 => exact .allocSlice h1 h2 hb
  | sliceLen _ ih => exact .sliceLen ih
  | sliceRead _ _ hb hin hget hty _ _ h1 h2 => exact .sliceRead h1 h2 hb hin hget hty
  | sliceWrite _ _ _ hb hin hcell hex hval _ _ h1 h2 h3 =>
      exact .sliceWrite h1 h2 h3 hb hin hcell hex hval
  | sliceSub _ _ _ hsb hlb hin h1 h2 h3 => exact .sliceSub h1 h2 h3 hsb hlb hin
  | hint _ ht ih => exact .hint ih ht
  | neg _ hn ih => exact .neg ih hn
  | binary _ _ ho h1 h2 => exact .binary h1 h2 ho
  | assertEq _ _ he h1 h2 => exact .assertEq h1 h2 he
  | ptrEq _ _ b1 b2 h1 h2 => exact .ptrEq h1 h2 b1 b2
  | mutPtrEq _ _ b1 b2 h1 h2 => exact .mutPtrEq h1 h2 b1 b2
  | call _ _ h1 h2 => exact .call h1 h2
  | matchValue _ hs _ h1 h2 => exact .matchValue h1 hs h2
  | nil => exact .nil
  | cons _ _ h1 h2 => exact .cons h1 h2
  | pure _ he => exact he
  | mutable _ hp _ ih => exact .intro hp ih

theorem TimedEvalFn.toExact [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : TimedEvalFn program name args before t rts result after t' rts') :
    ExactEvalFn program name args before result after := by
  cases h with
  | pure _ he => exact he
  | mutable _ hp body => exact .intro hp body.toExact

theorem TimedEvalExpr.mono [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : TimedEvalExpr program locals expr before t rts result after t' rts') :
    t ≤ t' ∧ before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 := by
  induction h using TimedEvalExpr.rec
    (motive_2 := fun _ _ b t _ _ a t' _ _ =>
      t ≤ t' ∧ b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2)
    (motive_3 := fun _ _ b t _ _ a t' _ _ =>
      t ≤ t' ∧ b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2) with
  | literal | var | nil => exact ⟨le_rfl, List.prefix_refl _, MutRam.TypePreserving.refl _⟩
  | tuple _ ih | construct _ ih | project _ _ ih | load _ _ ih | sliceLen _ ih
  | hint _ _ ih | neg _ _ ih => exact ih
  | store _ ih => exact ⟨ih.1, ih.2.1.trans ⟨[_], rfl⟩, ih.2.2⟩
  | alloc _ ih =>
      exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2.trans (MutRam.TypePreserving.append_singleton _ _)⟩
  | read _ _ _ _ ih => exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2⟩
  | write _ _ _ hw _ _ h1 h2 =>
      obtain ⟨_, _, _, _, hget, holdTy, hnewTy, rfl⟩ := writeRam_ok hw
      exact ⟨Nat.le_succ_of_le (h1.1.trans h2.1), h1.2.1.trans h2.2.1,
        (h1.2.2.trans h2.2.2).trans
          (MutRam.TypePreserving.set_same_type hget (hnewTy.trans holdTy.symm))⟩
  | allocSlice _ _ _ h1 h2 =>
      exact ⟨Nat.le_trans (h1.1.trans h2.1) (Nat.le_add_right _ _), h1.2.1.trans h2.2.1,
        (h1.2.2.trans h2.2.2).trans (MutRam.TypePreserving.append_replicate _ _ _)⟩
  | sliceRead _ _ _ _ _ _ _ _ h1 h2 =>
      exact ⟨Nat.le_succ_of_le (h1.1.trans h2.1), h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  | sliceWrite _ _ _ _ _ hcell hexTy hvalTy _ _ h1 h2 h3 =>
      exact ⟨Nat.le_succ_of_le ((h1.1.trans h2.1).trans h3.1),
        (h1.2.1.trans h2.2.1).trans h3.2.1,
        ((h1.2.2.trans h2.2.2).trans h3.2.2).trans
          (MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm))⟩
  | sliceSub _ _ _ _ _ _ h1 h2 h3 =>
      exact ⟨(h1.1.trans h2.1).trans h3.1, (h1.2.1.trans h2.2.1).trans h3.2.1,
        (h1.2.2.trans h2.2.2).trans h3.2.2⟩
  | letValue _ _ _ h1 h2 | binary _ _ _ h1 h2 | assertEq _ _ _ h1 h2
  | ptrEq _ _ _ _ h1 h2 | mutPtrEq _ _ _ _ h1 h2 | call _ _ h1 h2
  | matchValue _ _ _ h1 h2 | cons _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  | pure _ he =>
      cases he with
      | intro _ body =>
          have hm := ExactEvalExpr.store_mono body
          exact ⟨le_rfl, hm.1, MutRam.TypePreserving.refl _⟩
  | mutable _ _ _ ih => exact ⟨Nat.le_of_succ_le ih.1, ih.2.1, ih.2.2⟩

theorem TimedEvalArgs.mono [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {exprs : List (MutExpr F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {vals : List (MutSourceValue F)}
    (h : TimedEvalArgs program locals exprs before t rts vals after t' rts') :
    t ≤ t' ∧ before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 :=
  (TimedEvalExpr.tuple h).mono

theorem TimedEvalFn.mono [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : TimedEvalFn program name args before t rts result after t' rts') :
    t ≤ t' ∧ before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 := by
  cases h with
  | pure _ he =>
      cases he with
      | intro _ body => exact ⟨le_rfl, (ExactEvalExpr.store_mono body).1, MutRam.TypePreserving.refl _⟩
  | mutable _ _ body =>
      have hm := body.mono
      exact ⟨Nat.le_of_succ_le hm.1, hm.2.1, hm.2.2⟩

private theorem exactEvalExpr_toTimed_aux [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ())
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after) :
    ∀ (t : Nat) (rts : List Nat), rts.length = before.2.length → (∀ x ∈ rts, x < t) →
    ∃ t' rts',
      TimedEvalExpr program locals expr before t rts result after t' rts' ∧
      t ≤ t' ∧ rts'.length = after.2.length ∧ ∀ x ∈ rts', x < t' := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun l es b vs a _ => ∀ (t : Nat) (rts : List Nat),
      rts.length = b.2.length → (∀ x ∈ rts, x < t) →
      ∃ t' rts', TimedEvalArgs program l es b t rts vs a t' rts' ∧
        t ≤ t' ∧ rts'.length = a.2.length ∧ ∀ x ∈ rts', x < t')
    (motive_3 := fun n as b r a _ => ∀ (t : Nat) (rts : List Nat),
      rts.length = b.2.length → (∀ x ∈ rts, x < t) →
      ∃ t' rts', TimedEvalFn program n as b t rts r a t' rts' ∧
        t ≤ t' ∧ rts'.length = a.2.length ∧ ∀ x ∈ rts', x < t') with
  | literal => intro t rts hl hlt; exact ⟨t, rts, .literal, le_rfl, hl, hlt⟩
  | var hf => intro t rts hl hlt; exact ⟨t, rts, .var hf, le_rfl, hl, hlt⟩
  | tuple _ ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .tuple he, hle, hl', hlt''⟩
  | construct _ ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .construct he, hle, hl', hlt''⟩
  | project _ hp ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .project he hp, hle, hl', hlt''⟩
  | letValue _ hm _ ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .letValue h1 hm h2, hle1.trans hle2, hl', hlt''⟩
  | store _ ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .store he, hle, hl', hlt''⟩
  | load _ hload ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .load he hload, hle, hl', hlt''⟩
  | alloc _ ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      refine ⟨t' + 1, rts' ++ [t'], .alloc he, Nat.le_succ_of_le hle, by simp [hl'], ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_succ_of_lt (hlt'' x hx)
      · simp only [List.mem_singleton] at hx; omega
  | read _ hread ih =>
      intro t rts hl hlt
      obtain ⟨target, addr, rfl, hget, _⟩ := readRam_ok hread
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      have hidx : addr < rts'.length := by rw [hl']; exact (List.getElem?_eq_some_iff.mp hget).1
      have htsAt : rts'[addr]? = some rts'[addr] := List.getElem?_eq_getElem hidx
      have hprevLt : rts'[addr] < t' := hlt'' rts'[addr] (List.getElem_mem hidx)
      refine ⟨t' + 1, rts'.set addr t', .read he hread htsAt hprevLt,
        Nat.le_succ_of_le hle, by simp [hl'], ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt'' x hx)
      · exact Nat.lt_succ_self _
  | write _ _ hw ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨target, addr, oldVal, rfl, hget, _, _, rfl⟩ := writeRam_ok hw
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      have hidx : addr < rts'.length := by rw [hl']; exact (List.getElem?_eq_some_iff.mp hget).1
      have htsAt : rts'[addr]? = some rts'[addr] := List.getElem?_eq_getElem hidx
      have hprevLt : rts'[addr] < t' := hlt'' rts'[addr] (List.getElem_mem hidx)
      refine ⟨t' + 1, rts'.set addr t', .write h1 h2 hget hw htsAt hprevLt,
        Nat.le_succ_of_le (hle1.trans hle2), by simp [hl'], ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt'' x hx)
      · exact Nat.lt_succ_self _
  | @allocSlice _ _ _ _ _ _ _ _ len _ _ hlenB ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      refine ⟨t' + len, rts' ++ (List.range len).map (fun k => t' + k),
        .allocSlice h1 h2 hlenB, by omega, by simp [hl'], ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := hlt'' x hx; omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hk
        omega
  | sliceLen _ ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .sliceLen he, hle, hl', hlt''⟩
  | @sliceRead _ _ _ _ _ _ _ target base len idx _ _ hidxB hIn hget hty ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      have hidx : base + idx < rts'.length := by
        rw [hl']; exact (List.getElem?_eq_some_iff.mp hget).1
      have htsAt : rts'[base + idx]? = some rts'[base + idx] := List.getElem?_eq_getElem hidx
      have hprevLt : rts'[base + idx] < t' := hlt'' _ (List.getElem_mem hidx)
      refine ⟨t' + 1, rts'.set (base + idx) t',
        .sliceRead h1 h2 hidxB hIn hget hty htsAt hprevLt,
        by omega, by simp [hl'], ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt'' x hx)
      · exact Nat.lt_succ_self _
  | @sliceWrite _ _ _ _ _ _ _ _ _ target base len idx _ _ _ _ hidxB hIn hcell hexTy hvalTy ih1 ih2 ih3 =>
      intro t rts hl hlt
      obtain ⟨t1, rts1, h1, hle1, hl1, hlt1⟩ := ih1 t rts hl hlt
      obtain ⟨t2, rts2, h2, hle2, hl2, hlt2⟩ := ih2 t1 rts1 hl1 hlt1
      obtain ⟨t', rts', h3, hle3, hl', hlt''⟩ := ih3 t2 rts2 hl2 hlt2
      have hidx : base + idx < rts'.length := by
        rw [hl']; exact (List.getElem?_eq_some_iff.mp hcell).1
      have htsAt : rts'[base + idx]? = some rts'[base + idx] := List.getElem?_eq_getElem hidx
      have hprevLt : rts'[base + idx] < t' := hlt'' _ (List.getElem_mem hidx)
      refine ⟨t' + 1, rts'.set (base + idx) t',
        .sliceWrite h1 h2 h3 hidxB hIn hcell hexTy hvalTy htsAt hprevLt,
        by omega, by simp [hl'], ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt'' x hx)
      · exact Nat.lt_succ_self _
  | sliceSub _ _ _ hstB hnlB hIn ih1 ih2 ih3 =>
      intro t rts hl hlt
      obtain ⟨t1, rts1, h1, hle1, hl1, hlt1⟩ := ih1 t rts hl hlt
      obtain ⟨t2, rts2, h2, hle2, hl2, hlt2⟩ := ih2 t1 rts1 hl1 hlt1
      obtain ⟨t', rts', h3, hle3, hl', hlt''⟩ := ih3 t2 rts2 hl2 hlt2
      exact ⟨t', rts', .sliceSub h1 h2 h3 hstB hnlB hIn, by omega, hl', hlt''⟩
  | hint _ ht ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .hint he ht, hle, hl', hlt''⟩
  | neg _ hn ih =>
      intro t rts hl hlt
      obtain ⟨t', rts', he, hle, hl', hlt''⟩ := ih t rts hl hlt
      exact ⟨t', rts', .neg he hn, hle, hl', hlt''⟩
  | binary _ _ ho ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .binary h1 h2 ho, hle1.trans hle2, hl', hlt''⟩
  | assertEq _ _ heq ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .assertEq h1 h2 heq, hle1.trans hle2, hl', hlt''⟩
  | ptrEq _ _ b1 b2 ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .ptrEq h1 h2 b1 b2, hle1.trans hle2, hl', hlt''⟩
  | mutPtrEq _ _ b1 b2 ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .mutPtrEq h1 h2 b1 b2, hle1.trans hle2, hl', hlt''⟩
  | call _ _ ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .call h1 h2, hle1.trans hle2, hl', hlt''⟩
  | matchValue _ hs _ ih1 ih2 =>
      intro t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .matchValue h1 hs h2, hle1.trans hle2, hl', hlt''⟩
  | nil =>
      rename_i t rts hl hlt
      exact ⟨t, rts, .nil, le_rfl, hl, hlt⟩
  | cons _ _ ih1 ih2 =>
      rename_i t rts hl hlt
      obtain ⟨tm, rtsm, h1, hle1, hlm, hltm⟩ := ih1 t rts hl hlt
      obtain ⟨t', rts', h2, hle2, hl', hlt''⟩ := ih2 tm rtsm hlm hltm
      exact ⟨t', rts', .cons h1 h2, hle1.trans hle2, hl', hlt''⟩
  | @intro name args locals body before' result' after' hprep hbody ih =>
      rename_i t rts hl hlt
      rcases before' with ⟨hB, rB⟩
      rcases after' with ⟨hA, rA⟩
      rcases prepareCall_spec hprep with fnCase | mapCase
      · obtain ⟨func, hfn, _, _, _, _⟩ := fnCase
        cases hmut : func.isMutable with
        | true =>
            have hsig : (program.findSignature? name).map (·.isMutable) = some true := by
              simp [MutProgram.findSignature?, hfn, hmut]
            obtain ⟨t', rts', htb, hle, hl', hlt''⟩ :=
              ih (t + 1) rts hl (fun x hx => Nat.lt_succ_of_lt (hlt x hx))
            exact ⟨t', rts', .mutable hsig hprep htb, Nat.le_of_succ_le hle, hl', hlt''⟩
        | false =>
            have hsig : (program.findSignature? name).map (·.isMutable) = some false := by
              simp [MutProgram.findSignature?, hfn, hmut]
            have hramEq : rA = rB :=
              pure_preserves_ram hcheck hfn hmut (.intro hprep hbody.toEvalExpr)
            subst hramEq
            exact ⟨t, rts, .pure hsig (.intro hprep hbody), le_rfl, hl, hlt⟩
      · obtain ⟨c, hfnNone, hlookup, _, rfl⟩ := mapCase
        obtain ⟨map, hmap, _⟩ := lookupMap_spec hlookup
        have hsig : (program.findSignature? name).map (·.isMutable) = some false := by
          simp [MutProgram.findSignature?, hfnNone, hmap]
        have hramEq : rA = rB :=
          evalExpr_pure_preserves_ram hcheck hbody.toEvalExpr (c.toExpr_pureSafe program)
        subst hramEq
        exact ⟨t, rts, .pure hsig (.intro hprep hbody), le_rfl, hl, hlt⟩

/-- Every `ExactEvalExpr` derivation in a typechecked program admits a valid timestamp
instrumentation `TimedEvalExpr` starting from any `(tStart, ramTs)` with `∀ t ∈ ramTs, t < tStart`. -/
theorem ExactEvalExpr.toTimed [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ())
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after)
    {t : Nat} {rts : List Nat} (hlen : rts.length = before.2.length) (hlt : ∀ x ∈ rts, x < t) :
    ∃ t' rts',
      TimedEvalExpr program locals expr before t rts result after t' rts' ∧
      t ≤ t' ∧ rts'.length = after.2.length ∧ ∀ x ∈ rts', x < t' :=
  exactEvalExpr_toTimed_aux hcheck h t rts hlen hlt

/-- Function-level corollary of `ExactEvalExpr.toTimed`. -/
theorem ExactEvalFn.toTimed [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ())
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalFn program name args before result after)
    {t : Nat} {rts : List Nat} (hlen : rts.length = before.2.length) (hlt : ∀ x ∈ rts, x < t) :
    ∃ t' rts',
      TimedEvalFn program name args before t rts result after t' rts' ∧
      t ≤ t' ∧ rts'.length = after.2.length ∧ ∀ x ∈ rts', x < t' := by
  cases h with
  | intro hprep hbody =>
      rcases before with ⟨hB, rB⟩
      rcases after with ⟨hA, rA⟩
      rcases prepareCall_spec hprep with fnCase | mapCase
      · obtain ⟨func, hfn, _, _, _, _⟩ := fnCase
        cases hmut : func.isMutable with
        | true =>
            have hsig : (program.findSignature? name).map (·.isMutable) = some true := by
              simp [MutProgram.findSignature?, hfn, hmut]
            obtain ⟨t', rts', htb, hle, hl', hlt''⟩ :=
              ExactEvalExpr.toTimed hcheck hbody hlen (fun x hx => Nat.lt_succ_of_lt (hlt x hx))
            exact ⟨t', rts', .mutable hsig hprep htb, Nat.le_of_succ_le hle, hl', hlt''⟩
        | false =>
            have hsig : (program.findSignature? name).map (·.isMutable) = some false := by
              simp [MutProgram.findSignature?, hfn, hmut]
            have hramEq : rA = rB :=
              pure_preserves_ram hcheck hfn hmut (.intro hprep hbody.toEvalExpr)
            subst hramEq
            exact ⟨t, rts, .pure hsig (.intro hprep hbody), le_rfl, hlen, hlt⟩
      · obtain ⟨c, hfnNone, hlookup, _, rfl⟩ := mapCase
        obtain ⟨map, hmap, _⟩ := lookupMap_spec hlookup
        have hsig : (program.findSignature? name).map (·.isMutable) = some false := by
          simp [MutProgram.findSignature?, hfnNone, hmap]
        have hramEq : rA = rB :=
          evalExpr_pure_preserves_ram hcheck hbody.toEvalExpr (c.toExpr_pureSafe program)
        subst hramEq
        exact ⟨t, rts, .pure hsig (.intro hprep hbody), le_rfl, hlen, hlt⟩

/-! ### Semantic Slice Validity Invariant (`ValueSlicesValid`) -/

/-- Every `MutSlice` inside a source value has `len < sliceBound` and all `len`
contiguous cells `[base, base + len)` live in `ram` with element type `target`. -/
def ValueSlicesValid (ram : MutRam F) : MutSourceValue F → Prop
  | .field _ | .ptr _ _ | .mutPtr _ _ => True
  | .mutSlice target base len =>
      len < sliceBound ∧
      ∀ k < len, (ram[base + k]?).map MutValue.type = some target
  | .tuple items | .construct _ _ items => ∀ v ∈ items, ValueSlicesValid ram v
termination_by v => sizeOf v

@[simp] theorem valueSlicesValid_field (ram : MutRam F) (x : F) :
    ValueSlicesValid ram (.field x) = True := by rw [ValueSlicesValid]

@[simp] theorem valueSlicesValid_ptr (ram : MutRam F) (ty : MutTy) (a : Nat) :
    ValueSlicesValid ram (.ptr ty a) = True := by rw [ValueSlicesValid]

@[simp] theorem valueSlicesValid_mutPtr (ram : MutRam F) (ty : MutTy) (a : Nat) :
    ValueSlicesValid ram (.mutPtr ty a) = True := by rw [ValueSlicesValid]

@[simp] theorem valueSlicesValid_mutSlice (ram : MutRam F) (target : MutTy) (base len : Nat) :
    ValueSlicesValid ram (.mutSlice target base len) =
      (len < sliceBound ∧ ∀ k < len, (ram[base + k]?).map MutValue.type = some target) := by
  rw [ValueSlicesValid]

@[simp] theorem valueSlicesValid_tuple (ram : MutRam F) (items : List (MutSourceValue F)) :
    ValueSlicesValid ram (.tuple items) = (∀ v ∈ items, ValueSlicesValid ram v) := by
  rw [ValueSlicesValid]

@[simp] theorem valueSlicesValid_construct (ram : MutRam F) (en cn : String)
    (items : List (MutSourceValue F)) :
    ValueSlicesValid ram (.construct en cn items) = (∀ v ∈ items, ValueSlicesValid ram v) := by
  rw [ValueSlicesValid]

def EnvSlicesValid (ram : MutRam F) (env : MutEnvironment F Nat) : Prop :=
  ∀ b ∈ env, ValueSlicesValid ram b.2

def HeapSlicesValid (ram : MutRam F) (heap : MutHeap F) : Prop :=
  ∀ v ∈ heap, ValueSlicesValid ram v

def RamSlicesValid (ram₁ ram₂ : MutRam F) : Prop :=
  ∀ v ∈ ram₂, ValueSlicesValid ram₁ v

theorem ValueSlicesValid.mono {ram ram' : MutRam F} (h : MutRam.TypePreserving ram ram')
    {v : MutSourceValue F} (hv : ValueSlicesValid ram v) : ValueSlicesValid ram' v :=
  match v, hv with
  | .field _, _ | .ptr _ _, _ | .mutPtr _ _, _ => by simp
  | .mutSlice target base len, hv => by
      simp only [valueSlicesValid_mutSlice] at hv ⊢
      refine ⟨hv.1, fun k hk => ?_⟩
      have hkR := hv.2 k hk
      cases hget : ram[base + k]? with
      | none => simp [hget] at hkR
      | some cell =>
          have hlt : base + k < ram.length := (List.getElem?_eq_some_iff.mp hget).1
          rw [h.2 (base + k) hlt]
          exact hkR
  | .tuple items, hv => by
      simp only [valueSlicesValid_tuple] at hv ⊢
      intro x hx
      exact ValueSlicesValid.mono h (hv x hx)
  | .construct _ _ items, hv => by
      simp only [valueSlicesValid_construct] at hv ⊢
      intro x hx
      exact ValueSlicesValid.mono h (hv x hx)
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

theorem EnvSlicesValid.mono {ram ram' : MutRam F} (h : MutRam.TypePreserving ram ram')
    {env : MutEnvironment F Nat} (he : EnvSlicesValid ram env) : EnvSlicesValid ram' env :=
  fun b hb => (he b hb).mono h

theorem HeapSlicesValid.mono {ram ram' : MutRam F} (h : MutRam.TypePreserving ram ram')
    {heap : MutHeap F} (hh : HeapSlicesValid ram heap) : HeapSlicesValid ram' heap :=
  fun v hv => (hh v hv).mono h

theorem RamSlicesValid.mono {ram ram' : MutRam F} (h : MutRam.TypePreserving ram ram')
    {cells : MutRam F} (hr : RamSlicesValid ram cells) : RamSlicesValid ram' cells :=
  fun v hv => (hr v hv).mono h

@[simp] theorem envSlicesValid_append {ram : MutRam F} {l₁ l₂ : MutEnvironment F Nat} :
    EnvSlicesValid ram (l₁ ++ l₂) ↔ EnvSlicesValid ram l₁ ∧ EnvSlicesValid ram l₂ := by
  simp [EnvSlicesValid, or_imp, forall_and]

theorem ValueSlicesValid.of_constant (ram : MutRam F) (c : MutConstant F) :
    ValueSlicesValid ram c.toValue := by
  cases c with
  | field _ => simp [MutConstant.toValue, MutValue.mapAddress]
  | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
  | tuple xs =>
      simp only [MutConstant.toValue, MutValue.mapAddress, valueSlicesValid_tuple]
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ValueSlicesValid.of_constant ram x
  | construct _ _ xs =>
      simp only [MutConstant.toValue, MutValue.mapAddress, valueSlicesValid_construct]
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ValueSlicesValid.of_constant ram x
termination_by sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

theorem ValueSlicesValid.of_pointerFree {ram : MutRam F} {v : MutSourceValue F}
    (hpf : v.pointerFree = true) : ValueSlicesValid ram v :=
  match v, hpf with
  | .field _, _ | .ptr _ _, _ | .mutPtr _ _, _ => by simp
  | .mutSlice _ _ _, hpf => by simp [MutValue.pointerFree] at hpf
  | .tuple xs, hpf => by
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def,
        id_eq] at hpf
      simp only [valueSlicesValid_tuple]
      intro x hx
      exact ValueSlicesValid.of_pointerFree (hpf x hx)
  | .construct _ _ xs, hpf => by
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def,
        id_eq] at hpf
      simp only [valueSlicesValid_construct]
      intro x hx
      exact ValueSlicesValid.of_pointerFree (hpf x hx)
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

mutual
  theorem ValueSlicesValid.pattern_bindings [DecidableEq F] {ram : MutRam F}
      {pat : MutPattern F} {v : MutSourceValue F} {bs : MutEnvironment F Nat}
      (hv : ValueSlicesValid ram v) (hm : pat.bindings v = some bs) :
      EnvSlicesValid ram bs := by
    cases pat with
    | wildcard =>
        simp only [MutPattern.bindings, Option.some.injEq] at hm
        subst bs; intro _ h; cases h
    | bind name =>
        simp only [MutPattern.bindings, Option.some.injEq] at hm
        subst bs; simpa [EnvSlicesValid] using hv
    | literal lit =>
        cases v with
        | field x =>
            simp only [MutPattern.bindings] at hm
            split at hm
            · simp only [Option.some.injEq] at hm; subst bs; intro _ h; cases h
            · cases hm
        | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
            simp [MutPattern.bindings] at hm
    | tuple pats =>
        cases v with
        | tuple xs =>
            exact ValueSlicesValid.pattern_bindingsList (by simpa using hv)
              (by simpa [MutPattern.bindings] using hm)
        | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
            simp [MutPattern.bindings] at hm
    | construct name ctor pats =>
        cases v with
        | construct en cn xs =>
            simp only [MutPattern.bindings] at hm
            split at hm
            · exact ValueSlicesValid.pattern_bindingsList (by simpa using hv) hm
            · cases hm
        | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
            simp [MutPattern.bindings] at hm
  termination_by sizeOf pat

  theorem ValueSlicesValid.pattern_bindingsList [DecidableEq F] {ram : MutRam F}
      {pats : List (MutPattern F)} {vs : List (MutSourceValue F)} {bs : MutEnvironment F Nat}
      (hvs : ∀ v ∈ vs, ValueSlicesValid ram v) (hm : MutPattern.bindingsList pats vs = some bs) :
      EnvSlicesValid ram bs := by
    cases pats with
    | nil =>
        cases vs with
        | nil =>
            simp only [MutPattern.bindingsList, Option.some.injEq] at hm
            subst bs; intro _ h; cases h
        | cons => simp [MutPattern.bindingsList] at hm
    | cons pat pats =>
        cases vs with
        | nil => simp [MutPattern.bindingsList] at hm
        | cons v vs =>
            simp only [MutPattern.bindingsList] at hm
            obtain ⟨b1, hb1, r1⟩ := Option.bind_eq_some_iff.mp hm
            obtain ⟨b2, hb2, fin⟩ := Option.bind_eq_some_iff.mp r1
            simp only [Option.pure_def, Option.some.injEq] at fin
            subst bs
            exact envSlicesValid_append.mpr
              ⟨ValueSlicesValid.pattern_bindings (hvs v (by simp)) hb1,
               ValueSlicesValid.pattern_bindingsList (fun x hx => hvs x (by simp [hx])) hb2⟩
  termination_by sizeOf pats
end

theorem ValueSlicesValid.of_selectArm [DecidableEq F] {ram : MutRam F}
    {v : MutSourceValue F} {arms : List (MutPattern F × MutExpr F)}
    {bs : MutEnvironment F Nat} {body : MutExpr F}
    (hv : ValueSlicesValid ram v) (hsel : selectArm v arms = some (bs, body)) :
    EnvSlicesValid ram bs := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons arm rest ih =>
      rcases arm with ⟨pat, armBody⟩
      simp only [selectArm] at hsel
      cases hm : pat.bindings v with
      | some bs' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ValueSlicesValid.pattern_bindings hv hm
      | none =>
          simp only [hm] at hsel
          exact ih hsel

private theorem projectValue_ok_mem {v result : MutValue F A} {index : Nat}
    (h : projectValue v index = .ok result) :
    ∃ items, v = .tuple items ∧ result ∈ items := by
  cases v with
  | tuple items =>
      simp only [projectValue] at h
      cases hget : items[index]? with
      | none => simp [hget] at h
      | some item =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨items, rfl, List.mem_of_getElem? hget⟩
  | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
      simp [projectValue] at h

private theorem evalNeg_ok_field [Field F] {v result : MutValue F A}
    (h : evalNeg v = .ok result) : ∃ x, result = .field x := by
  cases v with
  | field x =>
      simp only [evalNeg, Except.ok.injEq] at h
      exact ⟨-x, h.symm⟩
  | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
      simp [evalNeg] at h

private theorem evalBinOp_ok_field [Field F] [DecidableEq F] {op : Aiur.BinOp}
    {l r result : MutValue F A} (h : evalBinOp op l r = .ok result) :
    ∃ x, result = .field x := by
  cases l with
  | field x =>
      cases r with
      | field y =>
          cases op with
          | add | sub | mul =>
              simp only [evalBinOp, Except.ok.injEq] at h
              exact ⟨_, h.symm⟩
          | div =>
              simp only [evalBinOp] at h
              split at h
              · cases h
              · simp only [Except.ok.injEq] at h
                exact ⟨_, h.symm⟩
      | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
          simp [evalBinOp] at h
  | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
      simp [evalBinOp] at h

theorem exactEvalExpr_preserves_slicesValid [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (heval : ExactEvalExpr program locals expr before result after)
    (hEnv : EnvSlicesValid before.2 locals)
    (hHeap : HeapSlicesValid before.2 before.1)
    (hRam : RamSlicesValid before.2 before.2) :
    MutRam.TypePreserving before.2 after.2 ∧
    ValueSlicesValid after.2 result ∧
    HeapSlicesValid after.2 after.1 ∧
    RamSlicesValid after.2 after.2 := by
  revert hEnv hHeap hRam
  induction heval using ExactEvalExpr.rec
    (motive_2 := fun locals _ before vals after _ =>
      EnvSlicesValid before.2 locals → HeapSlicesValid before.2 before.1 →
      RamSlicesValid before.2 before.2 →
      MutRam.TypePreserving before.2 after.2 ∧
      (∀ v ∈ vals, ValueSlicesValid after.2 v) ∧
      HeapSlicesValid after.2 after.1 ∧
      RamSlicesValid after.2 after.2)
    (motive_3 := fun _ args before res after _ =>
      (∀ a ∈ args, ValueSlicesValid before.2 a) → HeapSlicesValid before.2 before.1 →
      RamSlicesValid before.2 before.2 →
      MutRam.TypePreserving before.2 after.2 ∧
      ValueSlicesValid after.2 res ∧
      HeapSlicesValid after.2 after.1 ∧
      RamSlicesValid after.2 after.2) with
  | literal =>
      intro _ hH hR
      exact ⟨MutRam.TypePreserving.refl _, by simp, hH, hR⟩
  | var hf =>
      intro hE hH hR
      exact ⟨MutRam.TypePreserving.refl _, hE _ (List.mem_of_find?_eq_some hf), hH, hR⟩
  | tuple _ ih =>
      intro hE hH hR
      obtain ⟨hTP, hVs, hH', hR'⟩ := ih hE hH hR
      exact ⟨hTP, by simpa using hVs, hH', hR'⟩
  | construct _ ih =>
      intro hE hH hR
      obtain ⟨hTP, hVs, hH', hR'⟩ := ih hE hH hR
      exact ⟨hTP, by simpa using hVs, hH', hR'⟩
  | project _ hp ih =>
      intro hE hH hR
      obtain ⟨hTP, hV, hH', hR'⟩ := ih hE hH hR
      obtain ⟨items, rfl, hmem⟩ := projectValue_ok_mem hp
      simp only [valueSlicesValid_tuple] at hV
      exact ⟨hTP, hV _ hmem, hH', hR'⟩
  | letValue _ hm _ ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, hV1, hH1, hR1⟩ := ih1 hE hH hR
      have hE' := envSlicesValid_append.mpr
        ⟨ValueSlicesValid.pattern_bindings hV1 hm, hE.mono hTP1⟩
      obtain ⟨hTP2, hV2, hH2, hR2⟩ := ih2 hE' hH1 hR1
      exact ⟨hTP1.trans hTP2, hV2, hH2, hR2⟩
  | store _ ih =>
      intro hE hH hR
      obtain ⟨hTP, hV, hH', hR'⟩ := ih hE hH hR
      refine ⟨hTP, by simp, ?_, hR'⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hH' x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hV
  | load _ hload ih =>
      intro hE hH hR
      obtain ⟨hTP, _, hH', hR'⟩ := ih hE hH hR
      obtain ⟨_, _, _, hget, _⟩ := loadValue_ok hload
      exact ⟨hTP, hH' _ (List.mem_of_getElem? hget), hH', hR'⟩
  | alloc _ ih =>
      intro hE hH hR
      obtain ⟨hTP, hV, hH', hR'⟩ := ih hE hH hR
      refine ⟨hTP.trans (MutRam.TypePreserving.append_singleton _ _), by simp,
        hH'.mono (MutRam.TypePreserving.append_singleton _ _), ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hR' x hx).mono (MutRam.TypePreserving.append_singleton _ _)
      · simp only [List.mem_singleton] at hx; subst hx
        exact hV.mono (MutRam.TypePreserving.append_singleton _ _)
  | read _ hread ih =>
      intro hE hH hR
      obtain ⟨hTP, _, hH', hR'⟩ := ih hE hH hR
      obtain ⟨_, _, _, hget, _⟩ := readRam_ok hread
      exact ⟨hTP, hR' _ (List.mem_of_getElem? hget), hH', hR'⟩
  | write _ _ hw ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, _, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, hV2, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      obtain ⟨_, _, _, _, hget, holdTy, hnewTy, rfl⟩ := writeRam_ok hw
      have hTP' := MutRam.TypePreserving.set_same_type hget (hnewTy.trans holdTy.symm)
      refine ⟨(hTP1.trans hTP2).trans hTP', by simp, hH2.mono hTP', ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact (hR2 x hx).mono hTP'
      · exact hV2.mono hTP'
  | allocSlice _ _ hlenB ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, hV1, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      refine ⟨(hTP1.trans hTP2).trans (MutRam.TypePreserving.append_replicate _ _ _), ?_,
        hH2.mono (MutRam.TypePreserving.append_replicate _ _ _), ?_⟩
      · simp only [valueSlicesValid_mutSlice]
        refine ⟨hlenB, fun k hk => ?_⟩
        have hne0 := Nat.ne_zero_of_lt hk
        simp only [hne0, ↓reduceIte]
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]
        simp [hk]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hR2 x hx).mono (MutRam.TypePreserving.append_replicate _ _ _)
        · rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
          exact (hV1.mono hTP2).mono (MutRam.TypePreserving.append_replicate _ _ _)
  | sliceLen _ ih =>
      intro hE hH hR
      obtain ⟨hTP, _, hH', hR'⟩ := ih hE hH hR
      exact ⟨hTP, by simp, hH', hR'⟩
  | sliceRead _ _ _ _ hget _ ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, _, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      exact ⟨hTP1.trans hTP2, hR2 _ (List.mem_of_getElem? hget), hH2, hR2⟩
  | sliceWrite _ _ _ _ _ hcell hexTy hvalTy ih1 ih2 ih3 =>
      intro hE hH hR
      obtain ⟨hTP1, _, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      obtain ⟨hTP3, hV3, hH3, hR3⟩ := ih3 (hE.mono (hTP1.trans hTP2)) hH2 hR2
      have hTP' := MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm)
      refine ⟨((hTP1.trans hTP2).trans hTP3).trans hTP', by simp, hH3.mono hTP', ?_⟩
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact (hR3 x hx).mono hTP'
      · exact hV3.mono hTP'
  | sliceSub _ _ _ _ hnlB hIn ih1 ih2 ih3 =>
      intro hE hH hR
      obtain ⟨hTP1, hV1, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      obtain ⟨hTP3, _, hH3, hR3⟩ := ih3 (hE.mono (hTP1.trans hTP2)) hH2 hR2
      have hSlice := hV1.mono (hTP2.trans hTP3)
      simp only [valueSlicesValid_mutSlice] at hSlice
      refine ⟨(hTP1.trans hTP2).trans hTP3, ?_, hH3, hR3⟩
      simp only [valueSlicesValid_mutSlice]
      refine ⟨hnlB, fun k hk => ?_⟩
      have hne0 := Nat.ne_zero_of_lt hk
      simp only [hne0, ↓reduceIte, Nat.add_assoc]
      exact hSlice.2 (_ + k) (by omega)
  | hint _ _ ih =>
      intro hE hH hR
      obtain ⟨hTP, _, hH', hR'⟩ := ih hE hH hR
      exact ⟨hTP, ValueSlicesValid.of_constant _ _, hH', hR'⟩
  | neg _ hneg ih =>
      intro hE hH hR
      obtain ⟨hTP, _, hH', hR'⟩ := ih hE hH hR
      obtain ⟨x, rfl⟩ := evalNeg_ok_field hneg
      exact ⟨hTP, by simp, hH', hR'⟩
  | binary _ _ hcomp ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, _, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      obtain ⟨x, rfl⟩ := evalBinOp_ok_field hcomp
      exact ⟨hTP1.trans hTP2, by simp, hH2, hR2⟩
  | assertEq _ _ haeq ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, _, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      obtain ⟨_, _, rfl⟩ := evalAssertEq_ok.mp haeq
      exact ⟨hTP1.trans hTP2, by simp, hH2, hR2⟩
  | ptrEq _ _ _ _ ih1 ih2 | mutPtrEq _ _ _ _ ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, _, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, _, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      exact ⟨hTP1.trans hTP2, by simp, hH2, hR2⟩
  | call _ _ ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, hVs, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, hRes, hH2, hR2⟩ := ih2 hVs hH1 hR1
      exact ⟨hTP1.trans hTP2, hRes, hH2, hR2⟩
  | matchValue _ hsel _ ih1 ih2 =>
      intro hE hH hR
      obtain ⟨hTP1, hV1, hH1, hR1⟩ := ih1 hE hH hR
      have hE' := envSlicesValid_append.mpr
        ⟨ValueSlicesValid.of_selectArm hV1 hsel, hE.mono hTP1⟩
      obtain ⟨hTP2, hV2, hH2, hR2⟩ := ih2 hE' hH1 hR1
      exact ⟨hTP1.trans hTP2, hV2, hH2, hR2⟩
  | nil =>
      rename_i _ hH hR
      exact ⟨MutRam.TypePreserving.refl _, by simp, hH, hR⟩
  | cons _ _ ih1 ih2 =>
      rename_i hE hH hR
      obtain ⟨hTP1, hV1, hH1, hR1⟩ := ih1 hE hH hR
      obtain ⟨hTP2, hVs, hH2, hR2⟩ := ih2 (hE.mono hTP1) hH1 hR1
      refine ⟨hTP1.trans hTP2, ?_, hH2, hR2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hV1.mono hTP2
      · exact hVs x hx
  | intro hprep _ ih =>
      rename_i hArgs hH hR
      rcases prepareCall_spec hprep with fnCase | mapCase
      · obtain ⟨_, _, _, _, rfl, rfl⟩ := fnCase
        refine ih (fun b hb => hArgs b.2 (List.of_mem_zip hb).2) hH hR
      · obtain ⟨_, _, _, rfl, rfl⟩ := mapCase
        refine ih (fun _ h => by cases h) hH hR

/-- Context bundling ROM encoding, address injectivity, slice contiguity, and target predicates
on emitted sends, RAM operations, and `<SLICE_INIT:w>` operations for witness construction
(`lowerExpr_complete` / `lowerFunction_complete`). -/
structure WitnessContext [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (heapAddr ramAddr : Nat → F) (finalHeap : MutHeap F) (finalRam : MutRam F)
    (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) : Prop where
  heapInj : ∀ i < finalHeap.length, ∀ j < finalHeap.length, heapAddr i = heapAddr j → i = j
  ramInj : ∀ i < finalRam.length, ∀ j < finalRam.length, ramAddr i = ramAddr j → i = j
  smallCast : OfflineRam.SmallCast F sliceBound
  ramSliceContig : ∀ target base len,
    (∀ k < len, (finalRam[base + k]?).map MutValue.type = some target) →
    ∀ k < len, ramAddr (base + k) = ramAddr base + (k : F)
  heapInRom : ∀ i < finalHeap.length, ∀ s, finalHeap[i]? = some s →
    ∃ w, (heapAddr i, w) ∈ rom.entries ∧
      w.decode program.enums = some (mapDualAddress heapAddr ramAddr s)
  pureCallOk : ∀ name args sRes wArgs wRes,
    (program.findSignature? name).map (·.isMutable) = some false →
    (∃ h h' r, ExactEvalFn program name args (h, r) sRes (h', r)) →
    Compiler.DecodesValues program.enums wArgs (args.map (mapDualAddress heapAddr ramAddr)) →
    wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr sRes) →
    calls ⟨name, wArgs, wRes, none⟩
  mutCallOk : ∀ name args sRes tIn tOut wArgs wRes,
    (program.findSignature? name).map (·.isMutable) = some true →
    (∃ h h' r r' rts rts', TimedEvalFn program name args (h, r) tIn rts sRes (h', r') tOut rts') →
    Compiler.DecodesValues program.enums wArgs (args.map (mapDualAddress heapAddr ramAddr)) →
    wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr sRes) →
    calls ⟨name, wArgs, wRes, some ((tIn : F), (tOut : F))⟩
  allocOk : ∀ idx (val : MutSourceValue F) (tCur : Nat) (wNew : MutWireValue F),
    wNew.decode program.enums = some (mapDualAddress heapAddr ramAddr val) →
    ramPred ⟨.alloc, wNew.words.length, ramAddr idx, 0, (tCur : F), ⟨wNew.type, []⟩, wNew⟩
  readOk : ∀ idx (val : MutSourceValue F) (prevTs curTs : Nat) (wVal : MutWireValue F),
    prevTs < curTs →
    wVal.decode program.enums = some (mapDualAddress heapAddr ramAddr val) →
    ramPred ⟨.read, wVal.words.length, ramAddr idx, (prevTs : F), (curTs : F), wVal, wVal⟩
  writeOk : ∀ idx (oldVal newVal : MutSourceValue F) (prevTs curTs : Nat)
    (wOld wNew : MutWireValue F),
    prevTs < curTs →
    wOld.decode program.enums = some (mapDualAddress heapAddr ramAddr oldVal) →
    wNew.decode program.enums = some (mapDualAddress heapAddr ramAddr newVal) →
    ramPred ⟨.write, wNew.words.length, ramAddr idx, (prevTs : F), (curTs : F), wOld, wNew⟩
  sliceInitOk : ∀ baseIdx len (initVal : MutSourceValue F) (tIn : Nat) (wInit : MutWireValue F),
    1 ≤ len → len < sliceBound →
    wInit.decode program.enums = some (mapDualAddress heapAddr ramAddr initVal) →
    sliceInitPred ⟨wInit.words.length, (tIn : F), (len : F), wInit,
      ramAddr baseIdx, ((tIn + len : Nat) : F)⟩

private theorem getElem?_of_prefix {xs ys : List α} (h : xs <+: ys) {i : Nat} {x : α}
    (hx : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact hx

private theorem decoded_env_types [Field F] [DecidableEq F] {decls : MutDeclarations}
    {locals : Compiler.Locals F} {a : Var → F} {hA rA : Nat → F} {sLocals : MutEnvironment F Nat}
    (hdec : Compiler.DecodesEnvironment decls (Compiler.localsEnvironment locals a)
      (mapDualEnv hA rA sLocals)) :
    environmentTypes sLocals = locals.map fun p => (p.1, p.2.type) := by
  have go : ∀ {ls : Compiler.Locals F} {ss : MutEnvironment F Nat},
      Compiler.DecodesEnvironment decls (Compiler.localsEnvironment ls a) (mapDualEnv hA rA ss) →
      environmentTypes ss = ls.map fun p => (p.1, p.2.type) := by
    intro ls ss h
    induction ls generalizing ss with
    | nil =>
        cases ss with
        | nil => rfl
        | cons => simp [Compiler.localsEnvironment, mapDualEnv] at h
    | cons p ps ih =>
        cases ss with
        | nil => simp [Compiler.localsEnvironment, mapDualEnv] at h
        | cons q qs =>
            simp only [Compiler.localsEnvironment, mapDualEnv, List.map_cons,
              List.forall₂_cons] at h
            rcases h with ⟨⟨hname, hval⟩, htail⟩
            have hty := (MutWireValue.decode_spec hval).1
            simp only [mapDualAddress_type, Compiler.MutWireValue.type_map] at hty
            simp only [environmentTypes, List.map_cons, hname, hty]
            congr 1
            exact ih htail
  exact go hdec

private theorem decoded_env_wellFormed [Field F] [DecidableEq F] {decls : MutDeclarations}
    {ws : List (String × MutWireValue F)} {hA rA : Nat → F} {sLocals : MutEnvironment F Nat}
    (hdec : Compiler.DecodesEnvironment decls ws (mapDualEnv hA rA sLocals)) :
    sLocals.WellFormed decls := by
  induction sLocals generalizing ws with
  | nil => intro _ hm; cases hm
  | cons p ps ih =>
      cases ws with
      | nil => simp [mapDualEnv] at hdec
      | cons w ws =>
          simp only [mapDualEnv, List.map_cons, List.forall₂_cons] at hdec
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · have hwf := (MutWireValue.decode_spec hdec.1.2).2.1
            simpa [mapDualAddress_wellFormed] using hwf
          · exact ih hdec.2 b hb

private def LowerExprCompleteP [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (heapAddr ramAddr : Nat → F) (finalHeap : MutHeap F)
    (finalRam : MutRam F) (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F},
    sizeOf expr ≤ n →
    Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after) →
    ∀ {initial : Var → F}, before.WellFormed →
    before.Valid rom calls ramPred sliceInitPred initial →
    Compiler.LocalsBounded before.nextVar locals →
    enable.inBounds before.nextVar = true →
    curTs.inBounds before.nextVar = true →
    enable.denote initial = 1 →
    ∀ {sLocals : MutEnvironment F Nat},
    Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals) →
    ∀ {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
      {sVal : MutSourceValue F},
    TimedEvalExpr program sLocals expr (heap, ram) tStart rts sVal (heap', ram') tEnd rts' →
    heap.WellFormed program.enums → ram.WellFormed program.enums →
    EnvSlicesValid ram sLocals → HeapSlicesValid ram heap → RamSlicesValid ram ram →
    heap' <+: finalHeap → MutRam.TypePreserving ram' finalRam →
    (isMutable = true → curTs.denote initial = (tStart : F)) →
    tEnd ≤ 2 ^ 48 →
    ∃ a, Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      Compiler.Bounded after.nextVar res.value ∧
      res.nextTs.inBounds after.nextVar = true ∧
      (res.value.map (ArithExpr.denote a)).decode program.enums =
        some (mapDualAddress heapAddr ramAddr sVal) ∧
      (isMutable = true → res.nextTs.denote a = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums

private def LowerArgsCompleteP [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (heapAddr ramAddr : Nat → F) (finalHeap : MutHeap F)
    (finalRam : MutRam F) (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Compiler.Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : Compiler.BuildState F},
    sizeOf args ≤ n →
    Compiler.lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after) →
    ∀ {initial : Var → F}, before.WellFormed →
    before.Valid rom calls ramPred sliceInitPred initial →
    Compiler.LocalsBounded before.nextVar locals →
    enable.inBounds before.nextVar = true →
    curTs.inBounds before.nextVar = true →
    enable.denote initial = 1 →
    ∀ {sLocals : MutEnvironment F Nat},
    Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals) →
    ∀ {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
      {sVals : List (MutSourceValue F)},
    TimedEvalArgs program sLocals args (heap, ram) tStart rts sVals (heap', ram') tEnd rts' →
    heap.WellFormed program.enums → ram.WellFormed program.enums →
    EnvSlicesValid ram sLocals → HeapSlicesValid ram heap → RamSlicesValid ram ram →
    heap' <+: finalHeap → MutRam.TypePreserving ram' finalRam →
    (isMutable = true → curTs.denote initial = (tStart : F)) →
    tEnd ≤ 2 ^ 48 →
    ∃ a, Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ v ∈ vals, Compiler.Bounded after.nextVar v) ∧
      nextTs.inBounds after.nextVar = true ∧
      Compiler.DecodesValues program.enums (vals.map (MutWireValue.map (ArithExpr.denote a)))
        (sVals.map (mapDualAddress heapAddr ramAddr)) ∧
      (isMutable = true → nextTs.denote a = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums

private def LowerArmsCompleteP [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (heapAddr ramAddr : Nat → F) (finalHeap : MutHeap F)
    (finalRam : MutRam F) (calls : MutMessage F → Prop) (ramPred : RamOpEval F → Prop)
    (sliceInitPred : SliceInitOpEval F → Prop) (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {scrutinee : Compiler.Symbolic F} {scrutTs : ArithExpr F} {result : Compiler.Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : Compiler.BuildState F},
    sizeOf arms ≤ n →
    Compiler.lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after) →
    ∀ {initial : Var → F}, before.WellFormed →
    before.Valid rom calls ramPred sliceInitPred initial →
    Compiler.LocalsBounded before.nextVar locals →
    Compiler.Bounded before.nextVar scrutinee →
    scrutTs.inBounds before.nextVar = true →
    Compiler.Bounded before.nextVar result →
    (∀ tJ, tJoinOpt = some tJ → tJ.inBounds before.nextVar = true) →
    remaining.inBounds before.nextVar = true →
    remaining.denote initial = 1 →
    ∀ {sScrut sVal : MutSourceValue F},
    (scrutinee.map (ArithExpr.denote initial)).decode program.enums =
      some (mapDualAddress heapAddr ramAddr sScrut) →
    (result.map (ArithExpr.denote initial)).decode program.enums =
      some (mapDualAddress heapAddr ramAddr sVal) →
    ∀ {sLocals : MutEnvironment F Nat},
    Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals) →
    ∀ {binds : MutEnvironment F Nat} {body : MutExpr F},
    selectArm sScrut arms = some (binds, body) →
    ∀ {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat},
    TimedEvalExpr program (binds ++ sLocals) body (heap, ram) tStart rts
      sVal (heap', ram') tEnd rts' →
    heap.WellFormed program.enums → ram.WellFormed program.enums →
    ValueSlicesValid ram sScrut →
    EnvSlicesValid ram sLocals → HeapSlicesValid ram heap → RamSlicesValid ram ram →
    heap' <+: finalHeap → MutRam.TypePreserving ram' finalRam →
    (isMutable = true → scrutTs.denote initial = (tStart : F)) →
    (∀ tJ, tJoinOpt = some tJ → tJ.denote initial = (tEnd : F)) →
    (∀ tJ, tJoinOpt = some tJ → isMutable = true) →
    tEnd ≤ 2 ^ 48 →
    ∃ a, Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ s ∈ armInfo.map Prod.fst, s.inBounds after.nextVar = true) ∧
      ((armInfo.map Prod.fst).map (ArithExpr.denote a)).Pairwise (fun x y => x * y = 0) ∧
      ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums

private theorem lowerExpr_complete_step [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {n : Nat}
    (ihExpr : LowerExprCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n)
    (ihArgs : LowerArgsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n)
    (ihArms : LowerArmsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n) :
    LowerExprCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred (n + 1) := by
  intro function isMutable locals enable curTs expr res before after hsz compiled
    initial hwf hv hlb he ht hact sLocals hdecLoc heap heap' ram ram' tStart tEnd rts rts' sVal
    heval hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  cases expr with
  | literal value =>
      cases heval
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerExpr] using compiled)
      exact ⟨initial, .refl hwf hv, Compiler.bounded_field.mpr rfl, ht,
        by simpa [mapDualAddress, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
          Compiler.decode_field program.enums value,
        htStart, hHeapWf, hRamWf⟩
  | var name =>
      cases heval with
      | var hlookup =>
          cases hf : locals.find? (·.1 == name) with
          | none => simp [Compiler.lowerExpr, hf] at compiled
          | some pair =>
              rcases pair with ⟨key, val⟩
              have hkey : key = name := by simpa using List.find?_some hf
              subst key
              obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp
                (by simpa only [Compiler.lowerExpr, hf] using compiled)
              obtain ⟨wFound, hwFind, hwDec⟩ :=
                Compiler.DecodesEnvironment.find hdecLoc name (Compiler.localsEnvironment_find hf)
              have hmapF := mapDualEnv_find heapAddr ramAddr hlookup
              have hwEq : wFound = mapDualAddress heapAddr ramAddr sVal :=
                (Prod.mk.inj (Option.some.inj (hwFind.symm.trans hmapF))).2
              exact ⟨initial, .refl hwf hv, hlb _ (List.mem_of_find?_eq_some hf), ht,
                hwEq ▸ hwDec, htStart, hHeapWf, hRamWf⟩
  | tuple items =>
      cases heval with
      | tuple hitems =>
          simp only [Compiler.lowerExpr] at compiled
          obtain ⟨⟨vals, ts', evs⟩, _, hargs, fin⟩ := Compiler.bind_ok.mp compiled
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          obtain ⟨a, ext, bs, bt, hdec, hts', hHW, hRW⟩ :=
            ihArgs (by simp at hsz; omega) hargs hwf hv hlb he ht hact hdecLoc
              hitems hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
          exact ⟨a, ext, Compiler.bounded_tuple.mpr bs, bt,
            by simpa only [Compiler.MutWireValue.map_tuple, mapDualAddress] using
              Compiler.decode_tuple hdecls htags hdec, hts', hHW, hRW⟩
  | construct name ctor args =>
      cases heval with
      | construct hitems =>
          cases hf : program.enums.findEnum? name with
          | none => simp [Compiler.lowerExpr, hf] at compiled
          | some defn =>
              cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
              | none => simp [Compiler.lowerExpr, hf, hi] at compiled
              | some constructor =>
                  have hctorName : constructor.name = ctor := by
                    simpa using List.findIdx_of_getElem?_eq_some hi
                  simp only [Compiler.lowerExpr, hf, hi] at compiled
                  obtain ⟨⟨vals, ts', evs⟩, _, hargs, r1⟩ := Compiler.bind_ok.mp compiled
                  split at r1
                  · simp at r1
                  · rename_i htys
                    have htys' : vals.map MutWireValue.type = constructor.fields := by simpa using htys
                    obtain ⟨layout, _, hl, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨hlay, rfl⟩ := Compiler.getLayout_eq hl
                    split at r2
                    · simp at r2
                    · obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r2
                      obtain ⟨a, ext, bs, bt, hdec, hts', hHW, hRW⟩ :=
                        ihArgs (by simp at hsz; omega) hargs hwf hv hlb he ht hact hdecLoc
                          hitems hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
                      have hdecCon := Compiler.decode_construct hdecls htags hf hi hdec
                        (by simpa [List.map_map, Function.comp_def] using htys') hlay
                      have hmapWire :
                          (MutWireValue.mk (.enum name)
                            (MutLayout.enumWords defn.constructors.length
                              (.const ((defn.constructors.findIdx (·.name == ctor) : Nat) : F))
                              (vals.flatMap MutWireValue.words ++
                                List.replicate (layout.width -
                                  MutLayout.tagWidth defn.constructors.length -
                                  (vals.flatMap MutWireValue.words).length) (.const 0)))).map
                            (ArithExpr.denote a) =
                          MutWireValue.mk (.enum name)
                            (MutLayout.enumWords defn.constructors.length
                              ((defn.constructors.findIdx (·.name == ctor) : Nat) : F)
                              ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                                MutWireValue.words ++
                                List.replicate (layout.width -
                                  MutLayout.tagWidth defn.constructors.length -
                                  ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                                    MutWireValue.words).length) 0)) := by
                        have hflat : (vals.flatMap MutWireValue.words).map (ArithExpr.denote a) =
                            (vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                              MutWireValue.words := by
                          simp [List.map_flatMap, List.flatMap_map]
                        have hflatLen :
                            ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                              MutWireValue.words).length =
                            (vals.flatMap MutWireValue.words).length := by
                          rw [← hflat, List.length_map]
                        simp only [MutWireValue.map, Compiler.enumWords_map, List.map_append,
                          List.map_replicate, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                          hflat, hflatLen]
                      rw [hctorName] at hdecCon
                      refine ⟨a, ext, ?_, bt, by simp only [mapDualAddress]; rw [hmapWire]; exact hdecCon, hts', hHW, hRW⟩
                      unfold Compiler.Bounded
                      refine Compiler.enumWords_all _ _ _ rfl ?_
                      intro p hp
                      simp only [List.mem_append] at hp
                      rcases hp with hp | hp
                      · obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                        exact bs w hw p hpw
                      · have h0 := List.eq_of_mem_replicate hp
                        subst p; rfl
  | project e idx =>
      obtain ⟨input, hsub, hproj⟩ : ∃ input,
          TimedEvalExpr program sLocals e (heap, ram) tStart rts input (heap', ram') tEnd rts' ∧
          projectValue input idx = .ok sVal := by
        cases heval; exact ⟨_, ‹_›, ‹_›⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨v, _, he', r1⟩ := Compiler.bind_ok.mp compiled
      rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | tuple tys =>
          dsimp only at r1
          obtain ⟨items, _, hs, r2⟩ := Compiler.bind_ok.mp r1
          obtain ⟨rfl, _, _, _⟩ := Compiler.splitValues_spec hs
          cases hp : items[idx]? with
          | none => simp [hp] at r2
          | some proj =>
              obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [hp] using r2)
              obtain ⟨a, ext, bv, bt, hdec, hts', hHW, hRW⟩ :=
                ihExpr (by simp at hsz; omega) he' hwf hv hlb he ht hact hdecLoc
                  hsub hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
              obtain ⟨wVals, hwTup, hdecItems⟩ := Compiler.splitValues_decode hdecls hs hdec
              obtain ⟨wItem, hwAt, hwDec⟩ := Compiler.DecodesValues.getElem hdecItems
                (i := idx) (w := proj.map (ArithExpr.denote a)) (by simp [List.getElem?_map, hp])
              cases input with
              | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
                  simp [projectValue] at hproj
              | tuple sVals =>
                  simp only [mapDualAddress, MutValue.tuple.injEq] at hwTup
                  cases hget : sVals[idx]? with
                  | none => simp [projectValue, hget] at hproj
                  | some sItem =>
                      simp only [projectValue, hget, pure, Except.pure, Except.ok.injEq] at hproj
                      subst sVal
                      have hwSame : wItem = mapDualAddress heapAddr ramAddr sItem := by
                        rw [← hwTup, List.getElem?_map, hget] at hwAt
                        exact (Option.some.inj hwAt).symm
                      exact ⟨a, ext, Compiler.splitValues_bounded hs bv proj
                        (List.mem_of_getElem? hp), bt, hwSame ▸ hwDec, hts', hHW, hRW⟩
  | letValue pat val body =>
      obtain ⟨input, sBinds, mid, tm, rtsm, hval, hm, hbody⟩ :
          ∃ input sBinds mid tm rtsm,
            TimedEvalExpr program sLocals val (heap, ram) tStart rts input mid tm rtsm ∧
            pat.bindings input = some sBinds ∧
            TimedEvalExpr program (sBinds ++ sLocals) body mid tm rtsm sVal (heap', ram') tEnd rts' := by
        cases heval; exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›⟩
      rcases mid with ⟨mH, mR⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨⟨test, patBinds⟩, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨bRes, s4, h4, fin⟩ := Compiler.bind_ok.mp r3
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have hbm := hbody.mono
      obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
        exactEvalExpr_preserves_slicesValid hval.toExact hEnvS hHeapS hRamS
      obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
          hval hHeapWf hRamWf hEnvS hHeapS hRamS
          (hbm.2.1.trans hHeapSub) (hbm.2.2.trans hRamSub)
          htStart (hbm.1.trans htBound)
      obtain ⟨a2, e2, tb2, lb2⟩ := Compiler.lowerPattern_complete h2 e1.layout e1.valid bv1
      have e12 := e1.trans e2
      have hdec1_2 := e2.decoded_value bv1 hdec1
      have hpat := (Compiler.lowerPattern_sound hdecls htags h2 e2.valid.constraints).2 _ hdec1_2
      have hmW := (mapDualAddress_pattern_bindings heapAddr ramAddr pat input).1 sBinds hm
      obtain ⟨hdecBinds, ht1⟩ : Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment patBinds a2) (mapDualEnv heapAddr ramAddr sBinds) ∧
          test.denote a2 = 1 := by
        rcases hpat with ⟨vs, hmw', h1', hd'⟩ | ⟨hnone, _⟩
        · rw [hmW] at hmw'; cases hmw'; exact ⟨hd', h1'⟩
        · rw [hmW] at hnone; cases hnone
      have e3 := Compiler.guarded_complete h3 e2.layout e2.valid (e12.bound he)
        (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using tb2)
        (Or.inr (by change test.denote a2 - 1 = 0; simp [ht1]))
      have e13 := e12.trans e3
      have hdecLoc' : Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment (patBinds ++ locals) a2)
          (mapDualEnv heapAddr ramAddr (sBinds ++ sLocals)) := by
        rw [Compiler.localsEnvironment_append, mapDualEnv_append]
        exact Compiler.forall₂_append hdecBinds (e12.environment hlb hdecLoc)
      have hEnv2S : EnvSlicesValid mR (sBinds ++ sLocals) :=
        envSlicesValid_append.mpr ⟨ValueSlicesValid.pattern_bindings hVal1S hm, hEnvS.mono hTP1⟩
      obtain ⟨a4, e4, bv4, bt4, hdec4, hts4, hHW2, hRW2⟩ :=
        ihExpr (by simp at hsz; omega) h4 e3.layout e3.valid
          (Compiler.localsBounded_append.mpr ⟨lb2.mono e3.increase, hlb.mono e13.increase⟩)
          (e13.bound he) ((e2.trans e3).bound bt1) ((e13.polynomial he).trans hact)
          hdecLoc' hbody hHW1 hRW1 hEnv2S hHeap1S hRam1S hHeapSub hRamSub
          (fun hmut => ((e2.trans e3).polynomial bt1).trans (hts1 hmut)) htBound
      exact ⟨a4, e13.trans e4, bv4, bt4, hdec4, hts4, hHW2, hRW2⟩
  | store operand =>
      obtain ⟨input, midHeap, midRam, hval, rfl, rfl, rfl⟩ : ∃ input midHeap midRam,
          TimedEvalExpr program sLocals operand (heap, ram) tStart rts input (midHeap, midRam) tEnd rts' ∧
          sVal = .ptr input.type midHeap.length ∧ heap' = midHeap ++ [input] ∧ ram' = midRam := by
        cases heval; exact ⟨_, _, _, ‹_›, rfl, rfl, rfl⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have hmidSub : midHeap <+: finalHeap := List.IsPrefix.trans ⟨[input], rfl⟩ hHeapSub
      obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
          hval hHeapWf hRamWf hEnvS hHeapS hRamS hmidSub hRamSub htStart htBound
      obtain ⟨a2, e2, baddr, ha2⟩ :=
        Compiler.fresh_complete h2 e1.layout e1.valid (heapAddr midHeap.length)
      have e12 := e1.trans e2
      have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
        (Or.inr ((e12.polynomial he).trans hact))
      have e13 := e12.trans e3
      obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid
        (e13.bound he) (bv1.mono (e2.trans e3).increase)
        (Or.inr ⟨_, (e2.trans e3).decoded_value bv1 hdec1⟩)
      have e14 := e13.trans e4
      have e24 := (e2.trans e3).trans e4
      have ab : (ArithExpr.var addr : ArithExpr F).inBounds s2.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using baddr
      have haddr4 : a4 addr = heapAddr midHeap.length := ((e3.trans e4).polynomial ab).trans ha2
      have hdec4 := e24.decoded_value bv1 hdec1
      have hfinAt : finalHeap[midHeap.length]? = some input :=
        getElem?_of_prefix hHeapSub (by simp)
      have hltFin : midHeap.length < finalHeap.length :=
        (List.getElem?_eq_some_iff.mp hfinAt).1
      obtain ⟨wRom, hwMem, hwDec⟩ := hctx.heapInRom midHeap.length hltFin input hfinAt
      have hwSame := Compiler.decode_injective hdecls hdec4 hwDec
      have e5 := Compiler.requireCell_complete h5 e4.layout e4.valid (e14.bound he)
        ((e3.trans e4).bound ab) (bv1.mono e24.increase) (fun _ => by
          change (a4 addr, vRes.value.map (ArithExpr.denote a4)) ∈ rom.entries
          rw [haddr4, hwSame]; exact hwMem)
      obtain ⟨hwTy, hwWf, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
      have hcn := Compiler.layout_checkNames hlay
      have hinTy : input.type = vRes.value.type := by
        simpa [mapDualAddress_type] using hwTy
      have hinWf : input.wellFormed program.enums = true := by
        simpa [mapDualAddress_wellFormed] using hwWf
      refine ⟨a4, e14.trans e5,
        by simpa only [Compiler.bounded_ptr] using ((e3.trans e4).trans e5).bound ab,
        (e24.trans e5).bound bt1, ?_,
        fun hmut => ((e24.trans e5).polynomial bt1).trans (hts1 hmut),
        MutHeap.wellFormed_append_singleton hHW1 hinWf, hRW1⟩
      simp only [Compiler.MutWireValue.map_ptr, ArithExpr.denote,
        Scalar.Circuit.ArithExpr.denote, haddr4, mapDualAddress, hinTy]
      exact Compiler.decode_ptr hcn (heapAddr midHeap.length)
  | load operand =>
      cases heval with
      | load hptr hload =>
          obtain ⟨target, idx, rfl, hget, hsrcTy⟩ := loadValue_ok hload
          simp only [Compiler.lowerExpr] at compiled
          obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
          cases ty with
          | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
          | ptr target' =>
              cases ws with
              | nil => simp at r1
              | cons addr ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨resV, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
                    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                      ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                        hptr hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
                    have hptrEq := Compiler.ptr_decoded_eq hdec1
                    simp only [mapDualAddress] at hptrEq
                    rcases MutValue.ptr.inj hptrEq with ⟨rfl, haddrEq⟩
                    have hfinAt := getElem?_of_prefix hHeapSub hget
                    have hltFin := (List.getElem?_eq_some_iff.mp hfinAt).1
                    obtain ⟨wRom, hwMem, hwDec⟩ := hctx.heapInRom idx hltFin sVal hfinAt
                    have hwTy : wRom.type = target := by
                      have := (MutWireValue.decode_spec hwDec).1
                      simpa [mapDualAddress_type, hsrcTy] using this.symm
                    obtain ⟨a2, e2, bres, hassign⟩ := Compiler.freshValue_complete h2 e1.layout
                      e1.valid wRom hwTy (Compiler.decode_sized hdecls hwDec)
                    have hresDec2 : ((resV.map ArithExpr.var).map (ArithExpr.denote a2)).decode
                        program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                      simp only [Compiler.MutWireValue.map_map, Function.comp_def,
                        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                      change (resV.map a2).decode program.enums = _
                      rw [hassign]; exact hwDec
                    have e12 := e1.trans e2
                    have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
                      (Or.inr ((e12.polynomial he).trans hact))
                    have e13 := e12.trans e3
                    obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid
                      (e13.bound he) (bres.mono e3.increase) (Or.inr ⟨_, hresDec2⟩)
                    have e14 := e13.trans e4
                    have e24 := (e2.trans e3).trans e4
                    have ab := bv1 addr (by simp)
                    have houtEq : resV.map a4 = wRom := ((e3.trans e4).variables bres).trans hassign
                    have e5 := Compiler.requireCell_complete h5 e4.layout e4.valid (e14.bound he)
                      (e24.bound ab) (bres.mono (e3.trans e4).increase) (fun _ => by
                        simp only [Compiler.MutWireValue.map_map, Function.comp_def,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                        change (addr.denote a4, resV.map a4) ∈ rom.entries
                        rw [houtEq, e24.polynomial ab, ← haddrEq]
                        exact hwMem)
                    exact ⟨a4, e14.trans e5, bres.mono ((e3.trans e4).trans e5).increase,
                      (e24.trans e5).bound bt1,
                      by simp only [Compiler.MutWireValue.map_map, Function.comp_def,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                         change (resV.map a4).decode program.enums = _
                         rw [houtEq]; exact hwDec,
                      fun hmut => ((e24.trans e5).polynomial bt1).trans (hts1 hmut), hHW1, hRW1⟩
  | alloc operand =>
      obtain ⟨input, midHeap, midRam, t1, rts1, hval, rfl, rfl, rfl, rfl, rfl⟩ :
          ∃ input midHeap midRam t1 rts1,
            TimedEvalExpr program sLocals operand (heap, ram) tStart rts input (midHeap, midRam) t1 rts1 ∧
            sVal = .mutPtr input.type midRam.length ∧ heap' = midHeap ∧ ram' = midRam ++ [input] ∧
            tEnd = t1 + 1 ∧ rts' = rts1 ++ [t1] := by
        cases heval; exact ⟨_, _, _, _, _, ‹_›, rfl, rfl, rfl, rfl, rfl⟩
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hm
        have hmut : isMutable = true := by simpa using hm
        subst hmut
        obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
        obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hmidRamSub : MutRam.TypePreserving midRam finalRam :=
          (MutRam.TypePreserving.append_singleton midRam input).trans hRamSub
        obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
            hval hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hmidRamSub htStart (Nat.le_of_succ_le htBound)
        obtain ⟨a2, e2, baddr, ha2⟩ :=
          Compiler.fresh_complete h2 e1.layout e1.valid (ramAddr midRam.length)
        have e12 := e1.trans e2
        have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
          (Or.inr ((e12.polynomial he).trans hact))
        have e13 := e12.trans e3
        obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid
          (e13.bound he) (bv1.mono (e2.trans e3).increase)
          (Or.inr ⟨_, (e2.trans e3).decoded_value bv1 hdec1⟩)
        have e14 := e13.trans e4
        have e24 := (e2.trans e3).trans e4
        have ab : (ArithExpr.var addr : ArithExpr F).inBounds s2.nextVar = true := by
          simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using baddr
        have haddr4 : a4 addr = ramAddr midRam.length := ((e3.trans e4).polynomial ab).trans ha2
        have hdec4 := e24.decoded_value bv1 hdec1
        have hts4 : vRes.nextTs.denote a4 = (t1 : F) :=
          (e24.polynomial bt1).trans (hts1 rfl)
        have hopB : (RamOp.mk .alloc vRes.value.words.length (.var addr) (.const 0) vRes.nextTs
            ⟨vRes.value.type, []⟩ vRes.value enable).inBounds s4.nextVar = true := by
          simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le baddr (e3.trans e4).increase, e24.bound bt1, e14.bound he,
            List.all_eq_true]
          exact bv1.mono e24.increase
        have e5 := Compiler.emitRamOp_complete h5 e4.layout e4.valid hopB (fun _ => by
          have h := hctx.allocOk midRam.length input t1 (vRes.value.map (ArithExpr.denote a4)) hdec4
          simpa [RamOp.eval, MutWireValue.map, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
            haddr4, hts4] using h)
        obtain ⟨hwTy, hwWf, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
        have hcn := Compiler.layout_checkNames hlay
        have hinTy : input.type = vRes.value.type := by simpa [mapDualAddress_type] using hwTy
        have hinWf : input.wellFormed program.enums = true := by
          simpa [mapDualAddress_wellFormed] using hwWf
        refine ⟨a4, e14.trans e5,
          by simpa only [Compiler.bounded_mutPtr] using ((e3.trans e4).trans e5).bound ab,
          by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, (e24.trans e5).bound bt1],
          ?_, ?_, hHW1, MutRam.wellFormed_append_singleton hRW1 hinWf⟩
        · simp only [Compiler.MutWireValue.map_mutPtr, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote, haddr4, mapDualAddress, hinTy]
          exact Compiler.decode_mutPtr hcn (ramAddr midRam.length)
        · intro _
          change vRes.nextTs.denote a4 + 1 = ((t1 + 1 : Nat) : F)
          rw [hts4]; push_cast; rfl
  | read operand =>
      obtain ⟨target, idx, prevTs, t1, rts1, hptr, hread, htsAt, htsLt, rfl, rfl⟩ :
          ∃ target idx prevTs t1 rts1,
            TimedEvalExpr program sLocals operand (heap, ram) tStart rts (.mutPtr target idx) (heap', ram') t1 rts1 ∧
            readRam ram' (.mutPtr target idx) = .ok sVal ∧ rts1[idx]? = some prevTs ∧ prevTs < t1 ∧
            tEnd = t1 + 1 ∧ rts' = rts1.set idx t1 := by
        cases heval; exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl⟩
      obtain ⟨_, _, hEqP, hget, hresTy⟩ := readRam_ok hread
      cases hEqP
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hm
        have hmut : isMutable = true := by simpa using hm
        subst hmut
        obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target' =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨val, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨tPrev, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨l0, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨l1, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨l2, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                  obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                  obtain ⟨⟨⟩, s11, h11, fin⟩ := Compiler.bind_ok.mp r10
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                      hptr hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart (Nat.le_of_succ_le htBound)
                  have hptrEq := Compiler.mutPtr_decoded_eq hdec1
                  simp only [mapDualAddress] at hptrEq
                  rcases MutValue.mutPtr.inj hptrEq with ⟨rfl, haddrEq⟩
                  have hvalWf : sVal.wellFormed program.enums = true :=
                    hRW1 sVal (List.mem_of_getElem? hget)
                  obtain ⟨a2, e2, bval, hvalDec⟩ := Compiler.freshValue_decoded_complete
                    hdecls htags h2 e1.layout e1.valid (mapDualAddress heapAddr ramAddr sVal)
                    (by simp [mapDualAddress_type, hresTy])
                    (by simp [mapDualAddress_wellFormed, hvalWf])
                  have hvalDecSym : ((val.map ArithExpr.var).map (ArithExpr.denote a2)).decode
                      program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                    simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hvalDec
                  have e12 := e1.trans e2
                  obtain ⟨a10, e310, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                    h3 h4 h5 h6 h7 h8 h9 h10 e2.layout e2.valid (e12.bound he)
                    (e2.bound bt1) bval ((e12.polynomial he).trans hact) hvalDecSym
                    ((e2.polynomial bt1).trans (hts1 rfl)) htsLt (by omega)
                  have e110 := e12.trans e310
                  have e210 := e2.trans e310
                  have hts10 : ts.denote a10 = (t1 : F) :=
                    (e210.polynomial bt1).trans (hts1 rfl)
                  have haddr10 : addr.denote a10 = ramAddr idx :=
                    (e210.polynomial (bv1 addr (by simp))).trans haddrEq.symm
                  have hvalDec10 := e310.decoded_value bval hvalDecSym
                  have hopB : (RamOp.mk .read val.words.length addr (.var tPrev) ts
                      (val.map ArithExpr.var) (val.map ArithExpr.var) enable).inBounds
                      s10.nextVar = true := by
                    simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      e210.bound (bv1 addr (by simp)), btP, e210.bound bt1, e110.bound he,
                      List.all_eq_true]
                    intro v hv'
                    have h := (bval.mono e310.increase) (.var v) (by simp [hv'])
                    simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                  have e11 := Compiler.emitRamOp_complete h11 e310.layout e310.valid hopB
                    (fun _ => by
                      have h := hctx.readOk idx sVal prevTs t1
                        ((val.map ArithExpr.var).map (ArithExpr.denote a10)) htsLt hvalDec10
                      simpa [RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                        haddr10, htPVal, hts10] using h)
                  refine ⟨a10, e110.trans e11, bval.mono (e310.trans e11).increase,
                    by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      (e210.trans e11).bound bt1],
                    hvalDec10, ?_, hHW1, hRW1⟩
                  intro _
                  change ts.denote a10 + 1 = ((t1 + 1 : Nat) : F)
                  rw [hts10]; push_cast; rfl
  | write ptrExpr valExpr =>
      obtain ⟨target, idx, prevTs, oldVal, newVal, mid, tm, rtsm, afterW, t1, rts1,
          hptr, hval, holdAt, hwr, htsAt, htsLt, rfl, rfl, rfl, rfl⟩ :
          ∃ target idx prevTs oldVal newVal mid tm rtsm afterW t1 rts1,
            TimedEvalExpr program sLocals ptrExpr (heap, ram) tStart rts (.mutPtr target idx) mid tm rtsm ∧
            TimedEvalExpr program sLocals valExpr mid tm rtsm newVal afterW t1 rts1 ∧
            afterW.2[idx]? = some oldVal ∧ writeRam afterW.2 (.mutPtr target idx) newVal = .ok ram' ∧
            rts1[idx]? = some prevTs ∧ prevTs < t1 ∧
            sVal = .tuple [] ∧ heap' = afterW.1 ∧ tEnd = t1 + 1 ∧ rts' = rts1.set idx t1 := by
        cases heval
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl, rfl, rfl⟩
      rcases mid with ⟨mH, mR⟩
      rcases afterW with ⟨aH, aR⟩
      obtain ⟨_, _, existing, hEqP, hgetEx, holdTy, hnewTy, rfl⟩ := writeRam_ok hwr
      cases hEqP
      have hExEq : existing = oldVal := Option.some.inj (hgetEx.symm.trans holdAt)
      subst existing
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hm
        have hmut : isMutable = true := by simpa using hm
        subst hmut
        obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target' =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨vRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  split at r2
                  · simp at r2
                  · obtain ⟨oldValV, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨tPrev, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    obtain ⟨l0, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                    obtain ⟨l1, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                    obtain ⟨l2, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                    obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                    obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                    obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, fin⟩ := Compiler.bind_ok.mp r11
                    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                    have hvm := hval.mono
                    have hramSubMid : MutRam.TypePreserving aR finalRam :=
                      (MutRam.TypePreserving.set_same_type holdAt (hnewTy.trans holdTy.symm)).trans hRamSub
                    obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
                      exactEvalExpr_preserves_slicesValid hptr.toExact hEnvS hHeapS hRamS
                    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                      ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                        hptr hHeapWf hRamWf hEnvS hHeapS hRamS (hvm.2.1.trans hHeapSub)
                        (hvm.2.2.trans hramSubMid) htStart
                        (hvm.1.trans (Nat.le_of_succ_le htBound))
                    have hptrEq := Compiler.mutPtr_decoded_eq hdec1
                    simp only [mapDualAddress] at hptrEq
                    rcases MutValue.mutPtr.inj hptrEq with ⟨rfl, haddrEq⟩
                    obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
                      ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                        (e1.environment hlb hdecLoc) hval hHW1 hRW1 (hEnvS.mono hTP1)
                        hHeap1S hRam1S hHeapSub hramSubMid
                        hts1 (Nat.le_of_succ_le htBound)
                    have holdWf : oldVal.wellFormed program.enums = true :=
                      hRW2 oldVal (List.mem_of_getElem? holdAt)
                    obtain ⟨a3, e3, bold, holdDec⟩ := Compiler.freshValue_decoded_complete
                      hdecls htags h3 e2.layout e2.valid (mapDualAddress heapAddr ramAddr oldVal)
                      (by simp [mapDualAddress_type, holdTy])
                      (by simp [mapDualAddress_wellFormed, holdWf])
                    have holdDecSym : ((oldValV.map ArithExpr.var).map (ArithExpr.denote a3)).decode
                        program.enums = some (mapDualAddress heapAddr ramAddr oldVal) := by
                      simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using holdDec
                    have e13 := (e1.trans e2).trans e3
                    obtain ⟨a11, e411, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                      h4 h5 h6 h7 h8 h9 h10 h11 e3.layout e3.valid (e13.bound he)
                      (e3.bound bt2) (bv2.mono e3.increase) ((e13.polynomial he).trans hact)
                      (e3.decoded_value bv2 hdec2) ((e3.polynomial bt2).trans (hts2 rfl))
                      htsLt (by omega)
                    have e111 := e13.trans e411
                    have e211 := (e2.trans e3).trans e411
                    have e311 := e3.trans e411
                    have hts11 : vRes.nextTs.denote a11 = (t1 : F) :=
                      (e311.polynomial bt2).trans (hts2 rfl)
                    have haddr11 : addr.denote a11 = ramAddr idx :=
                      (e211.polynomial (bv1 addr (by simp))).trans haddrEq.symm
                    have hnewDec11 := e311.decoded_value bv2 hdec2
                    have holdDec11 := e411.decoded_value bold holdDecSym
                    have hopB : (RamOp.mk .write vRes.value.words.length addr (.var tPrev)
                        vRes.nextTs (oldValV.map ArithExpr.var) vRes.value enable).inBounds
                        s11.nextVar = true := by
                      simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e211.bound (bv1 addr (by simp)), btP, e311.bound bt2, e111.bound he,
                        List.all_eq_true]
                      refine ⟨fun v hv' => ?_, bv2.mono e311.increase⟩
                      have h := (bold.mono e411.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                    have e12 := Compiler.emitRamOp_complete h12 e411.layout e411.valid hopB
                      (fun _ => by
                        have h := hctx.writeOk idx oldVal newVal prevTs t1
                          ((oldValV.map ArithExpr.var).map (ArithExpr.denote a11))
                          (vRes.value.map (ArithExpr.denote a11)) htsLt holdDec11 hnewDec11
                        simpa [RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                          haddr11, htPVal, hts11] using h)
                    have hnewWf : newVal.wellFormed program.enums = true := by
                      have := (MutWireValue.decode_spec hdec2).2.1
                      simpa [mapDualAddress_wellFormed] using this
                    refine ⟨a11, e111.trans e12, Compiler.bounded_tuple.mpr (by simp),
                      by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        (e311.trans e12).bound bt2],
                      by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil,
                        mapDualAddress] using Compiler.decode_tuple hdecls htags .nil,
                      ?_, hHW2, MutRam.wellFormed_set hRW2 hnewWf⟩
                    intro _
                    change vRes.nextTs.denote a11 + 1 = ((t1 + 1 : Nat) : F)
                    rw [hts11]; push_cast; rfl
  | allocSlice initExpr lenExpr =>
      obtain ⟨len, initVal, mid, tm, rtsm, midHeap, midRam, t1, rts1,
          hinit, hlenE, hlenB, rfl, rfl, rfl, rfl, rfl⟩ :
          ∃ (len : Nat), ∃ initVal mid tm rtsm midHeap midRam t1 rts1,
            TimedEvalExpr program sLocals initExpr (heap, ram) tStart rts initVal mid tm rtsm ∧
            TimedEvalExpr program sLocals lenExpr mid tm rtsm (.field (len : F)) (midHeap, midRam) t1 rts1 ∧
            len < sliceBound ∧
            sVal = .mutSlice initVal.type (if len = 0 then 0 else midRam.length) len ∧
            heap' = midHeap ∧ ram' = midRam ++ List.replicate len initVal ∧
            tEnd = t1 + len ∧ rts' = rts1 ++ (List.range len).map (fun k => t1 + k) := by
        cases heval
        exact ⟨_, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, rfl, rfl, rfl, rfl⟩
      rcases mid with ⟨mH, mR⟩
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hm
        have hmut : isMutable = true := by simpa using hm
        subst hmut
        obtain ⟨iRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        obtain ⟨lRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
        obtain ⟨lenField, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
        obtain ⟨hlenVal, rfl⟩ := Compiler.asField_ok h3
        obtain ⟨isZeroVar, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
        obtain ⟨nonEmptyVar, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
        obtain ⟨invLenVar, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
        obtain ⟨baseVar, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
        obtain ⟨tAfterVar, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
        obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
        obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
        obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
        obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
        obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
        obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
        obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
        obtain ⟨⟨⟩, s16, h16, r16⟩ := Compiler.bind_ok.mp r15
        obtain ⟨⟨⟩, s17, h17, r17⟩ := Compiler.bind_ok.mp r16
        obtain ⟨⟨⟩, s18, h18, r18⟩ := Compiler.bind_ok.mp r17
        obtain ⟨⟨⟩, s19, h19, fin⟩ := Compiler.bind_ok.mp r18
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hlenM := hlenE.mono
        have hmidRamSub : MutRam.TypePreserving midRam finalRam :=
          (MutRam.TypePreserving.append_replicate midRam len initVal).trans hRamSub
        obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
          exactEvalExpr_preserves_slicesValid hinit.toExact hEnvS hHeapS hRamS
        obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
            hinit hHeapWf hRamWf hEnvS hHeapS hRamS
            (hlenM.2.1.trans hHeapSub) (hlenM.2.2.trans hmidRamSub)
            htStart (hlenM.1.trans (by omega))
        obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
          ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
            (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
            (e1.environment hlb hdecLoc) hlenE hHW1 hRW1 (hEnvS.mono hTP1)
            hHeap1S hRam1S hHeapSub hmidRamSub hts1 (by omega)
        rw [hlenVal, Compiler.bounded_field] at bv2
        rw [hlenVal] at hdec2
        have hlenEq2 : lenField.denote a2 = (len : F) := by
          have h2f : ((MutWireValue.field lenField).map (ArithExpr.denote a2)).decode program.enums =
              some (.field (lenField.denote a2)) := by
            rw [Compiler.MutWireValue.map_field]
            exact Compiler.decode_field program.enums (lenField.denote a2)
          exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
        let izVal : F := if len = 0 then 1 else 0
        let neVal : F := if len = 0 then 0 else 1
        let invVal : F := if len = 0 then 0 else (len : F)⁻¹
        let baseVal : F := if len = 0 then 0 else ramAddr midRam.length
        let tAVal : F := ((t1 + len : Nat) : F)
        obtain ⟨a4, e4, bIz, haIz⟩ := Compiler.fresh_complete h4 e2.layout e2.valid izVal
        obtain ⟨a5, e5, bNe, haNe⟩ := Compiler.fresh_complete h5 e4.layout e4.valid neVal
        obtain ⟨a6, e6, bInv, haInv⟩ := Compiler.fresh_complete h6 e5.layout e5.valid invVal
        obtain ⟨a7, e7, bBase, haBase⟩ := Compiler.fresh_complete h7 e6.layout e6.valid baseVal
        obtain ⟨a8, e8, bTA, haTA⟩ := Compiler.fresh_complete h8 e7.layout e7.valid tAVal
        have e48 := (((e4.trans e5).trans e6).trans e7).trans e8
        have e58 := ((e5.trans e6).trans e7).trans e8
        have e68 := (e6.trans e7).trans e8
        have e78 := e7.trans e8
        have e18 := (e1.trans e2).trans e48
        have e28 := e2.trans e48
        have e9 := Compiler.boolean_complete h9 e8.layout e8.valid (e18.bound he)
          (Or.inr ((e18.polynomial he).trans hact))
        have e19 := e18.trans e9
        obtain ⟨a10, e10⟩ := Compiler.validateValue_complete htags h10 e9.layout e9.valid
          (e19.bound he) (bv1.mono (e28.trans e9).increase)
          (Or.inr ⟨_, (e28.trans e9).decoded_value bv1 hdec1⟩)
        have e1_10 := e19.trans e10
        have e4_10 := (e48.trans e9).trans e10
        have e5_10 := (e58.trans e9).trans e10
        have e6_10 := (e68.trans e9).trans e10
        have e7_10 := (e78.trans e9).trans e10
        have e8_10 := (e8.trans e9).trans e10
        have e9_10 := e9.trans e10
        have hact10 : enable.denote a10 = 1 := (e1_10.polynomial he).trans hact
        have hlen10 : lenField.denote a10 = (len : F) := (e4_10.polynomial bv2).trans hlenEq2
        have hts10 : lRes.nextTs.denote a10 = (t1 : F) := (e4_10.polynomial bt2).trans (hts2 rfl)
        have hIz10 : a10 isZeroVar = izVal := (e5_10.agree isZeroVar bIz).trans haIz
        have hNe10 : a10 nonEmptyVar = neVal := (e6_10.agree nonEmptyVar bNe).trans haNe
        have hInv10 : a10 invLenVar = invVal := (e7_10.agree invLenVar bInv).trans haInv
        have hBase10 : a10 baseVar = baseVal := (e8_10.agree baseVar bBase).trans haBase
        have hTA10 : a10 tAfterVar = tAVal := (e9_10.agree tAfterVar bTA).trans haTA
        have bIz10 : isZeroVar < s10.nextVar := lt_of_lt_of_le bIz e5_10.increase
        have bNe10 : nonEmptyVar < s10.nextVar := lt_of_lt_of_le bNe e6_10.increase
        have bInv10 : invLenVar < s10.nextVar := lt_of_lt_of_le bInv e7_10.increase
        have bBase10 : baseVar < s10.nextVar := lt_of_lt_of_le bBase e8_10.increase
        have bTA10 : tAfterVar < s10.nextVar := lt_of_lt_of_le bTA e9_10.increase
        have e11 := Compiler.boolean_complete h11 e10.layout e10.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, bIz10])
          (by change a10 isZeroVar = 0 ∨ a10 isZeroVar = 1
              rw [hIz10]; by_cases h0 : len = 0 <;> simp [izVal, h0])
        have e12 := Compiler.guarded_complete h12 e11.layout e11.valid
          ((e1_10.trans e11).bound he)
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bIz10 e11.increase, (e4_10.trans e11).bound bv2])
          (Or.inr (by
            change a10 isZeroVar * lenField.denote a10 = 0
            rw [hIz10, hlen10]; by_cases h0 : len = 0 <;> simp [izVal, h0]))
        have e13 := Compiler.constrain_complete h13 e12.layout e12.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 (e11.trans e12).increase,
            (e1_10.trans (e11.trans e12)).bound he,
            lt_of_lt_of_le bIz10 (e11.trans e12).increase])
          (by change a10 nonEmptyVar - enable.denote a10 * (1 - a10 isZeroVar) = 0
              rw [hNe10, hact10, hIz10]; by_cases h0 : len = 0 <;> simp [izVal, neVal, h0])
        have e14 := Compiler.boolean_complete h14 e13.layout e13.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 ((e11.trans e12).trans e13).increase])
          (by change a10 nonEmptyVar = 0 ∨ a10 nonEmptyVar = 1
              rw [hNe10]; by_cases h0 : len = 0 <;> simp [neVal, h0])
        have e11_14 := ((e11.trans e12).trans e13).trans e14
        have e15 := Compiler.constrain_complete h15 e14.layout e14.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 e11_14.increase, (e4_10.trans e11_14).bound bv2,
            lt_of_lt_of_le bInv10 e11_14.increase])
          (by change a10 nonEmptyVar * (1 - lenField.denote a10 * a10 invLenVar) = 0
              rw [hNe10, hlen10, hInv10]
              by_cases h0 : len = 0
              · simp [neVal, h0]
              · have hneF : (len : F) ≠ 0 := fun hz => h0 (hctx.smallCast len hlenB hz)
                simp [neVal, invVal, h0, mul_inv_cancel₀ hneF])
        have e11_15 := e11_14.trans e15
        have e16 := Compiler.constrain_complete h16 e15.layout e15.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            (e1_10.trans e11_15).bound he, lt_of_lt_of_le bNe10 e11_15.increase,
            lt_of_lt_of_le bBase10 e11_15.increase])
          (by change (enable.denote a10 - a10 nonEmptyVar) * a10 baseVar = 0
              rw [hact10, hNe10, hBase10]; by_cases h0 : len = 0 <;> simp [neVal, baseVal, h0])
        have e11_16 := e11_15.trans e16
        have e17 := Compiler.constrain_complete h17 e16.layout e16.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            (e1_10.trans e11_16).bound he, lt_of_lt_of_le bNe10 e11_16.increase,
            lt_of_lt_of_le bTA10 e11_16.increase, (e4_10.trans e11_16).bound bt2])
          (by change (enable.denote a10 - a10 nonEmptyVar) *
                (a10 tAfterVar - lRes.nextTs.denote a10) = 0
              rw [hact10, hNe10, hTA10, hts10]
              by_cases h0 : len = 0 <;> simp [neVal, tAVal, h0])
        have e11_17 := e11_16.trans e17
        have e18' := Compiler.constrain_complete h18 e17.layout e17.valid
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bNe10 e11_17.increase, lt_of_lt_of_le bTA10 e11_17.increase,
            (e4_10.trans e11_17).bound bt2, (e4_10.trans e11_17).bound bv2])
          (by change a10 nonEmptyVar * (a10 tAfterVar - lRes.nextTs.denote a10 - lenField.denote a10) = 0
              rw [hTA10, hts10, hlen10]; simp [tAVal])
        have e11_18 := e11_17.trans e18'
        have hdec1_10 := (e2.trans e4_10).decoded_value bv1 hdec1
        have hopB : (SliceInitOp.mk iRes.value.words.length lRes.nextTs lenField iRes.value
            (.var baseVar) (.var tAfterVar) (.var nonEmptyVar)).inBounds s18.nextVar = true := by
          simp [SliceInitOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            (e4_10.trans e11_18).bound bt2, (e4_10.trans e11_18).bound bv2,
            lt_of_lt_of_le bBase10 e11_18.increase, lt_of_lt_of_le bTA10 e11_18.increase,
            lt_of_lt_of_le bNe10 e11_18.increase, List.all_eq_true]
          exact bv1.mono ((e2.trans e4_10).trans e11_18).increase
        have e19' := Compiler.emitSliceInit_complete h19 e18'.layout e18'.valid hopB (fun hneAct => by
          have hne0 : len ≠ 0 := by
            intro h0
            simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
              hNe10, neVal, h0] at hneAct
          have h := hctx.sliceInitOk midRam.length len initVal t1
            (iRes.value.map (ArithExpr.denote a10)) (by omega) hlenB hdec1_10
          simpa [SliceInitOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
            hts10, hlen10, hBase10, baseVal, hTA10, tAVal, hne0] using h)
        have e11_19 := e11_18.trans e19'
        obtain ⟨hwInitTy, hwInitWf, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
        have hcn := Compiler.layout_checkNames hlay1
        have hinTy : initVal.type = iRes.value.type := by simpa [mapDualAddress_type] using hwInitTy
        have hinWf : initVal.wellFormed program.enums = true := by
          simpa [mapDualAddress_wellFormed] using hwInitWf
        refine ⟨a10, e1_10.trans e11_19,
          Compiler.bounded_mutSlice.mpr ⟨by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bBase10 e11_19.increase], (e4_10.trans e11_19).bound bv2⟩,
          by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
            lt_of_lt_of_le bTA10 e11_19.increase],
          ?_, fun _ => hTA10, hHW2, MutRam.wellFormed_append_replicate hRW2 hinWf⟩
        simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote, hBase10, hlen10, mapDualAddress, hinTy]
        have hbaseEq : baseVal = if len = 0 then 0 else ramAddr (if len = 0 then 0 else midRam.length) := by
          by_cases h0 : len = 0 <;> simp [baseVal, h0]
        rw [hbaseEq]
        exact Compiler.decode_mutSlice hcn _ (len : F)
  | sliceLen sliceExpr =>
      obtain ⟨target, base, len, hslice, rfl⟩ : ∃ target base len,
          TimedEvalExpr program sLocals sliceExpr (heap, ram) tStart rts
            (.mutSlice target base len) (heap', ram') tEnd rts' ∧
          sVal = .field (len : F) := by
        cases heval; exact ⟨_, _, _, ‹_›, rfl⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target' =>
          cases ws with
          | nil => simp at r1
          | cons baseE ws => cases ws with
            | nil => simp at r1
            | cons lenE ws => cases ws with
              | cons => simp at r1
              | nil =>
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [] using r1)
                  obtain ⟨a, ext, bv, bt, hdec, hts', hHW, hRW⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                      hslice hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
                  have hsliceEq := Compiler.mutSlice_decoded_eq hdec
                  simp only [mapDualAddress] at hsliceEq
                  have hlenEq := (MutValue.mutSlice.inj hsliceEq).2.2
                  refine ⟨a, ext, Compiler.bounded_field.mpr (bv lenE (by simp)), bt, ?_, hts', hHW, hRW⟩
                  simp only [Compiler.MutWireValue.map_field, ← hlenEq, mapDualAddress]
                  exact Compiler.decode_field program.enums (len : F)
  | sliceRead sliceExpr idxExpr =>
      obtain ⟨target, base, len, idx, prevTs, mid, tm, rtsm, t1, rts1,
          hslice, hidx, hidxB, hIn, hget, hty, htsAt, htsLt, rfl, rfl⟩ :
          ∃ target, ∃ (base len idx prevTs : Nat), ∃ mid tm rtsm t1 rts1,
            TimedEvalExpr program sLocals sliceExpr (heap, ram) tStart rts
              (.mutSlice target base len) mid tm rtsm ∧
            TimedEvalExpr program sLocals idxExpr mid tm rtsm (.field (idx : F)) (heap', ram') t1 rts1 ∧
            idx < sliceBound ∧ idx < len ∧ ram'[base + idx]? = some sVal ∧ sVal.type = target ∧
            rts1[base + idx]? = some prevTs ∧ prevTs < t1 ∧
            tEnd = t1 + 1 ∧ rts' = rts1.set (base + idx) t1 := by
        cases heval
        exact ⟨_, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl⟩
      rcases mid with ⟨mH, mR⟩
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hm
        have hmut : isMutable = true := by simpa using hm
        subst hmut
        obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target' =>
            cases ws with
            | nil => simp at r1
            | cons baseE ws => cases ws with
              | nil => simp at r1
              | cons lenE ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨idxE, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                    obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                    obtain ⟨val, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                    obtain ⟨tPrev, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                    obtain ⟨l0, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                    obtain ⟨l1, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                    obtain ⟨l2, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                    obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                    obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                    obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                    obtain ⟨⟨⟩, s15, h15, fin⟩ := Compiler.bind_ok.mp r14
                    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                    have hidxM := hidx.mono
                    obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
                      exactEvalExpr_preserves_slicesValid hslice.toExact hEnvS hHeapS hRamS
                    have hSliceFin : ValueSlicesValid finalRam (.mutSlice target base len) :=
                      (hVal1S.mono hidxM.2.2).mono hRamSub
                    simp only [valueSlicesValid_mutSlice] at hSliceFin
                    obtain ⟨hlenLt, hcellsFin⟩ := hSliceFin
                    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                      ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                        hslice hHeapWf hRamWf hEnvS hHeapS hRamS
                        (hidxM.2.1.trans hHeapSub) (hidxM.2.2.trans hRamSub)
                        htStart (hidxM.1.trans (Nat.le_of_succ_le htBound))
                    have hsliceEq := Compiler.mutSlice_decoded_eq hdec1
                    simp only [mapDualAddress] at hsliceEq
                    rcases MutValue.mutSlice.inj hsliceEq with ⟨rfl, hbaseEq, hlenEq⟩
                    have hne0 : len ≠ 0 := by omega
                    simp only [hne0, ↓reduceIte] at hbaseEq
                    obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
                      ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                        (e1.environment hlb hdecLoc) hidx hHW1 hRW1 (hEnvS.mono hTP1)
                        hHeap1S hRam1S hHeapSub hRamSub hts1 (Nat.le_of_succ_le htBound)
                    rw [hidxVal, Compiler.bounded_field] at bv2
                    rw [hidxVal] at hdec2
                    have hidxEq2 : idxE.denote a2 = (idx : F) := by
                      have h2f : ((MutWireValue.field idxE).map (ArithExpr.denote a2)).decode program.enums =
                          some (.field (idxE.denote a2)) := by
                        rw [Compiler.MutWireValue.map_field]
                        exact Compiler.decode_field program.enums (idxE.denote a2)
                      exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
                    have e12 := e1.trans e2
                    obtain ⟨a4, e4⟩ := Compiler.emitRange48_active h4 e2.layout e2.valid
                      (e12.bound he) bv2 ((e12.polynomial he).trans hact) hidxEq2 hidxB
                    have e14 := e12.trans e4
                    have hremB : (ArithExpr.sub (.sub lenE (.const 1)) idxE).inBounds s4.nextVar = true := by
                      simp [Scalar.Circuit.ArithExpr.inBounds,
                        (e2.trans e4).bound (bv1 lenE (by simp)), e4.bound bv2]
                    have hremEq : (ArithExpr.sub (.sub lenE (.const 1)) idxE).denote a4 =
                        ((len - 1 - idx : Nat) : F) := by
                      change lenE.denote a4 - 1 - idxE.denote a4 = _
                      rw [(e2.trans e4).polynomial (bv1 lenE (by simp)), ← hlenEq,
                        (e4.polynomial bv2).trans hidxEq2]
                      have hnat : len = (len - 1 - idx) + 1 + idx := by omega
                      have hcast := congrArg (fun n : Nat => (n : F)) hnat
                      push_cast at hcast
                      linear_combination hcast
                    obtain ⟨a5, e5⟩ := Compiler.emitRange48_active h5 e4.layout e4.valid
                      (e14.bound he) hremB ((e14.polynomial he).trans hact) hremEq
                      (by unfold sliceBound at hlenLt; omega)
                    have e15 := e14.trans e5
                    have hvalWf : sVal.wellFormed program.enums = true :=
                      hRW2 sVal (List.mem_of_getElem? hget)
                    obtain ⟨a6, e6, bval, hvalDec⟩ := Compiler.freshValue_decoded_complete
                      hdecls htags h6 e5.layout e5.valid (mapDualAddress heapAddr ramAddr sVal)
                      (by simp [mapDualAddress_type, hty])
                      (by simp [mapDualAddress_wellFormed, hvalWf])
                    have hvalDecSym : ((val.map ArithExpr.var).map (ArithExpr.denote a6)).decode
                        program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                      simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hvalDec
                    have e16 := e15.trans e6
                    have e46 := (e4.trans e5).trans e6
                    obtain ⟨a14, e7_14, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                      h7 h8 h9 h10 h11 h12 h13 h14 e6.layout e6.valid (e16.bound he)
                      (e46.bound bt2) bval ((e16.polynomial he).trans hact) hvalDecSym
                      ((e46.polynomial bt2).trans (hts2 rfl)) htsLt (by omega)
                    have e1_14 := e16.trans e7_14
                    have e4_14 := e46.trans e7_14
                    have e2_14 := e2.trans e4_14
                    have hts14 : iRes.nextTs.denote a14 = (t1 : F) :=
                      (e4_14.polynomial bt2).trans (hts2 rfl)
                    have haddr14 : baseE.denote a14 + idxE.denote a14 = ramAddr (base + idx) := by
                      rw [(e2_14.polynomial (bv1 baseE (by simp))), ← hbaseEq,
                        (e4_14.polynomial bv2).trans hidxEq2]
                      exact (hctx.ramSliceContig target base len hcellsFin idx hIn).symm
                    have hvalDec14 := e7_14.decoded_value bval hvalDecSym
                    have hopB : (RamOp.mk .read val.words.length (.add baseE idxE) (.var tPrev)
                        iRes.nextTs (val.map ArithExpr.var) (val.map ArithExpr.var) enable).inBounds
                        s14.nextVar = true := by
                      simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e2_14.bound (bv1 baseE (by simp)), e4_14.bound bv2, btP, e4_14.bound bt2,
                        e1_14.bound he, List.all_eq_true]
                      intro v hv'
                      have h := (bval.mono e7_14.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                    have e15' := Compiler.emitRamOp_complete h15 e7_14.layout e7_14.valid hopB
                      (fun _ => by
                        have h := hctx.readOk (base + idx) sVal prevTs t1
                          ((val.map ArithExpr.var).map (ArithExpr.denote a14)) htsLt hvalDec14
                        simpa [RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                          haddr14, htPVal, hts14] using h)
                    refine ⟨a14, e1_14.trans e15', bval.mono (e7_14.trans e15').increase,
                      by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        (e4_14.trans e15').bound bt2],
                      hvalDec14, ?_, hHW2, hRW2⟩
                    intro _
                    change iRes.nextTs.denote a14 + 1 = ((t1 + 1 : Nat) : F)
                    rw [hts14]; push_cast; rfl
  | sliceWrite sliceExpr idxExpr valExpr =>
      obtain ⟨target, base, len, idx, prevTs, existing, newVal, mid1, t1, rts1, mid2, t2, rts2,
          afterW, t3, rts3, hslice, hidx, hval, hidxB, hIn, hcell, hexTy, hvalTy,
          htsAt, htsLt, rfl, rfl, rfl, rfl, rfl⟩ :
          ∃ target, ∃ (base len idx prevTs : Nat), ∃ existing newVal mid1 t1 rts1 mid2 t2 rts2 afterW t3 rts3,
            TimedEvalExpr program sLocals sliceExpr (heap, ram) tStart rts
              (.mutSlice target base len) mid1 t1 rts1 ∧
            TimedEvalExpr program sLocals idxExpr mid1 t1 rts1 (.field (idx : F)) mid2 t2 rts2 ∧
            TimedEvalExpr program sLocals valExpr mid2 t2 rts2 newVal afterW t3 rts3 ∧
            idx < sliceBound ∧ idx < len ∧ afterW.2[base + idx]? = some existing ∧
            existing.type = target ∧ newVal.type = target ∧
            rts3[base + idx]? = some prevTs ∧ prevTs < t3 ∧
            sVal = .tuple [] ∧ heap' = afterW.1 ∧ ram' = afterW.2.set (base + idx) newVal ∧
            tEnd = t3 + 1 ∧ rts' = rts3.set (base + idx) t3 := by
        cases heval
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl, rfl, rfl, rfl⟩
      rcases mid1 with ⟨mH1, mR1⟩
      rcases mid2 with ⟨mH2, mR2⟩
      rcases afterW with ⟨aH, aR⟩
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hm
        have hmut : isMutable = true := by simpa using hm
        subst hmut
        obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target' =>
            cases ws with
            | nil => simp at r1
            | cons baseE ws => cases ws with
              | nil => simp at r1
              | cons lenE ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨idxE, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                    obtain ⟨vRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    split at r4
                    · simp at r4
                    · obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                      obtain ⟨oldValV, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                      obtain ⟨tPrev, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                      obtain ⟨l0, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                      obtain ⟨l1, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                      obtain ⟨l2, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                      obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                      obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                      obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                      obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
                      obtain ⟨⟨⟩, s16, h16, fin⟩ := Compiler.bind_ok.mp r15
                      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                      have hvm := hval.mono
                      have him := hidx.mono
                      have hramSubMid : MutRam.TypePreserving aR finalRam :=
                        (MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm)).trans hRamSub
                      obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
                        exactEvalExpr_preserves_slicesValid hslice.toExact hEnvS hHeapS hRamS
                      obtain ⟨hTP2, _, hHeap2S, hRam2S⟩ :=
                        exactEvalExpr_preserves_slicesValid hidx.toExact (hEnvS.mono hTP1) hHeap1S hRam1S
                      have hSliceFin : ValueSlicesValid finalRam (.mutSlice target base len) :=
                        ((hVal1S.mono him.2.2).mono hvm.2.2).mono hramSubMid
                      simp only [valueSlicesValid_mutSlice] at hSliceFin
                      obtain ⟨hlenLt, hcellsFin⟩ := hSliceFin
                      obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                        ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                          hslice hHeapWf hRamWf hEnvS hHeapS hRamS
                          ((him.2.1.trans hvm.2.1).trans hHeapSub)
                          ((him.2.2.trans hvm.2.2).trans hramSubMid)
                          htStart ((him.1.trans hvm.1).trans (Nat.le_of_succ_le htBound))
                      have hsliceEq := Compiler.mutSlice_decoded_eq hdec1
                      simp only [mapDualAddress] at hsliceEq
                      rcases MutValue.mutSlice.inj hsliceEq with ⟨rfl, hbaseEq, hlenEq⟩
                      have hne0 : len ≠ 0 := by omega
                      simp only [hne0, ↓reduceIte] at hbaseEq
                      obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
                        ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                          (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                          (e1.environment hlb hdecLoc) hidx hHW1 hRW1 (hEnvS.mono hTP1)
                          hHeap1S hRam1S (hvm.2.1.trans hHeapSub) (hvm.2.2.trans hramSubMid)
                          hts1 (hvm.1.trans (Nat.le_of_succ_le htBound))
                      rw [hidxVal, Compiler.bounded_field] at bv2
                      rw [hidxVal] at hdec2
                      have hidxEq2 : idxE.denote a2 = (idx : F) := by
                        have h2f : ((MutWireValue.field idxE).map (ArithExpr.denote a2)).decode program.enums =
                            some (.field (idxE.denote a2)) := by
                          rw [Compiler.MutWireValue.map_field]
                          exact Compiler.decode_field program.enums (idxE.denote a2)
                        exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
                      have e12 := e1.trans e2
                      obtain ⟨a4, e4, bv4, bt4, hdec4, hts4, hHW3, hRW3⟩ :=
                        ihExpr (by simp at hsz; omega) h4 e2.layout e2.valid
                          (hlb.mono e12.increase) (e12.bound he) bt2 ((e12.polynomial he).trans hact)
                          (e12.environment hlb hdecLoc) hval hHW2 hRW2 (hEnvS.mono (hTP1.trans hTP2))
                          hHeap2S hRam2S hHeapSub hramSubMid hts2 (Nat.le_of_succ_le htBound)
                      have e14 := e12.trans e4
                      obtain ⟨a5, e5⟩ := Compiler.emitRange48_active h5 e4.layout e4.valid
                        (e14.bound he) (e4.bound bv2) ((e14.polynomial he).trans hact)
                        ((e4.polynomial bv2).trans hidxEq2) hidxB
                      have e15 := e14.trans e5
                      have hremB : (ArithExpr.sub (.sub lenE (.const 1)) idxE).inBounds s5.nextVar = true := by
                        simp [Scalar.Circuit.ArithExpr.inBounds,
                          ((e2.trans e4).trans e5).bound (bv1 lenE (by simp)),
                          (e4.trans e5).bound bv2]
                      have hremEq : (ArithExpr.sub (.sub lenE (.const 1)) idxE).denote a5 =
                          ((len - 1 - idx : Nat) : F) := by
                        change lenE.denote a5 - 1 - idxE.denote a5 = _
                        rw [((e2.trans e4).trans e5).polynomial (bv1 lenE (by simp)), ← hlenEq,
                          ((e4.trans e5).polynomial bv2).trans hidxEq2]
                        have hnat : len = (len - 1 - idx) + 1 + idx := by omega
                        have hcast := congrArg (fun n : Nat => (n : F)) hnat
                        push_cast at hcast
                        linear_combination hcast
                      obtain ⟨a6, e6⟩ := Compiler.emitRange48_active h6 e5.layout e5.valid
                        (e15.bound he) hremB ((e15.polynomial he).trans hact) hremEq
                        (by unfold sliceBound at hlenLt; omega)
                      have e16 := e15.trans e6
                      have holdWf : existing.wellFormed program.enums = true :=
                        hRW3 existing (List.mem_of_getElem? hcell)
                      obtain ⟨a7, e7, bold, holdDec⟩ := Compiler.freshValue_decoded_complete
                        hdecls htags h7 e6.layout e6.valid (mapDualAddress heapAddr ramAddr existing)
                        (by simp [mapDualAddress_type, hexTy])
                        (by simp [mapDualAddress_wellFormed, holdWf])
                      have holdDecSym : ((oldValV.map ArithExpr.var).map (ArithExpr.denote a7)).decode
                          program.enums = some (mapDualAddress heapAddr ramAddr existing) := by
                        simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using holdDec
                      have e17 := e16.trans e7
                      have e57 := (e5.trans e6).trans e7
                      obtain ⟨a15, e8_15, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                        h8 h9 h10 h11 h12 h13 h14 h15 e7.layout e7.valid (e17.bound he)
                        (e57.bound bt4) (bv4.mono e57.increase) ((e17.polynomial he).trans hact)
                        (e57.decoded_value bv4 hdec4) ((e57.polynomial bt4).trans (hts4 rfl))
                        htsLt (by omega)
                      have e1_15 := e17.trans e8_15
                      have e5_15 := e57.trans e8_15
                      have e4_15 := e4.trans e5_15
                      have e2_15 := e2.trans e4_15
                      have hts15 : vRes.nextTs.denote a15 = (t3 : F) :=
                        (e5_15.polynomial bt4).trans (hts4 rfl)
                      have haddr15 : baseE.denote a15 + idxE.denote a15 = ramAddr (base + idx) := by
                        rw [e2_15.polynomial (bv1 baseE (by simp)), ← hbaseEq,
                          (e4_15.polynomial bv2).trans hidxEq2]
                        exact (hctx.ramSliceContig target base len hcellsFin idx hIn).symm
                      have hnewDec15 := e5_15.decoded_value bv4 hdec4
                      have holdDec15 := e8_15.decoded_value bold holdDecSym
                      have hopB : (RamOp.mk .write vRes.value.words.length (.add baseE idxE)
                          (.var tPrev) vRes.nextTs (oldValV.map ArithExpr.var) vRes.value
                          enable).inBounds s15.nextVar = true := by
                        simp [RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                          e2_15.bound (bv1 baseE (by simp)), e4_15.bound bv2, btP, e5_15.bound bt4,
                          e1_15.bound he, List.all_eq_true]
                        refine ⟨fun v hv' => ?_, bv4.mono e5_15.increase⟩
                        have h := (bold.mono e8_15.increase) (.var v) (by simp [hv'])
                        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                      have e16' := Compiler.emitRamOp_complete h16 e8_15.layout e8_15.valid hopB
                        (fun _ => by
                          have h := hctx.writeOk (base + idx) existing newVal prevTs t3
                            ((oldValV.map ArithExpr.var).map (ArithExpr.denote a15))
                            (vRes.value.map (ArithExpr.denote a15)) htsLt holdDec15 hnewDec15
                          simpa [RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                            haddr15, htPVal, hts15] using h)
                      have hnewWf : newVal.wellFormed program.enums = true := by
                        have := (MutWireValue.decode_spec hdec4).2.1
                        simpa [mapDualAddress_wellFormed] using this
                      refine ⟨a15, e1_15.trans e16', Compiler.bounded_tuple.mpr (by simp),
                        by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                          (e5_15.trans e16').bound bt4],
                        by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil,
                          mapDualAddress] using Compiler.decode_tuple hdecls htags .nil,
                        ?_, hHW3, MutRam.wellFormed_set hRW3 hnewWf⟩
                      intro _
                      change vRes.nextTs.denote a15 + 1 = ((t3 + 1 : Nat) : F)
                      rw [hts15]; push_cast; rfl
  | sliceSub sliceExpr startExpr newLenExpr =>
      obtain ⟨target, base, len, startNat, newLenNat, mid1, t1, rts1, mid2, t2, rts2,
          hslice, hstart, hnewLen, hstB, hnlB, hIn, rfl⟩ :
          ∃ target, ∃ (base len startNat newLenNat : Nat), ∃ mid1 t1 rts1 mid2 t2 rts2,
            TimedEvalExpr program sLocals sliceExpr (heap, ram) tStart rts
              (.mutSlice target base len) mid1 t1 rts1 ∧
            TimedEvalExpr program sLocals startExpr mid1 t1 rts1 (.field (startNat : F)) mid2 t2 rts2 ∧
            TimedEvalExpr program sLocals newLenExpr mid2 t2 rts2 (.field (newLenNat : F))
              (heap', ram') tEnd rts' ∧
            startNat < sliceBound ∧ newLenNat < sliceBound ∧ startNat + newLenNat ≤ len ∧
            sVal = .mutSlice target (if newLenNat = 0 then 0 else base + startNat) newLenNat := by
        cases heval
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩
      rcases mid1 with ⟨mH1, mR1⟩
      rcases mid2 with ⟨mH2, mR2⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target' =>
          cases ws with
          | nil => simp at r1
          | cons baseE ws => cases ws with
            | nil => simp at r1
            | cons lenE ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨stRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨startE, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨hstVal, rfl⟩ := Compiler.asField_ok h3
                  obtain ⟨nlRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨newLenE, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨hnlVal, rfl⟩ := Compiler.asField_ok h5
                  obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨isZeroVar, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                  obtain ⟨invNewVar, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                  obtain ⟨outBaseVar, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                  obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                  obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                  obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                  obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
                  obtain ⟨⟨⟩, s16, h16, fin⟩ := Compiler.bind_ok.mp r15
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  have hnlm := hnewLen.mono
                  have hstm := hstart.mono
                  obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
                    exactEvalExpr_preserves_slicesValid hslice.toExact hEnvS hHeapS hRamS
                  obtain ⟨hTP2, _, hHeap2S, hRam2S⟩ :=
                    exactEvalExpr_preserves_slicesValid hstart.toExact (hEnvS.mono hTP1) hHeap1S hRam1S
                  have hSliceFin : ValueSlicesValid finalRam (.mutSlice target base len) :=
                    ((hVal1S.mono hstm.2.2).mono hnlm.2.2).mono hRamSub
                  simp only [valueSlicesValid_mutSlice] at hSliceFin
                  obtain ⟨hlenLt, hcellsFin⟩ := hSliceFin
                  obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                      hslice hHeapWf hRamWf hEnvS hHeapS hRamS
                      ((hstm.2.1.trans hnlm.2.1).trans hHeapSub)
                      ((hstm.2.2.trans hnlm.2.2).trans hRamSub)
                      htStart ((hstm.1.trans hnlm.1).trans htBound)
                  have hsliceEq := Compiler.mutSlice_decoded_eq hdec1
                  simp only [mapDualAddress] at hsliceEq
                  rcases MutValue.mutSlice.inj hsliceEq with ⟨rfl, hbaseEq, hlenEq⟩
                  obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
                    ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                      (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                      (e1.environment hlb hdecLoc) hstart hHW1 hRW1 (hEnvS.mono hTP1)
                      hHeap1S hRam1S (hnlm.2.1.trans hHeapSub) (hnlm.2.2.trans hRamSub)
                      hts1 (hnlm.1.trans htBound)
                  rw [hstVal, Compiler.bounded_field] at bv2
                  rw [hstVal] at hdec2
                  have hstEq2 : startE.denote a2 = (startNat : F) := by
                    have h2f : ((MutWireValue.field startE).map (ArithExpr.denote a2)).decode program.enums =
                        some (.field (startE.denote a2)) := by
                      rw [Compiler.MutWireValue.map_field]
                      exact Compiler.decode_field program.enums (startE.denote a2)
                    exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
                  have e12 := e1.trans e2
                  obtain ⟨a4, e4, bv4, bt4, hdec4, hts4, hHW3, hRW3⟩ :=
                    ihExpr (by simp at hsz; omega) h4 e2.layout e2.valid
                      (hlb.mono e12.increase) (e12.bound he) bt2 ((e12.polynomial he).trans hact)
                      (e12.environment hlb hdecLoc) hnewLen hHW2 hRW2 (hEnvS.mono (hTP1.trans hTP2))
                      hHeap2S hRam2S hHeapSub hRamSub hts2 htBound
                  rw [hnlVal, Compiler.bounded_field] at bv4
                  rw [hnlVal] at hdec4
                  have hnlEq4 : newLenE.denote a4 = (newLenNat : F) := by
                    have h4f : ((MutWireValue.field newLenE).map (ArithExpr.denote a4)).decode program.enums =
                        some (.field (newLenE.denote a4)) := by
                      rw [Compiler.MutWireValue.map_field]
                      exact Compiler.decode_field program.enums (newLenE.denote a4)
                    exact MutValue.field.inj (Option.some.inj (h4f.symm.trans (by simpa [mapDualAddress] using hdec4)))
                  have e14 := e12.trans e4
                  obtain ⟨a6, e6⟩ := Compiler.emitRange48_active h6 e4.layout e4.valid
                    (e14.bound he) (e4.bound bv2) ((e14.polynomial he).trans hact)
                    ((e4.polynomial bv2).trans hstEq2) hstB
                  have e16 := e14.trans e6
                  obtain ⟨a7, e7⟩ := Compiler.emitRange48_active h7 e6.layout e6.valid
                    (e16.bound he) (e6.bound bv4) ((e16.polynomial he).trans hact)
                    ((e6.polynomial bv4).trans hnlEq4) hnlB
                  have e17 := e16.trans e7
                  have hremB : (ArithExpr.sub (.sub lenE startE) newLenE).inBounds s7.nextVar = true := by
                    simp [Scalar.Circuit.ArithExpr.inBounds,
                      (((e2.trans e4).trans e6).trans e7).bound (bv1 lenE (by simp)),
                      ((e4.trans e6).trans e7).bound bv2, (e6.trans e7).bound bv4]
                  have hremEq : (ArithExpr.sub (.sub lenE startE) newLenE).denote a7 =
                      ((len - startNat - newLenNat : Nat) : F) := by
                    change lenE.denote a7 - startE.denote a7 - newLenE.denote a7 = _
                    rw [(((e2.trans e4).trans e6).trans e7).polynomial (bv1 lenE (by simp)), ← hlenEq,
                      (((e4.trans e6).trans e7).polynomial bv2).trans hstEq2,
                      ((e6.trans e7).polynomial bv4).trans hnlEq4]
                    have hnat : len = (len - startNat - newLenNat) + startNat + newLenNat := by omega
                    have hcast := congrArg (fun n : Nat => (n : F)) hnat
                    push_cast at hcast
                    linear_combination hcast
                  obtain ⟨a8, e8⟩ := Compiler.emitRange48_active h8 e7.layout e7.valid
                    (e17.bound he) hremB ((e17.polynomial he).trans hact) hremEq
                    (by unfold sliceBound at hlenLt; omega)
                  have e18 := e17.trans e8
                  let izVal : F := if newLenNat = 0 then 1 else 0
                  let invVal : F := if newLenNat = 0 then 0 else (newLenNat : F)⁻¹
                  let outBaseVal : F := if newLenNat = 0 then 0 else ramAddr (base + startNat)
                  obtain ⟨a9, e9, bIz, haIz⟩ := Compiler.fresh_complete h9 e8.layout e8.valid izVal
                  obtain ⟨a10, e10, bInv, haInv⟩ := Compiler.fresh_complete h10 e9.layout e9.valid invVal
                  obtain ⟨a11, e11, bOut, haOut⟩ := Compiler.fresh_complete h11 e10.layout e10.valid outBaseVal
                  have e9_11 := (e9.trans e10).trans e11
                  have e1_11 := e18.trans e9_11
                  have e6_11 := ((e6.trans e7).trans e8).trans e9_11
                  have e4_11 := e4.trans e6_11
                  have e2_11 := e2.trans e4_11
                  have hIz11 : a11 isZeroVar = izVal := ((e10.trans e11).agree isZeroVar bIz).trans haIz
                  have hInv11 : a11 invNewVar = invVal := (e11.agree invNewVar bInv).trans haInv
                  have hOut11 : a11 outBaseVar = outBaseVal := haOut
                  have hst11 : startE.denote a11 = (startNat : F) := (e4_11.polynomial bv2).trans hstEq2
                  have hnl11 : newLenE.denote a11 = (newLenNat : F) := (e6_11.polynomial bv4).trans hnlEq4
                  have hbase11 : baseE.denote a11 = (if len = 0 then 0 else ramAddr base) :=
                    (e2_11.polynomial (bv1 baseE (by simp))).trans hbaseEq.symm
                  have bIz11 : isZeroVar < s11.nextVar := lt_of_lt_of_le bIz (e10.trans e11).increase
                  have bInv11 : invNewVar < s11.nextVar := lt_of_lt_of_le bInv e11.increase
                  have e12' := Compiler.boolean_complete h12 e11.layout e11.valid
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, bIz11])
                    (by change a11 isZeroVar = 0 ∨ a11 isZeroVar = 1
                        rw [hIz11]; by_cases h0 : newLenNat = 0 <;> simp [izVal, h0])
                  have e13' := Compiler.guarded_complete h13 e12'.layout e12'.valid
                    ((e1_11.trans e12').bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12'.increase, (e6_11.trans e12').bound bv4])
                    (Or.inr (by
                      change a11 isZeroVar * newLenE.denote a11 = 0
                      rw [hIz11, hnl11]; by_cases h0 : newLenNat = 0 <;> simp [izVal, h0]))
                  have e12_13 := e12'.trans e13'
                  have e14' := Compiler.guarded_complete h14 e13'.layout e13'.valid
                    ((e1_11.trans e12_13).bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12_13.increase, (e6_11.trans e12_13).bound bv4,
                      lt_of_lt_of_le bInv11 e12_13.increase])
                    (Or.inr (by
                      change (1 - a11 isZeroVar) * (1 - newLenE.denote a11 * a11 invNewVar) = 0
                      rw [hIz11, hnl11, hInv11]
                      by_cases h0 : newLenNat = 0
                      · simp [izVal, h0]
                      · have hneF : (newLenNat : F) ≠ 0 :=
                          fun hz => h0 (hctx.smallCast newLenNat hnlB hz)
                        simp [izVal, invVal, h0, mul_inv_cancel₀ hneF]))
                  have e12_14 := e12_13.trans e14'
                  have e15' := Compiler.guarded_complete h15 e14'.layout e14'.valid
                    ((e1_11.trans e12_14).bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12_14.increase, lt_of_lt_of_le bOut e12_14.increase])
                    (Or.inr (by
                      change a11 isZeroVar * a11 outBaseVar = 0
                      rw [hIz11, hOut11]; by_cases h0 : newLenNat = 0 <;> simp [izVal, outBaseVal, h0]))
                  have e12_15 := e12_14.trans e15'
                  have e16' := Compiler.guarded_complete h16 e15'.layout e15'.valid
                    ((e1_11.trans e12_15).bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      lt_of_lt_of_le bIz11 e12_15.increase, lt_of_lt_of_le bOut e12_15.increase,
                      (e2_11.trans e12_15).bound (bv1 baseE (by simp)),
                      (e4_11.trans e12_15).bound bv2])
                    (Or.inr (by
                      change (1 - a11 isZeroVar) *
                        (a11 outBaseVar - (baseE.denote a11 + startE.denote a11)) = 0
                      rw [hIz11, hOut11, hbase11, hst11]
                      by_cases h0 : newLenNat = 0
                      · simp [izVal, h0]
                      · have hlenNe0 : len ≠ 0 := by omega
                        have hstLt : startNat < len := by omega
                        have hcontig := hctx.ramSliceContig target base len hcellsFin startNat hstLt
                        simp [izVal, outBaseVal, h0, hlenNe0, hcontig]))
                  have e12_16 := e12_15.trans e16'
                  obtain ⟨_, _, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
                  have hcn : target.checkNames program.enums = .ok () := by
                    simpa [MutTy.checkNames] using Compiler.layout_checkNames hlay1
                  refine ⟨a11, e1_11.trans e12_16,
                    Compiler.bounded_mutSlice.mpr ⟨by simp [ArithExpr.inBounds,
                      Scalar.Circuit.ArithExpr.inBounds, lt_of_lt_of_le bOut e12_16.increase],
                      (e6_11.trans e12_16).bound bv4⟩,
                    (e6_11.trans e12_16).bound bt4, ?_,
                    fun hmut => ((e6_11.trans e12_16).polynomial bt4).trans (hts4 hmut),
                    hHW3, hRW3⟩
                  simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                    Scalar.Circuit.ArithExpr.denote, hOut11, hnl11, mapDualAddress]
                  have houtEq : outBaseVal =
                      if newLenNat = 0 then 0 else ramAddr (if newLenNat = 0 then 0 else base + startNat) := by
                    by_cases h0 : newLenNat = 0 <;> simp [outBaseVal, h0]
                  rw [houtEq]
                  exact Compiler.decode_mutSlice hcn _ (newLenNat : F)
  | neg e =>
      obtain ⟨input, hsub, hneg⟩ : ∃ input,
          TimedEvalExpr program sLocals e (heap, ram) tStart rts input (heap', ram') tEnd rts' ∧
          evalNeg input = .ok sVal := by
        cases heval; exact ⟨_, ‹_›, ‹_›⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, _, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨poly, _, h2, fin⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hval, rfl⟩ := Compiler.asField_ok h2
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      obtain ⟨a, ext, bv, bt, hdec, hts', hHW, hRW⟩ :=
        ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
          hsub hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
      rw [hval] at bv hdec
      have hwf' : mapDualAddress heapAddr ramAddr input = .field (poly.denote a) :=
        Option.some.inj (hdec.symm.trans (by
          rw [Compiler.MutWireValue.map_field]; exact Compiler.decode_field program.enums (poly.denote a)))
      cases input with
      | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
          simp [evalNeg] at hneg
      | field x =>
          simp only [mapDualAddress, MutValue.field.injEq] at hwf'
          simp only [evalNeg, Except.ok.injEq] at hneg
          subst sVal
          refine ⟨a, ext,
            by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bv,
            bt, ?_, hts', hHW, hRW⟩
          simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote, ← hwf', zero_sub, mapDualAddress]
          exact Compiler.decode_field program.enums (-x)
  | hint type key _ =>
      obtain ⟨keyVal, c, hkey, hcTyped, rfl⟩ : ∃ keyVal, ∃ c : MutConstant F,
          TimedEvalExpr program sLocals key (heap, ram) tStart rts keyVal (heap', ram') tEnd rts' ∧
          c.WellTyped program.enums type ∧ sVal = c.toValue := by
        cases heval; exact ⟨_, _, ‹_›, ‹_›, rfl⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨kRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      split at r1
      · simp at r1
      · obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        obtain ⟨a1, e1, _, bt1, _, hts1, hHW1, hRW1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
            hkey hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
        have hcSpec : c.type = type ∧ c.wellFormed program.enums = true := by
          simpa [MutValue.WellTyped, MutValue.hasType] using hcTyped
        obtain ⟨a2, e2, bres, hdec2⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
          e1.layout e1.valid c.toValue (by simp [hcSpec.1]) (by simp [hcSpec.2])
        have e12 := e1.trans e2
        have hdecSym : ((result.map ArithExpr.var).map (ArithExpr.denote a2)).decode
            program.enums = some c.toValue := by
          simpa [Compiler.MutWireValue.map_map, Function.comp_def,
            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hdec2
        obtain ⟨a3, e3⟩ := Compiler.validateValue_complete htags h3 e2.layout e2.valid
          (e12.bound he) bres (Or.inr ⟨c.toValue, hdecSym⟩)
        exact ⟨a3, e12.trans e3, bres.mono e3.increase, (e2.trans e3).bound bt1,
          by rw [mapDualAddress_constant]; exact e3.decoded_value bres hdecSym,
          fun hmut => ((e2.trans e3).polynomial bt1).trans (hts1 hmut), hHW1, hRW1⟩
  | assertEq assertion left right =>
      cases heval with
      | assertEq hl hr haeq =>
          obtain ⟨_, hsame, rfl⟩ := evalAssertEq_ok.mp haeq
          simp only [Compiler.lowerExpr] at compiled
          obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
          obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
          split at r2
          · simp at r2
          · obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
            have hrm := hr.mono
            obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
              exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
            obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
              ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                hl hHeapWf hRamWf hEnvS hHeapS hRamS (hrm.2.1.trans hHeapSub) (hrm.2.2.trans hRamSub)
                htStart (hrm.1.trans htBound)
            obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
              ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                (e1.environment hlb hdecLoc) hr hHW1 hRW1 (hEnvS.mono hTP1)
                hHeap1S hRam1S hHeapSub hRamSub hts1 htBound
            have e12 := e1.trans e2
            have hdec1_2 := e2.decoded_value bv1 hdec1
            rw [hsame] at hdec1_2
            have e3 := Compiler.constrainValue_decoded_complete hdecls h3 e2.layout e2.valid
              (e12.bound he) (bv1.mono e2.increase) bv2 hdec1_2 hdec2
            exact ⟨a2, e12.trans e3, Compiler.bounded_tuple.mpr (by simp), e3.bound bt2,
              by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil, mapDualAddress] using
                Compiler.decode_tuple hdecls htags .nil,
              fun hmut => (e3.polynomial bt2).trans (hts2 hmut), hHW2, hRW2⟩
  | ptrEq left right =>
      obtain ⟨target, i1, i2, mid, tm, rtsm, hl, hr, hb1, hb2, rfl⟩ :
          ∃ target i1 i2 mid tm rtsm,
            TimedEvalExpr program sLocals left (heap, ram) tStart rts (.ptr target i1) mid tm rtsm ∧
            TimedEvalExpr program sLocals right mid tm rtsm (.ptr target i2) (heap', ram') tEnd rts' ∧
            i1 < heap'.length ∧ i2 < heap'.length ∧
            sVal = .field (if i1 = i2 then 1 else 0) := by
        cases heval; exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩
      rcases mid with ⟨mH, mR⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | ptr target1 =>
          cases ws1 with
          | nil => simp at r1
          | cons a1 ws1 => cases ws1 with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                cases t2 with
                | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                | ptr target2 =>
                    cases ws2 with
                    | nil => simp at r2
                    | cons a2 ws2 => cases ws2 with
                      | cons => simp at r2
                      | nil =>
                          dsimp only at r2
                          split at r2
                          · simp at r2
                          · obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                            have hrm := hr.mono
                            obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
                              exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
                            obtain ⟨x1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                              ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact
                                hdecLoc hl hHeapWf hRamWf hEnvS hHeapS hRamS
                                (hrm.2.1.trans hHeapSub) (hrm.2.2.trans hRamSub)
                                htStart (hrm.1.trans htBound)
                            obtain ⟨x2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
                              ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                                (hlb.mono e1.increase) (e1.bound he) bt1
                                ((e1.polynomial he).trans hact) (e1.environment hlb hdecLoc)
                                hr hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                                hHeapSub hRamSub hts1 htBound
                            have hp1 := Compiler.ptr_decoded_eq hdec1
                            simp only [mapDualAddress] at hp1
                            have ha1Eq := (MutValue.ptr.inj hp1).2
                            have hp2 := Compiler.ptr_decoded_eq hdec2
                            simp only [mapDualAddress] at hp2
                            have ha2Eq := (MutValue.ptr.inj hp2).2
                            have bDiff : (ArithExpr.sub a1 a2).inBounds s2.nextVar = true := by
                              simp [Scalar.Circuit.ArithExpr.inBounds,
                                e2.bound (bv1 a1 (by simp)), bv2 a2 (by simp)]
                            obtain ⟨x3, e3, beq⟩ :=
                              Compiler.equalIndicator_complete h3 e2.layout e2.valid bDiff
                            have hlenLe := hHeapSub.length_le
                            have hiff : a1.denote x3 = a2.denote x3 ↔ i1 = i2 := by
                              rw [e3.polynomial (e2.bound (bv1 a1 (by simp))),
                                e2.polynomial (bv1 a1 (by simp)), ← ha1Eq,
                                e3.polynomial (bv2 a2 (by simp)), ← ha2Eq]
                              exact ⟨hctx.heapInj i1 (lt_of_lt_of_le hb1 hlenLe) i2
                                (lt_of_lt_of_le hb2 hlenLe), congrArg heapAddr⟩
                            have hind := Compiler.equalIndicator_sound h3 e3.valid.constraints
                            change eqE.denote x3 =
                              if a1.denote x3 - a2.denote x3 = 0 then 1 else 0 at hind
                            have heqVal : eqE.denote x3 = if i1 = i2 then 1 else 0 := by
                              rw [hind]; simp only [sub_eq_zero, hiff]
                            exact ⟨x3, (e1.trans e2).trans e3, Compiler.bounded_field.mpr beq,
                              e3.bound bt2,
                              by simpa [Compiler.MutWireValue.map_field, heqVal, mapDualAddress] using
                                Compiler.decode_field program.enums (if i1 = i2 then (1 : F) else 0),
                              fun hmut => (e3.polynomial bt2).trans (hts2 hmut), hHW2, hRW2⟩
  | mutPtrEq left right =>
      obtain ⟨target, i1, i2, mid, tm, rtsm, hl, hr, hb1, hb2, rfl⟩ :
          ∃ target i1 i2 mid tm rtsm,
            TimedEvalExpr program sLocals left (heap, ram) tStart rts (.mutPtr target i1) mid tm rtsm ∧
            TimedEvalExpr program sLocals right mid tm rtsm (.mutPtr target i2) (heap', ram') tEnd rts' ∧
            i1 < ram'.length ∧ i2 < ram'.length ∧
            sVal = .field (if i1 = i2 then 1 else 0) := by
        cases heval; exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩
      rcases mid with ⟨mH, mR⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
      | mutPtr target1 =>
          cases ws1 with
          | nil => simp at r1
          | cons a1 ws1 => cases ws1 with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
                cases t2 with
                | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                | mutPtr target2 =>
                    cases ws2 with
                    | nil => simp at r2
                    | cons a2 ws2 => cases ws2 with
                      | cons => simp at r2
                      | nil =>
                          dsimp only at r2
                          split at r2
                          · simp at r2
                          · obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                            have hrm := hr.mono
                            obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
                              exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
                            obtain ⟨x1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
                              ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact
                                hdecLoc hl hHeapWf hRamWf hEnvS hHeapS hRamS
                                (hrm.2.1.trans hHeapSub) (hrm.2.2.trans hRamSub)
                                htStart (hrm.1.trans htBound)
                            obtain ⟨x2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
                              ihExpr (by simp at hsz; omega) h2 e1.layout e1.valid
                                (hlb.mono e1.increase) (e1.bound he) bt1
                                ((e1.polynomial he).trans hact) (e1.environment hlb hdecLoc)
                                hr hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                                hHeapSub hRamSub hts1 htBound
                            have hp1 := Compiler.mutPtr_decoded_eq hdec1
                            simp only [mapDualAddress] at hp1
                            have ha1Eq := (MutValue.mutPtr.inj hp1).2
                            have hp2 := Compiler.mutPtr_decoded_eq hdec2
                            simp only [mapDualAddress] at hp2
                            have ha2Eq := (MutValue.mutPtr.inj hp2).2
                            have bDiff : (ArithExpr.sub a1 a2).inBounds s2.nextVar = true := by
                              simp [Scalar.Circuit.ArithExpr.inBounds,
                                e2.bound (bv1 a1 (by simp)), bv2 a2 (by simp)]
                            obtain ⟨x3, e3, beq⟩ :=
                              Compiler.equalIndicator_complete h3 e2.layout e2.valid bDiff
                            have hiff : a1.denote x3 = a2.denote x3 ↔ i1 = i2 := by
                              rw [e3.polynomial (e2.bound (bv1 a1 (by simp))),
                                e2.polynomial (bv1 a1 (by simp)), ← ha1Eq,
                                e3.polynomial (bv2 a2 (by simp)), ← ha2Eq]
                              exact ⟨hctx.ramInj i1 (lt_of_lt_of_le hb1 hRamSub.1) i2
                                (lt_of_lt_of_le hb2 hRamSub.1), congrArg ramAddr⟩
                            have hind := Compiler.equalIndicator_sound h3 e3.valid.constraints
                            change eqE.denote x3 =
                              if a1.denote x3 - a2.denote x3 = 0 then 1 else 0 at hind
                            have heqVal : eqE.denote x3 = if i1 = i2 then 1 else 0 := by
                              rw [hind]; simp only [sub_eq_zero, hiff]
                            exact ⟨x3, (e1.trans e2).trans e3, Compiler.bounded_field.mpr beq,
                              e3.bound bt2,
                              by simpa [Compiler.MutWireValue.map_field, heqVal, mapDualAddress] using
                                Compiler.decode_field program.enums (if i1 = i2 then (1 : F) else 0),
                              fun hmut => (e3.polynomial bt2).trans (hts2 hmut), hHW2, hRW2⟩
  | binary op left right =>
      obtain ⟨lv, rv, mid, tm, rtsm, hl, hr, hcomp⟩ : ∃ lv rv mid tm rtsm,
          TimedEvalExpr program sLocals left (heap, ram) tStart rts lv mid tm rtsm ∧
          TimedEvalExpr program sLocals right mid tm rtsm rv (heap', ram') tEnd rts' ∧
          evalBinOp op lv rv = .ok sVal := by
        cases heval; exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›⟩
      rcases mid with ⟨mH, mR⟩
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨lPoly, _, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hlVal, rfl⟩ := Compiler.asField_ok h2
      obtain ⟨rRes, s2, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨rPoly, _, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨hrVal, rfl⟩ := Compiler.asField_ok h4
      have hrm := hr.mono
      obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
        exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
      obtain ⟨x1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
          hl hHeapWf hRamWf hEnvS hHeapS hRamS (hrm.2.1.trans hHeapSub) (hrm.2.2.trans hRamSub)
          htStart (hrm.1.trans htBound)
      obtain ⟨x2, e2, bv2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
        ihExpr (by simp at hsz; omega) h3 e1.layout e1.valid
          (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
          (e1.environment hlb hdecLoc) hr hHW1 hRW1 (hEnvS.mono hTP1)
          hHeap1S hRam1S hHeapSub hRamSub hts1 htBound
      rw [hlVal, Compiler.bounded_field] at bv1
      rw [hrVal, Compiler.bounded_field] at bv2
      rw [hlVal] at hdec1; rw [hrVal] at hdec2
      have hdec1_2 := e2.decoded_value (Compiler.bounded_field.mpr bv1) hdec1
      cases lv with
      | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
          simp [evalBinOp] at hcomp
      | field lv =>
          cases rv with
          | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
              simp [evalBinOp] at hcomp
          | field rv =>
              have h1f : ((MutWireValue.field lPoly).map (ArithExpr.denote x2)).decode program.enums =
                  some (.field (lPoly.denote x2)) := by
                rw [Compiler.MutWireValue.map_field]
                exact Compiler.decode_field program.enums (lPoly.denote x2)
              have h2f : ((MutWireValue.field rPoly).map (ArithExpr.denote x2)).decode program.enums =
                  some (.field (rPoly.denote x2)) := by
                rw [Compiler.MutWireValue.map_field]
                exact Compiler.decode_field program.enums (rPoly.denote x2)
              have hlEq : lPoly.denote x2 = lv :=
                MutValue.field.inj (Option.some.inj (h1f.symm.trans (by simpa [mapDualAddress] using hdec1_2)))
              have hrEq : rPoly.denote x2 = rv :=
                MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
              cases op with
              | add =>
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
                  simp only [evalBinOp, Except.ok.injEq] at hcomp; subst sVal
                  exact ⟨x2, e1.trans e2,
                    by simp [Compiler.bounded_field, ArithExpr.inBounds,
                      Scalar.Circuit.ArithExpr.inBounds, e2.bound bv1, bv2], bt2,
                    by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                        Scalar.Circuit.ArithExpr.denote, hlEq, hrEq, mapDualAddress]
                       exact Compiler.decode_field program.enums _,
                    hts2, hHW2, hRW2⟩
              | sub =>
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
                  simp only [evalBinOp, Except.ok.injEq] at hcomp; subst sVal
                  exact ⟨x2, e1.trans e2,
                    by simp [Compiler.bounded_field, ArithExpr.inBounds,
                      Scalar.Circuit.ArithExpr.inBounds, e2.bound bv1, bv2], bt2,
                    by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                        Scalar.Circuit.ArithExpr.denote, hlEq, hrEq, mapDualAddress]
                       exact Compiler.decode_field program.enums _,
                    hts2, hHW2, hRW2⟩
              | mul =>
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
                  simp only [evalBinOp, Except.ok.injEq] at hcomp; subst sVal
                  exact ⟨x2, e1.trans e2,
                    by simp [Compiler.bounded_field, ArithExpr.inBounds,
                      Scalar.Circuit.ArithExpr.inBounds, e2.bound bv1, bv2], bt2,
                    by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                        Scalar.Circuit.ArithExpr.denote, hlEq, hrEq, mapDualAddress]
                       exact Compiler.decode_field program.enums _,
                    hts2, hHW2, hRW2⟩
              | div =>
                  obtain ⟨inv, s3, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨⟨⟩, s4, h6, fin⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  by_cases hrz : rv = 0
                  · simp [evalBinOp, hrz] at hcomp
                  · simp only [evalBinOp, hrz, ↓reduceIte, Except.ok.injEq] at hcomp
                    subst sVal
                    obtain ⟨x3, e3, binv, hinvEq⟩ :=
                      Compiler.fresh_complete h5 e2.layout e2.valid rv⁻¹
                    have e13 := (e1.trans e2).trans e3
                    have hr3 : rPoly.denote x3 = rv := (e3.polynomial bv2).trans hrEq
                    have hl3 : lPoly.denote x3 = lv := (e3.polynomial (e2.bound bv1)).trans hlEq
                    have e4 := Compiler.guarded_complete h6 e3.layout e3.valid (e13.bound he)
                      (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e3.bound bv2, binv])
                      (Or.inr (by
                        change rPoly.denote x3 * x3 inv - 1 = 0
                        rw [hr3, hinvEq, mul_inv_cancel₀ hrz, sub_self]))
                    exact ⟨x3, e13.trans e4,
                      by simp [Compiler.bounded_field, ArithExpr.inBounds,
                        Scalar.Circuit.ArithExpr.inBounds,
                        ((e2.trans e3).trans e4).bound bv1, lt_of_lt_of_le binv e4.increase],
                      (e3.trans e4).bound bt2,
                      by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                          Scalar.Circuit.ArithExpr.denote, hl3, hinvEq, mapDualAddress,
                          div_eq_mul_inv]
                         exact Compiler.decode_field program.enums _,
                      fun hmut => ((e3.trans e4).polynomial bt2).trans (hts2 hmut),
                      hHW2, hRW2⟩
  | call name args =>
      obtain ⟨vals, mid, tm, rtsm, hargs, hcallee⟩ : ∃ vals mid tm rtsm,
          TimedEvalArgs program sLocals args (heap, ram) tStart rts vals mid tm rtsm ∧
          TimedEvalFn program name vals mid tm rtsm sVal (heap', ram') tEnd rts' := by
        cases heval; exact ⟨_, _, _, _, ‹_›, ‹_›⟩
      rcases mid with ⟨mH, mR⟩
      cases hf : program.findSignature? name with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some callee =>
          simp only [Compiler.lowerExpr, hf] at compiled
          split at compiled
          · simp at compiled
          · rename_i hallow
            obtain ⟨⟨argVals, tArgs, evsArgs⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
            split at r1
            · simp at r1
            · obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
              obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
              obtain ⟨⟨⟩, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
              obtain ⟨⟨⟩, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
              have hcm := hcallee.mono
              obtain ⟨a1, e1, bArgs, bt1, hdecArgs, hts1, hHW1, hRW1⟩ :=
                ihArgs (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
                  hargs hHeapWf hRamWf hEnvS hHeapS hRamS
                  (hcm.2.1.trans hHeapSub) (hcm.2.2.trans hRamSub)
                  htStart (hcm.1.trans htBound)
              have hfnWT := evalFn_preserves_wellTyped hcheck hf hHW1 hRW1
                hcallee.toExact.toEvalFn
              obtain ⟨a2, e2, bres, hresDec⟩ := Compiler.freshValue_decoded_complete
                hdecls htags h2 e1.layout e1.valid (mapDualAddress heapAddr ramAddr sVal)
                (by simp [mapDualAddress_type, hfnWT.1])
                (by simp [mapDualAddress_wellFormed, hfnWT.2.1])
              have e12 := e1.trans e2
              have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
                (Or.inr ((e12.polynomial he).trans hact))
              have e13 := e12.trans e3
              have hdecArgs3 := (e2.trans e3).decoded_values bArgs hdecArgs
              obtain ⟨a4, e4⟩ := Compiler.validateValues_complete htags h4 e3.layout e3.valid
                (e13.bound he) (fun w hw => (bArgs w hw).mono (e2.trans e3).increase)
                (Or.inr (fun w hw => by
                  have h := Compiler.DecodesValues.each hdecArgs3
                  exact h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
              have e14 := e13.trans e4
              have hresDecSym : ((result.map ArithExpr.var).map (ArithExpr.denote a4)).decode
                  program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                have h := (e3.trans e4).variables bres
                simp only [Compiler.MutWireValue.map_map, Function.comp_def,
                  ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                change (result.map a4).decode program.enums = _
                rw [h]; exact hresDec
              obtain ⟨a5, e5⟩ := Compiler.validateValue_complete htags h5 e4.layout e4.valid
                (e14.bound he) (bres.mono (e3.trans e4).increase)
                (Or.inr ⟨_, hresDecSym⟩)
              have e15 := e14.trans e5
              have e25 := ((e2.trans e3).trans e4).trans e5
              have e35 := (e3.trans e4).trans e5
              have hdecArgs5 := e25.decoded_values bArgs hdecArgs
              have hresDec5 : (result.map a5).decode program.enums =
                  some (mapDualAddress heapAddr ramAddr sVal) := by
                rw [e35.variables bres]; exact hresDec
              cases hmutC : callee.isMutable with
              | true =>
                  simp only [hmutC, ↓reduceIte] at r6
                  obtain ⟨tAfter, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  have hmutSelf : isMutable = true := by
                    cases isMutable <;> simp [hmutC] at hallow ⊢
                  subst hmutSelf
                  obtain ⟨a6, e6, btA, htAVal⟩ :=
                    Compiler.fresh_complete h6 e5.layout e5.valid (tEnd : F)
                  have e16 := e15.trans e6
                  have e26 := e25.trans e6
                  have e36 := e35.trans e6
                  have hsendB : (MutSend.mk name argVals result (some (tArgs, tAfter)) enable).inBounds
                      s6.nextVar = true := by
                    have hresW : result.words.all (· < s6.nextVar) = true := by
                      rw [List.all_eq_true]
                      intro v hv'
                      have hb' := (bres.mono e36.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb'
                    have hargW : (argVals.flatMap MutWireValue.words).all
                        (ArithExpr.inBounds s6.nextVar) = true := by
                      rw [List.all_eq_true]
                      intro p hp
                      obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                      exact (bArgs w hw).mono e26.increase p hpw
                    simp [MutSend.inBounds, hresW, e16.bound he, hargW, e26.bound bt1, btA]
                  have hts6 : tArgs.denote a6 = (tm : F) :=
                    (e26.polynomial bt1).trans (hts1 rfl)
                  have e7 := Compiler.emitSend_complete h7 e6.layout e6.valid hsendB (fun _ => by
                    have h := hctx.mutCallOk name vals sVal tm tEnd
                      (argVals.map (MutWireValue.map (ArithExpr.denote a6)))
                      (result.map a6) (by simp [hf, hmutC])
                      ⟨mH, heap', mR, ram', rtsm, rts', hcallee⟩
                      (e26.decoded_values bArgs hdecArgs)
                      (by rw [e36.variables bres]; exact hresDec)
                    simpa [MutSend.message, hts6, htAVal] using h)
                  exact ⟨a6, e16.trans e7, bres.mono (e36.trans e7).increase,
                    by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
                      lt_of_lt_of_le btA e7.increase,
                    by simp only [Compiler.MutWireValue.map_map, Function.comp_def,
                        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                       change (result.map a6).decode program.enums = _
                       rw [e36.variables bres]; exact hresDec,
                    fun _ => htAVal, hfnWT.2.2.1, hfnWT.2.2.2.1⟩
              | false =>
                  simp only [hmutC, Bool.false_eq_true, ↓reduceIte] at r6
                  obtain ⟨⟨⟩, s6, h6, fin⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  cases hcallee with
                  | mutable hsigT _ _ =>
                      simp [hf, hmutC] at hsigT
                  | pure _ hexact =>
                      have hsendB : (MutSend.mk name argVals result none enable).inBounds
                          s5.nextVar = true := by
                        have hresW : result.words.all (· < s5.nextVar) = true := by
                          rw [List.all_eq_true]
                          intro v hv'
                          have hb' := (bres.mono e35.increase) (.var v) (by simp [hv'])
                          simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb'
                        have hargW : (argVals.flatMap MutWireValue.words).all
                            (ArithExpr.inBounds s5.nextVar) = true := by
                          rw [List.all_eq_true]
                          intro p hp
                          obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                          exact (bArgs w hw).mono e25.increase p hpw
                        simp [MutSend.inBounds, hresW, e15.bound he, hargW]
                      have e6 := Compiler.emitSend_complete h6 e5.layout e5.valid hsendB (fun _ => by
                        exact hctx.pureCallOk name vals sVal
                          (argVals.map (MutWireValue.map (ArithExpr.denote a5)))
                          (result.map a5) (by simp [hf, hmutC])
                          ⟨mH, heap', ram', hexact⟩ hdecArgs5 hresDec5)
                      exact ⟨a5, e15.trans e6, bres.mono (e35.trans e6).increase,
                        (e25.trans e6).bound bt1,
                        by simp only [Compiler.MutWireValue.map_map, Function.comp_def,
                            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                           exact hresDec5,
                        fun hmut => ((e25.trans e6).polynomial bt1).trans (hts1 hmut),
                        hfnWT.2.2.1, hfnWT.2.2.2.1⟩
  | matchValue scrutinee arms =>
      cases heval with
      | matchValue hscrut hsel hbranch =>
          simp only [Compiler.lowerExpr] at compiled
          obtain ⟨⟨⟩, _, hc, r0⟩ := Compiler.bind_ok.mp compiled
          obtain ⟨_, rfl⟩ := Compiler.lift_eq_ok hc
          obtain ⟨mType, _, ht', r1⟩ := Compiler.bind_ok.mp r0
          obtain ⟨hmType, rfl⟩ := Compiler.lift_eq_ok ht'
          obtain ⟨sRes, s1, h1, r2⟩ := Compiler.bind_ok.mp r1
          obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r2
          obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
          have hbm := hbranch.mono
          obtain ⟨hTP1, hScrutS, hHeap1S, hRam1S⟩ :=
            exactEvalExpr_preserves_slicesValid hscrut.toExact hEnvS hHeapS hRamS
          obtain ⟨a1, e1, bs1, bt1, hdecS, hts1, hHW1, hRW1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
              hscrut hHeapWf hRamWf hEnvS hHeapS hRamS
              (hbm.2.1.trans hHeapSub) (hbm.2.2.trans hRamSub)
              htStart (hbm.1.trans htBound)
          have hlocWf := decoded_env_wellFormed hdecLoc
          have hlocTys := decoded_env_types hdecLoc
          have hmType' : inferType program function isMutable (environmentTypes sLocals)
              (.matchValue scrutinee arms) = .ok mType := by
            cases hinf : inferType program function isMutable
                (locals.map fun p => (p.1, p.2.type)) (.matchValue scrutinee arms) with
            | error _ => simp [hinf, Except.mapError] at hmType
            | ok ty =>
                simp only [hinf, Except.mapError, Except.ok.injEq] at hmType
                subst ty; rwa [hlocTys]
          have hmatchWT := evalExpr_preserves_wellTyped hcheck
            (EvalExpr.matchValue hscrut.toExact.toEvalExpr hsel hbranch.toExact.toEvalExpr)
            hlocWf hHeapWf hRamWf function isMutable mType hmType'
          obtain ⟨a2, e2, bres, hresDec⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
            e1.layout e1.valid (mapDualAddress heapAddr ramAddr sVal)
            (by simp [mapDualAddress_type, hmatchWT.1])
            (by simp [mapDualAddress_wellFormed, hmatchWT.2.1])
          have e12 := e1.trans e2
          have hresDecSym : ((result.map ArithExpr.var).map (ArithExpr.denote a2)).decode
              program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
            simpa [Compiler.MutWireValue.map_map, Function.comp_def,
              ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hresDec
          obtain ⟨a3, e3⟩ := Compiler.validateValue_complete htags h3 e2.layout e2.valid
            (e12.bound he) bres (Or.inr ⟨_, hresDecSym⟩)
          have e13 := e12.trans e3
          have e23 := e2.trans e3
          cases isMutable with
          | true =>
              simp only [↓reduceIte] at r4
              obtain ⟨tJoin, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
              obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
              obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
              obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
              obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
              obtain ⟨a4, e4, btJ, htJVal⟩ :=
                Compiler.fresh_complete h4 e3.layout e3.valid (tEnd : F)
              have e14 := e13.trans e4
              have e24 := e23.trans e4
              have e34 := e3.trans e4
              obtain ⟨a5, e5, bSels, hex, hsum1, hHW2, hRW2⟩ :=
                ihArms (by simp at hsz; omega) h5 e4.layout e4.valid
                  (hlb.mono e14.increase) (bs1.mono e24.increase) (e24.bound bt1)
                  (bres.mono e34.increase)
                  (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, btJ])
                  (e14.bound he) ((e14.polynomial he).trans hact)
                  (e24.decoded_value bs1 hdecS) (e34.decoded_value bres hresDecSym)
                  (e14.environment hlb hdecLoc) hsel hbranch hHW1 hRW1
                  hScrutS (hEnvS.mono hTP1) hHeap1S hRam1S hHeapSub hRamSub
                  (fun _ => (e24.polynomial bt1).trans (hts1 rfl))
                  (fun _ hopt => by cases hopt; exact htJVal) (fun _ _ => rfl) htBound
              have e15 := e14.trans e5
              have e6 := Compiler.excludePairs_complete h6 e5.layout e5.valid bSels hex
              have e7 := Compiler.sum_complete h7 e6.layout e6.valid
                (fun s hs => e6.bound (bSels s hs)) ((e15.trans e6).bound he)
                (by rw [((e15.trans e6).polynomial he).trans hact]; exact hsum1)
              exact ⟨a5, (e15.trans e6).trans e7, bres.mono (((e34.trans e5).trans e6).trans e7).increase,
                by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
                  lt_of_lt_of_le btJ ((e5.trans e6).trans e7).increase,
                ((e34.trans e5).trans (e6.trans e7)).decoded_value bres hresDecSym,
                fun _ => (e5.agree tJoin btJ).trans htJVal, hHW2, hRW2⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at r4
              obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r4
              obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
              obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
              obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
              obtain ⟨a5, e5, bSels, hex, hsum1, hHW2, hRW2⟩ :=
                ihArms (by simp at hsz; omega) h5 e3.layout e3.valid
                  (hlb.mono e13.increase) (bs1.mono e23.increase) (e23.bound bt1)
                  (bres.mono e3.increase) (by simp)
                  (e13.bound he) ((e13.polynomial he).trans hact)
                  (e23.decoded_value bs1 hdecS) (e3.decoded_value bres hresDecSym)
                  (e13.environment hlb hdecLoc) hsel hbranch hHW1 hRW1
                  hScrutS (hEnvS.mono hTP1) hHeap1S hRam1S hHeapSub hRamSub
                  (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) htBound
              have e15 := e13.trans e5
              have e6 := Compiler.excludePairs_complete h6 e5.layout e5.valid bSels hex
              have e7 := Compiler.sum_complete h7 e6.layout e6.valid
                (fun s hs => e6.bound (bSels s hs)) ((e15.trans e6).bound he)
                (by rw [((e15.trans e6).polynomial he).trans hact]; exact hsum1)
              exact ⟨a5, (e15.trans e6).trans e7, bres.mono (((e3.trans e5).trans e6).trans e7).increase,
                (((e23.trans e5).trans e6).trans e7).bound bt1,
                ((e3.trans e5).trans (e6.trans e7)).decoded_value bres hresDecSym,
                (fun h => by cases h), hHW2, hRW2⟩

private theorem lowerArgs_complete_step [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {n : Nat}
    (ihExpr : LowerExprCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n)
    (ihArgs : LowerArgsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n) :
    LowerArgsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred (n + 1) := by
  intro function isMutable locals enable curTs args vals nextTs evs before after hsz compiled
    initial hwf hv hlb he ht hact sLocals hdecLoc heap heap' ram ram' tStart tEnd rts rts' sVals
    heval hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound
  cases args with
  | nil =>
      cases heval
      simp only [Compiler.lowerArgs, Compiler.pure_ok, Prod.mk.injEq] at compiled
      rcases compiled with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨initial, .refl hwf hv, by simp, ht, .nil, htStart, hHeapWf, hRamWf⟩
  | cons arg rest =>
      cases heval with
      | cons hhd htl =>
          simp only [Compiler.lowerArgs] at compiled
          obtain ⟨hRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
          obtain ⟨⟨tVals, tTs, tEvs⟩, s2, h2, fin⟩ := Compiler.bind_ok.mp r1
          obtain ⟨hEq, rfl⟩ := Compiler.pure_ok.mp fin
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          have htm := htl.mono
          obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
            exactEvalExpr_preserves_slicesValid hhd.toExact hEnvS hHeapS hRamS
          obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hHW1, hRW1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hwf hv hlb he ht hact hdecLoc
              hhd hHeapWf hRamWf hEnvS hHeapS hRamS
              (htm.2.1.trans hHeapSub) (htm.2.2.trans hRamSub)
              htStart (htm.1.trans htBound)
          obtain ⟨a2, e2, bvs2, bt2, hdec2, hts2, hHW2, hRW2⟩ :=
            ihArgs (by simp at hsz; omega) h2 e1.layout e1.valid
              (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
              (e1.environment hlb hdecLoc) htl hHW1 hRW1 (hEnvS.mono hTP1)
              hHeap1S hRam1S hHeapSub hRamSub hts1 htBound
          refine ⟨a2, e1.trans e2, ?_, bt2, .cons (e2.decoded_value bv1 hdec1) hdec2,
            hts2, hHW2, hRW2⟩
          intro v hv'
          rcases List.mem_cons.mp hv' with rfl | hv'
          · exact bv1.mono e2.increase
          · exact bvs2 v hv'

private theorem lowerArms_complete_step [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop} {n : Nat}
    (ihExpr : LowerExprCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n)
    (ihArms : LowerArmsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n) :
    LowerArmsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred (n + 1) := by
  intro function isMutable locals scrutinee scrutTs result tJoinOpt remaining arms armInfo
    before after hsz compiled initial hwf hv hlb hsb ht hrb hj hremB hrem1 sScrut sVal
    hdecScrut hdecRes sLocals hdecLoc binds body hsel heap heap' ram ram' tStart tEnd rts rts'
    hbranch hHeapWf hRamWf hScrutS hEnvS hHeapS hRamS hHeapSub hRamSub htStart htJoin htJoinMut htBound
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  cases arms with
  | nil => simp [selectArm] at hsel
  | cons arm rest =>
      rcases arm with ⟨pat, armBody⟩
      simp only [Compiler.lowerArms] at compiled
      obtain ⟨⟨test, patBinds⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨selVar, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨bRes, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
      obtain ⟨a1, e1, tb1, lb1⟩ := Compiler.lowerPattern_complete h1 hwf hv hsb
      have hpat := (Compiler.lowerPattern_sound hdecls htags h1 e1.valid.constraints).2 _
        (e1.decoded_value hsb hdecScrut)
      cases hm : pat.bindings sScrut with
      | some sBinds =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          have hmW := (mapDualAddress_pattern_bindings heapAddr ramAddr pat sScrut).1 sBinds hm
          obtain ⟨hdecBinds, ht1⟩ : Compiler.DecodesEnvironment program.enums
              (Compiler.localsEnvironment patBinds a1) (mapDualEnv heapAddr ramAddr sBinds) ∧
              test.denote a1 = 1 := by
            rcases hpat with ⟨vs, hmw', h1', hd'⟩ | ⟨hnone, _⟩
            · rw [hmW] at hmw'; cases hmw'; exact ⟨hd', h1'⟩
            · rw [hmW] at hnone; cases hnone
          obtain ⟨a2, e2, bsel, hsel1⟩ := Compiler.fresh_complete h2 e1.layout e1.valid 1
          have e12 := e1.trans e2
          have bselE : (ArithExpr.var selVar : ArithExpr F).inBounds s2.nextVar = true := by
            simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bsel
          have e3 := Compiler.boolean_complete h3 e2.layout e2.valid bselE (Or.inr hsel1)
          have e13 := e12.trans e3
          have e4 := Compiler.constrain_complete h4 e3.layout e3.valid (by
            simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              lt_of_lt_of_le bsel e3.increase, e13.bound hremB, (e2.trans e3).bound tb1])
            (by change a2 selVar - remaining.denote a2 * test.denote a2 = 0
                rw [hsel1, (e13.polynomial hremB).trans hrem1,
                  ((e2.trans e3).polynomial tb1).trans ht1]; simp)
          have e14 := e13.trans e4
          have e24 := (e2.trans e3).trans e4
          have hdecLoc' : Compiler.DecodesEnvironment program.enums
              (Compiler.localsEnvironment (patBinds ++ locals) a2)
              (mapDualEnv heapAddr ramAddr (sBinds ++ sLocals)) := by
            rw [Compiler.localsEnvironment_append, mapDualEnv_append]
            exact Compiler.forall₂_append (e24.environment lb1 hdecBinds) (e14.environment hlb hdecLoc)
          have hEnvBindsS : EnvSlicesValid ram (sBinds ++ sLocals) :=
            envSlicesValid_append.mpr ⟨ValueSlicesValid.pattern_bindings hScrutS hm, hEnvS⟩
          obtain ⟨a5, e5, bv5, bt5, hdec5, hts5, hHW2, hRW2⟩ :=
            ihExpr (by simp at hsz; omega) h5 e4.layout e4.valid
              (Compiler.localsBounded_append.mpr ⟨lb1.mono e24.increase, hlb.mono e14.increase⟩)
              ((e3.trans e4).bound bselE) (e14.bound ht) hsel1 hdecLoc'
              hbranch hHeapWf hRamWf hEnvBindsS hHeapS hRamS hHeapSub hRamSub
              (fun hmut => (e14.polynomial ht).trans (htStart hmut)) htBound
          have e15 := e14.trans e5
          have e35 := (e3.trans e4).trans e5
          have hsel1_5 : a5 selVar = 1 :=
            (e5.agree selVar (lt_of_lt_of_le bsel (e3.trans e4).increase)).trans hsel1
          have e6 := Compiler.constrainValue_decoded_complete hdecls h6 e5.layout e5.valid
            (e35.bound bselE) (hrb.mono e15.increase) bv5 (e15.decoded_value hrb hdecRes) hdec5
          have e16 := e15.trans e6
          have e36 := e35.trans e6
          have hstep : ∃ s7, Compiler.Extension rom calls ramPred sliceInitPred s6 s7 a5 a5 ∧
              (if pat.irrefutable program.enums = true then
                  pure [(.var selVar, bRes.events)]
               else do
                  let restInfo ← Compiler.lowerArms program function isMutable locals scrutinee
                    scrutTs result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                  pure ((.var selVar, bRes.events) :: restInfo) : Compiler.Build F _) s7 =
                .ok (armInfo, after) := by
            cases hopt : tJoinOpt with
            | none =>
                rw [hopt] at r6
                exact ⟨s6, .refl e6.layout e6.valid, by simpa [hopt] using r6⟩
            | some tJoin =>
                rw [hopt] at r6
                obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                cases isMutable with
                | true =>
                    have e7 := Compiler.guarded_complete h7 e6.layout e6.valid (e36.bound bselE) (by
                      simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e16.bound (hj tJoin hopt), e6.bound bt5])
                      (Or.inr (by
                        change tJoin.denote a5 - bRes.nextTs.denote a5 = 0
                        rw [(e16.polynomial (hj tJoin hopt)).trans (htJoin tJoin hopt),
                          hts5 rfl, sub_self]))
                    exact ⟨s7, e7, by simpa [hopt] using r7⟩
                | false =>
                    exact (Bool.false_ne_true (htJoinMut tJoin hopt)).elim
          obtain ⟨s7, e7, r7⟩ := hstep
          have e17 := e16.trans e7
          have e37 := e36.trans e7
          split at r7
          · obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r7
            exact ⟨a5, e17, by simpa using e37.bound bselE,
              by simp, by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hsel1_5],
              hHW2, hRW2⟩
          · obtain ⟨tailInfo, s8, h8, fin⟩ := Compiler.bind_ok.mp r7
            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
            have hrem'B : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s7.nextVar = true := by
              simp [Scalar.Circuit.ArithExpr.inBounds,
                e17.bound hremB, (e24.trans (e5.trans (e6.trans e7))).bound tb1]
            have hrem'0 : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a5 = 0 := by
              change remaining.denote a5 * (1 - test.denote a5) = 0
              rw [((e24.trans (e5.trans (e6.trans e7))).polynomial tb1).trans ht1, sub_self, mul_zero]
            obtain ⟨a8, e8, bTail, zTail⟩ := Compiler.lowerArms_inactive h8 e7.layout e7.valid
              (hlb.mono e17.increase) (hsb.mono e17.increase) (e17.bound ht)
              (hrb.mono e17.increase) (fun tJ h => e17.bound (hj tJ h)) hrem'B hrem'0
            have hsel1_8 : a8 selVar = 1 :=
              (e8.agree selVar (lt_of_lt_of_le bsel e37.increase)).trans hsel1_5
            refine ⟨a8, e17.trans e8, ?_, ?_, ?_, hHW2, hRW2⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact (e37.trans e8).bound bselE
              · exact bTail s hs
            · simp only [List.map_cons, List.pairwise_cons]
              refine ⟨fun y hy => ?_, ?_⟩
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
                change a8 selVar * s.denote a8 = 0
                rw [zTail s hs, mul_zero]
              · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
                  have h0 : ∀ x ∈ (tailInfo.map Prod.fst).map (ArithExpr.denote a8), x = 0 := by
                    intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact zTail s hs
                  rw [h0 _ (List.getElem_mem hi), zero_mul]
            · simp only [List.map_cons, List.sum_cons, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hsel1_8]
              have htail0 : ((tailInfo.map Prod.fst).map (ArithExpr.denote a8)).sum = 0 :=
                List.sum_eq_zero fun x hx => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact zTail s hs
              rw [htail0, add_zero]
      | none =>
          simp only [selectArm, hm] at hsel
          have hmW := (mapDualAddress_pattern_bindings heapAddr ramAddr pat sScrut).2 hm
          have ht0 : test.denote a1 = 0 := by
            rcases hpat with ⟨_, hsome, _, _⟩ | ⟨_, h0⟩
            · rw [hmW] at hsome; cases hsome
            · exact h0
          obtain ⟨a2, e2, bsel, hsel0⟩ := Compiler.fresh_complete h2 e1.layout e1.valid 0
          have e12 := e1.trans e2
          have bselE : (ArithExpr.var selVar : ArithExpr F).inBounds s2.nextVar = true := by
            simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bsel
          have e3 := Compiler.boolean_complete h3 e2.layout e2.valid bselE (Or.inl hsel0)
          have e13 := e12.trans e3
          have e4 := Compiler.constrain_complete h4 e3.layout e3.valid (by
            simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              lt_of_lt_of_le bsel e3.increase, e13.bound hremB, (e2.trans e3).bound tb1])
            (by change a2 selVar - remaining.denote a2 * test.denote a2 = 0
                rw [hsel0, ((e2.trans e3).polynomial tb1).trans ht0]; simp)
          have e14 := e13.trans e4
          have e24 := (e2.trans e3).trans e4
          obtain ⟨a5, e5, bv5, bt5⟩ := Compiler.lowerExpr_inactive h5 e4.layout e4.valid
            (Compiler.localsBounded_append.mpr ⟨lb1.mono e24.increase, hlb.mono e14.increase⟩)
            ((e3.trans e4).bound bselE) (e14.bound ht) hsel0
          have e15 := e14.trans e5
          have e35 := (e3.trans e4).trans e5
          have hsel0_5 : a5 selVar = 0 :=
            (e5.agree selVar (lt_of_lt_of_le bsel (e3.trans e4).increase)).trans hsel0
          have e6 := Compiler.constrainValue_complete h6 e5.layout e5.valid (e35.bound bselE)
            (hrb.mono e15.increase) bv5 (Or.inl hsel0_5)
          have e16 := e15.trans e6
          have e36 := e35.trans e6
          have hstep : ∃ s7, Compiler.Extension rom calls ramPred sliceInitPred s6 s7 a5 a5 ∧
              (if pat.irrefutable program.enums = true then
                  pure [(.var selVar, bRes.events)]
               else do
                  let restInfo ← Compiler.lowerArms program function isMutable locals scrutinee
                    scrutTs result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                  pure ((.var selVar, bRes.events) :: restInfo) : Compiler.Build F _) s7 =
                .ok (armInfo, after) := by
            cases hopt : tJoinOpt with
            | none =>
                rw [hopt] at r6
                exact ⟨s6, .refl e6.layout e6.valid, by simpa [hopt] using r6⟩
            | some tJoin =>
                rw [hopt] at r6
                obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                have e7 := Compiler.guarded_complete h7 e6.layout e6.valid (e36.bound bselE) (by
                  simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    e16.bound (hj tJoin hopt), e6.bound bt5]) (Or.inl hsel0_5)
                exact ⟨s7, e7, by simpa [hopt] using r7⟩
          obtain ⟨s7, e7, r7⟩ := hstep
          have e17 := e16.trans e7
          have e37 := e36.trans e7
          split at r7
          · rename_i hirref
            have h1' := Compiler.lowerPattern_irrefutable hdecls htags h1 hirref
              e1.valid.constraints (e1.decoded_value hsb hdecScrut)
            exact (zero_ne_one (ht0.symm.trans h1')).elim
          · obtain ⟨tailInfo, s8, h8, fin⟩ := Compiler.bind_ok.mp r7
            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
            have hrem'B : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s7.nextVar = true := by
              simp [Scalar.Circuit.ArithExpr.inBounds,
                e17.bound hremB, (e24.trans (e5.trans (e6.trans e7))).bound tb1]
            have hrem'1 : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a5 = 1 := by
              change remaining.denote a5 * (1 - test.denote a5) = 1
              rw [(e17.polynomial hremB).trans hrem1,
                ((e24.trans (e5.trans (e6.trans e7))).polynomial tb1).trans ht0]
              simp
            obtain ⟨a8, e8, bTail, exTail, sumTail, hHW2, hRW2⟩ :=
              ihArms (by simp at hsz; omega) h8 e7.layout e7.valid
                (hlb.mono e17.increase) (hsb.mono e17.increase) (e17.bound ht)
                (hrb.mono e17.increase) (fun tJ h => e17.bound (hj tJ h)) hrem'B hrem'1
                (e17.decoded_value hsb hdecScrut) (e17.decoded_value hrb hdecRes)
                (e17.environment hlb hdecLoc) hsel hbranch hHeapWf hRamWf
                hScrutS hEnvS hHeapS hRamS hHeapSub hRamSub
                (fun hmut => (e17.polynomial ht).trans (htStart hmut))
                (fun tJ h => (e17.polynomial (hj tJ h)).trans (htJoin tJ h)) htJoinMut htBound
            have hsel0_8 : a8 selVar = 0 :=
              (e8.agree selVar (lt_of_lt_of_le bsel e37.increase)).trans hsel0_5
            refine ⟨a8, e17.trans e8, ?_, ?_, ?_, hHW2, hRW2⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact (e37.trans e8).bound bselE
              · exact bTail s hs
            · simp only [List.map_cons, List.pairwise_cons]
              exact ⟨fun y _ => by
                change a8 selVar * y = 0; rw [hsel0_8, zero_mul], exTail⟩
            · simp only [List.map_cons, List.sum_cons, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hsel0_8, sumTail, zero_add]

private theorem lowerComplete_aux [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred) :
    ∀ n : Nat,
      LowerExprCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n ∧
      LowerArgsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n ∧
      LowerArmsCompleteP program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred n
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ expr _ _ _ hsz; cases expr <;> simp at hsz
      · intro _ _ _ _ _ args _ _ _ _ _ hsz; cases args <;> simp at hsz
      · intro _ _ _ _ _ _ _ _ arms _ _ _ hsz; cases arms <;> simp at hsz
  | n + 1 =>
      let ⟨ihE, ihA, ihM⟩ := lowerComplete_aux hcheck htags hctx n
      ⟨lowerExpr_complete_step hcheck htags hctx ihE ihA ihM,
       lowerArgs_complete_step ihE ihA,
       lowerArms_complete_step hcheck htags ihE ihM⟩

/-- Theorem 6 (`lowerExpr_complete`): Single-row local witness construction for `lowerExpr`.
Given a `TimedEvalExpr` derivation with `tEnd ≤ 2^48` and concrete `(heapAddr, ramAddr)`
witness context, constructs a `Compiler.Extension` satisfying all generated constraints,
ROM lookups, enabled sends, enabled RAM ops, 48-bit `TsRangeCheck`s, 48-bit `Range48Check`s,
enabled `<SLICE_INIT:w>` operations, exact decoded output, and exact final timestamp. -/
theorem lowerExpr_complete [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : Compiler.LocalsBounded before.nextVar locals)
    (he : enable.inBounds before.nextVar = true)
    (ht : curTs.inBounds before.nextVar = true)
    (hact : enable.denote initial = 1)
    {sLocals : MutEnvironment F Nat}
    (hdecLoc : Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals))
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    {sVal : MutSourceValue F}
    (heval : TimedEvalExpr program sLocals expr (heap, ram) tStart rts sVal (heap', ram') tEnd rts')
    (hHeapWf : heap.WellFormed program.enums) (hRamWf : ram.WellFormed program.enums)
    (hEnvS : EnvSlicesValid ram sLocals) (hHeapS : HeapSlicesValid ram heap)
    (hRamS : RamSlicesValid ram ram)
    (hHeapSub : heap' <+: finalHeap) (hRamSub : MutRam.TypePreserving ram' finalRam)
    (htStart : isMutable = true → curTs.denote initial = (tStart : F))
    (htBound : tEnd ≤ 2 ^ 48) :
    ∃ a, Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      Compiler.Bounded after.nextVar res.value ∧
      res.nextTs.inBounds after.nextVar = true ∧
      (res.value.map (ArithExpr.denote a)).decode program.enums =
        some (mapDualAddress heapAddr ramAddr sVal) ∧
      (isMutable = true → res.nextTs.denote a = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums :=
  (lowerComplete_aux hcheck htags hctx (sizeOf expr)).1 le_rfl compiled hwf hv hlb he ht hact
    hdecLoc heval hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound

theorem lowerArgs_complete [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Compiler.Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : Compiler.LocalsBounded before.nextVar locals)
    (he : enable.inBounds before.nextVar = true)
    (ht : curTs.inBounds before.nextVar = true)
    (hact : enable.denote initial = 1)
    {sLocals : MutEnvironment F Nat}
    (hdecLoc : Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals))
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    {sVals : List (MutSourceValue F)}
    (heval : TimedEvalArgs program sLocals args (heap, ram) tStart rts sVals (heap', ram') tEnd rts')
    (hHeapWf : heap.WellFormed program.enums) (hRamWf : ram.WellFormed program.enums)
    (hEnvS : EnvSlicesValid ram sLocals) (hHeapS : HeapSlicesValid ram heap)
    (hRamS : RamSlicesValid ram ram)
    (hHeapSub : heap' <+: finalHeap) (hRamSub : MutRam.TypePreserving ram' finalRam)
    (htStart : isMutable = true → curTs.denote initial = (tStart : F))
    (htBound : tEnd ≤ 2 ^ 48) :
    ∃ a, Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ v ∈ vals, Compiler.Bounded after.nextVar v) ∧
      nextTs.inBounds after.nextVar = true ∧
      Compiler.DecodesValues program.enums (vals.map (MutWireValue.map (ArithExpr.denote a)))
        (sVals.map (mapDualAddress heapAddr ramAddr)) ∧
      (isMutable = true → nextTs.denote a = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums :=
  (lowerComplete_aux hcheck htags hctx (sizeOf args)).2.1 le_rfl compiled hwf hv hlb he ht hact
    hdecLoc heval hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart htBound

theorem lowerArms_complete [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {scrutinee : Compiler.Symbolic F} {scrutTs : ArithExpr F} {result : Compiler.Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : Compiler.LocalsBounded before.nextVar locals)
    (hsb : Compiler.Bounded before.nextVar scrutinee)
    (ht : scrutTs.inBounds before.nextVar = true)
    (hrb : Compiler.Bounded before.nextVar result)
    (hj : ∀ tJ, tJoinOpt = some tJ → tJ.inBounds before.nextVar = true)
    (hremB : remaining.inBounds before.nextVar = true)
    (hrem1 : remaining.denote initial = 1)
    {sScrut sVal : MutSourceValue F}
    (hdecScrut : (scrutinee.map (ArithExpr.denote initial)).decode program.enums =
      some (mapDualAddress heapAddr ramAddr sScrut))
    (hdecRes : (result.map (ArithExpr.denote initial)).decode program.enums =
      some (mapDualAddress heapAddr ramAddr sVal))
    {sLocals : MutEnvironment F Nat}
    (hdecLoc : Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals))
    {binds : MutEnvironment F Nat} {body : MutExpr F}
    (hsel : selectArm sScrut arms = some (binds, body))
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    (hbranch : TimedEvalExpr program (binds ++ sLocals) body (heap, ram) tStart rts
      sVal (heap', ram') tEnd rts')
    (hHeapWf : heap.WellFormed program.enums) (hRamWf : ram.WellFormed program.enums)
    (hScrutS : ValueSlicesValid ram sScrut)
    (hEnvS : EnvSlicesValid ram sLocals) (hHeapS : HeapSlicesValid ram heap)
    (hRamS : RamSlicesValid ram ram)
    (hHeapSub : heap' <+: finalHeap) (hRamSub : MutRam.TypePreserving ram' finalRam)
    (htStart : isMutable = true → scrutTs.denote initial = (tStart : F))
    (htJoin : ∀ tJ, tJoinOpt = some tJ → tJ.denote initial = (tEnd : F))
    (htJoinMut : ∀ tJ, tJoinOpt = some tJ → isMutable = true)
    (htBound : tEnd ≤ 2 ^ 48) :
    ∃ a, Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      (∀ s ∈ armInfo.map Prod.fst, s.inBounds after.nextVar = true) ∧
      ((armInfo.map Prod.fst).map (ArithExpr.denote a)).Pairwise (fun x y => x * y = 0) ∧
      ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums :=
  (lowerComplete_aux hcheck htags hctx (sizeOf arms)).2.2 le_rfl compiled hwf hv hlb hsb ht hrb hj
    hremB hrem1 hdecScrut hdecRes hdecLoc hsel hbranch hHeapWf hRamWf hScrutS hEnvS hHeapS hRamS
    hHeapSub hRamSub htStart htJoin htJoinMut htBound

/-- `ExactEvalExpr` wrapper around `lowerExpr_complete`: instruments timestamps via
`ExactEvalExpr.toTimed` and constructs the single-row witness extension. -/
theorem lowerExpr_complete_of_exact [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after))
    {initial : Var → F} (hwf : before.WellFormed)
    (hv : before.Valid rom calls ramPred sliceInitPred initial)
    (hlb : Compiler.LocalsBounded before.nextVar locals)
    (he : enable.inBounds before.nextVar = true)
    (ht : curTs.inBounds before.nextVar = true)
    (hact : enable.denote initial = 1)
    {sLocals : MutEnvironment F Nat}
    (hdecLoc : Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals))
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart : Nat} {rts : List Nat}
    {sVal : MutSourceValue F}
    (heval : ExactEvalExpr program sLocals expr (heap, ram) sVal (heap', ram'))
    (hrtsLen : rts.length = ram.length) (hrtsLt : ∀ x ∈ rts, x < tStart)
    (hHeapWf : heap.WellFormed program.enums) (hRamWf : ram.WellFormed program.enums)
    (hEnvS : EnvSlicesValid ram sLocals) (hHeapS : HeapSlicesValid ram heap)
    (hRamS : RamSlicesValid ram ram)
    (hHeapSub : heap' <+: finalHeap) (hRamSub : MutRam.TypePreserving ram' finalRam)
    (htStart : isMutable = true → curTs.denote initial = (tStart : F))
    (htBound : ∀ tEnd rts',
      TimedEvalExpr program sLocals expr (heap, ram) tStart rts sVal (heap', ram') tEnd rts' →
      tEnd ≤ 2 ^ 48) :
    ∃ tEnd rts' a,
      TimedEvalExpr program sLocals expr (heap, ram) tStart rts sVal (heap', ram') tEnd rts' ∧
      Compiler.Extension rom calls ramPred sliceInitPred before after initial a ∧
      Compiler.Bounded after.nextVar res.value ∧
      res.nextTs.inBounds after.nextVar = true ∧
      (res.value.map (ArithExpr.denote a)).decode program.enums =
        some (mapDualAddress heapAddr ramAddr sVal) ∧
      (isMutable = true → res.nextTs.denote a = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums := by
  obtain ⟨tEnd, rts', htimed, _, _, _⟩ := ExactEvalExpr.toTimed hcheck heval hrtsLen hrtsLt
  obtain ⟨a, ext, bv, bt, hdec, hts, hHW, hRW⟩ :=
    lowerExpr_complete hcheck htags hctx compiled hwf hv hlb he ht hact hdecLoc
      htimed hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub htStart (htBound tEnd rts' htimed)
  exact ⟨tEnd, rts', a, htimed, ext, bv, bt, hdec, hts, hHW, hRW⟩

private theorem symOfVars_denote [Field F] (w : MutWireValue Var) (a : Var → F) :
    (w.map ArithExpr.var).map (ArithExpr.denote a) = w.map a := by
  simp [Compiler.MutWireValue.map_map, Function.comp_def,
    ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]

private theorem localsEnvironment_zip_vars [Field F] (names : List String)
    (inputs : List (MutWireValue Var)) (a : Var → F) :
    Compiler.localsEnvironment (names.zip (inputs.map (MutWireValue.map ArithExpr.var))) a =
      names.zip (inputs.map (MutWireValue.map a)) := by
  unfold Compiler.localsEnvironment
  induction names generalizing inputs with
  | nil => simp
  | cons n ns ih =>
      cases inputs with
      | nil => simp
      | cons w ws =>
          simp [symOfVars_denote, ih]

private theorem mapDualEnv_zip [NatCast F] [Zero F] (heapAddr ramAddr : Nat → F)
    (names : List String) (sArgs : List (MutSourceValue F)) :
    mapDualEnv heapAddr ramAddr (names.zip sArgs) =
      names.zip (sArgs.map (mapDualAddress heapAddr ramAddr)) := by
  unfold mapDualEnv
  induction names generalizing sArgs with
  | nil => simp
  | cons n ns ih =>
      cases sArgs with
      | nil => simp
      | cons s ss => simp [ih]

private theorem localsBounded_zip_vars [Field F] {bound : Nat} {names : List String}
    {inputs : List (MutWireValue Var)}
    (hb : ∀ v ∈ inputs, Compiler.Bounded (F := F) bound (v.map ArithExpr.var)) :
    Compiler.LocalsBounded (F := F) bound
      (names.zip (inputs.map (MutWireValue.map ArithExpr.var))) := by
  intro p hp
  have hp2 := List.of_mem_zip hp
  obtain ⟨v, hv, hEq⟩ := List.mem_map.mp hp2.2
  rw [← hEq]
  exact hb v hv

private theorem map_vars_congr [Field F] {bound : Nat} {a b : Var → F}
    (hagree : ∀ id < bound, b id = a id) {v : MutWireValue Var}
    (hb : Compiler.Bounded (F := F) bound (v.map ArithExpr.var)) :
    v.map b = v.map a := by
  apply Compiler.MutWireValue.map_congr
  intro id hid
  have hlt := hb (.var id) (by simp [hid])
  simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hlt
  exact hagree id hlt

/-- Chip-level single-row witness construction (`lowerFunction_complete`):
given a `TimedEvalExpr` of `func.body` (starting at `tStart + 1` when `func.isMutable = true`,
or `tStart` when `func.isMutable = false`) with `tEnd ≤ 2^48`, constructs a concrete `Row F`
satisfying `chip.ValidRow rom row`, all enabled sends, all enabled RAM ops, all enabled
`<SLICE_INIT:w>` operations, exact decoded inputs and output, and (for mutable chips)
`(chip.toActiveMutRow row).ValidTiming` with `claim.tIn = tStart` and `claim.tOut = tEnd`. -/
theorem lowerFunction_complete [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {func : MutFunction F} (hmem : func ∈ program.functions)
    {chip : MutChip F} (hlow : Compiler.lowerFunction program func = .ok chip)
    (hwfChip : chip.wellFormed = true)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {sArgs : List (MutSourceValue F)}
    (hArgsTy : sArgs.map MutValue.type = func.params.map Prod.snd)
    (hArgsWf : ∀ a ∈ sArgs, a.wellFormed program.enums = true)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    {sRes : MutSourceValue F}
    (hbody : TimedEvalExpr program ((func.params.map Prod.fst).zip sArgs) func.body
      (heap, ram) (if func.isMutable then tStart + 1 else tStart) rts sRes (heap', ram') tEnd rts')
    (hHeapWf : heap.WellFormed program.enums) (hRamWf : ram.WellFormed program.enums)
    (hArgsS : ∀ a ∈ sArgs, ValueSlicesValid ram a)
    (hHeapS : HeapSlicesValid ram heap) (hRamS : RamSlicesValid ram ram)
    (hHeapSub : heap' <+: finalHeap) (hRamSub : MutRam.TypePreserving ram' finalRam)
    (htBound : tEnd ≤ 2 ^ 48) :
    ∃ row : Row F,
      row.chip = chip.name ∧
      chip.ValidRow rom row ∧
      (∀ s ∈ chip.sends, s.enable.denote row.assignment = 1 → calls (s.message row.assignment)) ∧
      (∀ op ∈ chip.ramOps, op.enable.denote row.assignment = 1 → ramPred (op.eval row.assignment)) ∧
      (∀ op ∈ chip.sliceInits, op.enable.denote row.assignment = 1 → sliceInitPred (op.eval row.assignment)) ∧
      Compiler.DecodesValues program.enums
        (chip.inputs.map (MutWireValue.map row.assignment))
        (sArgs.map (mapDualAddress heapAddr ramAddr)) ∧
      (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums =
        some (mapDualAddress heapAddr ramAddr sRes) ∧
      (func.isMutable = true →
        (chip.toActiveMutRow row).ValidTiming ∧
        (chip.toActiveMutRow row).claim.tIn = (tStart : F) ∧
        (chip.toActiveMutRow row).claim.tOut = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums := by
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  have hfind : program.findFunction? func.name = some func :=
    typecheck_findFunction_of_mem hcheck hmem
  have hsig : program.findSignature? func.name =
      some ⟨func.params, func.result, func.isMutable⟩ := by
    simp [MutProgram.findSignature?, hfind]
  have hprep : prepareCall program func.name sArgs =
      .ok ((func.params.map Prod.fst).zip sArgs, func.body) :=
    prepareCall_of_function hfind hArgsTy.symm hArgsWf
  have hfnWT := evalFn_preserves_wellTyped hcheck hsig hHeapWf hRamWf
    (.intro hprep hbody.toExact.toEvalExpr)
  have hEnvS : EnvSlicesValid ram ((func.params.map Prod.fst).zip sArgs) :=
    fun b hb => hArgsS b.2 (List.of_mem_zip hb).2
  have hMapTys : (sArgs.map (mapDualAddress heapAddr ramAddr)).map MutValue.type =
      func.params.map Prod.snd := by
    simpa [List.map_map, Function.comp_def, mapDualAddress_type] using hArgsTy
  have hMapWf : ∀ v ∈ sArgs.map (mapDualAddress heapAddr ramAddr),
      v.wellFormed program.enums = true := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    simpa [mapDualAddress_wellFormed] using hArgsWf s hs
  cases hmut : func.isMutable with
  | true =>
      simp only [hmut, ↓reduceIte] at hbody
      obtain ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
        h1, h2, h3, h4, h5, h6, h7, rfl⟩ := Compiler.lowerFunction_stages_mut hmut hlow
      obtain ⟨a1, e1, bIns, hdecIns⟩ := Compiler.freshValues_decoded_complete hdecls htags h1
        Compiler.BuildState.WellFormed.empty
        (Compiler.BuildState.Valid.empty rom calls ramPred sliceInitPred (fun _ => 0))
        (sArgs.map (mapDualAddress heapAddr ramAddr)) hMapTys hMapWf
      obtain ⟨a2, e2, bOut, hdecOut⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
        e1.layout e1.valid (mapDualAddress heapAddr ramAddr sRes)
        (by simp [mapDualAddress_type, hfnWT.1])
        (by simp [mapDualAddress_wellFormed, hfnWT.2.1])
      obtain ⟨a3, e3, btIn, htInVal⟩ := Compiler.fresh_complete h3 e2.layout e2.valid (tStart : F)
      have e23 := e2.trans e3
      have hdecIns3 : Compiler.DecodesValues program.enums
          ((inputs.map (MutWireValue.map ArithExpr.var)).map (MutWireValue.map (ArithExpr.denote a3)))
          (sArgs.map (mapDualAddress heapAddr ramAddr)) := by
        have hmap : (inputs.map (MutWireValue.map ArithExpr.var)).map
            (MutWireValue.map (ArithExpr.denote a3)) = inputs.map (MutWireValue.map a1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v hv
          simp only [Function.comp_def, symOfVars_denote]
          exact e23.variables (bIns v hv)
        rwa [hmap]
      obtain ⟨a4, e4⟩ := Compiler.validateValues_complete htags h4 e3.layout e3.valid rfl
        (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact (bIns v hv).mono e23.increase)
        (Or.inr (fun w hw => by
          have h := Compiler.DecodesValues.each hdecIns3
          exact h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      have e34 := e3.trans e4
      have hdecOut4 : ((output.map ArithExpr.var).map (ArithExpr.denote a4)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote, e34.variables bOut]; exact hdecOut
      obtain ⟨a5, e5⟩ := Compiler.validateValue_complete htags h5 e4.layout e4.valid rfl
        (bOut.mono e34.increase) (Or.inr ⟨_, hdecOut4⟩)
      have e25 := e23.trans (e4.trans e5)
      have e35 := e34.trans e5
      have e45 := e4.trans e5
      have hlb5 : Compiler.LocalsBounded s₅.nextVar
          ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) :=
        localsBounded_zip_vars (fun v hv => (bIns v hv).mono e25.increase)
      have hdecLoc5 : Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment
            ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) a5)
          (mapDualEnv heapAddr ramAddr ((func.params.map Prod.fst).zip sArgs)) := by
        rw [localsEnvironment_zip_vars, mapDualEnv_zip]
        have hEqIn : inputs.map (MutWireValue.map a5) = inputs.map (MutWireValue.map a1) :=
          List.map_congr_left fun v hv => e25.variables (bIns v hv)
        rw [hEqIn]
        exact Compiler.DecodesEnvironment.zip hdecIns
      have btIn5 : tInVar < s₅.nextVar := lt_of_lt_of_le btIn e45.increase
      have htsStart5 : (ArithExpr.add (.var tInVar) (.const 1)).denote a5 = ((tStart + 1 : Nat) : F) := by
        change a5 tInVar + 1 = ((tStart + 1 : Nat) : F)
        rw [(e45.agree tInVar btIn).trans htInVal]; push_cast; rfl
      obtain ⟨a6, e6, bLow, btLow, hdecLow, htsLow, hHW', hRW'⟩ :=
        lowerExpr_complete hcheck htags hctx h6 e5.layout e5.valid hlb5 rfl
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, btIn5])
          rfl hdecLoc5 hbody hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub
          (fun _ => htsStart5) htBound
      have e36 := e35.trans e6
      have hdecOut6 : ((output.map ArithExpr.var).map (ArithExpr.denote a6)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote, e36.variables bOut]; exact hdecOut
      have e7 := Compiler.constrainValue_decoded_complete hdecls h7 e6.layout e6.valid rfl
        (bOut.mono e36.increase) bLow hdecOut6 hdecLow
      have e27 := e25.trans (e6.trans e7)
      have e37 := e36.trans e7
      have e47 := e45.trans (e6.trans e7)
      let row : Row F := ⟨func.name, (List.range s₇.nextVar).map a6⟩
      have hagree : ∀ id < s₇.nextVar, row.assignment id = a6 id := fun id hlt => by
        simp [row, Scalar.Circuit.Row.assignment, List.getElem?_map, List.getElem?_range hlt]
      have hvalidRow := e7.valid.of_agree e7.layout hagree
      have hdecInRow : Compiler.DecodesValues program.enums
          (inputs.map (MutWireValue.map row.assignment))
          (sArgs.map (mapDualAddress heapAddr ramAddr)) := by
        have hEq : inputs.map (MutWireValue.map row.assignment) = inputs.map (MutWireValue.map a1) := by
          apply List.map_congr_left
          intro v hv
          exact (map_vars_congr hagree ((bIns v hv).mono e27.increase)).trans (e27.variables (bIns v hv))
        rwa [hEq]
      have hdecOutRow : ((output.map ArithExpr.var).map (ArithExpr.denote row.assignment)).decode
          program.enums = some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote, map_vars_congr hagree (bOut.mono e37.increase), e37.variables bOut]
        exact hdecOut
      have htiming :
          ({ name := func.name, isMutable := true, inputs := inputs,
             output := output.map ArithExpr.var, tIn := some tInVar, tOut := some lowered.nextTs,
             numVars := s₇.nextVar, constraints := s₇.constraints.toList,
             sends := s₇.sends.toList, memory := s₇.memory.toList,
             ramOps := s₇.ramOps.toList, tsChecks := s₇.tsChecks.toList,
             rangeChecks := s₇.rangeChecks.toList, sliceInits := s₇.sliceInits.toList,
             events := lowered.events } : MutChip F).toActiveMutRow row |>.ValidTiming := by
        have hp05 := ((((Compiler.freshValues_pure h1).trans (Compiler.freshValue_pure h2)).trans
          (Compiler.fresh_pure h3)).trans (Compiler.validateValues_pure h4)).trans
          (Compiler.validateValue_pure h5)
        have hp67 := Compiler.constrainValue_pure h7
        have hinv := Compiler.exprTimingInv_pureStep
          (Compiler.exprTimingInv_purePrefix hp05
            (Compiler.lowerExpr_timing h6 (hp67.toMono.satisfies hvalidRow.constraints))) hp67
        simpa [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
          Telescoping.ActiveMutRow.ValidTiming, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote] using hinv.validSteps rfl rfl
      have htInRow : row.assignment tInVar = (tStart : F) :=
        (hagree tInVar (lt_of_lt_of_le btIn e47.increase)).trans ((e47.agree tInVar btIn).trans htInVal)
      have htOutRow : lowered.nextTs.denote row.assignment = (tEnd : F) :=
        (Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree (e7.bound btLow)).trans (htsLow rfl)
      refine ⟨row, rfl, ⟨hwfChip, by simp [row], hvalidRow.constraints, hvalidRow.memory,
        hvalidRow.tsChecks, hvalidRow.rangeChecks⟩, hvalidRow.sends, hvalidRow.ramOps,
        hvalidRow.sliceInits, hdecInRow, hdecOutRow,
        fun _ => ⟨htiming, htInRow, htOutRow⟩, hHW', hRW'⟩
  | false =>
      simp only [hmut, Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨inputs, output, s₁, s₂, s₃, s₄, lowered, s₅, s₆,
        h1, h2, h3, h4, h5, h6, rfl⟩ := Compiler.lowerFunction_stages_pure hmut hlow
      obtain ⟨a1, e1, bIns, hdecIns⟩ := Compiler.freshValues_decoded_complete hdecls htags h1
        Compiler.BuildState.WellFormed.empty
        (Compiler.BuildState.Valid.empty rom calls ramPred sliceInitPred (fun _ => 0))
        (sArgs.map (mapDualAddress heapAddr ramAddr)) hMapTys hMapWf
      obtain ⟨a2, e2, bOut, hdecOut⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
        e1.layout e1.valid (mapDualAddress heapAddr ramAddr sRes)
        (by simp [mapDualAddress_type, hfnWT.1])
        (by simp [mapDualAddress_wellFormed, hfnWT.2.1])
      have hdecIns2 : Compiler.DecodesValues program.enums
          ((inputs.map (MutWireValue.map ArithExpr.var)).map (MutWireValue.map (ArithExpr.denote a2)))
          (sArgs.map (mapDualAddress heapAddr ramAddr)) := by
        have hmap : (inputs.map (MutWireValue.map ArithExpr.var)).map
            (MutWireValue.map (ArithExpr.denote a2)) = inputs.map (MutWireValue.map a1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v hv
          simp only [Function.comp_def, symOfVars_denote]
          exact e2.variables (bIns v hv)
        rwa [hmap]
      obtain ⟨a3, e3⟩ := Compiler.validateValues_complete htags h3 e2.layout e2.valid rfl
        (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact (bIns v hv).mono e2.increase)
        (Or.inr (fun w hw => by
          have h := Compiler.DecodesValues.each hdecIns2
          exact h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      have hdecOut3 : ((output.map ArithExpr.var).map (ArithExpr.denote a3)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote, e3.variables bOut]; exact hdecOut
      obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid rfl
        (bOut.mono e3.increase) (Or.inr ⟨_, hdecOut3⟩)
      have e24 := e2.trans (e3.trans e4)
      have e34 := e3.trans e4
      have hlb4 : Compiler.LocalsBounded s₄.nextVar
          ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) :=
        localsBounded_zip_vars (fun v hv => (bIns v hv).mono e24.increase)
      have hdecLoc4 : Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment
            ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) a4)
          (mapDualEnv heapAddr ramAddr ((func.params.map Prod.fst).zip sArgs)) := by
        rw [localsEnvironment_zip_vars, mapDualEnv_zip]
        have hEqIn : inputs.map (MutWireValue.map a4) = inputs.map (MutWireValue.map a1) :=
          List.map_congr_left fun v hv => e24.variables (bIns v hv)
        rw [hEqIn]
        exact Compiler.DecodesEnvironment.zip hdecIns
      obtain ⟨a5, e5, bLow, btLow, hdecLow, _, hHW', hRW'⟩ :=
        lowerExpr_complete hcheck htags hctx h5 e4.layout e4.valid hlb4 rfl rfl rfl
          hdecLoc4 hbody hHeapWf hRamWf hEnvS hHeapS hRamS hHeapSub hRamSub
          (fun h => by cases h) htBound
      have e35 := e34.trans e5
      have hdecOut5 : ((output.map ArithExpr.var).map (ArithExpr.denote a5)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote, e35.variables bOut]; exact hdecOut
      have e6 := Compiler.constrainValue_decoded_complete hdecls h6 e5.layout e5.valid rfl
        (bOut.mono e35.increase) bLow hdecOut5 hdecLow
      have e26 := e24.trans (e5.trans e6)
      have e36 := e35.trans e6
      let row : Row F := ⟨func.name, (List.range s₆.nextVar).map a5⟩
      have hagree : ∀ id < s₆.nextVar, row.assignment id = a5 id := fun id hlt => by
        simp [row, Scalar.Circuit.Row.assignment, List.getElem?_map, List.getElem?_range hlt]
      have hvalidRow := e6.valid.of_agree e6.layout hagree
      have hdecInRow : Compiler.DecodesValues program.enums
          (inputs.map (MutWireValue.map row.assignment))
          (sArgs.map (mapDualAddress heapAddr ramAddr)) := by
        have hEq : inputs.map (MutWireValue.map row.assignment) = inputs.map (MutWireValue.map a1) := by
          apply List.map_congr_left
          intro v hv
          exact (map_vars_congr hagree ((bIns v hv).mono e26.increase)).trans (e26.variables (bIns v hv))
        rwa [hEq]
      have hdecOutRow : ((output.map ArithExpr.var).map (ArithExpr.denote row.assignment)).decode
          program.enums = some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote, map_vars_congr hagree (bOut.mono e36.increase), e36.variables bOut]
        exact hdecOut
      refine ⟨row, rfl, ⟨hwfChip, by simp [row], hvalidRow.constraints, hvalidRow.memory,
        hvalidRow.tsChecks, hvalidRow.rangeChecks⟩, hvalidRow.sends, hvalidRow.ramOps,
        hvalidRow.sliceInits, hdecInRow, hdecOutRow, (fun h => by cases h), hHW', hRW'⟩

/-- Compiled-system wrapper around `lowerFunction_complete`: automatically discharges
`typecheck`, `tagsValid`, `lowerFunction`, and `chip.wellFormed` from `compile program = .ok system`. -/
theorem compile_chip_complete [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {chip : MutChip F} (hmem : chip ∈ system.chips)
    {func : MutFunction F} (hfn : program.findFunction? chip.name = some func)
    {rom : MutWireROM F} {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F}
    {finalRam : MutRam F} {calls : MutMessage F → Prop} {ramPred : RamOpEval F → Prop}
    {sliceInitPred : SliceInitOpEval F → Prop}
    (hctx : WitnessContext program rom heapAddr ramAddr finalHeap finalRam calls ramPred sliceInitPred)
    {sArgs : List (MutSourceValue F)}
    (hArgsTy : sArgs.map MutValue.type = func.params.map Prod.snd)
    (hArgsWf : ∀ a ∈ sArgs, a.wellFormed program.enums = true)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    {sRes : MutSourceValue F}
    (hbody : TimedEvalExpr program ((func.params.map Prod.fst).zip sArgs) func.body
      (heap, ram) (if func.isMutable then tStart + 1 else tStart) rts sRes (heap', ram') tEnd rts')
    (hHeapWf : heap.WellFormed program.enums) (hRamWf : ram.WellFormed program.enums)
    (hArgsS : ∀ a ∈ sArgs, ValueSlicesValid ram a)
    (hHeapS : HeapSlicesValid ram heap) (hRamS : RamSlicesValid ram ram)
    (hHeapSub : heap' <+: finalHeap) (hRamSub : MutRam.TypePreserving ram' finalRam)
    (htBound : tEnd ≤ 2 ^ 48) :
    ∃ row : Row F,
      row.chip = chip.name ∧
      chip.ValidRow rom row ∧
      (∀ s ∈ chip.sends, s.enable.denote row.assignment = 1 → calls (s.message row.assignment)) ∧
      (∀ op ∈ chip.ramOps, op.enable.denote row.assignment = 1 → ramPred (op.eval row.assignment)) ∧
      (∀ op ∈ chip.sliceInits, op.enable.denote row.assignment = 1 → sliceInitPred (op.eval row.assignment)) ∧
      Compiler.DecodesValues program.enums
        (chip.inputs.map (MutWireValue.map row.assignment))
        (sArgs.map (mapDualAddress heapAddr ramAddr)) ∧
      (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums =
        some (mapDualAddress heapAddr ramAddr sRes) ∧
      (chip.isMutable = true →
        (chip.toActiveMutRow row).ValidTiming ∧
        (chip.toActiveMutRow row).claim.tIn = (tStart : F) ∧
        (chip.toActiveMutRow row).claim.tOut = (tEnd : F)) ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums := by
  obtain ⟨hcheck, htags, _, _, _, _, _⟩ := compile_stages compiled
  obtain ⟨func', hmem', hlow'⟩ := compile_chip_lowered compiled hmem
  have hnameEq : chip.name = func'.name := (Compiler.lowerFunction_interface hlow').1
  have hmutEq : chip.isMutable = func'.isMutable := (Compiler.lowerFunction_interface hlow').2.1
  have hfind' := typecheck_findFunction_of_mem hcheck hmem'
  rw [hnameEq, hfind'] at hfn
  cases hfn
  obtain ⟨row, hrc, hvr, hsends, hram, hsi, hdin, hdout, htim, hHW', hRW'⟩ :=
    lowerFunction_complete hcheck htags hmem' hlow' (compile_wellFormed compiled hmem).1
      hctx hArgsTy hArgsWf hbody hHeapWf hRamWf hArgsS hHeapS hRamS hHeapSub hRamSub htBound
  exact ⟨row, hrc, hvr, hsends, hram, hsi, hdin, hdout, fun hm => htim (hmutEq ▸ hm), hHW', hRW'⟩

end Aiur.Mutable.Circuit
