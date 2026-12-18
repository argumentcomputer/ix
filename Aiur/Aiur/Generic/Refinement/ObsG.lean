import Aiur.Generic.ObserveG
import Aiur.Generic.Refinement.ObsExt

set_option autoImplicit false

/-! # Inversion lemmas for oracle-parameterized observed derivations

The `ObsExprG`, `ObsArgsG`, `ObsExitG`, and `ObsFnG` counterparts of the inversion lemmas in
`Aiur.Generic.Refinement.Obs`, `Aiur.Generic.Refinement.Mirror`, and
`Aiur.Generic.Refinement.ObsExt`. Pattern, arm-selection, and builtin helpers from
`Aiur.Generic.Refinement.ObsExt` do not depend on `ObsExpr` and are reused directly. -/

namespace Aiur.Generic.SourceSemantics

variable {F : Type} [Field F] [DecidableEq F] {world : World F} {α : Type}
  {isOracle : String → Bool} {O : OracleSpec F α} {types : Types}
  {locals : Environment F Nat} {before after : Heap F} {result : SourceValue F}
  {calls : List (Call F)} {log : List α}

/-! ## Inversion at the head of an observed expression -/

theorem ObsExprG.literal_inv {x : F}
    (h : ObsExprG world isOracle O types locals (.literal x) before result after calls log) :
    result = .field x ∧ after = before ∧ calls = [] ∧ log = [] := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem ObsExprG.var_inv {name : String}
    (h : ObsExprG world isOracle O types locals (.var name) before result after calls log) :
    locals.find? (·.1 == name) = some (name, result) ∧ after = before ∧ calls = [] ∧ log = [] := by
  cases h with | var lookup => exact ⟨lookup, rfl, rfl, rfl⟩

theorem ObsExprG.load_inv {e : Expr F}
    (h : ObsExprG world isOracle O types locals (.load e) before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      loadValue after input = .ok result := by
  cases h with | load pointer loaded => exact ⟨_, pointer, loaded⟩

theorem ObsExprG.store_inv {e : Expr F}
    (h : ObsExprG world isOracle O types locals (.store e) before result after calls log) :
    ∃ input middle, ObsExprG world isOracle O types locals e before input middle calls log ∧
      result = .ptr input.type middle.length ∧ after = middle ++ [input] := by
  cases h with | store value => exact ⟨_, _, value, rfl, rfl⟩

theorem ObsExprG.construct_inv {name : String} {args : Option (List Ty)} {ctor : String}
    {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.construct name args ctor es)
      before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      result = .construct (instanceName types name args) ctor values := by
  cases h with | construct items => exact ⟨_, items, rfl⟩

theorem ObsExprG.tuple_inv {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.tuple es) before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      result = .tuple values := by
  cases h with | tuple items => exact ⟨_, items, rfl⟩

theorem ObsExprG.letValue_inv {pat : Pattern F} {e rest : Expr F}
    (h : ObsExprG world isOracle O types locals (.letValue pat e rest)
      before result after calls log) :
    ∃ input middle bindings calls₁ calls₂ log₁ log₂,
      ObsExprG world isOracle O types locals e before input middle calls₁ log₁ ∧
      world.matchPattern types middle pat input = .ok (some bindings) ∧
      ObsExprG world isOracle O types (bindings ++ locals) rest middle result after calls₂ log₂ ∧
      calls = calls₁ ++ calls₂ ∧
      log = log₁ ++ log₂ := by
  cases h with
  | letValue value matched body =>
      exact ⟨_, _, _, _, _, _, _, value, matched, body, rfl, rfl⟩

theorem ObsExprG.matchValue_inv {e : Expr F} {arms : List (Pattern F × Expr F)}
    (h : ObsExprG world isOracle O types locals (.matchValue e arms)
      before result after calls log) :
    ∃ input middle bindings body calls₁ calls₂ log₁ log₂,
      ObsExprG world isOracle O types locals e before input middle calls₁ log₁ ∧
      selectArm world types middle input arms = .ok (some (bindings, body)) ∧
      ObsExprG world isOracle O types (bindings ++ locals) body middle result after calls₂ log₂ ∧
      calls = calls₁ ++ calls₂ ∧
      log = log₁ ++ log₂ := by
  cases h with
  | matchValue value selected branch =>
      exact ⟨_, _, _, _, _, _, _, _, value, selected, branch, rfl, rfl⟩

theorem ObsExprG.binary_inv {op : BinOp} {lhs rhs : Expr F}
    (h : ObsExprG world isOracle O types locals (.binary op lhs rhs)
      before result after calls log) :
    ∃ x y middle calls₁ calls₂ log₁ log₂,
      ObsExprG world isOracle O types locals lhs before x middle calls₁ log₁ ∧
      ObsExprG world isOracle O types locals rhs middle y after calls₂ log₂ ∧
      evalBinOp op x y = .ok result ∧
      calls = calls₁ ++ calls₂ ∧
      log = log₁ ++ log₂ := by
  cases h with
  | binary left right operation =>
      exact ⟨_, _, _, _, _, _, _, left, right, operation, rfl, rfl⟩

theorem ObsExprG.builtin_inv {op : Builtin} {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.builtin op es)
      before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      Builtin.rec (motive := fun _ => Prop)
        (fun t => (Builtin.ascribe t).apply values = .ok result)
        (fun l => (Builtin.debug l).apply values = .ok result)
        (fun a => (Builtin.assertEq a).apply values = .ok result)
        (Builtin.ptrEqEval after values result)
        op := by
  cases h with | builtin items applied => exact ⟨_, items, applied⟩

theorem ObsArgsG.nil_inv {values : List (SourceValue F)}
    (h : ObsArgsG world isOracle O types locals [] before values after calls log) :
    values = [] ∧ after = before ∧ calls = [] ∧ log = [] := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem ObsArgsG.cons_inv {e : Expr F} {es : List (Expr F)} {values : List (SourceValue F)}
    (h : ObsArgsG world isOracle O types locals (e :: es) before values after calls log) :
    ∃ v vs middle calls₁ calls₂ log₁ log₂, values = v :: vs ∧
      ObsExprG world isOracle O types locals e before v middle calls₁ log₁ ∧
      ObsArgsG world isOracle O types locals es middle vs after calls₂ log₂ ∧
      calls = calls₁ ++ calls₂ ∧
      log = log₁ ++ log₂ := by
  cases h with | cons head tail => exact ⟨_, _, _, _, _, _, _, rfl, head, tail, rfl, rfl⟩

theorem ObsExprG.global_literal_inv {name : String} {t : Ty} {x : F}
    (hc : world.constant name (t.subst types) = .ok (.literal x))
    (h : ObsExprG world isOracle O types locals (.global name (some t))
      before result after calls log) :
    result = .field x ∧ after = before ∧ calls = [] ∧ log = [] := by
  cases h with
  | global lookup interpreted value =>
      rw [hc] at lookup
      cases lookup
      simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at interpreted
      subst interpreted
      exact value.literal_inv

theorem ObsExprG.array_inv {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.array es) before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      result = .tuple values := by
  cases h with | array items => exact ⟨_, items, rfl⟩

theorem ObsExprG.repeat_inv {e : Expr F} {n : Nat}
    (h : ObsExprG world isOracle O types locals (.repeat e n) before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      result = .tuple (List.replicate n input) := by
  cases h with | «repeat» value => exact ⟨_, value, rfl⟩

theorem ObsExprG.index_inv {e : Expr F} {i : Nat}
    (h : ObsExprG world isOracle O types locals (.index e i) before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      projectValue input i = .ok result := by
  cases h with | index value projected => exact ⟨_, value, projected⟩

theorem ObsExprG.project_inv {e : Expr F} {i : Nat}
    (h : ObsExprG world isOracle O types locals (.project e i) before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      projectValue input i = .ok result := by
  cases h with | project value projected => exact ⟨_, value, projected⟩

theorem ObsExprG.slice_inv {e : Expr F} {a : Nat} {b : Option Nat}
    (h : ObsExprG world isOracle O types locals (.slice e a b) before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      sliceValue input a b = .ok result := by
  cases h with | slice value sliced => exact ⟨_, value, sliced⟩

theorem ObsExprG.record_inv {head : RecordHead} {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.record head es)
      before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      result = .construct (constructorName types head.type) structConstructor
        (head.order values (.tuple [])) := by
  cases h with | record items => exact ⟨_, items, rfl⟩

theorem ObsExprG.member_inv {e : Expr F} {field : FieldRef}
    (h : ObsExprG world isOracle O types locals (.member e field)
      before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      memberValue types field input = .ok result := by
  cases h with | member value projected => exact ⟨_, value, projected⟩

theorem ObsExprG.neg_inv {e : Expr F}
    (h : ObsExprG world isOracle O types locals (.neg e) before result after calls log) :
    ∃ input, ObsExprG world isOracle O types locals e before input after calls log ∧
      evalNeg input = .ok result := by
  cases h with | neg value operation => exact ⟨_, value, operation⟩

theorem ObsExprG.constructAs_inv {ps : List String} {t : Ty} {ctor : String} {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.constructAs ps t ctor es)
      before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      result = .construct (constructorName types t) ctor values := by
  cases h with | constructAs items => exact ⟨_, items, rfl⟩

theorem ObsExprG.update_inv {paths : List UpdatePath} {es : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.update paths es)
      before result after calls log) :
    ∃ values, ObsArgsG world isOracle O types locals es before values after calls log ∧
      Update.value types paths values = .ok result := by
  cases h with | update items updated => exact ⟨_, items, updated⟩

theorem ObsExprG.hint_inv {t : Ty} {key : Expr F} {channel : String}
    (h : ObsExprG world isOracle O types locals (.hint t key channel)
      before result after calls log) :
    ∃ input value, ObsExprG world isOracle O types locals key before input after calls log ∧
      world.typed (t.subst types).toCore value = true ∧ result = value.toValue := by
  cases h with | hint key typed => exact ⟨_, _, key, typed, rfl⟩

theorem ObsExprG.call_inv {name : String} {typeArgs : Option (List Ty)} {args : List (Expr F)}
    (h : ObsExprG world isOracle O types locals (.call name typeArgs args)
      before result after calls log) :
    ∃ values middle calls₁ calls₂ log₁ log₂,
      ObsArgsG world isOracle O types locals args before values middle calls₁ log₁ ∧
      ObsFnG world isOracle O (instanceName types name typeArgs)
        values middle result after calls₂ log₂ ∧
      calls = calls₁ ++ ⟨instanceName types name typeArgs, values, middle⟩ :: calls₂ ∧
      log = log₁ ++ log₂ := by
  cases h with
  | call arguments callee => exact ⟨_, _, _, _, _, _, arguments, callee, rfl, rfl⟩

/-! ## Control-free exits and function entry -/

theorem ObsExitG.hasControl {target : ExitTarget} {expr : Expr F}
    (ev : ObsExitG world isOracle O types locals expr before target result after calls log) :
    ControlLower.hasControl expr = false → False := by
  induction ev using ObsExitG.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ es _ _ _ _ _ _ _ =>
      (∀ e ∈ es, ControlLower.hasControl e = false) → False) with
  | exit | exitPayload | fromBlock => simp [ControlLower.hasControl]
  | fromGlobal _ interpreted _ ih =>
      intro _
      exact ih (Consts.toExpr_closed _ interpreted).noControl
  | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih | fromTuple _ ih | fromArray _ ih
    | fromConstruct _ ih | fromConstructAs _ ih | fromCall _ ih =>
      intro h
      apply ih
      simpa [ControlLower.hasControl, List.any_eq_false] using h
  | fromMember _ ih | fromRepeat _ ih | fromIndex _ ih | fromSlice _ ih | fromProject _ ih
    | fromStore _ ih | fromLoad _ ih | fromHint _ ih | fromNeg _ ih =>
      simpa only [ControlLower.hasControl] using ih
  | fromLetValue _ ih | binaryLeft _ ih | fromMatchValue _ ih =>
      intro h
      simp only [ControlLower.hasControl, Bool.or_eq_false_iff] at h
      exact ih h.1
  | letBody _ _ _ _ ih | binaryRight _ _ _ ih =>
      intro h
      simp only [ControlLower.hasControl, Bool.or_eq_false_iff] at h
      exact ih h.2
  | matchBody _ selected _ _ ih =>
      intro h
      obtain ⟨pat, member⟩ := selected_member selected
      simp only [ControlLower.hasControl, Bool.or_eq_false_iff,
        List.any_map, List.any_eq_false, Function.comp_def, id_eq] at h
      exact ih (by simpa using h.2 _ member)
  | head _ ih => rename_i h; exact ih (h _ (by simp))
  | tail _ _ _ ih => rename_i h; exact ih (fun e he => h e (by simp [he]))
  | _ => trivial

theorem ObsFnG.function_inv {s : Source F} {name : String} {fn : SourceFunction F}
    (hfn : s.program.sourceFunction? name = some fn)
    (free : ControlLower.hasControl fn.body = false)
    (hno : isOracle name = false)
    {args : List (SourceValue F)}
    (h : ObsFnG s.world isOracle O name args before result after calls log) :
    ObsExprG s.world isOracle O fn.types ((fn.params.map Prod.fst).zip args) fn.body
      before result after calls log := by
  cases h with
  | intro _ prepared body =>
      obtain ⟨rfl, rfl, rfl⟩ := Source.world_prepare_of_sourceFunction hfn prepared
      exact body
  | returned _ prepared body =>
      obtain ⟨-, -, rfl⟩ := Source.world_prepare_of_sourceFunction hfn prepared
      exact (body.hasControl free).elim
  | oracle ho _ => rw [hno] at ho; cases ho

/-! ## Constants of compound values -/

omit [Field F] [DecidableEq F] in
private theorem mapM_toExpr_consG {p : Pattern F} {ps : List (Pattern F)} {es : List (Expr F)}
    (h : (p :: ps).mapM Consts.toExpr = .ok es) :
    ∃ e es', Consts.toExpr p = .ok e ∧ ps.mapM Consts.toExpr = .ok es' ∧ es = e :: es' := by
  simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
  cases h1 : Consts.toExpr p with
  | error _ => rw [h1] at h; cases h
  | ok e =>
      rw [h1] at h
      cases h2 : ps.mapM Consts.toExpr with
      | error _ => rw [h2] at h; cases h
      | ok es' =>
          rw [h2] at h
          cases h
          exact ⟨e, es', rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem mapM_constValue_consG {g : Pattern F → Option (SourceValue F)} {p : Pattern F}
    {ps : List (Pattern F)} {us : List (SourceValue F)} (h : (p :: ps).mapM g = some us) :
    ∃ u us', g p = some u ∧ ps.mapM g = some us' ∧ us = u :: us' := by
  simp only [List.mapM_cons] at h
  cases h1 : g p with
  | none => simp [h1] at h
  | some u =>
      cases h2 : ps.mapM g with
      | none => simp [h1, h2] at h
      | some us' =>
          simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          exact ⟨u, us', rfl, rfl, h.symm⟩

/-- **A constant pattern's expression evaluates to its value** under `ObsExprG`, leaving the heap
unchanged with no calls and an empty log. -/
theorem constValue_soundG (world : World F) :
    ∀ (fuel : Nat) (p : Pattern F) (u : SourceValue F), constValue world fuel p = some u →
    ∀ (e : Expr F), Consts.toExpr p = .ok e →
    ∀ {locals : Environment F Nat} {before after : Heap F} {result : SourceValue F}
      {calls : List (Call F)} {log : List α},
      ObsExprG world isOracle O [] locals e before result after calls log →
    result = u ∧ after = before ∧ calls = [] ∧ log = [] := by
  intro fuel
  induction fuel with
  | zero =>
      intro p u hp e he locals before after result calls log h
      cases p <;> simp only [constValue, reduceCtorEq] at hp
      cases hp
      simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
      subst he
      exact h.literal_inv
  | succ fuel ih =>
      have args : ∀ (ps : List (Pattern F)) (us : List (SourceValue F)),
          ps.mapM (constValue world fuel) = some us →
          ∀ (es : List (Expr F)), ps.mapM Consts.toExpr = .ok es →
          ∀ {locals : Environment F Nat} {before after : Heap F}
            {values : List (SourceValue F)} {calls : List (Call F)} {log : List α},
            ObsArgsG world isOracle O [] locals es before values after calls log →
          values = us ∧ after = before ∧ calls = [] ∧ log = [] := by
        intro ps
        induction ps with
        | nil =>
            intro us hu es he locals before after values calls log h
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hu
            simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at he
            subst hu he
            exact h.nil_inv
        | cons p ps ihl =>
            intro us hu es he locals before after values calls log h
            obtain ⟨u, us', hu1, hu2, rfl⟩ := mapM_constValue_consG hu
            obtain ⟨e, es', he1, he2, rfl⟩ := mapM_toExpr_consG he
            obtain ⟨v, vs, middle, c1, c2, l1, l2, rfl, hv, hvs, rfl, rfl⟩ := h.cons_inv
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ih p u hu1 e he1 hv
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ihl us' hu2 es' he2 hvs
            exact ⟨rfl, rfl, rfl, rfl⟩
      intro p u hp e he locals before after result calls log h
      cases p with
      | literal x =>
          simp only [constValue, Option.some.injEq] at hp
          subst hp
          simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
          subst he
          exact h.literal_inv
      | tuple ps =>
          simp only [constValue, Option.map_eq_some_iff] at hp
          obtain ⟨us, hus, rfl⟩ := hp
          rw [Consts.toExpr] at he
          cases hes : ps.mapM Consts.toExpr with
          | error _ => simp [hes, bind, Except.bind] at he
          | ok es =>
              simp only [hes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
              subst he
              obtain ⟨values, items, rfl⟩ := h.tuple_inv
              obtain ⟨rfl, rfl, rfl, rfl⟩ := args ps us hus es hes items
              exact ⟨rfl, rfl, rfl, rfl⟩
      | array ps =>
          simp only [constValue, Option.map_eq_some_iff] at hp
          obtain ⟨us, hus, rfl⟩ := hp
          rw [Consts.toExpr] at he
          cases hes : ps.mapM Consts.toExpr with
          | error _ => simp [hes, bind, Except.bind] at he
          | ok es =>
              simp only [hes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
              subst he
              obtain ⟨values, items, rfl⟩ := h.array_inv
              obtain ⟨rfl, rfl, rfl, rfl⟩ := args ps us hus es hes items
              exact ⟨rfl, rfl, rfl, rfl⟩
      | «repeat» q n =>
          simp only [constValue, Option.map_eq_some_iff] at hp
          obtain ⟨w, hw, rfl⟩ := hp
          rw [Consts.toExpr] at he
          cases hq : Consts.toExpr q with
          | error _ => simp [hq, bind, Except.bind] at he
          | ok eq =>
              simp only [hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
              subst he
              obtain ⟨input, hin, rfl⟩ := h.repeat_inv
              obtain ⟨rfl, rfl, rfl, rfl⟩ := ih q w hw eq hq hin
              exact ⟨rfl, rfl, rfl, rfl⟩
      | global name ann =>
          cases ann with
          | none => simp [constValue] at hp
          | some t =>
              simp only [constValue] at hp
              split at hp
              · rename_i q hc
                simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
                subst he
                cases h with
                | global lookup interpreted value =>
                    rw [hc] at lookup
                    cases lookup
                    exact ih q u hp _ interpreted value
              · cases hp
      | _ => simp [constValue] at hp

/-- **A constant of a compound value**, read by a monomorphic body under `ObsExprG`: its value,
unchanged heap, no calls, and an empty log. -/
theorem ObsExprG.global_value_inv {name : String} {t : Ty} {fuel : Nat} {u : SourceValue F}
    (hc : constValue world fuel (.global name (some t)) = some u)
    (h : ObsExprG world isOracle O [] locals (.global name (some t))
      before result after calls log) :
    result = u ∧ after = before ∧ calls = [] ∧ log = [] :=
  constValue_soundG world fuel _ u hc _ (by simp [Consts.toExpr, pure, Except.pure]) h

end Aiur.Generic.SourceSemantics
