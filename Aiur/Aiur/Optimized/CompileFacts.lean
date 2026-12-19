import Aiur.Optimized.ReferenceState

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]

theorem fresh_extends {role : Role} {id : Witness} {before after : State F}
    (compiled : fresh role before = .ok (id, after)) : before.Extends after := by
  obtain ⟨_, rfl⟩ := fresh_eq compiled
  exact ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem freshList_preserves {α : Type} {items : List α} {role : Role}
    {ids : List Witness} {before after : State F}
    (compiled : (items.mapM (fun _ => fresh role)) before = .ok (ids, after)) :
    after.scopes = before.scopes ∧ after.equations = before.equations ∧
      after.calls = before.calls ∧ after.cells = before.cells := by
  induction items generalizing before ids with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [List.mapM_nil] using compiled)
      exact ⟨rfl, rfl, rfl, rfl⟩
  | cons item items ih =>
      simp only [List.mapM_cons] at compiled
      obtain ⟨id, middle, headRun, tailBind⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp tailBind
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨_, stateEq⟩ := fresh_eq headRun
      subst middle
      simpa only using ih tailRun

theorem freshValue_preserves {decls : Declarations} {role : Role} {type : Ty}
    {value : WireValue Witness} {before after : State F}
    (compiled : freshValue decls role type before = .ok (value, after)) :
    after.scopes = before.scopes ∧ after.equations = before.equations ∧
      after.calls = before.calls ∧ after.cells = before.cells := by
  simp only [freshValue] at compiled
  obtain ⟨layout, middle, expanded, tailBind⟩ := bind_ok.mp compiled
  obtain ⟨_, stateEq⟩ := getLayout_eq expanded
  subst middle
  obtain ⟨words, last, wordsRun, finished⟩ := bind_ok.mp tailBind
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  exact freshList_preserves wordsRun

theorem freshValue_extends {decls : Declarations} {role : Role} {type : Ty}
    {value : WireValue Witness} {before after : State F}
    (compiled : freshValue decls role type before = .ok (value, after)) :
    before.Extends after := by
  obtain ⟨scopes, equations, calls, cells⟩ := freshValue_preserves compiled
  exact ⟨by simpa only [scopes] using (State.Extends.refl before).scopes,
    by simp [equations], by simp [calls], by simp [cells]⟩

theorem freshValue_type {decls : Declarations} {role : Role} {type : Ty}
    {value : WireValue Witness} {before after : State F}
    (compiled : freshValue decls role type before = .ok (value, after)) : value.type = type :=
  (Circuit.Compiler.freshValue_spec (freshValue_reference compiled)).2.2.1

theorem freshValues_preserves {decls : Declarations} {role : Role} {types : List Ty}
    {values : List (WireValue Witness)} {before after : State F}
    (compiled : (types.mapM (freshValue decls role)) before = .ok (values, after)) :
    after.scopes = before.scopes ∧ after.equations = before.equations ∧
      after.calls = before.calls ∧ after.cells = before.cells := by
  induction types generalizing before values with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [List.mapM_nil] using compiled)
      exact ⟨rfl, rfl, rfl, rfl⟩
  | cons type types ih =>
      simp only [List.mapM_cons] at compiled
      obtain ⟨value, middle, headRun, restBind⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp restBind
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨hs, he, hc, hm⟩ := freshValue_preserves headRun
      obtain ⟨ts, te, tc, tm⟩ := ih tailRun
      exact ⟨ts.trans hs, te.trans he, tc.trans hc, tm.trans hm⟩

theorem destination_spec {decls : Declarations} {scope : ScopeId} {type : Ty}
    {target : Option (WireValue Witness)} {value : WireValue Witness} {before after : State F}
    (compiled : destination decls scope type target before = .ok (value, after)) :
    before.Extends after ∧ after.scopes = before.scopes ∧ value.type = type := by
  cases target with
  | none =>
      exact ⟨freshValue_extends compiled, (freshValue_preserves compiled).1, freshValue_type compiled⟩
  | some target =>
      simp only [destination] at compiled
      split at compiled
      · simp [StateT.bind, bind, Except.bind] at compiled
      · rename_i same
        obtain ⟨⟨⟩, middle, emptyRun, finished⟩ := bind_ok.mp compiled
        obtain ⟨_, stateEq⟩ := pure_ok.mp emptyRun
        subst middle
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        exact ⟨.refl _, rfl, Classical.not_not.mp same⟩

theorem lower_target {program : Program F} {function : String} {locals : Locals F}
    {scope : ScopeId} {expr : Expr F} {target : WireValue Witness} {output : Symbolic F}
    {before after : State F}
    (compiled : lower program function locals scope expr (some target) before = .ok (output, after)) :
    output = target.map Polynomial.var := by
  unfold lower at compiled
  obtain ⟨value, middle, _, restBind⟩ := bind_ok.mp compiled
  obtain ⟨_, last, _, finished⟩ := bind_ok.mp restBind
  exact (pure_ok.mp finished).1.symm

theorem destination_extends {decls : Declarations} {scope : ScopeId} {type : Ty}
    {target : Option (WireValue Witness)} {value : WireValue Witness} {before after : State F}
    (compiled : destination decls scope type target before = .ok (value, after)) :
    before.Extends after := (destination_spec compiled).1

theorem destination_valid {decls : Declarations} {scope : ScopeId} {type : Ty}
    {target : Option (WireValue Witness)} {value : WireValue Witness} {before after : State F}
    (compiled : destination decls scope type target before = .ok (value, after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F}
    (valid : after.Valid rom calls assignment) : before.Valid rom calls assignment :=
  valid.of_extends (destination_extends compiled)

theorem asField_eq {value : Symbolic F} {polynomial : Polynomial F} {before after : State F}
    (compiled : asField value before = .ok (polynomial, after)) :
    value = .field polynomial ∧ before = after := by
  cases value with
  | mk type words =>
      cases type <;> cases words <;> simp [asField] at compiled
      rename_i word rest
      cases rest <;> simp [asField] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact ⟨rfl, rfl⟩

private theorem except_bind_ok {first : Except ε α} {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [bind, Except.bind]

theorem function_stages {program : Program F} {config : Config} {fn : Function F} {chip : ScopedChip F}
    {validateInputs : Bool} (compiled : function program config fn validateInputs = .ok chip) :
    ∃ (inputs : List (WireValue Witness)) (output : WireValue Witness)
      (s₁ s₂ s₃ : State F) (body : Symbolic F) (s₄ : State F),
      ((fn.params.map Prod.snd).mapM (freshValue program.enums .input))
        ({config, scopes := #[⟨.const 1, []⟩]} : State F) = .ok (inputs, s₁) ∧
      freshValue program.enums .output fn.result s₁ = .ok (output, s₂) ∧
      validateParameters program.enums validateInputs inputs s₂ = .ok ((), s₃) ∧
      lower program fn.name ((fn.params.map Prod.fst).zip (inputs.map (WireValue.map Polynomial.var)))
        0 (SimplifyExpr.simplify program.enums fn.body) (some output) s₃ = .ok (body, s₄) ∧
      chip = ⟨fn.name, inputs, output, s₄.roles, s₄.aliases, s₄.scopes,
        s₄.equations, s₄.calls, s₄.cells, s₄.choices⟩ := by
  unfold function at compiled
  obtain ⟨⟨⟨inputs, output⟩, state⟩, run, finished⟩ := except_bind_ok.mp compiled
  simp only [pure, Except.pure, Except.ok.injEq] at finished
  subst chip
  obtain ⟨inputs, s₁, inputsRun, rest₁⟩ := bind_ok.mp run
  obtain ⟨output, s₂, outputRun, rest₂⟩ := bind_ok.mp rest₁
  obtain ⟨⟨⟩, s₃, inputsValid, rest₃⟩ := bind_ok.mp rest₂
  obtain ⟨body, s₄, bodyRun, rest₄⟩ := bind_ok.mp rest₃
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := pure_ok.mp rest₄
  exact ⟨inputs, output, s₁, s₂, s₃, body, s₄,
    inputsRun, outputRun, inputsValid, bodyRun, rfl⟩

theorem freshValues_types {decls : Declarations} {role : Role} {types : List Ty}
    {values : List (WireValue Witness)} {before after : State F}
    (compiled : (types.mapM (freshValue decls role)) before = .ok (values, after)) :
    values.map WireValue.type = types := by
  induction types generalizing before values with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [List.mapM_nil] using compiled)
      rfl
  | cons type types ih =>
      simp only [List.mapM_cons] at compiled
      obtain ⟨value, middle, headRun, restBind⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp restBind
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      simp only [List.map_cons, freshValue_type headRun, ih tailRun]

theorem function_interface {program : Program F} {config : Config} {fn : Function F} {chip : ScopedChip F}
    {validateInputs : Bool} (compiled : function program config fn validateInputs = .ok chip) :
    chip.name = fn.name ∧ chip.inputs.map WireValue.type = fn.params.map Prod.snd ∧ chip.output.type = fn.result := by
  obtain ⟨_, _, _, _, _, _, _, inputsRun, outputRun, _, _, rfl⟩ := function_stages compiled
  exact ⟨rfl, freshValues_types inputsRun, freshValue_type outputRun⟩

private theorem option_mapM_mem_left {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Option.pure_def] at h
      cases ha : f a with
      | none => simp [ha] at h
      | some b =>
          simp only [ha] at h
          cases hrest : rest.mapM f with
          | none => simp [hrest] at h
          | some bs =>
              simp only [hrest, Option.some.injEq] at h
              subst h
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact ⟨b, List.mem_cons_self, ha⟩
              · obtain ⟨y, hy, hfx⟩ := ih hrest hmem
                exact ⟨y, List.mem_cons_of_mem _ hy, hfx⟩

private theorem option_mapM_mem_right {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at h
      subst h; cases hy
  | cons a rest ih =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Option.pure_def] at h
      cases ha : f a with
      | none => simp [ha] at h
      | some b =>
          simp only [ha] at h
          cases hrest : rest.mapM f with
          | none => simp [hrest] at h
          | some bs =>
              simp only [hrest, Option.some.injEq] at h
              subst h
              rcases List.mem_cons.mp hy with rfl | hmem
              · exact ⟨a, List.mem_cons_self, ha⟩
              · obtain ⟨x, hx, hfx⟩ := ih hrest hmem
                exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem matchEnumTagDiff_spec {tag : Polynomial F} {M : Nat} {earlier : List (Polynomial F)} {c : Nat}
    (h : matchEnumTagDiff tag M earlier = some c) :
    c < M ∧ earlier = [.sub tag (.const (c : F))] := by
  cases earlier with
  | nil => simp [matchEnumTagDiff] at h
  | cons p rest =>
      cases rest with
      | cons => simp [matchEnumTagDiff] at h
      | nil =>
          cases p with
          | const _ | var _ | add _ _ | mul _ _ => simp [matchEnumTagDiff] at h
          | sub t rhs =>
              cases rhs with
              | var _ | add _ _ | sub _ _ | mul _ _ => simp [matchEnumTagDiff] at h
              | const v =>
                  simp only [matchEnumTagDiff] at h
                  split at h
                  · rename_i ht
                    have htEq : t = tag := (Polynomial.beq_eq t tag).mp ht
                    have hmem := List.mem_of_find?_eq_some h
                    have hpred := List.find?_some h
                    have hcLt : c < M := List.mem_range.mp hmem
                    have hvEq : (c : F) = v := beq_iff_eq.mp hpred
                    exact ⟨hcLt, by rw [htEq, ← hvEq]⟩
                  · cases h

theorem prodDiffs_denote_eq_zero (tag : Polynomial F) (ks : List Nat) (a : Witness → F) :
    (prodDiffs tag ks).denote a = 0 ↔ ∃ k ∈ ks, tag.denote a = (k : F) := by
  induction ks with
  | nil =>
      simp [prodDiffs, Scalar.Circuit.ArithExpr.denote]
  | cons c rest ih =>
      cases rest with
      | nil =>
          simp [prodDiffs, Scalar.Circuit.ArithExpr.denote, sub_eq_zero]
      | cons c2 rest2 =>
          change (tag.denote a - (c : F)) * (prodDiffs tag (c2 :: rest2)).denote a = 0 ↔ _
          rw [mul_eq_zero, sub_eq_zero, ih]
          simp

theorem prodDiffs_inBounds {tag : Polynomial F} {bound : Nat} (htag : tag.inBounds bound = true)
    (ks : List Nat) : (prodDiffs tag ks).inBounds bound = true := by
  induction ks with
  | nil => rfl
  | cons c rest ih =>
      cases rest with
      | nil =>
          simp [prodDiffs, Circuit.ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, htag]
      | cons c2 rest2 =>
          simp [prodDiffs, Circuit.ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, htag, ih]

private theorem decodeConstructor_tag {ctors : List (String × Layout)} {tagVal : F}
    {payload : List F} {start : Nat} {res : String × List (Value F)}
    (h : Layout.decodeConstructor ctors tagVal payload start = some res) :
    ∃ k < ctors.length, tagVal = ((start + k : Nat) : F) := by
  induction ctors generalizing start with
  | nil => simp [Layout.decodeConstructor] at h
  | cons head rest ih =>
      rcases head with ⟨nm, lay⟩
      unfold Layout.decodeConstructor at h
      split at h
      · rename_i heq
        exact ⟨0, by simp, by simpa using heq⟩
      · obtain ⟨k, hk, htag⟩ := ih h
        exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using htag⟩

theorem enum_tag_valid {decls : Declarations} {name : String} {definition : EnumDecl}
    (found : decls.findEnum? name = some definition)
    {words : List (Polynomial F)} {tag : Polynomial F} {payload : List (Polynomial F)}
    (parts : Layout.enumParts definition.constructors.length (.const 0) words = some (tag, payload))
    {a : Witness → F} {input : Value F}
    (decoded : (WireValue.mk (.enum name) (words.map (Circuit.ArithExpr.denote a))).decode decls = some input) :
    ∃ k < definition.constructors.length, tag.denote a = (k : F) := by
  obtain ⟨_, _, overall, overallRun, rawDecode⟩ := WireValue.decode_spec decoded
  have description := Declarations.layout_describes overallRun
  cases description with
  | @enum _ other constructors enumFound related =>
      have same := Option.some.inj (found.symm.trans enumFound)
      subst other
      have parts' : Layout.enumParts constructors.length (0 : F)
          (words.map (Circuit.ArithExpr.denote a)) =
          some (tag.denote a, payload.map (Circuit.ArithExpr.denote a)) := by
        rw [related.length]
        simpa [Scalar.Circuit.ArithExpr.denote] using
          Layout.enumParts_map_of (Circuit.ArithExpr.denote a) parts
      simp only [Layout.decode, Nat.cast_zero, parts', bind, Option.bind] at rawDecode
      split at rawDecode
      · obtain ⟨res, hdec, _⟩ := Option.bind_eq_some_iff.mp rawDecode
        obtain ⟨k, hk, htag⟩ := decodeConstructor_tag hdec
        exact ⟨k, related.length ▸ hk, by simpa using htag⟩
      · cases rawDecode

theorem enumComplement_inBounds {decls : Declarations} {scrutinee : Symbolic F}
    {previous : List (List (Polynomial F))} {poly : Polynomial F}
    (hcomp : enumComplement? decls scrutinee previous = some poly)
    {bound : Nat} (scrutineeBound : Circuit.Compiler.Bounded bound scrutinee) :
    poly.inBounds bound = true := by
  unfold enumComplement? at hcomp
  split at hcomp
  · cases hcomp
  · cases hty : scrutinee.type with
    | field | ptr _ | tuple _ => simp [hty] at hcomp
    | enum name =>
        simp only [hty] at hcomp
        cases hfind : decls.findEnum? name with
        | none => simp [hfind] at hcomp
        | some definition =>
            simp only [hfind] at hcomp
            cases hparts : Layout.enumParts definition.constructors.length (.const 0) scrutinee.words with
            | none => simp [hparts] at hcomp
            | some pair =>
                rcases pair with ⟨tag, payload⟩
                simp only [hparts] at hcomp
                cases hmap : previous.mapM (matchEnumTagDiff tag definition.constructors.length) with
                | none => simp [hmap] at hcomp
                | some excluded =>
                    simp only [hmap] at hcomp
                    split at hcomp
                    · cases hcomp
                    · split at hcomp
                      · cases hcomp
                        apply prodDiffs_inBounds
                        have hall := Layout.enumParts_all hparts
                          (p := fun p => p.inBounds bound = true) rfl scrutineeBound
                        exact hall.1
                      · cases hcomp

theorem enumComplement_iff {decls : Declarations}
    (tags : decls.tagsValid F = true)
    {scrutinee : Symbolic F} {previous : List (List (Polynomial F))} {poly : Polynomial F}
    (hcomp : enumComplement? decls scrutinee previous = some poly)
    {a : Witness → F} {input : Value F}
    (decoded : (scrutinee.map (Circuit.ArithExpr.denote a)).decode decls = some input) :
    poly.denote a = 0 ↔ ∀ earlier ∈ previous, ¬(∀ p ∈ earlier, p.denote a = 0) := by
  unfold enumComplement? at hcomp
  split at hcomp
  · cases hcomp
  · rcases scrutinee with ⟨stype, swords⟩
    cases stype with
    | field | ptr _ | tuple _ => simp at hcomp
    | enum name =>
        dsimp only at hcomp
        cases hfind : decls.findEnum? name with
        | none => simp [hfind] at hcomp
        | some definition =>
            simp only [hfind] at hcomp
            cases hparts : Layout.enumParts definition.constructors.length (.const 0) swords with
            | none => simp [hparts] at hcomp
            | some pair =>
                rcases pair with ⟨tag, payload⟩
                simp only [hparts] at hcomp
                cases hmap : previous.mapM (matchEnumTagDiff tag definition.constructors.length) with
                | none => simp [hmap] at hcomp
                | some excluded =>
                    simp only [hmap] at hcomp
                    split at hcomp
                    · cases hcomp
                    · split at hcomp
                      · cases hcomp
                        have hnodup := ((Declarations.tagsValid_spec decls).mp tags) definition
                          (List.mem_of_find?_eq_some hfind)
                        have hdist := tagsDistinct_zero hnodup
                        have htagValid := enum_tag_valid hfind hparts decoded
                        rw [prodDiffs_denote_eq_zero]
                        constructor
                        · rintro ⟨r, hrMem, hrTag⟩ earlier hmem hall
                          simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hrMem
                          obtain ⟨c, hcMem, hmatch⟩ := option_mapM_mem_left hmap hmem
                          obtain ⟨hcLt, hEq⟩ := matchEnumTagDiff_spec hmatch
                          have hzero : tag.denote a - (c : F) = 0 := by
                            have := hall (.sub tag (.const (c : F))) (by rw [hEq]; exact List.mem_cons_self)
                            simpa [Scalar.Circuit.ArithExpr.denote] using this
                          have hceq : (r : F) = (c : F) := hrTag.symm.trans (sub_eq_zero.mp hzero)
                          have hrc : r = c :=
                            hdist r c (Nat.zero_le _) (by simpa using hrMem.1)
                              (Nat.zero_le _) (by simpa using hcLt) hceq
                          have hcont : excluded.contains r = true := List.contains_iff_mem.mpr (hrc ▸ hcMem)
                          rw [hrMem.2] at hcont
                          exact Bool.noConfusion hcont
                        · intro hfailed
                          obtain ⟨k, hkLt, hkTag⟩ := htagValid
                          refine ⟨k, ?_, hkTag⟩
                          simp only [List.mem_filter, List.mem_range, Bool.not_eq_true']
                          refine ⟨hkLt, ?_⟩
                          cases hcont : excluded.contains k with
                          | false => rfl
                          | true =>
                              exfalso
                              have hkExcl : k ∈ excluded := List.contains_iff_mem.mp hcont
                              obtain ⟨earlier, hmem, hmatch⟩ := option_mapM_mem_right hmap hkExcl
                              obtain ⟨_, hEq⟩ := matchEnumTagDiff_spec hmatch
                              apply hfailed earlier hmem
                              intro p hp
                              rw [hEq, List.mem_singleton] at hp
                              subst hp
                              simp [Scalar.Circuit.ArithExpr.denote, hkTag]
                      · cases hcomp

end Aiur.Optimized.Compiler
