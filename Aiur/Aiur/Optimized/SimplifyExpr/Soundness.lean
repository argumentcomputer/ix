import Aiur.Optimized.SimplifyExpr.TypePreservation

namespace Aiur.Optimized
namespace SimplifyExpr

private theorem eval_env_congr_aux [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {calls : CallRelation F} {env₁ : Environment F} {expr : Expr F} {res : Value F}
    (heval : ROMEvalExprWith decls rom calls env₁ expr res) :
    ∀ target, EnvAgreeOn expr env₁ target →
      ROMEvalExprWith decls rom calls target expr res := by
  induction heval using ROMEvalExprWith.rec
    (motive_2 := fun env₁ exprs values _ => ∀ target, EnvAgreeOnList exprs env₁ target →
      ROMEvalArgsWith decls rom calls target exprs values) with
  | literal => intro _ _; exact .literal
  | @var name _ _ lookup =>
      intro target hagree'
      have hfind := hagree' name (by simp [mentionsVar])
      exact .var (hfind ▸ lookup)
  | tuple _ ih =>
      intro target hagree'
      exact .tuple (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn)))
  | construct _ ih =>
      intro target hagree'
      exact .construct (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn)))
  | project _ hproj ih =>
      intro target hagree'
      exact .project (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hproj
  | letValue _ hmatch _ valIH bodyIH =>
      intro target hagree'
      refine .letValue (valIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hmatch ?_
      exact bodyIH _ (envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
        hagree' n (by simp [mentionsVar, hnb, hmb]))
  | store _ hcell ih =>
      intro target hagree'
      exact .store (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hcell
  | load _ hcell hty ih =>
      intro target hagree'
      exact .load (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hcell hty
  | hint _ hty ih =>
      intro target hagree'
      exact .hint (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hty
  | neg _ hop ih =>
      intro target hagree'
      exact .neg (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hop
  | assertEq _ _ hop lIH rIH =>
      intro target hagree'
      exact .assertEq (lIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
        (rIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hop
  | ptrEq _ _ lIH rIH =>
      intro target hagree'
      exact .ptrEq (lIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
        (rIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
  | binary _ _ hop lIH rIH =>
      intro target hagree'
      exact .binary (lIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
        (rIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hop
  | call _ hcallee ih =>
      intro target hagree'
      exact .call (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hcallee
  | @matchValue env₁ scrut input arms bindings body result _ hsel _ scrutIH bodyIH =>
      intro target hagree'
      refine .matchValue (scrutIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hsel ?_
      have hselected : ∃ pat, (pat, body) ∈ arms ∧ pat.bindings input = some bindings := by
        clear scrutIH bodyIH hagree'
        induction arms with
        | nil => simp [selectArm] at hsel
        | cons a rest ih =>
            rcases a with ⟨p, b⟩
            cases hm : p.bindings input with
            | some bs =>
                simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                rcases hsel with ⟨rfl, rfl⟩
                exact ⟨p, List.mem_cons_self, hm⟩
            | none =>
                obtain ⟨p', hmem, hm'⟩ := ih (by simpa [selectArm, hm] using hsel)
                exact ⟨p', List.mem_cons_of_mem _ hmem, hm'⟩
      obtain ⟨pat, hmem, hmatch⟩ := hselected
      exact bodyIH _ (envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
        hagree' n (by simp [mentionsVar, mentionsVarArms_of_mem hmem hnb hmb]))
  | nil => exact .nil
  | cons _ _ hIH tIH =>
      rename_i target hagree'
      exact .cons (hIH target (fun n hn => hagree' n (by simp [mentionsVarList, hn])))
        (tIH target (fun n hn => hagree' n (by simp [mentionsVarList, hn])))

theorem eval_env_congr [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {calls : CallRelation F} {env₁ env₂ : Environment F} {expr : Expr F} {res : Value F}
    (heval : ROMEvalExprWith decls rom calls env₁ expr res)
    (hagree : EnvAgreeOn expr env₁ env₂) :
    ROMEvalExprWith decls rom calls env₂ expr res :=
  eval_env_congr_aux heval env₂ hagree

/-! ## 3. Irrefutable Pattern Matching -/

mutual
  theorem irrefutable_bindings_some [DecidableEq F] {decls : Declarations} {caller : String}
      {pat : Pattern F} {val : Value F A} {tys : List (String × Ty)}
      (hpat : patternTypes decls caller pat val.type = .ok tys)
      (hformed : val.wellFormed decls = true)
      (hirref : pat.irrefutable decls = true) :
      ∃ bs, pat.bindings val = some bs := by
    cases pat with
    | wildcard => exact ⟨[], by simp [Pattern.bindings]⟩
    | bind name => exact ⟨[(name, val)], by simp [Pattern.bindings]⟩
    | literal _ => simp [Pattern.irrefutable] at hirref
    | tuple pats =>
        cases val with
        | field | ptr | construct => simp [patternTypes, Value.type] at hpat
        | tuple vals =>
            simp only [patternTypes, Value.type] at hpat
            split at hpat
            · cases hpat
            · simp only [pure_bind] at hpat
              have hps : ∀ p ∈ pats, p.irrefutable decls = true := by
                simpa [Pattern.irrefutable] using hirref
              simpa [Pattern.bindings] using irrefutable_bindingsList_some hpat
                ((Value.wellFormed_tuple _ _).mp hformed) hps
    | construct name ctor pats =>
        cases val with
        | field | ptr | tuple =>
            simp [patternTypes, Value.type, requireType, bind, Except.bind] at hpat
        | construct actual actualCtor vals =>
            by_cases hname : name = actual
            · subst hname
              obtain ⟨defn, hfc, hfields, hvalsFormed⟩ := (Value.wellFormed_construct _ _ _ _).mp hformed
              simp only [Pattern.irrefutable] at hirref
              cases hfe : decls.findEnum? name with
              | none => simp [hfe] at hirref
              | some edecl =>
                  rcases edecl with ⟨ename, ctors⟩
                  cases ctors with
                  | nil => simp [hfe] at hirref
                  | cons only rest =>
                      cases rest with
                      | cons _ _ => simp [hfe] at hirref
                      | nil =>
                          simp only [hfe, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                            List.mem_map, forall_exists_index, and_imp,
                            forall_apply_eq_imp_iff₂, id_eq] at hirref
                          rcases hirref with ⟨honly, hps⟩
                          simp only [Declarations.findConstructor?, hfe] at hfc
                          cases hact : (only.name == actualCtor) with
                          | false => simp [hact] at hfc
                          | true =>
                              simp [hact] at hfc
                              subst hfc
                              have hctorEq : ctor = actualCtor :=
                                honly.symm.trans (beq_iff_eq.mp hact)
                              subst hctorEq
                              have hfc' : decls.findConstructor? name ctor = some only := by
                                simp [Declarations.findConstructor?, hfe, hact]
                              simp only [patternTypes, Value.type, requireType, ↓reduceIte,
                                bind, Except.bind, pure, Except.pure, hfc'] at hpat
                              split at hpat
                              · cases hpat
                              · rw [← hfields] at hpat
                                obtain ⟨bs, hbs⟩ := irrefutable_bindingsList_some hpat hvalsFormed hps
                                exact ⟨bs, by simp [Pattern.bindings, hbs]⟩
            · simp [patternTypes, Value.type, requireType, hname, bind, Except.bind] at hpat
  termination_by sizeOf pat

  theorem irrefutable_bindingsList_some [DecidableEq F] {decls : Declarations} {caller : String}
      {pats : List (Pattern F)} {vals : List (Value F A)} {tys : List (String × Ty)}
      (hpat : patternTypesList decls caller pats (vals.map Value.type) = .ok tys)
      (hformed : ∀ v ∈ vals, v.wellFormed decls = true)
      (hirref : ∀ p ∈ pats, p.irrefutable decls = true) :
      ∃ bs, Pattern.bindingsList pats vals = some bs := by
    cases pats with
    | nil =>
        cases vals with
        | nil => exact ⟨[], by simp [Pattern.bindingsList]⟩
        | cons => simp [patternTypesList] at hpat
    | cons p ps =>
        cases vals with
        | nil => simp [patternTypesList] at hpat
        | cons v vs =>
            simp only [patternTypesList, List.map_cons] at hpat
            obtain ⟨_, hp, rest⟩ := except_bind_ok.mp hpat
            obtain ⟨_, hps, _⟩ := except_bind_ok.mp rest
            obtain ⟨b₁, hb₁⟩ := irrefutable_bindings_some hp (hformed v List.mem_cons_self)
              (hirref p List.mem_cons_self)
            obtain ⟨b₂, hb₂⟩ := irrefutable_bindingsList_some hps
              (fun u hu => hformed u (List.mem_cons_of_mem _ hu))
              (fun q hq => hirref q (List.mem_cons_of_mem _ hq))
            exact ⟨b₁ ++ b₂, by simp [Pattern.bindingsList, hb₁, hb₂]⟩
  termination_by sizeOf pats
end

mutual
  theorem exprToConstValue_eval [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
      {calls : CallRelation F} {env : Environment F} {e : Expr F} {v : Value F}
      (h : exprToConstValue e = some v) : ROMEvalExprWith decls rom calls env e v := by
    cases e with
    | literal x =>
        simp only [exprToConstValue, Option.some.injEq] at h
        subst h
        exact .literal
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        exact .tuple (exprListToConstValues_eval hvs)
    | construct e c args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        exact .construct (exprListToConstValues_eval hvs)
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_eval [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
      {calls : CallRelation F} {env : Environment F} {es : List (Expr F)} {vs : List (Value F)}
      (h : exprListToConstValues es = some vs) : ROMEvalArgsWith decls rom calls env es vs := by
    cases es with
    | nil =>
        simp only [exprListToConstValues, Option.some.injEq] at h
        subst h
        exact .nil
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, hret⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at hret
        subst hret
        exact .cons (exprToConstValue_eval hv) (exprListToConstValues_eval hvs)
  termination_by sizeOf es
end

mutual
  theorem exprToConstValue_eval_det [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
      {calls : CallRelation F} {env : Environment F} {e : Expr F} {v w : Value F}
      (h : exprToConstValue e = some v) (heval : ROMEvalExprWith decls rom calls env e w) :
      w = v := by
    cases e with
    | literal x =>
        simp only [exprToConstValue, Option.some.injEq] at h
        cases heval
        exact h
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        cases heval with
        | tuple hargs => exact congrArg Value.tuple (exprListToConstValues_eval_det hvs hargs)
    | construct e c args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        cases heval with
        | construct hargs =>
            exact congrArg (Value.construct e c) (exprListToConstValues_eval_det hvs hargs)
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_eval_det [Field F] [DecidableEq F] {decls : Declarations}
      {rom : ROM F} {calls : CallRelation F} {env : Environment F}
      {es : List (Expr F)} {vs ws : List (Value F)}
      (h : exprListToConstValues es = some vs) (heval : ROMEvalArgsWith decls rom calls env es ws) :
      ws = vs := by
    cases es with
    | nil =>
        simp only [exprListToConstValues, Option.some.injEq] at h
        cases heval
        exact h
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, hret⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at hret
        subst hret
        cases heval with
        | cons hhead htail =>
            exact congrArg₂ List.cons (exprToConstValue_eval_det hv hhead)
              (exprListToConstValues_eval_det hvs htail)
  termination_by sizeOf es
end

private theorem simplifySingleArm_sound [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (_htypedCalls : CallsTyped program calls) (_hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrutinee : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (_henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrutinee arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env
      (simplifySingleArmWith program.enums.findEnum? scrutinee arms) res) :
    ROMEvalExprWith program.enums rom calls env (.matchValue scrutinee arms) res := by
  cases arms with
  | nil => exact heval
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      cases rest with
      | nil =>
          simp only [simplifySingleArmWith] at heval
          cases heval with
          | letValue hscrut hmatch hbody =>
              exact .matchValue hscrut (by simp [selectArm, hmatch]) hbody
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith] at heval
          split at heval
          · cases heval with
            | letValue hscrut hmatch hbody =>
                exact .matchValue hscrut (by simp [selectArm, hmatch]) hbody
          · exact heval

private theorem simplifySingleArm_complete [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrutinee : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrutinee arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env (.matchValue scrutinee arms) res) :
    ROMEvalExprWith program.enums rom calls env
      (simplifySingleArmWith program.enums.findEnum? scrutinee arms) res := by
  cases arms with
  | nil => exact heval
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      cases rest with
      | nil =>
          cases heval with
          | @matchValue _ _ input _ _ _ _ hscrut hsel hbody =>
              cases hm : pat.bindings input with
              | none => simp [selectArm, hm] at hsel
              | some bs =>
                  simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                  rcases hsel with ⟨rfl, rfl⟩
                  exact .letValue hscrut hm hbody
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith]
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            have hirref : pat.irrefutable program.enums = true := by
              rw [← irrefutableWith_findEnum]; exact hcond.1
            simp only [inferType] at ht
            obtain ⟨sty, hscrutT, hrestT⟩ := except_bind_ok.mp ht
            obtain ⟨bsT, hcp, _⟩ := except_bind_ok.mp hrestT
            cases heval with
            | matchValue hscrut hsel hbody =>
                obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
                obtain ⟨bs, hm⟩ := irrefutable_bindings_some
                  (by rw [hvty]; exact checkPattern_types hcp) hvwf hirref
                simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                rcases hsel with ⟨rfl, rfl⟩
                exact .letValue hscrut hm hbody
          · exact heval

/-! ### `U2` Proofs -/

private theorem selectArm_distinct_ctor_hit [DecidableEq F] {enumName c : String}
    {pats : List (Pattern F)} {body : Expr F} {args : List (Value F)} {bs : Environment F}
    {as tail : List (Pattern F × Expr F)}
    (hall : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps')
    (hnodup : (as.map fun a => match a.1 with | .construct _ c' _ => c' | _ => "").Nodup)
    (hmem : (.construct enumName c pats, body) ∈ as)
    (hmatch : Pattern.bindingsList pats args = some bs) :
    selectArm (.construct enumName c args) (as ++ tail) = some (bs, body) := by
  induction as with
  | nil => cases hmem
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl⟩ := hall (p, b) List.mem_cons_self
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.cons_append, selectArm]
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        simp [Pattern.bindings, hmatch]
      · have hne : c' ≠ c := by
          intro heq
          subst c'
          exact hnodup.1 (List.mem_map.mpr ⟨(.construct enumName c pats, body), htail, rfl⟩)
        have hnone : (Pattern.construct enumName c' ps').bindings (.construct enumName c args) =
            none := by
          simp [Pattern.bindings, hne]
        rw [hnone]
        exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnodup.2 htail

private theorem selectArm_distinct_ctor_miss [DecidableEq F] {enumName c : String}
    {args : List (Value F)} {as tail : List (Pattern F × Expr F)}
    (hmiss : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps' ∧ c' ≠ c) :
    selectArm (.construct enumName c args) (as ++ tail) =
      selectArm (.construct enumName c args) tail := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl, hne⟩ := hmiss (p, b) List.mem_cons_self
      simp only [List.cons_append, selectArm, Pattern.bindings, hne, and_false, ↓reduceIte]
      exact ih (fun x hx => hmiss x (List.mem_cons_of_mem _ hx))

private theorem selectArm_non_construct_skip [DecidableEq F] {enumName : String}
    {v : Value F} {as tail : List (Pattern F × Expr F)}
    (hall : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps')
    (hnot : ∀ c args, v ≠ .construct enumName c args) :
    selectArm v (as ++ tail) = selectArm v tail := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl⟩ := hall (p, b) List.mem_cons_self
      have hnone : (Pattern.construct enumName c' ps').bindings v = none := by
        cases v with
        | field | tuple | ptr => simp [Pattern.bindings]
        | construct e c args =>
            simp only [Pattern.bindings]
            have hne : ¬(enumName = e ∧ c' = c) := by
              rintro ⟨he, hc⟩
              subst he; subst hc
              exact hnot c' args rfl
            simp [hne]
      simp only [List.cons_append, selectArm, hnone]
      exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem selectArm_distinct_ctor_fail [DecidableEq F] {enumName c : String}
    {pats : List (Pattern F)} {body : Expr F} {args : List (Value F)}
    {as tail : List (Pattern F × Expr F)}
    (hall : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps')
    (hnodup : (as.map fun a => match a.1 with | .construct _ c' _ => c' | _ => "").Nodup)
    (hmem : (.construct enumName c pats, body) ∈ as)
    (hfail : Pattern.bindingsList pats args = none) :
    selectArm (.construct enumName c args) (as ++ tail) =
      selectArm (.construct enumName c args) tail := by
  induction as with
  | nil => cases hmem
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl⟩ := hall (p, b) List.mem_cons_self
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.cons_append, selectArm]
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        simp only [Pattern.bindings, and_self, ↓reduceIte, hfail]
        apply selectArm_distinct_ctor_miss
        intro x hx
        obtain ⟨cx, px, hpx⟩ := hall x (List.mem_cons_of_mem _ hx)
        refine ⟨cx, px, hpx, ?_⟩
        intro heq
        subst cx
        exact hnodup.1 (List.mem_map.mpr ⟨x, hx, by simp [hpx]⟩)
      · have hne : c' ≠ c := by
          intro heq; subst c'
          exact hnodup.1 (List.mem_map.mpr ⟨(.construct enumName c pats, body), htail, rfl⟩)
        simp only [Pattern.bindings, hne, and_false, ↓reduceIte]
        exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnodup.2 htail

private theorem collapseCaseA_selectArm_eq [DecidableEq F]
    {prefixArms arms : List (Pattern F × Expr F)} {defBody : Expr F} {v : Value F}
    (harmeq : arms = prefixArms ++ [(.wildcard, defBody)]) :
    selectArm v (collapseCaseA prefixArms defBody arms) = selectArm v arms := by
  unfold collapseCaseA
  cases prefixArms with
  | nil => rfl
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => rfl
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hd : distinctEnumArmCtors enumName ((.construct enumName c₀ ps₀, b₀) :: rest₀) [] with
          | none => rfl
          | some seen =>
              dsimp only
              split
              · rename_i hlen
                set pref := (Pattern.construct enumName c₀ ps₀, b₀) :: rest₀
                set pred : Pattern F × Expr F → Bool :=
                  fun (p, b) => !(patBindingsFree p && b == defBody && !hasHint b)
                obtain ⟨hall0, hnodup, hseen⟩ := distinctEnumArmCtors_spec hd
                have hall : ∀ a ∈ pref, ∃ c' ps', a.1 = .construct enumName c' ps' :=
                  fun a ha => let ⟨c', ps', hp, _⟩ := hall0 a ha; ⟨c', ps', hp⟩
                rw [harmeq]
                cases v with
                | field | tuple | ptr =>
                    rw [selectArm_non_construct_skip (fun a ha => hall a (List.mem_filter.mp ha).1)
                        (by intro _ _ h; cases h),
                      selectArm_non_construct_skip hall (by intro _ _ h; cases h)]
                | construct e_v c_v args_v =>
                    by_cases heq : e_v = enumName
                    · subst heq
                      by_cases hmem : ∃ ps_v body_v, (.construct e_v c_v ps_v, body_v) ∈ pref
                      · obtain ⟨ps_v, body_v, hArmMem⟩ := hmem
                        cases hkeep : pred (.construct e_v c_v ps_v, body_v) with
                        | true =>
                            have hkeptMem : (.construct e_v c_v ps_v, body_v) ∈ pref.filter pred :=
                              List.mem_filter.mpr ⟨hArmMem, hkeep⟩
                            cases hm : Pattern.bindingsList ps_v args_v with
                            | some bs =>
                                rw [selectArm_distinct_ctor_hit
                                    (fun a ha => hall a (List.mem_filter.mp ha).1)
                                    (nodup_map_filter hnodup) hkeptMem hm,
                                  selectArm_distinct_ctor_hit hall hnodup hArmMem hm]
                            | none =>
                                rw [selectArm_distinct_ctor_fail
                                    (fun a ha => hall a (List.mem_filter.mp ha).1)
                                    (nodup_map_filter hnodup) hkeptMem hm,
                                  selectArm_distinct_ctor_fail hall hnodup hArmMem hm]
                        | false =>
                            simp only [pred, Bool.not_eq_false', Bool.and_eq_true,
                              Bool.not_eq_true'] at hkeep
                            have hfree := hkeep.1.1
                            have hbodyEq : body_v = defBody := expr_eq_of_beq hkeep.1.2
                            subst body_v
                            have hmiss : ∀ a ∈ pref.filter pred,
                                ∃ c' ps', a.1 = .construct e_v c' ps' ∧ c' ≠ c_v := by
                              intro a ha
                              obtain ⟨haMem, haPred⟩ := List.mem_filter.mp ha
                              obtain ⟨c', ps', hpa⟩ := hall a haMem
                              refine ⟨c', ps', hpa, ?_⟩
                              intro hce
                              subst c'
                              have hsame : a = (.construct e_v c_v ps_v, defBody) := by
                                clear hd harmeq hlen hseen hall0 hfree hkeep haPred ha
                                generalize hL : pref = L at hall hnodup haMem hArmMem
                                clear hL pref
                                induction L with
                                | nil => cases haMem
                                | cons x xs ih =>
                                    simp only [List.map_cons, List.nodup_cons] at hnodup
                                    rcases List.mem_cons.mp haMem with rfl | ha' <;>
                                      rcases List.mem_cons.mp hArmMem with h1 | h2
                                    · exact h1.symm
                                    · exfalso
                                      exact hnodup.1 (List.mem_map.mpr
                                        ⟨(.construct e_v c_v ps_v, defBody), h2, by simp [hpa]⟩)
                                    · exfalso; subst h1
                                      exact hnodup.1 (List.mem_map.mpr ⟨a, ha', by simp [hpa]⟩)
                                    · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hnodup.2 ha' h2
                              rw [hsame] at haPred
                              simp [pred, hfree, hkeep.1.2, hkeep.2] at haPred
                            rw [selectArm_distinct_ctor_miss hmiss]
                            cases hm : Pattern.bindingsList ps_v args_v with
                            | some bs =>
                                have hbsNil : bs = [] :=
                                  patBindingsFree_bindings (val := .construct e_v c_v args_v) hfree
                                    (by simp [Pattern.bindings, hm])
                                subst hbsNil
                                rw [selectArm_distinct_ctor_hit hall hnodup hArmMem hm]
                                simp [selectArm, Pattern.bindings]
                            | none =>
                                rw [selectArm_distinct_ctor_fail hall hnodup hArmMem hm]
                      · have hmissPref : ∀ a ∈ pref, ∃ c' ps', a.1 = .construct e_v c' ps' ∧ c' ≠ c_v := by
                          intro a ha
                          obtain ⟨c', ps', hpa⟩ := hall a ha
                          refine ⟨c', ps', hpa, ?_⟩
                          intro hce; subst c'
                          rcases a with ⟨pa, ba⟩
                          dsimp only at hpa; subst hpa
                          exact hmem ⟨ps', ba, ha⟩
                        rw [selectArm_distinct_ctor_miss (fun a ha => hmissPref a (List.mem_filter.mp ha).1),
                          selectArm_distinct_ctor_miss hmissPref]
                    · rw [selectArm_non_construct_skip (fun a ha => hall a (List.mem_filter.mp ha).1)
                          (by intro _ _ h; cases h; exact heq rfl),
                        selectArm_non_construct_skip hall (by intro _ _ h; cases h; exact heq rfl)]
              · rfl

private theorem collapseCaseB_selectArm_eq [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {rty : Ty}
    {arms : List (Pattern F × Expr F)} {v : Value F}
    (hca : checkArms program caller locals v.type rty arms = .ok ())
    (hwf : v.wellFormed program.enums = true) :
    selectArm v (collapseCaseB program.enums.findEnum? arms) = selectArm v arms := by
  unfold collapseCaseB
  cases arms with
  | nil => rfl
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => rfl
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hfe : program.enums.findEnum? enumName with
          | none => rfl
          | some edecl =>
              set allArms := (Pattern.construct enumName c₀ ps₀, b₀) :: rest₀
              cases hd : distinctEnumArmCtors enumName allArms [] with
              | none => rfl
              | some seen =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    cases hpick : pickBestFallthroughBody allArms with
                    | none => rfl
                    | some best =>
                        rcases best with ⟨defBody, count⟩
                        dsimp only
                        split
                        · obtain ⟨hall0, hnodup, hseen⟩ := distinctEnumArmCtors_spec hd
                          have hall : ∀ a ∈ allArms, ∃ c' ps', a.1 = .construct enumName c' ps' :=
                            fun a ha => let ⟨c', ps', hp, _⟩ := hall0 a ha; ⟨c', ps', hp⟩
                          have hmem0 : (.construct enumName c₀ ps₀, b₀) ∈ allArms := List.mem_cons_self
                          obtain ⟨bs₀, hcp₀, _⟩ := checkArms_mem hca _ _ hmem0
                          have hpt₀ := checkPattern_types hcp₀
                          simp only [patternTypes] at hpt₀
                          obtain ⟨_, hreq₀, _⟩ := except_bind_ok.mp hpt₀
                          have hvty : v.type = .enum enumName := (requireType_ok hreq₀).symm
                          cases v with
                          | field | tuple | ptr => simp [Value.type] at hvty
                          | construct e_v c_v args_v =>
                              simp only [Value.type, Ty.enum.injEq] at hvty
                              subst e_v
                              obtain ⟨cdecl, hfc, hfields, hargsWF⟩ :=
                                (Value.wellFormed_construct _ _ _ _).mp hwf
                              simp only [Declarations.findConstructor?, hfe] at hfc
                              have hcdeclMem : cdecl ∈ edecl.constructors := List.mem_of_find?_eq_some hfc
                              have hcdeclName : cdecl.name = c_v := by simpa using List.find?_some hfc
                              have hcInSeen : c_v ∈ seen := by
                                simp only [List.all_eq_true] at hcond
                                rw [← hcdeclName]
                                exact List.contains_iff_mem.mp (hcond.2 cdecl hcdeclMem)
                              have hExArm : ∃ ps_v body_v, (.construct enumName c_v ps_v, body_v) ∈ allArms := by
                                rcases (hseen c_v).mp hcInSeen with hnil | hfound
                                · cases hnil
                                · exact hfound
                              obtain ⟨ps_v, body_v, hArmMem⟩ := hExArm
                              obtain ⟨bsT, hcpv, _⟩ := checkArms_mem hca _ _ hArmMem
                              have hptv := checkPattern_types hcpv
                              have hfc' : program.enums.findConstructor? enumName c_v = some cdecl := by
                                simp [Declarations.findConstructor?, hfe, hfc]
                              simp only [patternTypes, Value.type, requireType, ↓reduceIte,
                                bind, Except.bind, pure, Except.pure, hfc'] at hptv
                              split at hptv
                              · cases hptv
                              · rw [← hfields] at hptv
                                obtain ⟨bs, hbs⟩ := irrefutable_bindingsList_some hptv hargsWF
                                  (allSubpatsIrref_spec hcond.1.2 enumName c_v ps_v body_v hArmMem)
                                have horig : selectArm (.construct enumName c_v args_v) allArms =
                                    some (bs, body_v) := by
                                  simpa only [List.append_nil] using
                                    selectArm_distinct_ctor_hit (tail := []) hall hnodup hArmMem hbs
                                rw [horig]
                                set pred : Pattern F × Expr F → Bool :=
                                  fun (p, b) => !(patBindingsFree p && b == defBody && !hasHint b)
                                cases hkeep : pred (.construct enumName c_v ps_v, body_v) with
                                | true =>
                                    have hkeptMem : (.construct enumName c_v ps_v, body_v) ∈
                                        allArms.filter pred :=
                                      List.mem_filter.mpr ⟨hArmMem, hkeep⟩
                                    exact selectArm_distinct_ctor_hit
                                      (fun a ha => hall a (List.mem_filter.mp ha).1)
                                      (nodup_map_filter hnodup) hkeptMem hbs
                                | false =>
                                    simp only [pred, Bool.not_eq_false', Bool.and_eq_true,
                                      Bool.not_eq_true'] at hkeep
                                    have hfree : patBindingsFree (.construct enumName c_v ps_v) = true :=
                                      hkeep.1.1
                                    have hbodyEq : body_v = defBody := expr_eq_of_beq hkeep.1.2
                                    have hbsNil : bs = [] :=
                                      patBindingsFree_bindings (val := .construct enumName c_v args_v)
                                        hfree (by simp [Pattern.bindings, hbs])
                                    subst body_v; subst hbsNil
                                    have hmiss : ∀ a ∈ allArms.filter pred,
                                        ∃ c' ps', a.1 = .construct enumName c' ps' ∧ c' ≠ c_v := by
                                      intro a ha
                                      obtain ⟨haMem, haPred⟩ := List.mem_filter.mp ha
                                      obtain ⟨c', ps', hpa⟩ := hall a haMem
                                      refine ⟨c', ps', hpa, ?_⟩
                                      intro heq
                                      subst c'
                                      have hsame : a = (.construct enumName c_v ps_v, defBody) := by
                                        clear hca hwf hfe hd hcond hpick hcp₀ hpt₀ hfc hfields hargsWF
                                          hcpv hptv hbs horig hfree hkeep haPred hall0 hseen ha hmem0
                                        generalize hL : allArms = L at hall hnodup haMem hArmMem
                                        clear hL allArms
                                        induction L with
                                        | nil => cases haMem
                                        | cons x xs ih =>
                                            simp only [List.map_cons, List.nodup_cons] at hnodup
                                            rcases List.mem_cons.mp haMem with rfl | ha' <;>
                                              rcases List.mem_cons.mp hArmMem with h1 | h2
                                            · exact h1.symm
                                            · exfalso
                                              exact hnodup.1 (List.mem_map.mpr
                                                ⟨(.construct enumName c_v ps_v, defBody), h2, by simp [hpa]⟩)
                                            · exfalso; subst h1
                                              exact hnodup.1 (List.mem_map.mpr ⟨a, ha', by simp [hpa]⟩)
                                            · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hnodup.2 ha' h2
                                      rw [hsame] at haPred
                                      simp [pred, hfree, hkeep.1.2, hkeep.2] at haPred
                                    rw [selectArm_distinct_ctor_miss hmiss]
                                    simp [selectArm, Pattern.bindings]
                        · rfl
                  · rfl

/-- Core semantic equivalence of `U2`: for any well-formed value `v` of the scrutinee's checked
type, `selectArm v (collapseFallthroughArmsWith ... arms) = selectArm v arms`. -/
theorem collapseFallthroughArms_selectArm_eq [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {rty : Ty}
    {arms : List (Pattern F × Expr F)} {v : Value F}
    (hca : checkArms program caller locals v.type rty arms = .ok ())
    (hwf : v.wellFormed program.enums = true) :
    selectArm v (collapseFallthroughArmsWith program.enums.findEnum? arms) = selectArm v arms := by
  unfold collapseFallthroughArmsWith
  cases hs : splitLast? arms with
  | none => exact collapseCaseB_selectArm_eq hca hwf
  | some pair =>
      rcases pair with ⟨prefixArms, lastPat, defBody⟩
      cases lastPat with
      | wildcard => exact collapseCaseA_selectArm_eq (splitLast?_spec hs)
      | bind _ | literal _ | tuple _ | construct _ _ _ => exact collapseCaseB_selectArm_eq hca hwf

/-! ## 10. Evaluation Soundness (`simplify_sound`) & Completeness (`simplify_complete`) -/

theorem selectArm_simplifyArms_fwd [DecidableEq F] {findEnum : String → Option EnumDecl}
    {v : Value F} {arms : List (Pattern F × Expr F)} {bs : Environment F} {body' : Expr F}
    (hsel : selectArm v (simplifyArmsWith findEnum arms) = some (bs, body')) :
    ∃ body, selectArm v arms = some (bs, body) ∧ body' = simplifyWith findEnum body := by
  induction arms with
  | nil => simp [simplifyArmsWith, selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [simplifyArmsWith, selectArm] at hsel ⊢
      cases hm : p.bindings v with
      | some bs' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨b, rfl, rfl⟩
      | none =>
          simp only [hm] at hsel
          exact ih hsel

private theorem selectArm_simplifyArms_bwd [DecidableEq F] {findEnum : String → Option EnumDecl}
    {v : Value F} {arms : List (Pattern F × Expr F)} {bs : Environment F} {body : Expr F}
    (hsel : selectArm v arms = some (bs, body)) :
    selectArm v (simplifyArmsWith findEnum arms) = some (bs, simplifyWith findEnum body) := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [simplifyArmsWith, selectArm] at hsel ⊢
      cases hm : p.bindings v with
      | some bs' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          rfl
      | none =>
          simp only [hm] at hsel
          exact ih hsel

private theorem simplifyMatch_sound_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrut arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env
      (simplifyMatchWith program.enums.findEnum? scrut arms) res) :
    ROMEvalExprWith program.enums rom calls env (.matchValue scrut arms) res := by
  unfold simplifyMatchWith at heval
  dsimp only at heval
  cases scrut with
  | matchValue x innerArms =>
      cases hf : fuseArms none innerArms arms with
      | none =>
          simp only [hf] at heval
          have h1 := simplifySingleArm_sound htypedCalls hrom henv
            (collapseFallthroughArms_inferType ht) heval
          cases h1 with
          | matchValue hscrut hsel hbody =>
              obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
              obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
              rw [collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
              exact .matchValue hscrut hsel hbody
      | some fused =>
          simp only [hf] at heval
          obtain ⟨_, bTy, hscrutT, hOutCa⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrutT
          obtain ⟨_, hrel⟩ := fuseArms_spec hf
          have hFusedNe : fused ≠ [] := by
            cases hrel with
            | nil => exact absurd rfl hInNe
            | cons => exact List.cons_ne_nil _ _
          have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
          have hFusedT : inferType program caller (environmentTypes env) (.matchValue x fused) =
              .ok ty := matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
          have h1 := simplifySingleArm_sound htypedCalls hrom henv
            (collapseFallthroughArms_inferType hFusedT) heval
          cases h1 with
          | matchValue hxEval hselCol hbody =>
              obtain ⟨hvxty, hvxwf⟩ := hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
              rw [collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact hFusedCa) hvxwf] at hselCol
              obtain ⟨rfl, inBody, v, hselIn, hv, hselOut, _⟩ := selectArm_of_fuseRel_fwd hrel hselCol
              have hInner : ROMEvalExprWith program.enums rom calls env (.matchValue x innerArms) v :=
                .matchValue hxEval hselIn (exprToConstValue_eval hv)
              exact .matchValue hInner hselOut hbody
  | literal | var | tuple | construct | project | letValue | store | load | hint | neg | binary |
    assertEq | ptrEq | call =>
      have h1 := simplifySingleArm_sound htypedCalls hrom henv
        (collapseFallthroughArms_inferType ht) heval
      cases h1 with
      | matchValue hscrut hsel hbody =>
          obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
          rw [collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
          exact .matchValue hscrut hsel hbody

private theorem simplifyMatch_complete_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrut arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env (.matchValue scrut arms) res) :
    ROMEvalExprWith program.enums rom calls env
      (simplifyMatchWith program.enums.findEnum? scrut arms) res := by
  unfold simplifyMatchWith
  dsimp only
  cases scrut with
  | matchValue x innerArms =>
      cases hf : fuseArms none innerArms arms with
      | none =>
          simp only [hf]
          apply simplifySingleArm_complete htypedCalls hrom henv
            (collapseFallthroughArms_inferType ht)
          cases heval with
          | matchValue hscrut hsel hbody =>
              obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
              obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
              rw [← collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
              exact .matchValue hscrut hsel hbody
      | some fused =>
          simp only [hf]
          obtain ⟨_, bTy, hscrutT, hOutCa⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrutT
          obtain ⟨_, hrel⟩ := fuseArms_spec hf
          have hFusedNe : fused ≠ [] := by
            cases hrel with
            | nil => exact absurd rfl hInNe
            | cons => exact List.cons_ne_nil _ _
          have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
          have hFusedT : inferType program caller (environmentTypes env) (.matchValue x fused) =
              .ok ty := matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
          apply simplifySingleArm_complete htypedCalls hrom henv
            (collapseFallthroughArms_inferType hFusedT)
          cases heval with
          | matchValue hInner hselOut hbody =>
              cases hInner with
              | matchValue hxEval hselIn hcEval =>
                  obtain ⟨rfl, outBody, v, hselFused, hv, hselOut', _⟩ :=
                    selectArm_of_fuseRel_bwd hrel hselIn
                  have hveq := exprToConstValue_eval_det hv hcEval
                  subst hveq
                  rw [hselOut'] at hselOut
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselOut
                  rcases hselOut with ⟨rfl, rfl⟩
                  obtain ⟨hvxty, hvxwf⟩ := hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
                  rw [← collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact hFusedCa) hvxwf]
                    at hselFused
                  exact .matchValue hxEval hselFused hbody
  | literal | var | tuple | construct | project | letValue | store | load | hint | neg | binary |
    assertEq | ptrEq | call =>
      apply simplifySingleArm_complete htypedCalls hrom henv (collapseFallthroughArms_inferType ht)
      cases heval with
      | matchValue hscrut hsel hbody =>
          obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
          rw [← collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
          exact .matchValue hscrut hsel hbody

mutual
  theorem patBindsName_false_of_bindings_nil [DecidableEq F] {name : String}
      {pat : Pattern F} {v : Value F} (h : pat.bindings v = some []) :
      patBindsName name pat = false := by
    cases pat with
    | wildcard | literal _ => simp [patBindsName]
    | bind n => simp [Pattern.bindings] at h
    | tuple ps =>
        cases v with
        | field | ptr | construct => simp [Pattern.bindings] at h
        | tuple vs =>
            simp only [Pattern.bindings] at h
            simpa [patBindsName] using patBindsNameList_false_of_bindingsList_nil h
    | construct e c ps =>
        cases v with
        | field | ptr | tuple => simp [Pattern.bindings] at h
        | construct e' c' vs =>
            simp only [Pattern.bindings] at h
            split at h
            · simpa [patBindsName] using patBindsNameList_false_of_bindingsList_nil h
            · cases h
  termination_by sizeOf pat

  theorem patBindsNameList_false_of_bindingsList_nil [DecidableEq F] {name : String}
      {ps : List (Pattern F)} {vs : List (Value F)} (h : Pattern.bindingsList ps vs = some []) :
      patBindsNameList name ps = false := by
    cases ps with
    | nil => simp [patBindsNameList]
    | cons p ps' =>
        cases vs with
        | nil => simp [Pattern.bindingsList] at h
        | cons v vs' =>
            simp only [Pattern.bindingsList, bind, Option.bind, Option.pure_def] at h
            cases h1 : p.bindings v with
            | none => simp [h1] at h
            | some bs1 =>
                simp only [h1] at h
                cases h2 : Pattern.bindingsList ps' vs' with
                | none => simp [h2] at h
                | some bs2 =>
                    simp only [h2, Option.some.injEq, List.append_eq_nil_iff] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp [patBindsNameList, patBindsName_false_of_bindings_nil h1,
                      patBindsNameList_false_of_bindingsList_nil h2]
  termination_by sizeOf ps
end

theorem mentionsVar_false_of_selectArm_nil [DecidableEq F] {name : String}
    {v : Value F} {arms : List (Pattern F × Expr F)} {body : Expr F}
    (hnm : mentionsVarArms name arms = false) (hsel : selectArm v arms = some ([], body)) :
    mentionsVar name body = false := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [mentionsVarArms, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false'] at hnm
      cases hm : p.bindings v with
      | some bs =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          have hnb := patBindsName_false_of_bindings_nil (name := name) hm
          rcases hnm.1 with htrue | hfalse
          · rw [hnb] at htrue; cases htrue
          · exact hfalse
      | none =>
          exact ih hnm.2 (by simpa [selectArm, hm] using hsel)

theorem envAgreeOn_tuple3_fused_with_s {β : Type} {h b r s : String} {outerBody : Expr α}
    {vTag v1 v2 vs : β} {pbs env : List (String × β)}
    (hhb : h ≠ b) (hhr : h ≠ r) (hbr : b ≠ r)
    (hnm : mentionsVar h outerBody = false)
    (hnmS : mentionsVar s outerBody = false)
    (hpbs : ∀ name, name ≠ b → name ≠ r → mentionsVar name outerBody = true →
      pbs.find? (·.1 == name) = none) :
    EnvAgreeOn outerBody
      ((b, v1) :: (r, v2) :: (pbs ++ (s, vs) :: env))
      ((h, vTag) :: (b, v1) :: (r, v2) :: env) := by
  intro name hm
  by_cases hnb : name = b
  · subst hnb; simp [beq_false_of_ne hhb]
  · by_cases hnr : name = r
    · subst hnr; simp [beq_false_of_ne hhr, beq_false_of_ne hbr]
    · have hnh : h ≠ name := by
        intro heq; subst heq; rw [hnm] at hm; cases hm
      have hns : s ≠ name := by
        intro heq; subst heq; rw [hnmS] at hm; cases hm
      simp only [List.find?_cons, beq_false_of_ne hnh, beq_false_of_ne (Ne.symm hnb),
        beq_false_of_ne (Ne.symm hnr), List.find?_append, hpbs name hnb hnr hm,
        beq_false_of_ne hns]
      rfl

private theorem simplifyLet_sound_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {pat : Pattern F} {val body : Expr F}
    {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.letValue pat val body) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env
      (simplifyLetWith program.enums.findEnum? pat val body) res) :
    ROMEvalExprWith program.enums rom calls env (.letValue pat val body) res := by
  unfold simplifyLetWith at heval
  cases pat with
  | wildcard | literal _ | construct _ _ _ => exact heval
  | tuple ps =>
      cases ps with
      | nil => exact heval
      | cons p0 ps1 =>
          cases p0 with
          | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
          | bind h =>
              cases ps1 with
              | nil => exact heval
              | cons p1 ps2 =>
                  cases p1 with
                  | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
                  | bind b =>
                      cases ps2 with
                      | nil => exact heval
                      | cons p2 ps3 =>
                          cases p2 with
                          | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
                          | bind r =>
                              cases ps3 with
                              | cons _ _ => exact heval
                              | nil =>
                                  cases val with
                                  | literal | var | tuple | construct | project | store |
                                    load | hint | neg | binary | assertEq | ptrEq | call =>
                                      exact heval
                                  | matchValue x innerArms =>
                                      cases body with
                                      | literal | var | tuple | construct | project | letValue |
                                        store | load | hint | neg | binary | assertEq | ptrEq |
                                        call => exact heval
                                      | matchValue scrutOut outerArms =>
                                          cases scrutOut with
                                          | literal | tuple | construct | project | letValue |
                                            store | load | hint | neg | binary | assertEq | ptrEq |
                                            call | matchValue => exact heval
                                          | var h' =>
                                              dsimp only at heval
                                              split at heval
                                              · rename_i hheq
                                                have hhEq : h = h' := beq_iff_eq.mp hheq
                                                subst hhEq
                                                cases hf : fuseTuple3Arms h b r innerArms outerArms with
                                                | none => simp only [hf] at heval; exact heval
                                                | some fused =>
                                                    simp only [hf] at heval
                                                    obtain ⟨_, hhb, hhr, hbr, hrel⟩ :=
                                                      fuseTuple3Arms_spec hf
                                                    cases heval with
                                                    | matchValue hxEval hselFused hLetEval =>
                                                        obtain ⟨p, eTag, e1, e2, vTag, outerBody,
                                                          rfl, hpm, hselIn, hv, hselOut, hnm, hnc⟩ :=
                                                          selectArm_of_fuseTuple3Rel_fwd hrel hselFused
                                                        cases hLetEval with
                                                        | letValue hTup hBindBR hOuter =>
                                                            cases hTup with
                                                            | tuple hItems =>
                                                                cases hItems with
                                                                | cons he1 hItems1 =>
                                                                    cases hItems1 with
                                                                    | cons he2 hItems2 =>
                                                                        cases hItems2 with
                                                                        | nil =>
                                                                            rename_i v1 v2
                                                                            simp only [Pattern.bindings,
                                                                              Pattern.bindingsList,
                                                                              bind, Option.bind,
                                                                              Option.pure_def,
                                                                              List.cons_append,
                                                                              List.nil_append,
                                                                              Option.some.injEq] at hBindBR
                                                                            subst hBindBR
                                                                            have hInner :
                                                                                ROMEvalExprWith
                                                                                  program.enums rom
                                                                                  calls env
                                                                                  (.matchValue x
                                                                                    innerArms)
                                                                                  (.tuple [vTag, v1, v2]) :=
                                                                              .matchValue hxEval hselIn
                                                                                (.tuple (.cons
                                                                                  (exprToConstValue_eval hv)
                                                                                  (.cons he1
                                                                                    (.cons he2 .nil))))
                                                                            have hOuter' :=
                                                                              eval_env_congr (by simpa using hOuter)
                                                                                (envAgreeOn_tuple3_fused (vTag := vTag)
                                                                                  hhb hhr hbr hnm
                                                                                  fun name hnb hnr hm =>
                                                                                    patBindsName_false_find?_none
                                                                                      hpm
                                                                                      (patNoCapture_not_binds
                                                                                        hnc hnb hnr hm))
                                                                            exact .letValue
                                                                              (bindings :=
                                                                                [(h, vTag), (b, v1), (r, v2)])
                                                                              hInner
                                                                              (by simp [Pattern.bindings,
                                                                                Pattern.bindingsList])
                                                                              (.matchValue
                                                                                (.var (by simp))
                                                                                hselOut
                                                                                (by simpa using hOuter'))
                                              · exact heval
                                  | letValue p0 v0 inner =>
                                      cases p0 with
                                      | wildcard | literal _ | bind _ | construct _ _ _ => exact heval
                                      | tuple p0s =>
                                          cases p0s with
                                          | nil => exact heval
                                          | cons p00 p0r =>
                                              cases p00 with
                                              | wildcard | literal _ | tuple _ | construct _ _ _ =>
                                                  exact heval
                                              | bind s =>
                                                  cases p0r with
                                                  | cons _ _ => exact heval
                                                  | nil =>
                                                      cases v0 with
                                                      | literal | var | construct | project |
                                                        letValue | store | load | hint | neg |
                                                        binary | assertEq | ptrEq | call |
                                                        matchValue => exact heval
                                                      | tuple v0s =>
                                                          cases v0s with
                                                          | nil => exact heval
                                                          | cons arg v0r =>
                                                              cases v0r with
                                                              | cons _ _ => exact heval
                                                              | nil =>
                                                                  cases inner with
                                                                  | literal | var | tuple |
                                                                    construct | project | letValue |
                                                                    store | load | hint | neg |
                                                                    binary | assertEq | ptrEq |
                                                                    call => exact heval
                                                                  | matchValue x innerArms =>
                                                                      cases body with
                                                                      | literal | var | tuple |
                                                                        construct | project |
                                                                        letValue | store | load |
                                                                        hint | neg | binary |
                                                                        assertEq | ptrEq | call =>
                                                                          exact heval
                                                                      | matchValue scrutOut outerArms =>
                                                                          cases scrutOut with
                                                                          | literal | tuple |
                                                                            construct | project |
                                                                            letValue | store |
                                                                            load | hint | neg |
                                                                            binary | assertEq |
                                                                            ptrEq | call |
                                                                            matchValue => exact heval
                                                                          | var h' =>
                                                                              dsimp only at heval
                                                                              split at heval
                                                                              · rename_i hcond
                                                                                simp only [Bool.and_eq_true,
                                                                                  beq_iff_eq, bne_iff_ne,
                                                                                  Bool.not_eq_true'] at hcond
                                                                                rcases hcond with
                                                                                  ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, hnmS⟩
                                                                                cases hf : fuseTuple3Arms h b r
                                                                                  innerArms outerArms with
                                                                                | none =>
                                                                                    simp only [hf] at heval
                                                                                    exact heval
                                                                                | some fused =>
                                                                                    simp only [hf] at heval
                                                                                    obtain ⟨_, hhb, hhr, hbr,
                                                                                      hrel⟩ :=
                                                                                      fuseTuple3Arms_spec hf
                                                                                    cases heval with
                                                                                    | letValue hArgTup hBindS
                                                                                        hMatchFused =>
                                                                                        cases hArgTup with
                                                                                        | tuple hArgItems =>
                                                                                            cases hArgItems with
                                                                                            | cons hArg hArgNil =>
                                                                                                cases hArgNil with
                                                                                                | nil =>
                                                                                                    rename_i vs
                                                                                                    simp only
                                                                                                      [Pattern.bindings,
                                                                                                        Pattern.bindingsList,
                                                                                                        bind, Option.bind,
                                                                                                        Option.pure_def,
                                                                                                        List.cons_append,
                                                                                                        List.nil_append,
                                                                                                        Option.some.injEq] at hBindS
                                                                                                    subst hBindS
                                                                                                    cases hMatchFused with
                                                                                                    | matchValue hxEval
                                                                                                        hselFused hLetEval =>
                                                                                                        obtain ⟨p, eTag, e1, e2,
                                                                                                          vTag, outerBody, rfl,
                                                                                                          hpm, hselIn, hv,
                                                                                                          hselOut, hnm, hnc⟩ :=
                                                                                                          selectArm_of_fuseTuple3Rel_fwd
                                                                                                            hrel hselFused
                                                                                                        cases hLetEval with
                                                                                                        | letValue hTup hBindBR
                                                                                                            hOuter =>
                                                                                                            cases hTup with
                                                                                                            | tuple hItems =>
                                                                                                                cases hItems with
                                                                                                                | cons he1 hItems1 =>
                                                                                                                    cases hItems1 with
                                                                                                                    | cons he2 hItems2 =>
                                                                                                                        cases hItems2 with
                                                                                                                        | nil =>
                                                                                                                            rename_i v1 v2
                                                                                                                            simp only
                                                                                                                              [Pattern.bindings,
                                                                                                                                Pattern.bindingsList,
                                                                                                                                bind, Option.bind,
                                                                                                                                Option.pure_def,
                                                                                                                                List.cons_append,
                                                                                                                                List.nil_append,
                                                                                                                                Option.some.injEq] at hBindBR
                                                                                                                            subst hBindBR
                                                                                                                            have hnmSOut :
                                                                                                                                mentionsVar s
                                                                                                                                  outerBody =
                                                                                                                                false :=
                                                                                                                              mentionsVar_false_of_selectArm_nil
                                                                                                                                (by
                                                                                                                                  simp [mentionsVar] at hnmS
                                                                                                                                  exact hnmS.2)
                                                                                                                                hselOut
                                                                                                                            have hInner :
                                                                                                                                ROMEvalExprWith
                                                                                                                                  program.enums rom
                                                                                                                                  calls env
                                                                                                                                  (.letValue
                                                                                                                                    (.tuple [.bind s])
                                                                                                                                    (.tuple [arg])
                                                                                                                                    (.matchValue x
                                                                                                                                      innerArms))
                                                                                                                                  (.tuple [vTag, v1, v2]) :=
                                                                                                                              .letValue
                                                                                                                                (bindings := [(s, vs)])
                                                                                                                                (.tuple (.cons hArg .nil))
                                                                                                                                (by simp [Pattern.bindings,
                                                                                                                                  Pattern.bindingsList])
                                                                                                                                (.matchValue hxEval hselIn
                                                                                                                                  (.tuple (.cons
                                                                                                                                    (exprToConstValue_eval hv)
                                                                                                                                    (.cons he1
                                                                                                                                      (.cons he2 .nil)))))
                                                                                                                            have hOuter' :=
                                                                                                                              eval_env_congr (by simpa using hOuter)
                                                                                                                                (envAgreeOn_tuple3_fused_with_s (vTag := vTag)
                                                                                                                                  hhb hhr hbr hnm hnmSOut
                                                                                                                                  fun name hnb hnr hm =>
                                                                                                                                    patBindsName_false_find?_none
                                                                                                                                      hpm
                                                                                                                                      (patNoCapture_not_binds
                                                                                                                                        hnc hnb hnr hm))
                                                                                                                            exact .letValue
                                                                                                                              (bindings :=
                                                                                                                                [(h, vTag), (b, v1), (r, v2)])
                                                                                                                              hInner
                                                                                                                              (by simp [Pattern.bindings,
                                                                                                                                Pattern.bindingsList])
                                                                                                                              (.matchValue
                                                                                                                                (.var (by simp))
                                                                                                                                hselOut
                                                                                                                                (by simpa using hOuter'))
                                                                              · exact heval
  | bind b =>
      cases val with
      | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
        binary | assertEq | ptrEq | call => exact heval
      | matchValue x innerArms =>
          cases body with
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call => exact heval
          | matchValue scrutOut outerArms =>
              cases scrutOut with
              | literal | tuple | construct | project | letValue | store | load | hint | neg |
                binary | assertEq | ptrEq | call | matchValue => exact heval
              | var b' =>
                  dsimp only at heval
                  split at heval
                  · rename_i hbeq
                    have hbEq : b = b' := beq_iff_eq.mp hbeq
                    subst hbEq
                    cases hf : fuseArms (some b) innerArms outerArms with
                    | none => simp only [hf] at heval; exact heval
                    | some fused =>
                        simp only [hf] at heval
                        unfold inferType at ht
                        obtain ⟨bTy, hvalT, hrest⟩ := except_bind_ok.mp ht
                        obtain ⟨bs, hcp, hbodyT⟩ := except_bind_ok.mp hrest
                        have hbsEq : bs = [(b, bTy)] := by
                          simpa [checkPattern, patternTypes, findDuplicate,
                            bind, Except.bind, pure, Except.pure] using hcp.symm
                        subst hbsEq
                        simp only [List.cons_append, List.nil_append] at hbodyT
                        obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hvalT
                        obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbodyT
                        have hbTyEq : bTy = bTy' := by
                          simpa [inferType, pure, Except.pure] using hvarT
                        subst hbTyEq
                        obtain ⟨_, hrel⟩ := fuseArms_spec hf
                        have hFusedNe : fused ≠ [] := by
                          cases hrel with
                          | nil => exact absurd rfl hInNe
                          | cons => exact List.cons_ne_nil _ _
                        have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
                        have hFusedT : inferType program caller (environmentTypes env)
                            (.matchValue x fused) = .ok ty :=
                          matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
                        have h1 := simplifySingleArm_sound htypedCalls hrom henv
                          (collapseFallthroughArms_inferType hFusedT) heval
                        cases h1 with
                        | matchValue hxEval hselCol hbodyEval =>
                            obtain ⟨hvxty, hvxwf⟩ := hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
                            rw [collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact hFusedCa) hvxwf]
                              at hselCol
                            obtain ⟨rfl, inBody, v, hselIn, hv, hselOut, hnm⟩ :=
                              selectArm_of_fuseRel_fwd hrel hselCol
                            have hInner : ROMEvalExprWith program.enums rom calls env
                                (.matchValue x innerArms) v :=
                              .matchValue hxEval hselIn (exprToConstValue_eval hv)
                            have hbodyEval' : ROMEvalExprWith program.enums rom calls
                                ((b, v) :: env) _ res :=
                              eval_env_congr hbodyEval (EnvAgreeOn.cons_of_not_mentions (hnm b rfl))
                            exact .letValue (bindings := [(b, v)]) hInner
                              (by simp [Pattern.bindings])
                              (.matchValue (.var (by simp)) hselOut (by simpa using hbodyEval'))
                  · exact heval

private theorem simplifyLet_complete_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {pat : Pattern F} {val body : Expr F}
    {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.letValue pat val body) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env (.letValue pat val body) res) :
    ROMEvalExprWith program.enums rom calls env
      (simplifyLetWith program.enums.findEnum? pat val body) res := by
  unfold simplifyLetWith
  cases pat with
  | wildcard | literal _ | construct _ _ _ => exact heval
  | tuple ps =>
      cases ps with
      | nil => exact heval
      | cons p0 ps1 =>
          cases p0 with
          | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
          | bind h =>
              cases ps1 with
              | nil => exact heval
              | cons p1 ps2 =>
                  cases p1 with
                  | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
                  | bind b =>
                      cases ps2 with
                      | nil => exact heval
                      | cons p2 ps3 =>
                          cases p2 with
                          | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
                          | bind r =>
                              cases ps3 with
                              | cons _ _ => exact heval
                              | nil =>
                                  cases val with
                                  | literal | var | tuple | construct | project | store |
                                    load | hint | neg | binary | assertEq | ptrEq | call =>
                                      exact heval
                                  | matchValue x innerArms =>
                                      cases body with
                                      | literal | var | tuple | construct | project | letValue |
                                        store | load | hint | neg | binary | assertEq | ptrEq |
                                        call => exact heval
                                      | matchValue scrutOut outerArms =>
                                          cases scrutOut with
                                          | literal | tuple | construct | project | letValue |
                                            store | load | hint | neg | binary | assertEq | ptrEq |
                                            call | matchValue => exact heval
                                          | var h' =>
                                              dsimp only
                                              split
                                              · rename_i hheq
                                                have hhEq : h = h' := beq_iff_eq.mp hheq
                                                subst hhEq
                                                cases hf : fuseTuple3Arms h b r innerArms outerArms with
                                                | none => exact heval
                                                | some fused =>
                                                    obtain ⟨_, hhb, hhr, hbr, hrel⟩ :=
                                                      fuseTuple3Arms_spec hf
                                                    cases heval with
                                                    | letValue hInner hBindHBR hOuter =>
                                                        cases hInner with
                                                        | matchValue hxEval hselIn hTup =>
                                                            obtain ⟨p, eTag, e1, e2, vTag, outerBody,
                                                              rfl, hpm, hselFused, hv, hselOut',
                                                              hnm, hnc⟩ :=
                                                              selectArm_of_fuseTuple3Rel_bwd
                                                                hrel hselIn
                                                            cases hTup with
                                                            | tuple hItems =>
                                                                cases hItems with
                                                                | cons heTag hItems1 =>
                                                                    cases hItems1 with
                                                                    | cons he1 hItems2 =>
                                                                        cases hItems2 with
                                                                        | cons he2 hItems3 =>
                                                                            cases hItems3 with
                                                                            | nil =>
                                                                                rename_i _ v1 v2
                                                                                have hvEq :=
                                                                                  exprToConstValue_eval_det
                                                                                    hv heTag
                                                                                subst hvEq
                                                                                simp only
                                                                                  [Pattern.bindings,
                                                                                    Pattern.bindingsList,
                                                                                    bind, Option.bind,
                                                                                    Option.pure_def,
                                                                                    List.cons_append,
                                                                                    List.nil_append,
                                                                                    Option.some.injEq] at hBindHBR
                                                                                subst hBindHBR
                                                                                cases hOuter with
                                                                                | matchValue hVar hselOut
                                                                                    hOuterBody =>
                                                                                    cases hVar with
                                                                                    | var hlookup =>
                                                                                        simp only
                                                                                          [List.cons_append,
                                                                                            List.nil_append,
                                                                                            List.find?_cons,
                                                                                            beq_self_eq_true,
                                                                                            Option.some.injEq,
                                                                                            Prod.mk.injEq] at hlookup
                                                                                        rcases hlookup with
                                                                                          ⟨_, rfl⟩
                                                                                        rw [hselOut'] at hselOut
                                                                                        simp only
                                                                                          [Option.some.injEq,
                                                                                            Prod.mk.injEq] at hselOut
                                                                                        rcases hselOut with
                                                                                          ⟨rfl, rfl⟩
                                                                                        have hOuterBody' :=
                                                                                          eval_env_congr
                                                                                            (by simpa using hOuterBody)
                                                                                            (envAgreeOn_tuple3_fused
                                                                                              hhb hhr hbr hnm
                                                                                              fun name hnb hnr hm =>
                                                                                                patBindsName_false_find?_none
                                                                                                  hpm
                                                                                                  (patNoCapture_not_binds
                                                                                                    hnc hnb hnr hm)).symm
                                                                                        exact .matchValue
                                                                                          hxEval hselFused
                                                                                          (.letValue
                                                                                            (bindings := [(b, v1), (r, v2)])
                                                                                            (.tuple (.cons he1
                                                                                              (.cons he2 .nil)))
                                                                                            (by simp [Pattern.bindings,
                                                                                              Pattern.bindingsList])
                                                                                            (by simpa using hOuterBody'))
                                              · exact heval
                                  | letValue p0 v0 inner =>
                                      cases p0 with
                                      | wildcard | literal _ | bind _ | construct _ _ _ => exact heval
                                      | tuple p0s =>
                                          cases p0s with
                                          | nil => exact heval
                                          | cons p00 p0r =>
                                              cases p00 with
                                              | wildcard | literal _ | tuple _ | construct _ _ _ =>
                                                  exact heval
                                              | bind s =>
                                                  cases p0r with
                                                  | cons _ _ => exact heval
                                                  | nil =>
                                                      cases v0 with
                                                      | literal | var | construct | project |
                                                        letValue | store | load | hint | neg |
                                                        binary | assertEq | ptrEq | call |
                                                        matchValue => exact heval
                                                      | tuple v0s =>
                                                          cases v0s with
                                                          | nil => exact heval
                                                          | cons arg v0r =>
                                                              cases v0r with
                                                              | cons _ _ => exact heval
                                                              | nil =>
                                                                  cases inner with
                                                                  | literal | var | tuple |
                                                                    construct | project | letValue |
                                                                    store | load | hint | neg |
                                                                    binary | assertEq | ptrEq |
                                                                    call => exact heval
                                                                  | matchValue x innerArms =>
                                                                      cases body with
                                                                      | literal | var | tuple |
                                                                        construct | project |
                                                                        letValue | store | load |
                                                                        hint | neg | binary |
                                                                        assertEq | ptrEq | call =>
                                                                          exact heval
                                                                      | matchValue scrutOut outerArms =>
                                                                          cases scrutOut with
                                                                          | literal | tuple |
                                                                            construct | project |
                                                                            letValue | store |
                                                                            load | hint | neg |
                                                                            binary | assertEq |
                                                                            ptrEq | call |
                                                                            matchValue => exact heval
                                                                          | var h' =>
                                                                              dsimp only
                                                                              split
                                                                              · rename_i hcond
                                                                                simp only [Bool.and_eq_true,
                                                                                  beq_iff_eq, bne_iff_ne,
                                                                                  Bool.not_eq_true'] at hcond
                                                                                rcases hcond with
                                                                                  ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, hnmS⟩
                                                                                cases hf : fuseTuple3Arms h b r
                                                                                  innerArms outerArms with
                                                                                | none => exact heval
                                                                                | some fused =>
                                                                                    obtain ⟨_, hhb, hhr, hbr,
                                                                                      hrel⟩ :=
                                                                                      fuseTuple3Arms_spec hf
                                                                                    cases heval with
                                                                                    | letValue hInner hBindHBR
                                                                                        hOuter =>
                                                                                        cases hInner with
                                                                                        | letValue hArgTup hBindS
                                                                                            hMatchIn =>
                                                                                            cases hArgTup with
                                                                                            | tuple hArgItems =>
                                                                                                cases hArgItems with
                                                                                                | cons hArg hArgNil =>
                                                                                                    cases hArgNil with
                                                                                                    | nil =>
                                                                                                        rename_i vs
                                                                                                        simp only
                                                                                                          [Pattern.bindings,
                                                                                                            Pattern.bindingsList,
                                                                                                            bind, Option.bind,
                                                                                                            Option.pure_def,
                                                                                                            List.cons_append,
                                                                                                            List.nil_append,
                                                                                                            Option.some.injEq] at hBindS
                                                                                                        subst hBindS
                                                                                                        cases hMatchIn with
                                                                                                        | matchValue hxEval
                                                                                                            hselIn hTup =>
                                                                                                            obtain ⟨p, eTag, e1, e2,
                                                                                                              vTag, outerBody, rfl,
                                                                                                              hpm, hselFused, hv,
                                                                                                              hselOut', hnm, hnc⟩ :=
                                                                                                              selectArm_of_fuseTuple3Rel_bwd
                                                                                                                hrel hselIn
                                                                                                            cases hTup with
                                                                                                            | tuple hItems =>
                                                                                                                cases hItems with
                                                                                                                | cons heTag hItems1 =>
                                                                                                                    cases hItems1 with
                                                                                                                    | cons he1 hItems2 =>
                                                                                                                        cases hItems2 with
                                                                                                                        | cons he2 hItems3 =>
                                                                                                                            cases hItems3 with
                                                                                                                            | nil =>
                                                                                                                                rename_i _ v1 v2
                                                                                                                                have hvEq :=
                                                                                                                                  exprToConstValue_eval_det
                                                                                                                                    hv heTag
                                                                                                                                subst hvEq
                                                                                                                                simp only
                                                                                                                                  [Pattern.bindings,
                                                                                                                                    Pattern.bindingsList,
                                                                                                                                    bind, Option.bind,
                                                                                                                                    Option.pure_def,
                                                                                                                                    List.cons_append,
                                                                                                                                    List.nil_append,
                                                                                                                                    Option.some.injEq] at hBindHBR
                                                                                                                                subst hBindHBR
                                                                                                                                cases hOuter with
                                                                                                                                | matchValue hVar hselOut
                                                                                                                                    hOuterBody =>
                                                                                                                                    cases hVar with
                                                                                                                                    | var hlookup =>
                                                                                                                                        simp only
                                                                                                                                          [List.cons_append,
                                                                                                                                            List.nil_append,
                                                                                                                                            List.find?_cons,
                                                                                                                                            beq_self_eq_true,
                                                                                                                                            Option.some.injEq,
                                                                                                                                            Prod.mk.injEq] at hlookup
                                                                                                                                        rcases hlookup with
                                                                                                                                          ⟨_, rfl⟩
                                                                                                                                        rw [hselOut'] at hselOut
                                                                                                                                        simp only
                                                                                                                                          [Option.some.injEq,
                                                                                                                                            Prod.mk.injEq] at hselOut
                                                                                                                                        rcases hselOut with
                                                                                                                                          ⟨rfl, rfl⟩
                                                                                                                                        have hnmSOut :
                                                                                                                                            mentionsVar s
                                                                                                                                              outerBody =
                                                                                                                                            false :=
                                                                                                                                          mentionsVar_false_of_selectArm_nil
                                                                                                                                            (by
                                                                                                                                              simp [mentionsVar] at hnmS
                                                                                                                                              exact hnmS.2)
                                                                                                                                            hselOut'
                                                                                                                                        have hOuterBody' :=
                                                                                                                                          eval_env_congr
                                                                                                                                            (by simpa using hOuterBody)
                                                                                                                                            (envAgreeOn_tuple3_fused_with_s
                                                                                                                                              (vs := vs)
                                                                                                                                              hhb hhr hbr hnm hnmSOut
                                                                                                                                              fun name hnb hnr hm =>
                                                                                                                                                patBindsName_false_find?_none
                                                                                                                                                  hpm
                                                                                                                                                  (patNoCapture_not_binds
                                                                                                                                                    hnc hnb hnr hm)).symm
                                                                                                                                        exact .letValue
                                                                                                                                          (bindings := [(s, vs)])
                                                                                                                                          (.tuple (.cons hArg .nil))
                                                                                                                                          (by simp [Pattern.bindings,
                                                                                                                                            Pattern.bindingsList])
                                                                                                                                          (.matchValue hxEval hselFused
                                                                                                                                            (.letValue
                                                                                                                                              (bindings := [(b, v1), (r, v2)])
                                                                                                                                              (.tuple (.cons he1
                                                                                                                                                (.cons he2 .nil)))
                                                                                                                                              (by simp [Pattern.bindings,
                                                                                                                                                Pattern.bindingsList])
                                                                                                                                              (by simpa using hOuterBody')))
                                                                              · exact heval
  | bind b =>
      cases val with
      | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
        binary | assertEq | ptrEq | call => exact heval
      | matchValue x innerArms =>
          cases body with
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call => exact heval
          | matchValue scrutOut outerArms =>
              cases scrutOut with
              | literal | tuple | construct | project | letValue | store | load | hint | neg |
                binary | assertEq | ptrEq | call | matchValue => exact heval
              | var b' =>
                  dsimp only
                  split
                  · rename_i hbeq
                    have hbEq : b = b' := beq_iff_eq.mp hbeq
                    subst hbEq
                    cases hf : fuseArms (some b) innerArms outerArms with
                    | none => exact heval
                    | some fused =>
                        unfold inferType at ht
                        obtain ⟨bTy, hvalT, hrest⟩ := except_bind_ok.mp ht
                        obtain ⟨bs, hcp, hbodyT⟩ := except_bind_ok.mp hrest
                        have hbsEq : bs = [(b, bTy)] := by
                          simpa [checkPattern, patternTypes, findDuplicate,
                            bind, Except.bind, pure, Except.pure] using hcp.symm
                        subst hbsEq
                        simp only [List.cons_append, List.nil_append] at hbodyT
                        obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hvalT
                        obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbodyT
                        have hbTyEq : bTy = bTy' := by
                          simpa [inferType, pure, Except.pure] using hvarT
                        subst hbTyEq
                        obtain ⟨_, hrel⟩ := fuseArms_spec hf
                        have hFusedNe : fused ≠ [] := by
                          cases hrel with
                          | nil => exact absurd rfl hInNe
                          | cons => exact List.cons_ne_nil _ _
                        have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
                        have hFusedT : inferType program caller (environmentTypes env)
                            (.matchValue x fused) = .ok ty :=
                          matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
                        apply simplifySingleArm_complete htypedCalls hrom henv
                          (collapseFallthroughArms_inferType hFusedT)
                        cases heval with
                        | letValue hInner hBind hOuter =>
                            simp only [Pattern.bindings, Option.some.injEq] at hBind
                            subst hBind
                            cases hInner with
                            | matchValue hxEval hselIn hcEval =>
                                obtain ⟨rfl, outBody, v, hselFused, hv, hselOut', hnm⟩ :=
                                  selectArm_of_fuseRel_bwd hrel hselIn
                                have hveq := exprToConstValue_eval_det hv hcEval
                                subst hveq
                                cases hOuter with
                                | matchValue hVar hselOut hBodyEval =>
                                    cases hVar with
                                    | var hlookup =>
                                        simp only [List.cons_append, List.nil_append,
                                          List.find?_cons, beq_self_eq_true, Option.some.injEq,
                                          Prod.mk.injEq] at hlookup
                                        rcases hlookup with ⟨_, rfl⟩
                                        rw [hselOut'] at hselOut
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hselOut
                                        rcases hselOut with ⟨rfl, rfl⟩
                                        have hBodyEval' : ROMEvalExprWith program.enums rom calls
                                            env outBody res :=
                                          eval_env_congr hBodyEval
                                            (EnvAgreeOn.cons_of_not_mentions (hnm b rfl)).symm
                                        obtain ⟨hvxty, hvxwf⟩ :=
                                          hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
                                        rw [← collapseFallthroughArms_selectArm_eq
                                          (by rw [hvxty]; exact hFusedCa) hvxwf] at hselFused
                                        exact .matchValue hxEval hselFused hBodyEval'
                  · exact heval

mutual
  /-- Soundness of `simplify`: any evaluation of `simplify decls expr` produces an evaluation
  of `expr` in `env`. -/
  theorem simplify_sound [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {expr : Expr F} {env : Environment F} {caller : String} {ty : Ty} {res : Value F}
      (henv : env.WellFormed program.enums)
      (ht : inferType program caller (environmentTypes env) expr = .ok ty)
      (heval : ROMEvalExprWith program.enums rom calls env (simplify program.enums expr) res) :
      ROMEvalExprWith program.enums rom calls env expr res := by
    cases expr with
    | literal _ | var _ => simpa [simplify, simplifyWith] using heval
    | tuple items =>
        simp only [inferType] at ht
        obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | tuple hargs => exact .tuple (simplifyList_sound htypedCalls hrom henv hts hargs)
    | construct e c args =>
        cases hfc : program.enums.findConstructor? e c with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at heval
              cases heval with
              | construct hargs => exact .construct (simplifyList_sound htypedCalls hrom henv hts hargs)
    | project v idx =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | project hval hproj => exact .project (simplify_sound htypedCalls hrom henv hv hval) hproj
    | letValue pat val body =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        obtain ⟨bs, hcp, hb⟩ := except_bind_ok.mp hrest
        have hletT : inferType program caller (environmentTypes env)
            (.letValue pat (simplify program.enums val) (simplify program.enums body)) = .ok ty := by
          simp [inferType, simplify_inferType hv, hcp, simplify_inferType hb,
            bind, Except.bind]
        simp only [simplify, simplifyWith] at heval
        have hstep := simplifyLet_sound_step htypedCalls hrom henv hletT heval
        cases hstep with
        | letValue hval' hmatch hbody' =>
            have hval := simplify_sound htypedCalls hrom henv hv hval'
            obtain ⟨hvty, hvwf⟩ := hval.wellTyped htypedCalls hrom henv caller vt hv
            have hbsTys := patternTypes_bindings (caller := caller)
              (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
            have hbody := simplify_sound htypedCalls hrom
              (Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩)
              (by simpa only [environmentTypes_append, hbsTys] using hb) hbody'
            exact .letValue hval hmatch hbody
    | store v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | store hval hcell => exact .store (simplify_sound htypedCalls hrom henv hv hval) hcell
    | load p =>
        simp only [inferType] at ht
        obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | load hptr hcell hty => exact .load (simplify_sound htypedCalls hrom henv hp hptr) hcell hty
    | hint ty' key ch =>
        simp only [inferType] at ht
        obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | hint hkey hty => exact .hint (simplify_sound htypedCalls hrom henv hk hkey) hty
    | neg v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | neg hval hop => exact .neg (simplify_sound htypedCalls hrom henv hv hval) hop
    | binary op l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | binary hl' hr' hop =>
            exact .binary (simplify_sound htypedCalls hrom henv hl hl')
              (simplify_sound htypedCalls hrom henv hr hr') hop
    | assertEq a l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | assertEq hl' hr' hop =>
            exact .assertEq (simplify_sound htypedCalls hrom henv hl hl')
              (simplify_sound htypedCalls hrom henv hr hr') hop
    | ptrEq l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        cases lt with
        | field | tuple _ | enum _ => simp at h1
        | ptr target =>
            obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
            simp only [simplify, simplifyWith] at heval
            cases heval with
            | ptrEq hl' hr' =>
                exact .ptrEq (simplify_sound htypedCalls hrom henv hl hl')
                  (simplify_sound htypedCalls hrom henv hr hr')
    | call name args =>
        cases hfs : program.findSignature? name with
        | none => simp [inferType, hfs] at ht
        | some sig =>
            simp only [inferType, hfs] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at heval
              cases heval with
              | call hargs hcallee =>
                  exact .call (simplifyList_sound htypedCalls hrom henv hts hargs) hcallee
    | matchValue scrut arms =>
        obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
        have hne' : simplifyArmsWith program.enums.findEnum? arms ≠ [] := by
          cases arms with
          | nil => exact absurd rfl hne
          | cons a rest => rcases a with ⟨p, b⟩; simp [simplifyArmsWith]
        have hmidT : inferType program caller (environmentTypes env)
            (.matchValue (simplify program.enums scrut)
              (simplifyArmsWith program.enums.findEnum? arms)) = .ok ty :=
          matchValue_inferType_iff.mpr
            ⟨hne', sty, simplify_inferType hscrutT, simplifyArms_checkArms hca⟩
        simp only [simplify, simplifyWith] at heval
        have hstep := simplifyMatch_sound_step htypedCalls hrom henv hmidT heval
        cases hstep with
        | matchValue hscrut' hsel' hbody' =>
            have hscrut := simplify_sound htypedCalls hrom henv hscrutT hscrut'
            obtain ⟨body, hsel, rfl⟩ := selectArm_simplifyArms_fwd hsel'
            obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
            have hbodyT := checkArms_selected (by rw [hvty]; exact hca) hvwf hsel
            have hwfExt := Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvwf hsel, henv⟩
            have hbody := simplifyArms_body_sound htypedCalls hrom hwfExt hbodyT hsel hbody'
            exact .matchValue hscrut hsel hbody
  termination_by sizeOf expr

  theorem simplifyList_sound [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {exprs : List (Expr F)} {env : Environment F} {caller : String} {tys : List Ty}
      {vals : List (Value F)}
      (henv : env.WellFormed program.enums)
      (ht : inferTypes program caller (environmentTypes env) exprs = .ok tys)
      (heval : ROMEvalArgsWith program.enums rom calls env
        (simplifyListWith program.enums.findEnum? exprs) vals) :
      ROMEvalArgsWith program.enums rom calls env exprs vals := by
    cases exprs with
    | nil => simp only [simplifyListWith] at heval; cases heval; exact .nil
    | cons e es =>
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
        obtain ⟨ts, ht₂, _⟩ := except_bind_ok.mp h1
        simp only [simplifyListWith] at heval
        cases heval with
        | cons hhead htail =>
            exact .cons (simplify_sound htypedCalls hrom henv ht₁ hhead)
              (simplifyList_sound htypedCalls hrom henv ht₂ htail)
  termination_by sizeOf exprs

  private theorem simplifyArms_body_sound [Field F] [DecidableEq F] {program : Program F}
      {rom : ROM F} {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {arms : List (Pattern F × Expr F)} {v : Value F} {bs env : Environment F}
      {body : Expr F} {caller : String} {ty : Ty} {res : Value F}
      (henv : (bs ++ env).WellFormed program.enums)
      (ht : inferType program caller (environmentTypes bs ++ environmentTypes env) body = .ok ty)
      (hsel : selectArm v arms = some (bs, body))
      (heval : ROMEvalExprWith program.enums rom calls (bs ++ env)
        (simplify program.enums body) res) :
      ROMEvalExprWith program.enums rom calls (bs ++ env) body res := by
    match arms with
    | [] => simp [selectArm] at hsel
    | (p, b) :: rest =>
        cases hm : p.bindings v with
        | some bs' =>
            simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
            rcases hsel with ⟨rfl, rfl⟩
            exact simplify_sound htypedCalls hrom henv (by simpa [environmentTypes_append] using ht)
              heval
        | none =>
            exact simplifyArms_body_sound htypedCalls hrom henv ht
              (by simpa [selectArm, hm] using hsel) heval
  termination_by sizeOf arms
end

mutual
  /-- Completeness of `simplify`: any evaluation of `expr` produces an evaluation of
  `simplify decls expr` in `env`. -/
  theorem simplify_complete [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {expr : Expr F} {env : Environment F} {caller : String} {ty : Ty} {res : Value F}
      (henv : env.WellFormed program.enums)
      (ht : inferType program caller (environmentTypes env) expr = .ok ty)
      (heval : ROMEvalExprWith program.enums rom calls env expr res) :
      ROMEvalExprWith program.enums rom calls env (simplify program.enums expr) res := by
    cases expr with
    | literal _ | var _ => simpa [simplify, simplifyWith] using heval
    | tuple items =>
        simp only [inferType] at ht
        obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | tuple hargs => exact .tuple (simplifyList_complete htypedCalls hrom henv hts hargs)
    | construct e c args =>
        cases hfc : program.enums.findConstructor? e c with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith]
              cases heval with
              | construct hargs =>
                  exact .construct (simplifyList_complete htypedCalls hrom henv hts hargs)
    | project v idx =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | project hval hproj =>
            exact .project (simplify_complete htypedCalls hrom henv hv hval) hproj
    | letValue pat val body =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        obtain ⟨bs, hcp, hb⟩ := except_bind_ok.mp hrest
        have hletT : inferType program caller (environmentTypes env)
            (.letValue pat (simplify program.enums val) (simplify program.enums body)) = .ok ty := by
          simp [inferType, simplify_inferType hv, hcp, simplify_inferType hb,
            bind, Except.bind]
        simp only [simplify, simplifyWith]
        apply simplifyLet_complete_step htypedCalls hrom henv hletT
        cases heval with
        | letValue hval hmatch hbody =>
            have hval' := simplify_complete htypedCalls hrom henv hv hval
            obtain ⟨hvty, hvwf⟩ := hval.wellTyped htypedCalls hrom henv caller vt hv
            have hbsTys := patternTypes_bindings (caller := caller)
              (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
            have hbody' := simplify_complete htypedCalls hrom
              (Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩)
              (by simpa only [environmentTypes_append, hbsTys] using hb) hbody
            exact .letValue hval' hmatch hbody'
    | store v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | store hval hcell => exact .store (simplify_complete htypedCalls hrom henv hv hval) hcell
    | load p =>
        simp only [inferType] at ht
        obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | load hptr hcell hty =>
            exact .load (simplify_complete htypedCalls hrom henv hp hptr) hcell hty
    | hint ty' key ch =>
        simp only [inferType] at ht
        obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | hint hkey hty => exact .hint (simplify_complete htypedCalls hrom henv hk hkey) hty
    | neg v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | neg hval hop => exact .neg (simplify_complete htypedCalls hrom henv hv hval) hop
    | binary op l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
        simp only [simplify, simplifyWith]
        cases heval with
        | binary hl' hr' hop =>
            exact .binary (simplify_complete htypedCalls hrom henv hl hl')
              (simplify_complete htypedCalls hrom henv hr hr') hop
    | assertEq a l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
        simp only [simplify, simplifyWith]
        cases heval with
        | assertEq hl' hr' hop =>
            exact .assertEq (simplify_complete htypedCalls hrom henv hl hl')
              (simplify_complete htypedCalls hrom henv hr hr') hop
    | ptrEq l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        cases lt with
        | field | tuple _ | enum _ => simp at h1
        | ptr target =>
            obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
            simp only [simplify, simplifyWith]
            cases heval with
            | ptrEq hl' hr' =>
                exact .ptrEq (simplify_complete htypedCalls hrom henv hl hl')
                  (simplify_complete htypedCalls hrom henv hr hr')
    | call name args =>
        cases hfs : program.findSignature? name with
        | none => simp [inferType, hfs] at ht
        | some sig =>
            simp only [inferType, hfs] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith]
              cases heval with
              | call hargs hcallee =>
                  exact .call (simplifyList_complete htypedCalls hrom henv hts hargs) hcallee
    | matchValue scrut arms =>
        obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
        have hne' : simplifyArmsWith program.enums.findEnum? arms ≠ [] := by
          cases arms with
          | nil => exact absurd rfl hne
          | cons a rest => rcases a with ⟨p, b⟩; simp [simplifyArmsWith]
        have hmidT : inferType program caller (environmentTypes env)
            (.matchValue (simplify program.enums scrut)
              (simplifyArmsWith program.enums.findEnum? arms)) = .ok ty :=
          matchValue_inferType_iff.mpr
            ⟨hne', sty, simplify_inferType hscrutT, simplifyArms_checkArms hca⟩
        simp only [simplify, simplifyWith]
        apply simplifyMatch_complete_step htypedCalls hrom henv hmidT
        cases heval with
        | matchValue hscrut hsel hbody =>
            have hscrut' := simplify_complete htypedCalls hrom henv hscrutT hscrut
            obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
            have hbodyT := checkArms_selected (by rw [hvty]; exact hca) hvwf hsel
            have hwfExt := Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvwf hsel, henv⟩
            have hbody' := simplifyArms_body_complete htypedCalls hrom hwfExt hbodyT hsel hbody
            exact .matchValue hscrut' (selectArm_simplifyArms_bwd hsel) hbody'
  termination_by sizeOf expr

  theorem simplifyList_complete [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {exprs : List (Expr F)} {env : Environment F} {caller : String} {tys : List Ty}
      {vals : List (Value F)}
      (henv : env.WellFormed program.enums)
      (ht : inferTypes program caller (environmentTypes env) exprs = .ok tys)
      (heval : ROMEvalArgsWith program.enums rom calls env exprs vals) :
      ROMEvalArgsWith program.enums rom calls env
        (simplifyListWith program.enums.findEnum? exprs) vals := by
    cases exprs with
    | nil => simp only [simplifyListWith]; cases heval; exact .nil
    | cons e es =>
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
        obtain ⟨ts, ht₂, _⟩ := except_bind_ok.mp h1
        simp only [simplifyListWith]
        cases heval with
        | cons hhead htail =>
            exact .cons (simplify_complete htypedCalls hrom henv ht₁ hhead)
              (simplifyList_complete htypedCalls hrom henv ht₂ htail)
  termination_by sizeOf exprs

  private theorem simplifyArms_body_complete [Field F] [DecidableEq F] {program : Program F}
      {rom : ROM F} {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {arms : List (Pattern F × Expr F)} {v : Value F} {bs env : Environment F}
      {body : Expr F} {caller : String} {ty : Ty} {res : Value F}
      (henv : (bs ++ env).WellFormed program.enums)
      (ht : inferType program caller (environmentTypes bs ++ environmentTypes env) body = .ok ty)
      (hsel : selectArm v arms = some (bs, body))
      (heval : ROMEvalExprWith program.enums rom calls (bs ++ env) body res) :
      ROMEvalExprWith program.enums rom calls (bs ++ env)
        (simplify program.enums body) res := by
    match arms with
    | [] => simp [selectArm] at hsel
    | (p, b) :: rest =>
        cases hm : p.bindings v with
        | some bs' =>
            simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
            rcases hsel with ⟨rfl, rfl⟩
            exact simplify_complete htypedCalls hrom henv
              (by simpa [environmentTypes_append] using ht) heval
        | none =>
            exact simplifyArms_body_complete htypedCalls hrom henv ht
              (by simpa [selectArm, hm] using hsel) heval
  termination_by sizeOf arms
end


end SimplifyExpr
end Aiur.Optimized
