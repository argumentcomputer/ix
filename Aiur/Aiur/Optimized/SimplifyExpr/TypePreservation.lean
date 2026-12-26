import Aiur.Optimized.SimplifyExpr.Defs
import Aiur.TypecheckFacts

namespace Aiur.Optimized
namespace SimplifyExpr

mutual
  theorem patBindingsFree_patternTypes {decls : Declarations} {caller : String}
      {pat : Pattern α} {ty : Ty} {bs : List (String × Ty)}
      (hfree : patBindingsFree pat = true)
      (ht : patternTypes decls caller pat ty = .ok bs) : bs = [] := by
    cases pat with
    | wildcard => simp only [patternTypes, except_pure_ok] at ht; exact ht.symm
    | bind => simp [patBindingsFree] at hfree
    | literal _ =>
        simp only [patternTypes] at ht
        obtain ⟨_, _, hret⟩ := except_bind_ok.mp ht
        exact (except_pure_ok.mp hret).symm
    | tuple ps =>
        cases ty with
        | tuple ts =>
            simp only [patternTypes] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindingsFreeList_patternTypes (by simpa [patBindingsFree] using hfree) ht
        | field | ptr | enum => simp [patternTypes] at ht
    | construct e c ps =>
        simp only [patternTypes] at ht
        obtain ⟨_, _, ht⟩ := except_bind_ok.mp ht
        cases hfc : decls.findConstructor? e c with
        | none => simp [hfc] at ht
        | some defn =>
            simp only [hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindingsFreeList_patternTypes (by simpa [patBindingsFree] using hfree) ht
  termination_by sizeOf pat

  theorem patBindingsFreeList_patternTypes {decls : Declarations} {caller : String}
      {ps : List (Pattern α)} {ts : List Ty} {bs : List (String × Ty)}
      (hfree : patBindingsFreeList ps = true)
      (ht : patternTypesList decls caller ps ts = .ok bs) : bs = [] := by
    cases ps with
    | nil =>
        cases ts with
        | nil => simp only [patternTypesList, except_pure_ok] at ht; exact ht.symm
        | cons => simp [patternTypesList] at ht
    | cons p ps =>
        cases ts with
        | nil => simp [patternTypesList] at ht
        | cons t ts =>
            simp only [patBindingsFreeList, Bool.and_eq_true] at hfree
            simp only [patternTypesList] at ht
            obtain ⟨b₁, h₁, rest⟩ := except_bind_ok.mp ht
            obtain ⟨b₂, h₂, hret⟩ := except_bind_ok.mp rest
            obtain rfl := except_pure_ok.mp hret
            have hb₁ := patBindingsFree_patternTypes hfree.1 h₁
            have hb₂ := patBindingsFreeList_patternTypes hfree.2 h₂
            simp [hb₁, hb₂]
  termination_by sizeOf ps
end

mutual
  theorem patBindsName_mem_patternTypes {decls : Declarations} {caller name : String}
      {pat : Pattern α} {ty : Ty} {bs : List (String × Ty)}
      (ht : patternTypes decls caller pat ty = .ok bs) (hbinds : patBindsName name pat = true) :
      (bs.find? (·.1 == name)).isSome = true := by
    cases pat with
    | wildcard | literal _ => simp [patBindsName] at hbinds
    | bind n =>
        simp only [patBindsName, beq_iff_eq] at hbinds
        subst hbinds
        simp only [patternTypes, except_pure_ok] at ht
        subst ht
        simp
    | tuple ps =>
        cases ty with
        | tuple ts =>
            simp only [patternTypes] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindsNameList_mem_patternTypes ht (by simpa [patBindsName] using hbinds)
        | field | ptr | enum => simp [patternTypes] at ht
    | construct e c ps =>
        simp only [patternTypes] at ht
        obtain ⟨_, _, ht⟩ := except_bind_ok.mp ht
        cases hfc : decls.findConstructor? e c with
        | none => simp [hfc] at ht
        | some defn =>
            simp only [hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindsNameList_mem_patternTypes ht (by simpa [patBindsName] using hbinds)
  termination_by sizeOf pat

  theorem patBindsNameList_mem_patternTypes {decls : Declarations} {caller name : String}
      {ps : List (Pattern α)} {ts : List Ty} {bs : List (String × Ty)}
      (ht : patternTypesList decls caller ps ts = .ok bs)
      (hbinds : patBindsNameList name ps = true) :
      (bs.find? (·.1 == name)).isSome = true := by
    cases ps with
    | nil => simp [patBindsNameList] at hbinds
    | cons p ps =>
        cases ts with
        | nil => simp [patternTypesList] at ht
        | cons t ts =>
            simp only [patBindsNameList, Bool.or_eq_true] at hbinds
            simp only [patternTypesList] at ht
            obtain ⟨b₁, h₁, rest⟩ := except_bind_ok.mp ht
            obtain ⟨b₂, h₂, hret⟩ := except_bind_ok.mp rest
            obtain rfl := except_pure_ok.mp hret
            rw [List.find?_append]
            rcases hbinds with hp | hps
            · have hm := patBindsName_mem_patternTypes h₁ hp
              cases hf : b₁.find? (·.1 == name) <;> simp [hf] at hm ⊢
            · have hm := patBindsNameList_mem_patternTypes h₂ hps
              cases hf : b₁.find? (·.1 == name) with
              | some _ => simp
              | none => simpa using hm
  termination_by sizeOf ps
end

theorem EnvAgreeOn.environmentTypes {expr : Expr F} {env₁ env₂ : Environment F}
    (h : EnvAgreeOn expr env₁ env₂) :
    EnvAgreeOn expr (Aiur.environmentTypes env₁) (Aiur.environmentTypes env₂) := by
  intro name hm
  simp only [Aiur.environmentTypes, List.find?_map, Function.comp_def]
  rw [h name hm]

theorem envAgreeOn_append_of_bindings [DecidableEq F] {pat : Pattern F} {body : Expr F}
    {val : Value F A} {bs env₁ env₂ : Environment F A}
    (hmatch : pat.bindings val = some bs)
    (hparent : ∀ name, patBindsName name pat = false → mentionsVar name body = true →
      env₁.find? (·.1 == name) = env₂.find? (·.1 == name)) :
    EnvAgreeOn body (bs ++ env₁) (bs ++ env₂) := by
  intro name hm
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == name) with
  | some q => simp
  | none =>
      have hnb : patBindsName name pat = false := by
        cases hbn : patBindsName name pat with
        | false => rfl
        | true =>
            have his := patBindsName_mem_bindings hmatch hbn
            simp [hf] at his
      simp [hparent name hnb hm]

private theorem envAgreeOn_append_of_patternTypes {decls : Declarations} {caller : String}
    {pat : Pattern α} {body : Expr α} {ty : Ty} {bs env₁ env₂ : List (String × Ty)}
    (ht : patternTypes decls caller pat ty = .ok bs)
    (hparent : ∀ name, patBindsName name pat = false → mentionsVar name body = true →
      env₁.find? (·.1 == name) = env₂.find? (·.1 == name)) :
    EnvAgreeOn body (bs ++ env₁) (bs ++ env₂) := by
  intro name hm
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == name) with
  | some q => simp
  | none =>
      have hnb : patBindsName name pat = false := by
        cases hbn : patBindsName name pat with
        | false => rfl
        | true =>
            have his := patBindsName_mem_patternTypes ht hbn
            simp [hf] at his
      simp [hparent name hnb hm]

mutual
  theorem inferType_env_congr {program : Program α} {caller : String}
      {locals₁ locals₂ : List (String × Ty)} {expr : Expr α}
      (h : EnvAgreeOn expr locals₁ locals₂) :
      inferType program caller locals₁ expr = inferType program caller locals₂ expr := by
    cases expr with
    | literal _ => simp [inferType]
    | var name =>
        have hfind := h name (by simp [mentionsVar])
        simp [inferType, hfind]
    | tuple items =>
        simp only [inferType]
        rw [inferTypes_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | construct e c args =>
        simp only [inferType]
        cases program.enums.findConstructor? e c with
        | none => rfl
        | some defn =>
            dsimp only
            rw [inferTypes_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | project v idx =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | letValue pat val body =>
        simp only [inferType]
        have hval := inferType_env_congr (program := program) (caller := caller) (expr := val)
          (fun n hn => h n (by simp [mentionsVar, hn]))
        rw [hval]
        cases inferType program caller locals₂ val with
        | error _ => rfl
        | ok vty =>
            simp only [bind, Except.bind]
            cases hcp : checkPattern program.enums caller pat vty with
            | error _ => rfl
            | ok bs =>
                apply inferType_env_congr
                exact envAgreeOn_append_of_patternTypes (checkPattern_types hcp) fun n hnb hmb =>
                  h n (by simp [mentionsVar, hnb, hmb])
    | store v =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | load p =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | hint ty key ch =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | neg v =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | binary op l r =>
        simp only [inferType]
        rw [inferType_env_congr (expr := l) (fun n hn => h n (by simp [mentionsVar, hn])),
          inferType_env_congr (expr := r) (fun n hn => h n (by simp [mentionsVar, hn]))]
    | assertEq a l r =>
        simp only [inferType]
        rw [inferType_env_congr (expr := l) (fun n hn => h n (by simp [mentionsVar, hn])),
          inferType_env_congr (expr := r) (fun n hn => h n (by simp [mentionsVar, hn]))]
    | ptrEq l r =>
        simp only [inferType]
        rw [inferType_env_congr (expr := l) (fun n hn => h n (by simp [mentionsVar, hn])),
          inferType_env_congr (expr := r) (fun n hn => h n (by simp [mentionsVar, hn]))]
    | call name args =>
        simp only [inferType]
        cases program.findSignature? name with
        | none => rfl
        | some sig =>
            dsimp only
            rw [inferTypes_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | matchValue scrut arms =>
        simp only [inferType]
        rw [inferType_env_congr (expr := scrut) (fun n hn => h n (by simp [mentionsVar, hn]))]
        cases arms with
        | nil => cases inferType program caller locals₂ scrut <;> rfl
        | cons arm rest =>
            cases arm with
            | mk pat body =>
                cases inferType program caller locals₂ scrut with
                | error _ => rfl
                | ok sty =>
                    simp only [bind, Except.bind]
                    cases hcp : checkPattern program.enums caller pat sty with
                    | error _ => rfl
                    | ok bs =>
                        dsimp only
                        have hbody := inferType_env_congr (program := program) (caller := caller)
                          (expr := body)
                          (envAgreeOn_append_of_patternTypes (checkPattern_types hcp) fun n hnb hmb =>
                            h n (by simp [mentionsVar, mentionsVarArms, hnb, hmb]))
                        rw [hbody]
                        cases inferType program caller (bs ++ locals₂) body with
                        | error _ => rfl
                        | ok rty =>
                            dsimp only
                            have hrest := checkArms_env_congr (program := program) (caller := caller)
                              (scrutinee := sty) (result := rty) (arms := rest)
                              (fun n hn => h n (by simp [mentionsVar, mentionsVarArms, hn]))
                            rw [hrest]
  termination_by sizeOf expr

  theorem inferTypes_env_congr {program : Program α} {caller : String}
      {locals₁ locals₂ : List (String × Ty)} {exprs : List (Expr α)}
      (h : EnvAgreeOnList exprs locals₁ locals₂) :
      inferTypes program caller locals₁ exprs = inferTypes program caller locals₂ exprs := by
    cases exprs with
    | nil => simp [inferTypes]
    | cons e es =>
        simp only [inferTypes]
        rw [inferType_env_congr (expr := e) (fun n hn => h n (by simp [mentionsVarList, hn])),
          inferTypes_env_congr (exprs := es) (fun n hn => h n (by simp [mentionsVarList, hn]))]
  termination_by sizeOf exprs

  theorem checkArms_env_congr {program : Program α} {caller : String}
      {locals₁ locals₂ : List (String × Ty)} {scrutinee result : Ty}
      {arms : List (Pattern α × Expr α)}
      (h : EnvAgreeOnArms arms locals₁ locals₂) :
      checkArms program caller locals₁ scrutinee result arms =
        checkArms program caller locals₂ scrutinee result arms := by
    cases arms with
    | nil => simp [checkArms]
    | cons arm rest =>
        cases arm with
        | mk pat body =>
            simp only [checkArms]
            cases hcp : checkPattern program.enums caller pat scrutinee with
            | error _ => rfl
            | ok bs =>
                simp only [bind, Except.bind]
                have hbody := inferType_env_congr (program := program) (caller := caller) (expr := body)
                  (envAgreeOn_append_of_patternTypes (checkPattern_types hcp) fun n hnb hmb =>
                    h n (by simp [mentionsVarArms, hnb, hmb]))
                rw [hbody]
                cases inferType program caller (bs ++ locals₂) body with
                | error _ => rfl
                | ok bty =>
                    dsimp only
                    cases requireType caller result bty with
                    | error _ => rfl
                    | ok _ =>
                        dsimp only
                        exact checkArms_env_congr (arms := rest)
                          (fun n hn => h n (by simp [mentionsVarArms, hn]))
  termination_by sizeOf arms
end

mutual
  theorem exprToConstValue_wellTyped {program : Program F} {caller : String}
      {locals : List (String × Ty)} {e : Expr F} {v : Value F} {ty : Ty}
      (h : exprToConstValue e = some v) (ht : inferType program caller locals e = .ok ty) :
      v.type = ty ∧ v.wellFormed program.enums = true := by
    cases e with
    | literal x =>
        simp only [exprToConstValue, Option.some.injEq] at h
        subst h
        simp only [inferType, except_pure_ok] at ht
        subst ht
        exact ⟨by simp [Value.type], by simp⟩
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        simp only [inferType] at ht
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp ht
        obtain rfl := except_pure_ok.mp hret
        obtain ⟨hshape, hwf⟩ := exprListToConstValues_wellTyped hvs hts
        exact ⟨by simp [Value.type, hshape], (Value.wellFormed_tuple _ _).mpr hwf⟩
    | construct ename ctor args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        cases hfc : program.enums.findConstructor? ename ctor with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · rename_i harity
              simp only [pure_bind] at ht
              obtain ⟨ts, hts, rest⟩ := except_bind_ok.mp ht
              obtain ⟨finished, hreq, hret⟩ := except_bind_ok.mp rest
              cases finished
              obtain rfl := except_pure_ok.mp hret
              obtain ⟨hshape, hwf⟩ := exprListToConstValues_wellTyped hvs hts
              have hlen : defn.fields.length = ts.length := by
                have := inferTypes_length hts
                have : args.length = defn.fields.length := by simpa using harity
                omega
              have hcomb := congrArg (fun r : Except CheckError PUnit => r >>= fun _ =>
                (pure () : Except CheckError Unit)) hreq
              have hteq := requireTypes_ok (caller := caller) hlen
                (by simpa only [bind, Except.bind, pure, Except.pure] using hcomb)
              refine ⟨by simp [Value.type], (Value.wellFormed_construct _ _ _ _).mpr ?_⟩
              exact ⟨defn, hfc, hshape.trans hteq.symm, hwf⟩
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_wellTyped {program : Program F} {caller : String}
      {locals : List (String × Ty)} {es : List (Expr F)} {vs : List (Value F)} {ts : List Ty}
      (h : exprListToConstValues es = some vs)
      (ht : inferTypes program caller locals es = .ok ts) :
      vs.map Value.type = ts ∧ ∀ v ∈ vs, v.wellFormed program.enums = true := by
    cases es with
    | nil =>
        simp only [exprListToConstValues, Option.some.injEq] at h
        subst h
        simp only [inferTypes, except_pure_ok] at ht
        subst ht
        exact ⟨rfl, by simp⟩
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, hret⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at hret
        subst hret
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, htrest⟩ := except_bind_ok.mp ht
        obtain ⟨ts', ht₂, htret⟩ := except_bind_ok.mp htrest
        obtain rfl := except_pure_ok.mp htret
        obtain ⟨hvty, hvwf⟩ := exprToConstValue_wellTyped hv ht₁
        obtain ⟨hvsty, hvswf⟩ := exprListToConstValues_wellTyped hvs ht₂
        refine ⟨by simp [hvty, hvsty], ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hvwf
        · exact hvswf u hu'
  termination_by sizeOf es
end

private theorem simplifySingleArm_inferType {program : Program F} {caller : String}
    {locals : List (String × Ty)} {scrutinee : Expr F} {arms : List (Pattern F × Expr F)} {ty : Ty}
    (ht : inferType program caller locals (.matchValue scrutinee arms) = .ok ty) :
    inferType program caller locals (simplifySingleArmWith program.enums.findEnum? scrutinee arms) =
      .ok ty := by
  cases arms with
  | nil => exact ht
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      simp only [inferType] at ht
      obtain ⟨sty, hscrut, hrest⟩ := except_bind_ok.mp ht
      obtain ⟨bs, hcp, hrest⟩ := except_bind_ok.mp hrest
      obtain ⟨rty, hbody, hrest⟩ := except_bind_ok.mp hrest
      obtain ⟨⟨⟩, hca, hret⟩ := except_bind_ok.mp hrest
      obtain rfl := except_pure_ok.mp hret
      have hlet : inferType program caller locals (.letValue pat scrutinee body) = .ok rty := by
        simp [inferType, hscrut, hcp, hbody, bind, Except.bind, pure, Except.pure]
      cases rest with
      | nil => exact hlet
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith]
          split
          · exact hlet
          · simp [inferType, hscrut, hcp, hbody, hca, bind, Except.bind, pure, Except.pure]

theorem nodup_map_filter {α β : Type} {f : α → β} {p : α → Bool} {xs : List α}
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hm
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
        exact h.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hfy⟩)
      · exact ih h.2

theorem checkArms_mem {program : Program F} {caller : String}
    {locals : List (String × Ty)} {sty rty : Ty} {arms : List (Pattern F × Expr F)}
    (h : checkArms program caller locals sty rty arms = .ok ()) :
    ∀ pat body, (pat, body) ∈ arms →
      ∃ bs, checkPattern program.enums caller pat sty = .ok bs ∧
        inferType program caller (bs ++ locals) body = .ok rty := by
  induction arms with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [checkArms] at h
      obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp h
      obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
      obtain ⟨⟨⟩, hreq, hrest⟩ := except_bind_ok.mp h2
      have hbt := requireType_ok hreq
      subst hbt
      intro pat body hm
      rcases List.mem_cons.mp hm with hhead | htail
      · cases hhead; exact ⟨bs, hcp, hb⟩
      · exact ih hrest pat body htail

private theorem checkArms_of_forall {program : Program F} {caller : String}
    {locals : List (String × Ty)} {sty rty : Ty} {arms : List (Pattern F × Expr F)}
    (h : ∀ pat body, (pat, body) ∈ arms →
      ∃ bs, checkPattern program.enums caller pat sty = .ok bs ∧
        inferType program caller (bs ++ locals) body = .ok rty) :
    checkArms program caller locals sty rty arms = .ok () := by
  induction arms with
  | nil => simp [checkArms, pure, Except.pure]
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨bs, hcp, hb⟩ := h p b List.mem_cons_self
      have hrest := ih (fun pat body hm => h pat body (List.mem_cons_of_mem _ hm))
      simp [checkArms, hcp, hb, requireType, hrest, bind, Except.bind, pure, Except.pure]

theorem matchValue_inferType_iff {program : Program F} {caller : String}
    {locals : List (String × Ty)} {scrut : Expr F} {arms : List (Pattern F × Expr F)} {rty : Ty} :
    inferType program caller locals (.matchValue scrut arms) = .ok rty ↔
      arms ≠ [] ∧ ∃ sty, inferType program caller locals scrut = .ok sty ∧
        checkArms program caller locals sty rty arms = .ok () := by
  constructor
  · intro h
    simp only [inferType] at h
    obtain ⟨sty, hscrut, hrest⟩ := except_bind_ok.mp h
    cases arms with
    | nil => simp at hrest
    | cons a rest =>
        rcases a with ⟨p, b⟩
        obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp hrest
        obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
        obtain ⟨⟨⟩, hca, hret⟩ := except_bind_ok.mp h2
        obtain rfl := except_pure_ok.mp hret
        exact ⟨List.cons_ne_nil _ _, sty, hscrut,
          by simp [checkArms, hcp, hb, requireType, hca, bind, Except.bind, pure, Except.pure]⟩
  · rintro ⟨hne, sty, hscrut, hca⟩
    cases arms with
    | nil => exact absurd rfl hne
    | cons a rest =>
        rcases a with ⟨p, b⟩
        simp only [checkArms] at hca
        obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp hca
        obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
        obtain ⟨⟨⟩, hreq, hrest⟩ := except_bind_ok.mp h2
        have hbt := requireType_ok hreq
        subst hbt
        simp [inferType, hscrut, hcp, hb, hrest, bind, Except.bind, pure, Except.pure]

private theorem collapseCaseA_checkArms [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {sty rty : Ty}
    {prefixArms arms : List (Pattern F × Expr F)} {defBody : Expr F}
    (harmeq : arms = prefixArms ++ [(.wildcard, defBody)]) (hne : arms ≠ [])
    (hca : checkArms program caller locals sty rty arms = .ok ()) :
    collapseCaseA prefixArms defBody arms ≠ [] ∧
    checkArms program caller locals sty rty (collapseCaseA prefixArms defBody arms) = .ok () := by
  have hall := checkArms_mem hca
  unfold collapseCaseA
  cases prefixArms with
  | nil => exact ⟨hne, hca⟩
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => exact ⟨hne, hca⟩
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hd : distinctEnumArmCtors enumName ((.construct enumName c₀ ps₀, b₀) :: rest₀) [] with
          | none => exact ⟨hne, hca⟩
          | some seen =>
              dsimp only
              split
              · refine ⟨by simp, checkArms_of_forall ?_⟩
                intro pat body hmem
                rcases List.mem_append.mp hmem with hkept | hwild
                · exact hall pat body
                    (by rw [harmeq]; exact List.mem_append_left _ (List.mem_filter.mp hkept).1)
                · simp only [List.mem_singleton, Prod.mk.injEq] at hwild
                  rcases hwild with ⟨rfl, rfl⟩
                  exact hall .wildcard body (by rw [harmeq]; simp)
              · exact ⟨hne, hca⟩

private theorem collapseCaseB_checkArms [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {sty rty : Ty}
    {arms : List (Pattern F × Expr F)} (hne : arms ≠ [])
    (hca : checkArms program caller locals sty rty arms = .ok ()) :
    collapseCaseB program.enums.findEnum? arms ≠ [] ∧
    checkArms program caller locals sty rty (collapseCaseB program.enums.findEnum? arms) = .ok () := by
  have hall := checkArms_mem hca
  unfold collapseCaseB
  cases arms with
  | nil => exact ⟨hne, hca⟩
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => exact ⟨hne, hca⟩
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hfe : program.enums.findEnum? enumName with
          | none => exact ⟨hne, hca⟩
          | some edecl =>
              cases hd : distinctEnumArmCtors enumName ((.construct enumName c₀ ps₀, b₀) :: rest₀) [] with
              | none => exact ⟨hne, hca⟩
              | some seen =>
                  dsimp only
                  split
                  · cases hpick : pickBestFallthroughBody ((.construct enumName c₀ ps₀, b₀) :: rest₀) with
                    | none => exact ⟨hne, hca⟩
                    | some best =>
                        rcases best with ⟨defBody, count⟩
                        dsimp only
                        split
                        · obtain ⟨pDef, hDefMem, hDefFree, _⟩ :=
                            pickBestFallthroughBody_mem hpick
                          obtain ⟨bsDef, hcpDef, hbDef⟩ := hall pDef defBody hDefMem
                          have hbsDef : bsDef = [] :=
                            patBindingsFree_patternTypes hDefFree (checkPattern_types hcpDef)
                          subst hbsDef
                          refine ⟨by simp, checkArms_of_forall ?_⟩
                          intro pat body hmem
                          rcases List.mem_append.mp hmem with hkept | hwild
                          · exact hall pat body (List.mem_filter.mp hkept).1
                          · simp only [List.mem_singleton, Prod.mk.injEq] at hwild
                            rcases hwild with ⟨rfl, rfl⟩
                            exact ⟨[], by simp [checkPattern, patternTypes, findDuplicate,
                              bind, Except.bind, pure, Except.pure], hbDef⟩
                        · exact ⟨hne, hca⟩
                  · exact ⟨hne, hca⟩

private theorem collapseFallthroughArms_checkArms [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {sty rty : Ty}
    {arms : List (Pattern F × Expr F)} (hne : arms ≠ [])
    (hca : checkArms program caller locals sty rty arms = .ok ()) :
    collapseFallthroughArmsWith program.enums.findEnum? arms ≠ [] ∧
    checkArms program caller locals sty rty
      (collapseFallthroughArmsWith program.enums.findEnum? arms) = .ok () := by
  unfold collapseFallthroughArmsWith
  cases hs : splitLast? arms with
  | none => exact collapseCaseB_checkArms hne hca
  | some pair =>
      rcases pair with ⟨prefixArms, lastPat, defBody⟩
      cases lastPat with
      | wildcard => exact collapseCaseA_checkArms (splitLast?_spec hs) hne hca
      | bind _ | literal _ | tuple _ | construct _ _ _ => exact collapseCaseB_checkArms hne hca

theorem collapseFallthroughArms_inferType [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty}
    (ht : inferType program caller locals (.matchValue scrut arms) = .ok ty) :
    inferType program caller locals
      (.matchValue scrut (collapseFallthroughArmsWith program.enums.findEnum? arms)) = .ok ty := by
  obtain ⟨hne, sty, hscrut, hca⟩ := matchValue_inferType_iff.mp ht
  obtain ⟨hne', hca'⟩ := collapseFallthroughArms_checkArms hne hca
  exact matchValue_inferType_iff.mpr ⟨hne', sty, hscrut, hca'⟩

theorem fuseArms_checkArms [DecidableEq F] {program : Program F} {caller : String}
    {locals : List (String × Ty)} {xTy bTy resTy : Ty}
    {elimVar? : Option String} {innerArms outerArms fusedArms : List (Pattern F × Expr F)}
    (hrel : List.Forall₂ (FuseArmRel elimVar? outerArms) innerArms fusedArms)
    (hIn : checkArms program caller locals xTy bTy innerArms = .ok ())
    (hOut : match elimVar? with
      | none => checkArms program caller locals bTy resTy outerArms = .ok ()
      | some b => checkArms program caller ((b, bTy) :: locals) bTy resTy outerArms = .ok ()) :
    checkArms program caller locals xTy resTy fusedArms = .ok () := by
  have hOut' : (elimVar? = none → checkArms program caller locals bTy resTy outerArms = .ok ()) ∧
      (∀ b, elimVar? = some b → checkArms program caller ((b, bTy) :: locals) bTy resTy outerArms = .ok ()) := by
    cases elimVar? with
    | none => exact ⟨fun _ => hOut, fun _ hc => by cases hc⟩
    | some b => exact ⟨(fun hc => by cases hc), fun b' hb => by cases hb; exact hOut⟩
  clear hOut
  induction hrel with
  | nil => simp [checkArms, pure, Except.pure]
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, hfree, v, hv, houter, hnm⟩
      dsimp only at hpEq hfree hv houter hnm
      subst hpEq
      simp only [checkArms] at hIn
      obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp hIn
      obtain ⟨bt, hb₁, h2⟩ := except_bind_ok.mp h1
      obtain ⟨⟨⟩, hreq, hInRest⟩ := except_bind_ok.mp h2
      have hbt := requireType_ok hreq
      subst hbt
      have hbsNil : bs = [] := patBindingsFree_patternTypes hfree (checkPattern_types hcp)
      subst hbsNil
      simp only [List.nil_append] at hb₁
      obtain ⟨hvty, hvwf⟩ := exprToConstValue_wellTyped hv hb₁
      have houtBody : inferType program caller locals b₂ = .ok resTy := by
        cases hEl : elimVar? with
        | none =>
            have hselT := checkArms_selected (by rw [hvty]; exact hOut'.1 hEl) hvwf houter
            simpa [environmentTypes] using hselT
        | some b =>
            have hselT := checkArms_selected (by rw [hvty]; exact hOut'.2 b hEl) hvwf houter
            simp only [environmentTypes, List.map_nil, List.nil_append] at hselT
            rw [inferType_env_congr (EnvAgreeOn.cons_of_not_mentions (hnm b hEl))]
            exact hselT
      have hrest := ih hInRest
      simp [checkArms, hcp, houtBody, requireType, hrest, bind, Except.bind, pure, Except.pure]

/-! ## 9. Type Preservation (`simplify_inferType`) -/

private theorem simplifyMatch_inferType [DecidableEq F] {program : Program F} {caller : String}
    {locals : List (String × Ty)} {scrut : Expr F} {arms : List (Pattern F × Expr F)} {ty : Ty}
    (ht : inferType program caller locals (.matchValue scrut arms) = .ok ty) :
    inferType program caller locals
      (simplifyMatchWith program.enums.findEnum? scrut arms) = .ok ty := by
  unfold simplifyMatchWith
  dsimp only
  cases scrut with
  | matchValue x innerArms =>
      dsimp only
      cases hf : fuseArms none innerArms arms with
      | none =>
          apply simplifySingleArm_inferType
          apply collapseFallthroughArms_inferType
          exact ht
      | some fused =>
          apply simplifySingleArm_inferType
          apply collapseFallthroughArms_inferType
          obtain ⟨_, bTy, hscrutT, hOutCa⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrutT
          obtain ⟨_, hrel⟩ := fuseArms_spec hf
          have hFusedNe : fused ≠ [] := by
            cases hrel with
            | nil => exact absurd rfl hInNe
            | cons => exact List.cons_ne_nil _ _
          exact matchValue_inferType_iff.mpr
            ⟨hFusedNe, xTy, hxT, fuseArms_checkArms hrel hInCa hOutCa⟩
  | literal | var | tuple | construct | project | letValue | store | load | hint | neg | binary |
    assertEq | ptrEq | call =>
      apply simplifySingleArm_inferType
      apply collapseFallthroughArms_inferType
      exact ht

private theorem simplifyLet_inferType [DecidableEq F] {program : Program F} {caller : String}
    {locals : List (String × Ty)} {pat : Pattern F} {val body : Expr F} {ty : Ty}
    (ht : inferType program caller locals (.letValue pat val body) = .ok ty) :
    inferType program caller locals
      (simplifyLetWith program.enums.findEnum? pat val body) = .ok ty := by
  unfold simplifyLetWith
  cases pat with
  | bind b =>
      cases val with
      | matchValue x innerArms =>
          cases body with
          | matchValue scrutOut outerArms =>
              cases scrutOut with
              | var b' =>
                  dsimp only
                  split
                  · rename_i hbeq
                    have hbEq : b = b' := beq_iff_eq.mp hbeq
                    subst hbEq
                    cases hf : fuseArms (some b) innerArms outerArms with
                    | none => exact ht
                    | some fused =>
                        apply simplifySingleArm_inferType
                        apply collapseFallthroughArms_inferType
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
                        exact matchValue_inferType_iff.mpr
                          ⟨hFusedNe, xTy, hxT, fuseArms_checkArms hrel hInCa hOutCa⟩
                  · exact ht
              | literal | tuple | construct | project | letValue | store | load | hint | neg |
                binary | assertEq | ptrEq | call | matchValue => exact ht
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call => exact ht
      | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
        binary | assertEq | ptrEq | call => exact ht
  | wildcard | literal _ | tuple _ | construct _ _ _ => exact ht

mutual
  theorem simplify_inferType [DecidableEq F] {program : Program F} {caller : String}
      {locals : List (String × Ty)} {expr : Expr F} {ty : Ty}
      (ht : inferType program caller locals expr = .ok ty) :
      inferType program caller locals (simplify program.enums expr) = .ok ty := by
    cases expr with
    | literal _ | var _ => simpa [simplify, simplifyWith] using ht
    | tuple items =>
        simp only [inferType] at ht
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp ht
        obtain rfl := except_pure_ok.mp hret
        simp only [simplify, simplifyWith]
        unfold inferType
        simp [simplifyList_inferTypes hts, bind, Except.bind, pure, Except.pure]
    | construct e c args =>
        cases hfc : program.enums.findConstructor? e c with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · rename_i harity
              simp only [pure_bind] at ht
              obtain ⟨ts, hts, rest⟩ := except_bind_ok.mp ht
              have hlen : (simplifyListWith program.enums.findEnum? args).length = args.length :=
                simplifyList_length args
              have hts' := simplifyList_inferTypes hts
              simp only [simplify, simplifyWith]
              unfold inferType
              simpa [hfc, hlen, harity, hts', bind, Except.bind, pure, Except.pure] using rest
    | project v idx =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? v) = .ok vt :=
          simplify_inferType hv
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hv', bind, Except.bind] using hrest
    | letValue pat val body =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        obtain ⟨bs, hcp, hb⟩ := except_bind_ok.mp hrest
        simp only [simplify, simplifyWith]
        apply simplifyLet_inferType
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? val) = .ok vt :=
          simplify_inferType hv
        have hb' : inferType program caller (bs ++ locals) (simplifyWith program.enums.findEnum? body) = .ok ty :=
          simplify_inferType hb
        unfold inferType
        simp [hv', hcp, hb', bind, Except.bind]
    | store v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hret⟩ := except_bind_ok.mp ht
        obtain rfl := except_pure_ok.mp hret
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? v) = .ok vt :=
          simplify_inferType hv
        simp only [simplify, simplifyWith]
        unfold inferType
        simp [hv', bind, Except.bind, pure, Except.pure]
    | load p =>
        simp only [inferType] at ht
        obtain ⟨pt, hp, hrest⟩ := except_bind_ok.mp ht
        have hp' : inferType program caller locals (simplifyWith program.enums.findEnum? p) = .ok pt :=
          simplify_inferType hp
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hp', bind, Except.bind] using hrest
    | hint ty' key ch =>
        simp only [inferType] at ht
        obtain ⟨kt, hk, hrest⟩ := except_bind_ok.mp ht
        have hk' : inferType program caller locals (simplifyWith program.enums.findEnum? key) = .ok kt :=
          simplify_inferType hk
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hk', bind, Except.bind] using hrest
    | neg v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? v) = .ok vt :=
          simplify_inferType hv
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hv', bind, Except.bind] using hrest
    | binary op l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨⟨⟩, hrl, h2⟩ := except_bind_ok.mp h1
        obtain ⟨rt, hr, h3⟩ := except_bind_ok.mp h2
        have hl' : inferType program caller locals (simplifyWith program.enums.findEnum? l) = .ok lt :=
          simplify_inferType hl
        have hr' : inferType program caller locals (simplifyWith program.enums.findEnum? r) = .ok rt :=
          simplify_inferType hr
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hl', hrl, hr', bind, Except.bind] using h3
    | assertEq a l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨rt, hr, h2⟩ := except_bind_ok.mp h1
        have hl' : inferType program caller locals (simplifyWith program.enums.findEnum? l) = .ok lt :=
          simplify_inferType hl
        have hr' : inferType program caller locals (simplifyWith program.enums.findEnum? r) = .ok rt :=
          simplify_inferType hr
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hl', hr', bind, Except.bind] using h2
    | ptrEq l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        cases lt with
        | field | tuple _ | enum _ => simp at h1
        | ptr target =>
            obtain ⟨rt, hr, h2⟩ := except_bind_ok.mp h1
            have hl' : inferType program caller locals (simplifyWith program.enums.findEnum? l) = .ok (.ptr target) :=
              simplify_inferType hl
            have hr' : inferType program caller locals (simplifyWith program.enums.findEnum? r) = .ok rt :=
              simplify_inferType hr
            simp only [simplify, simplifyWith]
            unfold inferType
            simpa [hl', hr', bind, Except.bind] using h2
    | call name args =>
        cases hfs : program.findSignature? name with
        | none => simp [inferType, hfs] at ht
        | some sig =>
            simp only [inferType, hfs] at ht
            split at ht
            · cases ht
            · rename_i harity
              simp only [pure_bind] at ht
              obtain ⟨ts, hts, rest⟩ := except_bind_ok.mp ht
              have hlen : (simplifyListWith program.enums.findEnum? args).length = args.length :=
                simplifyList_length args
              have hts' := simplifyList_inferTypes hts
              simp only [simplify, simplifyWith]
              unfold inferType
              simpa [hfs, hlen, harity, hts', bind, Except.bind, pure, Except.pure] using rest
    | matchValue scrut arms =>
        obtain ⟨hne, sty, hscrut, hca⟩ := matchValue_inferType_iff.mp ht
        simp only [simplify, simplifyWith]
        apply simplifyMatch_inferType
        have hne' : simplifyArmsWith program.enums.findEnum? arms ≠ [] := by
          cases arms with
          | nil => exact absurd rfl hne
          | cons a rest => rcases a with ⟨p, b⟩; simp [simplifyArmsWith]
        exact matchValue_inferType_iff.mpr
          ⟨hne', sty, simplify_inferType hscrut, simplifyArms_checkArms hca⟩
  termination_by sizeOf expr

  theorem simplifyList_inferTypes [DecidableEq F] {program : Program F} {caller : String}
      {locals : List (String × Ty)} {exprs : List (Expr F)} {tys : List Ty}
      (ht : inferTypes program caller locals exprs = .ok tys) :
      inferTypes program caller locals (simplifyListWith program.enums.findEnum? exprs) = .ok tys := by
    cases exprs with
    | nil => simpa [simplifyListWith] using ht
    | cons e es =>
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
        obtain ⟨ts, ht₂, hret⟩ := except_bind_ok.mp h1
        obtain rfl := except_pure_ok.mp hret
        have he' : inferType program caller locals (simplifyWith program.enums.findEnum? e) = .ok t :=
          simplify_inferType ht₁
        have hes' := simplifyList_inferTypes ht₂
        simp only [simplifyListWith]
        unfold inferTypes
        simp [he', hes', bind, Except.bind, pure, Except.pure]
  termination_by sizeOf exprs

  theorem simplifyArms_checkArms [DecidableEq F] {program : Program F} {caller : String}
      {locals : List (String × Ty)} {sty rty : Ty} {arms : List (Pattern F × Expr F)}
      (ht : checkArms program caller locals sty rty arms = .ok ()) :
      checkArms program caller locals sty rty (simplifyArmsWith program.enums.findEnum? arms) =
        .ok () := by
    match arms with
    | [] => simpa [simplifyArmsWith] using ht
    | (p, b) :: rest =>
        simp only [checkArms] at ht
        obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp ht
        obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
        obtain ⟨⟨⟩, hreq, hrest⟩ := except_bind_ok.mp h2
        have hb' : inferType program caller (bs ++ locals) (simplifyWith program.enums.findEnum? b) = .ok bt :=
          simplify_inferType hb
        have hrest' := simplifyArms_checkArms hrest
        simp only [simplifyArmsWith]
        unfold checkArms
        simp [hcp, hb', hreq, hrest', bind, Except.bind, pure, Except.pure]
  termination_by sizeOf arms

  private theorem simplifyList_length [DecidableEq F] {findEnum : String → Option EnumDecl}
      (exprs : List (Expr F)) : (simplifyListWith findEnum exprs).length = exprs.length := by
    cases exprs with
    | nil => simp [simplifyListWith]
    | cons e es => simp [simplifyListWith, simplifyList_length es]
  termination_by sizeOf exprs
end


end SimplifyExpr
end Aiur.Optimized
