import Aiur.Optimized.SimplifyExpr.Soundness
import Aiur.Semantics.Guard

namespace Aiur.Optimized
namespace SimplifyExpr

private theorem simplifySingleArm_reaches [Field F] [DecidableEq F] {decls : Declarations}
    {rom : ROM F} {calls : CallRelation F} {scrut : Expr F} {arms : List (Pattern F × Expr F)}
    {env env' : Environment F} {sub : Expr F}
    (hr : Reaches decls rom calls env (simplifySingleArmWith decls.findEnum? scrut arms) env' sub) :
    Reaches decls rom calls env (.matchValue scrut arms) env' sub ∧
    (∀ env₁ env₂ : Environment F,
      EnvAgreeOn (simplifySingleArmWith decls.findEnum? scrut arms) env₁ env₂ →
      (sub = scrut ∧ env' = env ∧ EnvAgreeOn scrut env₁ env₂) ∨
      (∃ pat : Pattern F, ∃ bs vx, ROMEvalExprWith decls rom calls env scrut vx ∧
        selectArm vx arms = some (bs, sub) ∧ pat.bindings vx = some bs ∧
        env' = bs ++ env ∧
        EnvAgreeOn sub (bs ++ env₁) (bs ++ env₂))) := by
  cases arms with
  | nil =>
      cases hr with
      | matchScrutinee =>
          exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
            ha n (by simp [simplifySingleArmWith, mentionsVar, hn])⟩⟩
      | matchArm _ hsel => simp [selectArm] at hsel
  | cons a rest =>
      rcases a with ⟨pat, body⟩
      cases rest with
      | nil =>
          simp only [simplifySingleArmWith] at hr ⊢
          cases hr with
          | letValue =>
              exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
                ha n (by simp [mentionsVar, hn])⟩⟩
          | letBody hscrut hmatch =>
              refine ⟨.matchArm hscrut (by simp [selectArm, hmatch]), fun env₁ env₂ ha => Or.inr ?_⟩
              exact ⟨pat, _, _, hscrut, by simp [selectArm, hmatch], hmatch, rfl,
                envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
                  ha n (by simp [mentionsVar, hnb, hmb])⟩
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith] at hr ⊢
          split at hr
          · rename_i hcond
            simp only [hcond, ↓reduceIte]
            cases hr with
            | letValue =>
                exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
                  ha n (by simp [mentionsVar, hn])⟩⟩
            | letBody hscrut hmatch =>
                refine ⟨.matchArm hscrut (by simp [selectArm, hmatch]),
                  fun env₁ env₂ ha => Or.inr ?_⟩
                exact ⟨pat, _, _, hscrut, by simp [selectArm, hmatch], hmatch, rfl,
                  envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
                    ha n (by simp [mentionsVar, hnb, hmb])⟩
          · rename_i hcond
            simp only [hcond, ↓reduceIte]
            cases hr with
            | matchScrutinee =>
                exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
                  ha n (by simp [mentionsVar, hn])⟩⟩
            | matchArm hscrut hsel =>
                rename_i bs vx
                refine ⟨.matchArm hscrut hsel, fun env₁ env₂ ha => Or.inr ?_⟩
                have hfound : ∃ p, (p, sub) ∈ (pat, body) :: a₂ :: rest' ∧ p.bindings vx = some bs := by
                  generalize hL : ((pat, body) :: a₂ :: rest') = L at hsel ⊢
                  clear hL hcond ha hscrut
                  induction L with
                  | nil => simp [selectArm] at hsel
                  | cons x xs ih =>
                      rcases x with ⟨px, bx⟩
                      cases hm : px.bindings vx with
                      | some bs' =>
                          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                          rcases hsel with ⟨rfl, rfl⟩
                          exact ⟨px, List.mem_cons_self, hm⟩
                      | none =>
                          obtain ⟨p', hmem, hm'⟩ := ih (by simpa [selectArm, hm] using hsel)
                          exact ⟨p', List.mem_cons_of_mem _ hmem, hm'⟩
                obtain ⟨p, hmem, hmatch⟩ := hfound
                exact ⟨p, bs, vx, hscrut, hsel, hmatch, rfl,
                  envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
                    ha n (by simp [mentionsVar, mentionsVarArms_of_mem hmem hnb hmb])⟩

/-! ## 11. `CallGuard` Pullback (`pullbackGuard`) & Guard Strengthening -/

private theorem evalArgs_mapCalls [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {c₁ c₂ : CallRelation F} (hsub : ∀ n a r, c₁ n a r → c₂ n a r)
    {env : Environment F} {args : List (Expr F)} {vals : List (Value F)}
    (hargs : ROMEvalArgsWith decls rom c₁ env args vals) :
    ROMEvalArgsWith decls rom c₂ env args vals := by
  match hargs with
  | .nil => exact .nil
  | .cons hd tl => exact .cons (hd.mapCalls hsub) (evalArgs_mapCalls hsub tl)

/-- Restricting a `CallGuard` to a sub-relation `c₁ ⊆ c₂` preserves `holds` and `allowed`. -/
def strengthenGuard [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {c₁ c₂ : CallRelation F} (hsub : ∀ n a r, c₁ n a r → c₂ n a r)
    (guard : CallGuard decls rom c₂) : CallGuard decls rom c₁ where
  holds := guard.holds
  allowed := guard.allowed
  sub := fun h r => by
    apply guard.sub h
    cases r with
    | tuple m => exact .tuple m
    | construct m => exact .construct m
    | project => exact .project
    | letValue => exact .letValue
    | letBody ev hm => exact .letBody (ev.mapCalls hsub) hm
    | store => exact .store
    | load => exact .load
    | hint => exact .hint
    | neg => exact .neg
    | binaryLeft => exact .binaryLeft
    | binaryRight => exact .binaryRight
    | assertEqLeft => exact .assertEqLeft
    | assertEqRight => exact .assertEqRight
    | ptrEqLeft => exact .ptrEqLeft
    | ptrEqRight => exact .ptrEqRight
    | callArg m => exact .callArg m
    | matchScrutinee => exact .matchScrutinee
    | matchArm ev hs => exact .matchArm (ev.mapCalls hsub) hs
  call := fun h hargs => guard.call h (evalArgs_mapCalls hsub hargs)

/-- Predicate held by the pulled-back `CallGuard` across `simplify`. -/
def PullbackHolds [Field F] [DecidableEq F] (program : Program F) (rom : ROM F)
    (calls : CallRelation F) (guard : CallGuard program.enums rom calls)
    (env' : Environment F) (expr' : Expr F) : Prop :=
  ∃ env expr caller ty,
    guard.holds env expr ∧
    env.WellFormed program.enums ∧
    inferType program caller (environmentTypes env) expr = .ok ty ∧
    EnvAgreeOn expr' env' env ∧
    expr' = simplify program.enums expr

private theorem simplifySingleArmWith_ne_call {findEnum : String → Option EnumDecl}
    {scrut : Expr F} {arms : List (Pattern F × Expr F)} {name : String} {args' : List (Expr F)}
    (h : simplifySingleArmWith findEnum scrut arms = .call name args') : False := by
  unfold simplifySingleArmWith at h
  cases arms with
  | nil => cases h
  | cons a rest =>
      rcases a with ⟨p, b⟩
      cases rest with
      | nil => cases h
      | cons a₂ rest' =>
          dsimp only at h
          split at h <;> cases h

private theorem simplifyWith_eq_call [DecidableEq F] {findEnum : String → Option EnumDecl}
    {expr : Expr F} {name : String} {args' : List (Expr F)}
    (h : simplifyWith findEnum expr = .call name args') :
    ∃ args, expr = .call name args ∧ args' = simplifyListWith findEnum args := by
  cases expr with
  | call n as =>
      simp only [simplifyWith, Expr.call.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨as, rfl, rfl⟩
  | letValue pat val body =>
      simp only [simplifyWith, simplifyLetWith] at h
      split at h
      · split at h
        · split at h
          · exact False.elim (simplifySingleArmWith_ne_call h)
          · cases h
        · cases h
      · cases h
  | matchValue scrut arms =>
      simp only [simplifyWith, simplifyMatchWith] at h
      exact False.elim (simplifySingleArmWith_ne_call h)
  | literal | var | tuple | construct | project | store | load | hint | neg | binary |
    assertEq | ptrEq => simp [simplifyWith] at h

private theorem simplifyList_mem_of_mem [DecidableEq F] {findEnum : String → Option EnumDecl}
    {es : List (Expr F)} {sub' : Expr F}
    (h : sub' ∈ simplifyListWith findEnum es) :
    ∃ sub ∈ es, sub' = simplifyWith findEnum sub := by
  induction es with
  | nil => simp [simplifyListWith] at h
  | cons e rest ih =>
      simp only [simplifyListWith, List.mem_cons] at h
      rcases h with rfl | h'
      · exact ⟨e, List.mem_cons_self, rfl⟩
      · obtain ⟨sub, hmem, heq⟩ := ih h'
        exact ⟨sub, List.mem_cons_of_mem _ hmem, heq⟩

private theorem inferTypes_mem {program : Program F} {caller : String}
    {locals : List (String × Ty)} {es : List (Expr F)} {ts : List Ty}
    (ht : inferTypes program caller locals es = .ok ts) {e : Expr F} (hmem : e ∈ es) :
    ∃ t, inferType program caller locals e = .ok t := by
  induction es generalizing ts with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [inferTypes] at ht
      obtain ⟨t, hx, h1⟩ := except_bind_ok.mp ht
      obtain ⟨ts', hxs, _⟩ := except_bind_ok.mp h1
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨t, hx⟩
      · exact ih hxs hmem'

private theorem simplify_sound_agree [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {expr : Expr F} {env' env : Environment F} {caller : String} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) expr = .ok ty)
    (hagree : EnvAgreeOn (simplify program.enums expr) env' env)
    (heval : ROMEvalExprWith program.enums rom calls env' (simplify program.enums expr) res) :
    ROMEvalExprWith program.enums rom calls env expr res :=
  simplify_sound htypedCalls hrom henv ht (eval_env_congr heval hagree)

private theorem simplifyList_sound_agree [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {exprs : List (Expr F)} {env' env : Environment F} {caller : String} {tys : List Ty}
    {vals : List (Value F)}
    (henv : env.WellFormed program.enums)
    (ht : inferTypes program caller (environmentTypes env) exprs = .ok tys)
    (hagree : EnvAgreeOnList (simplifyListWith program.enums.findEnum? exprs) env' env)
    (heval : ROMEvalArgsWith program.enums rom calls env'
      (simplifyListWith program.enums.findEnum? exprs) vals) :
    ROMEvalArgsWith program.enums rom calls env exprs vals := by
  induction exprs generalizing tys vals with
  | nil => simp only [simplifyListWith] at heval; cases heval; exact .nil
  | cons e es ih =>
      simp only [inferTypes] at ht
      obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
      obtain ⟨ts, ht₂, _⟩ := except_bind_ok.mp h1
      simp only [simplifyListWith] at heval
      cases heval with
      | cons hd tl =>
          exact .cons
            (simplify_sound_agree htypedCalls hrom henv ht₁
              (fun n hn => hagree n (by
                simp only [simplify] at hn
                simp [simplifyListWith, mentionsVarList, hn])) hd)
            (ih ht₂
              (fun n hn => hagree n (by simp [simplifyListWith, mentionsVarList, hn])) tl)

private theorem selectArm_arm_mem [DecidableEq F] {arms : List (Pattern F × Expr F)}
    {v : Value F} {bs : Environment F} {body : Expr F}
    (hsel : selectArm v arms = some (bs, body)) :
    ∃ p, (p, body) ∈ arms ∧ p.bindings v = some bs := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      cases hm : p.bindings v with
      | some bs' =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨p, List.mem_cons_self, hm⟩
      | none =>
          obtain ⟨p', hmem, hm'⟩ := ih (by simpa [selectArm, hm] using hsel)
          exact ⟨p', List.mem_cons_of_mem _ hmem, hm'⟩

private theorem sizeOf_lt_of_selectArm [DecidableEq F] {arms : List (Pattern F × Expr F)}
    {v : Value F} {bs : Environment F} {body : Expr F}
    (hsel : selectArm v arms = some (bs, body)) :
    sizeOf body < sizeOf arms := by
  obtain ⟨p, hmem, _⟩ := selectArm_arm_mem hsel
  have h1 := List.sizeOf_lt_of_mem hmem
  simp only [Prod.mk.sizeOf_spec] at h1
  omega

/-- Key induction step for `pullbackGuard`: any 1-step `Reaches` on `simplify decls expr`
lifts to `PullbackHolds` (handling arbitrarily nested `U3`/`U2`/`U1` via recursion on
`sizeOf expr`). -/
private theorem pullbackHolds_sub [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls) :
    ∀ (expr : Expr F) {env env' env'' : Environment F} {caller : String} {ty : Ty} {sub' : Expr F},
      guard.holds env expr →
      env.WellFormed program.enums →
      inferType program caller (environmentTypes env) expr = .ok ty →
      EnvAgreeOn (simplify program.enums expr) env' env →
      Reaches program.enums rom calls env' (simplify program.enums expr) env'' sub' →
      PullbackHolds program rom calls guard env'' sub'
  | expr, env, env', env'', caller, ty, sub', hguard, henv, ht, hagree, hreach => by
      cases expr with
      | literal _ | var _ => simp only [simplify, simplifyWith] at hreach; cases hreach
      | tuple items =>
          simp only [inferType] at ht
          obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | tuple hmem =>
              obtain ⟨sub, hsubMem, rfl⟩ := simplifyList_mem_of_mem hmem
              obtain ⟨subTy, hsubT⟩ := inferTypes_mem hts hsubMem
              exact ⟨env, sub, caller, subTy, guard.sub hguard (.tuple hsubMem), henv, hsubT,
                fun n hn => hagree n (by
                  simp only [simplify, simplifyWith, mentionsVar]
                  exact mentionsVarList_of_mem hmem hn), rfl⟩
      | construct e c args =>
          cases hfc : program.enums.findConstructor? e c with
          | none => simp [inferType, hfc] at ht
          | some defn =>
              simp only [inferType, hfc] at ht
              split at ht
              · cases ht
              · simp only [pure_bind] at ht
                obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
                simp only [simplify, simplifyWith] at hreach
                cases hreach with
                | construct hmem =>
                    obtain ⟨sub, hsubMem, rfl⟩ := simplifyList_mem_of_mem hmem
                    obtain ⟨subTy, hsubT⟩ := inferTypes_mem hts hsubMem
                    exact ⟨env, sub, caller, subTy, guard.sub hguard (.construct hsubMem), henv,
                      hsubT, fun n hn => hagree n (by
                        simp only [simplify, simplifyWith, mentionsVar]
                        exact mentionsVarList_of_mem hmem hn), rfl⟩
      | project v idx =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | project =>
              exact ⟨env, v, caller, vt, guard.sub hguard .project, henv, hv,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | store v =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | store =>
              exact ⟨env, v, caller, vt, guard.sub hguard .store, henv, hv,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | load p =>
          simp only [inferType] at ht
          obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | load =>
              exact ⟨env, p, caller, pt, guard.sub hguard .load, henv, hp,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | hint ty' key ch =>
          simp only [inferType] at ht
          obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | hint =>
              exact ⟨env, key, caller, kt, guard.sub hguard .hint, henv, hk,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | neg v =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | neg =>
              exact ⟨env, v, caller, vt, guard.sub hguard .neg, henv, hv,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | binary op l r =>
          simp only [inferType] at ht
          obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
          obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
          obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | binaryLeft =>
              exact ⟨env, l, caller, lt, guard.sub hguard .binaryLeft, henv, hl,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
          | binaryRight =>
              exact ⟨env, r, caller, rt, guard.sub hguard .binaryRight, henv, hr,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
      | assertEq a l r =>
          simp only [inferType] at ht
          obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
          obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | assertEqLeft =>
              exact ⟨env, l, caller, lt, guard.sub hguard .assertEqLeft, henv, hl,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
          | assertEqRight =>
              exact ⟨env, r, caller, rt, guard.sub hguard .assertEqRight, henv, hr,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
      | ptrEq l r =>
          simp only [inferType] at ht
          obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
          cases lt with
          | field | tuple _ | enum _ => simp at h1
          | ptr target =>
              obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | ptrEqLeft =>
                  exact ⟨env, l, caller, .ptr target, guard.sub hguard .ptrEqLeft, henv, hl,
                    fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
              | ptrEqRight =>
                  exact ⟨env, r, caller, rt, guard.sub hguard .ptrEqRight, henv, hr,
                    fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
      | call name args =>
          cases hfs : program.findSignature? name with
          | none => simp [inferType, hfs] at ht
          | some sig =>
              simp only [inferType, hfs] at ht
              split at ht
              · cases ht
              · simp only [pure_bind] at ht
                obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
                simp only [simplify, simplifyWith] at hreach
                cases hreach with
                | callArg hmem =>
                    obtain ⟨sub, hsubMem, rfl⟩ := simplifyList_mem_of_mem hmem
                    obtain ⟨subTy, hsubT⟩ := inferTypes_mem hts hsubMem
                    exact ⟨env, sub, caller, subTy, guard.sub hguard (.callArg hsubMem), henv,
                      hsubT, fun n hn => hagree n (by
                        simp only [simplify, simplifyWith, mentionsVar]
                        exact mentionsVarList_of_mem hmem hn), rfl⟩
      | letValue pat val body =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
          obtain ⟨bsT, hcp, hb⟩ := except_bind_ok.mp hrest
          have hval1T := simplify_inferType hv
          have hbody1T := simplify_inferType hb
          -- Helper for the unmodified `.letValue pat (simplify val) (simplify body)` case:
          have hplain : Reaches program.enums rom calls env'
              (.letValue pat (simplify program.enums val) (simplify program.enums body)) env'' sub' →
              EnvAgreeOn (.letValue pat (simplify program.enums val) (simplify program.enums body))
                env' env →
              PullbackHolds program rom calls guard env'' sub' := by
            intro hr ha
            cases hr with
            | letValue =>
                exact ⟨env, val, caller, vt, guard.sub hguard .letValue, henv, hv,
                  fun n hn => ha n (by simp [mentionsVar, hn]), rfl⟩
            | letBody hval1 hmatch =>
                have hval0 := simplify_sound_agree htypedCalls hrom henv hv
                  (fun n hn => ha n (by simp [mentionsVar, hn])) hval1
                obtain ⟨hvty, hvwf⟩ := hval0.wellTyped htypedCalls hrom henv caller vt hv
                have hbsTys := patternTypes_bindings (caller := caller)
                  (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
                exact ⟨_ ++ env, body, caller, ty, guard.sub hguard (.letBody hval0 hmatch),
                  Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩,
                  by simpa only [environmentTypes_append, hbsTys] using hb,
                  envAgreeOn_append_of_bindings hmatch (fun n hnb hmb =>
                    ha n (by simp [mentionsVar, hnb, hmb])), rfl⟩
          simp only [simplify, simplifyWith, simplifyLetWith] at hagree hreach
          cases pat with
          | wildcard | literal _ | tuple _ | construct _ _ _ => exact hplain hreach hagree
          | bind b =>
              cases hvalEq : simplifyWith program.enums.findEnum? val with
              | literal | var | tuple | construct | project | letValue | store | load | hint |
                neg | binary | assertEq | ptrEq | call =>
                  rw [hvalEq] at hagree hreach
                  exact hplain (by simpa [simplify, hvalEq] using hreach)
                    (by simpa [simplify, hvalEq] using hagree)
              | matchValue x₁ innerArms₁ =>
                  cases hbodyEq : simplifyWith program.enums.findEnum? body with
                  | literal | var | tuple | construct | project | letValue | store | load | hint |
                    neg | binary | assertEq | ptrEq | call =>
                      rw [hvalEq, hbodyEq] at hagree hreach
                      exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                        (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                  | matchValue scrutOut outerArms₁ =>
                      cases scrutOut with
                      | literal | tuple | construct | project | letValue | store | load | hint |
                        neg | binary | assertEq | ptrEq | call | matchValue =>
                          rw [hvalEq, hbodyEq] at hagree hreach
                          exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                            (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                      | var b' =>
                          rw [hvalEq, hbodyEq] at hagree hreach
                          dsimp only at hagree hreach
                          split at hagree
                          · rename_i hbeq
                            simp only [hbeq, ↓reduceIte] at hreach
                            have hbEq : b = b' := beq_iff_eq.mp hbeq
                            subst hbEq
                            cases hf : fuseArms (some b) innerArms₁ outerArms₁ with
                            | none =>
                                simp only [hf] at hagree hreach
                                exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                  (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                            | some fused =>
                                simp only [hf] at hagree hreach
                                -- Typing of `val₁` and `body₁`:
                                have hbsEq : bsT = [(b, vt)] := by
                                  simpa [checkPattern, patternTypes, findDuplicate,
                                    bind, Except.bind, pure, Except.pure] using hcp.symm
                                subst hbsEq
                                simp only [List.cons_append, List.nil_append] at hb hbody1T
                                rw [simplify, hvalEq] at hval1T
                                rw [simplify, hbodyEq] at hbody1T
                                obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hval1T
                                obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbody1T
                                have hbTyEq : vt = bTy' := by
                                  simpa [inferType, pure, Except.pure] using hvarT
                                subst hbTyEq
                                obtain ⟨_, hrel⟩ := fuseArms_spec hf
                                have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
                                -- Analyze `hreach` through `simplifySingleArm` + `collapseFallthroughArms`:
                                obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hreach
                                rcases hcases env' env hagree with
                                  ⟨rfl, rfl, hagreeX⟩ | ⟨pKept, bs, vx, hxEval, hselCol, _, rfl, hagreeSub⟩
                                · -- Subcase 1: stepped into `x₁`! Recurse on `val` (`sizeOf val < sizeOf expr`).
                                  have hagreeVal : EnvAgreeOn (simplify program.enums val) env'' env := by
                                    intro n hn
                                    rw [simplify, hvalEq] at hn
                                    simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                                      Bool.or_false] at hn
                                    exact hagreeX n hn
                                  exact pullbackHolds_sub htypedCalls hrom guard val
                                    (guard.sub hguard .letValue) henv hv hagreeVal
                                    (by rw [simplify, hvalEq]; exact .matchScrutinee)
                                · -- Subcase 2: stepped into an arm body `sub'` of `outerArms₁`!
                                  have hagreeX : EnvAgreeOn x₁ env' env := fun n hn =>
                                    hagree n (simplifySingleArm_mentionsVar_scrut hn)
                                  have hagreeVal : EnvAgreeOn (simplify program.enums val) env' env := by
                                    intro n hn
                                    rw [simplify, hvalEq] at hn
                                    simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                                      Bool.or_false] at hn
                                    exact hagreeX n hn
                                  have hxEvalEnv := eval_env_congr hxEval hagreeX
                                  obtain ⟨hvxty, hvxwf⟩ :=
                                    hxEvalEnv.wellTyped htypedCalls hrom henv caller xTy hxT
                                  rw [collapseFallthroughArms_selectArm_eq
                                    (by rw [hvxty]; exact hFusedCa) hvxwf] at hselCol
                                  obtain ⟨rfl, inBody, v, hselIn, hvConst, hselOut, hnm⟩ :=
                                    selectArm_of_fuseRel_fwd hrel hselCol
                                  have hval1Eval : ROMEvalExprWith program.enums rom calls env'
                                      (simplify program.enums val) v := by
                                    rw [simplify, hvalEq]
                                    exact .matchValue hxEval hselIn (exprToConstValue_eval hvConst)
                                  have hval0Eval :=
                                    simplify_sound_agree htypedCalls hrom henv hv hagreeVal hval1Eval
                                  obtain ⟨hvty, hvwf⟩ :=
                                    hval0Eval.wellTyped htypedCalls hrom henv caller vt hv
                                  -- Recurse on `body` with `env_both = (b, v) :: env` and `EnvAgreeOn.refl`!
                                  have hrec := pullbackHolds_sub htypedCalls hrom guard body
                                    (env := (b, v) :: env) (env' := (b, v) :: env)
                                    (guard.sub hguard
                                      (.letBody (bindings := [(b, v)]) hval0Eval (by simp [Pattern.bindings])))
                                    (by
                                      intro p hp
                                      rcases List.mem_cons.mp hp with rfl | hp'
                                      · exact hvwf
                                      · exact henv p hp')
                                    (by simpa [environmentTypes, hvty] using hb)
                                    (EnvAgreeOn.refl (simplify program.enums body) ((b, v) :: env))
                                    (by
                                      rw [simplify, hbodyEq]
                                      exact Reaches.matchArm (bindings := []) (.var (by simp)) hselOut)
                                  obtain ⟨env₁, expr₁, c₁, t₁, hg₁, hwf₁, ht₁, ha₁, heq₁⟩ := hrec
                                  -- Chain `EnvAgreeOn`: `env' → env → (b, v) :: env → env₁`.
                                  have haChain : EnvAgreeOn sub' ([] ++ env') env₁ := by
                                    have h1 : EnvAgreeOn sub' env' env := by simpa using hagreeSub
                                    have h2 : EnvAgreeOn sub' env ((b, v) :: env) :=
                                      EnvAgreeOn.cons_of_not_mentions (hnm b rfl)
                                    simpa using (h1.trans h2).trans ha₁
                                  exact ⟨env₁, expr₁, c₁, t₁, hg₁, hwf₁, ht₁, haChain, heq₁⟩
                          · rename_i hbeq
                            simp only [hbeq, ↓reduceIte] at hreach
                            exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                              (by simpa [simplify, hvalEq, hbodyEq] using hagree)
      | matchValue scrut arms =>
          obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
          have hscrut1T := simplify_inferType hscrutT
          have harms1Ca := simplifyArms_checkArms hca
          -- Helper when direct `U3` did NOT fire:
          have hnoFuse :
              EnvAgreeOn (simplifySingleArmWith program.enums.findEnum?
                (simplify program.enums scrut)
                (collapseFallthroughArmsWith program.enums.findEnum?
                  (simplifyArmsWith program.enums.findEnum? arms))) env' env →
              Reaches program.enums rom calls env'
                (simplifySingleArmWith program.enums.findEnum?
                  (simplify program.enums scrut)
                  (collapseFallthroughArmsWith program.enums.findEnum?
                    (simplifyArmsWith program.enums.findEnum? arms))) env'' sub' →
              PullbackHolds program rom calls guard env'' sub' := by
            intro ha hr
            obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hr
            rcases hcases env' env ha with
              ⟨rfl, rfl, hagreeScrut⟩ | ⟨pKept, bs, vx, hscrut1Eval, hselCol, _, rfl, hagreeSub⟩
            · exact ⟨env, scrut, caller, sty, guard.sub hguard .matchScrutinee, henv, hscrutT,
                hagreeScrut, rfl⟩
            · have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env' env := fun n hn =>
                ha n (simplifySingleArm_mentionsVar_scrut hn)
              have hscrut0Eval :=
                simplify_sound_agree htypedCalls hrom henv hscrutT hagreeScrut hscrut1Eval
              obtain ⟨hvxty, hvxwf⟩ :=
                hscrut0Eval.wellTyped htypedCalls hrom henv caller sty hscrutT
              rw [collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact harms1Ca) hvxwf]
                at hselCol
              obtain ⟨body₀, hsel0, rfl⟩ := selectArm_simplifyArms_fwd hselCol
              have hbody0T := checkArms_selected (by rw [hvxty]; exact hca) hvxwf hsel0
              exact ⟨bs ++ env, body₀, caller, ty,
                guard.sub hguard (.matchArm hscrut0Eval hsel0),
                Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvxwf hsel0, henv⟩,
                by simpa only [environmentTypes_append] using hbody0T, hagreeSub, rfl⟩
          simp only [simplify, simplifyWith, simplifyMatchWith] at hagree hreach
          cases hscrutEq : simplifyWith program.enums.findEnum? scrut with
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call =>
              rw [hscrutEq] at hagree hreach
              exact hnoFuse (by simpa [simplify, hscrutEq] using hagree)
                (by simpa [simplify, hscrutEq] using hreach)
          | matchValue x₁ innerArms₁ =>
              rw [hscrutEq] at hagree hreach
              dsimp only at hagree hreach
              cases hf : fuseArms none innerArms₁ (simplifyArmsWith program.enums.findEnum? arms) with
              | none =>
                  simp only [hf] at hagree hreach
                  exact hnoFuse (by simpa [simplify, hscrutEq] using hagree)
                    (by simpa [simplify, hscrutEq] using hreach)
              | some fused =>
                  simp only [hf] at hagree hreach
                  rw [simplify, hscrutEq] at hscrut1T
                  obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrut1T
                  obtain ⟨_, hrel⟩ := fuseArms_spec hf
                  have hFusedCa := fuseArms_checkArms hrel hInCa harms1Ca
                  obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hreach
                  rcases hcases env' env hagree with
                    ⟨rfl, rfl, hagreeX⟩ | ⟨pKept, bs, vx, hxEval, hselCol, _, rfl, hagreeSub⟩
                  · -- Subcase 1: stepped into `x₁`! Recurse on `scrut` (`sizeOf scrut < sizeOf expr`).
                    have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env'' env := by
                      intro n hn
                      rw [simplify, hscrutEq] at hn
                      simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                        Bool.or_false] at hn
                      exact hagreeX n hn
                    exact pullbackHolds_sub htypedCalls hrom guard scrut
                      (guard.sub hguard .matchScrutinee) henv hscrutT hagreeScrut
                      (by rw [simplify, hscrutEq]; exact .matchScrutinee)
                  · -- Subcase 2: stepped into an arm body `sub'` of `arms`!
                    have hagreeX : EnvAgreeOn x₁ env' env := fun n hn =>
                      hagree n (simplifySingleArm_mentionsVar_scrut hn)
                    have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env' env := by
                      intro n hn
                      rw [simplify, hscrutEq] at hn
                      simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                        Bool.or_false] at hn
                      exact hagreeX n hn
                    have hxEvalEnv := eval_env_congr hxEval hagreeX
                    obtain ⟨hvxty, hvxwf⟩ :=
                      hxEvalEnv.wellTyped htypedCalls hrom henv caller xTy hxT
                    rw [collapseFallthroughArms_selectArm_eq
                      (by rw [hvxty]; exact hFusedCa) hvxwf] at hselCol
                    obtain ⟨rfl, inBody, v, hselIn, hvConst, hselOut, _⟩ :=
                      selectArm_of_fuseRel_fwd hrel hselCol
                    have hscrut1Eval : ROMEvalExprWith program.enums rom calls env'
                        (simplify program.enums scrut) v := by
                      rw [simplify, hscrutEq]
                      exact .matchValue hxEval hselIn (exprToConstValue_eval hvConst)
                    have hscrut0Eval :=
                      simplify_sound_agree htypedCalls hrom henv hscrutT hagreeScrut hscrut1Eval
                    obtain ⟨hvty, hvwf⟩ :=
                      hscrut0Eval.wellTyped htypedCalls hrom henv caller sty hscrutT
                    obtain ⟨body₀, hsel0, rfl⟩ := selectArm_simplifyArms_fwd hselOut
                    have hbody0T := checkArms_selected (by rw [hvty]; exact hca) hvwf hsel0
                    exact ⟨[] ++ env, body₀, caller, ty,
                      guard.sub hguard (.matchArm hscrut0Eval hsel0),
                      by simpa using henv,
                      by simpa only [environmentTypes_append] using hbody0T, hagreeSub, rfl⟩
termination_by expr => sizeOf expr

/-- Pull a `CallGuard` on the original source program back across `simplify`, preserving
`allowed` identically. -/
def pullbackGuard [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls) :
    CallGuard program.enums rom calls where
  holds := PullbackHolds program rom calls guard
  allowed := guard.allowed
  sub := fun ⟨env, expr, caller, ty, hguard, henv, ht, hagree, heq⟩ hreach => by
    subst heq
    exact pullbackHolds_sub htypedCalls hrom guard expr hguard henv ht hagree hreach
  call := fun {env' name args' values} ⟨env, expr, caller, ty, hguard, henv, ht, hagree, heq⟩ hargs => by
    obtain ⟨origArgs, rfl, hargsEq⟩ := simplifyWith_eq_call heq.symm
    cases hfs : program.findSignature? name with
    | none => simp [inferType, hfs] at ht
    | some sig =>
        simp only [inferType, hfs] at ht
        split at ht
        · cases ht
        · simp only [pure_bind] at ht
          obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
          have hagreeList : EnvAgreeOnList (simplifyListWith program.enums.findEnum? origArgs) env' env := by
            intro n hn
            apply hagree n
            rw [heq]
            simpa [simplify, simplifyWith, mentionsVar, hargsEq] using hn
          have hargsOrig := simplifyList_sound_agree htypedCalls hrom henv hts hagreeList
            (hargsEq ▸ hargs)
          exact guard.call hguard hargsOrig

theorem pullbackGuard_holds [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls)
    {env : Environment F} {expr : Expr F} {caller : String} {ty : Ty}
    (hguard : guard.holds env expr) (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) expr = .ok ty) :
    (pullbackGuard htypedCalls hrom guard).holds env (simplify program.enums expr) :=
  ⟨env, expr, caller, ty, hguard, henv, ht, EnvAgreeOn.refl _ env, rfl⟩


end SimplifyExpr
end Aiur.Optimized
