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
            simp only [hcond]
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
            simp only [hcond]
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

/-- Size-indexed inductive predicate held by the pulled-back `CallGuard` across `simplify`.
The auxiliary constructors (`pairTuple`, `letPair`, `wrapMatch`) cover the synthetic
intermediate AST wrappers created by 3-tuple tag fusion (`U3b`), none of which are `.call`. -/
inductive PullbackHoldsLe [Field F] [DecidableEq F] (program : Program F) (rom : ROM F)
    (calls : CallRelation F) (guard : CallGuard program.enums rom calls) :
    Nat → Environment F → Expr F → Prop where
  | base {k : Nat} {env env' : Environment F} {expr expr' : Expr F} {caller : String} {ty : Ty}
      (hsz : sizeOf expr ≤ k)
      (hguard : guard.holds env expr)
      (henv : env.WellFormed program.enums)
      (ht : inferType program caller (environmentTypes env) expr = .ok ty)
      (hagree : EnvAgreeOn expr' env' env)
      (heq : expr' = simplify program.enums expr) :
      PullbackHoldsLe program rom calls guard k env' expr'
  | pairTuple {k : Nat} {env' : Environment F} {e1 e2 : Expr F}
      (h1 : PullbackHoldsLe program rom calls guard k env' e1)
      (h2 : PullbackHoldsLe program rom calls guard k env' e2) :
      PullbackHoldsLe program rom calls guard k env' (.tuple [e1, e2])
  | letPair {k : Nat} {env' : Environment F} {b r : String} {e1 e2 outerBody : Expr F}
      (hpair : PullbackHoldsLe program rom calls guard k env' (.tuple [e1, e2]))
      (hbody : ∀ v1 v2,
        ROMEvalExprWith program.enums rom calls env' (.tuple [e1, e2]) (.tuple [v1, v2]) →
        PullbackHoldsLe program rom calls guard k ((b, v1) :: (r, v2) :: env') outerBody) :
      PullbackHoldsLe program rom calls guard k env'
        (.letValue (.tuple [.bind b, .bind r]) (.tuple [e1, e2]) outerBody)
  | wrapMatch {k : Nat} {env' : Environment F} {x : Expr F} {fused : List (Pattern F × Expr F)}
      (hx : PullbackHoldsLe program rom calls guard k env' x)
      (harm : ∀ vx bs sub',
        ROMEvalExprWith program.enums rom calls env' x vx →
        selectArm vx fused = some (bs, sub') →
        PullbackHoldsLe program rom calls guard k (bs ++ env') sub') :
      PullbackHoldsLe program rom calls guard k env' (.matchValue x fused)

private theorem PullbackHoldsLe.mono [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F} {guard : CallGuard program.enums rom calls}
    {k₁ k₂ : Nat} {env' : Environment F} {expr' : Expr F}
    (h : PullbackHoldsLe program rom calls guard k₁ env' expr') (hk : k₁ ≤ k₂) :
    PullbackHoldsLe program rom calls guard k₂ env' expr' := by
  induction h with
  | base hsz hguard henv ht hagree heq =>
      exact .base (Nat.le_trans hsz hk) hguard henv ht hagree heq
  | pairTuple _ _ ih1 ih2 => exact .pairTuple ih1 ih2
  | letPair _ _ ihpair ihbody => exact .letPair ihpair (fun v1 v2 hev => ihbody v1 v2 hev)
  | wrapMatch _ _ ihx iharm => exact .wrapMatch ihx (fun vx bs sub' hev hsel => iharm vx bs sub' hev hsel)

/-- Predicate held by the pulled-back `CallGuard` across `simplify`. -/
def PullbackHolds [Field F] [DecidableEq F] (program : Program F) (rom : ROM F)
    (calls : CallRelation F) (guard : CallGuard program.enums rom calls)
    (env' : Environment F) (expr' : Expr F) : Prop :=
  ∃ k, PullbackHoldsLe program rom calls guard k env' expr'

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
      · split at h
        · split at h <;> cases h
        · cases h
      · split at h
        · split at h <;> cases h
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

private theorem PullbackHoldsLe.env_congr [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F} {guard : CallGuard program.enums rom calls}
    {k : Nat} {env₁ env₂ : Environment F} {expr' : Expr F}
    (h : PullbackHoldsLe program rom calls guard k env₁ expr')
    (ha : EnvAgreeOn expr' env₂ env₁) :
    PullbackHoldsLe program rom calls guard k env₂ expr' := by
  match h with
  | .base hsz hguard henv ht hagree heq =>
      exact .base hsz hguard henv ht (ha.trans hagree) heq
  | .pairTuple h1 h2 =>
      exact .pairTuple
        (h1.env_congr (fun n hn => ha n (by simp [mentionsVar, mentionsVarList, hn])))
        (h2.env_congr (fun n hn => ha n (by simp [mentionsVar, mentionsVarList, hn])))
  | .letPair (b := b) (r := r) (e1 := e1) (e2 := e2) hpair hbody =>
      refine .letPair (hpair.env_congr (fun n hn => ha n (by simp [mentionsVar, hn]))) ?_
      intro v1 v2 hev
      have hev1 : ROMEvalExprWith program.enums rom calls env₁ (.tuple [e1, e2]) (.tuple [v1, v2]) :=
        eval_env_congr hev (fun n hn => ha n (by simp [mentionsVar, hn]))
      have hmatch : (Pattern.tuple [.bind b, .bind r]).bindings (.tuple [v1, v2]) =
          some [(b, v1), (r, v2)] := by
        simp [Pattern.bindings, Pattern.bindingsList]
      exact (hbody v1 v2 hev1).env_congr
        (envAgreeOn_append_of_bindings hmatch fun n hnb hmb => ha n (by simp [mentionsVar, hnb, hmb]))
  | .wrapMatch (x := x) hx harm =>
      refine .wrapMatch (hx.env_congr (fun n hn => ha n (by simp [mentionsVar, hn]))) ?_
      intro vx bs sub' hev hsel
      have hev1 : ROMEvalExprWith program.enums rom calls env₁ x vx :=
        eval_env_congr hev (fun n hn => ha n (by simp [mentionsVar, hn]))
      obtain ⟨p, hmem, hpm⟩ := selectArm_arm_mem hsel
      exact (harm vx bs sub' hev1 hsel).env_congr
        (envAgreeOn_append_of_bindings hpm fun n hnb hmb =>
          ha n (by simp [mentionsVar, mentionsVarArms_of_mem hmem hnb hmb]))

private theorem patBindsName_false_of_find?_none [DecidableEq F] {name : String}
    {p : Pattern F} {v : Value F} {bs : Environment F}
    (hm : p.bindings v = some bs) (hf : bs.find? (·.1 == name) = none) :
    patBindsName name p = false := by
  cases h : patBindsName name p with
  | false => rfl
  | true =>
      have his := patBindsName_mem_bindings hm h
      rw [hf] at his
      cases his

/-- Key induction step for `pullbackGuard`: any 1-step `Reaches` on a `PullbackHoldsLe`
expression stays in `PullbackHoldsLe` (handling arbitrarily nested `U3`/`U3b`/`U2`/`U1`
via strong recursion on the size bound `k`). -/
private theorem pullbackHoldsLe_sub [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls) :
    ∀ (k : Nat) {env' env'' : Environment F} {e' sub' : Expr F},
      PullbackHoldsLe program rom calls guard k env' e' →
      Reaches program.enums rom calls env' e' env'' sub' →
      PullbackHoldsLe program rom calls guard k env'' sub' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro env' env'' e' sub' hph hreach
      cases hph with
      | pairTuple h1 h2 =>
          cases hreach with
          | tuple hmem =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · exact h1
              · exact h2
      | letPair hpair hbody =>
          cases hreach with
          | letValue => exact hpair
          | letBody heval hmatch =>
              cases heval with
              | tuple hItems =>
                  cases hItems with
                  | cons he1 hItems1 =>
                      cases hItems1 with
                      | cons he2 hItems2 =>
                          cases hItems2 with
                          | nil =>
                              rename_i v1 v2
                              simp only [Pattern.bindings, Pattern.bindingsList, bind, Option.bind,
                                Option.pure_def, List.cons_append, List.nil_append,
                                Option.some.injEq] at hmatch
                              subst hmatch
                              exact hbody v1 v2 (.tuple (.cons he1 (.cons he2 .nil)))
      | wrapMatch hx harm =>
          cases hreach with
          | matchScrutinee => exact hx
          | matchArm hxEval hsel => exact harm _ _ _ hxEval hsel
      | base hsz hguard henv ht hagree heq =>
          rename_i env expr caller ty
          subst heq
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
                  have hlt : sizeOf sub < sizeOf (Expr.tuple items) := by
                    have := List.sizeOf_lt_of_mem hsubMem
                    simp only [Expr.tuple.sizeOf_spec]; omega
                  exact .base (by omega) (guard.sub hguard (.tuple hsubMem)) henv hsubT
                    (fun n hn => hagree n (by
                      simp only [simplify, simplifyWith, mentionsVar]
                      exact mentionsVarList_of_mem hmem hn)) rfl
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
                        have hlt : sizeOf sub < sizeOf (Expr.construct e c args) := by
                          have := List.sizeOf_lt_of_mem hsubMem
                          simp only [Expr.construct.sizeOf_spec]; omega
                        exact .base (by omega) (guard.sub hguard (.construct hsubMem)) henv
                          hsubT (fun n hn => hagree n (by
                            simp only [simplify, simplifyWith, mentionsVar]
                            exact mentionsVarList_of_mem hmem hn)) rfl
          | project v idx =>
              simp only [inferType] at ht
              obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | project =>
                  exact .base (by simp only [Expr.project.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .project) henv hv
                    (fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn)) rfl
          | store v =>
              simp only [inferType] at ht
              obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | store =>
                  exact .base (by simp only [Expr.store.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .store) henv hv
                    (fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn)) rfl
          | load p =>
              simp only [inferType] at ht
              obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | load =>
                  exact .base (by simp only [Expr.load.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .load) henv hp
                    (fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn)) rfl
          | hint ty' key ch =>
              simp only [inferType] at ht
              obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | hint =>
                  exact .base (by simp only [Expr.hint.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .hint) henv hk
                    (fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn)) rfl
          | neg v =>
              simp only [inferType] at ht
              obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | neg =>
                  exact .base (by simp only [Expr.neg.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .neg) henv hv
                    (fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn)) rfl
          | binary op l r =>
              simp only [inferType] at ht
              obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
              obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
              obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | binaryLeft =>
                  exact .base (by simp only [Expr.binary.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .binaryLeft) henv hl
                    (fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn])) rfl
              | binaryRight =>
                  exact .base (by simp only [Expr.binary.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .binaryRight) henv hr
                    (fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn])) rfl
          | assertEq a l r =>
              simp only [inferType] at ht
              obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
              obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | assertEqLeft =>
                  exact .base (by simp only [Expr.assertEq.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .assertEqLeft) henv hl
                    (fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn])) rfl
              | assertEqRight =>
                  exact .base (by simp only [Expr.assertEq.sizeOf_spec] at hsz; omega)
                    (guard.sub hguard .assertEqRight) henv hr
                    (fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn])) rfl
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
                      exact .base (by simp only [Expr.ptrEq.sizeOf_spec] at hsz; omega)
                        (guard.sub hguard .ptrEqLeft) henv hl
                        (fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn])) rfl
                  | ptrEqRight =>
                      exact .base (by simp only [Expr.ptrEq.sizeOf_spec] at hsz; omega)
                        (guard.sub hguard .ptrEqRight) henv hr
                        (fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn])) rfl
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
                        have hlt : sizeOf sub < sizeOf (Expr.call name args) := by
                          have := List.sizeOf_lt_of_mem hsubMem
                          simp only [Expr.call.sizeOf_spec]; omega
                        exact .base (by omega) (guard.sub hguard (.callArg hsubMem)) henv
                          hsubT (fun n hn => hagree n (by
                            simp only [simplify, simplifyWith, mentionsVar]
                            exact mentionsVarList_of_mem hmem hn)) rfl
          | letValue pat val body =>
              have hvalLt : sizeOf val < k := by simp only [Expr.letValue.sizeOf_spec] at hsz; omega
              have hbodyLt : sizeOf body < k := by simp only [Expr.letValue.sizeOf_spec] at hsz; omega
              simp only [inferType] at ht
              obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
              obtain ⟨bsT, hcp, hb⟩ := except_bind_ok.mp hrest
              have hval1T := simplify_inferType hv
              have hbody1T := simplify_inferType hb
              have hplain : Reaches program.enums rom calls env'
                  (.letValue pat (simplify program.enums val) (simplify program.enums body)) env'' sub' →
                  EnvAgreeOn (.letValue pat (simplify program.enums val) (simplify program.enums body))
                    env' env →
                  PullbackHoldsLe program rom calls guard k env'' sub' := by
                intro hr ha
                cases hr with
                | letValue =>
                    exact .base (Nat.le_of_lt hvalLt) (guard.sub hguard .letValue) henv hv
                      (fun n hn => ha n (by simp [mentionsVar, hn])) rfl
                | letBody hval1 hmatch =>
                    have hval0 := simplify_sound_agree htypedCalls hrom henv hv
                      (fun n hn => ha n (by simp [mentionsVar, hn])) hval1
                    obtain ⟨hvty, hvwf⟩ := hval0.wellTyped htypedCalls hrom henv caller vt hv
                    have hbsTys := patternTypes_bindings (caller := caller)
                      (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
                    exact .base (Nat.le_of_lt hbodyLt) (guard.sub hguard (.letBody hval0 hmatch))
                      (Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩)
                      (by simpa only [environmentTypes_append, hbsTys] using hb)
                      (envAgreeOn_append_of_bindings hmatch (fun n hnb hmb =>
                        ha n (by simp [mentionsVar, hnb, hmb]))) rfl
              simp only [simplify, simplifyWith, simplifyLetWith] at hagree hreach
              cases pat with
              | wildcard | literal _ | construct _ _ _ => exact hplain hreach hagree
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
                                    obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hreach
                                    rcases hcases env' env hagree with
                                      ⟨rfl, rfl, hagreeX⟩ | ⟨pKept, bs, vx, hxEval, hselCol, _, rfl, hagreeSub⟩
                                    · have hagreeVal : EnvAgreeOn (simplify program.enums val) env'' env := by
                                        intro n hn
                                        rw [simplify, hvalEq] at hn
                                        simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                                          Bool.or_false] at hn
                                        exact hagreeX n hn
                                      have hVal := PullbackHoldsLe.base (Nat.le_refl (sizeOf val))
                                        (guard.sub hguard .letValue) henv hv hagreeVal rfl
                                      exact (ih (sizeOf val) hvalLt hVal
                                        (by rw [simplify, hvalEq]; exact .matchScrutinee)).mono
                                        (Nat.le_of_lt hvalLt)
                                    · have hagreeX : EnvAgreeOn x₁ env' env := fun n hn =>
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
                                      have hBody := PullbackHoldsLe.base (Nat.le_refl (sizeOf body))
                                        (guard.sub hguard
                                          (.letBody (bindings := [(b, v)]) hval0Eval (by simp [Pattern.bindings])))
                                        (by
                                          intro p hp
                                          rcases List.mem_cons.mp hp with rfl | hp'
                                          · exact hvwf
                                          · exact henv p hp')
                                        (by simpa [environmentTypes, hvty] using hb)
                                        (EnvAgreeOn.refl (simplify program.enums body) ((b, v) :: env)) rfl
                                      have hrec := (ih (sizeOf body) hbodyLt hBody
                                        (by
                                          rw [simplify, hbodyEq]
                                          exact Reaches.matchArm (bindings := []) (.var (by simp)) hselOut)).mono
                                        (Nat.le_of_lt hbodyLt)
                                      have h1 : EnvAgreeOn sub' env' env := by simpa using hagreeSub
                                      have h2 : EnvAgreeOn sub' env ((b, v) :: env) :=
                                        EnvAgreeOn.cons_of_not_mentions (hnm b rfl)
                                      exact hrec.env_congr (by simpa using h1.trans h2)
                              · rename_i hbeq
                                simp only [hbeq] at hreach
                                exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                  (by simpa [simplify, hvalEq, hbodyEq] using hagree)
              | tuple ps =>
                  cases ps with
                  | nil => exact hplain hreach hagree
                  | cons p0 ps1 =>
                      cases p0 with
                      | wildcard | literal _ | tuple _ | construct _ _ _ => exact hplain hreach hagree
                      | bind h =>
                          cases ps1 with
                          | nil => exact hplain hreach hagree
                          | cons p1 ps2 =>
                              cases p1 with
                              | wildcard | literal _ | tuple _ | construct _ _ _ => exact hplain hreach hagree
                              | bind b =>
                                  cases ps2 with
                                  | nil => exact hplain hreach hagree
                                  | cons p2 ps3 =>
                                      cases p2 with
                                      | wildcard | literal _ | tuple _ | construct _ _ _ => exact hplain hreach hagree
                                      | bind r =>
                                          cases ps3 with
                                          | cons _ _ => exact hplain hreach hagree
                                          | nil =>
                                              cases hvalEq : simplifyWith program.enums.findEnum? val with
                                              | literal | var | tuple | construct | project | store |
                                                load | hint | neg | binary | assertEq | ptrEq | call =>
                                                  rw [hvalEq] at hagree hreach
                                                  exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                    (by simpa [simplify, hvalEq] using hagree)
                                              | matchValue x₁ innerArms₁ =>
                                                  cases hbodyEq : simplifyWith program.enums.findEnum? body with
                                                  | literal | var | tuple | construct | project |
                                                    letValue | store | load | hint | neg | binary |
                                                    assertEq | ptrEq | call =>
                                                      rw [hvalEq, hbodyEq] at hagree hreach
                                                      exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                        (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                                  | matchValue scrutOut outerArms₁ =>
                                                      cases scrutOut with
                                                      | literal | tuple | construct | project |
                                                        letValue | store | load | hint | neg |
                                                        binary | assertEq | ptrEq | call |
                                                        matchValue =>
                                                          rw [hvalEq, hbodyEq] at hagree hreach
                                                          exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                            (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                                      | var h' =>
                                                          rw [hvalEq, hbodyEq] at hagree hreach
                                                          dsimp only at hagree hreach
                                                          split at hagree
                                                          · rename_i hheq
                                                            simp only [hheq, ↓reduceIte] at hreach
                                                            have hhEq : h = h' := beq_iff_eq.mp hheq
                                                            subst hhEq
                                                            cases hf : fuseTuple3Arms h b r innerArms₁ outerArms₁ with
                                                            | none =>
                                                                simp only [hf] at hagree hreach
                                                                exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                                  (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                                            | some fused =>
                                                                simp only [hf] at hagree hreach
                                                                obtain ⟨_, hhb, hhr, hbr, hrel⟩ := fuseTuple3Arms_spec hf
                                                                have hagreeVal : EnvAgreeOn (simplify program.enums val) env' env := by
                                                                  intro n hn
                                                                  rw [simplify, hvalEq] at hn
                                                                  simp only [mentionsVar, Bool.or_eq_true] at hn
                                                                  rcases hn with hmx | hma
                                                                  · exact hagree n (by simp [mentionsVar, hmx])
                                                                  · exact hagree n (by simp [mentionsVar, mentionsVarArms_of_fuseTuple3Rel hrel hma])
                                                                have hVal := PullbackHoldsLe.base (Nat.le_refl (sizeOf val))
                                                                  (guard.sub hguard .letValue) henv hv hagreeVal rfl
                                                                cases hreach with
                                                                | matchScrutinee =>
                                                                    exact (ih (sizeOf val) hvalLt hVal
                                                                      (by rw [simplify, hvalEq]; exact .matchScrutinee)).mono
                                                                      (Nat.le_of_lt hvalLt)
                                                                | matchArm hxEval hselFused =>
                                                                    obtain ⟨p, eTag, e1, e2, vTag, outerBody, rfl, hpm,
                                                                      hselIn, hvConst, hselOut, hnm, hnc⟩ :=
                                                                      selectArm_of_fuseTuple3Rel_fwd hrel hselFused
                                                                    have hTup3 := ih (sizeOf val) hvalLt hVal
                                                                      (by rw [simplify, hvalEq]; exact .matchArm hxEval hselIn)
                                                                    have h1 := (ih (sizeOf val) hvalLt hTup3 (sub' := e1)
                                                                      (.tuple (by simp))).mono (Nat.le_of_lt hvalLt)
                                                                    have h2 := (ih (sizeOf val) hvalLt hTup3 (sub' := e2)
                                                                      (.tuple (by simp))).mono (Nat.le_of_lt hvalLt)
                                                                    refine .letPair (.pairTuple h1 h2) ?_
                                                                    intro v1 v2 hPairEval
                                                                    cases hPairEval with
                                                                    | tuple hItems =>
                                                                        cases hItems with
                                                                        | cons he1 hItems1 =>
                                                                            cases hItems1 with
                                                                            | cons he2 hItems2 =>
                                                                                cases hItems2 with
                                                                                | nil =>
                                                                                    have hval1Eval : ROMEvalExprWith program.enums rom calls env'
                                                                                        (simplify program.enums val) (.tuple [vTag, v1, v2]) := by
                                                                                      rw [simplify, hvalEq]
                                                                                      exact .matchValue hxEval hselIn
                                                                                        (.tuple (.cons (exprToConstValue_eval hvConst)
                                                                                          (.cons he1 (.cons he2 .nil))))
                                                                                    have hval0Eval :=
                                                                                      simplify_sound_agree htypedCalls hrom henv hv hagreeVal hval1Eval
                                                                                    obtain ⟨hvty, hvwf⟩ :=
                                                                                      hval0Eval.wellTyped htypedCalls hrom henv caller vt hv
                                                                                    have hBindHBR :
                                                                                        (Pattern.tuple [.bind h, .bind b, .bind r]).bindings
                                                                                          (.tuple [vTag, v1, v2]) =
                                                                                        some [(h, vTag), (b, v1), (r, v2)] := by
                                                                                      simp [Pattern.bindings, Pattern.bindingsList]
                                                                                    have hbsTys := patternTypes_bindings (caller := caller)
                                                                                      (by rw [hvty]; exact checkPattern_types hcp) hvwf hBindHBR
                                                                                    have hBody := PullbackHoldsLe.base (Nat.le_refl (sizeOf body))
                                                                                      (guard.sub hguard (.letBody hval0Eval hBindHBR))
                                                                                      (Environment.wellFormed_append.mpr
                                                                                        ⟨Pattern.bindings_wellFormed hvwf hBindHBR, henv⟩)
                                                                                      (by simpa only [environmentTypes_append, hbsTys] using hb)
                                                                                      (EnvAgreeOn.refl (simplify program.enums body)
                                                                                        ([(h, vTag), (b, v1), (r, v2)] ++ env)) rfl
                                                                                    have hrec := (ih (sizeOf body) hbodyLt hBody
                                                                                      (by
                                                                                        rw [simplify, hbodyEq]
                                                                                        exact Reaches.matchArm (bindings := [])
                                                                                          (.var (by simp)) hselOut)).mono
                                                                                      (Nat.le_of_lt hbodyLt)
                                                                                    obtain ⟨p', hmem', hpm'⟩ := selectArm_arm_mem hselFused
                                                                                    refine hrec.env_congr ?_
                                                                                    intro name hm
                                                                                    by_cases hnb : name = b
                                                                                    · subst hnb; simp [beq_false_of_ne hhb]
                                                                                    · by_cases hnr : name = r
                                                                                      · subst hnr; simp [beq_false_of_ne hhr, beq_false_of_ne hbr]
                                                                                      · have hnh : h ≠ name := by
                                                                                          intro heq; subst heq; rw [hnm] at hm; cases hm
                                                                                        have hpbsNone :=
                                                                                          patBindsName_false_find?_none hpm
                                                                                            (patNoCapture_not_binds hnc hnb hnr hm)
                                                                                        have hnp' : patBindsName name p' = false :=
                                                                                          patBindsName_false_of_find?_none hpm' hpbsNone
                                                                                        have hEnvEq := hagree name (by
                                                                                          simp only [mentionsVar, Bool.or_eq_true]
                                                                                          right
                                                                                          exact mentionsVarArms_of_mem hmem' hnp' (by
                                                                                            simp [mentionsVar, patBindsName, patBindsNameList,
                                                                                              beq_false_of_ne (Ne.symm hnb),
                                                                                              beq_false_of_ne (Ne.symm hnr), hm]))
                                                                                        simpa [List.find?_cons, beq_false_of_ne hnh,
                                                                                          beq_false_of_ne (Ne.symm hnb),
                                                                                          beq_false_of_ne (Ne.symm hnr),
                                                                                          List.find?_append, hpbsNone] using hEnvEq
                                                          · rename_i hheq
                                                            simp only [hheq] at hreach
                                                            exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                              (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                              | letValue p0 v0 inner =>
                                                  cases p0 with
                                                  | wildcard | literal _ | bind _ | construct _ _ _ =>
                                                      rw [hvalEq] at hagree hreach
                                                      exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                        (by simpa [simplify, hvalEq] using hagree)
                                                  | tuple p0s =>
                                                      cases p0s with
                                                      | nil =>
                                                          rw [hvalEq] at hagree hreach
                                                          exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                            (by simpa [simplify, hvalEq] using hagree)
                                                      | cons p00 p0r =>
                                                          cases p00 with
                                                          | wildcard | literal _ | tuple _ | construct _ _ _ =>
                                                              rw [hvalEq] at hagree hreach
                                                              exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                                (by simpa [simplify, hvalEq] using hagree)
                                                          | bind s =>
                                                              cases p0r with
                                                              | cons _ _ =>
                                                                  rw [hvalEq] at hagree hreach
                                                                  exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                                    (by simpa [simplify, hvalEq] using hagree)
                                                              | nil =>
                                                                  cases v0 with
                                                                  | literal | var | construct | project |
                                                                    letValue | store | load | hint | neg |
                                                                    binary | assertEq | ptrEq | call |
                                                                    matchValue =>
                                                                      rw [hvalEq] at hagree hreach
                                                                      exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                                        (by simpa [simplify, hvalEq] using hagree)
                                                                  | tuple v0s =>
                                                                      cases v0s with
                                                                      | nil =>
                                                                          rw [hvalEq] at hagree hreach
                                                                          exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                                            (by simpa [simplify, hvalEq] using hagree)
                                                                      | cons arg v0r =>
                                                                          cases v0r with
                                                                          | cons _ _ =>
                                                                              rw [hvalEq] at hagree hreach
                                                                              exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                                                (by simpa [simplify, hvalEq] using hagree)
                                                                          | nil =>
                                                                              cases inner with
                                                                              | literal | var | tuple |
                                                                                construct | project |
                                                                                letValue | store | load |
                                                                                hint | neg | binary |
                                                                                assertEq | ptrEq | call =>
                                                                                  rw [hvalEq] at hagree hreach
                                                                                  exact hplain (by simpa [simplify, hvalEq] using hreach)
                                                                                    (by simpa [simplify, hvalEq] using hagree)
                                                                              | matchValue x₁ innerArms₁ =>
                                                                                  cases hbodyEq : simplifyWith program.enums.findEnum? body with
                                                                                  | literal | var | tuple |
                                                                                    construct | project |
                                                                                    letValue | store | load |
                                                                                    hint | neg | binary |
                                                                                    assertEq | ptrEq | call =>
                                                                                      rw [hvalEq, hbodyEq] at hagree hreach
                                                                                      exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                                                        (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                                                                  | matchValue scrutOut outerArms₁ =>
                                                                                      cases scrutOut with
                                                                                      | literal | tuple |
                                                                                        construct | project |
                                                                                        letValue | store |
                                                                                        load | hint | neg |
                                                                                        binary | assertEq |
                                                                                        ptrEq | call |
                                                                                        matchValue =>
                                                                                          rw [hvalEq, hbodyEq] at hagree hreach
                                                                                          exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                                                            (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                                                                      | var h' =>
                                                                                          rw [hvalEq, hbodyEq] at hagree hreach
                                                                                          dsimp only at hagree hreach
                                                                                          split at hagree
                                                                                          · rename_i hcond
                                                                                            simp only [hcond, ↓reduceIte] at hreach
                                                                                            simp only [Bool.and_eq_true, beq_iff_eq,
                                                                                              bne_iff_ne, Bool.not_eq_true'] at hcond
                                                                                            rcases hcond with ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, hnmS⟩
                                                                                            cases hf : fuseTuple3Arms h b r innerArms₁ outerArms₁ with
                                                                                            | none =>
                                                                                                simp only [hf] at hagree hreach
                                                                                                exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                                                                  (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                                                                                            | some fused =>
                                                                                                simp only [hf] at hagree hreach
                                                                                                obtain ⟨_, hhb, hhr, hbr, hrel⟩ := fuseTuple3Arms_spec hf
                                                                                                have hagreeVal : EnvAgreeOn (simplify program.enums val) env' env := by
                                                                                                  intro n hn
                                                                                                  rw [simplify, hvalEq] at hn
                                                                                                  simp only [mentionsVar, Bool.or_eq_true, Bool.and_eq_true] at hn
                                                                                                  rcases hn with hma | ⟨hns, hmx | hmarms⟩
                                                                                                  · exact hagree n (by simp [mentionsVar, hma])
                                                                                                  · exact hagree n (by simp [mentionsVar, hns, hmx])
                                                                                                  · exact hagree n (by simp [mentionsVar, hns, mentionsVarArms_of_fuseTuple3Rel hrel hmarms])
                                                                                                have hVal := PullbackHoldsLe.base (Nat.le_refl (sizeOf val))
                                                                                                  (guard.sub hguard .letValue) henv hv hagreeVal rfl
                                                                                                cases hreach with
                                                                                                | letValue =>
                                                                                                    exact (ih (sizeOf val) hvalLt hVal
                                                                                                      (by rw [simplify, hvalEq]; exact .letValue)).mono
                                                                                                      (Nat.le_of_lt hvalLt)
                                                                                                | letBody hArgTup hBindS =>
                                                                                                    have hMatchIn := ih (sizeOf val) hvalLt hVal
                                                                                                      (by rw [simplify, hvalEq]; exact .letBody hArgTup hBindS)
                                                                                                    have hx := (ih (sizeOf val) hvalLt hMatchIn
                                                                                                      .matchScrutinee).mono (Nat.le_of_lt hvalLt)
                                                                                                    refine .wrapMatch hx ?_
                                                                                                    intro vx bs subArm hxEval hselFused
                                                                                                    obtain ⟨p, eTag, e1, e2, vTag, outerBody, rfl, hpm,
                                                                                                      hselIn, hvConst, hselOut, hnm, hnc⟩ :=
                                                                                                      selectArm_of_fuseTuple3Rel_fwd hrel hselFused
                                                                                                    have hTup3 := ih (sizeOf val) hvalLt hMatchIn
                                                                                                      (.matchArm hxEval hselIn)
                                                                                                    have h1 := (ih (sizeOf val) hvalLt hTup3 (sub' := e1)
                                                                                                      (.tuple (by simp))).mono (Nat.le_of_lt hvalLt)
                                                                                                    have h2 := (ih (sizeOf val) hvalLt hTup3 (sub' := e2)
                                                                                                      (.tuple (by simp))).mono (Nat.le_of_lt hvalLt)
                                                                                                    refine .letPair (.pairTuple h1 h2) ?_
                                                                                                    intro v1 v2 hPairEval
                                                                                                    cases hPairEval with
                                                                                                    | tuple hItems =>
                                                                                                        cases hItems with
                                                                                                        | cons he1 hItems1 =>
                                                                                                            cases hItems1 with
                                                                                                            | cons he2 hItems2 =>
                                                                                                                cases hItems2 with
                                                                                                                | nil =>
                                                                                                                    have hval1Eval : ROMEvalExprWith program.enums rom calls env'
                                                                                                                        (simplify program.enums val) (.tuple [vTag, v1, v2]) := by
                                                                                                                      rw [simplify, hvalEq]
                                                                                                                      exact .letValue hArgTup hBindS
                                                                                                                        (.matchValue hxEval hselIn
                                                                                                                          (.tuple (.cons (exprToConstValue_eval hvConst)
                                                                                                                            (.cons he1 (.cons he2 .nil)))))
                                                                                                                    have hval0Eval :=
                                                                                                                      simplify_sound_agree htypedCalls hrom henv hv hagreeVal hval1Eval
                                                                                                                    obtain ⟨hvty, hvwf⟩ :=
                                                                                                                      hval0Eval.wellTyped htypedCalls hrom henv caller vt hv
                                                                                                                    have hBindHBR :
                                                                                                                        (Pattern.tuple [.bind h, .bind b, .bind r]).bindings
                                                                                                                          (.tuple [vTag, v1, v2]) =
                                                                                                                        some [(h, vTag), (b, v1), (r, v2)] := by
                                                                                                                      simp [Pattern.bindings, Pattern.bindingsList]
                                                                                                                    have hbsTys := patternTypes_bindings (caller := caller)
                                                                                                                      (by rw [hvty]; exact checkPattern_types hcp) hvwf hBindHBR
                                                                                                                    have hBody := PullbackHoldsLe.base (Nat.le_refl (sizeOf body))
                                                                                                                      (guard.sub hguard (.letBody hval0Eval hBindHBR))
                                                                                                                      (Environment.wellFormed_append.mpr
                                                                                                                        ⟨Pattern.bindings_wellFormed hvwf hBindHBR, henv⟩)
                                                                                                                      (by simpa only [environmentTypes_append, hbsTys] using hb)
                                                                                                                      (EnvAgreeOn.refl (simplify program.enums body)
                                                                                                                        ([(h, vTag), (b, v1), (r, v2)] ++ env)) rfl
                                                                                                                    have hrec := (ih (sizeOf body) hbodyLt hBody
                                                                                                                      (by
                                                                                                                        rw [simplify, hbodyEq]
                                                                                                                        exact Reaches.matchArm (bindings := [])
                                                                                                                          (.var (by simp)) hselOut)).mono
                                                                                                                      (Nat.le_of_lt hbodyLt)
                                                                                                                    have hnmSOut : mentionsVar s outerBody = false :=
                                                                                                                      mentionsVar_false_of_selectArm_nil
                                                                                                                        (by simp [mentionsVar] at hnmS; exact hnmS.2)
                                                                                                                        hselOut
                                                                                                                    obtain ⟨p', hmem', hpm'⟩ := selectArm_arm_mem hselFused
                                                                                                                    cases hArgTup with
                                                                                                                    | tuple hArgItems =>
                                                                                                                        cases hArgItems with
                                                                                                                        | cons hArg hArgNil =>
                                                                                                                            cases hArgNil with
                                                                                                                            | nil =>
                                                                                                                                rename_i vs
                                                                                                                                simp only [Pattern.bindings, Pattern.bindingsList,
                                                                                                                                  bind, Option.bind, Option.pure_def,
                                                                                                                                  List.cons_append, List.nil_append,
                                                                                                                                  Option.some.injEq] at hBindS
                                                                                                                                subst hBindS
                                                                                                                                refine hrec.env_congr ?_
                                                                                                                                intro name hm
                                                                                                                                by_cases hnb : name = b
                                                                                                                                · subst hnb; simp [beq_false_of_ne hhb]
                                                                                                                                · by_cases hnr : name = r
                                                                                                                                  · subst hnr; simp [beq_false_of_ne hhr, beq_false_of_ne hbr]
                                                                                                                                  · have hnh : h ≠ name := by
                                                                                                                                      intro heq; subst heq; rw [hnm] at hm; cases hm
                                                                                                                                    have hns : s ≠ name := by
                                                                                                                                      intro heq; subst heq; rw [hnmSOut] at hm; cases hm
                                                                                                                                    have hpbsNone : bs.find? (·.1 == name) = none :=
                                                                                                                                      patBindsName_false_find?_none hpm
                                                                                                                                        (patNoCapture_not_binds hnc hnb hnr hm)
                                                                                                                                    have hnp' : patBindsName name p' = false :=
                                                                                                                                      patBindsName_false_of_find?_none hpm' hpbsNone
                                                                                                                                    have hEnvEq := hagree name (by
                                                                                                                                      simp only [mentionsVar, patBindsName, patBindsNameList,
                                                                                                                                        beq_false_of_ne hns, Bool.or_false,
                                                                                                                                        Bool.not_false, Bool.true_and, Bool.or_eq_true]
                                                                                                                                      right; right
                                                                                                                                      exact mentionsVarArms_of_mem hmem' hnp' (by
                                                                                                                                        simp [mentionsVar, patBindsName, patBindsNameList,
                                                                                                                                          beq_false_of_ne (Ne.symm hnb),
                                                                                                                                          beq_false_of_ne (Ne.symm hnr), hm]))
                                                                                                                                    simpa [List.find?_cons, beq_false_of_ne hnh,
                                                                                                                                      beq_false_of_ne (Ne.symm hnb),
                                                                                                                                      beq_false_of_ne (Ne.symm hnr),
                                                                                                                                      beq_false_of_ne hns,
                                                                                                                                      List.find?_append, hpbsNone] using hEnvEq
                                                                                          · rename_i hcond
                                                                                            simp only [hcond] at hreach
                                                                                            exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                                                                              (by simpa [simplify, hvalEq, hbodyEq] using hagree)
          | matchValue scrut arms =>
              have hscrutLt : sizeOf scrut < k := by simp only [Expr.matchValue.sizeOf_spec] at hsz; omega
              obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
              have hscrut1T := simplify_inferType hscrutT
              have harms1Ca := simplifyArms_checkArms hca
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
                  PullbackHoldsLe program rom calls guard k env'' sub' := by
                intro ha hr
                obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hr
                rcases hcases env' env ha with
                  ⟨rfl, rfl, hagreeScrut⟩ | ⟨pKept, bs, vx, hscrut1Eval, hselCol, _, rfl, hagreeSub⟩
                · exact .base (Nat.le_of_lt hscrutLt) (guard.sub hguard .matchScrutinee) henv hscrutT
                    hagreeScrut rfl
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
                  have hbodyLt : sizeOf body₀ < k := by
                    have := sizeOf_lt_of_selectArm hsel0
                    simp only [Expr.matchValue.sizeOf_spec] at hsz; omega
                  exact .base (Nat.le_of_lt hbodyLt)
                    (guard.sub hguard (.matchArm hscrut0Eval hsel0))
                    (Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvxwf hsel0, henv⟩)
                    (by simpa only [environmentTypes_append] using hbody0T) hagreeSub rfl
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
                      · have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env'' env := by
                          intro n hn
                          rw [simplify, hscrutEq] at hn
                          simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                            Bool.or_false] at hn
                          exact hagreeX n hn
                        have hScrut := PullbackHoldsLe.base (Nat.le_refl (sizeOf scrut))
                          (guard.sub hguard .matchScrutinee) henv hscrutT hagreeScrut rfl
                        exact (ih (sizeOf scrut) hscrutLt hScrut
                          (by rw [simplify, hscrutEq]; exact .matchScrutinee)).mono
                          (Nat.le_of_lt hscrutLt)
                      · have hagreeX : EnvAgreeOn x₁ env' env := fun n hn =>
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
                        have hbodyLt : sizeOf body₀ < k := by
                          have := sizeOf_lt_of_selectArm hsel0
                          simp only [Expr.matchValue.sizeOf_spec] at hsz; omega
                        exact .base (Nat.le_of_lt hbodyLt)
                          (guard.sub hguard (.matchArm hscrut0Eval hsel0))
                          (by simpa using henv)
                          (by simpa only [environmentTypes_append] using hbody0T) hagreeSub rfl

/-- Pull a `CallGuard` on the original source program back across `simplify`, preserving
`allowed` identically. -/
def pullbackGuard [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls) :
    CallGuard program.enums rom calls where
  holds := PullbackHolds program rom calls guard
  allowed := guard.allowed
  sub := fun ⟨k, hph⟩ hreach =>
    ⟨k, pullbackHoldsLe_sub htypedCalls hrom guard k hph hreach⟩
  call := fun {env' name args' values} ⟨k, hph⟩ hargs => by
    match hph with
    | .base (env := env) _ hguard henv ht hagree heq =>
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
  ⟨sizeOf expr, .base (Nat.le_refl _) hguard henv ht (EnvAgreeOn.refl _ env) rfl⟩


end SimplifyExpr
end Aiur.Optimized
