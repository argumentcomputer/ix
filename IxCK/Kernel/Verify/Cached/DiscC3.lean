module

public import IxCK.Kernel.Verify.Cached.DiscC2

public section

/-!
# Cached body walks, part 3: the stuck-major rescue and iota

Simulation walks for the cached `majorToCtorI`/`pinArgsI`/`iotaRecI`
(`IxCK/Kernel/Cached/CoreC.lean`) against `majorToCtor`/`iotaRec`
(`IxCK/Kernel/Verify/Disc.lean`, deleted) — the port of
`IxCK/Kernel/Verify/DiscI3.lean`
under the task #163 recipe.  The pure comparand side of every statement
is byte-identical to the interned original's.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel.Expr

variable {mode : CheckMode}

section Walks

variable {env : Env md} {f : Nat}

private theorem majorToCtor_unfold (env : Env md) (d : Nat) (recName : Key md)
    (rules : List (RecRule md)) (major : Expr md) :
    majorToCtor mode (fueledFns mode env) env d recName rules major =
    (if isCtorApp env major then pure major else
    match rules with
    | [rl] =>
      match env.find? rl.ctor with
      | some (.ctorInfo cvj cnP _cnF) =>
        match (cvj.type.piResult).getAppFn with
        | .const T _ =>
          match env.find? T with
          | some (.indInfo cvT caps) =>
            if rl.k = true then
              (fueledFns mode env).inferIO d major >>= fun tm =>
              (fueledFns mode env).whnf d tm >>= fun tmaj =>
              match tmaj.getAppFn with
              | .const T' ust =>
                if T' = T ∧ cvj.levelParams.length = ust.length then
                  if cnP ≤ tmaj.getAppArgs.length then
                    let fab := Expr.mkAppN (.const rl.ctor ust)
                      (tmaj.getAppArgs.take cnP)
                    if fab.wscopedB d && fab.looseBVarsBounded 0 &&
                        fab.fvarLeaves.all
                          (fun l => major.fvarLeaves.contains l) then
                      iotaCerts (fueledFns mode env) env d false
                          (cvj.type.instantiateLevelParams
                            cvj.levelParams ust)
                          (tmaj.getAppArgs.take cnP) >>= fun rc =>
                      if rc then
                        (fueledFns mode env).inferIO d fab >>= fun tfab =>
                        (fueledFns mode env).defeq d tmaj tfab >>= fun rd =>
                        if rd then
                          proofIrrel (fueledFns mode env) env d fab major >>=
                            fun r =>
                          if r then pure fab
                          else pure major
                        else pure major
                      else pure major
                    else pure major
                  else pure major
                else pure major
              | _ => pure major
            else if rl.eta = true then
              (fueledFns mode env).inferIO d major >>= fun tm =>
              (fueledFns mode env).whnf d tm >>= fun tmaj =>
              match tmaj.getAppFn with
              | .const T' ust =>
                if T' = T ∧ tmaj.getAppArgs.length = caps.etaParams ∧
                    ust.length = cvT.levelParams.length ∧
                    capsNeverZero cvT.levelParams ust caps = true then
                  let fab := Expr.mkAppN (.const rl.ctor ust)
                    (etaFabArgsE env T ust tmaj.getAppArgs major
                      caps.etaFields)
                  if fab.wscopedB d && fab.looseBVarsBounded 0 &&
                      fab.fvarLeaves.all
                        (fun l => major.fvarLeaves.contains l) then
                    iotaCerts (fueledFns mode env) env d false
                        (cvj.type.instantiateLevelParams
                          cvj.levelParams ust)
                        (etaFabArgsE env T ust tmaj.getAppArgs major
                          caps.etaFields) >>= fun rc =>
                    if rc then
                      structEtaCertWith mode (fueledFns mode env) env d fab major
                          tmaj >>= fun r =>
                      if r then pure fab
                      else if caps.etaFields = 0 then
                        proofIrrel (fueledFns mode env) env d fab major >>=
                          fun r' =>
                        if r' then pure fab
                        else pure major
                      else pure major
                    else pure major
                  else pure major
                else pure major
              | _ => pure major
            else if T = andName then
              (fueledFns mode env).inferIO d major >>= fun tm =>
              (fueledFns mode env).whnf d tm >>= fun tmaj =>
              match tmaj.getAppFn with
              | .const T' ust =>
                if T' = T ∧ tmaj.getAppArgs.length = cnP ∧
                    cvj.levelParams.length = ust.length ∧
                    andRescueSlots env rl.ctor cnP ust = true then
                  let fab := Expr.mkAppN (.const rl.ctor ust)
                    (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major])
                  if fab.wscopedB d && fab.looseBVarsBounded 0 &&
                      fab.fvarLeaves.all
                        (fun l => major.fvarLeaves.contains l) then
                    iotaCerts (fueledFns mode env) env d false
                        (cvj.type.instantiateLevelParams
                          cvj.levelParams ust)
                        (tmaj.getAppArgs ++
                          [.proj T 0 major, .proj T 1 major]) >>= fun rc =>
                    if rc then
                      (fueledFns mode env).inferIO d fab >>= fun tfab =>
                      (fueledFns mode env).defeq d tmaj tfab >>= fun rd =>
                      if rd then
                        proofIrrel (fueledFns mode env) env d fab major >>=
                          fun r =>
                        if r then pure fab
                        else pure major
                      else pure major
                    else pure major
                  else pure major
                else pure major
              | _ => pure major
            else pure major
          | _ => pure major
        | _ => pure major
      | _ => pure major
    | _ => pure major) := rfl

/-- Port of `majorToCtorI_sim`. -/
theorem majorToCtorC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {recName : Key md} {rules : List (RecRule md)} {i : Expr md}
    {major : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i major) (hmaj : Expr.WScoped d major) :
    SimC mode env s₀ (RelEC d)
      (majorToCtorI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d recName
        rules i)
      (majorToCtor mode (fueledFns mode env) env d recName rules major) := by
  obtain rfl := CheckMode.eq_verified hμ
  show SimC .verified env s₀ (RelEC d)
    (pure (isCtorAppC (mkFEnv env) i) >>=
      fun ctor =>
      if ctor then pure i else
      match rules with
      | [rl] =>
        match (mkFEnv env).find? rl.ctor with
        | some (.ctorInfo cvj cnP cnF) =>
          match (cvj.type.piResult).getAppFn with
          | .const T _ =>
            match (mkFEnv env).find? T with
            | some (.indInfo cvT caps) =>
              if rl.k = true then
                (coreKnotI .verified (mkFEnv env) f).inferIO d i >>= fun tm =>
                (coreKnotI .verified (mkFEnv env) f).whnf d tm >>= fun tmaj =>
                
                match (Expr.getAppFn tmaj) with
                | .const T' ust =>
                  pure (T' == T) >>= fun bq =>
                  if bq ∧ cvj.levelParams.length = ust.length then
                    pure (Expr.getAppArgsC tmaj) >>= fun margs =>
                    if cnP ≤ margs.length then
                      pure rl.ctor >>= fun ctorI =>
                      pure (Expr.const ctorI ust) >>= fun h =>
                      mkAppNM h (margs.take cnP) >>= fun fab =>
                      pure (Expr.wscopedBC d fab &&
                        Expr.looseBVarsBounded 0 fab &&
                        Expr.leafGuard fab i) >>=
                        fun g =>
                      if g then
                        constTyAtM (mkFEnv env) ctorI rl.ctor ust >>=
                          fun tyCtor =>
                        iotaCertsI (coreKnotI .verified (mkFEnv env) f) (mkFEnv env)
                            d false tyCtor (margs.take cnP) >>= fun rc =>
                        if rc then
                          (coreKnotI .verified (mkFEnv env) f).inferIO d fab >>=
                            fun tfab =>
                          (coreKnotI .verified (mkFEnv env) f).defeq d tmaj
                              tfab >>= fun rd =>
                          if rd then
                            proofIrrelI (coreKnotI .verified (mkFEnv env) f)
                                (mkFEnv env) d fab i >>= fun r =>
                            if r then pure fab
                            else pure i
                          else pure i
                        else pure i
                      else pure i
                    else pure i
                  else pure i
                | _ => pure i
              else if rl.eta = true then
                (coreKnotI .verified (mkFEnv env) f).inferIO d i >>= fun tm =>
                (coreKnotI .verified (mkFEnv env) f).whnf d tm >>= fun tmaj =>
                
                match (Expr.getAppFn tmaj) with
                | .const T' ust =>
                  pure (Expr.getAppArgsC tmaj) >>= fun margs =>
                  pure ust >>= fun ustL =>
                  pure (T' == T) >>= fun bq =>
                  if bq ∧ margs.length = caps.etaParams ∧
                      ust.length = cvT.levelParams.length ∧
                      capsNeverZero cvT.levelParams ustL caps
                        = true then
                    pure T >>= fun TI =>
                    projAppsI (mkFEnv env) T TI ust margs i
                        caps.etaFields >>= fun projs =>
                    pure rl.ctor >>= fun ctorI =>
                    pure (Expr.const ctorI ust) >>= fun h =>
                    mkAppNM h (margs ++ projs) >>= fun fab =>
                    pure (Expr.wscopedBC d fab &&
                      Expr.looseBVarsBounded 0 fab &&
                      Expr.leafGuard fab i) >>=
                      fun g =>
                    if g then
                      constTyAtM (mkFEnv env) ctorI rl.ctor ust >>=
                        fun tyCtor =>
                      iotaCertsI (coreKnotI .verified (mkFEnv env) f) (mkFEnv env)
                          d false tyCtor (margs ++ projs) >>= fun rc =>
                      if rc then
                        structEtaCertWithI .verified (coreKnotI .verified (mkFEnv env) f)
                            (mkFEnv env) d fab i tmaj >>= fun r =>
                        if r then pure fab
                        else if caps.etaFields = 0 then
                          proofIrrelI (coreKnotI .verified (mkFEnv env) f)
                              (mkFEnv env) d fab i >>= fun r' =>
                          if r' then pure fab
                          else pure i
                        else pure i
                      else pure i
                    else pure i
                  else pure i
                | _ => pure i
              else if T = andName then
                (coreKnotI .verified (mkFEnv env) f).inferIO d i >>= fun tm =>
                (coreKnotI .verified (mkFEnv env) f).whnf d tm >>= fun tmaj =>

                match (Expr.getAppFn tmaj) with
                | .const T' ust =>
                  pure (Expr.getAppArgsC tmaj) >>= fun margs =>
                  pure (T' == T) >>= fun bq =>
                  if bq ∧ margs.length = cnP ∧
                      cvj.levelParams.length = ust.length ∧
                      (mkFEnv env).andRescueSlotsF rl.ctor cnP ust = true then
                    pure T >>= fun TI =>
                    projNodesI TI i [0, 1] >>= fun projs =>
                    pure rl.ctor >>= fun ctorI =>
                    pure (Expr.const ctorI ust) >>= fun h =>
                    mkAppNM h (margs ++ projs) >>= fun fab =>
                    pure (Expr.wscopedBC d fab &&
                      Expr.looseBVarsBounded 0 fab &&
                      Expr.leafGuard fab i) >>=
                      fun g =>
                    if g then
                      constTyAtM (mkFEnv env) ctorI rl.ctor ust >>=
                        fun tyCtor =>
                      iotaCertsI (coreKnotI .verified (mkFEnv env) f) (mkFEnv env)
                          d false tyCtor (margs ++ projs) >>= fun rc =>
                      if rc then
                        (coreKnotI .verified (mkFEnv env) f).inferIO d fab >>=
                          fun tfab =>
                        (coreKnotI .verified (mkFEnv env) f).defeq d tmaj
                            tfab >>= fun rd =>
                        if rd then
                          proofIrrelI (coreKnotI .verified (mkFEnv env) f)
                              (mkFEnv env) d fab i >>= fun r =>
                          if r then pure fab
                          else pure i
                        else pure i
                      else pure i
                    else pure i
                  else pure i
                | _ => pure i
              else pure i
            | _ => pure i
          | _ => pure i
        | _ => pure i
      | _ => pure i)
    (majorToCtor .verified (fueledFns .verified env) env d recName rules major)
  rw [majorToCtor_unfold]
  refine SimC.pureB ?_
  obtain rfl := hden
  have hden : RelC i i := rfl
  rw [isCtorAppC_spec' rfl]
  by_cases hctor : isCtorApp env i
  · rw [if_pos hctor, if_pos hctor]
    exact SimC.pure hs ⟨hden, hmaj⟩
  · rw [if_neg hctor, if_neg hctor]
    match rules with
    | [] => exact SimC.pure hs ⟨hden, hmaj⟩
    | _ :: _ :: _ => exact SimC.pure hs ⟨hden, hmaj⟩
    | [rl] =>
      dsimp only
      rw [show (mkFEnv env).find? rl.ctor = env.find? rl.ctor from
        mkFEnv_find? env rl.ctor]
      cases hfj : env.find? rl.ctor with
      | none => exact SimC.pure hs ⟨hden, hmaj⟩
      | some ci =>
        cases ci with
        | ctorInfo cvj cnP cnF =>
          dsimp only
          cases hpr : (cvj.type.piResult).getAppFn with
          | const T lus =>
            dsimp only
            rw [show (mkFEnv env).find? T = env.find? T from
              mkFEnv_find? env T]
            cases hfT : env.find? T with
            | none => exact SimC.pure hs ⟨hden, hmaj⟩
            | some ciT =>
              cases ciT with
              | indInfo cvT caps =>
                dsimp only
                by_cases hK : rl.k = true
                · rw [if_pos hK, if_pos hK]
                  refine SimC.bind (ih.inferIO hs hden hmaj)
                    (fun s₁ tm tmx hs₁ hP => ?_)
                  obtain ⟨htmd, hwtm⟩ := hP
                  refine SimC.bind (ih.whnf hs₁ htmd hwtm)
                    (fun s₂ tmaj tmajx hs₂ hP₂ => ?_)
                  obtain ⟨rfl, hwtmaj⟩ := hP₂
                  have hmargs : RelCL (Expr.getAppArgsC tmaj)
                      (Expr.getAppArgs tmaj) :=
                    Expr.getAppArgsC_spec _
                  refine SimC.pureB ?_
                  generalize hg : Expr.getAppFn tmaj = g
                  cases g with
                  | const T' ust =>
                    dsimp only
                    refine SimC.bind_left (pureEq_eff hs₂ (T' == T))
                      (fun s₂b bq hs₂ hbq => ?_)
                    subst bq
                    simp only [beq_iff_eq]
                    split
                    · refine SimC.pureB ?_
                      simp only [hmargs.length]
                      split
                      rotate_left
                      · exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      refine SimC.bind_left (pureEq_eff hs₂ rl.ctor)
                        (fun s₂n ctorI hs₂ hQctorI => ?_)
                      subst hQctorI
                      refine SimC.bind_left (pureC_eff hs₂
                        (x := Expr.const rl.ctor ust))
                        (fun s₃ hd hs₃ hQh => ?_)
                      refine SimC.bind_left (mkAppNM_eff hs₃ hQh
                        (hmargs.take cnP))
                        (fun s₄ fab hs₄ hQfab => ?_)
                      have hQfab' : RelC fab
                          (Expr.mkAppN (.const rl.ctor ust)
                            ((Expr.getAppArgs tmaj).take cnP)) := hQfab
                      refine SimC.pureB ?_
                      rw [wscopedB_spec' hQfab',
                        looseBVarsBounded_spec' hQfab',
                        leafGuard_spec' hQfab' rfl]
                      split
                      · rename_i hguard
                        have hwfab := Expr.WScoped.of_wscopedB
                          (by simp only [Bool.and_eq_true] at hguard
                              exact hguard.1.1)
                        -- the relocated synthetic-spine certificate
                        refine SimC.bind_left (constTyAtM_eff hs₄ hfj)
                          (fun s₄c tyCtor hs₄c hQty => ?_)
                        simp only [ConstantInfo.toConstantVal] at hQty
                        have hwty : Expr.WScoped d
                            (cvj.type.instantiateLevelParams
                              cvj.levelParams ust) := by
                          obtain ⟨htf, -⟩ := henv _ (find?_mem hfj)
                          exact wscoped_instLevels_of_not_hasFvar
                            htf _ _
                        refine SimC.bind (iotaCertsC_sim ih hs₄c hQty
                          hwty (hmargs.take cnP)
                          (fun x hx => hwtmaj.getAppArgs x
                            (List.mem_of_mem_take hx)))
                          (fun s₄d rc rc' hs₄d hPrc => ?_)
                        obtain rfl : rc = rc' := hPrc
                        cases rc with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact SimC.pure hs₄d ⟨hden, hmaj⟩
                        | true =>
                          simp only [↓reduceIte]
                          -- the official `to_cnstr_when_K` type check
                          refine SimC.bind (ih.inferIO hs₄d hQfab' hwfab)
                            (fun s₄e tfab tfabx hs₄e hPtf => ?_)
                          obtain ⟨htfd, hwtf⟩ := hPtf
                          refine SimC.bind (ih.defeq hs₄e rfl
                            htfd hwtmaj hwtf)
                            (fun s₄f rd rd' hs₄f hPrd => ?_)
                          obtain rfl : rd = rd' := hPrd
                          cases rd with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            exact SimC.pure hs₄f ⟨hden, hmaj⟩
                          | true =>
                            simp only [↓reduceIte]
                            refine SimC.bind (proofIrrelC_sim ih hs₄f
                              hQfab' hden hwfab hmaj)
                              (fun s₅ r r' hs₅ hPr => ?_)
                            obtain rfl : r = r' := hPr
                            cases r with
                            | true =>
                              simp only [↓reduceIte]
                              exact SimC.pure hs₅ ⟨hQfab', hwfab⟩
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              exact SimC.pure hs₅ ⟨hden, hmaj⟩
                      · exact SimC.pure hs₄ ⟨hden, hmaj⟩
                    · exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | bvar k =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | sort u =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | lit l =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | fvar ix t =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | app f' a' =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | lam t b' m =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | forallE t b' m =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | letE t v b' _ =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  | proj sn jx e' =>
                    exact SimC.pure hs₂ ⟨hden, hmaj⟩
                · rw [if_neg hK, if_neg hK]
                  by_cases hEta : rl.eta = true
                  · rw [if_pos hEta, if_pos hEta]
                    refine SimC.bind (ih.inferIO hs hden hmaj)
                      (fun s₁ tm tmx hs₁ hP => ?_)
                    obtain ⟨htmd, hwtm⟩ := hP
                    refine SimC.bind (ih.whnf hs₁ htmd hwtm)
                      (fun s₂ tmaj tmajx hs₂ hP₂ => ?_)
                    obtain ⟨rfl, hwtmaj⟩ := hP₂
                    have hmargs : RelCL (Expr.getAppArgsC tmaj)
                        (Expr.getAppArgs tmaj) :=
                      Expr.getAppArgsC_spec _
                    refine SimC.pureB ?_
                    generalize hg : Expr.getAppFn tmaj = g
                    cases g with
                    | const T' ust =>
                      dsimp only
                      refine SimC.pureB ?_
                      refine SimC.bind_left (pureEq_eff hs₂ ust)
                        (fun s₂r ustL hs₂r hustL => ?_)
                      subst ustL
                      refine SimC.bind_left (pureEq_eff hs₂r (T' == T))
                        (fun s₂rb bq hs₂r hbq => ?_)
                      subst bq
                      simp only [hmargs.length,
                        beq_iff_eq]
                      split
                      · refine SimC.bind_left (pureEq_eff hs₂r T)
                          (fun s₂t TI hs₂r hQTI => ?_)
                        subst TI
                        refine SimC.bind_left (projAppsC_eff T ust
                          caps.etaFields hs₂r hmargs hden)
                          (fun s₃ projs hs₃ hQp => ?_)
                        refine SimC.bind_left (pureEq_eff hs₃
                          rl.ctor)
                          (fun s₃n ctorI hs₃ hQctorI => ?_)
                        subst hQctorI
                        refine SimC.bind_left (pureC_eff hs₃
                          (x := Expr.const rl.ctor ust))
                          (fun s₄ hd hs₄ hQh => ?_)
                        refine SimC.bind_left (mkAppNM_eff hs₄ hQh
                          (hmargs.append hQp))
                          (fun s₅ fab hs₅ hQfab => ?_)
                        have hQfab' : RelC fab
                            (Expr.mkAppN (.const rl.ctor ust)
                              (etaFabArgsE env T ust (Expr.getAppArgs tmaj) i
                                caps.etaFields)) := hQfab
                        refine SimC.pureB ?_
                        rw [wscopedB_spec' hQfab',
                          looseBVarsBounded_spec' hQfab',
                          leafGuard_spec' hQfab' rfl]
                        split
                        · rename_i hguard
                          have hwfab := Expr.WScoped.of_wscopedB
                            (by simp only [Bool.and_eq_true] at hguard
                                exact hguard.1.1)
                          -- the relocated synthetic-spine certificate
                          refine SimC.bind_left (constTyAtM_eff hs₅ hfj)
                            (fun s₅c tyCtor hs₅c hQty => ?_)
                          simp only [ConstantInfo.toConstantVal] at hQty
                          have hwty : Expr.WScoped d
                              (cvj.type.instantiateLevelParams
                                cvj.levelParams ust) := by
                            obtain ⟨htf, -⟩ := henv _ (find?_mem hfj)
                            exact wscoped_instLevels_of_not_hasFvar
                              htf _ _
                          refine SimC.bind (iotaCertsC_sim ih hs₅c hQty
                            hwty (hmargs.append hQp) (fun x hx => ?_))
                            (fun s₅d rc rc' hs₅d hPrc => ?_)
                          · rcases List.mem_append.mp hx with hx | hx
                            · exact hwtmaj.getAppArgs x hx
                            · unfold etaProjs at hx
                              split at hx
                              · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
                                simpa [Expr.WScoped] using hmaj
                              · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
                                refine Expr.WScoped.mkAppN
                                  (by simp [Expr.WScoped]) ?_
                                intro y hy
                                rcases List.mem_append.mp hy with hy | hy
                                · exact hwtmaj.getAppArgs y hy
                                · rw [List.mem_singleton.mp hy]
                                  exact hmaj
                          obtain rfl : rc = rc' := hPrc
                          cases rc with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            exact SimC.pure hs₅d ⟨hden, hmaj⟩
                          | true =>
                            simp only [↓reduceIte]
                            refine SimC.bind (structEtaCertWithC_sim hμ ih
                              henv hs₅d hQfab' hden rfl
                              hwfab hmaj hwtmaj)
                              (fun s₆ r r' hs₆ hPr => ?_)
                            obtain rfl : r = r' := hPr
                            cases r with
                            | true =>
                              simp only [↓reduceIte]
                              exact SimC.pure hs₆ ⟨hQfab', hwfab⟩
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              split
                              · refine SimC.bind (proofIrrelC_sim ih hs₆
                                  hQfab' hden hwfab hmaj)
                                  (fun s₇ r₂ r₂' hs₇ hPr₂ => ?_)
                                obtain rfl : r₂ = r₂' := hPr₂
                                cases r₂ with
                                | true =>
                                  simp only [↓reduceIte]
                                  exact SimC.pure hs₇ ⟨hQfab', hwfab⟩
                                | false =>
                                  simp only [Bool.false_eq_true,
                                    ↓reduceIte]
                                  exact SimC.pure hs₇ ⟨hden, hmaj⟩
                              · exact SimC.pure hs₆ ⟨hden, hmaj⟩
                        · exact SimC.pure hs₅ ⟨hden, hmaj⟩
                      · exact SimC.pure hs₂r ⟨hden, hmaj⟩
                    | bvar k =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | sort u =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | lit l =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | fvar ix t =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | app f' a' =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | lam t b' m =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | forallE t b' m =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | letE t v b' _ =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    | proj sn jx e' =>
                      exact SimC.pure hs₂ ⟨hden, hmaj⟩
                  · rw [if_neg hEta, if_neg hEta]
                    by_cases hAnd : T = andName
                    · rw [if_pos hAnd, if_pos hAnd]
                      refine SimC.bind (ih.inferIO hs hden hmaj)
                        (fun s₁ tm tmx hs₁ hP => ?_)
                      obtain ⟨htmd, hwtm⟩ := hP
                      refine SimC.bind (ih.whnf hs₁ htmd hwtm)
                        (fun s₂ tmaj tmajx hs₂ hP₂ => ?_)
                      obtain ⟨rfl, hwtmaj⟩ := hP₂
                      have hmargs : RelCL (Expr.getAppArgsC tmaj)
                          (Expr.getAppArgs tmaj) :=
                        Expr.getAppArgsC_spec _
                      refine SimC.pureB ?_
                      generalize hg : Expr.getAppFn tmaj = g
                      cases g with
                      | const T' ust =>
                        dsimp only
                        refine SimC.pureB ?_
                        refine SimC.bind_left (pureEq_eff hs₂ (T' == T))
                          (fun s₂b bq hs₂ hbq => ?_)
                        subst bq
                        rw [andRescueSlotsF_spec]
                        simp only [hmargs.length, beq_iff_eq]
                        split
                        · refine SimC.bind_left (pureEq_eff hs₂ T)
                            (fun s₂t TI hs₂ hQTI => ?_)
                          subst TI
                          refine SimC.bind_left
                            (projNodesC_eff T [0, 1] hs₂ hden)
                            (fun s₃ projs hs₃ hQp => ?_)
                          have hQp' : RelCL projs
                              [Expr.proj T 0 i, Expr.proj T 1 i] := hQp
                          refine SimC.bind_left (pureEq_eff hs₃ rl.ctor)
                            (fun s₃n ctorI hs₃ hQctorI => ?_)
                          subst hQctorI
                          refine SimC.bind_left (pureC_eff hs₃
                            (x := Expr.const rl.ctor ust))
                            (fun s₄ hd hs₄ hQh => ?_)
                          refine SimC.bind_left (mkAppNM_eff hs₄ hQh
                            (hmargs.append hQp'))
                            (fun s₅ fab hs₅ hQfab => ?_)
                          have hQfab' : RelC fab
                              (Expr.mkAppN (.const rl.ctor ust)
                                (Expr.getAppArgs tmaj ++
                                  [Expr.proj T 0 i, Expr.proj T 1 i])) := hQfab
                          refine SimC.pureB ?_
                          rw [wscopedB_spec' hQfab',
                            looseBVarsBounded_spec' hQfab',
                            leafGuard_spec' hQfab' rfl]
                          split
                          · rename_i hguard
                            have hwfab := Expr.WScoped.of_wscopedB
                              (by simp only [Bool.and_eq_true] at hguard
                                  exact hguard.1.1)
                            -- the relocated synthetic-spine certificate
                            refine SimC.bind_left (constTyAtM_eff hs₅ hfj)
                              (fun s₅c tyCtor hs₅c hQty => ?_)
                            simp only [ConstantInfo.toConstantVal] at hQty
                            have hwty : Expr.WScoped d
                                (cvj.type.instantiateLevelParams
                                  cvj.levelParams ust) := by
                              obtain ⟨htf, -⟩ := henv _ (find?_mem hfj)
                              exact wscoped_instLevels_of_not_hasFvar
                                htf _ _
                            refine SimC.bind (iotaCertsC_sim ih hs₅c hQty
                              hwty (hmargs.append hQp') (fun x hx => ?_))
                              (fun s₅d rc rc' hs₅d hPrc => ?_)
                            · rcases List.mem_append.mp hx with hx | hx
                              · exact hwtmaj.getAppArgs x hx
                              · have hx' : x = Expr.proj T 0 i ∨
                                    x = Expr.proj T 1 i := by simpa using hx
                                rcases hx' with rfl | rfl <;>
                                  simpa [Expr.WScoped] using hmaj
                            obtain rfl : rc = rc' := hPrc
                            cases rc with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              exact SimC.pure hs₅d ⟨hden, hmaj⟩
                            | true =>
                              simp only [↓reduceIte]
                              -- the fabrication's type against the major's
                              refine SimC.bind (ih.inferIO hs₅d hQfab' hwfab)
                                (fun s₅e tfab tfabx hs₅e hPtf => ?_)
                              obtain ⟨htfd, hwtf⟩ := hPtf
                              refine SimC.bind (ih.defeq hs₅e rfl
                                htfd hwtmaj hwtf)
                                (fun s₅f rd rd' hs₅f hPrd => ?_)
                              obtain rfl : rd = rd' := hPrd
                              cases rd with
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                exact SimC.pure hs₅f ⟨hden, hmaj⟩
                              | true =>
                                simp only [↓reduceIte]
                                refine SimC.bind (proofIrrelC_sim ih hs₅f
                                  hQfab' hden hwfab hmaj)
                                  (fun s₆ r r' hs₆ hPr => ?_)
                                obtain rfl : r = r' := hPr
                                cases r with
                                | true =>
                                  simp only [↓reduceIte]
                                  exact SimC.pure hs₆ ⟨hQfab', hwfab⟩
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  exact SimC.pure hs₆ ⟨hden, hmaj⟩
                          · exact SimC.pure hs₅ ⟨hden, hmaj⟩
                        · exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | bvar k =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | sort u =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | lit l =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | fvar ix t =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | app f' a' =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | lam t b' m =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | forallE t b' m =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | letE t v b' _ =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                      | proj sn jx e' =>
                        exact SimC.pure hs₂ ⟨hden, hmaj⟩
                    · rw [if_neg hAnd, if_neg hAnd]
                      exact SimC.pure hs ⟨hden, hmaj⟩
              | axiomInfo cv => exact SimC.pure hs ⟨hden, hmaj⟩
              | defnInfo cv v h => exact SimC.pure hs ⟨hden, hmaj⟩
              | thmInfo cv v => exact SimC.pure hs ⟨hden, hmaj⟩
              | ctorInfo cv nP' nF' => exact SimC.pure hs ⟨hden, hmaj⟩
              | recInfo cv mI rP rules' => exact SimC.pure hs ⟨hden, hmaj⟩
              | projInfo entry => exact SimC.pure hs ⟨hden, hmaj⟩
          | bvar k => exact SimC.pure hs ⟨hden, hmaj⟩
          | fvar ix t => exact SimC.pure hs ⟨hden, hmaj⟩
          | sort u => exact SimC.pure hs ⟨hden, hmaj⟩
          | app f' a' => exact SimC.pure hs ⟨hden, hmaj⟩
          | lam t b' m => exact SimC.pure hs ⟨hden, hmaj⟩
          | forallE t b' m => exact SimC.pure hs ⟨hden, hmaj⟩
          | letE t v b' _ => exact SimC.pure hs ⟨hden, hmaj⟩
          | lit l => exact SimC.pure hs ⟨hden, hmaj⟩
          | proj s'ᵢ j' e' => exact SimC.pure hs ⟨hden, hmaj⟩
        | axiomInfo cv => exact SimC.pure hs ⟨hden, hmaj⟩
        | defnInfo cv v h => exact SimC.pure hs ⟨hden, hmaj⟩
        | thmInfo cv v => exact SimC.pure hs ⟨hden, hmaj⟩
        | indInfo cv caps => exact SimC.pure hs ⟨hden, hmaj⟩
        | recInfo cv mI rP rules' => exact SimC.pure hs ⟨hden, hmaj⟩
        | projInfo entry => exact SimC.pure hs ⟨hden, hmaj⟩

end Walks

section Walks2

variable {env : Env md} {f : Nat}

/-- Port of `pinArgsI_eff`: the cached pin instantiations denote the
nested comparand's mapped list.  (The interned original's separate
`us : List LIdx` / `lus : List Level` pair collapses to the single
level list, so its `denoteLList` premise vanishes.) -/
theorem pinArgsC_eff (lps : List LevelParam) (us : List Level) :
    ∀ (ps : List (Expr md)) {s₀ : CState md}, CSOK mode env s₀ →
      ∀ {args : List (Expr md)} {xs : List (Expr md)} (t : Nat),
      RelCL args xs →
      CEff mode env s₀ (fun rs => RelCL rs
          (ps.map fun p => Expr.instSpine xs t
            (p.instantiateLevelParams lps us)))
        (pinArgsI lps us args t ps)
  | [], s₀, hs, args, xs, t, hargs => by
    exact CEff.pure hs RelCL.nil
  | p :: ps, s₀, hs, args, xs, t, hargs => by
    show CEff mode env s₀ _
      (pure p >>= fun praw =>
        instLevelParamsM lps us praw >>= fun pi =>
        instSpineM args t pi >>= fun r =>
        pinArgsI lps us args t ps >>= fun rs =>
        pure (r :: rs))
    refine CEff.bind (pureC_eff hs p) (fun s₁ praw hs₁ hQpr => ?_)
    refine CEff.bind (instLevelParamsM_eff hs₁ hQpr)
      (fun s₁' pi hs₁' hQp => ?_)
    refine CEff.bind (instSpineM_eff hs₁' hQp hargs)
      (fun s₂ r hs₂ hQr => ?_)
    refine CEff.bind (pinArgsC_eff lps us ps hs₂ t hargs)
      (fun s₃ rs hs₃ hQrs => ?_)
    exact CEff.pure hs₃ (RelCL.cons hQr hQrs)

/-- Port of `iotaIndexOkI_sim`: the canonical-index comparison (the ι
batch) simulates its fueled original. -/
theorem iotaIndexOkC_sim (ih : SSimC mode env f) {d : Nat} {mI rP cnP : Nat}
    {tyCtor : Expr md} {tyx : Expr md} {margs idx : List (Expr md)} {ys is : List (Expr md)}
    {s₀ : CState md} (hs : CSOK mode env s₀)
    (hty : RelC tyCtor tyx) (hwty : Expr.WScoped d tyx)
    (hmargs : RelCL margs ys) (hwys : ∀ y ∈ ys, Expr.WScoped d y)
    (hidx : RelCL idx is) (hwis : ∀ x ∈ is, Expr.WScoped d x) :
    SimC mode env s₀ RelVC
      (iotaIndexOkI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d mI rP cnP
        tyCtor margs idx)
      (iotaIndexOk (fueledFns mode env) env d mI rP cnP tyx ys is) := by
  by_cases hmr : mI = rP
  · simp only [iotaIndexOkI, iotaIndexOk, if_pos hmr]
    exact SimC.pure hs rfl
  · simp only [iotaIndexOkI, iotaIndexOk, if_neg hmr]
    refine SimC.bind_left (piResidualM_eff hs hty hmargs)
      (fun s₁ ores hs₁ hQres => ?_)
    cases hresx : piResidual tyx ys with
    | none =>
      rw [hresx] at hQres
      cases ores with
      | none => exact SimC.pure hs₁ rfl
      | some res => exact nomatch hQres
    | some residual =>
      rw [hresx] at hQres
      cases ores with
      | none => exact nomatch hQres
      | some res =>
        have hresd : RelC res residual := hQres
        have hresW : Expr.WScoped d residual :=
          piResidual_WScoped hresx hwty hwys
        obtain rfl := hresd
        dsimp only
        refine SimC.pureB ?_
        have hres : RelCL (Expr.getAppArgsC res) (Expr.getAppArgs res) :=
          Expr.getAppArgsC_spec res
        exact defEqListC_sim ih hs₁ (hres.drop cnP) hidx
          (fun x hx => hresW.getAppArgs x (List.mem_of_mem_drop hx)) hwis

/-- A `Bool`-valued block that chains two lookups and three checks and
is then branched on, is the nested chain that branches after each
check: a failed check leaves the later lookups undone on both sides,
and a passed one reaches the same continuation.  The ι step's
certificate family is written in the first shape (one `certAtI`, so
`.trusted` omits the lookups with the checks that read them), its pure
comparand in the second. -/
private theorem certBlock_reshape {α β γ : Type}
    (A : (CheckCM md) α) (B : α → (CheckCM md) Bool) (C : (CheckCM md) β)
    (D E : β → (CheckCM md) Bool) (F : (CheckCM md) (Option γ)) :
    ((A >>= fun a =>
        B a >>= fun r₂ =>
        if r₂ then
          C >>= fun b =>
          D b >>= fun r₃ =>
          if r₃ then E b else pure false
        else pure false) >>= fun ok =>
      if ok then F else pure none)
      = (A >>= fun a =>
          B a >>= fun r₂ =>
          if r₂ then
            C >>= fun b =>
            D b >>= fun r₃ =>
            if r₃ then
              E b >>= fun r₄ =>
              if r₄ then F else pure none
            else pure none
          else pure none) := by
  simp only [bind_assoc]
  congr 1
  funext a
  congr 1
  funext r₂
  cases r₂ with
  | false => simp
  | true =>
    simp only [if_true, bind_assoc]
    congr 1
    funext b
    congr 1
    funext r₃
    cases r₃ with
    | false => simp
    | true => simp only [if_true]

private theorem extract_zero_toList {α : Type} (a : Array α) (n : Nat) :
    (a.extract 0 n).toList = a.toList.take n := by
  simp [Array.toList_extract]

private theorem extract_toList {α : Type} (a : Array α) (s e : Nat) :
    (a.extract s e).toList = (a.toList.take e).drop s := by
  simp [Array.toList_extract, List.drop_take]

private theorem extract_to_size_toList {α : Type} (a : Array α) (s : Nat) :
    (a.extract s a.size).toList = a.toList.drop s := by
  rw [extract_toList, show a.size = a.toList.length from rfl, List.take_length]

private theorem extract_rev_succ {α : Type} (a : Array α) {s i : Nat} (hs : s ≤ i) (hi : i < a.size) :
    (a.extract s (i + 1)).toList.reverse = a[i] :: (a.extract s i).toList.reverse := by
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_drop_take, List.extract_eq_drop_take]
  have htake : (a.toList.drop s).take (i + 1 - s) =
      (a.toList.drop s).take (i - s) ++ [a[i]] := by
    have hlt : i - s < (a.toList.drop s).length := by
      simp only [List.length_drop]; have : a.toList.length = a.size := rfl; omega
    have hsub : i + 1 - s = (i - s) + 1 := by omega
    rw [hsub, List.take_succ_eq_append_getElem hlt]
    simp only [List.getElem_drop]
    have hidx : s + (i - s) = i := by omega
    simp [hidx]
  rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem extract_slice_cons {α : Type} (a : Array α) {i stop : Nat}
    (hi : i < stop) (hsz : i < a.size) :
    (a.extract i stop).toList = a[i] :: (a.extract (i + 1) stop).toList := by
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_drop_take, List.extract_eq_drop_take]
  have h1 : stop - i = (stop - (i + 1)) + 1 := by omega
  rw [h1, List.drop_eq_getElem_cons (show i < a.toList.length from hsz), List.take_succ_cons]
  rfl

private theorem extract_slice_nil {α : Type} (a : Array α) {i stop : Nat}
    (h : ¬ (i < stop ∧ i < a.size)) :
    (a.extract i stop).toList = [] := by
  rw [Array.toList_extract, List.extract_eq_drop_take]
  by_cases h1 : i < stop
  · have hge : a.toList.length ≤ i := by
      have : a.toList.length = a.size := rfl; omega
    rw [List.drop_of_length_le hge, List.take_nil]
  · have h0 : stop - i = 0 := by omega
    rw [h0, List.take_zero]

private theorem mkAppN_append_eq {md : Mode} (f : Expr md) (xs ys : List (Expr md)) :
    Expr.mkAppN (Expr.mkAppN f xs) ys = Expr.mkAppN f (xs ++ ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem mkAppN_append_one' {md : Mode} (f : Expr md) (l : List (Expr md)) (a : Expr md) :
    Expr.mkAppN f (l ++ [a]) = .app (Expr.mkAppN f l) a := by
  rw [← mkAppN_append_eq]; rfl

/-! ## B12 algebraic lemmas: `pushRange`, `dropArgsC`, `foldPrefixP`, `iotaReduct_folded_eq` -/

theorem pushRange_toList (acc a : Array (Expr md)) (i j : Nat) :
    (pushRange acc a i j).toList = acc.toList ++ (a.toList.take j).drop i := by
  unfold pushRange
  split
  · next h =>
    rw [pushRange_toList (acc.push a[i]) a (i + 1) j, Array.toList_push, List.append_assoc]
    congr 1
    have hlt : i < (a.toList.take j).length := by
      rw [List.length_take]; have : a.toList.length = a.size := rfl; omega
    rw [List.drop_eq_getElem_cons hlt, List.getElem_take]
    rfl
  · next h =>
    have hnil : (a.toList.take j).drop i = [] := by
      apply List.drop_of_length_le
      rw [List.length_take]; have : a.toList.length = a.size := rfl; omega
    rw [hnil, List.append_nil]
termination_by j - i

theorem iotaVals_toList (args margs : Array (Expr md)) (p q : Nat) :
    (iotaVals args p margs q).toList = args.toList.take p ++ margs.toList.drop q := by
  unfold iotaVals
  rw [pushRange_toList, pushRange_toList]
  have h1 : (Array.emptyWithCapacity (p + (margs.size - q)) : Array (Expr md)).toList = [] := by
    simp
  rw [h1, List.nil_append, List.drop_zero,
    show margs.toList.take margs.size = margs.toList from List.take_of_length_le (by simp)]

theorem iotaValsAt_toList (pn : Expr md) (args margs : Array (Expr md)) (p q : Nat) :
    (iotaValsAt pn args p margs q).toList = pn :: (args.toList.take p ++ margs.toList.drop q) := by
  unfold iotaValsAt
  rw [pushRange_toList, pushRange_toList]
  have h1 : ((Array.emptyWithCapacity (p + 1 + (margs.size - q)) : Array (Expr md)).push pn).toList = [pn] := by
    simp
  rw [h1, List.drop_zero, List.singleton_append, List.cons_append,
    show margs.toList.take margs.size = margs.toList from List.take_of_length_le (by simp)]

theorem dropArgsC_mkAppN_list (f : Expr md) :
    ∀ (k : Nat) (l : List (Expr md)), k ≤ l.length →
      dropArgsC k (Expr.mkAppN f l) = Expr.mkAppN f (l.take (l.length - k)) := by
  intro k
  induction k with
  | zero =>
    intro l _
    rw [Nat.sub_zero, List.take_length]
    cases Expr.mkAppN f l <;> rfl
  | succ k ih =>
    intro l hk
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
      · subst h; simp at hk
      · exact ⟨l', a, by rw [h, List.concat_eq_append]⟩
    simp only [List.length_append, List.length_singleton] at hk ⊢
    rw [mkAppN_append_one', dropArgsC, ih l' (by omega),
      show l'.length + 1 - (k + 1) = l'.length - k by omega,
      List.take_append_of_le_length (by omega)]

theorem dropArgsC_mkAppN (f : Expr md) (A : Array (Expr md)) (m : Nat) :
    dropArgsC (A.size - m) (Expr.mkAppN f A.toList) = Expr.mkAppN f (A.toList.take m) := by
  rw [← Array.length_toList, dropArgsC_mkAppN_list f _ _ (by omega)]
  congr 1
  by_cases h : m ≤ A.toList.length
  · rw [show A.toList.length - (A.toList.length - m) = m by omega]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem looseBVarsBounded_mkAppN_inv {k : Nat} :
    ∀ {xs : List (Expr md)} {f : Expr md}, (Expr.mkAppN f xs).looseBVarsBounded k = true →
      f.looseBVarsBounded k = true ∧ ∀ x ∈ xs, x.looseBVarsBounded k = true := by
  intro xs
  induction xs with
  | nil => intro f h; exact ⟨h, by simp⟩
  | cons y ys ih =>
    intro f h
    obtain ⟨hfy, hys⟩ := ih (f := .app f y) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hfy
    refine ⟨hfy.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfy.2
    · exact hys x hx

theorem instantiateList_append_of_bounded {vs ws : List (Expr md)} {L : Nat}
    (hL : L ≤ vs.length) :
    ∀ (e : Expr md) (c : Nat), e.looseBVarsBounded (c + L) = true →
      Expr.instantiateList e (vs ++ ws) c = Expr.instantiateList e vs c := by
  intro e
  induction e with
  | bvar j =>
    intro c hb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    rw [Expr.instantiateList, Expr.instantiateList]
    by_cases hj : j < c
    · simp [hj]
    · have h1 : j - c < vs.length := by omega
      have h2 : j - c < (vs ++ ws).length := by simp; omega
      simp only [hj, ↓reduceIte, h1, h2, ↓reduceDIte, List.getElem_append_left h1,
        List.take_append_of_le_length (Nat.le_of_lt h1)]
  | app f a ihf iha =>
    intro c hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.instantiateList, ihf c hb.1, iha c hb.2]
  | lam ty b m iht ihb =>
    intro c hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.instantiateList, iht c hb.1,
      ihb (c + 1) (by rw [show c + 1 + L = c + L + 1 by omega]; exact hb.2)]
  | forallE ty b m iht ihb =>
    intro c hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.instantiateList, iht c hb.1,
      ihb (c + 1) (by rw [show c + 1 + L = c + L + 1 by omega]; exact hb.2)]
  | letE ty v b l iht ihv ihb =>
    intro c hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.instantiateList, iht c hb.1.1, ihv c hb.1.2,
      ihb (c + 1) (by rw [show c + 1 + L = c + L + 1 by omega]; exact hb.2)]
  | proj sn i sub ih =>
    intro c hb
    simp only [Expr.looseBVarsBounded] at hb
    rw [Expr.instantiateList, Expr.instantiateList, ih c hb]
  | fvar => intro c _; simp [Expr.instantiateList]
  | sort => intro c _; simp [Expr.instantiateList]
  | const => intro c _; simp [Expr.instantiateList]
  | lit => intro c _; simp [Expr.instantiateList]

theorem prefixNodeB_eq {r : Key md} {us : List Level} :
    ∀ {m k : Nat} {e : Expr md}, prefixNodeB r us m k e = true → e = prefixNode r us m k := by
  intro m
  induction m with
  | zero =>
    intro k e h
    cases e <;> simp_all [prefixNodeB, prefixNode]
  | succ m ih =>
    intro k e h
    match e, h with
    | .app f (.bvar i), h =>
      simp only [prefixNodeB, Bool.and_eq_true, beq_iff_eq] at h
      rw [ih h.2, h.1]; rfl

theorem instantiateList_prefixNode {r : Key md} {us : List Level} {vs : List (Expr md)} {c : Nat} :
    ∀ (m n : Nat), n + m ≤ vs.length →
      (∀ x ∈ (vs.drop n).take m, x.looseBVarsBounded 0 = true) →
      Expr.instantiateList (prefixNode r us m (c + n)) vs c
        = Expr.mkAppN (.const r us) ((vs.drop n).take m).reverse := by
  intro m
  induction m with
  | zero => intro n _ _; simp [prefixNode, Expr.instantiateList, Expr.mkAppN]
  | succ m ih =>
    intro n hle hcl
    have hn : n < vs.length := by omega
    have hd : (vs.drop n).take (m + 1) = vs[n] :: (vs.drop (n + 1)).take m := by
      rw [List.drop_eq_getElem_cons hn, List.take_succ_cons]
    rw [hd] at hcl ⊢
    have hx : vs[n].looseBVarsBounded 0 = true := hcl _ (List.mem_cons_self ..)
    rw [prefixNode, Expr.instantiateList,
      show c + n + 1 = c + (n + 1) by omega, ih (n + 1) (by omega)
        (fun x hx => hcl x (List.mem_cons_of_mem _ hx)),
      List.reverse_cons, mkAppN_append_one']
    congr 1
    rw [Expr.instantiateList]
    simp only [show ¬ c + n < c by omega, ↓reduceIte, show c + n - c = n by omega, hn,
      ↓reduceDIte]
    exact instantiateList_eq_self (looseBVarsBounded_mono (Nat.zero_le c) hx)

theorem instantiateList_foldPrefixP {r : Key md} {us : List Level} {rP n : Nat}
    {vs : List (Expr md)} {P : Expr md} (hlen : vs.length = n + rP)
    (hcl : ∀ x ∈ (vs.drop n).take rP, x.looseBVarsBounded 0 = true)
    (hP : P = Expr.mkAppN (.const r us) ((vs.drop n).take rP).reverse) :
    ∀ (e : Expr md) (c : Nat), e.looseBVarsBounded (c + (n + rP)) = true →
      Expr.instantiateList (foldPrefixP r us rP e (c + n)) (vs ++ [P]) c
        = Expr.instantiateList e vs c := by
  have hPb : P.looseBVarsBounded 0 = true := by
    rw [hP]
    have : ∀ (xs : List (Expr md)) (f : Expr md), f.looseBVarsBounded 0 = true →
        (∀ x ∈ xs, x.looseBVarsBounded 0 = true) → (Expr.mkAppN f xs).looseBVarsBounded 0 = true := by
      intro xs
      induction xs with
      | nil => intro f hf _; exact hf
      | cons x xs ih =>
        intro f hf hxs
        exact ih _ (by simp [Expr.looseBVarsBounded, hf, hxs x (List.mem_cons_self ..)])
          (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    exact this _ _ (by simp [Expr.looseBVarsBounded]) (fun x hx => hcl x (List.mem_reverse.mp hx))
  have hsame : ∀ (e : Expr md) (c : Nat), e.looseBVarsBounded (c + (n + rP)) = true →
      Expr.instantiateList e (vs ++ [P]) c = Expr.instantiateList e vs c :=
    instantiateList_append_of_bounded (by omega)
  intro e
  induction e with
  | app f a ihf iha =>
    intro c hb
    rw [foldPrefixP.eq_def]
    split
    · exact hsame _ c hb
    · dsimp only
      split
      · rename_i hp
        rw [prefixNodeB_eq hp, instantiateList_prefixNode rP n (by omega) hcl, Expr.mkBvar_eq,
          Expr.instantiateList]
        have h1 : vs.length < (vs ++ [P]).length := by simp
        simp only [show ¬ c + n + rP < c by omega, ↓reduceIte,
          show c + n + rP - c = vs.length by omega, h1, ↓reduceDIte,
          List.getElem_concat_length, List.take_left']
        rw [instantiateList_eq_self (looseBVarsBounded_mono (Nat.zero_le c) hPb), hP]
      · simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
        rw [Expr.mkApp, Expr.instantiateList, Expr.instantiateList, ihf c hb.1, iha c hb.2]
  | lam ty b m iht ihb =>
    intro c hb
    rw [foldPrefixP.eq_def]
    split
    · exact hsame _ c hb
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      dsimp only
      rw [Expr.mkLam, Expr.instantiateList, Expr.instantiateList, iht c hb.1,
        show c + n + 1 = (c + 1) + n by omega,
        ihb (c + 1) (by rw [show c + 1 + (n + rP) = c + (n + rP) + 1 by omega]; exact hb.2)]
  | forallE ty b m iht ihb =>
    intro c hb
    rw [foldPrefixP.eq_def]
    split
    · exact hsame _ c hb
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      dsimp only
      rw [Expr.mkForallE, Expr.instantiateList, Expr.instantiateList, iht c hb.1,
        show c + n + 1 = (c + 1) + n by omega,
        ihb (c + 1) (by rw [show c + 1 + (n + rP) = c + (n + rP) + 1 by omega]; exact hb.2)]
  | letE ty v b l iht ihv ihb =>
    intro c hb
    rw [foldPrefixP.eq_def]
    split
    · exact hsame _ c hb
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      dsimp only
      rw [Expr.mkLetE, Expr.instantiateList, Expr.instantiateList, iht c hb.1.1, ihv c hb.1.2,
        show c + n + 1 = (c + 1) + n by omega,
        ihb (c + 1) (by rw [show c + 1 + (n + rP) = c + (n + rP) + 1 by omega]; exact hb.2)]
  | proj sn i sub ih =>
    intro c hb
    rw [foldPrefixP.eq_def]
    split
    · exact hsame _ c hb
    · simp only [Expr.looseBVarsBounded] at hb
      dsimp only
      rw [Expr.mkProj, Expr.instantiateList, Expr.instantiateList, ih c hb]
  | bvar | fvar | sort | const | lit =>
    intro c hb
    rw [foldPrefixP.eq_def]
    split
    · exact hsame _ c hb
    · exact hsame _ c hb

theorem looseBVarsBounded_lamBodyN :
    ∀ (k : Nat) {e : Expr md} {d : Nat},
      e.looseBVarsBounded d = true → (lamBodyN k e).looseBVarsBounded (d + k) = true
  | 0, _, _, h => h
  | k + 1, .lam _ body _, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have h1 := looseBVarsBounded_lamBodyN k h.2
    rw [show d + 1 + k = d + (k + 1) by omega] at h1
    exact h1
  | k + 1, .bvar _, d, h | k + 1, .fvar _ _, d, h | k + 1, .sort _, d, h
  | k + 1, .const _ _, d, h | k + 1, .app _ _, d, h | k + 1, .forallE _ _ _, d, h
  | k + 1, .letE _ _ _ _, d, h | k + 1, .lit _, d, h | k + 1, .proj _ _ _, d, h =>
    looseBVarsBounded_mono (by omega) h

theorem looseBVarsBounded_instLevelParams {lps : List LevelParam} {us : List Level} :
    ∀ {e : Expr md} {k : Nat},
      e.looseBVarsBounded k = true → (e.instantiateLevelParams lps us).looseBVarsBounded k = true
  | .bvar _, _, h => h
  | .fvar _ _, _, h => h
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨looseBVarsBounded_instLevelParams h.1, looseBVarsBounded_instLevelParams h.2⟩
  | .lam ty b _, k, h => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨looseBVarsBounded_instLevelParams h.1, looseBVarsBounded_instLevelParams h.2⟩
  | .forallE ty b _, k, h => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨looseBVarsBounded_instLevelParams h.1, looseBVarsBounded_instLevelParams h.2⟩
  | .letE ty v b _, k, h => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨looseBVarsBounded_instLevelParams h.1.1, looseBVarsBounded_instLevelParams h.1.2⟩,
      looseBVarsBounded_instLevelParams h.2⟩
  | .proj _ _ sub, k, h => by
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded] at h ⊢
    exact looseBVarsBounded_instLevelParams h

theorem lamBodyN_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ (k : Nat) (e : Expr md),
      (lamBodyN k e).instantiateLevelParams lps us = lamBodyN k (e.instantiateLevelParams lps us)
  | 0, _ => rfl
  | k + 1, .lam _ body _ => lamBodyN_instantiateLevelParams lps us k body
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .forallE _ _ _ | _ + 1, .letE _ _ _ _
  | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

/-- **The ι reduct, from the folded body** (B12 / con-leche #670). -/
theorem iotaReduct_folded_eq {rl : RecRule md} {c : Key md} {lps : List LevelParam}
    {us : List Level} {A M : Array (Expr md)} {rP i : Nat}
    (hb : rl.rhs.looseBVarsBounded 0 = true)
    (hkA : rP ≤ A.size) (hM : M.size = i + rl.nfields)
    (hcl : (Expr.mkAppN (.const c us) (A.toList.take rP)).looseBVarsBounded 0 = true) :
    Expr.instantiateRev (foldedRuleBody c lps us rP rl)
        (iotaValsAt (Expr.mkAppN (.const c us) (A.toList.take rP)) A rP M i) =
      ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams lps us).instantiateList
        (A.toList.take rP ++ M.toList.drop i).reverse := by
  have hT : (A.toList.take rP).length = rP := by
    rw [List.length_take]; have : A.toList.length = A.size := rfl; omega
  have hD : (M.toList.drop i).length = rl.nfields := by
    rw [List.length_drop]; have : M.toList.length = M.size := rfl; omega
  have hvs : ((A.toList.take rP ++ M.toList.drop i).reverse.drop rl.nfields).take rP
      = (A.toList.take rP).reverse := by
    rw [List.reverse_append, List.drop_append_of_le_length (by simp [hD]),
      List.drop_of_length_le (by simp [hD]), List.nil_append,
      List.take_of_length_le (by simp [hT])]
  rw [Expr.instantiateRev_spec, iotaValsAt_toList, List.reverse_cons, foldedRuleBody]
  have hlen : (A.toList.take rP ++ M.toList.drop i).reverse.length = rl.nfields + rP := by
    simp [hT, hD]
  have hcl' : ∀ x ∈ ((A.toList.take rP ++ M.toList.drop i).reverse.drop rl.nfields).take rP,
      x.looseBVarsBounded 0 = true := by
    rw [hvs]
    intro x hx
    exact (looseBVarsBounded_mkAppN_inv hcl).2 x (List.mem_reverse.mp hx)
  have hP : Expr.mkAppN (.const c us) (A.toList.take rP) =
      Expr.mkAppN (.const c us) (((A.toList.take rP ++ M.toList.drop i).reverse.drop rl.nfields).take rP).reverse := by
    rw [hvs, List.reverse_reverse]
  have hbodyB : ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams lps us).looseBVarsBounded
      (0 + (rl.nfields + rP)) = true := by
    rw [show 0 + (rl.nfields + rP) = 0 + (rP + rl.nfields) by omega]
    exact looseBVarsBounded_instLevelParams (looseBVarsBounded_lamBodyN (rP + rl.nfields) hb)
  have hmain := instantiateList_foldPrefixP (r := c) (us := us) (rP := rP) (n := rl.nfields)
    hlen hcl' hP ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams lps us) 0 hbodyB
  simpa using hmain

/-! ## Array-slice ι check simulations -/

theorem defEqArrSliceC_sim (ih : SSimC mode env f) {d : Nat}
    {a b : Array (Expr md)} (ia stopA ib stopB : Nat) {s₀ : CState md}
    (hs : CSOK mode env s₀)
    (hwa : ∀ x ∈ (a.extract ia stopA).toList, Expr.WScoped d x)
    (hwb : ∀ x ∈ (b.extract ib stopB).toList, Expr.WScoped d x) :
    SimC mode env s₀ RelVC
      (defEqArrSliceI (coreKnotI mode (mkFEnv env) f) d a ia stopA b ib stopB)
      (defEqList (fueledFns mode env) env d
        (a.extract ia stopA).toList (b.extract ib stopB).toList) := by
  unfold defEqArrSliceI
  by_cases ha : ia < stopA ∧ ia < a.size
  · rw [dif_pos ha]
    rw [extract_slice_cons a ha.1 ha.2] at hwa ⊢
    by_cases hb : ib < stopB ∧ ib < b.size
    · rw [dif_pos hb]
      rw [extract_slice_cons b hb.1 hb.2] at hwb ⊢
      show SimC mode env s₀ RelVC
        ((coreKnotI mode (mkFEnv env) f).defeq d a[ia] b[ib] >>= fun ok =>
          if ok then defEqArrSliceI (coreKnotI mode (mkFEnv env) f) d a (ia + 1) stopA b (ib + 1) stopB
          else pure false)
        ((fueledFns mode env).defeq d a[ia] b[ib] >>= fun ok =>
          if ok then defEqList (fueledFns mode env) env d
            (a.extract (ia + 1) stopA).toList (b.extract (ib + 1) stopB).toList
          else pure false)
      refine SimC.bind (ih.defeq hs rfl rfl (hwa _ (List.mem_cons_self ..)) (hwb _ (List.mem_cons_self ..)))
        fun s₁ ok ok' hs₁ hPok => ?_
      obtain rfl : ok = ok' := hPok
      cases ok with
      | false => exact SimC.pure hs₁ rfl
      | true =>
        exact defEqArrSliceC_sim ih (ia + 1) stopA (ib + 1) stopB hs₁
          (fun x hx => hwa x (List.mem_cons_of_mem _ hx))
          (fun x hx => hwb x (List.mem_cons_of_mem _ hx))
    · rw [dif_neg hb, extract_slice_nil b hb]
      exact SimC.pure hs rfl
  · rw [dif_neg ha, extract_slice_nil a ha]
    by_cases hb : ib < stopB ∧ ib < b.size
    · rw [extract_slice_cons b hb.1 hb.2]
      have hbt : (decide (ib < stopB) && decide (ib < b.size)) = true := by
        simp [hb.1, hb.2]
      rw [hbt]; exact SimC.pure hs rfl
    · rw [extract_slice_nil b hb]
      have hbf : (decide (ib < stopB) && decide (ib < b.size)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : ib < stopB
        · right; intro h2; exact hb ⟨h1, h2⟩
        · left; exact h1
      rw [hbf]; exact SimC.pure hs rfl
termination_by stopA - ia

/-- Continuation-passing simulation for `iotaCertsArrGo`: covers both
`iotaCertsArrI` (`tail = []`) and `iotaCertsArrPlusI` (`tail = [last]`). -/
theorem iotaCertsArrGo_sim (ih : SSimC mode env f) {d : Nat} {lic : Bool}
    {args : Array (Expr md)} {stop : Nat} {tail : List (Expr md)}
    {kI : Expr md → Nat → (CheckCM md) Bool}
    (hk : ∀ {ty' : Expr md} {s' : Nat} {s : CState md},
      s' ≤ stop → CSOK mode env s →
      Expr.WScoped d (ty'.instantiateList (args.extract s' stop).toList.reverse) →
      SimC mode env s RelVC (kI ty' s')
        (iotaCerts (fueledFns mode env) env d lic
          (ty'.instantiateList (args.extract s' stop).toList.reverse) tail))
    (hstop : stop ≤ args.size)
    (ty : Expr md) (st i : Nat) (hsi : st ≤ i) (hist : i ≤ stop) {s₀ : CState md}
    (hs : CSOK mode env s₀)
    (hwty : Expr.WScoped d (ty.instantiateList (args.extract st i).toList.reverse))
    (hwargs : ∀ x ∈ (args.extract i stop).toList, Expr.WScoped d x) :
    SimC mode env s₀ RelVC
      (iotaCertsArrGo (coreKnotI mode (mkFEnv env) f) d lic ty args st i stop >>= fun o =>
        match o with
        | some (ty', s') => kI ty' s'
        | none => pure false)
      (iotaCerts (fueledFns mode env) env d lic
        (ty.instantiateList (args.extract st i).toList.reverse)
        ((args.extract i stop).toList ++ tail)) := by
  rw [iotaCertsArrGo]
  by_cases hi : i < stop ∧ i < args.size
  · rw [dif_pos hi, extract_slice_cons args hi.1 hi.2, List.cons_append]
    dsimp only
    have hwarg : Expr.WScoped d args[i] :=
      hwargs args[i] (by rw [extract_slice_cons args hi.1 hi.2]; exact List.mem_cons_self ..)
    have hwrest : ∀ x ∈ (args.extract (i + 1) stop).toList, Expr.WScoped d x :=
      fun x hx => hwargs x (by rw [extract_slice_cons args hi.1 hi.2]; exact List.mem_cons_of_mem _ hx)
    cases ty with
    | forallE dom body mb =>
      dsimp only
      have htyInst : (Expr.forallE dom body mb).instantiateList (args.extract st i).toList.reverse =
          .forallE (dom.instantiateList (args.extract st i).toList.reverse)
            (body.instantiateList (args.extract st i).toList.reverse 1) mb := by
        simp [Expr.instantiateList]
      have hwtb : Expr.WScoped d (dom.instantiateList (args.extract st i).toList.reverse) ∧
          Expr.WScoped d (body.instantiateList (args.extract st i).toList.reverse 1) := by
        rw [htyInst] at hwty; simpa only [Expr.WScoped] using hwty
      have hwsub : Expr.WScoped d (body.instantiateList (args.extract st (i + 1)).toList.reverse) := by
        rw [extract_rev_succ args hsi hi.2, Expr.instantiateList_cons]
        exact Expr.WScoped.instantiate1_gen hwarg 0 hwtb.2
      rw [htyInst]
      by_cases hskip : (lic && mb.pw.isNever) = true
      · rw [if_pos hskip]
        show SimC mode env s₀ RelVC _
          (if lic && mb.pw.isNever then
            iotaCerts (fueledFns mode env) env d lic
              ((body.instantiateList (args.extract st i).toList.reverse 1).instantiate1 args[i])
              ((args.extract (i + 1) stop).toList ++ tail)
          else _)
        rw [if_pos hskip, ← Expr.instantiateList_cons, ← extract_rev_succ args hsi hi.2]
        exact iotaCertsArrGo_sim ih hk hstop body st (i + 1) (by omega) (by omega) hs hwsub hwrest
      · rw [if_neg hskip]
        simp only [bind_assoc]
        show SimC mode env s₀ RelVC _
          (if lic && mb.pw.isNever then _
           else
             (fueledFns mode env).inferIO d args[i] >>= fun ta =>
             (fueledFns mode env).defeq d ta (dom.instantiateList (args.extract st i).toList.reverse) >>= fun ok =>
             if ok then
               iotaCerts (fueledFns mode env) env d lic
                 ((body.instantiateList (args.extract st i).toList.reverse 1).instantiate1 args[i])
                 ((args.extract (i + 1) stop).toList ++ tail)
             else pure false)
        rw [if_neg hskip]
        have hdomEq : Expr.instantiateRevRange dom args st i =
            dom.instantiateList (args.extract st i).toList.reverse :=
          Expr.instantiateRevRange_spec
        refine SimC.bind (ih.inferIO hs rfl hwarg) fun s₁ ta tax hs₁ hP => ?_
        obtain ⟨htad, hwta⟩ := hP
        refine SimC.bind (ih.defeq hs₁ htad hdomEq hwta hwtb.1) fun s₂ ok ok' hs₂ hPok => ?_
        obtain rfl : ok = ok' := hPok
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
          exact SimC.pure hs₂ rfl
        | true =>
          simp only [↓reduceIte]
          rw [← Expr.instantiateList_cons, ← extract_rev_succ args hsi hi.2]
          exact iotaCertsArrGo_sim ih hk hstop body st (i + 1) (by omega) (by omega) hs₂ hwsub hwrest
    | bvar idx =>
      dsimp only
      by_cases hsi' : st < i
      · rw [if_pos hsi']
        have htyEq : Expr.instantiateRevRange (.bvar idx) args st i =
            (Expr.bvar idx).instantiateList (args.extract st i).toList.reverse :=
          Expr.instantiateRevRange_spec
        have hnil : (args.extract i i).toList.reverse = [] := by simp [Array.toList_extract]
        have hrec := iotaCertsArrGo_sim ih hk hstop
          (Expr.instantiateRevRange (.bvar idx) args st i) i i (Nat.le_refl i) hist hs
          (by rw [hnil, Expr.instantiateList_nil, htyEq]; exact hwty) hwargs
        rw [hnil, Expr.instantiateList_nil,
          extract_slice_cons args hi.1 hi.2, List.cons_append] at hrec
        rw [← htyEq]
        exact hrec
      · rw [if_neg hsi']
        have heq : st = i := by omega
        subst heq
        have hnil : (args.extract st st).toList.reverse = [] := by simp [Array.toList_extract]
        rw [hnil, Expr.instantiateList_nil]
        exact SimC.pure hs rfl
    | sort _ | const _ _ | lit _ | fvar _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
      dsimp only
      simp only [Expr.instantiateList]
      exact SimC.pure hs rfl
  · rw [dif_neg hi]
    have hieq : i = stop := by omega
    subst hieq
    have hnil : (args.extract i i).toList = [] := by simp [Array.toList_extract]
    rw [hnil, List.nil_append]
    simpa only [pure_bind] using hk hsi hs hwty
termination_by (stop - i, i - st)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

theorem iotaCertsArrC_sim (ih : SSimC mode env f) {d : Nat} {lic : Bool}
    {ty : Expr md} {args : Array (Expr md)} {stop : Nat} {s₀ : CState md}
    (hstop : stop ≤ args.size) (hs : CSOK mode env s₀)
    (hwty : Expr.WScoped d ty)
    (hwargs : ∀ x ∈ (args.extract 0 stop).toList, Expr.WScoped d x) :
    SimC mode env s₀ RelVC
      (iotaCertsArrI (coreKnotI mode (mkFEnv env) f) d lic ty args stop)
      (iotaCerts (fueledFns mode env) env d lic ty (args.extract 0 stop).toList) := by
  unfold iotaCertsArrI
  have h := iotaCertsArrGo_sim ih (d := d) (lic := lic) (args := args) (stop := stop) (tail := [])
    (kI := fun _ _ => pure true)
    (fun _ hs' _ => SimC.pure hs' rfl) hstop ty 0 0 (Nat.le_refl 0) (Nat.zero_le stop) hs
    (by simp [Expr.instantiateList_nil]; exact hwty) hwargs
  simp only [List.extract_eq_drop_take, Nat.sub_zero, List.take_zero,
    List.reverse_nil, Expr.instantiateList_nil, List.append_nil, Array.toList_extract] at h ⊢
  intro v' s' hr
  refine h v' s' ?_
  dsimp only [bind, StateT.bind, Except.bind] at hr ⊢
  cases hgo : iotaCertsArrGo (coreKnotI mode (mkFEnv env) f) d lic ty args 0 0 stop s₀ with
  | error e => rw [hgo] at hr; exact nomatch hr
  | ok p =>
    rw [hgo] at hr
    rcases p with ⟨o, s₁⟩
    rcases o with _ | ⟨ty', s''⟩ <;> exact hr

private theorem fueledM_bind_pure {α : Type} (x : FueledM md α) :
    (x >>= pure) = x := by
  apply Subtype.ext; funext F
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure]
  cases x.val F <;> rfl

theorem iotaCertsArrPlusC_sim (ih : SSimC mode env f) {d : Nat} {lic : Bool}
    {ty : Expr md} {args : Array (Expr md)} {stop : Nat} {last : Expr md} {s₀ : CState md}
    (hstop : stop ≤ args.size) (hs : CSOK mode env s₀)
    (hwty : Expr.WScoped d ty)
    (hwargs : ∀ x ∈ (args.extract 0 stop).toList, Expr.WScoped d x)
    (hwlast : Expr.WScoped d last) :
    SimC mode env s₀ RelVC
      (iotaCertsArrPlusI (coreKnotI mode (mkFEnv env) f) d lic ty args stop last)
      (iotaCerts (fueledFns mode env) env d lic ty ((args.extract 0 stop).toList ++ [last])) := by
  unfold iotaCertsArrPlusI
  have hk : ∀ {ty' : Expr md} {s' : Nat} {s : CState md},
      s' ≤ stop → CSOK mode env s →
      Expr.WScoped d (ty'.instantiateList (args.extract s' stop).toList.reverse) →
      SimC mode env s RelVC
        (iotaCertsArrLast (coreKnotI mode (mkFEnv env) f) d lic ty' args s' stop last)
        (iotaCerts (fueledFns mode env) env d lic
          (ty'.instantiateList (args.extract s' stop).toList.reverse) [last]) := by
    intro ty' s' s hs' hsS hwty'
    unfold iotaCertsArrLast
    cases ty' with
    | forallE dom body mb =>
      dsimp only
      have htyInst : (Expr.forallE dom body mb).instantiateList (args.extract s' stop).toList.reverse =
          .forallE (dom.instantiateList (args.extract s' stop).toList.reverse)
            (body.instantiateList (args.extract s' stop).toList.reverse 1) mb := by
        simp [Expr.instantiateList]
      have hwtb : Expr.WScoped d (dom.instantiateList (args.extract s' stop).toList.reverse) ∧
          Expr.WScoped d (body.instantiateList (args.extract s' stop).toList.reverse 1) := by
        rw [htyInst] at hwty'; simpa only [Expr.WScoped] using hwty'
      rw [htyInst]
      show SimC mode env s RelVC _
        (if lic && mb.pw.isNever then pure true
         else
           (fueledFns mode env).inferIO d last >>= fun ta =>
           (fueledFns mode env).defeq d ta (dom.instantiateList (args.extract s' stop).toList.reverse) >>= fun ok =>
           if ok then pure true else pure false)
      by_cases hskip : (lic && mb.pw.isNever) = true
      · rw [if_pos hskip, if_pos hskip]; exact SimC.pure hsS rfl
      · rw [if_neg hskip, if_neg hskip]
        have hdomEq : Expr.instantiateRevRange dom args s' stop =
            dom.instantiateList (args.extract s' stop).toList.reverse :=
          Expr.instantiateRevRange_spec
        refine SimC.bind (ih.inferIO hsS rfl hwlast) fun s₁ ta tax hs₁ hP => ?_
        obtain ⟨htad, hwta⟩ := hP
        have hbool : (fun ok : Bool => if ok = true then (pure true : FueledM md Bool) else pure false) = pure := by
          funext ok; cases ok <;> rfl
        rw [hbool, fueledM_bind_pure]
        exact ih.defeq hs₁ htad hdomEq hwta hwtb.1
    | bvar idx =>
      dsimp only
      by_cases hlt : s' < stop
      · rw [if_pos hlt]
        have htyEq : Expr.instantiateRevRange (.bvar idx) args s' stop =
            (Expr.bvar idx).instantiateList (args.extract s' stop).toList.reverse :=
          Expr.instantiateRevRange_spec
        rw [← htyEq] at hwty' ⊢
        cases htyR : Expr.instantiateRevRange (.bvar idx) args s' stop with
        | forallE dom body mb =>
          dsimp only
          rw [htyR] at hwty'
          have hwtb : Expr.WScoped d dom ∧ Expr.WScoped d body := by
            simpa only [Expr.WScoped] using hwty'
          show SimC mode env s RelVC _
            (if lic && mb.pw.isNever then pure true
             else
               (fueledFns mode env).inferIO d last >>= fun ta =>
               (fueledFns mode env).defeq d ta dom >>= fun ok =>
               if ok then pure true else pure false)
          by_cases hskip : (lic && mb.pw.isNever) = true
          · rw [if_pos hskip, if_pos hskip]; exact SimC.pure hsS rfl
          · rw [if_neg hskip, if_neg hskip]
            refine SimC.bind (ih.inferIO hsS rfl hwlast) fun s₁ ta tax hs₁ hP => ?_
            obtain ⟨htad, hwta⟩ := hP
            have hbool : (fun ok : Bool => if ok = true then (pure true : FueledM md Bool) else pure false) = pure := by
              funext ok; cases ok <;> rfl
            rw [hbool, fueledM_bind_pure]
            exact ih.defeq hs₁ htad rfl hwta hwtb.1
        | _ => exact SimC.pure hsS rfl
      · rw [if_neg hlt]
        have heq : s' = stop := by omega
        subst heq
        have hnil : (args.extract s' s').toList.reverse = [] := by simp [Array.toList_extract]
        rw [hnil, Expr.instantiateList_nil]
        exact SimC.pure hsS rfl
    | sort _ | const _ _ | lit _ | fvar _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
      simp only [Expr.instantiateList]
      exact SimC.pure hsS rfl
  have h := iotaCertsArrGo_sim ih (d := d) (lic := lic) (args := args) (stop := stop) (tail := [last])
    hk hstop ty 0 0 (Nat.le_refl 0) (Nat.zero_le stop) hs
    (by simp [Expr.instantiateList_nil]; exact hwty) hwargs
  simp only [List.extract_eq_drop_take, Nat.sub_zero, List.take_zero,
    List.reverse_nil, Expr.instantiateList_nil, Array.toList_extract] at h ⊢
  intro v' s' hr
  refine h v' s' ?_
  dsimp only [bind, StateT.bind, Except.bind] at hr ⊢
  cases hgo : iotaCertsArrGo (coreKnotI mode (mkFEnv env) f) d lic ty args 0 0 stop s₀ with
  | error e => rw [hgo] at hr; exact nomatch hr
  | ok p =>
    rw [hgo] at hr
    rcases p with ⟨o, s₁⟩
    rcases o with _ | ⟨ty', s''⟩ <;> exact hr

theorem piResidualArrGo_eq {margs : Array (Expr md)} (ty : Expr md) (st i : Nat)
    (hsi : st ≤ i) (hle : i ≤ margs.size) :
    piResidualArrGo ty margs st i =
      piResidual (ty.instantiateList (margs.extract st i).toList.reverse)
        (margs.extract i margs.size).toList := by
  unfold piResidualArrGo
  by_cases hi : i < margs.size
  · rw [if_pos hi, extract_slice_cons margs hi hi]
    cases ty with
    | forallE dom body mb =>
      dsimp only
      have htyInst : (Expr.forallE dom body mb).instantiateList (margs.extract st i).toList.reverse =
          .forallE (dom.instantiateList (margs.extract st i).toList.reverse)
            (body.instantiateList (margs.extract st i).toList.reverse 1) mb := by
        simp [Expr.instantiateList]
      rw [htyInst, piResidual, ← Expr.instantiateList_cons, ← extract_rev_succ margs hsi hi]
      exact piResidualArrGo_eq body st (i + 1) (by omega) (by omega)
    | bvar idx =>
      dsimp only
      by_cases hlt : st < i
      · rw [if_pos hlt]
        have htyEq : Expr.instantiateRevRange (.bvar idx) margs st i =
            (Expr.bvar idx).instantiateList (margs.extract st i).toList.reverse :=
          Expr.instantiateRevRange_spec
        have hnil : (margs.extract i i).toList.reverse = [] := by simp [Array.toList_extract]
        have hrec := piResidualArrGo_eq (Expr.instantiateRevRange (.bvar idx) margs st i) i i
          (Nat.le_refl i) hle
        rw [hnil, Expr.instantiateList_nil, extract_slice_cons margs hi hi] at hrec
        rw [← htyEq]
        exact hrec
      · rw [if_neg hlt]
        have heq : st = i := by omega
        subst heq
        have hnil : (margs.extract st st).toList.reverse = [] := by simp [Array.toList_extract]
        rw [hnil, Expr.instantiateList_nil]
        rfl
    | sort _ | const _ _ | lit _ | fvar _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
      simp [Expr.instantiateList, piResidual]
  · rw [if_neg hi, extract_slice_nil margs (fun h => hi h.1), Expr.instantiateRevRange_spec]
    rfl
termination_by (margs.size - i, i - st)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

theorem iotaIndexOkArrC_sim (ih : SSimC mode env f) {d mI rP cnP : Nat}
    {tyCtor : Expr md} {margs args : Array (Expr md)} {s₀ : CState md}
    (hs : CSOK mode env s₀)
    (hwty : Expr.WScoped d tyCtor)
    (hwmargs : ∀ y ∈ margs.toList, Expr.WScoped d y)
    (hwidx : ∀ x ∈ (args.extract rP mI).toList, Expr.WScoped d x) :
    SimC mode env s₀ RelVC
      (iotaIndexOkArrI (coreKnotI mode (mkFEnv env) f) d mI rP cnP tyCtor margs args)
      (iotaIndexOk (fueledFns mode env) env d mI rP cnP tyCtor margs.toList
        (args.extract rP mI).toList) := by
  by_cases hmr : mI = rP
  · simp only [iotaIndexOkArrI, iotaIndexOk, if_pos hmr]
    exact SimC.pure hs rfl
  · simp only [iotaIndexOkArrI, iotaIndexOk, if_neg hmr]
    have hpr : piResidualArrGo tyCtor margs 0 0 = piResidual tyCtor margs.toList := by
      have h := piResidualArrGo_eq (margs := margs) tyCtor 0 0 (Nat.le_refl 0) (Nat.zero_le _)
      simpa [Array.toList_extract, Expr.instantiateList_nil] using h
    rw [hpr]
    cases hres : piResidual tyCtor margs.toList with
    | none => exact SimC.pure hs rfl
    | some residual =>
      dsimp only
      have hresW : Expr.WScoped d residual := piResidual_WScoped hres hwty hwmargs
      have hresEq : ((Expr.getAppArgsArr residual).extract cnP (Expr.getAppArgsArr residual).size).toList =
          residual.getAppArgs.drop cnP := by
        rw [extract_to_size_toList, Expr.getAppArgsArr_toList]
      rw [← hresEq]
      exact defEqArrSliceC_sim ih cnP (Expr.getAppArgsArr residual).size rP mI hs
        (fun x hx => hresW.getAppArgs x (by rw [hresEq] at hx; exact List.mem_of_mem_drop hx))
        hwidx

/-- Relation between `iotaCheckArrI`'s `Option (RecRule × Array Expr)` output
and `iotaRec`'s `Option Expr` reduct. -/
@[expose] def RelIotaCheck (cv : ConstantVal md) (rP : Nat) (us : List Level)
    (rules : List (RecRule md)) (ex : Expr md) (d : Nat) :
    Option (RecRule md × Array (Expr md)) → Option (Expr md) → Prop
  | none, none => True
  | some (rl, margs), some e''x =>
    rules.find? (fun r' => r'.ctor == rl.ctor) = some rl ∧
    rl ∈ rules ∧
    margs.size = rl.ctorParams + rl.nfields ∧
    (∀ a ∈ margs.toList, Expr.WScoped d a) ∧
    e''x = Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
      (ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams)
  | _, _ => False

/-- Shared certificate tail of `iotaCheckArrI`: verifies `args[0:mI] ++ [major]`,
`margs`, and index arguments via zero-allocation array-slice walks. -/
private theorem iotaCheck_certs_tail (ih : SSimC mode env f) (henv : EnvWF env)
    {mi : CheckMode} {d : Nat} {major : Expr md} {ex majorx : Expr md}
    {c cj : Key md} {us usj : List Level}
    {cv cvj : ConstantVal md} {mI rP cnP cnF : Nat}
    {rules : List (RecRule md)} {rl : RecRule md}
    {args margs : Array (Expr md)} (hmI : mI < args.size)
    {s₀ : CState md} (hs : CSOK mode env s₀)
    (hw : Expr.WScoped d ex)
    (hfc : env.find? c = some (.recInfo cv mI rP rules))
    (hfj : env.find? cj = some (.ctorInfo cvj cnP cnF))
    (hrule : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hmlen : margs.size = rl.ctorParams + rl.nfields)
    (hmd : RelC major majorx) (hmaj : Expr.WScoped d majorx)
    (hargs : ex.getAppArgs = args.toList.take (mI + 1))
    (hmargs : margs.toList = majorx.getAppArgs) :
    SimC mode env s₀ (RelIotaCheck cv rP us rules ex d)
      (constTyAtWithM c cv us >>= fun tyRec =>
        iotaCertsArrPlusI (coreKnotI mode (mkFEnv env) f) d mi.betaGate
            tyRec args mI major >>= fun r₂ =>
        if r₂ then
          constTyAtWithM cj cvj usj >>= fun tyCtor =>
          iotaCertsArrI (coreKnotI mode (mkFEnv env) f) d
              mi.betaGate tyCtor margs margs.size >>= fun r₃ =>
          if r₃ then
            iotaIndexOkArrI (coreKnotI mode (mkFEnv env) f) d mI rP
                rl.ctorParams tyCtor margs args >>= fun r₄ =>
            if r₄ then pure (some (rl, margs)) else pure none
          else pure none
        else pure none)
      (iotaCerts (fueledFns mode env) env d mi.betaGate
          (cv.type.instantiateLevelParams cv.levelParams us)
          (ex.getAppArgs.take mI ++ [majorx]) >>= fun r₂ =>
        if r₂ then
          iotaCerts (fueledFns mode env) env d mi.betaGate
              (cvj.type.instantiateLevelParams cvj.levelParams usj)
              majorx.getAppArgs >>= fun r₃ =>
          if r₃ then
            iotaIndexOk (fueledFns mode env) env d mI rP rl.ctorParams
                (cvj.type.instantiateLevelParams cvj.levelParams usj)
                majorx.getAppArgs ((ex.getAppArgs.take mI).drop rP) >>=
              fun r₄ =>
            if r₄ then
              pure (some (Expr.mkAppN
                (rl.rhs.instantiateLevelParams cv.levelParams us)
                (ex.getAppArgs.take rP ++
                  majorx.getAppArgs.drop rl.ctorParams)))
            else pure none
          else pure none
        else pure none) := by
  have hwrecty : Expr.WScoped d (cv.type.instantiateLevelParams cv.levelParams us) := by
    obtain ⟨htf, -⟩ := henv _ (find?_mem hfc)
    exact wscoped_instLevels_of_not_hasFvar htf _ _
  have hwctorty : Expr.WScoped d (cvj.type.instantiateLevelParams cvj.levelParams usj) := by
    obtain ⟨htf, -⟩ := henv _ (find?_mem hfj)
    exact wscoped_instLevels_of_not_hasFvar htf _ _
  have htake_mI : (args.extract 0 mI).toList = ex.getAppArgs.take mI := by
    rw [extract_zero_toList, hargs, List.take_take, Nat.min_eq_left (Nat.le_succ mI)]
  have hidx_eq : (args.extract rP mI).toList = (ex.getAppArgs.take mI).drop rP := by
    rw [extract_toList, hargs, List.take_take, Nat.min_eq_left (Nat.le_succ mI)]
  have hrecEff := constTyAtWithM_eff (us := us) (ci := .recInfo cv mI rP rules) hs hfc
  dsimp only [ConstantInfo.toConstantVal] at hrecEff
  refine SimC.bind_left hrecEff (fun s₁ tyRec hs₁ hQrec => ?_)
  obtain rfl : tyRec = cv.type.instantiateLevelParams cv.levelParams us := hQrec
  obtain rfl : major = majorx := hmd
  rw [← htake_mI]
  refine SimC.bind (iotaCertsArrPlusC_sim ih (Nat.le_of_lt hmI) hs₁ hwrecty
    (fun x hx => hw.getAppArgs x (List.mem_of_mem_take (by rw [← htake_mI]; exact hx))) hmaj)
    (fun s₂ r₂ r₂' hs₂ hPr₂ => ?_)
  obtain rfl : r₂ = r₂' := hPr₂
  cases r₂ with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact SimC.pure hs₂ trivial
  | true =>
    simp only [↓reduceIte]
    have hctorEff := constTyAtWithM_eff (us := usj) (ci := .ctorInfo cvj cnP cnF) hs₂ hfj
    dsimp only [ConstantInfo.toConstantVal] at hctorEff
    refine SimC.bind_left hctorEff (fun s₃ tyCtor hs₃ hQctor => ?_)
    obtain rfl : tyCtor = cvj.type.instantiateLevelParams cvj.levelParams usj := hQctor
    have hmext : (margs.extract 0 margs.size).toList = major.getAppArgs := by
      rw [extract_zero_toList, hmargs, show margs.size = major.getAppArgs.length by rw [← hmargs]; rfl,
        List.take_length]
    rw [← hmext]
    refine SimC.bind (iotaCertsArrC_sim ih (Nat.le_refl margs.size) hs₃ hwctorty
      (fun x hx => hmaj.getAppArgs x (by rw [← hmext]; exact hx)))
      (fun s₄ r₃ r₃' hs₄ hPr₃ => ?_)
    obtain rfl : r₃ = r₃' := hPr₃
    cases r₃ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact SimC.pure hs₄ trivial
    | true =>
      simp only [↓reduceIte]
      rw [hmext, htake_mI, ← hmargs, ← hidx_eq]
      refine SimC.bind (iotaIndexOkArrC_sim ih hs₄ hwctorty
        (fun y hy => hmaj.getAppArgs y (by rw [← hmargs]; exact hy))
        (fun x hx => hw.getAppArgs x (List.mem_of_mem_take (List.mem_of_mem_drop (by rw [← hidx_eq]; exact hx)))))
        (fun s₆ r₄ r₄' hs₆ hPr₄ => ?_)
      obtain rfl : r₄ = r₄' := hPr₄
      cases r₄ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact SimC.pure hs₆ trivial
      | true =>
        simp only [↓reduceIte]
        have hcjEq : rl.ctor = cj :=
          beq_iff_eq.mp (List.find?_some (p := fun r' : RecRule md => r'.ctor == cj) hrule)
        refine SimC.pure hs₆ ?_
        refine ⟨by rw [hcjEq]; exact hrule, List.mem_of_find?_eq_some hrule, hmlen,
          fun a ha => hmaj.getAppArgs a (by rw [← hmargs]; exact ha), by rw [hmargs]⟩

/-- Simulation of the major chain, in either order (the K flag is the
single rule's stored bit, read identically on both sides). -/
theorem prepareMajorC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {recName : Key md} {rules : List (RecRule md)} {i : Expr md}
    {major : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i major) (hmaj : Expr.WScoped d major) :
    SimC mode env s₀ (RelEC d)
      (prepareMajorI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d recName
        rules i)
      (prepareMajor mode (fueledFns mode env) env d recName rules major) := by
  unfold prepareMajorI prepareMajor
  by_cases hk : recRuleK rules = true
  · rw [if_pos hk, if_pos hk]
    refine SimC.bind (majorToCtorC_sim hμ ih henv hs hden hmaj)
      (fun s₁ m₁ m₁x hs₁ hP₁ => ?_)
    obtain ⟨hd₁, hw₁⟩ := hP₁
    refine SimC.bind (ih.whnf hs₁ hd₁ hw₁) (fun s₂ m₂ m₂x hs₂ hP₂ => ?_)
    obtain ⟨hd₂, hw₂⟩ := hP₂
    exact litMajorToCtorC_sim ih hs₂ hd₂ hw₂
  · rw [if_neg hk, if_neg hk]
    refine SimC.bind (ih.whnf hs hden hmaj) (fun s₁ m₁ m₁x hs₁ hP₁ => ?_)
    obtain ⟨hd₁, hw₁⟩ := hP₁
    refine SimC.bind (litMajorToCtorC_sim ih hs₁ hd₁ hw₁)
      (fun s₂ m₂ m₂x hs₂ hP₂ => ?_)
    obtain ⟨hd₂, hw₂⟩ := hP₂
    exact majorToCtorC_sim hμ ih henv hs₂ hd₂ hw₂

private theorem iotaRec_unfold (mi : CheckMode) (env : Env md) (d : Nat)
    (e : Expr md) :
    iotaRec mi (fueledFns mode env) env d e =
    (match e.getAppFn with
    | .const c us =>
      match env.find? c with
      | some (.recInfo cv mI rP rules) =>
        if e.getAppArgs.length = mI + 1 ∧
            us.length = cv.levelParams.length then
          prepareMajor mi (fueledFns mode env) env d c rules
              (e.getAppArgs.getD mI (.bvar 0)) >>=
            fun major =>
          match major.getAppFn with
          | .const cj usj =>
            match env.find? cj with
            | some (.ctorInfo cvj _ _) =>
              match rules.find? (fun r' => r'.ctor == cj) with
              | some rl =>
                if major.getAppArgs.length = rl.ctorParams + rl.nfields
                    then
                  if rl.fire = .inert then
                    throw (.notImplemented
                      "iota reduction over a nested auxiliary recursor rule")
                  else
                    liftFueled "level comparison" (Level.isEquivList usj
                        (recFireComparands rl cv.levelParams us
                          cvj.levelParams e.getAppArgs rP).1) >>=
                      fun okl =>
                    if okl then
                      (if rl.compareParams then
                          defEqList (fueledFns mode env) env d
                            (major.getAppArgs.take rl.ctorParams)
                            (recFireComparands rl cv.levelParams us
                              cvj.levelParams e.getAppArgs rP).2
                          else pure true) >>=
                        fun r₁ =>
                      if r₁ then
                        iotaCerts (fueledFns mode env) env d mi.betaGate
                            (cv.type.instantiateLevelParams
                              cv.levelParams us)
                            (e.getAppArgs.take mI ++ [major]) >>=
                          fun r₂ =>
                        if r₂ then
                          iotaCerts (fueledFns mode env) env d mi.betaGate
                              (cvj.type.instantiateLevelParams
                                cvj.levelParams usj)
                              major.getAppArgs >>= fun r₃ =>
                          if r₃ then
                            iotaIndexOk (fueledFns mode env) env d mI rP
                                rl.ctorParams
                                (cvj.type.instantiateLevelParams
                                  cvj.levelParams usj)
                                major.getAppArgs
                                ((e.getAppArgs.take mI).drop rP) >>=
                              fun r₄ =>
                            if r₄ then
                              pure (some (Expr.mkAppN
                                (rl.rhs.instantiateLevelParams
                                  cv.levelParams us)
                                (e.getAppArgs.take rP ++
                                  major.getAppArgs.drop
                                    rl.ctorParams)))
                            else pure none
                          else pure none
                        else pure none
                      else pure none
                    else pure none
                else pure none
              | none => pure none
            | _ => pure none
          | _ => pure none
        else pure none
      | _ => pure none
    | _ => pure none) := rfl

/-- Shared array-spine ι check simulation: `iotaCheckArrI` simulates `iotaRec`
up to `RelIotaCheck`. -/
theorem iotaCheckArrC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {mi : CheckMode} (hmi : mi.verifiedChecks = true) {d : Nat}
    {c : Key md} {us : List Level} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)} {args : Array (Expr md)} (hmI : mI < args.size)
    {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hfn : ex.getAppFn = .const c us)
    (hargs : ex.getAppArgs = args.toList.take (mI + 1))
    (hfc : env.find? c = some (.recInfo cv mI rP rules))
    (hus : us.length = cv.levelParams.length)
    (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelIotaCheck cv rP us rules ex d)
      (iotaCheckArrI mi (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d c us cv mI rP rules args hmI)
      (iotaRec mi (fueledFns mode env) env d ex) := by
  obtain rfl := CheckMode.eq_verified hμ
  obtain rfl := CheckMode.eq_verified hmi
  unfold iotaCheckArrI
  rw [iotaRec_unfold .verified, hfn]
  dsimp only
  rw [hfc]
  dsimp only
  have hexLen : ex.getAppArgs.length = mI + 1 := by
    rw [hargs, List.length_take]
    have : mI + 1 ≤ args.toList.length := by
      have : args.toList.length = args.size := rfl
      omega
    exact Nat.min_eq_left this
  rw [if_pos ⟨hexLen, hus⟩]
  have hmajArg : args[mI] = ex.getAppArgs.getD mI (.bvar 0) := by
    have hlt : mI < ex.getAppArgs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, hargs, List.getElem_take]
    rfl
  refine SimC.bind (prepareMajorC_sim rfl ih henv hs hmajArg
    (wscoped_getD hw.getAppArgs _))
    (fun s₄ major majorx hs₄ hP₂ => ?_)
  obtain ⟨rfl, hmaj⟩ := hP₂
  generalize hg' : Expr.getAppFn major = g'
  cases g' with
  | const cj usj =>
    dsimp only
    rw [mkFEnv_find?]
    cases hfj : env.find? cj with
    | none => exact SimC.pure hs₄ trivial
    | some cij =>
      cases cij with
      | ctorInfo cvj cnP cnF =>
        dsimp only
        cases hrule : rules.find? (fun r' => r'.ctor == cj) with
        | none => exact SimC.pure hs₄ trivial
        | some rl =>
          dsimp only
          rw [Expr.appSpineLen_zero]
          by_cases hmlen : (Expr.getAppArgs major).length =
              rl.ctorParams + rl.nfields
          · rw [if_pos hmlen, if_pos hmlen]
            by_cases hin : rl.fire = RecRuleFire.inert
            · rw [if_pos hin, if_pos hin]
              exact SimC.throw
            · rw [if_neg hin, if_neg hin]
              have hmargsEq : (Expr.getAppArgsArr major).toList = major.getAppArgs :=
                Expr.getAppArgsArr_toList major
              have hmargsSz : (Expr.getAppArgsArr major).size = rl.ctorParams + rl.nfields := by
                rw [Expr.getAppArgsArr_size]; exact hmlen
              have htake_rP : (args.extract 0 (min rP (mI + 1))).toList =
                  ex.getAppArgs.take rP := by
                rw [extract_zero_toList, hargs, List.take_take]
              have htake_cP : (args.extract 0 (min rl.ctorParams (mI + 1))).toList =
                  ex.getAppArgs.take rl.ctorParams := by
                rw [extract_zero_toList, hargs, List.take_take]
              have hm_cP : ((Expr.getAppArgsArr major).extract 0 rl.ctorParams).toList =
                  major.getAppArgs.take rl.ctorParams := by
                rw [extract_zero_toList, hmargsEq]
              have hargsW : ∀ a ∈ ex.getAppArgs, Expr.WScoped d a := hw.getAppArgs
              have hpinsW : ∀ lvls pins,
                  rl.fire = .nested lvls pins →
                  ∀ pin ∈ pins, pin.hasFvar = false := by
                intro lvls pins hf' pin hpin
                obtain ⟨-, -, -, -, -, hrules, -⟩ :=
                  henv _ (find?_mem hfc)
                obtain ⟨-, -, -, -, g5⟩ := hrules cv mI rP rules
                  rfl rl (List.mem_of_find?_eq_some hrule)
                exact ((g5 lvls pins hf').2.2.1 pin hpin).1
              have hcmpW := recFireComparands_snd_WScoped rl
                cv.levelParams us cvj.levelParams
                ex.getAppArgs rP hargsW hpinsW
              cases hfire : rl.fire with
              | inert => simp [hfire] at *
              | plain =>
                simp only [recFireComparands, hfire, substLevelParamsC_eq, List.map_map] at hcmpW ⊢
                refine SimC.bind_left (isEquivListLM_eff hs₄)
                  (fun s₄o oL hs₄o hoL => ?_)
                subst oL
                refine SimC.bind (SimC.liftFueled _ _ hs₄o)
                  (fun s₆ okl okl' hs₆ hPok => ?_)
                obtain rfl : okl = okl' := hPok
                cases okl with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact SimC.pure hs₆ trivial
                | true =>
                  simp only [↓reduceIte]
                  by_cases hcp : rl.compareParams = true
                  · rw [if_pos hcp, if_pos hcp]
                    simp only [CheckMode.certs, Bool.true_or, ↓reduceIte]
                    rw [← hm_cP, ← htake_cP]
                    refine SimC.bind
                      (defEqArrSliceC_sim ih 0 rl.ctorParams 0 (min rl.ctorParams (mI + 1)) hs₆
                        (fun x hx => hmaj.getAppArgs x (List.mem_of_mem_take (by rw [← hm_cP]; exact hx)))
                        (fun x hx => hargsW x (List.mem_of_mem_take (by rw [← htake_cP]; exact hx))))
                      fun s₇ r₁ r₁' hs₇ hPr₁ => ?_
                    obtain rfl : r₁ = r₁' := hPr₁
                    cases r₁ with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact SimC.pure hs₇ trivial
                    | true =>
                      simp only [pure_bind, Bool.false_eq_true, ↓reduceIte]
                      exact iotaCheck_certs_tail ih henv hmI hs₇ hw
                        hfc hfj hrule hmargsSz rfl hmaj hargs hmargsEq
                  · rw [if_neg hcp, if_neg hcp]
                    simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, CheckMode.certs]
                    exact iotaCheck_certs_tail ih henv hmI hs₆ hw
                      hfc hfj hrule hmargsSz rfl hmaj hargs hmargsEq
              | nested lvls pins =>
                simp only [recFireComparands, hfire] at hcmpW ⊢
                refine SimC.bind_left (isEquivListLM_eff hs₄)
                  (fun s₄o oL hs₄o hoL => ?_)
                subst oL
                refine SimC.bind (SimC.liftFueled _ _ hs₄o)
                  (fun s₆ okl okl' hs₆ hPok => ?_)
                obtain rfl : okl = okl' := hPok
                cases okl with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact SimC.pure hs₆ trivial
                | true =>
                  simp only [↓reduceIte]
                  rw [if_pos (RecRule.compareParams_nested hfire),
                    if_pos (RecRule.compareParams_nested hfire)]
                  refine SimC.bind_left (pinArgsC_eff
                      cv.levelParams us pins hs₆ (rP - 1) htake_rP)
                    (fun s₆p cmpArgs hs₆p hQc => ?_)
                  refine SimC.bind (defEqListC_sim ih hs₆p hm_cP hQc
                      (fun x hx => hmaj.getAppArgs x (List.mem_of_mem_take hx))
                      hcmpW)
                    (fun s₇ r₁ r₁' hs₇ hPr₁ => ?_)
                  obtain rfl : r₁ = r₁' := hPr₁
                  cases r₁ with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact SimC.pure hs₇ trivial
                  | true =>
                    simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, CheckMode.certs]
                    exact iotaCheck_certs_tail ih henv hmI hs₇ hw
                      hfc hfj hrule hmargsSz rfl hmaj hargs hmargsEq
          · rw [if_neg hmlen, if_neg hmlen]
            exact SimC.pure hs₄ trivial
      | _ => exact SimC.pure hs₄ trivial
  | _ => exact SimC.pure hs₄ trivial

/-- Array-spine ι simulation: `iotaRecArrI` simulates `iotaRec` at any
prefix expression `ex` whose head is `.const c us` and whose arguments are
`args.toList.take (mI + 1)`. -/
theorem iotaRecArrC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {mi : CheckMode} (hmi : mi.verifiedChecks = true) {d : Nat}
    {c : Key md} {us : List Level} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)} {args : Array (Expr md)} (hmI : mI < args.size)
    {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hfn : ex.getAppFn = .const c us)
    (hargs : ex.getAppArgs = args.toList.take (mI + 1))
    (hfc : env.find? c = some (.recInfo cv mI rP rules))
    (hus : us.length = cv.levelParams.length)
    (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelOC d)
      (iotaRecArrI mi (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d c us cv mI rP rules args hmI)
      (iotaRec mi (fueledFns mode env) env d ex) := by
  unfold iotaRecArrI
  have hchk := iotaCheckArrC_sim hμ ih henv hmi hmI hs hfn hargs hfc hus hw
  intro v' s' hr
  dsimp only [bind, StateT.bind, Except.bind] at hr
  cases hrun : iotaCheckArrI mi (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d c us cv mI rP rules args hmI s₀ with
  | error err => rw [hrun] at hr; exact nomatch hr
  | ok p =>
    obtain ⟨o, s₁⟩ := p
    rw [hrun] at hr
    obtain ⟨hs₁, ox, hRel, F, hF⟩ := hchk o s₁ hrun
    cases o with
    | none =>
      cases ox with
      | some _ => exact absurd hRel (by simp [RelIotaCheck])
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
        exact ⟨hs₁, none, trivial, F, hF⟩
    | some pr =>
      obtain ⟨rl, margs⟩ := pr
      cases ox with
      | none => exact absurd hRel (by simp [RelIotaCheck])
      | some e''x =>
        obtain ⟨hrule, hrlMem, _, hwmargs, he''x⟩ := hRel
        dsimp only [bind, StateT.bind, Except.bind] at hr
        cases hrr : ruleRhsAtWithM c rl.ctor cv rl us s₁ with
        | error err => rw [hrr] at hr; exact nomatch hr
        | ok pr2 =>
          obtain ⟨rhs, s₂⟩ := pr2
          rw [hrr] at hr
          obtain ⟨hs₂, hrhsEq⟩ := ruleRhsAtWithM_eff hs₁ hfc hrule rhs s₂ hrr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
          have htake_rP : (args.extract 0 (min rP (mI + 1))).toList = ex.getAppArgs.take rP := by
            rw [extract_zero_toList, hargs, List.take_take]
          have hredEq : Expr.mkAppRange (Expr.mkAppRange rhs args 0 (min rP (mI + 1)))
              margs rl.ctorParams margs.size = e''x := by
            rw [he''x, Expr.mkAppRange_eq, Expr.mkAppRange_eq, mkAppN_append_eq,
              hrhsEq, htake_rP, extract_to_size_toList]
          have hwred : Expr.WScoped d e''x := by
            rw [he''x]
            refine Expr.WScoped.mkAppN ?_ ?_
            · obtain ⟨-, -, -, -, -, hrules, -⟩ := henv _ (find?_mem hfc)
              obtain ⟨hrf, -, -, -, -⟩ := hrules cv mI rP rules rfl rl hrlMem
              exact wscoped_instLevels_of_not_hasFvar hrf _ _
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hw.getAppArgs x (List.mem_of_mem_take hx)
              · exact hwmargs x (List.mem_of_mem_drop hx)
          exact ⟨hs₂, some e''x, ⟨hredEq, hwred⟩, F, hF⟩

/-- Port of `iotaRecI_sim`.  Delegates directly to `iotaRecArrC_sim`. -/
theorem iotaRecC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {mi : CheckMode} (hmi : mi.verifiedChecks = true) {d : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md}
    (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelOC d)
      (iotaRecI mi (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
      (iotaRec mi (fueledFns mode env) env d ex) := by
  obtain rfl := CheckMode.eq_verified hμ
  obtain rfl := CheckMode.eq_verified hmi
  obtain rfl := hden
  unfold iotaRecI
  cases hg : Expr.getAppFn i with
  | const c us =>
    dsimp only
    rw [mkFEnv_find?]
    cases hfc : env.find? c with
    | none =>
      rw [iotaRec_unfold .verified, hg]; dsimp only; rw [hfc]; exact SimC.pure hs trivial
    | some ci =>
      cases ci with
      | recInfo cv mI rP rules =>
        dsimp only
        rw [Expr.appSpineLen_zero]
        by_cases hlen : (Expr.getAppArgs i).length = mI + 1 ∧
            us.length = cv.levelParams.length
        · rw [if_pos hlen]
          have hmI : mI < (Expr.getAppArgsArr i).size := by
            rw [Expr.getAppArgsArr_size]; omega
          rw [dif_pos hmI]
          have hargs : i.getAppArgs = (Expr.getAppArgsArr i).toList.take (mI + 1) := by
            rw [Expr.getAppArgsArr_toList, ← hlen.1, List.take_length]
          exact iotaRecArrC_sim rfl ih henv rfl hmI hs hg hargs hfc hlen.2 hw
        · rw [if_neg hlen, iotaRec_unfold .verified, hg]; dsimp only
          rw [hfc]; dsimp only; rw [if_neg hlen]; exact SimC.pure hs trivial
      | _ =>
        rw [iotaRec_unfold .verified, hg]; dsimp only; rw [hfc]; exact SimC.pure hs trivial
  | _ =>
    rw [iotaRec_unfold .verified, hg]; exact SimC.pure hs trivial

end Walks2

end Ix.Kernel.Cached
