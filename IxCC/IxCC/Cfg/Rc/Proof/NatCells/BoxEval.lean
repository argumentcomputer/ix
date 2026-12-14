import IxCC.Cfg.Rc.Proof.NatCells.BoxSim

/-! # Explicit word boxing: the simulation of a body

`eval_sim`: under `SimEnv`, a body rewritten by `boxCode` evaluates as the original (`SoE`), from
any point at which the original's environment and join stack have their certified shapes. The
induction is `Fir.Proof.Shape.evalSound`'s: on the clock, then on the size of the code plus the
uncharged join bodies on the stack. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.Box

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Env Val JEntry evalRhs evalArgs eval evalCall
  evalAlts lookupJ jweight)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk CodeOk AltsOk AltsOkBound OptOk
  ParamsOk Checked argShape arrEnc)
open IxCC.Fir.Proof.Shape
open IxCC.Sem (Result later)
open IxCC.Own.Plain.NatDemand (maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

variable {S T : Fir.Program} {cert : ShapeCert}

theorem altsOkBound_mem {fs : FunShapes} {fact : Fir.Shape.NatBoundFact} {key : Key.CtorKey}
    {b : Code} : ∀ {alts : List Alt}, AltsOkBound S cert fs fact alts → Alt.mk key b ∈ alts →
      CodeOk S cert (if fact.matchesKey S.known key then fs.refineVar fact.var fact.bound else fs) b
  | [], _, h => by cases h
  | _ :: _, .cons hb hr, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hb
    · exact altsOkBound_mem hr h

/-- **A coerced packed element read is below `2^64`**: `Ctx.getBoxed` reads the certificate's
shape of the destination, and the value the read binds has that shape. -/
theorem getBoxed_bound (E : SimEnv S T cert) {f : FunId} {fs : FunShapes} {x : Var} {a : Arg}
    {v : Val} (hnar : Narrow cert fs f) (hv : ValOk cert arrEnc (fs.var x) v)
    (hg : (E.ctx f).getBoxed x a = true) : ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64 := by
  simp only [Ctx.getBoxed, Bool.and_eq_true] at hg
  rw [E.ctxCert f, E.ctxF f] at hg
  exact valOk_le_natLt hg.1.2 (hnar x v hv)

/-- **The rewritten body simulates the original one.** -/
theorem eval_sim (E : SimEnv S T cert) :
    ∀ (k w : Nat) (f : FunId) (fs : FunShapes) (ρs ρt : Env) (Js Jt : List JEntry) (c : Code)
      (jps : List (JoinId × List Var)) (n : Nat),
      c.size + jweight Js ≤ w → maxCodeVar c < E.base f → E.base f ≤ n →
      Agree (E.base f) ρs ρt → EnvOk cert arrEnc fs ρs → Narrow cert fs f →
      StackRel E f fs.joins Js Jt → CodeOk S cert fs c →
      SoE (eval S k ρs Js c) (eval T k ρt Jt (boxCode (E.ctx f) jps c n).1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  have ihc : ∀ m, m < k → ∀ (fs : FunShapes) (ρ : Env) (c : Code) (v : Val),
      EnvOk cert arrEnc fs ρ → CodeOk S cert fs c → eval S m ρ [] c = .ok v →
      ValOk cert arrEnc fs.ret v :=
    fun _ _ _ _ _ _ hρ hc he => evalSound E.chk hρ .nil hc he
  have hcallk : ∀ g vs, ValsOk cert arrEnc (cert.fn g).params vs →
      SoE (evalCall S k g vs) (evalCall T k g vs) := by
    intro g vs hvs
    rw [Fir.evalCall_eq, Fir.evalCall_eq]
    cases hS : S.fun? g with
    | none => exact SoE.stuck _
    | some fdS =>
      obtain ⟨fdT, hT, hps, _, hbl, n0, hn0, hbody⟩ := E.funs g fdS hS
      obtain ⟨hpo, hco⟩ := E.chk.funs g fdS hS
      rw [hT]
      simp only [Result.ofOption, Result.bind_ok, Fir.callFun, hps]
      split
      · cases k with
        | zero => exact SoE.refl _
        | succ k0 =>
          simp only [later]
          rw [hbody]
          exact ihk k0 (Nat.lt_succ_self _) _ g (cert.fn g) _ _ [] [] fdS.body [] n0
            (Nat.le_refl _) hbl hn0 (fun _ _ => rfl)
            (envOk_bindAll _ _ _ _ (envOk_leaf _ _ _) hpo hvs) (narrow_self cert g) .nil hco
      · exact SoE.stuck _
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro f fs ρs ρt Js Jt c jps n hle hmax hbn hag hρ hnar hJ hc
  have hb := bnd_of E hρ hnar
  cases c with
  | trap =>
    simp only [boxCode]
    rw [Fir.eval_trap, Fir.eval_trap]
    exact SoE.refl _
  | ret a =>
    simp only [boxCode]
    have ha : maxArgVar a < E.base f := hmax
    rcases coerceIf_eval T k Jt (idRhs_toNat T) (n := n)
        (need := ((E.ctx f).L.retWidth (E.ctx f).f).isNone && (E.ctx f).isW a)
        ((varsLt_of_max ha).mono hbn) (arg_eval_agree hag ha)
        (fun h => hb a (.inl (Bool.and_eq_true .. |>.mp h).2)) with hn | ⟨ρ1, _, he1, _, hw1⟩
    · left
      rw [Fir.eval_ret, hn]
      rfl
    · rw [hw1, Fir.eval_ret, Fir.eval_ret, he1]
      exact SoE.refl _
  | tcall g as =>
    cases hc with
    | tcall hargs _ =>
    have has : maxArgsVar as < E.base f := hmax
    simp only [boxCode]
    rcases boxArgs_eval T k Jt (E.ctx f) ((E.ctx f).paramsTagged g) as n
        (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) hb with hn | ⟨ρ1, _, he1, hw1⟩
    · left
      rw [Fir.eval_tcall, hn]
      rfl
    · cases hvs : evalArgs ρs as with
      | none =>
        left
        rw [Fir.eval_tcall, hvs]
        rfl
      | some vs =>
        have hvsOk := argsSound hρ _ _ _ hargs hvs
        have hsc := hcallk g vs hvsOk
        split
        · next hcond =>
          dsimp only
          rw [wrap_append, hw1, wrap_cons, wrap_cons, wrap_nil, Fir.eval_tcall, hvs,
            Fir.eval_bindCall, he1, hvs]
          simp only [Result.ofOption, Result.bind_ok]
          rcases hsc with hs | hs
          · left; exact hs
          · rw [hs]
            cases hr : evalCall S k g vs with
            | ok v =>
              obtain ⟨m, rfl, hm⟩ := valOk_le_natLt
                (E.rbound f g (Bool.and_eq_true .. |>.mp hcond).2) (callSound E.chk ihc hvsOk hr)
              simp only [Result.bind_ok]
              rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
                evalRhs_toNat T _ (by simp [Fir.Arg.eval, Src.NatMap.get?_insert_self]) hm]
              simp only [Result.bind_ok]
              rw [Fir.eval_ret]
              right
              simp [Fir.Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
            | _ => right; rfl
        · dsimp only
          rw [hw1, Fir.eval_tcall, Fir.eval_tcall, he1, hvs]
          exact hsc
  | bind x rhs k' =>
    have hmx : x < E.base f ∧ maxRhsVar rhs < E.base f ∧ maxCodeVar k' < E.base f := by
      simp only [maxCodeVar, Nat.max_lt] at hmax
      exact ⟨hmax.1, hmax.2.1, hmax.2.2⟩
    have hlt : k'.size + jweight Js < w := by
      simp only [Fir.Code.size] at hle
      omega
    simp only [boxCode]
    cases hc with
    | bind hrhs hk' =>
      refine boxBind_sim E.hR k Js Jt (E.ctx f) hbn hag hmx.2.1 hb ?_ ?_ ?_ ?_
      · intro g as vs e hvs
        subst e
        exact hcallk g vs (argsSound hρ _ _ _ (rhsOk_call_inv arrEnc hrhs).1 hvs)
      · intro g as vs v e hw hvs hv
        subst e
        exact valOk_le_natLt (E.rbound f g hw)
          (callSound E.chk ihc (argsSound hρ _ _ _ (rhsOk_call_inv arrEnc hrhs).1 hvs) hv)
      · intro a i v e hg hv
        subst e
        exact getBoxed_bound E hnar (rhsSound E.chk.wf hρ hrhs hv) hg
      · intro v ρt' hstep hag'
        have hv : ValOk cert arrEnc (fs.var x) v := by
          cases rhs with
          | call g as =>
            obtain ⟨vs, hvs, hcv⟩ := hstep
            obtain ⟨hargs, hret⟩ := rhsOk_call_inv arrEnc hrhs
            exact hret v (callSound E.chk ihc (argsSound hρ _ _ _ hargs hvs) hcv)
          | _ => exact rhsSound E.chk.wf hρ hrhs hstep
        exact ihw _ hlt f fs (ρs.insert x v) ρt' Js Jt k' jps _ (Nat.le_refl _) hmx.2.2
          (Nat.le_trans hbn (boxBind_le _ _ _ _)) hag' (envOk_insert hρ hv) hnar hJ hk'
    | caseNatBound hfact hne hboolNe hrhs haltsB hd =>
      rename_i op args fact alts d
      refine boxBind_sim E.hR k Js Jt (E.ctx f) hbn hag hmx.2.1 hb (fun _ _ _ e => by cases e)
        (fun _ _ _ _ e => by cases e)
        (fun _ _ v _ hg hv => getBoxed_bound E hnar (rhsSound E.chk.wf hρ hrhs hv) hg) ?_
      intro rv ρt' hstep hag'
      have hrv : evalRhs S ρs (.prim op args) = .ok rv := hstep
      have hρ' : EnvOk cert arrEnc fs (ρs.insert x rv) :=
        envOk_insert hρ (rhsSound E.chk.wf hρ hrhs hrv)
      have hmk : maxCodeVar (.case x alts d) < E.base f := hmx.2.2
      have hm3 : maxAltsVar alts < E.base f ∧ maxOptVar d < E.base f := by
        simp only [maxCodeVar, Nat.max_lt] at hmk
        exact ⟨hmk.2.1, hmk.2.2⟩
      have hn1 := Nat.le_trans hbn (boxBind_le (E.ctx f) x (.prim op args) n)
      simp only [boxCode]
      rw [Fir.eval_case, Fir.eval_case, hag' x hmx.1, Src.NatMap.get?_insert_self, E.known]
      simp only [Result.ofOption, Result.bind_ok]
      cases hasc : rv.asCtor S.known with
      | none => exact SoE.refl _
      | some p =>
        obtain ⟨key, flds⟩ := p
        simp only
        refine evalAlts_sim (E.ctx f) _ (b := E.base f) ?_ alts _ _ hn1
          (Nat.le_trans hn1 (boxAlts_le _ _ _ _)) ?_
        · intro dc e n' hn'
          subst e
          cases hd with
          | present hdc =>
            exact ihw _ (by simp only [Fir.Code.size, Fir.Code.optSize] at hle; omega) f fs _ ρt'
              Js Jt dc _ n' (Nat.le_refl _) hm3.2 hn' hag' hρ' hnar hJ hdc
        · intro body hmem n' hn'
          have hbody := altsOkBound_mem haltsB hmem
          have hsz : body.size + jweight Js < w := by
            have := altsSize_mem hmem
            simp only [Fir.Code.size] at hle
            omega
          have hmb : maxCodeVar body < E.base f := Nat.lt_of_le_of_lt (maxAltsVar_mem hmem) hm3.1
          cases hmatch : fact.matchesKey S.known key with
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hbody
            exact ihw _ hsz f fs _ ρt' Js Jt body _ n' (Nat.le_refl _) hmb hn' hag' hρ' hnar hJ hbody
          | true =>
            simp only [hmatch, ↓reduceIte] at hbody
            obtain ⟨nn, hget, hltN⟩ := natBound_sound hfact hboolNe hrv hasc hmatch
            have hget' : (ρs.insert x rv).get? fact.var = some (.lit (.nat nn)) := by
              rw [Src.NatMap.get?_insert_ne _ _ hne]
              exact hget
            have hJ' : StackRel E f (fs.refineVar fact.var fact.bound).joins Js Jt := by
              rw [refineVar_joins]
              exact hJ
            exact ihw _ hsz f _ _ ρt' Js Jt body _ n' (Nat.le_refl _) hmb hn' hag'
              (envOk_refineVar hρ' hget' hltN) (hnar.refineVar _ _) hJ' hbody
  | jp j ps r body k' =>
    cases hc with
    | jp hps hbody hk' =>
    have hm : ps.foldl Nat.max 0 < E.base f ∧ maxCodeVar body < E.base f ∧
        maxCodeVar k' < E.base f := by
      simp only [maxCodeVar, Nat.max_lt] at hmax
      exact ⟨hmax.1, hmax.2.1, hmax.2.2⟩
    simp only [boxCode]
    rw [Fir.eval_jp, Fir.eval_jp]
    have hlt : k'.size + jweight ((⟨j, false, ρs, ps, body, r⟩ : JEntry) :: Js) < w := by
      simp only [Fir.Code.size] at hle
      simp only [Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte]
      omega
    exact ihw _ hlt f fs ρs ρt _ _ k' _ _ (Nat.le_refl _) hm.2.2
      (Nat.le_trans hbn (boxCode_le _ _ body n)) hag hρ hnar
      (.cons ⟨rfl, rfl, rfl, rfl, hag, fun p hp => Nat.lt_of_le_of_lt (foldl_max_ge_mem 0 hp) hm.1,
        hm.2.1, ⟨_, n, hbn, rfl⟩, ⟨fs, rfl, hρ, hnar, hps, hbody⟩⟩ hJ) hk'
  | jmp j as =>
    cases hc with
    | jmp hargs =>
    have has : maxArgsVar as < E.base f := hmax
    simp only [boxCode]
    rcases boxArgs_eval T k Jt (E.ctx f) _ as n
        (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) hb with hn | ⟨ρ1, _, he1, hw1⟩
    · left
      rw [Fir.eval_jmp, hn]
      cases lookupJ j Js <;> rfl
    · rw [hw1, Fir.eval_jmp, Fir.eval_jmp]
      cases hl : lookupJ j Js with
      | none => left; rfl
      | some p =>
        obtain ⟨es, rs⟩ := p
        obtain ⟨et, rt, hlt, hid, her, hrs⟩ := hJ.lookup hl
        rw [hlt, he1]
        cases hvs : evalArgs ρs as with
        | none => left; rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, her.params, her.charged]
          obtain ⟨fs_e, hjo, henv, hnar_e, hparams, hbodyOk⟩ := her.shapes
          obtain ⟨jps_e, n_e, hn_e, hbody_e⟩ := her.body
          have hvsOk : ValsOk cert arrEnc (fs_e.join es.id) vs := by
            have := argsSound hρ _ _ _ hargs hvs
            rw [hid]
            simpa only [FunShapes.join, hjo] using this
          have hρ' := envOk_bindAll _ _ _ _ henv hparams hvsOk
          have hag' := bindAll_agree es.params vs her.env her.paramsLt
          have hJ' : StackRel E f fs_e.joins (es.after rs) (et.after rt) := by
            rw [hjo]
            exact StackRel.after her hrs
          rw [hbody_e]
          by_cases hlen : vs.length = es.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : es.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => exact SoE.refl _
              | succ k0 =>
                simp only [later]
                exact ihk k0 (Nat.lt_succ_self _) _ f fs_e _ _ _ _ es.body jps_e n_e
                  (Nat.le_refl _) her.bodyLt hn_e hag' hρ' hnar_e hJ' hbodyOk
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := Fir.lookupJ_weight j hl
              have hafter := Fir.JEntry.jweight_after es rs
              have hlt2 : es.body.size + jweight (es.after rs) < w := by
                simp only [Fir.Code.size] at hle
                simp only [Fir.JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hw
                omega
              exact ihw _ hlt2 f fs_e _ _ _ _ es.body jps_e n_e (Nat.le_refl _) her.bodyLt hn_e
                hag' hρ' hnar_e hJ' hbodyOk
          · simp only [hlen, ↓reduceIte]
            exact SoE.stuck _
  | case x alts d =>
    cases hc with
    | case halts hd =>
    have hm : x < E.base f ∧ maxAltsVar alts < E.base f ∧ maxOptVar d < E.base f := by
      simp only [maxCodeVar, Nat.max_lt] at hmax
      exact ⟨hmax.1, hmax.2.1, hmax.2.2⟩
    simp only [boxCode]
    rw [Fir.eval_case, Fir.eval_case, hag x hm.1, E.known]
    cases hx : ρs.get? x with
    | none => exact SoE.stuck _
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      cases hasc : v.asCtor S.known with
      | none => exact SoE.refl _
      | some p =>
        obtain ⟨key, flds⟩ := p
        simp only
        refine evalAlts_sim (E.ctx f) jps (b := E.base f) ?_ alts n _ hbn
          (Nat.le_trans hbn (boxAlts_le _ _ _ _)) ?_
        · intro dc e n' hn'
          subst e
          cases hd with
          | present hdc =>
            exact ihw _ (by simp only [Fir.Code.size, Fir.Code.optSize] at hle; omega) f fs ρs ρt
              Js Jt dc jps n' (Nat.le_refl _) hm.2.2 hn' hag hρ hnar hJ hdc
        · intro body hmem n' hn'
          exact ihw _ (by have := altsSize_mem hmem; simp only [Fir.Code.size] at hle; omega) f fs
            ρs ρt Js Jt body jps n' (Nat.le_refl _)
            (Nat.lt_of_le_of_lt (maxAltsVar_mem hmem) hm.2.1) hn' hag hρ hnar hJ
            (altsOk_mem halts hmem)

end IxCC.Cfg.Rc.NatCells.Box
