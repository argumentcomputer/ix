import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Own.Plain.Proof.Owned.Reset
import IxCC.Own.Plain.Proof.Owned.DeepVal

/-! # Semantic `@[no_rc]` (O2)

The heap lemmas on deep uniqueness (`DeepUniqVal`) are in `DeepVal.lean`.
`checkNoRcCode_sound_parts`, `checkSemanticNoRc_sound`: every function accepted by
`checkSemanticNoRc` has zero `.inc`, zero `.ensureUnique`, only static-unique
`reset`/`reuse`/`dropSlot`, a closed `@[no_rc]` call graph, every `.dec x` on a `dun` variable
(so every drop is a `PureFreeDrop`), and honours all written `@borrowed`/`@unique` contracts
(`writtenHonoured_spec`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Fir (Var)

/-! ## Semantic `@[no_rc]` soundness (`checkSemanticNoRc_sound`) -/

mutual
/-- Structural no-dynamic-RC predicate on `Own.Plain.Code`: zero `.inc`, zero `.ensureUnique`,
and every `.reset` / `.reuse` is statically unique (`uniq = true`). -/
def codeNoDynamicRc : Code → Prop
  | .act (.inc _ _) _ => False
  | .act (.dec _) k => codeNoDynamicRc k
  | .bind _ _ k => codeNoDynamicRc k
  | .reset _ _ _ _ u k => u = true ∧ codeNoDynamicRc k
  | .reuse _ _ _ _ u k => u = true ∧ codeNoDynamicRc k
  | .dropSlot _ k => codeNoDynamicRc k
  | .ensureUnique _ _ _ => False
  | .jp _ _ _ _ b k => codeNoDynamicRc b ∧ codeNoDynamicRc k
  | .case _ alts d => altsNoDynamicRc alts ∧ optNoDynamicRc d
  | .jmp .. | .ret .. | .tcall .. | .trap => True

def altsNoDynamicRc : List Alt → Prop
  | [] => True
  | .mk _ b :: rest => codeNoDynamicRc b ∧ altsNoDynamicRc rest

def optNoDynamicRc : Option Code → Prop
  | none => True
  | some c => codeNoDynamicRc c
end

mutual
/-- Every body accepted by `checkNoRcCode` satisfies BOTH `codeNoDynamicRc` (zero `.inc`, zero
`.ensureUnique`, all `reset`/`reuse` static-unique) AND `checkDeepCode` (deep-uniqueness safety,
with every `.dec x` on a `dun` variable). -/
theorem checkNoRcCode_sound_parts {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {c : Code},
      checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells = .ok () →
      codeNoDynamicRc c ∧
      checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true natCells = .ok ()
  | _, _, .act (.inc _ _) _, h => by
    simp [checkNoRcCode, throw, throwThe, MonadExceptOf.throw] at h
  | Δ, Γ, .act (.dec x) k, h => by
    unfold checkNoRcCode at h
    cases hd : Γ.isDun x
    · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hd, ↓reduceIte, bind, Except.bind] at h
      cases hdec : Γ.dec x with
      | error e => simp [hdec] at h
      | ok Γ' =>
        simp only [hdec] at h
        obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
        exact ⟨h1, by simp [checkDeepCode, hdec, bind, Except.bind, h2]⟩
  | Δ, Γ, .bind x r k, h => by
    unfold checkNoRcCode at h
    cases hk : Γ.ctx.known x
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      have hbody : (Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc).bind (fun Γ' =>
          checkNoRcCode noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells) = .ok () := by
        cases r with
        | call g args =>
          simp only at h
          cases hc : noRcFuns.contains g
          · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
          · simp only [hc, ↓reduceIte] at h; exact h
        | prim op args =>
          cases op with
          | arr aop =>
            simp only at h
            cases ha : arrOpNoRcOk Γ aop args
            · simp [ha, throw, throwThe, MonadExceptOf.throw] at h
            · simp only [ha, ↓reduceIte] at h; exact h
          | _ => exact h
        | _ => exact h
      cases hb : Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc with
      | error e => simp [hb, Except.bind] at hbody
      | ok Γ' =>
        simp only [hb, Except.bind] at hbody
        obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts hbody
        exact ⟨h1, by simp [checkDeepCode, hk, hb, bind, Except.bind, h2]⟩
    · simp [hk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | Δ, Γ, .reset s x ctor fields u k, h => by
    unfold checkNoRcCode at h
    cases u with
    | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [↓reduceIte, bind, Except.bind] at h
      cases hdunX : Γ.isDun x with
      | false => simp [hdunX, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hdunX, ↓reduceIte] at h
        cases hr : Γ.reset ctors s x ctor fields true known with
        | error e => simp [hr] at h
        | ok Γ' =>
          simp only [hr] at h
          obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
          exact ⟨⟨rfl, h1⟩, by simp [checkDeepCode, hr, bind, Except.bind, h2]⟩
  | Δ, Γ, .reuse x s ctor args u k, h => by
    unfold checkNoRcCode at h
    cases u with
    | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [↓reduceIte, bind, Except.bind] at h
      cases hr : Γ.reuse ctors x s ctor args true known with
      | error e => simp [hr] at h
      | ok Γ' =>
        simp only [hr] at h
        obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
        exact ⟨⟨rfl, h1⟩, by simp [checkDeepCode, hr, bind, Except.bind, h2]⟩
  | Δ, Γ, .dropSlot s k, h => by
    unfold checkNoRcCode at h
    cases hs : Γ.ctx.rset.get? s with
    | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      cases p with
      | mk cls su =>
        cases su with
        | false => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
        | true =>
          simp only [hs, bind, Except.bind] at h
          cases hd : Γ.dropSlot s with
          | error e => simp [hd] at h
          | ok Γ' =>
            simp only [hd] at h
            obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
            exact ⟨h1, by simp [checkDeepCode, hd, bind, Except.bind, h2]⟩
  | _, _, .ensureUnique _ _ _, h => by
    simp [checkNoRcCode, throw, throwThe, MonadExceptOf.throw] at h
  | Δ, Γ, .jp j ps captured rec body k, h => by
    unfold checkNoRcCode at h
    cases hnd : nodupVars captured
    · simp [hnd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hnd, ↓reduceIte, bind, Except.bind] at h
      cases hcap : Γ.ctx.needCaptured j captured with
      | error e => simp [hcap] at h
      | ok u =>
        cases u
        simp only [hcap] at h
        cases hb : checkNoRcCode noRcFuns (if rec then Δ.insert j captured else Δ)
            (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
            borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells with
        | error e => simp [hb] at h
        | ok u' =>
          cases u'
          simp only [hb] at h
          obtain ⟨h1b, h2b⟩ := checkNoRcCode_sound_parts hb
          obtain ⟨h1k, h2k⟩ := checkNoRcCode_sound_parts h
          exact ⟨⟨h1b, h1k⟩, by simp [checkDeepCode, hnd, hcap, h2b, h2k, bind, Except.bind]⟩
  | Δ, Γ, .jmp j args, h => by
    exact ⟨trivial, by simpa [checkNoRcCode, checkDeepCode] using h⟩
  | Δ, Γ, .case x alts d, h => by
    unfold checkNoRcCode at h
    cases hn : Γ.ctx.need x "scrutinised" with
    | error e => simp [hn, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hn, bind, Except.bind] at h
      cases ha : checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells with
      | error e => simp [ha] at h
      | ok u' =>
        cases u'
        simp only [ha] at h
        obtain ⟨h1a, h2a⟩ := checkNoRcAlts_sound_parts ha
        obtain ⟨h1d, h2d⟩ := checkNoRcOpt_sound_parts h
        exact ⟨⟨h1a, h1d⟩, by simp [checkDeepCode, hn, h2a, h2d, bind, Except.bind]⟩
  | Δ, Γ, .ret a, h => by
    exact ⟨trivial, by simpa [checkNoRcCode, checkDeepCode] using h⟩
  | Δ, Γ, .tcall g args, h => by
    unfold checkNoRcCode at h
    cases hg : noRcFuns.contains g
    · simp [hg, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hg, ↓reduceIte, bind, Except.bind] at h
      exact ⟨trivial, by simpa [checkDeepCode, bind, Except.bind] using h⟩
  | _, _, .trap, _ => ⟨trivial, rfl⟩

theorem checkNoRcAlts_sound_parts {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {x : Var} {alts : List Alt},
      checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells = .ok () →
      altsNoDynamicRc alts ∧
      checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true natCells = .ok ()
  | _, _, _, [], _ => ⟨trivial, rfl⟩
  | Δ, Γ, x, .mk key body :: rest, h => by
    unfold checkNoRcAlts at h
    cases hb : checkNoRcCode noRcFuns Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells with
    | error e => simp [hb, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hb, bind, Except.bind] at h
      obtain ⟨h1b, h2b⟩ := checkNoRcCode_sound_parts hb
      obtain ⟨h1r, h2r⟩ := checkNoRcAlts_sound_parts h
      exact ⟨⟨h1b, h1r⟩, by simp [checkDeepAlts, h2b, h2r, bind, Except.bind]⟩

theorem checkNoRcOpt_sound_parts {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {d : Option Code},
      checkNoRcOpt noRcFuns Δ Γ d borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells = .ok () →
      optNoDynamicRc d ∧
      checkDeepOpt Δ Γ d borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true natCells = .ok ()
  | _, _, none, _ => ⟨trivial, rfl⟩
  | _, _, some _, h => checkNoRcCode_sound_parts h
end

theorem checkSemanticNoRcFuns_ok {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool} :
    ∀ {fs : List Fir.FunId},
      checkSemanticNoRcFuns F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs = .ok () →
      ∀ f, f ∈ fs → noRcFuns.contains f = true →
        ∃ fd body, F.fun? f = some fd ∧ candidate.get? f = some body ∧
          eraseCode body = fd.body ∧
          codeNoDynamicRc body ∧
          checkNoRcCode noRcFuns .leaf
            (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
              (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
            body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells = .ok ()
  | [], _, _, hm, _ => by cases hm
  | g :: gs, h, f, hm, hf => by
    unfold checkSemanticNoRcFuns at h
    cases hcg : noRcFuns.contains g with
    | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hcg] at hf; cases hf
      · exact checkSemanticNoRcFuns_ok h f hm' hf
    | true =>
      simp only [hcg, ↓reduceIte, bind, Except.bind] at h
      cases hfg : F.fun? g with
      | none => simp [hfg, throw, throwThe, MonadExceptOf.throw] at h
      | some gd =>
        cases hbg : candidate.get? g with
        | none => simp [hfg, hbg, throw, throwThe, MonadExceptOf.throw] at h
        | some body =>
          simp only [hfg, hbg] at h
          cases her : erases body gd.body with
          | false => simp [her, throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            simp only [her, ↓reduceIte] at h
            cases hnr : checkNoRcCode noRcFuns .leaf
                (DeepCtx.entryWith (gd.params.map (·.1)) (borrows.getD g [])
                  (uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1)
                body borrows uniqs duns (uniqs.getD g ([], false)).2 (duns.getD g ([], false)).2
                F.ctors F.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf) natCells with
            | error e => simp [hnr, throw, throwThe, MonadExceptOf.throw] at h
            | ok u =>
              cases u
              simp only [hnr] at h
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact ⟨gd, body, hfg, hbg, erases_sound body gd.body her,
                  (checkNoRcCode_sound_parts hnr).1, hnr⟩
              · exact checkSemanticNoRcFuns_ok h f hm' hf

/-- **Theorem T3 (Semantic `@[no_rc]` soundness):** when `checkSemanticNoRc` accepts a program
with `@[no_rc]` function set `noRcFuns`:
1. The whole program satisfies `checkDeepOwnedHonoured` (deep-uniqueness safety + T2 written
   `@borrowed`/`@unique` contracts honoured);
2. Every `f ∈ noRcFuns` erases to its FIR body, satisfies `codeNoDynamicRc` (zero `.inc`, zero
   `.ensureUnique`, every `reset`/`reuse` static-unique), and passes `checkNoRcCode` (closed
   `@[no_rc]` call graph, static-unique `dropSlot`, and every `.dec x` on a `dun` variable so its
   runtime drop is `PureFreeDrop` by `deepUniq_dropAll_pureFree`). -/
theorem checkSemanticNoRc_sound {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool}
    (h : checkSemanticNoRc F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells = true) :
    checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells = true ∧
    writtenHonoured F borrows uniqs = true ∧
    ∀ f, f < F.size → noRcFuns.contains f = true →
      ∃ fd body, F.fun? f = some fd ∧ candidate.get? f = some body ∧
        eraseCode body = fd.body ∧
        codeNoDynamicRc body ∧
        checkNoRcCode noRcFuns .leaf
          (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
            (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
          body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
          F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells = .ok () := by
  have hok := except_isOk h
  unfold checkSemanticNoRcE at hok
  cases hd : checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells
  · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
  · simp only [hd, ↓reduceIte] at hok
    have hwr : writtenHonoured F borrows uniqs = true := by
      simp only [checkDeepOwnedHonoured, Bool.and_eq_true] at hd
      exact hd.2
    exact ⟨rfl, hwr, fun f hf hmem => checkSemanticNoRcFuns_ok hok f (List.mem_range.mpr hf) hmem⟩

end IxCC.Own.Plain
