import IxCC.Cfg.Rc.Proof.Array.BasicHelpers

/-! # Certified Loop-Entry `ensureUnique` Step (`IxCC.Cfg.Rc.Proof.Array.BasicEnsureUnique`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

section ArrPrimStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-! ## Section 7: Certified Loop-Entry `ensureUnique` (`.ensureUnique dst src k`) -/

theorem arr_ensureUnique_continuation {F : Fir.Program} {P : Program} {fr : Cfg.Frame}
    {ρ : Own.Env} {saved : List Own.Plain.JEntry} {dst src : Fir.Var} {k : Own.Plain.Code}
    {rslots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.ensureUnique dst src k) rslots) :
    ∃ rest, fr.rest = ensureUniqMarker P.base.size dst src :: rest ∧
      ∀ v, At F P { fr with rest, env := fr.env.insert dst v } (ρ.insert dst v) saved k rslots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  change reuseCtorsOk F.ctors k = true at rc
  change Cfg.Proof.Impl fd.block? fr.fn scope fr.blk params (ensureUniqMarker P.base.size dst src :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = ensureUniqMarker P.base.size dst src ::
    Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  refine ⟨_, cursor, fun v => ?_⟩
  refine ⟨fd, scope, params, ensureUniqMarker P.base.size dst src :: acc, next, first, dst + 1, slotBase,
    lookup, range, layout, rfl, Cfg.Proof.Sub.insert env dst v, ?_, ⟨vb.1, loSlot.2⟩,
    slotSub.insert_var vb.1 v, scopedNames.2, vb.2, rc, ?_⟩
  · intro y value hy
    by_cases eq : y = dst
    · subst y; exact Nat.lt_succ_self dst
    · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
      exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
  · apply (joins.agree ?_).mono (show lo ≤ dst + 1 by omega)
    intro y hy
    exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ dst)

theorem checked_ensureUniq_realN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {nc : Bool}
    (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {dst src : Fir.Var} {k : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : At F P source ρ saved (.ensureUnique dst src k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction) :
    dst < funcFirst bodies source.fn sourceFunction := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, _,
    _, _, _, _, _, _, _, _⟩ := before
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block
    (checked_source_boundsN checked range sourceLookup lookup) blockLookup
  have member : ensureUniqMarker P.base.size dst src ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.ensureUnique dst src k) F.ctors slotBase) := by
    simp [skeleton, ensureUniqMarker, Cfg.Proof.spine]
  have hbi := List.all_eq_true.mp bound.2.1 _ member
  have hnr : reserved P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, reserved]
  have hnru : isReuseOp P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, isReuseOp]
  have heu : isEnsureUniqOp P.base.size (ensureUniqMarker P.base.size dst src) = true := by
    simp [ensureUniqMarker, isEnsureUniqOp]
  simp only [instrBound, hnr, hnru, heu, Bool.false_eq_true, ↓reduceIte] at hbi
  simp only [decodeEnsureUniq, ensureUniqMarker, beq_self_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hbi
  exact hbi.1

theorem checked_ensureUniq_real {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {dst src : Fir.Var} {k : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : At F P source ρ saved (.ensureUnique dst src k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction) :
    dst < funcFirst bodies source.fn sourceFunction :=
  checked_ensureUniq_realN (nc := false) checked before sourceLookup

theorem ensureUnique_avail_sub {Γ Γ' : Ctx} {dst src : Fir.Var}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (h : Γ.ensureUnique dst src = .ok Γ') :
    (Γ.avail src = true) ∧ (∀ z, z ≠ dst → Γ'.avail z = true → Γ.avail z = true) := by
  unfold Own.Plain.Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h; cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      refine ⟨by simp [Own.Plain.Ctx.avail_eq, hi], fun z hne hz => ?_⟩
      split at hz
      · exact ctx_setImmUniq_avail_ne hne hz
      · exact ctx_setImm_avail_ne hne hz
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        have hw := Own.Plain.Ctx.take_weaker ht
        have he1 : ∀ y e, Γ₁.brw.get? y = some e → e ≤ Γ₁.epoch := by
          rw [hw.brw, hw.epoch]; exact hepoch
        refine ⟨ctx_take_avail ht, fun z hne hz =>
          hw.avail (ctx_release_avail_sub he1 (ctx_addUniqOwn_avail_ne hne hz))⟩

theorem ensureUnique_avail_self {Γ Γ' : Ctx} {dst src : Fir.Var}
    (h : Γ.ensureUnique dst src = .ok Γ') : Γ'.avail dst = true := by
  unfold Own.Plain.Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h; cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      split <;> simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
        Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_self]
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
          Own.Plain.Ctx.tokens, Src.NatMap.getD, Src.NatMap.get?_insert_self]

private theorem liveBack_of_evalEnsureUnique {H H' : Own.Heap} {ρ : Own.Env} {src : Fir.Var}
    {res : Own.RVal} (h : Own.Plain.evalEnsureUnique ρ H src = .ok (res, H')) :
    LiveBack H H' := by
  unfold Own.Plain.evalEnsureUnique at h
  cases hg : ρ.get? src with
  | none => simp [hg] at h
  | some u =>
    simp only [hg] at h
    cases u with
    | lit _ | ctor0 _ | erased =>
      simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact LiveBack.refl H
    | loc l =>
      cases hc : H.cell? l with
      | none => simp [hc] at h
      | some cell =>
        cases cell with
        | dead => simp [hc] at h
        | live rc m b =>
          by_cases hu : rc = 1 ∧ m = .dyn
          · obtain ⟨rfl, rfl⟩ := hu
            simp only [hc, Sem.Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact LiveBack.refl H
          · have hcl : (match Own.Plain.incList H b.fields with
              | some H₁ =>
                let (r, H₂) := H₁.alloc .rc b
                Sem.Result.ofOption ((Own.Rc.dropAll H₂ [.loc l]).map (r, ·))
              | none => .stuck) = .ok (res, H') := by
              simp only [hc] at h
              cases rc with
              | zero => exact h
              | succ r' => cases r' with
                | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact h
                | succ _ => exact h
            cases hi : Own.Plain.incList H b.fields with
            | none => simp [hi] at hcl
            | some H₁ =>
              simp only [hi] at hcl
              cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
              | none => simp [hd, Sem.Result.ofOption] at hcl
              | some H₃ =>
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                  Prod.mk.injEq] at hcl
                obtain ⟨_, rfl⟩ := hcl
                exact ((LiveBack.of_incList hi).trans (LiveBack.of_alloc H₁ .rc b)).trans
                  (LiveBack.of_dropAll (H₁.alloc .rc b).2 [.loc l] hd)

/-- **`.ensureUnique dst src k`** on the certified RC array route (via `CursorRaw.step_call_nat64` +
`Own.Plain.ensureUnique_step` + `arr_wrapEnsureUniq_spec`). -/
theorem arr_ensureUnique_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {dst src : Fir.Var} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.ensureUnique dst src k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind dst (.arg (.var src)) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_bind_arg]
  -- Extract `allowUniqReset = false`, `Γ.ensureUnique dst src = .ok Γ'`, and `typed` from `before.typed`
  have htypedEU := before.typed
  simp only [Own.Plain.checkCode] at htypedEU
  have hstrictF : (!Own.Plain.mapHasEnsureUnique bodies) = false := by
    cases hs : (!Own.Plain.mapHasEnsureUnique bodies) with
    | false => rfl
    | true =>
      simp only [hs, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at htypedEU
      cases htypedEU
  simp only [hstrictF, Bool.false_eq_true, ↓reduceIte] at htypedEU
  obtain ⟨Γ', hEU, typed⟩ :
      ∃ Γ', Γ.ensureUnique dst src = .ok Γ' ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs false false
          duns retDun jDuns = .ok () := by
    cases h1 : Γ.ensureUnique dst src with
    | error e => simp [h1, bind, Except.bind] at htypedEU
    | ok Γ' => simp only [h1, bind, Except.bind] at htypedEU; exact ⟨Γ', rfl, htypedEU⟩
  have scope : dst ∉ live ∧ Own.Plain.argIn live (.var src) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [dst])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
      and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have hkTL : F.hasToList = false → (Own.Plain.eraseCode k).hasToList = false :=
    fun hno => (code_hasToList_bind (before.noToList hno)).2
  have hownedF : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv
      roots lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
      jUniqs false duns retDun jDuns := by
    have h0 := before.owned
    rw [hstrictF] at h0; exact h0
  obtain ⟨logical, res, H', owned', hfirOk, hevalEU, st'F, hreach, hpriv⟩ :=
    Own.Plain.ensureUnique_step hownedF fresh hEU rfl
  have st' : Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [dst]) Γ'
      (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex Δ sourceJoins ownedJoins
      borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
    rw [hstrictF]; exact st'F
  rw [hfirOk, Sem.Result.bind_ok]
  obtain ⟨hsrcAvail, havailSub⟩ := ensureUnique_avail_sub before.owned.pre.epochs hEU
  obtain ⟨aVal, wSrc, haOwn, hwSrc, hdenSrc⟩ := before.owned.den src hsrcAvail
  have hlogEq : wSrc = logical := by
    simp only [Fir.evalRhs, Fir.Arg.eval, hwSrc, Sem.Result.ofOption, Sem.Result.ok.injEq] at hfirOk
    exact hfirOk
  subst wSrc
  -- Lowering receipt: `ensureUniqMarker` -> `ArrayUniq.ensureUniqId l kKind`
  obtain ⟨tail, head, continuation⟩ := arr_ensureUnique_continuation before.layout
  obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨hisArr, hkindEq, hactEq⟩ := arrConsume_ensureUnique hcons
  subst hactEq
  let kKind : ElemKind := (arrLayoutOf F).arrKind source.fn src
  let callee : Nat := ArrayUniq.ensureUniqId (layoutOf P) kKind
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hframeArgs : Own.evalArgs source.env [.var src] = some [aVal] := by
    simp [Own.evalArgs, Own.evalArg, before.lexical.1 src aVal haOwn]
  have hreal : dst < funcFirst bodies source.fn sourceFunction :=
    checked_ensureUniq_real admission.scopedProgram before.layout sourceLookup
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have hlen := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
  have hwrapOk := arrRaw_wrapperOk hlen main ll
  have habi := arrEnsureUniq_abi_match F P pairs kKind
  have hfitArgs : ∀ i sw v, ((arrRawTablesOf F P pairs).paramWidths callee 0).getD i none = some sw →
      ([aVal] : List Own.RVal)[i]? = some v → ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size) := by
    intro i sw v hsw; rw [habi.1] at hsw; simp at hsw
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  -- Extract array shape and representation invariants of `src` from `hisArr`!
  have hsrcArrShape : ∃ e len, ((arrLayoutOf F).cert.fn source.fn).var src = .arr e len := by
    cases hs : ((arrLayoutOf F).cert.fn source.fn).var src with
    | arr e len => exact ⟨e, len, rfl⟩
    | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at hisArr
  obtain ⟨eSrc, lenSrc, hvarSrc⟩ := hsrcArrShape
  have hsrcRep0 := before.shape.envRepOk src aVal hsrcAvail haOwn
  rw [hvarSrc] at hsrcRep0
  have hkKindEq : Cfg.Rc.Raw.shapeElemKindToRt eSrc.elemKind = kKind := by
    simp [kKind, Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hvarSrc]
  have hkA : ∀ l, aVal = .loc l → LiveArrKind addresses memory l kKind :=
    hkKindEq ▸ ValRepOk_liveArrKind heap.ready heap.ordered hsrcRep0
  cases hsrcRep0 with | @arr _ _ _ _ xs0 hAsArr hKMatch hElemsRep =>
  obtain ⟨fsA, hasA⟩ : ∃ fs, aVal.asArr H = some fs := by
    cases aVal with
    | lit _ | erased => simp [arrRepModel] at hAsArr
    | ctor0 c =>
      simp only [arrRepModel] at hAsArr
      split at hAsArr
      · rename_i hEq; have hEq' := beq_iff_eq.mp hEq; subst hEq'; exact ⟨[], by simp [Own.RVal.asArr, Fir.arrInfo]⟩
      · cases hAsArr
    | loc l =>
      simp only [arrRepModel] at hAsArr
      cases hcl : H.cell? l with
      | none => simp [hcl] at hAsArr
      | some cell => cases cell with
        | dead => simp [hcl] at hAsArr
        | live r m bd =>
          simp only [hcl] at hAsArr
          split at hAsArr
          · rename_i hct; have hct' := beq_iff_eq.mp hct; exact ⟨bd.fields, by simp [Own.RVal.asArr, hcl, hct', Fir.arrInfo]⟩
          · cases hAsArr
  have hc0A : ∀ c, aVal = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
    intro c hEq hck
    have hok := before.frame.compatible.args hliveArgs hframeArgs aVal List.mem_cons_self
    rw [hEq] at hok
    rcases hok with ⟨hof, _⟩ | hArr0
    · exfalso
      have htab := hof.table; rw [arrTablesOf_ctors] at htab
      unfold Fir.CtorInfo.ofKey at htab; rw [hck] at htab
      cases hf : P.base.ctors.find? (·.key == .arr) with
      | none => simp [hf] at htab
      | some c' =>
        have hany : P.base.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        have hna := admission.noArrCtor; simp [hany] at hna
    · exact hArr0
  have hconsA : ∀ l', refsIn l' [aVal] ≤ holdRoots external (roots ++ slotVals) l' := by
    intro l'
    unfold Own.Plain.Ctx.ensureUnique at hEU
    cases hk : Γ.known dst with
    | true =>
      simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at hEU; cases hEU
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at hEU
      cases hi : Γ.isImm src with
      | true =>
        obtain ⟨v', hv', himmV⟩ := before.owned.immOk src hi
        have : v' = aVal := Option.some.inj (hv'.symm.trans haOwn); subst v'
        cases aVal with
        | loc l => exact absurd rfl (himmV l)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte] at hEU
        cases ht : Γ.take src with
        | error _ => simp [ht, bind, Except.bind] at hEU
        | ok Γ₁ =>
          obtain ⟨v', _, owned₁, hv', _, _, _, hs₁, _⟩ := Own.Plain.take_sem before.owned.takeInv ht
          have : v' = aVal := Option.some.inj (hv'.symm.trans haOwn); subst v'
          have := hs₁ l'; simp only [holdRoots, refsIn_append, refsIn] at this ⊢; omega
  have hevalEU0 : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 aVal) H 0 = .ok (res, H') := by
    simpa [Own.Plain.evalEnsureUnique, haOwn, Src.NatMap.get?_insert_self] using hevalEU
  -- Execute call to `wrapEnsureUniq` via `CursorRaw.step_call_nat64`!
  rcases CursorRaw.step_call_nat64
      (source := { source with rest := .bind dst (.fir (.call callee [.var src])) :: rest })
      before.frame.lookup pos before.frame.words before.frame.raws supply
      rfl hreal hframeArgs hfitArgs memory context callers with
    ⟨lbl, ppos, dstReg, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | failure
  · rw [habi.1] at hslots
    cases hslots with | cons hslotA hnil => cases hnil with | nil =>
    rename_i wA
    have hfnEU : lp.funcs[callee]? =
        some (ArrayUniq.wrapEnsureUniqFunc (ArrayNative.staticFns (layoutOf P)) kKind) :=
      arrRaw_wrapEnsureUniq hlen main kKind ll
    obtain ⟨wObj, entryEnv, hfnW, hbindE, hout⟩ :=
      arr_wrapEnsureUniq_spec hwrapOk hfnEU heap.ready heap.ordered hc0A hconsA hslotA hasA hkA hevalEU0
    have henter : Lir.enter lp callee [wA] =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, lp, arrSourceStage, hfnW, hbindE]
    have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
        .next
          { mem := memory, ctx := context,
            stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
              { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dstReg] } :: callers }
          true :=
      Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfnObj hblk hppos hstmt hevalArgs henter
    rcases hout with ⟨resW, mem', bump', addrs', slots', lists', charges,
        hret1, hready', -, hresW, holdAddr, hak, hresKindOk, _, _⟩ | hfailEU
    · have hretStar := hret1 { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dstReg] }
        callers dstReg rfl
      have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
        intro l'; have := st'.counts l'; simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
      have hextEq : (fun l' => holdRoots external (roots ++ slotVals) l' - refsIn l' [aVal] + refsIn l' [res]) =
          holdRoots external (owned' ++ slotVals) :=
        arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
      have hready'' := hready'.congr_external hextEq
      obtain ⟨hHok', hgrow, hresBnd⟩ :=
        Own.Plain.evalEnsureUnique_shape heap.ordered before.lexical.2.2.2.1 hevalEU
      have hhist : HeapHistory H.size addresses H'.size addrs' := ⟨hgrow, holdAddr⟩
      have hlb : LiveBack H H' := liveBack_of_evalEnsureUnique hevalEU
      -- `ArrHeapCtorOk` and `ArrValueCtorOk` preservation across `evalEnsureUnique`
      have hctorPres : ArrHeapCtorOk (arrTablesOf P pairs) H' ∧ ArrValueCtorOk (arrTablesOf P pairs) res := by
        have haOk : ArrValueCtorOk (arrTablesOf P pairs) aVal :=
          before.frame.compatible.args hliveArgs hframeArgs aVal List.mem_cons_self
        unfold Own.Plain.evalEnsureUnique at hevalEU
        rw [haOwn] at hevalEU
        cases aVal with
        | lit _ | ctor0 _ | erased =>
          simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
          obtain ⟨rfl, rfl⟩ := hevalEU; exact ⟨heap.compatible, haOk⟩
        | loc l =>
          cases hcl : H.cell? l with
          | none => simp [hcl] at hevalEU
          | some cell => cases cell with
            | dead => simp [hcl] at hevalEU
            | live rc m bd =>
              by_cases hu : rc = 1 ∧ m = .dyn
              · obtain ⟨rfl, rfl⟩ := hu
                simp only [hcl, Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
                obtain ⟨rfl, rfl⟩ := hevalEU; exact ⟨heap.compatible, trivial⟩
              · have hcl' : (match Own.Plain.incList H bd.fields with
                  | some H₁ =>
                    let (r, H₂) := H₁.alloc .rc bd
                    Sem.Result.ofOption ((Own.Rc.dropAll H₂ [.loc l]).map (r, ·))
                  | none => .stuck) = .ok (res, H') := by
                  simp only [hcl] at hevalEU
                  cases rc with
                  | zero => exact hevalEU
                  | succ r' => cases r' with
                    | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact hevalEU
                    | succ _ => exact hevalEU
                cases hi : Own.Plain.incList H bd.fields with
                | none => simp [hi] at hcl'
                | some H₁ =>
                  simp only [hi] at hcl'
                  cases hd : Own.Rc.dropAll (H₁.alloc .rc bd).2 [.loc l] with
                  | none => simp [hd, Sem.Result.ofOption] at hcl'
                  | some H₃ =>
                    simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                      Prod.mk.injEq] at hcl'
                    obtain ⟨rfl, rfl⟩ := hcl'
                    have hbdOk := heap.compatible l rc m bd hcl
                    exact ⟨((heap.compatible.incList hi).alloc hbdOk).dropAll _ _ hd, by
                      rw [Own.Proof.alloc_fst]; trivial⟩
      obtain ⟨hheapOkCtor', hresOkCtor⟩ := hctorPres
      -- Shape & representation preservation for `dst` (erases to `.bind dst (.arg (.var src)) k`)
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | bind hrhsOk hkOk =>
      have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var dst) logical :=
        Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk hfirOk
      have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var dst) logical :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le dst) hvalOkFs
      have hdenRes : Own.Proof.Den H' res logical := by
        obtain ⟨v', w', hv', hw', hd⟩ := st'.den dst (ensureUnique_avail_self hEU)
        have : v' = res := Option.some.inj (hv'.symm.trans (Src.NatMap.get?_insert_self ..))
        have : w' = logical := Option.some.inj (hw'.symm.trans (Src.NatMap.get?_insert_self ..))
        subst_vars; exact hd
      have hfitRes := arrShape_wantFit_var hparts sourceLookup hdenRes hvalOk
      have hslotRet : SlotValW addrs' ((arrRawTablesOf F P pairs).retWidth callee) res resW := by
        rw [habi.2]; exact hresW
      have hW1 : FusedWords addrs'
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
        hhist.words (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy))
          before.frame.bounded
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
      rcases hresume (addresses' := addrs') (mem' := mem') (callers' := callers)
          hslotRet hfitRes hW1 hR1 with
        ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert dst res) := by
          intro y v hy
          by_cases hyd : y = dst
          · subst hyd; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
          · rw [Src.NatMap.get?_insert_ne _ _ hyd] at hy
            exact (before.frame.bounded y v hy).mono hgrow
        have hframe' : ArrFrameState F P pairs lp addrs' H'.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert dst res } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind dst hresOkCtor⟩
        have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
          (source.env.insert dst res)
        -- Prove `ValRepOk` for `res` at `dst`'s shape via `flowOkRep_sound_rep` on `eSrc`!
        have hflows := before.shape.codeFlows
        simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
          Bool.and_eq_true] at hflows
        have hargLe : ShapeLeRep (.arr eSrc lenSrc)
            (((arrLayoutOf F).cert.fn source.fn).var dst) := by
          have hvarSrcFs : fs.var src = .arr eSrc lenSrc :=
            (href.var_arr_iff src eSrc lenSrc).mpr hvarSrc
          have rec_le : ∀ {r τ}, Fir.Shape.RhsOk F (arrLayoutOf F).cert fs
              r τ → r = .arg (.var src) → ShapeLeRep (.arr eSrc lenSrc) τ := by
            intro r τ hr hEq
            induction hr with
            | arg ha =>
              cases hEq
              cases ha with | var hle => rw [hvarSrcFs] at hle; exact ShapeLeRep.of_le hle
            | weaken _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
            | _ => cases hEq
          exact ShapeLeRep.trans (rec_le hrhsOk rfl) (ShapeLeRep.of_le (href.var_le dst))
        have hresArrRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H' addrs' mem')
            (.arr eSrc lenSrc) res := by
          have hsrcRepA : ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
              (.arr eSrc lenSrc) aVal := by
            have := before.shape.envRepOk src aVal hsrcAvail haOwn; rwa [hvarSrc] at this
          unfold Own.Plain.evalEnsureUnique at hevalEU
          rw [haOwn] at hevalEU
          cases aVal with
          | lit _ | erased => simp [Own.RVal.asArr] at hasA
          | ctor0 c =>
            simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
            obtain ⟨rfl, rfl⟩ := hevalEU
            have hcEq := hc0A c rfl (by
              simp only [Own.RVal.asArr] at hasA
              split at hasA
              · assumption
              · cases hasA)
            subst hcEq
            exact .arr (k := none) (xs := []) (by simp [arrRepModel]) (fun _ h => by cases h) (fun _ h => by cases h)
          | loc l =>
            cases hcl : H.cell? l with
            | none => simp [hcl] at hevalEU
            | some cell => cases cell with
              | dead => simp [hcl] at hevalEU
              | live rc m bd =>
                by_cases hu : rc = 1 ∧ m = .dyn
                · obtain ⟨rfl, rfl⟩ := hu
                  simp only [hcl, Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
                  obtain ⟨rfl, rfl⟩ := hevalEU
                  exact ValRepOk_preserve heap.ready heap.ordered hak hlb.2 hsrcRepA
                    ⟨logical, hdenRes⟩ (before.lexical.2.2.2.1 src (.loc l) haOwn)
                · have hcl' : (match Own.Plain.incList H bd.fields with
                    | some H₁ =>
                      let (r, H₂) := H₁.alloc .rc bd
                      Sem.Result.ofOption ((Own.Rc.dropAll H₂ [.loc l]).map (r, ·))
                    | none => .stuck) = .ok (res, H') := by
                    simp only [hcl] at hevalEU
                    cases rc with
                    | zero => exact hevalEU
                    | succ r' => cases r' with
                      | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact hevalEU
                      | succ _ => exact hevalEU
                  cases hi : Own.Plain.incList H bd.fields with
                  | none => simp [hi] at hcl'
                  | some H₁ =>
                    simp only [hi] at hcl'
                    cases hd : Own.Rc.dropAll (H₁.alloc .rc bd).2 [.loc l] with
                    | none => simp [hd, Sem.Result.ofOption] at hcl'
                    | some H₃ =>
                      simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                        Prod.mk.injEq] at hcl'
                      obtain ⟨rfl, rfl⟩ := hcl'
                      have hsz1 : H₁.size = H.size := incList_size hi
                      have hresL : (H₁.alloc .rc bd).1 = .loc H.size := by rw [Own.Proof.alloc_fst, hsz1]
                      rw [hresL]
                      have hcellNew2 : (H₁.alloc .rc bd).2.cell? H.size = some (.live 1 .dyn bd) := by
                        rw [← hsz1]; exact Own.Proof.alloc_cell .rc H₁ bd
                      have hresK := hresKindOk H.size hresL
                      have ⟨hbdCtor, hxsEq⟩ : bd.ctor = Fir.arrInfo bd.fields.length ∧ xs0 = bd.fields := by
                        simp only [arrRepModel, hcl] at hAsArr
                        split at hAsArr
                        · rename_i hct
                          simp only [Option.some.injEq, Prod.mk.injEq] at hAsArr
                          exact ⟨beq_iff_eq.mp hct, hAsArr.2.symm⟩
                        · cases hAsArr
                      -- `hdenRes` on `.loc H.size` directly yields live cell `H₃.cell? H.size` AND `Den H₃` for every field!
                      rw [hresL] at hdenRes
                      obtain ⟨r3, m3, bd3, ws3, hcell3, _, hds3⟩ := Own.Proof.den_loc hdenRes
                      have hbd3Eq : bd3 = bd ∧ m3 = .dyn := by
                        obtain ⟨r2, hc2⟩ := (LiveBack.of_dropAll (H₁.alloc .rc bd).2 [.loc l] hd).2
                          H.size r3 m3 bd3 (Own.Proof.cell?_some hcellNew2) hcell3
                        rw [hcellNew2] at hc2; cases hc2; exact ⟨rfl, rfl⟩
                      obtain ⟨hbd3, hm3⟩ := hbd3Eq; subst bd3; subst m3
                      have hdenField : ∀ u ∈ bd.fields, ∃ w, Own.Proof.Den H₃ u w := by
                        have haux : ∀ (as : List Own.RVal) (bs : List Fir.Val),
                            Own.toFirList H₃ H₃.size as = some bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H₃ u w := by
                          intro as
                          induction as with
                          | nil => intro _ _ _ hm; cases hm
                          | cons a as' ih =>
                            intro bs h
                            simp only [Own.toFirList] at h
                            cases ha : Own.toFir H₃ H₃.size a with
                            | none => simp [ha] at h
                            | some w =>
                              cases has' : Own.toFirList H₃ H₃.size as' with
                              | none => simp [ha, has'] at h
                              | some ws' =>
                                intro u hm; rcases List.mem_cons.mp hm with rfl | hm'
                                · exact ⟨w, Own.Proof.toFir_ext (Own.Proof.Ext.refl H₃) (Nat.le_succ _) ha⟩
                                · exact ih ws' has' u hm'
                        exact haux bd.fields ws3 hds3
                      have hElems3 : ∀ u ∈ bd.fields,
                          RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H₃ addrs' mem') eSrc u := by
                        intro u huMem
                        have huRep : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory) eSrc u :=
                          hElemsRep u (hxsEq ▸ huMem)
                        have huBnd : Own.Plain.Bounded H.size u := by
                          cases huEq : u with
                          | lit _ | ctor0 _ | erased => trivial
                          | loc ch =>
                            rw [huEq] at huMem
                            have := (heap.ordered l rc m bd hcl).2.2.2.2 ch huMem
                            have hll : l < H.size := Own.Proof.cell?_some hcl
                            show ch < H.size; omega
                        exact ValRepOk_preserve heap.ready heap.ordered hak hlb.2 huRep
                          (hdenField u huMem) huBnd
                      have hcellK : cellShapeElemKind addrs' mem' H.size = eSrc.elemKind := by
                        rw [cellShapeElemKind_of_liveArrKind hresK, ← hkKindEq]
                        cases eSrc.elemKind with
                        | boxed => rfl
                        | packed w => cases w <;> rfl
                      refine .arr (k := some (cellShapeElemKind addrs' mem' H.size)) (xs := bd.fields)
                        ?_ (fun k' hk' => by cases hk'; exact hcellK) hElems3
                      simp only [arrRepModel, hcell3, hbdCtor, beq_self_eq_true, ↓reduceIte]
        have hresRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H' addrs' mem')
            (((arrLayoutOf F).cert.fn source.fn).var dst) res := by
          have hfl1 := hflows.1
          simp only [Fir.Shape.argShape, hvarSrc] at hfl1
          exact flowOkRep_sound_rep hparts.allBoxedOk hargLe hfl1 hresArrRep
        have hshapeAsBind : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv
            sourceJoins ownedJoins (.bind dst (.arg (.var src)) k) :=
          ⟨before.shape.codeOk, before.shape.codeFlows, before.shape.arrCode,
           before.shape.noSwitchRaw, before.shape.envOk, before.shape.envRepOk,
           before.shape.immEnvRepOk, before.shape.joinsOk, before.shape.joinsImmRepOk⟩
        have hshape' : ArrShapeState F H' addrs' mem' source.fn Γ'
            (sourceEnv.insert dst logical) (ownedEnv.insert dst res) sourceJoins ownedJoins k :=
          arrShape_bind_update hshapeAsBind heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
            hvalOk hresRep havailSub (fun z v hne ha hz => by
              obtain ⟨v', w', hv', _, hdw⟩ := st'.den z ha
              rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
              have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
              exact ⟨w', hdw⟩)
        have heap' : ArrHeapState P pairs H' addrs' mem' external (owned' ++ slotVals)
            context base bump' limit regionBytes slots' lists' :=
          ⟨hready'', hHok', hheapOkCtor', heap.extent⟩
        have huok' : ArrayUniq.UOk Γ' (Src.NatSet.insert (uniqVars.erase src) dst) :=
          before.uok.ensureUnique hEU
        have activation : ArrActivation F P pairs lp H' addrs' mem' external (live ++ [dst]) Γ' Δ
            (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex sourceJoins ownedJoins
            k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert dst res } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (Src.NatSet.insert (uniqVars.erase src) dst) (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨st', (by rw [hstrictF]; exact typed), continuation res, hframe', hshape', bodyScope, afterRun, hfused',
            hkTL, before.joinsNoToList, huok', before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk, before.joinsDecsOk,
            before.projNotIn.of_ensureUnique (projOf_none_of_fresh before.owned fresh).1 hEU,
            before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
              rw [rset_ensureUnique hEU] at hs; exact hs)⟩
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + charges) + 0)
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) afterRun]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
          exact (hpreStar.trans hmid).trans hpostStar
        exact ArrResultAt.prefix htrace hreach hpriv hhist hlb ⟨mem', rfl, hak⟩ (by omega)
          (next H' addrs' external retUniq priv rslots slotVals jUniqs retDun jDuns
            (Src.NatSet.insert (uniqVars.erase src) dst) (live ++ [dst]) Γ' Δ
            (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert dst res }
            after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · refine ArrResultAt.of_fails ?_
        rw [hinit]
        have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
        exact fails_prefix (hpreStar.trans hmid) hfailPost
    · obtain ⟨cFail, hfail⟩ :=
        hfailEU ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dstReg] } :: callers)
      exact ArrResultAt.of_fails (by
        rw [hinit]
        exact reaches_resource_fails
          (Sem.Reaches.star (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) (hfail 0)))
  · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

end ArrPrimStep

end IxCC.Cfg.Rc.Proof.Array
