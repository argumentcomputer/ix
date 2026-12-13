import IxCC.Own.Plain.Proof.Owned.DeepSteps

/-! # `reset` step for `checkDeepCode`

- `promoteResetFields_props`: invariants of `Ctx.promoteResetFields` (`isImm`, `isPbrw`, `rset`,
  `pbrw`, `tokens` monotonicity, `isUniq` monotonicity, erasure → strict token increase, `avail`,
  and `epochs`).
- `promoteResetFieldsDun_ctx`: relates `DeepCtx.promoteResetFieldsDun` (for arbitrary `xIsDun`)
  to `Ctx.promoteResetFields` — every field of `.ctx` agrees identically except `uniq`, where
  newly promoted live fields of a `dun` scrutinee enter both `uniq` and `dun`.
- `deep_reset_step`: wraps `reset_step` on `st.flat`, establishes `IsoPreserved`, and when
  `Γ.isDun x = true`, certifies `DeepUniqVal` (and `UniqVal`) on every promoted live field via
  `DeepUniqVal.reset_field_after_drop`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

private theorem release_avail_of_epochs' {Γ : Ctx}
    (he : ∀ x e, Γ.brw.get? x = some e → e ≤ Γ.epoch)
    {y : Var} (hy : Γ.release.avail y = true) : Γ.avail y = true := by
  simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.release,
    Bool.or_eq_true] at hy ⊢
  rcases hy with ((hi | ht) | hb) | hpb
  · exact Or.inl (Or.inl (Or.inl hi))
  · exact Or.inl (Or.inl (Or.inr ht))
  · have := he y (Γ.epoch + 1) (eq_of_beq hb); omega
  · exact Or.inr hpb

/-- Structural invariants of `Ctx.promoteResetFields`. -/
private theorem promoteResetFields_props {Γ0 : Ctx} {x : Var} {key : Key.CtorKey} :
    ∀ {j : Nat} {fs : List (Option Var)} {ca cb : Ctx},
      Ctx.promoteResetFields Γ0 x key false j fs ca = .ok cb →
      (∀ y, cb.isImm y = ca.isImm y) ∧
      (∀ y, cb.isPbrw y = ca.isPbrw y) ∧
      cb.rset = ca.rset ∧
      cb.pbrw = ca.pbrw ∧
      (∀ y, ca.tokens y ≤ cb.tokens y) ∧
      (∀ y, cb.isUniq y = true → ca.isUniq y = true) ∧
      (∀ y, ca.isUniq y = true → cb.isUniq y = false → ca.isImm y = false ∧ ca.tokens y < cb.tokens y) ∧
      ((∀ y, ca.avail y = true → Γ0.avail y = true) → ∀ y, cb.avail y = true → Γ0.avail y = true) ∧
      ((∀ z e, ca.brw.get? z = some e → e ≤ ca.epoch) → ∀ z e, cb.brw.get? z = some e → e ≤ cb.epoch)
  | _, [], ca, cb, h => by
    simp only [Ctx.promoteResetFields, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => Nat.le_refl _, fun _ hy => hy,
      (fun _ h1 h2 => by rw [h1] at h2; cases h2), fun h' => h', fun h' => h'⟩
  | j, none :: rest, ca, cb, h =>
    promoteResetFields_props (j := j + 1) h
  | j, some w :: rest, ca, cb, h => by
    simp only [Ctx.promoteResetFields] at h
    cases hwx : (w == x) with
    | true => simp [hwx, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hwx, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : (Γ0.projOf.get? w == some (x, key, j)) with
      | false => simp [hp, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hp, ↓reduceIte] at h
        cases hav : Γ0.avail w with
        | false => simp [hav, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | true =>
          simp only [hav, ↓reduceIte] at h
          cases hiw : ca.isImm w with
          | true =>
            simp only [hiw, ↓reduceIte] at h
            exact promoteResetFields_props (j := j + 1) h
          | false =>
            simp only [hiw, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
            let cm : Ctx := ({ ca with brw := ca.brw.erase w, uniq := ca.uniq.erase w, dun := ca.dun.erase w }.addOwn w 1)
            obtain ⟨himm, hpbrw, hrset, hpbrwEq, htokLe, huMono, huErase, havPr, hepPr⟩ :=
              promoteResetFields_props (j := j + 1) (ca := cm) h
            have htokStep : ∀ y, ca.tokens y ≤ cm.tokens y := fun y => by
              by_cases hyw : y = w
              · subst y; simp [cm, Ctx.tokens_eq, Ctx.addOwn, Src.NatMap.get?_insert]
              · simp [cm, Ctx.tokens_eq, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyw]
            refine ⟨himm, hpbrw, hrset, hpbrwEq, fun y => Nat.le_trans (htokStep y) (htokLe y),
              fun y hy => by
                have hm := huMono y hy
                exact (natSet_contains_erase.mp hm).2,
              fun y hau hbu => by
                by_cases hyw : y = w
                · subst y
                  have h1 : ca.tokens w + 1 = cm.tokens w := by
                    simp [cm, Ctx.tokens_eq, Ctx.addOwn, Src.NatMap.get?_insert]
                  have h2 := htokLe w
                  exact ⟨hiw, by omega⟩
                · have hmU : cm.isUniq y = true := by
                    simp only [cm, Ctx.isUniq, Ctx.addOwn, Src.NatMap.contains,
                      Src.NatMap.get?_erase, hyw, ↓reduceIte]
                    exact hau
                  obtain ⟨hni', hlt'⟩ := huErase y hmU hbu
                  have htokEq' : cm.tokens y = ca.tokens y := by
                    simp [cm, Ctx.tokens_eq, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyw]
                  exact ⟨hni', by omega⟩,
              fun havA => havPr (fun y hy => by
                by_cases hyw : y = w
                · subst y; exact hav
                · apply havA y
                  simp only [cm, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
                    Ctx.isPbrw, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyw,
                    Src.NatMap.get?_erase, hyw, ↓reduceIte] at hy ⊢
                  exact hy),
              fun hepA => hepPr (fun z e hz => by
                simp only [cm, Ctx.addOwn, Src.NatMap.get?_erase] at hz
                by_cases hzw : z = w
                · simp [hzw] at hz
                · simp only [hzw, ↓reduceIte] at hz
                  exact hepA z e hz)⟩

/-- The deep field promotion keeps, in its context, every `dun` variable's uniqueness: a promoted
non-immediate field leaves the context's `dun`. -/
theorem promoteResetFieldsDun_ctxDunUniq {Γ0 : DeepCtx} {x : Var} {key : Key.CtorKey}
    {xIsDun : Bool} :
    ∀ {j : Nat} {fs : List (Option Var)} {Γa Γb : DeepCtx},
      DeepCtx.promoteResetFieldsDun Γ0 x key xIsDun j fs Γa = .ok Γb →
      ∀ y, Γb.ctx.isDun y = true →
        Γa.ctx.isDun y = true ∧ (Γa.ctx.isUniq y = true → Γb.ctx.isUniq y = true)
  | _, [], Γa, Γb, h => by
    simp only [DeepCtx.promoteResetFieldsDun, Except.ok.injEq] at h
    subst h; exact fun _ hy => ⟨hy, fun hu => hu⟩
  | j, none :: rest, Γa, Γb, h => promoteResetFieldsDun_ctxDunUniq (j := j + 1) h
  | j, some w :: rest, Γa, Γb, h => by
    simp only [DeepCtx.promoteResetFieldsDun] at h
    cases hwx : (w == x) with
    | true => simp [hwx, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hwx, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : (Γ0.ctx.projOf.get? w == some (x, key, j)) with
      | false => simp [hp, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hp, ↓reduceIte] at h
        cases hav : Γ0.ctx.avail w with
        | false => simp [hav, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | true =>
          simp only [hav, ↓reduceIte] at h
          intro y hy
          obtain ⟨hy', hu'⟩ := promoteResetFieldsDun_ctxDunUniq (j := j + 1) h y hy
          cases hiw : Γa.ctx.isImm w with
          | true =>
            simp only [hiw, ↓reduceIte] at hy' hu'
            exact ⟨hy', hu'⟩
          | false =>
            simp only [hiw, Bool.false_eq_true, ↓reduceIte] at hy' hu'
            cases hc : (xIsDun && Γa.ctx.tokens w == 0 && !Γa.ctx.isPbrw w) with
            | true =>
              simp only [hc, ↓reduceIte, Ctx.isDun, Ctx.dun_addUniqOwn] at hy' hu'
              obtain ⟨_, hyd⟩ := (Ctx.contains_erase_iff _ _ _).1 hy'
              refine ⟨hyd, fun hu => hu' ?_⟩
              rw [Ctx.isUniq_addUniqOwn]
              exact Bool.or_eq_true_iff.mpr (Or.inr hu)
            | false =>
              simp only [hc, Bool.false_eq_true, ↓reduceIte, Ctx.isDun, Ctx.dun_addOwn] at hy' hu'
              obtain ⟨hne, hyd⟩ := (Ctx.contains_erase_iff _ _ _).1 hy'
              exact ⟨hyd, fun hu => hu' ((Ctx.contains_erase_iff _ _ _).2 ⟨hne, hu⟩)⟩

/-- `promoteResetFieldsDun` agrees with `Ctx.promoteResetFields` on every `Ctx` field except
`uniq`, and records the exact provenance of every new `uniq` or `dun` entry. -/
theorem promoteResetFieldsDun_ctx :
    ∀ (Γ0 : DeepCtx) (x : Var) (key : Key.CtorKey) (xIsDun : Bool) (j : Nat)
      (fields : List (Option Var)) (Γc Γ₂ : DeepCtx) (c0 : Ctx),
      Γc.ctx = { c0 with uniq := Γc.ctx.uniq } →
      (∀ y, Γc.isDun y = true → Γc.ctx.isUniq y = true) →
      DeepCtx.promoteResetFieldsDun Γ0 x key xIsDun j fields Γc = .ok Γ₂ →
      ∃ c₂, Ctx.promoteResetFields Γ0.ctx x key false j fields c0 = .ok c₂ ∧
        Γ₂.ctx = { c₂ with uniq := Γ₂.ctx.uniq } ∧
        (∀ y, Γ₂.isDun y = true → Γ₂.ctx.isUniq y = true) ∧
        (∀ y, Γ₂.ctx.isUniq y = true →
          (c₂.isUniq y = true ∧ Γc.ctx.isUniq y = true) ∨
          (Γc.ctx.isUniq y = true ∧ (Γc.ctx.isImm y = false → Γ₂.ctx.tokens y = Γc.ctx.tokens y)) ∨
          (xIsDun = true ∧ Γ₂.ctx.isImm y = false ∧ Γ₂.ctx.tokens y = 1 ∧
            Γ₂.ctx.isPbrw y = false ∧
            ∃ idx, idx < fields.length ∧ fields[idx]? = some (some y) ∧
              Γ0.ctx.projOf.get? y = some (x, key, j + idx) ∧ Γ0.ctx.avail y = true)) ∧
        (∀ y, Γ₂.isDun y = true →
          (Γc.isDun y = true ∧ (Γc.ctx.isImm y = false → Γ₂.ctx.tokens y = Γc.ctx.tokens y)) ∨
          (xIsDun = true ∧ Γ₂.ctx.isImm y = false ∧ Γ₂.ctx.tokens y = 1 ∧
            Γ₂.ctx.isPbrw y = false ∧
            ∃ idx, idx < fields.length ∧ fields[idx]? = some (some y) ∧
              Γ0.ctx.projOf.get? y = some (x, key, j + idx) ∧ Γ0.ctx.avail y = true))
  | _, _, _, _, _, [], Γc, Γ₂, c0, hEq, hsub, h => by
    simp only [DeepCtx.promoteResetFieldsDun, Except.ok.injEq] at h
    subst h
    refine ⟨c0, rfl, hEq, hsub, fun y hy => Or.inr (Or.inl ⟨hy, fun _ => rfl⟩),
      fun y hy => Or.inl ⟨hy, fun _ => rfl⟩⟩
  | Γ0, x, key, xIsDun, j, none :: rest, Γc, Γ₂, c0, hEq, hsub, h => by
    simp only [DeepCtx.promoteResetFieldsDun] at h
    obtain ⟨c₂, hpr, hEq2, hsub2, hu2, hd2⟩ :=
      promoteResetFieldsDun_ctx Γ0 x key xIsDun (j + 1) rest Γc Γ₂ c0 hEq hsub h
    refine ⟨c₂, hpr, hEq2, hsub2, fun y hy => ?_, fun y hy => ?_⟩
    · rcases hu2 y hy with h1 | h2 | ⟨hx, hni, ht, hpb, idx, hlt, hget, hp, hav⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨hx, hni, ht, hpb, idx + 1, by simp; omega, by simpa using hget,
          by simpa [Nat.add_assoc, Nat.add_comm 1] using hp, hav⟩)
    · rcases hd2 y hy with h1 | ⟨hx, hni, ht, hpb, idx, hlt, hget, hp, hav⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hx, hni, ht, hpb, idx + 1, by simp; omega, by simpa using hget,
          by simpa [Nat.add_assoc, Nat.add_comm 1] using hp, hav⟩
  | Γ0, x, key, xIsDun, j, some v :: rest, Γc, Γ₂, c0, hEq, hsub, h => by
    simp only [DeepCtx.promoteResetFieldsDun] at h
    cases hvx : (v == x) with
    | true => simp [hvx, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hvx, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : (Γ0.ctx.projOf.get? v == some (x, key, j)) with
      | false => simp [hp, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hp, ↓reduceIte] at h
        cases hav : Γ0.ctx.avail v with
        | false => simp [hav, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | true =>
          simp only [hav, ↓reduceIte] at h
          have himmEq : Γc.ctx.isImm v = c0.isImm v := by rw [hEq]; rfl
          let Γ1 : DeepCtx :=
            if Γc.ctx.isImm v then Γc
            else if xIsDun && Γc.ctx.tokens v == 0 && !Γc.ctx.isPbrw v then
              { ctx := ({ Γc.ctx with brw := Γc.ctx.brw.erase v, dun := Γc.ctx.dun.erase v }.addUniqOwn v)
                dun := Γc.dun.insert v }
            else
              { ctx := ({ Γc.ctx with brw := Γc.ctx.brw.erase v, uniq := Γc.ctx.uniq.erase v, dun := Γc.ctx.dun.erase v }.addOwn v 1)
                dun := Γc.dun.erase v }
          let c1 : Ctx :=
            if c0.isImm v then c0
            else ({ c0 with brw := c0.brw.erase v, uniq := c0.uniq.erase v, dun := c0.dun.erase v }.addOwn v 1)
          have hEq1 : Γ1.ctx = { c1 with uniq := Γ1.ctx.uniq } := by
            cases hiv : Γc.ctx.isImm v with
            | true =>
              have hiv0 : c0.isImm v = true := himmEq.symm.trans hiv
              simp only [Γ1, c1, hiv, hiv0, ↓reduceIte]; exact hEq
            | false =>
              have hiv0 : c0.isImm v = false := himmEq.symm.trans hiv
              simp only [Γ1, c1, hiv, hiv0, Bool.false_eq_true, ↓reduceIte]
              cases (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) <;>
                (rw [hEq]; rfl)
          have hsub1 : ∀ y, Γ1.isDun y = true → Γ1.ctx.isUniq y = true := by
            intro y hy
            cases hiv : Γc.ctx.isImm v with
            | true => simp only [Γ1, hiv, ↓reduceIte] at hy ⊢; exact hsub y hy
            | false =>
              simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte] at hy ⊢
              cases hprom : (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) with
              | true =>
                simp only [hprom, ↓reduceIte, DeepCtx.isDun, Ctx.isUniq, Ctx.addUniqOwn,
                  Src.NatSet.insert, Src.NatMap.contains] at hy ⊢
                by_cases hyv : y = v
                · subst y; simp [Src.NatMap.get?_insert]
                · rw [Src.NatMap.get?_insert_ne _ _ hyv] at hy ⊢
                  exact hsub y hy
              | false =>
                simp only [hprom, Bool.false_eq_true, ↓reduceIte, DeepCtx.isDun, Ctx.isUniq,
                  Ctx.addOwn, Src.NatMap.contains] at hy ⊢
                obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
                rw [Src.NatMap.get?_erase, ite_eq_right hyne]
                exact hsub y hyd
          obtain ⟨c₂, hpr, hEq2, hsub2, hu2, hd2⟩ :=
            promoteResetFieldsDun_ctx Γ0 x key xIsDun (j + 1) rest Γ1 Γ₂ c1 hEq1 hsub1 h
          have hpr0 : Ctx.promoteResetFields Γ0.ctx x key false j (some v :: rest) c0 = .ok c₂ := by
            simp only [Ctx.promoteResetFields, hvx, Bool.false_eq_true, ↓reduceIte, hp, hav, Bool.false_and]
            exact hpr
          obtain ⟨himmC, hpbrwC, _, _, _, huMonoC, _, _, _⟩ := promoteResetFields_props hpr
          have himmRest : ∀ y, Γ₂.ctx.isImm y = Γ1.ctx.isImm y := fun y => by
            rw [hEq2, hEq1]; exact himmC y
          have hpbrwRest : ∀ y, Γ₂.ctx.isPbrw y = Γ1.ctx.isPbrw y := fun y => by
            rw [hEq2, hEq1]; exact hpbrwC y
          have himm1 : ∀ y, Γ1.ctx.isImm y = Γc.ctx.isImm y := fun y => by
            cases hiv : Γc.ctx.isImm v with
            | true => simp [Γ1, hiv]
            | false =>
              simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte]
              cases (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) <;> rfl
          have hpbrw1 : ∀ y, Γ1.ctx.isPbrw y = Γc.ctx.isPbrw y := fun y => by
            cases hiv : Γc.ctx.isImm v with
            | true => simp [Γ1, hiv]
            | false =>
              simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte]
              cases (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) <;> rfl
          refine ⟨c₂, hpr0, hEq2, hsub2, fun y hy => ?_, fun y hy => ?_⟩
          · rcases hu2 y hy with ⟨hc2, hu1⟩ | ⟨hu1, htokEq⟩ | ⟨hx, hni, ht, hpb, idx, hlt, hget, hp', hav'⟩
            · cases hiv : Γc.ctx.isImm v with
              | true =>
                simp only [Γ1, hiv, ↓reduceIte] at hu1
                exact Or.inl ⟨hc2, hu1⟩
              | false =>
                have hc1U : c1.isUniq y = true := huMonoC y hc2
                have hiv0 : c0.isImm v = false := himmEq.symm.trans hiv
                simp only [c1, hiv0, Bool.false_eq_true, ↓reduceIte, Ctx.isUniq, Ctx.addOwn] at hc1U
                have hyne : y ≠ v := (natSet_contains_erase.mp hc1U).1
                have huC : Γc.ctx.isUniq y = true := by
                  simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte] at hu1
                  cases hprom : (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) with
                  | true =>
                    simp only [hprom, ↓reduceIte, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                      Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] at hu1
                    exact hu1
                  | false =>
                    simp only [hprom, Bool.false_eq_true, ↓reduceIte, Ctx.isUniq, Ctx.addOwn] at hu1
                    exact (natSet_contains_erase.mp hu1).2
                exact Or.inl ⟨hc2, huC⟩
            · cases hiv : Γc.ctx.isImm v with
              | true =>
                simp only [Γ1, hiv, ↓reduceIte] at hu1 htokEq
                exact Or.inr (Or.inl ⟨hu1, htokEq⟩)
              | false =>
                simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte] at hu1 htokEq
                cases hprom : (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) with
                | true =>
                  simp only [hprom, ↓reduceIte] at hu1 htokEq
                  by_cases hyv : y = v
                  · subst y
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hprom
                    have htok2 : Γ₂.ctx.tokens v = 1 := by
                      have h1 := htokEq hiv
                      simp only [Ctx.tokens_eq, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert,
                        ↓reduceIte, Option.getD_some] at h1
                      have h0 : (Γc.ctx.own.get? v).getD 0 = 0 := by simpa [Ctx.tokens_eq] using hprom.1.2
                      simpa [Ctx.tokens_eq, h0] using h1
                    have hni2 : Γ₂.ctx.isImm v = false := (himmRest v).trans ((himm1 v).trans hiv)
                    have hpb2 : Γ₂.ctx.isPbrw v = false := (hpbrwRest v).trans ((hpbrw1 v).trans hprom.2)
                    exact Or.inr (Or.inr ⟨hprom.1.1, hni2, htok2, hpb2, 0, by simp, rfl,
                      by simpa using eq_of_beq hp, hav⟩)
                  · simp only [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains,
                      Src.NatMap.get?_insert_ne _ _ hyv] at hu1
                    refine Or.inr (Or.inl ⟨hu1, fun hni => ?_⟩)
                    have h1 := htokEq hni
                    exact h1.trans (by simp [Ctx.tokens_eq, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyv])
                | false =>
                  simp only [hprom, Bool.false_eq_true, ↓reduceIte, Ctx.isUniq, Ctx.addOwn] at hu1 htokEq
                  obtain ⟨hyne, huC⟩ := natSet_contains_erase.mp hu1
                  refine Or.inr (Or.inl ⟨huC, fun hni => ?_⟩)
                  have h1 := htokEq hni
                  exact h1.trans (by simp [Ctx.tokens_eq, Src.NatMap.get?_insert_ne _ _ hyne])
            · exact Or.inr (Or.inr ⟨hx, hni, ht, hpb, idx + 1, by simp; omega, by simpa using hget,
                by simpa [Nat.add_assoc, Nat.add_comm 1] using hp', hav'⟩)
          · rcases hd2 y hy with ⟨hd1, htokEq⟩ | ⟨hx, hni, ht, hpb, idx, hlt, hget, hp', hav'⟩
            · cases hiv : Γc.ctx.isImm v with
              | true =>
                simp only [Γ1, hiv, ↓reduceIte] at hd1 htokEq
                exact Or.inl ⟨hd1, htokEq⟩
              | false =>
                simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte] at hd1 htokEq
                cases hprom : (xIsDun && (Γc.ctx.tokens v == 0) && !Γc.ctx.isPbrw v) with
                | true =>
                  simp only [hprom, ↓reduceIte] at hd1 htokEq
                  by_cases hyv : y = v
                  · subst y
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hprom
                    have htok2 : Γ₂.ctx.tokens v = 1 := by
                      have h1 := htokEq hiv
                      simp only [Ctx.tokens_eq, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert,
                        ↓reduceIte, Option.getD_some] at h1
                      have h0 : (Γc.ctx.own.get? v).getD 0 = 0 := by simpa [Ctx.tokens_eq] using hprom.1.2
                      simpa [Ctx.tokens_eq, h0] using h1
                    have hni2 : Γ₂.ctx.isImm v = false := (himmRest v).trans ((himm1 v).trans hiv)
                    have hpb2 : Γ₂.ctx.isPbrw v = false := (hpbrwRest v).trans ((hpbrw1 v).trans hprom.2)
                    exact Or.inr ⟨hprom.1.1, hni2, htok2, hpb2, 0, by simp, rfl,
                      by simpa using eq_of_beq hp, hav⟩
                  · simp only [DeepCtx.isDun, Src.NatSet.insert, Src.NatMap.contains,
                      Src.NatMap.get?_insert_ne _ _ hyv] at hd1
                    refine Or.inl ⟨hd1, fun hni => ?_⟩
                    have h1 := htokEq hni
                    exact h1.trans (by simp [Ctx.tokens_eq, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyv])
                | false =>
                  simp only [hprom, Bool.false_eq_true, ↓reduceIte, DeepCtx.isDun] at hd1 htokEq
                  obtain ⟨hyne, hdC⟩ := natSet_contains_erase.mp hd1
                  refine Or.inl ⟨hdC, fun hni => ?_⟩
                  have h1 := htokEq hni
                  exact h1.trans (by simp [Ctx.tokens_eq, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyne])
            · exact Or.inr ⟨hx, hni, ht, hpb, idx + 1, by simp; omega, by simpa using hget,
                by simpa [Nat.add_assoc, Nat.add_comm 1] using hp', hav'⟩

private theorem reset_ctx_gen {Γ Γ' : DeepCtx} {ctors : List Lam.CtorInfo} {s : Nat} {x : Var}
    {ctor : Fir.CtorInfo} {fields : List (Option Var)} {uniq : Bool} {known : Lam.Known}
    (hsub : ∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true)
    (hsubC : ∀ y, Γ.ctx.isDun y = true → Γ.ctx.isUniq y = true)
    (h : Γ.reset ctors s x ctor fields uniq known = .ok Γ') :
    ∃ c' c₁ c₂ cls,
      Γ.ctx.reset ctors s x ctor fields uniq known false = .ok c' ∧
      Γ.ctx.take x = .ok c₁ ∧
      Ctx.promoteResetFields Γ.ctx x ctor.key false 0 fields c₁ = .ok c₂ ∧
      c' = { c₂.release with rset := c₂.rset.insert s (cls, uniq) } ∧
      Γ'.ctx = { c' with uniq := Γ'.ctx.uniq } ∧
      (∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true) ∧
      Γ.ctx.ctorOf.get? x = some ctor.key ∧
      fields.length = ctor.arity ∧
      Γ.ctx.isImm x = false ∧
      Ctx.validReuseCtor ctor = some cls ∧
      (known.natZero == some ctor.key || known.natSucc == some ctor.key) = false ∧
      (∀ y, Γ'.ctx.isUniq y = true →
        c'.isUniq y = true ∨
        (Γ.isDun x = true ∧ Γ'.ctx.isImm y = false ∧ Γ'.ctx.tokens y = 1 ∧
          Γ'.ctx.isPbrw y = false ∧
          ∃ idx, idx < fields.length ∧ fields[idx]? = some (some y) ∧
            Γ.ctx.projOf.get? y = some (x, ctor.key, idx) ∧ Γ.ctx.avail y = true)) ∧
      (∀ y, Γ'.isDun y = true →
        (Γ.isDun y = true ∧ y ≠ x ∧ (Γ.ctx.isImm y = false → Γ'.ctx.tokens y = Γ.ctx.tokens y)) ∨
        (Γ.isDun x = true ∧ Γ'.ctx.isImm y = false ∧ Γ'.ctx.tokens y = 1 ∧
          Γ'.ctx.isPbrw y = false ∧
          ∃ idx, idx < fields.length ∧ fields[idx]? = some (some y) ∧
            Γ.ctx.projOf.get? y = some (x, ctor.key, idx) ∧ Γ.ctx.avail y = true)) ∧
      (∀ y, Γ'.ctx.isDun y = true → Γ'.ctx.isUniq y = true) := by
  unfold DeepCtx.reset at h
  cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
  | false => simp [hct, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hct, ↓reduceIte] at h
    cases hnat : (known.natZero == some ctor.key || known.natSucc == some ctor.key) with
    | true => simp [hnat, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
      cases hvc : Ctx.validReuseCtor ctor with
      | none => simp [hvc, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      | some cls =>
        simp only [hvc] at h
        cases hs : Γ.ctx.rset.contains s with
        | true => simp [hs, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
          cases hco : (Γ.ctx.ctorOf.get? x == some ctor.key) with
          | false => simp [hco, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          | true =>
            simp only [hco, ↓reduceIte] at h
            cases hfl : (fields.length == ctor.arity) with
            | false => simp [hfl, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            | true =>
              simp only [hfl, ↓reduceIte] at h
              cases him : Γ.ctx.isImm x with
              | true => simp [him, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              | false =>
                simp only [him, Bool.false_eq_true, ↓reduceIte] at h
                cases huq : (uniq && !Γ.ctx.isUniq x) with
                | true => simp [huq, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  cases ht : Γ.take x with
                  | error _ => simp [ht, bind, Except.bind] at h
                  | ok Γ₁ =>
                    simp only [ht, bind, Except.bind] at h
                    cases hp : DeepCtx.promoteResetFieldsDun Γ x ctor.key (Γ.isDun x) 0 fields Γ₁ with
                    | error _ => simp [hp] at h
                    | ok Γ₂ =>
                      simp only [hp, pure, Except.pure, Except.ok.injEq] at h
                      subst h
                      obtain ⟨htc, _, hniT⟩ := DeepCtx.take_ctx ht
                      have hsub1 : ∀ y, Γ₁.isDun y = true → Γ₁.ctx.isUniq y = true := by
                        intro y hy
                        rw [DeepCtx.isDun, hniT him] at hy
                        obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
                        rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, _, _, hEq1⟩
                        · simp [him] at hi
                        · rw [hEq1]
                          simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
                          exact hsub y hyd
                      obtain ⟨c₂, hpr, hEq2, hsub2, hu2, hd2⟩ :=
                        promoteResetFieldsDun_ctx Γ x ctor.key (Γ.isDun x) 0 fields Γ₁ Γ₂ Γ₁.ctx rfl hsub1 hp
                      obtain ⟨_, _, _, _, _, _, huErase, _, _⟩ := promoteResetFields_props hpr
                      let c' : Ctx := { c₂.release with rset := c₂.rset.insert s (cls, uniq) }
                      have hresC : Γ.ctx.reset ctors s x ctor fields uniq known false = .ok c' := by
                        unfold Ctx.reset
                        simp only [hct, ↓reduceIte, hnat, Bool.false_eq_true, hvc, hs, hco, hfl,
                          him, huq, htc, hpr, bind, Except.bind, pure, Except.pure]
                        rfl
                      have hEq' : ({ Γ₂.release with ctx := { Γ₂.release.ctx with rset := Γ₂.ctx.rset.insert s (cls, uniq) } } : DeepCtx).ctx =
                          { c' with uniq := Γ₂.ctx.uniq } := by
                        cases hc2 : c₂
                        cases hG2 : Γ₂.ctx
                        simp only [hc2, hG2, Ctx.mk.injEq] at hEq2
                        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hEq2
                        simp only [DeepCtx.release, Ctx.release, c', hc2, hG2, h1, h2, h3, h4, h5, h6, h8, h9]
                      refine ⟨c', Γ₁.ctx, c₂, cls, hresC, htc, hpr, rfl, hEq', fun y hy => hsub2 y hy,
                        eq_of_beq hco, eq_of_beq hfl, rfl, rfl, rfl, fun y hy => ?_, fun y hy => ?_,
                        fun y hy => ?_⟩
                      · have hy2 : Γ₂.ctx.isUniq y = true := hy
                        rcases hu2 y hy2 with ⟨hc2, _⟩ | ⟨hu1, htokEq⟩ | ⟨hx, hni, ht', hpb', idx, hlt, hget, hp', hav'⟩
                        · exact Or.inl hc2
                        · cases hc2 : c₂.isUniq y with
                          | true => exact Or.inl hc2
                          | false =>
                            obtain ⟨hni1, hlt1⟩ := huErase y hu1 hc2
                            have hEqTok := htokEq hni1
                            have htok2 : Γ₂.ctx.tokens y = c₂.tokens y := by rw [hEq2]; rfl
                            omega
                        · exact Or.inr ⟨hx, hni, ht', hpb', idx, hlt, hget, by simpa using hp', hav'⟩
                      · rcases hd2 y hy with ⟨hd1, htokEq⟩ | ⟨hx, hni, ht', hpb', idx, hlt, hget, hp', hav'⟩
                        · rw [DeepCtx.isDun, hniT him] at hd1
                          obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hd1
                          refine Or.inl ⟨hyd0, hyne, fun hni => ?_⟩
                          have hni1 : Γ₁.ctx.isImm y = false := by
                            rw [(Ctx.take_weaker htc).isImm y]; exact hni
                          have h1 := htokEq hni1
                          have h2 : Γ₁.ctx.tokens y = Γ.ctx.tokens y := by
                            rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, _, _, hEq1⟩
                            · simp [him] at hi
                            · rw [hEq1]; simp [Ctx.tokens_eq, Src.NatMap.get?_insert_ne _ _ hyne]
                          exact h1.trans h2
                        · exact Or.inr ⟨hx, hni, ht', hpb', idx, hlt, hget, by simpa using hp', hav'⟩
                      · have hy2 : Γ₂.ctx.isDun y = true := hy
                        obtain ⟨hy1, hu12⟩ := promoteResetFieldsDun_ctxDunUniq hp y hy2
                        refine hu12 ?_
                        rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, _, _, hEq1⟩
                        · simp [him] at hi
                        · rw [hEq1] at hy1 ⊢
                          have hy1' := (Ctx.contains_erase_iff _ _ _).1 hy1
                          simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hy1'.1,
                            ↓reduceIte]
                          exact hsubC y hy1'.2

/-- **The `reset` step under `DeepCtx`**: handles both non-`dun` scrutinees and `dun` scrutinees
(promoting every live projected field of a `dun` scrutinee into both `uniq` and `dun` via
`DeepUniqVal.reset_field_after_drop`). -/
theorem deep_reset_step {F : Fir.Program} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {s : Nat} {x : Var} {ctor : Fir.CtorInfo} {fields : List (Option Var)} {uniq : Bool}
    (hreset : Γ.reset F.ctors s x ctor fields uniq F.known = .ok Γ')
    (hallow : uniq = true → strictCtor0 = true) :
    ∃ sv H' owned' slotVals',
      evalResetMask ρo H x ctor (fieldsMask fields) uniq = .ok (sv, H') ∧
      DeepOwnedState functions H' external live Γ' ρf ρo owned' lex Δ Jf Jo
        borrows uniqs duns retUniq retDun F.ctors F.known iso (slots.insert s sv) slotVals'
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨c', c₁, c₂, cls, hresC, htc, hpr, hc'Eq, hEqCtx, hsub', hco, hfl, hniX, hvc, hnotNat,
    huniqProv, hdunProv, hctxDunUniq⟩ := reset_ctx_gen st.dunSubUniq st.flat.dunSubUniq hreset
  obtain ⟨sv, H', owned', slotVals', hev, flat_c', hreach, _⟩ := reset_step st.flat hresC hallow
  obtain ⟨himmPr, _, hrsetPr, hpbrwPr, _, _, _, havPr, hepPr⟩ := promoteResetFields_props hpr
  have havX : Γ.ctx.avail x = true := by
    rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
    · simp [hniX] at hi
    · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
  have htokX : 0 < Γ.ctx.tokens x := by
    rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
    · simp [hniX] at hi
    · simp [Ctx.tokens_eq, hn]
  let keepDun : Var → Prop := fun y => y ≠ x ∧ Γ.isDun y = true
  have hclKeep := st.localIso_closed keepDun
  have ⟨hposArity, hnotfl⟩ := validReuseCtor_props hvc
  -- Invert `evalResetMask` to establish `IsoPreserved H H' (st.localIso keepDun)`, `IsoClosed H' iso`,
  -- and `∀ k, iso k → sv ≠ .loc k`!
  have hisoAll : IsoPreserved H H' (st.localIso keepDun) ∧ IsoClosed H' iso ∧ (∀ k, iso k → sv ≠ .loc k) := by
    have hev0 := hev
    unfold evalResetMask at hev0
    simp only [hnotfl, Bool.false_eq_true, ↓reduceIte] at hev0
    cases hvx : ρo.get? x with
    | none => simp [hvx] at hev0
    | some vx =>
      simp only [hvx] at hev0
      have hvxNot : ∀ k, st.localIso keepDun k → vx ≠ .loc k := by
        intro k hk hEq; subst hEq
        rcases hk with hp | ⟨s', cls', u', hrs', hsl'⟩ | ⟨y, vy, hky, hyd, hniY, hvy, hrk⟩
        · exact st.isoNoVar k hp x havX hvx
        · exact st.avail_avoid_slot hrs' hsl' x havX hvx
        · exact st.tok_avoid_dun hky.1 htokX hvx hyd hniY hvy k hrk rfl
      cases vx with
      | lit _ | ctor0 _ | erased =>
        cases hcond : (uniq || fieldsMask fields != 0) with
        | true => simp [hcond] at hev0
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hev0
          obtain ⟨rfl, rfl⟩ := hev0
          exact ⟨IsoPreserved.refl H _, st.isoClosed, fun _ _ h => by cases h⟩
      | loc l =>
        cases hcl : H.cell? l with
        | none => simp [hcl] at hev0
        | some cell =>
          cases cell with
          | dead => simp [hcl] at hev0
          | live rc m b =>
            have hnotL : ¬ st.localIso keepDun l := fun hl => hvxNot l hl rfl
            have hnotL0 : ¬ iso l := fun hl => hnotL (Or.inl hl)
            have hshared :
                (if uniq then Result.stuck
                 else
                   match incList H ((b.fields.zipIdx 0).filterMap fun (u, j) =>
                       if Nat.testBit (fieldsMask fields) j then some u else none) with
                   | some H₁ => Result.ofOption ((Rc.dropAll H₁ [.loc l]).map (.erased, ·))
                   | none => .stuck) = .ok (sv, H') →
                IsoPreserved H H' (st.localIso keepDun) ∧ IsoClosed H' iso ∧ (∀ k, iso k → sv ≠ .loc k) := by
              intro hes
              cases uniq with
              | true => simp at hes
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hes
                cases hil : incList H ((b.fields.zipIdx 0).filterMap fun (u, j) =>
                    if Nat.testBit (fieldsMask fields) j then some u else none) with
                | none => simp [hil] at hes
                | some H_i =>
                  simp only [hil, Result.ofOption] at hes
                  cases hdr : Rc.dropAll H_i [.loc l] with
                  | none => simp [hdr] at hes
                  | some H_d =>
                    simp only [hdr, Option.map_some, Result.ok.injEq, Prod.mk.injEq] at hes
                    obtain ⟨rfl, rfl⟩ := hes
                    obtain ⟨hp1, hcl1⟩ := IsoPreserved.incList hclKeep
                      (fun u hu k hk => hclKeep.field_avoid hnotL hcl (zipIdx_filterMap_mem_fst _ hu) k hk) hil
                    obtain ⟨hp2, _⟩ := IsoPreserved.dropAll H_i [.loc l] hcl1
                      (fun u hu k hk hEq => by simp only [List.mem_singleton] at hu; subst hu; cases hEq; exact hnotL hk) hdr
                    obtain ⟨_, hcl10⟩ := IsoPreserved.incList st.isoClosed
                      (fun u hu k hk => st.isoClosed.field_avoid hnotL0 hcl (zipIdx_filterMap_mem_fst _ hu) k hk) hil
                    obtain ⟨_, hcl20⟩ := IsoPreserved.dropAll H_i [.loc l] hcl10
                      (fun u hu k hk hEq => by simp only [List.mem_singleton] at hu; subst hu; cases hEq; exact hnotL0 hk) hdr
                    exact ⟨hp1.trans hp2, hcl20, fun _ _ h => by cases h⟩
            cases rc with
            | zero => simp only [hcl] at hev0; exact hshared hev0
            | succ rc' =>
              cases rc' with
              | succ _ => simp only [hcl] at hev0; exact hshared hev0
              | zero =>
                cases m with
                | static => simp only [hcl] at hev0; exact hshared hev0
                | dyn =>
                  simp only [hcl] at hev0
                  cases hru : Rc.reuseCell H l (resetShell ctor) with
                  | none => simp [hru] at hev0
                  | some p =>
                    obtain ⟨sv1, H₁⟩ := p
                    simp only [hru] at hev0
                    let deadF := (b.fields.zipIdx 0).filterMap fun (u, j) =>
                      if !Nat.testBit (fieldsMask fields) j then some u else none
                    have hev0' : Result.ofOption ((Rc.dropAll H₁ deadF).map (sv1, ·)) = .ok (sv, H') := hev0
                    cases hdr : Rc.dropAll H₁ deadF with
                    | none => simp [hdr, Result.ofOption] at hev0'
                    | some H₂ =>
                      simp only [hdr, Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hev0'
                      obtain ⟨rfl, rfl⟩ := hev0'
                      obtain ⟨rfl, rfl⟩ := reuseCell_of_some hcl hru
                      obtain ⟨hp1, hcl1⟩ := IsoPreserved.reuseCell hclKeep hnotL
                        (fun k _ => refsIn_replicate_erased ctor.arity k) hru
                      obtain ⟨hp2, _⟩ := IsoPreserved.dropAll (reusedHeap H l (resetShell ctor)) deadF hcl1
                        (fun u hu k hk => hclKeep.field_avoid hnotL hcl
                          (zipIdx_filterMap_mem_fst (fun j => !Nat.testBit (fieldsMask fields) j) hu) k hk) hdr
                      obtain ⟨_, hcl10⟩ := IsoPreserved.reuseCell st.isoClosed hnotL0
                        (fun k _ => refsIn_replicate_erased ctor.arity k) hru
                      obtain ⟨_, hcl20⟩ := IsoPreserved.dropAll (reusedHeap H l (resetShell ctor)) deadF hcl10
                        (fun u hu k hk => st.isoClosed.field_avoid hnotL0 hcl
                          (zipIdx_filterMap_mem_fst (fun j => !Nat.testBit (fieldsMask fields) j) hu) k hk) hdr
                      refine ⟨hp1.trans hp2, hcl20, fun k hk hEq => ?_⟩
                      have hlt := st.isoClosed.1 k hk; cases hEq; omega
  have hiso : IsoPreserved H H' iso := hisoAll.1.mono (fun _ h => Or.inl h)
  -- When `Γ.isDun x = true`, prove `DeepUniqVal` on every live projected field in `H'` via
  -- `DeepUniqVal.reset_field_after_drop`!
  have hpromDeep : Γ.isDun x = true →
      ∀ y idx, idx < fields.length → fields[idx]? = some (some y) →
        Γ.ctx.projOf.get? y = some (x, ctor.key, idx) → Γ.ctx.avail y = true →
        ∃ u, ρo.get? y = some u ∧
          DeepUniqVal F.ctors H' external (owned' ++ slotVals') u strictCtor0 := by
    intro hxDun y idx hidx hgetF hprojY havY
    obtain ⟨vx, hvx, hdX⟩ := st.dunOk x hxDun
    obtain ⟨vx', bfields, hvx', hacX⟩ := st.flat.ctorOfOk x ctor.key havX hco
    have : vx' = vx := Option.some.inj (hvx'.symm.trans hvx); subst vx'
    obtain ⟨vx'', bfields', u, hvx'', hacX', hgetU, huy⟩ := st.flat.projOfOk y x ctor.key idx havX havY hprojY
    have : vx'' = vx := Option.some.inj (hvx''.symm.trans hvx); subst vx''
    have : bfields' = bfields := (Prod.mk.inj (Option.some.inj (hacX'.symm.trans hacX))).2; subst bfields'
    cases vx with
    | erased => simp [RVal.asCtor] at hacX
    | lit lit =>
      cases lit with
      | str _ => simp [RVal.asCtor] at hacX
      | nat n =>
        cases n with
        | zero =>
          cases hnz : F.known.natZero with
          | none => simp [RVal.asCtor, hnz] at hacX
          | some k0 =>
            simp only [RVal.asCtor, hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hacX
            have : k0 = ctor.key := hacX.1; subst this; simp [hnz] at hnotNat
        | succ _ =>
          cases hns : F.known.natSucc with
          | none => simp [RVal.asCtor, hns] at hacX
          | some k1 =>
            simp only [RVal.asCtor, hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hacX
            have : k1 = ctor.key := hacX.1; subst this; simp [hns] at hnotNat
    | ctor0 c0 =>
      simp only [RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hacX
      have hbfNil : bfields = [] := hacX.2.symm
      rw [hbfNil] at hgetU; simp at hgetU
    | loc l =>
      obtain ⟨b, hcl, _, _, _⟩ := hdX.1
      have hbfEq : b.fields = bfields := by
        obtain ⟨_, _, b', hcl', ⟨n, _, hpeel⟩ | ⟨_, _, hbf⟩⟩ := Proof.asCtor_loc_inv hacX
        · cases n with
          | zero =>
            cases hnz : F.known.natZero with
            | none => simp [RVal.asCtor, hnz] at hpeel
            | some k0 =>
              simp only [RVal.asCtor, hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpeel
              have : k0 = ctor.key := hpeel.1; subst this; simp [hnz] at hnotNat
          | succ _ =>
            cases hns : F.known.natSucc with
            | none => simp [RVal.asCtor, hns] at hpeel
            | some k1 =>
              simp only [RVal.asCtor, hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpeel
              have : k1 = ctor.key := hpeel.1; subst this; simp [hns] at hnotNat
        · rw [hcl] at hcl'
          obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcl')
          exact hbf
      subst hbfEq
      let liveFields := (b.fields.zipIdx 0).filterMap fun (u', j) =>
        if Nat.testBit (fieldsMask fields) j then some u' else none
      let deadFields := (b.fields.zipIdx 0).filterMap fun (u', j) =>
        if !Nat.testBit (fieldsMask fields) j then some u' else none
      have hreuse0 : Rc.reuseCell H l (resetShell ctor) = some (.loc H.size, reusedHeap H l (resetShell ctor)) := by
        have hsz : (setCell H l .dead).cells.size = H.cells.size := setCell_size H l .dead
        simp [Rc.reuseCell, hcl, reusedHeap, Heap.alloc, Heap.size, hsz]
      have hdropEq : sv = .loc H.size ∧ Rc.dropAll (reusedHeap H l (resetShell ctor)) deadFields = some H' := by
        have hev1 : Result.ofOption ((Rc.dropAll (reusedHeap H l (resetShell ctor)) deadFields).map (.loc H.size, ·)) = .ok (sv, H') := by
          have hev2 := hev
          unfold evalResetMask at hev2
          simp only [hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl, hreuse0] at hev2
          exact hev2
        cases hd : Rc.dropAll (reusedHeap H l (resetShell ctor)) deadFields with
        | none => rw [hd] at hev1; cases hev1
        | some H2 =>
          rw [hd] at hev1
          simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hev1
          exact ⟨hev1.1.symm, congrArg some hev1.2⟩
      obtain ⟨_, hdropH'⟩ := hdropEq
      obtain ⟨vx1, _, owned₁, hvx1, _, _, _, hs1, _⟩ := take_sem st.takeInv htc
      have : vx1 = .loc l := Option.some.inj (hvx1.symm.trans hvx); subst vx1
      have hsame0 : SameRefs (owned ++ slotVals) (.loc l :: (owned₁ ++ slotVals)) := by
        intro k; rw [refsIn_append, hs1 k]; simp [refsIn, refsIn_append]; omega
      have hb0 : Balance H external (.loc l :: (owned₁ ++ slotVals)) :=
        hsame0.balance st.flat.counts
      have hdX0 : DeepUniqVal F.ctors H external (.loc l :: (owned₁ ++ slotVals)) (.loc l) strictCtor0 :=
        ⟨hdX.1.sameRefs hsame0, hdX.2⟩
      obtain ⟨H₂, _, hdrop2, hb2, hdeepLive⟩ :=
        DeepUniqVal.reset_field_after_drop (liveFields := liveFields) (deadFields := deadFields)
          hb0 hdX0 hcl hreuse0
          (fun k => by rw [refsIn_append]; exact (refsIn_zipIdx_partition (fieldsMask fields) b.fields 0 k).symm)
          (fun u' hu' => zipIdx_filterMap_mem_fst (fun j => Nat.testBit (fieldsMask fields) j) hu')
          (fun u' hu' => zipIdx_filterMap_mem_fst (fun j => !Nat.testBit (fieldsMask fields) j) hu')
      have hH2Eq : H₂ = H' := Option.some.inj (hdrop2.symm.trans hdropH')
      subst H₂
      have huLive : u ∈ liveFields := by
        have hbit : Nat.testBit (fieldsMask fields) idx = true := by
          rw [fieldsMask_testBit, hgetF]
        have hmemZ : (u, idx) ∈ b.fields.zipIdx 0 := by
          have : ∀ (xs : List RVal) (off i : Nat) (v : RVal),
              xs[i]? = some v → (v, off + i) ∈ xs.zipIdx off := by
            intro xs
            induction xs with
            | nil => intro _ _ _ h; simp at h
            | cons a as ih =>
              intro off i v h
              cases i with
              | zero => simp at h; subst h; simp [List.zipIdx_cons]
              | succ i' =>
                simp only [List.getElem?_cons_succ] at h
                simp only [List.zipIdx_cons, List.mem_cons]
                exact Or.inr (by simpa [Nat.add_assoc, Nat.add_comm 1] using ih (off + 1) i' v h)
          simpa using this b.fields 0 idx u hgetU
        exact List.mem_filterMap.mpr ⟨(u, idx), hmemZ, by simp [hbit]⟩
      have hdu := hdeepLive u huLive
      have hsameAfter : SameRefs (.loc H.size :: liveFields ++ (owned₁ ++ slotVals)) (owned' ++ slotVals') := by
        intro k
        have hb1 := flat_c'.counts k
        have hb2k := hb2 k
        omega
      refine ⟨u, huy, ⟨hdu.1.sameRefs hsameAfter, hdu.2⟩⟩
  -- Build `flat'` from `flat_c'` by updating ONLY `uniqOk` (all other fields are identical via `hEqCtx`!)
  have flat' : OwnedState functions H' external live Γ'.ctx ρf ρo owned' [] .leaf [] []
      borrows uniqs retUniq F.ctors F.known (fun _ => False) (slots.insert s sv) slotVals' jUniqs strictCtor0 := by
    have huniq' : ∀ y, Γ'.ctx.isUniq y = true →
        (Γ'.ctx.isImm y = false → Γ'.ctx.tokens y = 1 ∧ Γ'.ctx.isPbrw y = false) ∧
        ∃ v, ρo.get? y = some v ∧ UniqVal F.ctors H' external (owned' ++ slotVals') v strictCtor0 := by
      intro y hy
      rcases huniqProv y hy with hc' | ⟨hxDun, hniY, htok1, hpbF, idx, hidx, hgetF, hprojY, havY⟩
      · obtain ⟨hmeta, v, hv, hvu⟩ := flat_c'.uniqOk y hc'
        exact ⟨by rw [hEqCtx]; exact hmeta, v, hv, hvu⟩
      · obtain ⟨u, hu, hdu⟩ := hpromDeep hxDun y idx hidx hgetF hprojY havY
        exact ⟨fun _ => ⟨htok1, hpbF⟩, u, hu, hdu.1⟩
    obtain ⟨toks', htok', hroots'⟩ := flat_c'.roots
    obtain ⟨skeys', hsk', hsroots'⟩ := flat_c'.slotRoots
    exact
      { den := by rw [hEqCtx]; exact flat_c'.den
        roots := ⟨toks', htok'.same (by rw [hEqCtx]) (by rw [hEqCtx]), hroots'⟩
        slotRoots := ⟨skeys', hsk'.same (by rw [hEqCtx]), hsroots'⟩
        counts := flat_c'.counts
        known := by rw [hEqCtx]; exact flat_c'.known
        distinct := flat_c'.distinct
        immOk := by rw [hEqCtx]; exact flat_c'.immOk
        borrowed := by rw [hEqCtx]; exact flat_c'.borrowed
        pbrwOk := by rw [hEqCtx]; exact flat_c'.pbrwOk
        epochs := by rw [hEqCtx]; exact flat_c'.epochs
        ctorOfKnown := by rw [hEqCtx]; exact flat_c'.ctorOfKnown
        projOfKnown := by rw [hEqCtx]; exact flat_c'.projOfKnown
        ctorOfOk := by rw [hEqCtx]; exact flat_c'.ctorOfOk
        projOfOk := by rw [hEqCtx]; exact flat_c'.projOfOk
        uniqOk := huniq'
        rsetOk := by rw [hEqCtx]; exact flat_c'.rsetOk
        privClosed := flat_c'.privClosed
        privNoVar := by rw [hEqCtx]; exact flat_c'.privNoVar
        privNoSlot := by rw [hEqCtx]; exact flat_c'.privNoSlot
        stack := .nil _ _ _ _
        scope := .nil _
        dunSubUniq := hctxDunUniq
        dunOk := by rw [hEqCtx]; exact flat_c'.dunOk }
  have hdun' : ∀ y, Γ'.isDun y = true →
      ∃ v, ρo.get? y = some v ∧ DeepUniqVal F.ctors H' external (owned' ++ slotVals') v strictCtor0 := by
    apply st.transportDun keepDun flat' hisoAll.1 hsub'
    intro y hyd hnim
    rcases hdunProv y hyd with ⟨hyd0, hyne, _⟩ | ⟨hxDun, _, _, _, idx, hidx, hgetF, hprojY, havY⟩
    · have hnim0 : Γ.ctx.isImm y = false := by
        rw [hEqCtx, hc'Eq] at hnim
        have h1 : c₂.isImm y = false := hnim
        exact ((Ctx.take_weaker htc).isImm y).symm.trans ((himmPr y).symm.trans h1)
      exact Or.inl ⟨⟨hyne, hyd0⟩, hyd0, hnim0, rfl⟩
    · exact Or.inr (hpromDeep hxDun y idx hidx hgetF hprojY havY)
  have he1 : ∀ z e, c₁.brw.get? z = some e → e ≤ c₁.epoch := by
    intro z e hz
    rcases Ctx.take_ok htc with ⟨_, hEq1⟩ | ⟨_, _, _, hEq1⟩ <;>
      (rw [hEq1] at hz ⊢; exact st.flat.epochs z e hz)
  have havC' : ∀ y, c'.avail y = true → Γ.ctx.avail y = true := fun y hy =>
    havPr (fun z hz => (Ctx.take_weaker htc).avail hz) y
      (release_avail_of_epochs' (hepPr he1) (by rw [hc'Eq] at hy; exact hy))
  have hpbrwC' : c'.pbrw = Γ.ctx.pbrw := by
    rw [hc'Eq]; exact hpbrwPr.trans (Ctx.take_weaker htc).pbrw
  refine ⟨sv, H', owned', slotVals', hev,
    ⟨flat', hisoAll.2.1,
     fun k hk y hy => st.isoNoVar k hk y (havC' y (by rw [hEqCtx] at hy; exact hy)),
     fun k hk s' hs' => by
       by_cases hss : s' = s
       · subst s'; rw [Src.NatMap.get?_insert_self]
         exact fun h => hisoAll.2.2 k hk (Option.some.inj h)
       · rw [Src.NatMap.get?_insert_ne _ _ hss]
         apply st.isoNoSlot k hk s'
         rw [hEqCtx, hc'Eq] at hs'
         simp only [Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hss, hrsetPr,
           (Ctx.take_weaker htc).rset] at hs'
         exact hs',
     hsub', hdun',
     by rw [hEqCtx]; simp only [hpbrwC']; exact st.stack,
     st.scope⟩,
    hreach, hiso⟩

end IxCC.Own.Plain
