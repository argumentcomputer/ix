import IxCC.Cfg.Rc.Proof.Array.Activation

/-! # The owned side of a call (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_call_owned`: the owned-state half of `x := f args; k`, at any heap mode. Before the call,
the operands' values, their logical values, the callee's ownership contract on them (balance of
the owned operands, reachability of the borrowed ones, uniqueness of the unique ones) and a
private set the callee's run must keep; after the callee returns a value `v'` meeting the
contract of its result, the owned state of `k` with `x` bound to `v'`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

private theorem own_evalArgs_mem_arg {ρo : Own.Env} :
    ∀ {args : List Fir.Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → (∃ a, a ∈ args ∧ Own.evalArg ρo a = some v)
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := own_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem own_evalArgs_mem_split {ρo : Own.Env} :
    ∀ (bs : List Bool) (args : List Fir.Arg) (vs : List RVal),
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ Own.Plain.selectOwnedVals bs vs ∨
        ∃ a, a ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) ∧
          Own.evalArg ρo a = some v
  | _, [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | [], a :: as, _, hev, v, hm => by
    left; rw [Own.Plain.selectOwnedVals_nil_left]; exact hm
  | b :: bs, a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases b with
        | false =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl List.mem_cons_self
          · rcases own_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases own_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem own_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Own.Plain.Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact own_checkCallBorrowed_zip h x hm
  | true :: bs, a :: as, h, x, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm
    cases a with
    | var y =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable y with
      | false => simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact own_checkCallBorrowed_zip h x hm'
    | lit _ | erased =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact own_checkCallBorrowed_zip h x hm'

private theorem clearBorrowedUniq_rset (Γc : Ctx) (bs' : List Bool) (as' : List Fir.Arg) :
    (Γc.clearBorrowedUniq bs' as').rset = Γc.rset := by
  induction bs' generalizing Γc as' with
  | nil => cases as' <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
  | cons b bs'' ih =>
    cases as' with
    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
    | cons a as'' =>
      cases b with
      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih _ _
      | true =>
        cases a with
        | var _ => simp only [Own.Plain.Ctx.clearBorrowedUniq]; split <;> exact ih _ _
        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih _ _

section
variable {nc : Bool} {functions : Own.Plain.Signatures} {H : Own.Heap nc} {external : Nat → Nat}
  {live : List Fir.Var} {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {roots : List RVal}
  {lex : Own.Plain.Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
  {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
  {rslots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : Own.Plain.JUniq}
  {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
  {uniqVars : Src.NatSet}

/-- **The owned side of `x := f args; k`** (the owned half of `arr_call_result`). Before the call:
the operands' values `fields` and logical values `logical`, the callee's contract on them over
the roots `owned₁ ++ slotVals` the caller keeps, and a private set `priv'` (closed, containing
`priv`, avoided by the operands). After the call: for a result `v'` of logical value `value` on
a heap `heap'` reached by a run that keeps the held roots' reachability and `priv'`, and meets the
callee's result contract, an owned state for `k` with `x` bound, with its checks. -/
theorem cells_call_owned {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (owned : Own.Plain.OwnedState functions H external live Γ ρf ρo roots lex Δ Jf Jo borrows
      uniqs retUniq ctors K priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (typed : checkCode Δ Γ (.bind x (.call f args) k) borrows uniqs retUniq ctors K jUniqs
      strictCtor0 true duns retDun jDuns = .ok ())
    (fresh : x ∉ live)
    (uok : ArrayUniq.UOk Γ uniqVars) (projNotIn : ProjNotIn Γ uniqVars)
    (slotsNonArr : SlotsNonArr H Γ rslots) :
    ∃ (fields : List RVal) (logical : List Fir.Val) (owned₁ : List RVal) (priv' : Nat → Prop),
      Own.evalArgs ρo args = some fields ∧ Fir.evalArgs ρf args = some logical ∧
      Sem.Forall2 (Own.Proof.Den H) fields logical ∧
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) ∧
      Own.Plain.SameRefs (roots ++ slotVals)
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ (owned₁ ++ slotVals)) ∧
      Balance H (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) ∧
      (∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) fields →
        Own.Plain.ReachableFrom H (holdRoots external (owned₁ ++ slotVals)) v) ∧
      (∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1
          fields →
        Own.Plain.UniqVal ctors H (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v strictCtor0) ∧
      (∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
          (Own.Plain.zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) fields →
        Own.Plain.DunVal ctors H (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v strictCtor0) ∧
      Own.Plain.IsoClosed H priv' ∧ (∀ l, priv l → priv' l) ∧
      (∀ l, priv' l → ∀ v, v ∈ fields → v ≠ .loc l) ∧
      ∀ {heap' : Own.Heap nc} {v' : RVal} {value : Fir.Val},
        Own.Plain.ReachablePreserved H heap' (holdRoots external (owned₁ ++ slotVals)) →
        Own.Plain.PrivPreserved H heap' priv' →
        Own.Proof.Den heap' v' value →
        Balance heap' (holdRoots external (owned₁ ++ slotVals)) [v'] →
        ((uniqs.getD f ([], false)).2 = true → Own.Plain.UniqVal ctors heap'
          (holdRoots external (owned₁ ++ slotVals)) [v'] v' strictCtor0) →
        ((duns.getD f ([], false)).2 = true → Own.Plain.DeepUniqVal ctors heap'
          (holdRoots external (owned₁ ++ slotVals)) [v'] v' strictCtor0) →
        (∀ l, priv' l → v' ≠ .loc l) →
        LiveBack H heap' →
        ∃ Γ' : Ctx,
          Own.Plain.OwnedState functions heap' external (live ++ [x]) Γ' (ρf.insert x value)
            (ρo.insert x v') (v' :: owned₁) lex Δ Jf Jo borrows uniqs retUniq ctors K priv rslots
            slotVals jUniqs strictCtor0 duns retDun jDuns ∧
          checkCode Δ Γ' k borrows uniqs retUniq ctors K jUniqs strictCtor0 true duns retDun
            jDuns = .ok () ∧
          ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs ctors) ∧
          ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs ctors) ∧
          SlotsNonArr heap' Γ' rslots ∧
          (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true) := by
  have hdA : Γ.dunArgs (duns.getD f ([], false)).1 (borrows.getD f []) args = true :=
    Own.Plain.checkCode_bind_dunArgs typed
  obtain ⟨Γ', hbind0, typed⟩ := Own.Plain.checkCode_bindStep_of_none typed rfl
  have hbind : Own.Plain.bindCtx Γ x (.call f args) borrows uniqs ctors duns = .ok Γ' := hbind0
  simp only [Own.Plain.bindCtx] at hbind
  obtain ⟨Γ₁, taken, hrest⟩ := Own.Plain.except_bind_ok hbind
  obtain ⟨_, hcb, hΓ⟩ := Own.Plain.except_bind_ok hrest
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  have hbindOrig : Own.Plain.bindStep Γ x (.call f args) borrows uniqs ctors =
      .ok (if (uniqs.getD f ([], false)).2 then
            (Γ₁.clearBorrowedUniq (borrows.getD f []) args).release.addUniqOwn x
          else (Γ₁.clearBorrowedUniq (borrows.getD f []) args).release.addOwn x 1) := by
    show Own.Plain.bindCtx Γ x (.call f args) borrows uniqs ctors = _
    (simp only [Own.Plain.bindCtx, taken, hcb, bind, Except.bind, pure, Except.pure]) <;> rfl
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, weaker, hbrw, huniq,
    havArgs⟩ := Own.Plain.takeOwnedUniqueArgs_call_sem owned taken hcb
  have hle₁ : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
    have := refs l; rw [refsIn_append] at this; omega
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals bs
      (Own.Plain.zipAnd us (duns.getD f ([], false)).1) fields →
      Own.Plain.DunVal ctors H (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields) v strictCtor0 := by
    intro v hv
    obtain ⟨hvU, hvD⟩ := Own.Plain.selectUniqueVals_zipAnd _ _ _ fields v hv
    obtain ⟨a, ha, hev⟩ := Own.Plain.Ctx.dunArgs_vals hdA ownArgs v hvD
    exact (owned.argDun_val ha hev).hold owned.counts hle₁ (huniq v hvU)
  have hwkClr := Own.Plain.Ctx.clearBorrowedUniq_weaker Γ₁ bs args
  have hownClr := Own.Plain.Ctx.clearBorrowedUniq_own Γ₁ bs args
  obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
  have hrootsClr : ∃ toks, Own.Plain.Ctx.Tokens (Γ₁.clearBorrowedUniq bs args) toks ∧
      Own.Plain.EnvRoots ρo toks owned₁ :=
    ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
  have pre₁ := owned.pre.weaker (hwkClr.trans weaker) hrootsClr hle₁
  have pre₂ := pre₁.release
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals)
      (Own.Plain.selectOwnedVals bs fields ++ (owned₁ ++ slotVals)) := by
    intro l
    have h1 := refs l
    simp only [refsIn_append] at h1 ⊢; dsimp only [bs]; omega
  have balance : Balance H (holdRoots external (owned₁ ++ slotVals))
      (Own.Plain.selectOwnedVals bs fields) :=
    balance_hold.mp (refsAll.balance owned.counts)
  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩ | ⟨z, vz, _, hzd, hzi, hvz, hrz⟩
    · obtain ⟨a, hma, ha⟩ := own_evalArgs_mem_arg ownArgs (.loc l) hv
      cases a with
      | lit _ | erased => simp [Own.evalArg] at ha
      | var y => exact owned.privNoVar l hp y (havArgs y hma) ha
    · rcases own_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨skeys, hsk, hsroots⟩ := owned.slotRoots
        have hrs0 : Γ.rset.get? s = some (cls, u) := by
          rw [← (hwkClr.trans weaker).rset]; exact hrs
        obtain ⟨sv, hsv, hcase⟩ := owned.rsetOk s cls u hrs0
        have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
        rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
        · cases hc0
        · cases hEq'
          have hmS : RVal.loc l ∈ slotVals :=
            hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
          have hp1 := Own.Rc.refsIn_pos hmS
          have hp2 := Own.Rc.refsIn_pos hownV
          rw [refsIn_append, refs l, refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hbrwY := own_checkCallBorrowed_zip hcb y hma
          obtain ⟨skeys, hsk, hsroots⟩ := owned.slotRoots
          have hrs0 : Γ.rset.get? s = some (cls, u) := by
            rw [← (hwkClr.trans weaker).rset]; exact hrs
          obtain ⟨sv, hsv, hcase⟩ := owned.rsetOk s cls u hrs0
          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
          rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
          · cases hc0
          · cases hEq'
            have hmS : RVal.loc l ∈ slotVals :=
              hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
            have hpS := Own.Rc.refsIn_pos hmS
            simp only [Own.Plain.Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
            rcases hbrwY with (hi | hpb) | htk
            · obtain ⟨u', hu', himm⟩ := owned.immOk y (by rw [← weaker.isImm y]; exact hi)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact himm l rfl
            · obtain ⟨u', hu', hreach⟩ := owned.pbrwOk y (by rw [← weaker.isPbrw y]; exact hpb)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
            · have hpO := Own.Rc.refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
              rw [refsIn_append, refs l, refsIn_append] at hrefsL; omega
    · rcases own_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
        have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
        obtain ⟨_, _, _, _, hrefsL⟩ := hvu
        have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
          obtain ⟨_, v0, hv0, hvu0⟩ := owned.uniqOk z ((hwkClr.trans weaker).isUniq z huz)
          have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
          obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
        have hp1 := Own.Rc.refsIn_pos hownV
        rw [refsIn_append, refs l, refsIn_append] at hrefs0
        rw [refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hneYZ : y ≠ z := fun hEq => by
            subst hEq
            exact Own.Plain.Ctx.clearBorrowedUniq_avoids Γ₁ bs args huz hiz (.var y) hma rfl
          have hbrwY := own_checkCallBorrowed_zip hcb y hma
          obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
          have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
          obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
          simp only [Own.Plain.Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
          rcases hbrwY with (hi | hpb) | htk
          · obtain ⟨u', hu', himm⟩ := owned.immOk y (by rw [← weaker.isImm y]; exact hi)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact himm l rfl
          · obtain ⟨u', hu', hreach⟩ := owned.pbrwOk y (by rw [← weaker.isPbrw y]; exact hpb)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
          · have hyMem : y ∈ toks₁ := htok₁.mem htk
            have hzTok : Γ₁.tokens z = 1 := by
              have h1 := (hmeta hiz).1
              change (Γ₁.clearBorrowedUniq bs args).tokens z = 1 at h1
              rw [Own.Plain.Ctx.tokens_eq, hownClr.1] at h1; exact h1
            have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
            have h2 := Own.Plain.envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
            rw [refsIn_append] at hrefsL; omega
    · have hzd₁ : (Γ₁.clearBorrowedUniq bs args).isDun z = true := hzd
      have hzi₁ : (Γ₁.clearBorrowedUniq bs args).isImm z = false := hzi
      rcases own_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · exact owned.callArg_avoid_dun (hwkClr.trans weaker)
          (htok₁.same hownClr.1 hownClr.2) hroots₁
          (fun k => by have := refs k; rw [refsIn_append] at this; exact this)
          hzd₁ hzi₁ hvz hrz hownV
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hiy := Own.Plain.Ctx.clearBorrowedUniq_dun_imm Γ₁ bs args hzd₁ hzi₁ y hma
          obtain ⟨u', hu', himm⟩ := owned.immOk y (by rw [← weaker.isImm y]; exact hiy)
          have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
          exact himm l rfl
  refine ⟨fields, logical, owned₁, pre₂.localPriv, ownArgs, sourceArgs, den, havArgs, refsAll,
    balance, hbrw, huniq, hdunCall, pre₂.localPriv_closed, fun _ h => Or.inl h, hprivArgs, ?_⟩
  intro heap' v' value reachCallee privCallee rden rbalance runiq rdun rnoPriv rliveBack
  have pre₃ := pre₂.call (Own.Plain.release_borrowed pre₁.epochs) reachCallee privCallee
  have hbalAfter : Balance heap' external ((v' :: owned₁) ++ slotVals) := by
    have hr' := Own.Plain.balance_resume rbalance
    refine Own.Plain.SameRefs.balance ?_ hr'
    intro l; simp only [List.cons_append, refsIn_append, refsIn]; omega
  have hrelAvail : ∀ z, ((Γ₁.clearBorrowedUniq bs args).release).avail z = true →
      Γ.avail z = true := fun z hz => by
    apply (hwkClr.trans weaker).avail
    simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.release, Own.Plain.Ctx.tokens_eq,
      Own.Plain.Ctx.borrowed_eq, Bool.or_eq_true] at hz ⊢
    rcases hz with ((h1 | h2) | h3) | h4
    · exact .inl (.inl (.inl h1))
    · exact .inl (.inl (.inr h2))
    · exfalso
      have hlt := pre₁.epochs z _ (by simpa using h3)
      omega
    · exact .inr h4
  have huokAll : ArrayUniq.UOk
      (if (uniqs.getD f ([], false)).2 then (Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x
       else (Γ₁.clearBorrowedUniq bs args).release.addOwn x 1)
      (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs ctors) :=
    uok.bindStep hbindOrig (fun y hu hi => (owned.uniqOk y hu).1 hi)
  have hprojNotIn : ∀ Γ'' : Ctx, Γ''.projOf = (Γ₁.clearBorrowedUniq bs args).projOf →
      ProjNotIn Γ'' (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs ctors) :=
    fun Γ'' hp => projNotIn.of_insert
      (hp.trans (projOf_clearBorrowedUniq.trans
        (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).projOf))
      (projOf_none_of_fresh owned fresh).1 (fun _ hz => ProjNotIn.stepUniqBind_sub hz)
  have hpv : ∀ l, pre₃.localPriv l → v' ≠ .loc l := fun l hl =>
    rnoPriv l (pre₂.localPrivK_of_privPreserved pre₃ privCallee hl)
  cases hru : (uniqs.getD f ([], false)).2 with
  | true =>
    simp only [hru, ↓reduceIte, Bool.and_true] at typed huokAll
    have hvU : Own.Plain.UniqVal ctors heap' external ((v' :: owned₁) ++ slotVals) v'
        strictCtor0 := by
      have hvU0 := runiq hru
      cases hvEq : v' with
      | lit _ | erased => trivial
      | ctor0 c => simpa [hvEq, Own.Plain.UniqVal] using hvU0
      | loc l =>
        rw [hvEq] at hvU0
        obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
        simp only [holdRoots, refsIn_append] at hextH
        exact ⟨b, hc, by omega, hedge,
          by simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega⟩
    have state := (pre₃.bindUniqOwned fresh rden hbalAfter hvU hpv).markDun
      (d := (duns.getD f ([], false)).2) (fun hd =>
        ⟨by simp [Own.Plain.Ctx.isUniq_addUniqOwn], _, Src.NatMap.get?_insert_self ..,
          Own.Plain.DunVal.of_balance hbalAfter ⟨hvU, fun q hq => by
            obtain ⟨b, hc, he, hl⟩ := (rdun hd).2 q hq
            exact ⟨b, hc, by simp only [holdRoots] at he; omega, hl⟩⟩⟩)
    refine ⟨_, state, typed, huokAll, hprojNotIn _ (by
        simp [Own.Plain.Ctx.markDun, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
          Own.Plain.Ctx.release]), ?_, ?_⟩
    · refine slotsNonArr.of_liveBack_owned owned rliveBack (fun s hs => ?_)
      have hr : (((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x).markDun x
          (duns.getD f ([], false)).2).rset = Γ.rset := by
        simpa [Own.Plain.Ctx.markDun, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
          Own.Plain.Ctx.release, clearBorrowedUniq_rset Γ₁ bs args] using
          (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).rset
      rw [hr] at hs; exact hs
    · intro z hne hz
      have hz' : ((Γ₁.clearBorrowedUniq bs args).release).avail z = true := by
        simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.markDun, Own.Plain.Ctx.addUniqOwn,
          Own.Plain.Ctx.addOwn, Own.Plain.Ctx.tokens_eq, Own.Plain.Ctx.borrowed_eq,
          Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
        exact hz
      exact hrelAvail z hz'
  | false =>
    simp only [hru, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      Own.Plain.Ctx.markDun_false] at typed huokAll
    have state := pre₃.bindOwned fresh rden hbalAfter hpv
    refine ⟨_, state, typed, huokAll, hprojNotIn _ (by
        simp [Own.Plain.Ctx.addOwn, Own.Plain.Ctx.release]), ?_, ?_⟩
    · refine slotsNonArr.of_liveBack_owned owned rliveBack (fun s hs => ?_)
      have hr : ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1).rset = Γ.rset := by
        simpa [Own.Plain.Ctx.addOwn, Own.Plain.Ctx.release, clearBorrowedUniq_rset Γ₁ bs args]
          using (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).rset
      rw [hr] at hs; exact hs
    · intro z hne hz
      have hz' : ((Γ₁.clearBorrowedUniq bs args).release).avail z = true := by
        simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn,
          Own.Plain.Ctx.tokens_eq, Own.Plain.Ctx.borrowed_eq,
          Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
        exact hz
      exact hrelAvail z hz'

end

end IxCC.Cfg.Rc.Proof.Array.Cells
