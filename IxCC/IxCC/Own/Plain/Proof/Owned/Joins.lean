import IxCC.Own.Plain.Proof.Owned.Rhs

/-! # Join declarations and jumps

A declaration saves its body with the context it was checked from (`OwnedEntry`): nothing moves,
the captured list is recorded against the join in `Δ`. A jump hands over the arguments' tokens
and one token of each captured variable that is not an immediate of the declaration; the body
starts from exactly those (`Ctx.enter`, with `rset = .leaf` and `slots = .leaf`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

theorem nodupFrom_spec : ∀ {seen : Src.NatSet} {xs : List Var}, nodupFrom seen xs = true →
    xs.Nodup ∧ ∀ y, y ∈ xs → seen.contains y = false
  | _, [], _ => ⟨List.nodup_nil, fun _ h => by simp at h⟩
  | seen, x :: xs, h => by
    simp only [nodupFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hx, hrest⟩ := h
    obtain ⟨hn, hs⟩ := nodupFrom_spec hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩, fun y hy => ?_⟩
    · have := hs x hm
      simp [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at this
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · have := hs y hy
        simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at this ⊢
        split at this
        · simp at this
        · exact this

theorem nodupVars_nodup {xs : List Var} (h : nodupVars xs = true) : xs.Nodup :=
  (nodupFrom_spec h).1

theorem fresh_mono : ∀ {big small ps : List Var}, fresh big ps = true →
    (∀ x, x ∈ small → x ∈ big) → fresh small ps = true
  | _, _, [], _, _ => rfl
  | big, small, p :: ps, h, hs => by
    simp only [fresh, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, fresh_mono h2 (fun x hx => ?_)⟩
    · have hp : p ∉ big := by simpa using h1
      have : p ∉ small := fun hm => hp (hs p hm)
      simpa using this
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hs x hx)
      · exact List.mem_append_right _ hx

theorem Fir.lookupJ_id {j : Fir.JoinId} : ∀ {J : List Fir.JEntry} {e : Fir.JEntry}
    {rest : List Fir.JEntry}, Fir.lookupJ j J = some (e, rest) → e.id = j
  | [], _, _, h => by simp [Fir.lookupJ] at h
  | e₀ :: J, e, rest, h => by
    simp only [Fir.lookupJ] at h
    split at h
    · next he => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact he
    · exact Fir.lookupJ_id h

theorem Fir.lookupJ_of_arity {j : Fir.JoinId} {n : Nat} : ∀ {J : List Fir.JEntry},
    (stackArities J).lookup j = some n → ∃ e rest, Fir.lookupJ j J = some (e, rest) ∧
      e.params.length = n
  | [], h => by simp [stackArities] at h
  | e₀ :: J, h => by
    by_cases he : e₀.id = j
    · have hb : (j == e₀.id) = true := by simp [he]
      simp only [stackArities, List.map_cons, List.lookup, hb, Option.some.injEq] at h
      exact ⟨e₀, J, by simp [Fir.lookupJ, he], h⟩
    · have hb : (j == e₀.id) = false := beq_eq_false_iff_ne.mpr (fun h => he h.symm)
      have h' : (stackArities J).lookup j = some n := by
        simpa [stackArities, List.lookup, hb] using h
      obtain ⟨e, rest, hl, hn⟩ := Fir.lookupJ_of_arity h'
      exact ⟨e, rest, by simp [Fir.lookupJ, he, hl], hn⟩

/-- Keep the tokens a predicate selects; those dropped hold immediates. -/
theorem EnvRoots.filter {ρ : Own.Env} (p : Var → Bool) :
    ∀ {xs : List Var} {vs : List RVal}, EnvRoots ρ xs vs →
      (∀ x, x ∈ xs → p x = false → ∃ v, ρ.get? x = some v ∧ ImmVal v) →
      ∃ vs', EnvRoots ρ (xs.filter p) vs' ∧ SameRefs vs vs'
  | [], vs, h, _ => ⟨[], rfl, by cases h; exact SameRefs.refl _⟩
  | y :: ys, vs, h, hp => by
    obtain ⟨u, us, hy, hus, rfl⟩ := EnvRoots.cons_iff.mp h
    obtain ⟨vs', hr, hs⟩ := EnvRoots.filter p hus (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    cases hpy : p y with
    | true =>
      refine ⟨u :: vs', ?_, SameRefs.cons u hs⟩
      rw [List.filter_cons_of_pos hpy]
      exact EnvRoots.cons hy hr
    | false =>
      obtain ⟨u', hu', himm⟩ := hp y List.mem_cons_self hpy
      have : u' = u := Option.some.inj (hu'.symm.trans hy)
      subst this
      refine ⟨vs', ?_, (SameRefs.imm_cons himm us).trans hs⟩
      rw [List.filter_cons_of_neg (by simp [hpy])]
      exact hr

theorem Ctx.ownHas_ofList {xs : List Var} {y : Var} (hn : xs.Nodup)
    (h : (Src.NatMap.ofList (xs.map (·, (1 : Nat)))).contains y = true) : y ∈ xs := by
  by_cases hy : y ∈ xs
  · exact hy
  · have hk : ((xs.map (·, (1 : Nat))).map (·.1)).Nodup := by rw [Ctx.map_fst_pairs]; exact hn
    have hnone := Src.NatMap.get?_ofList_none hk (k := y) (by rw [Ctx.map_fst_pairs]; exact hy)
    simp [Src.NatMap.contains, hnone] at h

/-- After a jump, the body continues on its declaration's stack (and, for a recursive join, on
itself, charged). -/
theorem OwnedEntry.after_stack {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {Δ Δd : JCtx} {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun} {pbrw : Src.NatSet} {Γd : Ctx}
    {lexd captured : List Var} {older : Joins} {restf : List Fir.JEntry} {resto : List JEntry}
    {ef : Fir.JEntry} {eo : JEntry}
    (entry : OwnedEntry (nc := nc) borrows uniqs retUniq ctors K Δ Δd pbrw Γd lexd captured restf ef eo jUniqs strictCtor0 duns retDun jDuns)
    (tail : OwnedStack (nc := nc) borrows uniqs retUniq ctors K Δ jUniqs strictCtor0 duns retDun jDuns Γd.pbrw ef.env eo.env lexd older restf resto)
    (hn : lexd.Nodup) (hf : Plain.fresh lexd ef.params = true) (vs : List RVal) (ws : List Fir.Val) :
    OwnedStack (nc := nc) borrows uniqs retUniq ctors K (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs strictCtor0 duns retDun jDuns
      Γd.pbrw (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
      (lexd ++ ef.params) (if ef.isRec then (ef.id, lexd) :: older else older)
      (ef.after restf) (eo.after resto) := by
  have tail' : OwnedStack (nc := nc) borrows uniqs retUniq ctors K
      (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs strictCtor0 duns retDun jDuns Γd.pbrw
      ef.env eo.env lexd older restf resto := by
    apply tail.transfer
    intro e he
    rw [← entry.agree e he]
    split
    · exact Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)
    · rfl
  rw [entry.params]
  cases hr : ef.isRec with
  | false =>
    have hro : eo.isRec = false := by rw [entry.isRec]; exact hr
    simp only [Fir.JEntry.after, JEntry.after, hr, hro, Bool.false_eq_true, ↓reduceIte]
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at tail'
    exact tail'.rebind ef.params vs ws hf
  | true =>
    have hro : eo.isRec = true := by rw [entry.isRec]; exact hr
    simp only [Fir.JEntry.after, JEntry.after, ite_eq_left hr, ite_eq_left hro]
    simp only [ite_eq_left hr] at tail'
    have entry' : OwnedEntry (nc := nc) borrows uniqs retUniq ctors K (Δd.insert ef.id captured) Δd Γd.pbrw
        Γd lexd captured restf { ef with charged := true } { eo with charged := true } jUniqs strictCtor0 duns retDun jDuns :=
      ⟨entry.id, rfl, entry.params, entry.isRec, entry.erases, entry.typed, entry.imm,
        entry.immIn, entry.pbrwIn, fun _ h => h, entry.sub, entry.nodup,
        Src.NatMap.get?_insert_self ..,
        fun e he => (Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)).symm, entry.fresh⟩
    have oview : CaptureView eo.env (Own.bindAll eo.env ef.params vs) lexd (lexd ++ ef.params) :=
      (CaptureView.declare eo.env lexd hn).rebind ef.params vs hf
    exact .cons entry' oview
      (fun x hx => (Fir.Proof.bindAll_get_notin (ρf := ef.env) (ws := ws) (fresh_avoids hf hx)).symm) tail'

private theorem bindAll_get_entryUniqueParams {y : Var} :
    ∀ (ρ : Own.Env) (ps : List Var) (us : List Bool) (vs : List RVal),
      ps.Nodup → vs.length = ps.length → y ∈ Ctx.entryUniqueParams ps us →
      ∃ v, (Own.bindAll ρ ps vs).get? y = some v ∧ v ∈ selectUniqueVals [] us vs
  | _, [], _, _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | ρ, p :: ps, [], vs, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | ρ, p :: ps, false :: us, [], _, hlen, _ => by simp at hlen
  | ρ, p :: ps, true :: us, [], _, hlen, _ => by simp at hlen
  | ρ, p :: ps, false :: us, u :: vs, hnd, hlen, hm => by
    simp only [Ctx.entryUniqueParams] at hm
    simp only [Own.bindAll, selectUniqueVals]
    exact bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs (List.nodup_cons.mp hnd).2
      (by simpa using hlen) hm
  | ρ, p :: ps, true :: us, u :: vs, hnd, hlen, hm => by
    obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [Ctx.entryUniqueParams, List.mem_cons] at hm
    simp only [Own.bindAll, selectUniqueVals]
    rcases hm with rfl | hm'
    · refine ⟨u, ?_, List.mem_cons_self⟩
      rw [get_bindAll_untouched _ _ _ _ hpNot, Src.NatMap.get?_insert_self]
    · obtain ⟨v, hv, hmem⟩ :=
        bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs hnd' (by simpa using hlen) hm'
      exact ⟨v, hv, List.mem_cons_of_mem u hmem⟩

theorem selectUniqueVals_nil_us :
    ∀ (bs : List Bool) (vs : List RVal), selectUniqueVals bs [] vs = []
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | true :: bs, _ :: vs => selectUniqueVals_nil_us bs vs
  | false :: bs, _ :: vs => selectUniqueVals_nil_us bs vs

theorem selectUniqueVals_zipAnd :
    ∀ (bs us ds : List Bool) (vs : List RVal) (v : RVal),
      v ∈ selectUniqueVals bs (zipAnd us ds) vs →
      v ∈ selectUniqueVals bs us vs ∧ v ∈ selectUniqueVals bs ds vs
  | bs, us, ds, [], _, h => by cases bs <;> cases us <;> cases ds <;> simp [selectUniqueVals] at h
  | true :: bs, [], _, _ :: vs, _, h => by
    simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | true :: bs, _ :: _, [], _ :: vs, _, h => by
    simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | true :: bs, _ :: us, _ :: ds, _ :: vs, v, h => by
    simp only [zipAnd, selectUniqueVals] at h ⊢
    exact selectUniqueVals_zipAnd bs us ds vs v h
  | false :: _, [], _, _ :: _, _, h => by simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | false :: _, _ :: _, [], _ :: _, _, h => by simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | false :: bs, u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [zipAnd, Bool.and_false, Bool.and_true,
      selectUniqueVals, List.mem_cons] at h ⊢
    · exact selectUniqueVals_zipAnd bs us ds vs v h
    · exact ⟨(selectUniqueVals_zipAnd bs us ds vs v h).1, Or.inr (selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · exact ⟨Or.inr (selectUniqueVals_zipAnd bs us ds vs v h).1, (selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (selectUniqueVals_zipAnd bs us ds vs v h').1,
               Or.inr (selectUniqueVals_zipAnd bs us ds vs v h').2⟩
  | [], [], _, _ :: _, _, h => by simp [zipAnd, selectUniqueVals] at h
  | [], _ :: _, [], _ :: _, _, h => by simp [zipAnd, selectUniqueVals] at h
  | [], u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [zipAnd, Bool.and_false, Bool.and_true,
      selectUniqueVals, List.mem_cons] at h ⊢
    · exact selectUniqueVals_zipAnd [] us ds vs v h
    · exact ⟨(selectUniqueVals_zipAnd [] us ds vs v h).1, Or.inr (selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · exact ⟨Or.inr (selectUniqueVals_zipAnd [] us ds vs v h).1, (selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (selectUniqueVals_zipAnd [] us ds vs v h').1,
               Or.inr (selectUniqueVals_zipAnd [] us ds vs v h').2⟩


theorem zipAnd_nil_right : ∀ (us : List Bool), zipAnd us [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem Ctx.entryUniqueParams_nil_right : ∀ (ps : List Var), Ctx.entryUniqueParams ps [] = []
  | [] => rfl
  | _ :: _ => rfl

/-- A deep-unique join parameter is a unique one. -/
theorem entryUniqueParams_zipAnd_sub :
    ∀ (ps : List Var) (us ds : List Bool) (y : Var),
      y ∈ Ctx.entryUniqueParams ps (zipAnd us ds) → y ∈ Ctx.entryUniqueParams ps us
  | [], _, _, _, h => by simp [Ctx.entryUniqueParams] at h
  | _ :: _, [], _, _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | _ :: _, _ :: _, [], _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | p :: ps, u :: us, d :: ds, y, h => by
    cases u with
    | false =>
      simp only [zipAnd, Bool.false_and, Ctx.entryUniqueParams] at h ⊢
      exact entryUniqueParams_zipAnd_sub ps us ds y h
    | true =>
      cases d with
      | false =>
        simp only [zipAnd, Bool.and_false, Ctx.entryUniqueParams] at h ⊢
        exact List.mem_cons_of_mem _ (entryUniqueParams_zipAnd_sub ps us ds y h)
      | true =>
        simp only [zipAnd, Bool.and_true, Ctx.entryUniqueParams, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (entryUniqueParams_zipAnd_sub ps us ds y h')

/-- A join entry's deeply unique variables are unique. -/
theorem Ctx.enterWith_dunSubUniq {Γ : Ctx} {captured ps : List Var} {us ds : List Bool} {y : Var}
    (h : (Γ.enterWith captured ps us ds).isDun y = true) :
    (Γ.enterWith captured ps us ds).isUniq y = true := by
  simp only [Ctx.isDun, Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit] at h ⊢
  exact h.imp id (entryUniqueParams_zipAnd_sub _ _ _ y)

/-- The values at positions `dunArgs` checks come from deeply unique arguments. -/
theorem Ctx.dunArgs_vals {Γ : Ctx} {ρo : Own.Env} :
    ∀ {ds bs : List Bool} {args : List Arg} {vs : List RVal},
      Γ.dunArgs ds bs args = true → Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ selectUniqueVals bs ds vs → ∃ a, Γ.argDun a = true ∧ Own.evalArg ρo a = some v
  | _, bs, [], vs, _, hev, v, hv => by
    have : vs = [] := by simpa [Own.evalArgs] using hev.symm
    subst this; cases bs <;> simp [selectUniqueVals] at hv
  | [], bs, _ :: _, vs, _, _, v, hv => by
    simp [selectUniqueVals_all_false bs [] vs rfl] at hv
  | d :: ds, bs, a :: as, vs, h, hev, v, hv => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        simp only [Ctx.dunArgs, Bool.and_eq_true] at h
        obtain ⟨hhead, hrest⟩ := h
        cases bs with
        | nil =>
          cases d with
          | false =>
            exact Ctx.dunArgs_vals hrest has v (by simpa [selectUniqueVals] using hv)
          | true =>
            rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
            · exact ⟨a, by simpa using hhead, ha⟩
            · exact Ctx.dunArgs_vals hrest has v hv'
        | cons b bs =>
          cases b with
          | true => exact Ctx.dunArgs_vals hrest has v (by simpa [selectUniqueVals] using hv)
          | false =>
            cases d with
            | false =>
              exact Ctx.dunArgs_vals hrest has v (by simpa [selectUniqueVals] using hv)
            | true =>
              rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
              · exact ⟨a, by simpa using hhead, ha⟩
              · exact Ctx.dunArgs_vals hrest has v hv'

/-- The value of a deeply unique argument (a `dun` variable or a literal) is deeply unique. -/
theorem OwnedState.argDun_val {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {lex : Joins}
    {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry} {borrows : BorrowSigs} {uniqs : UniqSigs}
    {retUniq : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {strictCtor0 : Bool}
    {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo borrows uniqs retUniq
      ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {a : Arg} {v : RVal} (ha : Γ.argDun a = true) (hev : Own.evalArg ρo a = some v) :
    DunVal ctors H external (owned ++ slotVals) v strictCtor0 := by
  cases a with
  | var y =>
    obtain ⟨u, hu, hdu⟩ := st.dunOk y ha
    have : u = v := Option.some.inj (hu.symm.trans hev)
    subst this; exact hdu
  | lit _ | erased =>
    simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
    exact ⟨⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩,
      ⟨fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr),
       fun _ _ _ _ _ _ _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩⟩

section
variable {functions : Signatures} {H : Heap nc} {external : Nat → Nat} {live : List Var}
  {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
  {Jf : List Fir.JEntry} {Jo : List JEntry} {borrows : BorrowSigs} {uniqs : UniqSigs}
  {retUniq : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
  {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}

/-- A join declaration: the stack gains the entry, typed as the checker typed its body. -/
theorem OwnedState.declare (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {j : Fir.JoinId} {ps captured : List Var} {rec : Bool} {body : Code}
    (hnd : nodupVars captured = true) (hneed : Γ.needCaptured j captured = .ok ())
    (htyped : checkCode (if rec then Δ.insert j captured else Δ)
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
      borrows uniqs retUniq ctors K jUniqs strictCtor0 nc duns retDun jDuns = .ok ())
    (hnone : (stackArities Jf).lookup j = none) (hf : fresh live ps = true)
    (hb : scopeOk functions (live ++ ps)
      (if rec then (j, ps.length) :: stackArities Jf else stackArities Jf) (eraseCode body) = true) :
    OwnedState functions H external live Γ ρf ρo owned ((j, live) :: lex) (Δ.insert j captured)
      ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body,
         isRec := rec } :: Jf)
      ({ id := j, charged := false, env := ρo, params := ps, body, isRec := rec } :: Jo)
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns := by
  have hfresh := lookup_none_fresh hnone
  have hcap := Ctx.needCaptured_avail hneed
  have entry : OwnedEntry (nc := nc) borrows uniqs retUniq ctors K (Δ.insert j captured) Δ Γ.pbrw Γ live
      captured Jf
      { id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec }
      { id := j, charged := false, env := ρo, params := ps, body, isRec := rec } jUniqs strictCtor0 duns retDun jDuns := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, htyped, fun x hx => ?_, fun x hx => st.known x ?_,
      fun x hx => st.known x ?_, fun _ h => h,
      fun c hc => st.known c (Ctx.avail_known (hcap c hc)), nodupVars_nodup hnd,
      Src.NatMap.get?_insert_self .., fun e he => (Src.NatMap.get?_insert_ne _ _ (hfresh e he)).symm,
      hfresh⟩
    · obtain ⟨v, hv, himm⟩ := st.immOk x hx
      obtain ⟨v', w, hv', hw, hd⟩ := st.den x (by simp [Ctx.avail_eq, hx])
      have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
      refine ⟨v', w, hv, hw, himm, fun hux => ?_, fun H' => den_imm himm hd⟩
      obtain ⟨_, u', hu', hvu⟩ := st.uniqOk x hux
      have : u' = v' := Option.some.inj (hu'.symm.trans hv); subst this
      refine ⟨himm, ?_⟩
      cases u' with
      | loc l => exact absurd rfl (himm l)
      | ctor0 c => exact hvu
      | lit _ | erased => trivial
    · simp [Ctx.known_eq, hx]
    · simp [Ctx.known_eq, hx]
  exact { st with
    stack := .cons entry (CaptureView.declare ρo live st.distinct) (fun _ _ => rfl)
      (st.stack.transfer (fun e he => Src.NatMap.get?_insert_ne _ _ (hfresh e he)))
    scope := .cons
      (e := { id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec })
      (List.Sublist.refl _) ⟨hf, hb⟩ st.scope }

private theorem evalArgs_noPriv {Γ : Ctx} {args : List Arg} {vs : List RVal}
    (hpriv : ∀ l, priv l → ∀ x, Γ.avail x = true → ρo.get? x ≠ some (.loc l))
    (hev : Own.evalArgs ρo args = some vs)
    (hav : ∀ x, Arg.var x ∈ args → Γ.avail x = true) :
    ∀ l, priv l → ∀ v, v ∈ vs → v ≠ .loc l := by
  induction args generalizing vs with
  | nil => intro _ _ _ hv; simp [Own.evalArgs] at hev; subst hev; cases hv
  | cons a as ih =>
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        intro l hl v hm
        rcases List.mem_cons.mp hm with rfl | hm
        · cases a with
          | lit _ | erased => simp [Own.evalArg] at ha; subst ha; intro h; cases h
          | var y =>
            have havy := hav y List.mem_cons_self
            intro hEq; subst hEq; exact hpriv l hl y havy ha
        · exact ih has (fun x hx => hav x (List.mem_cons_of_mem _ hx)) l hl v hm

/-- `jump_body` with token transfer as reference counts AND join-point `@unique` param guarantee
(for `Cfg.Rc.ArrayUniq` `UOk` tracking without `OwnedStack` elimination). -/
theorem jump_body_refs_with_uniq (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
           else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    (hdun : Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true)
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf [] jUniqs strictCtor0 duns retDun jDuns ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K jUniqs strictCtor0 nc duns retDun jDuns = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true ∧
          SameRefs owned owned' ∧
          (∀ p, p ∈ Ctx.entryUniqueParams ef.params (jUniqs.getD j []) → Γb.isUniq p = true)) := by
  obtain ⟨lexd, captured', older, Δd, Γd, eo, resto, hlo, entry, oview, fview, tail, escope,
    tscope⟩ := st.stack.lookup st.scope hl
  have hid := Fir.lookupJ_id hl
  have hc : captured' = captured := by
    have := entry.here; rw [hid, hΔ] at this; exact (Option.some.inj this).symm
  subst captured'
  obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hUv, havArgs⟩ :=
    takeOwnedUniqueArgs_jmp_sem st h1
  obtain ⟨cvs, owned₂, hcvs, havail, inv₂, hs₂, hw₂⟩ := takeVars_sem inv₁ h2
  obtain ⟨toks₂, htok₂, hr₂⟩ := inv₂.roots
  have hnil := closed_nil htok₂ h3
  subst hnil
  have ho₂ := EnvRoots.nil_inv hr₂
  subst ho₂
  obtain ⟨skeys, hsk, hsroots⟩ := st.slotRoots
  have hsnil := (hsk.same (hw₂.trans hw₁).rset).closed_nil (closed_rset h3)
  subst hsnil
  have hsv := EnvRoots.nil_inv hsroots
  subst hsv
  have hvsNoPriv := evalArgs_noPriv st.privNoVar hvs havArgs
  refine ⟨vs, ws, eo, resto, hvs, hws, hds.length, hlo, entry.params, entry.charged, fun hlen => ?_⟩
  let p : Var → Bool := fun c => !Γd.isImm c
  have hsubC : ∀ c, c ∈ captured → c ∈ lexd := entry.sub
  have hsav : ∀ c, c ∈ lexd → eo.env.get? c = ρo.get? c := oview.agree
  obtain ⟨cvsF, hcF, hsF⟩ := EnvRoots.filter p hcvs (fun c hc hpc => by
    have hi : Γd.isImm c = true := by simpa [p] using hpc
    obtain ⟨v, _, hv, _, himm, _, _⟩ := entry.imm c hi
    exact ⟨v, by rw [← hsav c (hsubC c hc)]; exact hv, himm⟩)
  have hfilt : ∀ c, c ∈ captured.filter p → c ∈ lexd := fun c hc => hsubC c ((List.mem_filter.mp hc).1)
  have hnlex : lexd.Nodup := oview.captured_nodup
  have hfreshF : fresh (captured.filter p) ef.params = true := fresh_mono escope.1 hfilt
  have hnodupE : (Γd.entered captured ef.params).Nodup :=
    fresh_nodup_append (entry.nodup.filter p) hfreshF
  have hcF' : EnvRoots eo.env (captured.filter p) cvsF := hcF.congr (fun c hc => hsav c (hfilt c hc))
  have hvlen : vs.length = ef.params.length := hds.length.trans hlen
  have hroots : EnvRoots (Own.bindAll eo.env eo.params vs) (Γd.entered captured ef.params)
      (cvsF ++ vs) := by
    rw [entry.params]; exact hcF'.bindAll ef.params vs hvlen hfreshF
  have hrefs : SameRefs owned (cvsF ++ vs) := by
    have h0 : SameRefs owned (vs ++ cvsF) :=
      hs₁.trans (SameRefs.append (SameRefs.refl vs) (hs₂.trans (by simpa using hsF)))
    exact h0.trans (SameRefs.comm vs cvsF)
  have hbal : Balance H external ((cvsF ++ vs) ++ []) := by
    simpa using hrefs.balance (by simpa using st.counts)
  have hdenF : EnvDen H (captured.filter p) ef.env eo.env := by
    intro c hc
    have hcC : c ∈ captured := (List.mem_filter.mp hc).1
    obtain ⟨v, w, hv, hw, hd⟩ := inv₁.den c (havail c hcC)
    exact ⟨v, w, by rw [hsav c (hsubC c hcC)]; exact hv, by rw [fview c (hsubC c hcC)]; exact hw, hd⟩
  have hdenB := hdenF.bindAll ef.params hds hvlen
  have hbody : ∀ x, x ∈ lexd → (Own.bindAll eo.env eo.params vs).get? x = eo.env.get? x ∧
      (Fir.bindAll ef.env ef.params ws).get? x = ef.env.get? x := by
    intro x hx
    have hnp : x ∉ ef.params := fresh_avoids escope.1 hx
    refine ⟨?_, Fir.Proof.bindAll_get_notin hnp⟩
    rw [entry.params]; exact get_bindAll_untouched eo.env ef.params vs x hnp
  let us := jUniqs.getD ef.id []
  let ds := jDuns.getD ef.id []
  have hus_eq : us = jUniqs.getD j [] := by simp [us, hid]
  have hds_eq : ds = jDuns.getD j [] := by simp [ds, hid]
  have htokB : Ctx.Tokens (Γd.enterWith captured ef.params us ds) (Γd.entered captured ef.params) :=
    Ctx.Tokens.ofList hnodupE _ rfl rfl
  have hown : ∀ y, (Γd.enterWith captured ef.params us ds).own.contains y = true →
      y ∈ Γd.entered captured ef.params := fun y hy => Ctx.ownHas_ofList hnodupE hy
  have hbrwB : ∀ y, (Γd.enterWith captured ef.params us ds).brw.get? y = none := fun _ => rfl
  have hbindParamMem : ∀ y v, y ∈ ef.params → (Own.bindAll eo.env ef.params vs).get? y = some v →
      v ∈ vs := by
    intro y v hy hv
    have hget : ∀ (ρ : Own.Env) (ps : List Var) (vals : List RVal),
        vals.length = ps.length → y ∈ ps → (Own.bindAll ρ ps vals).get? y = some v → v ∈ vals := by
      intro ρ ps
      induction ps generalizing ρ with
      | nil => intro _ _ hm; cases hm
      | cons q qs ih =>
        intro vals hlen' hm hv'
        cases vals with
        | nil => simp at hlen'
        | cons u us =>
          by_cases hq : y ∈ qs
          · exact List.mem_cons_of_mem _ (ih (ρ.insert q u) us (by simpa using hlen') hq hv')
          · rcases List.mem_cons.mp hm with rfl | hq'
            · simp only [Own.bindAll] at hv'
              rw [get_bindAll_untouched _ _ _ _ hq, Src.NatMap.get?_insert_self] at hv'
              cases hv'; exact List.mem_cons_self
            · exact absurd hq' hq
    exact hget eo.env ef.params vs hvlen hy hv
  have hnodupAll := fresh_nodup_append hnlex escope.1
  have hpsNodup : ef.params.Nodup := (List.nodup_append.mp hnodupAll).2.1
  refine ⟨_, _, lexd, _, cvsF ++ vs, ⟨fun y hy => ?_, ⟨_, htokB, hroots⟩,
    ⟨[], Ctx.SlotKeys.empty rfl, rfl⟩, hbal, fun y hy => ?_,
    hnodupAll, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y e hy => ?_, fun y key hc => by simp [Ctx.enterWith, Src.NatMap.get?] at hc,
    fun v y key idx hp => by simp [Ctx.enterWith, Src.NatMap.get?] at hp,
    fun y key _ hc => by simp [Ctx.enterWith, Src.NatMap.get?] at hc,
    fun v y key idx _ _ hp => by simp [Ctx.enterWith, Src.NatMap.get?] at hp,
    fun y hy => ?_, fun s cls u hrs => by simp [Ctx.enterWith, Src.NatMap.get?] at hrs,
    st.privClosed, fun l hl y hy => ?_,
    fun _ _ s hs => by simp [Ctx.enterWith, Src.NatMap.contains, Src.NatMap.get?] at hs,
    entry.after_stack tail hnlex escope.1 vs ws, StackScope.after escope tscope,
    fun y hy => Ctx.enterWith_dunSubUniq hy,
    fun y hy => by
      simp only [Ctx.isDun, Ctx.enterWith, Ctx.contains_foldl_insert_unit, contains_interSet,
        Bool.and_eq_true] at hy
      rcases hy with ⟨hi, hu⟩ | hparam
      · obtain ⟨v, _, hv, _, _, himmU, _⟩ := entry.imm y hi
        exact ⟨v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, DunVal.of_immUniq (himmU hu)⟩
      · obtain ⟨v, hv, hvD⟩ :=
          bindAll_get_entryUniqueParams eo.env ef.params (zipAnd us ds) vs hpsNodup hvlen hparam
        rw [hus_eq, hds_eq] at hvD
        obtain ⟨a, ha, hev⟩ := Ctx.dunArgs_vals hdun hvs v hvD
        exact ⟨v, by rw [entry.params]; exact hv,
          (st.argDun_val ha hev).sameRefs (fun l => by simpa using hrefs l)⟩⟩,
    entry.typed, entry.erases, by rw [stackArities_after]; exact escope.2, hrefs,
    fun p hp => by
      simp only [Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit]
      exact Or.inr (hus_eq ▸ hp)⟩
  · simp only [Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, w, hv, hw, _, _, hall⟩ := entry.imm y hi
      obtain ⟨h1', h2'⟩ := hbody y (entry.immIn y hi)
      exact ⟨v, w, by rw [h1']; exact hv, by rw [h2']; exact hw, hall H⟩
    · have hm : y ∈ Γd.entered captured ef.params := htokB.mem hp
      rw [entry.params]; exact hdenB y hm
    · simp at hb
    · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hpb
      obtain ⟨v, w, hv, hw, hd⟩ := st.den y (by simp [Ctx.avail_eq, hpbΓ])
      have hlex := entry.pbrwIn y hpb
      obtain ⟨h1', h2'⟩ := hbody y hlex
      exact ⟨v, w, by rw [h1', hsav y hlex]; exact hv, by rw [h2', fview y hlex]; exact hw, hd⟩
  · simp only [Ctx.known_eq, hbrwB, Option.isSome_none, Bool.or_false, Bool.or_eq_true] at hy
    rcases hy with (hi | ho) | hpb
    · exact List.mem_append_left _ (entry.immIn y hi)
    · rcases List.mem_append.mp (hown y ho) with hm | hm
      · exact List.mem_append_left _ (hfilt y hm)
      · exact List.mem_append_right _ hm
    · exact List.mem_append_left _ (entry.pbrwIn y hpb)
  · obtain ⟨v, _, hv, _, himm, _, _⟩ := entry.imm y hy
    exact ⟨v, by rw [(hbody y (entry.immIn y hy)).1]; exact hv, himm⟩
  · simp [Ctx.borrowed_eq, hbrwB] at hy
  · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hy
    obtain ⟨v, hv, hreach⟩ := st.pbrwOk y hpbΓ
    have hlex := entry.pbrwIn y hy
    exact ⟨v, by rw [(hbody y hlex).1, hsav y hlex]; exact hv, hreach⟩
  · simp [hbrwB] at hy
  · simp only [Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit, contains_interSet,
      Bool.and_eq_true] at hy
    rcases hy with ⟨hi, hu⟩ | hparam
    · obtain ⟨v, _, hv, _, _, himmU, _⟩ := entry.imm y hi
      exact ⟨(fun hc => by simp only [Ctx.isImm, Ctx.enterWith] at hc; rw [hi] at hc; cases hc),
        v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, (himmU hu).toUniqVal⟩
    · have hyP : y ∈ ef.params := Ctx.entryUniqueParams_mem hparam
      have hyNotLex : y ∉ lexd := fun hx => fresh_avoids escope.1 hx hyP
      have hyNotPbrw : (Γd.enterWith captured ef.params us ds).isPbrw y = false := by
        cases hpb : Γd.isPbrw y with
        | false => exact hpb
        | true => exact absurd (entry.pbrwIn y hpb) hyNotLex
      have hyTok : (Γd.enterWith captured ef.params us ds).tokens y = 1 := by
        rw [← htokB.count y]
        have hm : y ∈ Γd.entered captured ef.params := List.mem_append_right _ hyP
        have := Ctx.count_nodup hnodupE (y := y)
        simpa [hm] using this
      obtain ⟨v, hv, hvU⟩ := bindAll_get_entryUniqueParams eo.env ef.params us vs hpsNodup hvlen hparam
      rw [hus_eq] at hvU
      have hvu : UniqVal ctors H external ((cvsF ++ vs) ++ []) v strictCtor0 :=
        (hUv v hvU).sameRefs (fun l => by simpa using hrefs l)
      refine ⟨fun _ => ⟨hyTok, hyNotPbrw⟩, v, ?_, hvu⟩
      rw [entry.params]; exact hv
  · simp only [Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, _, hv, _, himm, _, _⟩ := entry.imm y hi
      rw [(hbody y (entry.immIn y hi)).1, hv]
      intro hEq; cases hEq; exact himm l rfl
    · have hm : y ∈ Γd.entered captured ef.params := htokB.mem hp
      rcases List.mem_append.mp hm with hm' | hm'
      · have hcC : y ∈ captured := (List.mem_filter.mp hm').1
        rw [(hbody y (hfilt y hm')).1, hsav y (hfilt y hm')]
        exact st.privNoVar l hl y (hw₁.avail (havail y hcC))
      · intro hEq
        rw [entry.params] at hEq
        exact hvsNoPriv l hl (.loc l) (hbindParamMem y (.loc l) hm' hEq) rfl
    · simp at hb
    · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hpb
      have hlex := entry.pbrwIn y hpb
      rw [(hbody y hlex).1, hsav y hlex]
      exact st.privNoVar l hl y (by simp [Ctx.avail_eq, hpbΓ])

/-- `jump_body` with token transfer as reference counts (with arbitrary join `@unique` masks). -/
theorem jump_body_refs_with (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
           else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    (hdun : Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true)
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf [] jUniqs strictCtor0 duns retDun jDuns ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K jUniqs strictCtor0 nc duns retDun jDuns = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true ∧
          SameRefs owned owned') := by
  obtain ⟨vs, ws, eo, resto, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := jump_body_refs_with_uniq st hΔ h1 h2 h3 hdun hl
  refine ⟨vs, ws, eo, resto, h₁, h₂, h₃, h₄, h₅, h₆, fun hlen => ?_⟩
  obtain ⟨Δb, Γb, lexd, lexb, owned', s, t, e, sc, sr, _⟩ := h₇ hlen
  exact ⟨Δb, Γb, lexd, lexb, owned', s, t, e, sc, sr⟩

/-- **A checked jump** exposing join-point `@unique` param guarantee (for `Cfg.Rc.ArrayUniq`). -/
theorem jump_body_with_uniq (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
           else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    (hdun : Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true)
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf [] jUniqs strictCtor0 duns retDun jDuns ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K jUniqs strictCtor0 nc duns retDun jDuns = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true ∧
          (∀ p, p ∈ Ctx.entryUniqueParams ef.params (jUniqs.getD j []) → Γb.isUniq p = true)) := by
  obtain ⟨vs, ws, eo, resto, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := jump_body_refs_with_uniq st hΔ h1 h2 h3 hdun hl
  refine ⟨vs, ws, eo, resto, h₁, h₂, h₃, h₄, h₅, h₆, fun hlen => ?_⟩
  obtain ⟨Δb, Γb, lexd, lexb, owned', s, t, e, sc, _, hu⟩ := h₇ hlen
  exact ⟨Δb, Γb, lexd, lexb, owned', s, t, e, sc, hu⟩

/-- `jump_body` with token transfer as reference counts (zero join `@unique` specialization). -/
theorem jump_body_refs (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured) (h1 : Γ.takeArgs args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf [] ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K (natCells := nc) = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true ∧
          SameRefs owned owned') :=
  jump_body_refs_with (jUniqs := .leaf) st hΔ h1 h2 h3 rfl hl

/-- **A checked jump** (with arbitrary join-point `@unique` masks). -/
theorem jump_body_with (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
           else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    (hdun : Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true)
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf [] jUniqs strictCtor0 duns retDun jDuns ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K jUniqs strictCtor0 nc duns retDun jDuns = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true) := by
  obtain ⟨vs, ws, eo, resto, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := jump_body_refs_with st hΔ h1 h2 h3 hdun hl
  refine ⟨vs, ws, eo, resto, h₁, h₂, h₃, h₄, h₅, h₆, fun hlen => ?_⟩
  obtain ⟨Δb, Γb, lexd, lexb, owned', s, t, e, sc, _⟩ := h₇ hlen
  exact ⟨Δb, Γb, lexd, lexb, owned', s, t, e, sc⟩

/-- **A checked jump**: the target found on both stacks, the arguments, and the state its body
starts from. -/
theorem jump_body (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
    borrows uniqs retUniq ctors K priv slots slotVals)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured) (h1 : Γ.takeArgs args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf [] ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K (natCells := nc) = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true) :=
  jump_body_with (jUniqs := .leaf) st hΔ h1 h2 h3 rfl hl

end

end IxCC.Own.Plain
