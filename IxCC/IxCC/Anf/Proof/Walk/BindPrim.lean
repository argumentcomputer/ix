import IxCC.Anf.Proof.Walk.BindPure

/-! # The rewriting walk: primitives and local functions

One fuel level of the walk's simulation for primitive bindings (literal
folding to a literal or a `Bool` constructor, dead pure primitives, and kept
ones with the `y + 1` fact) and local function bindings (dead, inlined at
their single application, or walked under their parameters). -/

set_option autoImplicit false

namespace IxCC.Anf.WalkProof

open IxCC.Sem (Result ClockMono SimUpTo later later_succ later_zero)
open IxCC.Anf.Rel (Pw)
open Walk (Ent JEnt Fact Here Cfg Kont Fires)

variable {P Q : Program} {Valid : Cfg → List Val → List Val → List (Val × Val) → Prop} {Xc : Nat → List Val → Exp → Exp → Prop} {C : Cfg} {n fuel : Nat}

theorem NoDead.fn_body {live : List Bool} {ps : List Ixon.V3.BinderMode} {fb : Exp}
    (h : ∀ i, live[i]? = some false → Bind.occ i (.fn ps fb) = 0) :
    NoDead (List.replicate ps.length true ++ live) [] fb := by
  refine ⟨fun i hi => ?_, fun j hj => by simp at hj⟩
  by_cases hlt : i < ps.length
  · rw [getElem?_replicate_lt true live hlt] at hi; cases hi
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + ps.length := ⟨i - ps.length, by omega⟩
    rw [getElem?_replicate_append] at hi
    simpa [Bind.occ] using h i' hi

/-- A refinement strengthened by any fact about the target's value. -/
private theorem refines_and_tgt {α β : Type} {R : α → β → Prop} {F : β → Prop} {s : Result α}
    {t : Result β} (h : Result.Refines R s t) (hF : ∀ w, t = .ok w → F w) :
    Result.Refines (fun v w => R v w ∧ F w) s t := by
  cases h with
  | ok hvw => exact .ok ⟨hvw, hF _ rfl⟩
  | timeout => exact .timeout
  | trap => exact .trap
  | stuck => exact .stuck
  | resource failure => exact .resource failure

private theorem asCtor_eq_con {K : Lam.Known} {w : Val} {c : Key.CtorKey} {ws : List Val}
    (h : w.asCtor K = some (c, ws))
    (hz : K.natZero != some c) (hs : K.natSucc != some c) : w = .con c ws := by
  cases w with
  | con k fs =>
    simp [Val.asCtor] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | lit l =>
    cases l with
    | nat n =>
      cases n with
      | zero =>
        simp only [Val.asCtor] at h
        cases hk : K.natZero with
        | none => simp [hk] at h
        | some z =>
          simp [hk] at h hz
          exact absurd h.1 hz
      | succ m =>
        simp only [Val.asCtor] at h
        cases hk : K.natSucc with
        | none => simp [hk] at h
        | some s =>
          simp [hk] at h hs
          exact absurd h.1 hs
    | str _ => simp [Val.asCtor] at h
  | clos _ _ _ _ => simp [Val.asCtor] at h
  | box => simp [Val.asCtor] at h

private theorem knownListElems_sound {facts : Src.NatMap Fact} {ρ' : List Val}
    (hf : FactsOk Q Valid facts ρ') {nilK consK : Key.CtorKey}
    (hnz : Q.known.natZero != some nilK) (hns : Q.known.natSucc != some nilK)
    (hcz : Q.known.natZero != some consK) (hcs : Q.known.natSucc != some consK) :
    ∀ {fuel : Nat} {o : Opd} {es : List Opd},
      Walk.knownListElems Q.known facts nilK consK fuel o = some es →
      ∃ w vs, o.val ρ' = some w ∧ es.mapM (·.val ρ') = some vs ∧
        Val.asList nilK consK w = some vs
  | 0, _, _, h => by simp [Walk.knownListElems] at h
  | fuel + 1, .lvl l, es, h => by
    simp only [Walk.knownListElems] at h
    cases hl : facts.get? l with
    | none => rw [hl] at h; cases h
    | some f =>
      rw [hl] at h
      have hok := hf l f hl
      cases f with
      | ctor c fs =>
        match fs with
        | [] =>
          dsimp only at h
          split at h
          · next hc =>
            simp only [decide_eq_true_eq] at hc; subst hc
            cases h
            obtain ⟨w, ws, hw, hfs, hac⟩ := hok
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hfs
            subst hfs
            have hwc := asCtor_eq_con hac hnz hns
            subst hwc
            exact ⟨.con c [], [], hw, rfl, by simp [Val.asList]⟩
          · cases h
        | [hd, tl] =>
          dsimp only at h
          split at h
          · next hc =>
            simp only [decide_eq_true_eq] at hc; subst hc
            cases htl : Walk.knownListElems Q.known facts nilK c fuel tl with
            | none => rw [htl] at h; cases h
            | some rest =>
              rw [htl] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨w, ws, hw, hfs, hac⟩ := hok
              obtain ⟨wtl, vrest, hwtl, hrest, hasl⟩ :=
                knownListElems_sound hf hnz hns hcz hcs htl
              cases hhd : hd.val ρ' with
              | none => simp [List.mapM_cons, hhd] at hfs
              | some whd =>
                simp [List.mapM_cons, hhd, hwtl] at hfs
                subst hfs
                have hwc := asCtor_eq_con hac hcz hcs
                subst hwc
                exact ⟨.con c [whd, wtl], whd :: vrest, hw,
                  by simp [List.mapM_cons, hhd, hrest],
                  by simp [Val.asList, hasl]⟩
          · cases h
        | [_] | _ :: _ :: _ :: _ => cases h
      | succ _ | prim _ _ | glob _ | pap _ _ => cases h
  | _ + 1, .lit _, _, h | _ + 1, .box, _, h => by simp [Walk.knownListElems] at h

private theorem knownArrElems_sound {facts : Src.NatMap Fact} {ρ' : List Val}
    (hf : FactsOk Q Valid facts ρ') {o : Opd} {es : List Opd}
    (h : Walk.knownArrElems Q.known facts o = some es) :
    ∃ vs, o.val ρ' = some (.con .arr vs) ∧ es.mapM (·.val ρ') = some vs := by
  cases o with
  | lit _ | box => simp [Walk.knownArrElems] at h
  | lvl l =>
    simp only [Walk.knownArrElems] at h
    cases hl : facts.get? l with
    | none => rw [hl] at h; cases h
    | some f =>
      rw [hl] at h
      have hok := hf l f hl
      cases f with
      | prim p os =>
        split at h
        · next cap heq =>
          cases heq; cases h
          obtain ⟨w, ws, hw, hws, hpr⟩ := hok
          cases hcap : cap.val ρ' with
          | none => simp [List.mapM_cons, hcap] at hws
          | some wcap =>
            simp [List.mapM_cons, hcap] at hws
            subst hws
            rw [primResult_arr] at hpr
            simp only [Src.ArrOp.eval, modelOf] at hpr
            cases hnat : Val.asNat wcap with
            | none => simp [hnat] at hpr
            | some _ =>
              simp only [hnat, Result.ok.injEq] at hpr
              subst hpr
              exact ⟨[], hw, rfl⟩
        · next xs heq =>
          cases heq
          cases hnil : Q.known.listNil with
          | none => simp [hnil] at h
          | some nilK =>
            cases hcons : Q.known.listCons with
            | none => simp [hnil, hcons] at h
            | some consK =>
              simp only [hnil, hcons] at h
              split at h
              · next hguards =>
                simp only [Bool.and_eq_true] at hguards
                obtain ⟨⟨⟨hnz, hns⟩, hcz⟩, hcs⟩ := hguards
                obtain ⟨w, ws, hw, hws, hpr⟩ := hok
                obtain ⟨wxs, vs, hwxs, hvs, hasl⟩ :=
                  knownListElems_sound hf hnz hns hcz hcs h
                simp [List.mapM_cons, hwxs] at hws
                subst hws
                rw [primResult_arr] at hpr
                simp only [Src.ArrOp.eval, modelOf, hnil, hcons, hasl, Result.ok.injEq] at hpr
                subst hpr
                exact ⟨vs, hw, hvs⟩
              · cases h
        · cases h
      | ctor _ _ | succ _ | glob _ | pap _ _ => cases h

private theorem list_mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {a : α},
      xs.mapM f = some ys → xs[i]? = some a →
      ∃ b, f a = some b ∧ ys[i]? = some b
  | [], _, _, _, _, hi => by simp at hi
  | x :: xs, ys, i, a, hmap, hi => by
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at hmap
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hxs] at hmap
      | some bs =>
        simp [List.mapM_cons, hx, hxs] at hmap
        subst hmap
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨b, hx, rfl⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact list_mapM_getElem? hxs hi

private theorem list_mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hxs] at h
      | some bs =>
        simp [List.mapM_cons, hx, hxs] at h
        subst h
        simp [list_mapM_length hxs]

private theorem foldArr_sound {facts : Src.NatMap Fact} {ρ' : List Val}
    (hf : FactsOk Q Valid facts ρ') {p : Lam.Prim} {os : List Opd} {ws : List Val}
    (hws : os.mapM (·.val ρ') = some ws) {o : Opd}
    (h : Walk.foldArr Q.known facts p os = some o) :
    ∃ w, o.val ρ' = some w ∧ primResult Q.known p ws = .ok w := by
  unfold Walk.foldArr at h
  split at h
  · next a =>
    cases ha : Walk.knownArrElems Q.known facts a with
    | none => simp [ha] at h
    | some es =>
      simp only [ha, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨vs, hwa, hvs⟩ := knownArrElems_sound hf ha
      simp [List.mapM_cons, hwa] at hws
      subst hws
      have hlen := list_mapM_length hvs
      refine ⟨.lit (.nat es.length), rfl, ?_⟩
      rw [primResult_arr]
      simp [Src.ArrOp.eval, modelOf, Val.asArr, hlen]
  · next a i =>
    cases ha : Walk.knownArrElems Q.known facts a with
    | none => simp [ha] at h
    | some es =>
      simp only [ha, Option.bind_some] at h
      obtain ⟨vs, hwa, hvs⟩ := knownArrElems_sound hf ha
      have hi_val : (Opd.lit (.nat i)).val ρ' = some (.lit (.nat i)) := rfl
      simp [List.mapM_cons, hwa, hi_val] at hws
      subst hws
      obtain ⟨b, hb, hget⟩ := list_mapM_getElem? hvs h
      refine ⟨b, hb, ?_⟩
      rw [primResult_arr]
      simp [Src.ArrOp.eval, modelOf, Val.asArr, Val.asNat, hget]
  · cases h

private theorem foldArr_of_not_arr {K : Lam.Known} {facts : Src.NatMap Fact}
    {p : Lam.Prim} {os : List Opd} (h : p.isArr = false) :
    Walk.foldArr K facts p os = none := by
  cases p <;> simp [Lam.Prim.isArr] at h <;> rfl

private theorem knownPrim_sound {facts : Src.NatMap Fact} {ρ' : List Val}
    (hf : FactsOk Q Valid facts ρ') {p : Lam.Prim} {os : List Opd} {ws : List Val}
    (hws : os.mapM (·.val ρ') = some ws) :
    ∀ {d : Nat} {o : Opd}, Walk.knownPrim facts p os d = some o →
      ∃ w, o.val ρ' = some w ∧ primResult Q.known p ws = .ok w
  | 0, _, h => by simp [Walk.knownPrim] at h
  | l + 1, o, h => by
    simp only [Walk.knownPrim] at h
    cases hl : facts.get? l with
    | none => rw [hl] at h; exact knownPrim_sound hf hws h
    | some f =>
      rw [hl] at h
      have hok := hf l f hl
      cases f with
      | prim p' os' =>
        dsimp only at h
        split at h
        · next hhit =>
          simp only [decide_eq_true_eq] at hhit
          obtain ⟨rfl, rfl⟩ := hhit
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨w, ws', hw, hws', hpr⟩ := hok
          rw [hws] at hws'; cases hws'
          exact ⟨w, hw, hpr⟩
        · exact knownPrim_sound hf hws h
      | succ y =>
        dsimp only at h
        split at h
        · next hhit =>
          simp only [decide_eq_true_eq] at hhit
          obtain ⟨rfl, rfl⟩ := hhit
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨m, hw, hy⟩ := hok
          have h1 : (Opd.lit (.nat 1)).val ρ' = some (.lit (.nat 1)) := rfl
          have hws' : ws = [.lit (.nat m), .lit (.nat 1)] := by
            simp [List.mapM_cons, hy, h1] at hws; exact hws.symm
          subst hws'
          exact ⟨.lit (.nat (m + 1)), hw, rfl⟩
        · exact knownPrim_sound hf hws h
      | ctor _ _ | glob _ | pap _ _ => exact knownPrim_sound hf hws h

/-- `succBle`'s `natBlt` has the result of the `natBle` it replaces (`y + 1 ≤ m ↔ y < m`). -/
theorem succBle_sound {facts : Src.NatMap Fact} {ρ' : List Val}
    (hf : FactsOk Q Valid facts ρ') {p : Lam.Prim} {os os' : List Opd} {ws : List Val}
    (hws : os.mapM (·.val ρ') = some ws) (h : Walk.succBle facts p os = some os') :
    ∃ ws', os'.mapM (·.val ρ') = some ws' ∧
      primResult Q.known .natBlt ws' = primResult Q.known p ws := by
  unfold Walk.succBle at h
  split at h
  · next l m =>
    split at h
    · next y hl =>
      cases h
      obtain ⟨n, hx, hy⟩ := hf l _ hl
      cases hm : m.val ρ' with
      | none => simp [List.mapM_cons, hx, hm] at hws
      | some wm =>
        have hws' : ws = [.lit (.nat (n + 1)), wm] := by
          simp [List.mapM_cons, hx, hm] at hws; exact hws.symm
        subst hws'
        refine ⟨[.lit (.nat n), wm], by simp [List.mapM_cons, hy, hm], ?_⟩
        cases wm
        case lit l' =>
          cases l'
          case nat b =>
            have hsem : Lam.Prim.sem .natBlt [n, b] = Lam.Prim.sem .natBle [n + 1, b] := by
              simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Nat.lt_iff_add_one_le]
            simp only [primResult, natArgs, Option.map_some, arrResult_of_not_arr (p := .natBlt) rfl,
              arrResult_of_not_arr (p := .natBle) rfl]
            rw [hsem]
          all_goals simp [primResult, natArgs, arrResult_of_not_arr (p := .natBlt) rfl,
            arrResult_of_not_arr (p := .natBle) rfl]
        all_goals simp [primResult, natArgs, arrResult_of_not_arr (p := .natBlt) rfl,
          arrResult_of_not_arr (p := .natBle) rfl]
    · cases h
  · cases h

theorem walkBind_prim (hctx : Ctx P Q Valid Xc n) (hW : WalkAt P Q Valid Xc n fuel) {C : Cfg} {env : Walk.Env}
    {here : Here} {c : Ixon.V3.LetMode} {p : Lam.Prim} {as : List Atom} {body : Exp} {k : Kont}
    {out : Exp} {s s' : Fires}
    (h : (Walk.walkBind C (fuel + 1) env here c (.prim p as) body k).run s = .ok (out, s')) :
    ExpSim P Q Valid Xc n C out env here k (.bind c (.prim p as) body) := by
  intro ρ J ρ' J' live jlive SK hV henv hJ hd hdj hf hnd hk
  rw [Walk.walkBind] at h
  dsimp only at h
  obtain ⟨os, s1, h1, h2⟩ := Walk.run_bind_ok h
  try dsimp only at h2
  obtain ⟨rfl, vs, ws, hvs, hws, hvws⟩ := resolveList_rel' henv h1 fun i hi => by
    simpa [Bind.occ] using hnd.bind_rhs i hi
  have hK : C.prog.known = P.known := hctx.vknown hV
  have hsrc : ∀ k, evalBind P k ρ (.prim p as) = primResult P.known p vs := fun k => by
    rw [evalBind_prim, hvs]; rfl
  cases hpa : p.isArr
  case true =>
    -- an array primitive: never folded; kept when dead and trapping; its result on the walk's
    -- related arguments is related by parametricity (`Src.ArrOp.eval_refines` at `WV`)
    obtain ⟨op, rfl⟩ := Lam.Prim.isArr_eq_true hpa
    have hR := Src.ArrOp.eval_refines (structural.toBase.modelRel P.known) op (pw_of hvws).toForall2
    have hsrcA : ∀ k, evalBind P k ρ (.prim (.arr op) as) = op.eval (modelOf P.known) vs := fun k => by
      rw [hsrc, primResult_arr]
    have htgtA : ∀ k, evalBind Q k ρ' (.prim (.arr op) (Walk.atoms here.d os)) = op.eval (modelOf P.known) ws := by
      intro k
      rw [evalBind_prim, hd, Walk.atoms, opds_eval hws]
      simp only [Result.ofOption, Result.bind_ok, primResult_arr, hctx.known]
    split at h2
    · next m0 hfold =>
      exfalso
      split at hfold
      · obtain ⟨_, _, hsem⟩ := fold_some hfold; simp at hsem
      · cases hfold
    · next bv hfold =>
      exfalso
      split at hfold
      · obtain ⟨_, _, hsem⟩ := fold_some hfold; simp at hsem
      · cases hfold
    · split at h2
      · next o hkp =>
        have hkp' : (Walk.foldArr Q.known here.facts (.arr op) os).orElse
            (fun _ => Walk.knownPrim here.facts (.arr op) os here.d) = some o := by
          split at hkp
          · rw [hK, ← hctx.known] at hkp; exact hkp
          · cases hkp
        obtain ⟨w, hw, hpr⟩ : ∃ w, o.val ρ' = some w ∧ primResult Q.known (.arr op) ws = .ok w := by
          cases hfa : Walk.foldArr Q.known here.facts (.arr op) os with
          | some o' =>
            simp [Option.orElse, hfa] at hkp'
            subst hkp'
            exact foldArr_sound hf hws hfa
          | none =>
            simp [Option.orElse, hfa] at hkp'
            exact knownPrim_sound hf hws hkp'
        rw [primResult_arr, hctx.known] at hpr
        rw [hpr] at hR
        refine skip_sim hW (run_fire_then h2) (hctx.push hV) henv hJ hd hdj hf hnd hk ?_
        generalize hs : op.eval (modelOf P.known) vs = s at hR
        cases hR with
        | ok hvw => exact .inr ⟨_, fun k => by rw [hsrcA, hs], .inl (.opd hw hvw)⟩
        | stuck => exact .inl fun k => by rw [hsrcA, hs]
      · split at h2
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          refine skip_sim hW (run_fire_then h2) (hctx.push hV) henv hJ hd hdj hf hnd hk ?_
          rcases Src.ArrOp.eval_pure hc.2 (modelOf P.known) vs with hst | ⟨u, hu⟩
          · exact .inl fun k => by rw [hsrcA, hst]
          · exact .inr ⟨u, fun k => by rw [hsrcA, hu], .inr ⟨rfl, hc.1.2⟩⟩
        · split at h2
          · next os' hsb =>
            exfalso
            split at hsb
            · simp [Walk.succBle] at hsb
            · cases hsb
          · obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok h2
            obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
            refine emit_sim hctx hW h3 hV henv hJ hd hdj hnd hk ?_
            have hpf : Walk.primFact (.arr op) os = .prim (.arr op) os := rfl
            refine (SimUpTo.of_refines (refines_and_tgt hR fun w hw => ?_)
              (Src.ArrOp.eval_ne_timeout _ _ _)).congr (fun k => hsrcA k) (fun k => htgtA k)
            rw [hpf]
            exact hf.insert' hd ⟨w, ws, lvl_top hd w, opds_suffix (List.suffix_cons _ _) hws, by
              rw [primResult_arr, hctx.known]; exact hw⟩
  have hnat : natArgs ws = natArgs vs := Rel.natArgs_rel structural.toBase (pw_of hvws)
  have htgt : ∀ k, evalBind Q k ρ' (.prim p (Walk.atoms here.d os)) = primResult P.known p vs := by
    intro k
    rw [evalBind_prim, hd, Walk.atoms, opds_eval hws]
    simp only [Result.ofOption, Result.bind_ok]
    rw [hctx.known]; unfold primResult; simp only [arrResult_of_not_arr hpa]; rw [hnat]
  have hdead : ∀ {e : Exp} {s0 s0' : Fires}, body.occ 0 = 0 →
      (Walk.walk C fuel { σ := .opd .box :: env.σ, jσ := env.jσ } here body k).run s0 = .ok (e, s0') →
      SimUpTo (WV Q Valid Xc) n (fun k => (eval P k ρ J (.bind c (.prim p as) body)).bind (SK · k))
        (fun k => eval Q k ρ' J' e) := by
    intro e s0 s0' hocc he
    refine skip_sim hW he (hctx.push hV) henv hJ hd hdj hf hnd hk ?_
    rcases primResult_cases P.known p hpa vs with hst | ⟨u, hu, _⟩
    · exact .inl fun k => by rw [hsrc, hst]
    · exact .inr ⟨u, fun k => by rw [hsrc, hu], .inr ⟨rfl, hocc⟩⟩
  have hemit : ∀ {e : Exp} {s0 s0' : Fires} {facts' : Src.NatMap Fact},
      (Walk.walk C fuel { σ := .opd (.lvl here.d) :: env.σ, jσ := env.jσ }
        { d := here.d + 1, dj := here.dj, facts := facts', lvl := here.lvl } body k).run s0 = .ok (e, s0') →
      (∀ u, primResult P.known p vs = .ok u → FactsOk Q Valid facts' (u :: ρ')) →
      SimUpTo (WV Q Valid Xc) n (fun k => (eval P k ρ J (.bind c (.prim p as) body)).bind (SK · k))
        (fun k => eval Q k ρ' J' (.bind c (.prim p (Walk.atoms here.d os)) e)) := by
    intro e s0 s0' facts' he hfacts
    refine emit_sim hctx hW he hV henv hJ hd hdj hnd hk ?_
    rcases primResult_cases P.known p hpa vs with hst | ⟨u, hu, hlu⟩
    · exact (SimUpTo.stuck _).congr (fun k => by rw [hsrc, hst]) (fun _ => rfl)
    · exact (SimUpTo.ok ⟨WV.lit_or_con hlu, hfacts u hu⟩).congr (fun k => by rw [hsrc, hu])
        (fun k => by rw [htgt, hu])
  -- `natBle [x, m]` emitted as `natBlt [y, m]` where `x = y + 1` is known (`succBle`)
  have hemitBlt : ∀ {os' : List Opd} {e : Exp} {s0 s0' : Fires} {facts' : Src.NatMap Fact},
      Walk.succBle here.facts p os = some os' →
      (Walk.walk C fuel { σ := .opd (.lvl here.d) :: env.σ, jσ := env.jσ }
        { d := here.d + 1, dj := here.dj, facts := facts', lvl := here.lvl } body k).run s0 = .ok (e, s0') →
      (∀ u, primResult P.known p vs = .ok u → FactsOk Q Valid facts' (u :: ρ')) →
      SimUpTo (WV Q Valid Xc) n (fun k => (eval P k ρ J (.bind c (.prim p as) body)).bind (SK · k))
        (fun k => eval Q k ρ' J' (.bind c (.prim .natBlt (Walk.atoms here.d os')) e)) := by
    intro os' e s0 s0' facts' hsb he hfacts
    obtain ⟨ws', hws', hpr⟩ := succBle_sound hf hws hsb
    have htgt' : ∀ k, evalBind Q k ρ' (.prim .natBlt (Walk.atoms here.d os')) =
        primResult P.known p vs := by
      intro k
      rw [evalBind_prim, hd, Walk.atoms, opds_eval hws']
      simp only [Result.ofOption, Result.bind_ok]
      rw [hpr, hctx.known]; unfold primResult; simp only [arrResult_of_not_arr hpa]; rw [hnat]
    refine emit_sim hctx hW he hV henv hJ hd hdj hnd hk ?_
    rcases primResult_cases P.known p hpa vs with hst | ⟨u, hu, hlu⟩
    · exact (SimUpTo.stuck _).congr (fun k => by rw [hsrc, hst]) (fun _ => rfl)
    · exact (SimUpTo.ok ⟨WV.lit_or_con hlu, hfacts u hu⟩).congr (fun k => by rw [hsrc, hu])
        (fun k => by rw [htgt', hu])
  -- the fact `y + 1` about a kept `natAdd [y, 1]`
  have hsucc : ∀ (y : Opd) (u : Val), p = .natAdd → os = [y, .lit (.nat 1)] →
      primResult P.known p vs = .ok u → FactOk Q Valid (u :: ρ') here.d (.succ y) := by
    intro y u hp hos hu
    subst hp hos
    obtain ⟨wy, hwy, rfl⟩ : ∃ wy, y.val ρ' = some wy ∧ ws = [wy, .lit (.nat 1)] := by
      cases hy : y.val ρ' with
      | none => simp [List.mapM_cons, hy] at hws
      | some wy =>
        have h1 : (Opd.lit (.nat 1)).val ρ' = some (.lit (.nat 1)) := rfl
        exact ⟨wy, rfl, by simp [List.mapM_cons, hy, h1] at hws; exact hws.symm⟩
    obtain ⟨vy, v1, rfl, hvy, hv1⟩ : ∃ vy v1, vs = [vy, v1] ∧ WV Q Valid Xc vy wy ∧ WV Q Valid Xc v1 (.lit (.nat 1)) := by
      cases hvws with
      | cons h1 hrest => cases hrest with
        | cons h2 hrest2 => cases hrest2; exact ⟨_, _, rfl, h1, h2⟩
    cases hv1
    unfold primResult at hu
    simp only [arrResult_of_not_arr hpa] at hu
    cases vy with
    | lit l =>
      cases l with
      | nat m =>
        cases hvy
        simp only [natArgs, Option.map_some] at hu
        simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hu
        cases hu
        exact ⟨m, lvl_top hd _, Opd.val_suffix (List.suffix_cons _ _) hwy⟩
      | str _ => simp [natArgs] at hu
    | clos => simp [natArgs] at hu
    | con => simp [natArgs] at hu
    | box => simp [natArgs] at hu
  have hsuccFacts : ∀ u, primResult P.known p vs = .ok u →
      FactsOk Q Valid (here.facts.insert here.d (Walk.primFact p os)) (u :: ρ') := by
    intro u hu
    refine hf.insert' hd ?_
    have hsucc' : ∀ y, p = .natAdd → os = [y, .lit (.nat 1)] → FactOk Q Valid (u :: ρ') here.d (.succ y) :=
      fun y hp hos => hsucc y u hp hos hu
    have hprim : FactOk Q Valid (u :: ρ') here.d (.prim p os) :=
      ⟨u, ws, lvl_top hd u, opds_suffix (List.suffix_cons _ _) hws, by
        rw [hctx.known]; unfold primResult at hu ⊢; simp only [arrResult_of_not_arr hpa] at hu ⊢
        rw [hnat]; exact hu⟩
    revert hsucc' hprim
    unfold Walk.primFact
    generalize p = p', os = os'
    intro hsucc' hprim
    split
    · next y => exact hsucc' y rfl rfl
    · exact hprim
  split at h2
  · -- folded to a literal
    next m0 hfold =>
    split at hfold
    · obtain ⟨ns, hlits, hsem⟩ := fold_some hfold
      have hna := fold_lits hlits hws
      rw [hnat] at hna
      refine skip_sim hW (run_fire_then h2) (hctx.push hV) henv hJ hd hdj hf hnd hk
        (.inr ⟨.lit (.nat m0), fun k => ?_, .inl (.opd rfl .lit)⟩)
      rw [hsrc]; unfold primResult; rw [hna]; dsimp only; rw [hsem]
    · cases hfold
  · -- folded to a `Bool`
    next bv hfold =>
    have hfold' : Walk.fold p os = some (.bool bv) := by
      split at hfold
      · exact hfold
      · cases hfold
    obtain ⟨ns, hlits, hsem⟩ := fold_some hfold'
    have hna := fold_lits hlits hws
    rw [hnat] at hna
    split at h2
    · next key hkey =>
      have hu : primResult P.known p vs = .ok (.con key []) := by
        unfold primResult; rw [hna]; dsimp only; rw [hsem]; dsimp only; rw [← hK, hkey]
      have h2' := run_fire_then h2
      split at h2'
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact skip_sim hW h2' (hctx.push hV) henv hJ hd hdj hf hnd hk
          (.inr ⟨_, fun k => by rw [hsrc, hu], .inr ⟨rfl, hc.2⟩⟩)
      · obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok h2'
        obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
        refine emit_sim hctx hW h3 hV henv hJ hd hdj hnd hk ?_
        refine (SimUpTo.ok ⟨.con .nil, hf.insert' hd ⟨_, [], lvl_top hd _, rfl, rfl⟩⟩).congr
          (fun k => by rw [hsrc, hu]) (fun k => ?_)
        rw [evalBind_con]; rfl
    · obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok h2
      obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
      exact hemit h3 hsuccFacts
  · -- not folded
    split at h2
    · next o hkp =>
      have hkp' : Walk.knownPrim here.facts p os here.d = some o := by
        split at hkp
        · simp [foldArr_of_not_arr hpa, Option.orElse] at hkp; exact hkp
        · cases hkp
      obtain ⟨w, hw, hpr⟩ := knownPrim_sound hf hws hkp'
      have hprP : primResult P.known p vs = .ok w := by
        rw [← hctx.known]; unfold primResult; simp only [arrResult_of_not_arr hpa]; rw [← hnat]
        unfold primResult at hpr; simp only [arrResult_of_not_arr hpa] at hpr; exact hpr
      rcases primResult_cases P.known p hpa vs with hst | ⟨u, hu, hlu⟩
      · rw [hprP] at hst; cases hst
      · rw [hprP] at hu; cases hu
        exact skip_sim hW (run_fire_then h2) (hctx.push hV) henv hJ hd hdj hf hnd hk
          (.inr ⟨w, fun k => by rw [hsrc, hprP], .inl (.opd hw (WV.lit_or_con hlu))⟩)
    · split at h2
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        exact hdead hc.1.2 (run_fire_then h2)
      · split at h2
        · next os' hsb =>
          have hsb' : Walk.succBle here.facts p os = some os' := by
            split at hsb
            · exact hsb
            · cases hsb
          obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok (run_fire_then h2)
          obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
          exact hemitBlt hsb' h3 hsuccFacts
        · obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok h2
          obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
          exact hemit h3 hsuccFacts

theorem walkBind_fn (hctx : Ctx P Q Valid Xc n) (hW : WalkAt P Q Valid Xc n fuel) {C : Cfg} {env : Walk.Env}
    {here : Here} {c : Ixon.V3.LetMode} {ps : List Ixon.V3.BinderMode} {fb : Exp} {body : Exp}
    {k : Kont} {out : Exp} {s s' : Fires}
    (h : (Walk.walkBind C (fuel + 1) env here c (.fn ps fb) body k).run s = .ok (out, s')) :
    ExpSim P Q Valid Xc n C out env here k (.bind c (.fn ps fb) body) := by
  intro ρ J ρ' J' live jlive SK hV henv hJ hd hdj hf hnd hk
  rw [Walk.walkBind] at h
  dsimp only at h
  have hndfb := NoDead.fn_body (hnd.bind_rhs)
  have hpure : ∀ (ent : Ent), (ps ≠ [] → WEnt Q Valid Xc C ent (.clos ρ ps.length fb []) ρ' ∨
      (ent = .opd .box ∧ body.occ 0 = 0)) →
      (∀ k, evalBind P k ρ (.fn ps fb) = .stuck) ∨ ∃ u, (∀ k, evalBind P k ρ (.fn ps fb) = .ok u) ∧
        (WEnt Q Valid Xc C ent u ρ' ∨ (ent = .opd .box ∧ body.occ 0 = 0)) := by
    intro ent hent
    by_cases hps : ps = []
    · subst hps; exact .inl fun k => evalBind_fn_nil P k ρ fb
    · exact .inr ⟨_, fun k => evalBind_fn P k ρ ps fb hps, hent hps⟩
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact skip_sim hW (run_fire_then h) (hctx.push hV) henv hJ hd hdj hf hnd hk (hpure _ fun _ => .inr ⟨rfl, hc.2⟩)
  · split at h
    · -- moved to its applications, under a fresh entry number
      obtain ⟨_, _, -, h⟩ := Walk.run_bind_ok h
      exact skip_sim hW h (hctx.push hV) henv hJ hd hdj hf hnd hk
        (hpure _ fun hps => .inl (.fn henv hndfb (List.length_pos_iff.2 hps) (hctx.ext hV)))
    · obtain ⟨fb', s1, h1, h2⟩ := Walk.run_bind_ok h
      by_cases hps : ps = []
      · subst hps
        exact (SimUpTo.stuck _).congr (fun k => by rw [eval_bind, evalBind_fn_nil]; rfl) (fun _ => rfl)
      have hpos : 0 < ps.length := List.length_pos_iff.2 hps
      rw [hd] at h1
      have hwv : WV Q Valid Xc (.clos ρ ps.length fb []) (.clos ρ' ps.length fb' []) :=
        .walkc (σP := Walk.entsOf (paramOpds ρ'.length ps.length)) (got := []) (got' := [])
          (oOf := fun _ => .box) (wOf := fun _ => .box) hV h1 henv hf hndfb
          (by simp [Walk.entsOf, paramOpds_length]) (Nat.le_refl _) (by simp) (by simpa using hpos)
          (by simp) (fun p hp => by omega) (fun p v hp => by omega)
          (fun p _ hp2 => by
            simp only [Walk.entsOf, List.getElem?_map, paramOpds_get _ _ hp2, Option.map_some]
            simp)
          (fun p v w _ _ hv => by simp at hv)
      split at h2
      · obtain ⟨id, s1a, -, h2⟩ := Walk.run_bind_ok h2
        obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok h2
        obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
        have hsuf : ρ' <:+ (.clos ρ' ps.length fb' []) :: ρ' := List.suffix_cons _ _
        refine (SimUpTo.bind (d := fun v k => (eval P k (v :: ρ) J body).bind (SK · k))
          (evalBind_mono Q ρ' (.fn ps fb')) (fun w => eval_mono Q (w :: ρ') J' e)
          ((SimUpTo.ok (R := fun v w => v = .clos ρ ps.length fb [] ∧ w = .clos ρ' ps.length fb' [])
            ⟨rfl, rfl⟩).congr
            (fun k => evalBind_fn P k ρ ps fb hps) (fun k => evalBind_fn Q k ρ' ps fb' hps))
          fun v w hvw => ?_).congr (fun k => by rw [eval_bind, bind_assoc'])
            (fun k => eval_bind Q k ρ' J' c (.fn ps fb') e)
        obtain ⟨rfl, rfl⟩ := hvw
        exact hW.walk h3 (_ :: ρ) J (_ :: ρ') J' (true :: live) jlive SK
          (hctx.vsuffix hV (List.suffix_cons _ _) hsuf)
          (.live (.fnEmit (henv.suffix hsuf) hndfb hpos (fun ρ'' h => hctx.ext hV ρ'' (hsuf.trans h))
            (by rw [hd]; exact Opd.val_lvl_top ρ' _) hwv)
            (henv.suffix hsuf))
          (hJ.suffixK hsuf (List.suffix_refl _)) (by simp [hd]) hdj (hf.push _)
          (hnd.bind_body true fun e => nomatch e) (hk.suffix hsuf (List.suffix_refl _))
      · obtain ⟨e, s2, h3, h4⟩ := Walk.run_bind_ok h2
        obtain ⟨rfl, rfl⟩ := Walk.run_pure_ok h4
        refine emit_sim hctx hW h3 hV henv hJ hd hdj hnd hk ?_
        exact (SimUpTo.ok ⟨hwv, hf.push _⟩).congr (fun k => evalBind_fn P k ρ ps fb hps)
          (fun k => evalBind_fn Q k ρ' ps fb' hps)

end IxCC.Anf.WalkProof
