import IxVM_A_Refinement.Ordinary.ClassicalOps
import IxCK.Kernel.Verify.Inductives.NfMemberFree
import IxCK.Kernel.Verify.Inductives.NestScope
import IxCK.Kernel.Verify.Inductives.NestContInv
import IxCK.Kernel.Verify.EnvBound
import IxCK.Kernel.Verify.InferLemmas

/-! # Positivity, class reading, seeds, and member-freeness over `oracleOps`

Constructs the `.ok` results for the middle stages of `Ix.Kernel.Semantics.DeclBlockRunJ rulesJ`:
1. `blockNestCtx`
2. `checkBlockClassesAt`
3. `checkBlockPositivityAt`
4. `nestSeedsAt` (and `classSeeds`)
5. `Inductives.Gate.memberFree`
-/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

/-- Classical semantic level equivalence check: returns `.ok true` iff `l` and `r` evaluate to the
same natural number under every level valuation `φ`. -/
noncomputable def semanticEqLvl (l r : Level) : CheckM .anon Bool :=
  open Classical in
  .ok (decide (∀ φ : LevelParam → Nat, Level.eval φ l = Level.eval φ r))

theorem semanticEqLvl_sound : EqLvlSound (md := .anon) semanticEqLvl := by
  intro l r h
  classical
  unfold semanticEqLvl at h
  exact of_decide_eq_true (Except.ok.inj h)

theorem semanticEqLvl_ok_true {l r : Level}
    (h : ∀ φ : LevelParam → Nat, Level.eval φ l = Level.eval φ r) :
    semanticEqLvl l r = .ok true := by
  classical
  simp [semanticEqLvl, h]

/-! ## Section 1: Oracle existence and telescope helpers -/

theorem oracleOps_annotate_exists {T : OracleTables} {env : Env .anon} {d : Nat} {e : Expr .anon}
    (h : ∃ e', rulesJ.annot env d e e') :
    ∃ e', (oracleOps T).annotate env d e = .ok e' := by
  unfold oracleOps
  dsimp only
  cases ha : T.ann env d e with
  | some a => exact ⟨a, rfl⟩
  | none =>
    classical
    exact ⟨Classical.choose h, dite_eq_left h⟩

theorem oracleOps_inferType_exists {T : OracleTables} {env : Env .anon} {d : Nat} {e : Expr .anon}
    (h : ∃ t, rulesJ.infer env d e t) :
    ∃ t, (oracleOps T).inferType env d e = .ok t := by
  unfold oracleOps
  dsimp only
  cases hi : T.inf env d e with
  | some a => exact ⟨a, rfl⟩
  | none =>
    classical
    exact ⟨Classical.choose h, dite_eq_left h⟩

theorem oracleOps_ensureSort_exists {T : OracleTables} {env : Env .anon} {d : Nat} {t : Expr .anon}
    (h : ∃ u, rulesJ.sort env d t u) :
    ∃ u, (oracleOps T).ensureSort env d t = .ok u := by
  unfold oracleOps
  dsimp only
  cases hs : T.srt env d t with
  | some a => exact ⟨a, rfl⟩
  | none =>
    classical
    exact ⟨Classical.choose h, dite_eq_left h⟩

theorem oracleOps_whnf_exists {T : OracleTables} {env : Env .anon} {d : Nat} {e : Expr .anon}
    (h : ∃ w, rulesJ.whnf env d e w) :
    ∃ w, (oracleOps T).whnf env d e = .ok w := by
  unfold oracleOps
  dsimp only
  cases hw : T.wh env d e with
  | some a => exact ⟨a, rfl⟩
  | none =>
    classical
    exact ⟨Classical.choose h, dite_eq_left h⟩

private theorem stripPis_instantiate1 :
    ∀ {n : Nat} {e v : Expr .anon} {k : Nat} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis n = some (bs, body) →
      ∃ bs' body', (e.instantiate1 v k).stripPis n = some (bs', body')
  | 0, _, _, _, _, _, _ => ⟨[], _, rfl⟩
  | n + 1, .forallE dom b bm, v, k, bs, body, h => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis n with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs', body', ih⟩ := stripPis_instantiate1 (v := v) (k := k + 1) hs
      exact ⟨(dom.instantiate1 v k, bm) :: bs', body', by simp [Expr.instantiate1, Expr.stripPis, ih]⟩
  | _ + 1, .bvar _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .fvar _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .sort _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .const _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .app _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lam _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lit _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

private theorem stripPis_abstract1 :
    ∀ {n : Nat} {e : Expr .anon} {i k : Nat} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis n = some (bs, body) →
      ∃ bs' body', (e.abstract1 i k).stripPis n = some (bs', body')
  | 0, _, _, _, _, _, _ => ⟨[], _, rfl⟩
  | n + 1, .forallE dom b bm, i, k, bs, body, h => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis n with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs', body', ih⟩ := stripPis_abstract1 (i := i) (k := k + 1) hs
      exact ⟨(dom.abstract1 i k, bm) :: bs', body', by simp [Expr.abstract1, Expr.stripPis, ih]⟩
  | _ + 1, .bvar _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .fvar _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .sort _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .const _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .app _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lam _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lit _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

theorem openPisAtFvars_isSome_of_stripPis :
    ∀ {n d : Nat} {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis n = some (bs, body) →
      ∃ fvs body', openPisAtFvars n e d = some (fvs, body') ∧ fvs.length = n
  | 0, _, e, _, _, _ => ⟨[], e, rfl, rfl⟩
  | n + 1, d, .forallE dom b bm, bs, body, h => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis n with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs', body', hinst⟩ := stripPis_instantiate1 (v := .fvar d dom) (k := 0) hs
      obtain ⟨fvs, body'', hopen, hlen⟩ := openPisAtFvars_isSome_of_stripPis (d := d + 1) hinst
      exact ⟨.fvar d dom :: fvs, body'', by simp [openPisAtFvars, hopen], by simp [hlen]⟩
  | _ + 1, _, .bvar _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .fvar _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .sort _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .const _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .app _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .lam _ _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .letE _ _ _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .lit _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, _, .proj _ _ _, _, _, h => by simp [Expr.stripPis] at h

theorem instPisWith_isSome_of_stripPis :
    ∀ {ds : List (Expr .anon)} {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis ds.length = some (bs, body) →
      ∃ res, instPisWith ds e = some res
  | [], e, _, _, _ => ⟨e, rfl⟩
  | a :: ds, .forallE _ b _, bs, body, h => by
    simp only [List.length_cons, Expr.stripPis] at h
    cases hs : b.stripPis ds.length with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs', body', hinst⟩ := stripPis_instantiate1 (v := a) (k := 0) hs
      simp only [instPisWith]
      exact instPisWith_isSome_of_stripPis hinst
  | _ :: _, .bvar _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .fvar _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .sort _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .const _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .app _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .lam _ _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .letE _ _ _ _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .lit _, _, _, h => by simp [Expr.stripPis] at h
  | _ :: _, .proj _ _ _, _, _, h => by simp [Expr.stripPis] at h

private theorem stripPis_closeTelescope :
    ∀ (nds : List (Expr .anon × BinderMeta)) (base : Nat) (cur : Expr .anon),
      ∃ bs body, (closeTelescope nds base cur).stripPis nds.length = some (bs, body)
  | [], _, cur => ⟨[], cur, rfl⟩
  | (dom, bm) :: rest, base, cur => by
    obtain ⟨bs, body, ih⟩ := stripPis_closeTelescope rest (base + 1) cur
    obtain ⟨bs', body', habs⟩ := stripPis_abstract1 (i := base) (k := 0) ih
    exact ⟨(dom, bm) :: bs', body', by simp [closeTelescope, Expr.stripPis, habs]⟩

theorem openPisAtFvars_closeTelescope_isSome (nds : List (Expr .anon × BinderMeta)) (base : Nat)
    (cur : Expr .anon) :
    ∃ fvs body',
      openPisAtFvars nds.length (closeTelescope nds base cur) base = some (fvs, body') ∧
      fvs.length = nds.length := by
  obtain ⟨bs, body, hstrip⟩ := stripPis_closeTelescope nds base cur
  exact openPisAtFvars_isSome_of_stripPis hstrip

/-! ## Section 2: `blockNestCtx` -/

private theorem option_mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ y, f x = some y) →
      ∃ ys, xs.mapM f = some ys ∧ ys.length = xs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hlen⟩ := option_mapM_isSome xs (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys], by simp [hlen]⟩

private theorem option_mapM_range_isSome {β : Type} {f : Nat → Option β} (n : Nat)
    (h : ∀ mm < n, ∃ y, f mm = some y) :
    ∃ ys, (List.range n).mapM f = some ys ∧ ys.length = n := by
  obtain ⟨ys, hmap, hlen⟩ := option_mapM_isSome (List.range n) fun mm hmm => h mm (List.mem_range.mp hmm)
  exact ⟨ys, hmap, by simpa using hlen⟩

theorem nestHoles_ok_of_forall {ctx : NestCtx .anon}
    (hmem : ∀ mm < ctx.names.length,
      ∃ cv caps ty,
        ctx.find? (ctx.names.getD mm default) = some (.indInfo cv caps) ∧
        instPisWith ctx.params cv.type = some ty) :
    ∃ holes : List (Expr .anon),
      nestHoles ctx = some holes ∧ holes.length = ctx.names.length := by
  unfold nestHoles
  apply option_mapM_range_isSome
  intro mm hlt
  obtain ⟨cv, caps, ty, hfind, hinst⟩ := hmem mm hlt
  refine ⟨Expr.fvar (ctx.nP + mm) ty, ?_⟩
  rw [hfind]
  dsimp only
  rw [hinst]
  rfl

theorem blockNestCtx_ok
    {p : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {cvTa0 : ConstantVal .anon} {pq : List (Expr .anon) × Expr .anon}
    (hhead : cvTas.head? = some cvTa0)
    (hopen : openPisAtFvars p.nP cvTa0.type 0 = some pq)
    (hmem : ∀ mm < p.memberNames.length,
      ∃ cv caps ty,
        find? (p.memberNames.getD mm default) = some (.indInfo cv caps) ∧
        instPisWith pq.1 cv.type = some ty) :
    ∃ holes : List (Expr .anon),
      blockNestCtx (m := CheckM .anon) p cvTas find? = .ok (p.nestCtx pq.1 find?, holes) ∧
      nestHoles (p.nestCtx pq.1 find?) = some holes ∧
      holes.length = p.memberNames.length := by
  obtain ⟨holes, hholes, hlen⟩ := nestHoles_ok_of_forall (ctx := p.nestCtx pq.1 find?) hmem
  refine ⟨holes, ?_, hholes, hlen⟩
  simp [blockNestCtx, unwrapOr, hhead, hopen, hholes, bind, Except.bind, pure, Except.pure]

/-! ## Section 3: `checkBlockClasses` -/

private theorem except_mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ y, f x = .ok y) →
      ∃ ys, xs.mapM f = .ok ys ∧ ys.length = xs.length ∧
        ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y
  | [], _ => ⟨[], rfl, rfl, fun _ _ h => by simp at h⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hlen, hat⟩ := except_mapM_ok xs (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨y :: ys, ?_, by simp [hlen], ?_⟩
    · simp only [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]
    · intro i a ha
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact ⟨y, rfl, hy⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha ⊢
        exact hat i a ha

theorem classKeyOf_ok {T : OracleTables} {env : Env .anon} {nP : Nat}
    {params : List (Expr .anon)} {k : ClassKey .anon}
    (hscope : ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ nP) = true)
    (hannot : ∀ x ∈ (classKeyCanon params k).ds, ∃ x', rulesJ.annot env nP x x') :
    ∃ ds' : List (Expr .anon),
      classKeyOf (oracleOps T) env nP params k = .ok { classKeyCanon params k with ds := ds' } ∧
      ds'.length = (classKeyCanon params k).ds.length ∧
      ∀ (i : Nat) (x : Expr .anon), (classKeyCanon params k).ds[i]? = some x →
        ∃ x', ds'[i]? = some x' ∧ (oracleOps T).annotate env nP x = .ok x' := by
  obtain ⟨ds', hmap, hlen, hat⟩ := except_mapM_ok (classKeyCanon params k).ds
    (fun x hx => oracleOps_annotate_exists (T := T) (hannot x hx))
  refine ⟨ds', ?_, hlen, hat⟩
  unfold classKeyOf
  simp only [hscope, ↓reduceIte, hmap, bind, Except.bind, pure, Except.pure]

/-- Witness that a checked `ClassKey` resolves as a valid `TargetMajor` and passes
`targetMajorPins` over `oracleOps T` with level equivalence `eqLvl`. -/
inductive ClassMajorOk (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (env₁ : Env .anon) (p : BlockShape .anon)
    (ctorsAs : List (List (ConstantVal .anon × Nat))) (params : List (Expr .anon))
    (key : ClassKey .anon) : Prop where
  | member {t : Nat} {ms : MemberShape .anon} {ctorsA : List (ConstantVal .anon × Nat)}
      (hidx : p.memberNames.findIdx? (· == key.ind) = some t)
      (hms : p.members[t]? = some ms)
      (hctors : ctorsAs[t]? = some ctorsA)
      (hlvls : key.lvls = p.lps.map .param)
      (hds : key.ds.take p.nP = params.take p.nP) :
      ClassMajorOk eqLvl T env₁ p ctorsAs params key
  | outside {nPc : Nat} {ctors : List (ConstantVal .anon × Nat)}
      {cvI : ConstantVal .anon} {capsI : IndCaps .anon} {ty : Expr .anon} {sI : Level}
      (hidx : p.memberNames.findIdx? (· == key.ind) = none)
      (hquot : key.ind ≠ quotName)
      (hctors : targetCtorsOf (mkFEnv env₁) key.ind = some (nPc, ctors))
      (hres : nestCtorsResolved env₁.find? key.ind = true)
      (hlen : (key.ds.take nPc).length = nPc)
      (hscope : ((key.ds.take nPc).all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
      (hnest : ((key.ds.take nPc).any fun x => x.nestOcc p.memberNames 0 0) = true)
      (hfind : env₁.find? key.ind = some (.indInfo cvI capsI))
      (hinst : instPisWith (key.ds.take nPc) (cvI.type.instantiateLevelParams cvI.levelParams key.lvls) = some ty)
      (hsort : ty.piBinders.2 = .sort sI)
      (hequiv : eqLvl sI p.resSort = .ok true)
      (hpinInf : ∀ x ∈ key.ds.take nPc, ∃ t, rulesJ.infer env₁ p.nP x t)
      (happInf : ∃ t, rulesJ.infer env₁ p.nP (Expr.mkAppN (.const key.ind key.lvls) (key.ds.take nPc)) t) :
      ClassMajorOk eqLvl T env₁ p ctorsAs params key

private theorem targetPinTys_ok {T : OracleTables} {env : Env .anon} {d : Nat} :
    ∀ (xs : List (Expr .anon)), (∀ x ∈ xs, ∃ t, rulesJ.infer env d x t) →
      targetPinTys (oracleOps T) env d xs = .ok ()
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨t, ht⟩ := oracleOps_inferType_exists (T := T) (h x List.mem_cons_self)
    have hrest := targetPinTys_ok (T := T) xs (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [targetPinTys, ht, hrest, bind, Except.bind]

theorem targetMajorOf_and_pins_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {key : ClassKey .anon} (hok : ClassMajorOk eqLvl T env₁ p ctorsAs params key) :
    ∃ M : TargetMajor .anon,
      targetMajorOfAt (m := CheckM .anon) eqLvl (mkFEnv env₁) p ctorsAs params params
        (Expr.mkAppN (.const key.ind key.lvls) key.ds) = .ok M ∧
      targetMajorPins (oracleOps T) env₁ p.nP M = .ok () ∧
      M.ind = key.ind ∧
      M.lvls = key.lvls ∧
      M.member = p.memberNames.findIdx? (· == key.ind) := by
  have hfn : (Expr.mkAppN (.const key.ind key.lvls) key.ds).getAppFn = .const key.ind key.lvls := by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : (Expr.mkAppN (.const key.ind key.lvls) key.ds).getAppArgs = key.ds := by
    rw [Expr.getAppArgs_mkAppN]; rfl
  cases hok with
  | @member t ms ctorsA hidx hms hctors hlvls hds =>
    refine ⟨{ ind := key.ind, lvls := key.lvls, ds := params.take p.nP, nPc := p.nP,
              nIdx := ms.nIdx, ctors := ctorsA, member := some t, pfvs := params }, ?_, ?_, rfl, rfl, hidx.symm⟩
    · unfold targetMajorOfAt
      rw [hfn, hargs]
      dsimp only
      rw [hidx]
      simp [unwrapOr, hms, hctors, hlvls, hds, bind, Except.bind, pure, Except.pure]
    · simp [targetMajorPins, pure, Except.pure]
  | @outside nPc ctors cvI capsI ty sI hidx hquot hctors hres hlen hscope hnest hfind hinst hsort hequiv hpinInf happInf =>
    have hfindF : (mkFEnv env₁).find? key.ind = some (.indInfo cvI capsI) := by
      rw [mkFEnv_find?]; exact hfind
    have hresF : nestCtorsResolved (mkFEnv env₁).find? key.ind = true := by
      unfold nestCtorsResolved at hres ⊢
      simpa only [mkFEnv_find?] using hres
    have hquotB : (key.ind == quotName) = false := beq_false_of_ne hquot
    have hpins := targetPinTys_ok (T := T) (key.ds.take nPc) hpinInf
    obtain ⟨tapp, htapp⟩ := oracleOps_inferType_exists (T := T) happInf
    refine ⟨{ ind := key.ind, lvls := key.lvls, ds := key.ds.take nPc, nPc := nPc,
              nIdx := ty.piBinders.1.length, ctors := ctors, member := none, pfvs := params },
            ?_, ?_, rfl, rfl, hidx.symm⟩
    · unfold targetMajorOfAt
      rw [hfn, hargs]
      dsimp only
      rw [hidx]
      simp only [hquotB, Bool.false_eq_true, ↓reduceIte, hctors, hresF, hlen, beq_self_eq_true,
        hscope, Bool.and_self, hnest]
      unfold targetOutsideInst
      rw [hfindF]
      dsimp only
      rw [hinst]
      cases hpb : ty.piBinders with
      | mk ibs res =>
        rw [hpb] at hsort
        dsimp only at hsort
        subst hsort
        simp [hpb, hequiv, bind, Except.bind, pure, Except.pure]
    · simp [targetMajorPins, hpins, htapp, bind, Except.bind, pure, Except.pure]

theorem memberCount_one_of_prefix {k : Nat} {Ms : List (TargetMajor .anon)}
    (hlen : k ≤ Ms.length)
    (hpref : ∀ i < k, (Ms[i]?).map (·.member) = some (some i))
    (hsuff : ∀ M ∈ Ms.drop k, M.member = none) :
    ((List.range k).all fun t => (Ms.filter (·.member == some t)).length == 1) = true := by
  rw [List.all_eq_true]
  intro t ht
  have htk : t < k := List.mem_range.mp ht
  have hsplit : Ms = Ms.take k ++ Ms.drop k := (List.take_append_drop k Ms).symm
  have hdrop : (Ms.drop k).filter (·.member == some t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro M hM
    rw [hsuff M hM]
    simp
  have htake : (Ms.take k).filter (·.member == some t) = [Ms[t]'(Nat.lt_of_lt_of_le htk hlen)] := by
    have htkLen : (Ms.take k).length = k := by simp [Nat.min_eq_left hlen]
    have hidx : ∀ (xs : List (TargetMajor .anon)) (base : Nat),
        (∀ j < xs.length, (xs[j]?).map (·.member) = some (some (base + j))) →
        (xs.filter (·.member == some t)).length = if base ≤ t ∧ t < base + xs.length then 1 else 0 := by
      intro xs
      induction xs with
      | nil =>
        intro base _
        simp
      | cons x xs ih =>
        intro base hbase
        have h0 := hbase 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Nat.add_zero] at h0
        have htail := ih (base + 1) fun j hj => by
          have := hbase (j + 1) (by simp; omega)
          simp only [List.getElem?_cons_succ] at this
          rwa [show base + (j + 1) = (base + 1) + j by omega] at this
        by_cases hEq : base = t
        · subst hEq
          have hcond1 : (x.member == some base) = true := by simp [h0]
          have hcond2 : ¬ (base + 1 ≤ base ∧ base < base + 1 + xs.length) := by omega
          simp [hcond1, htail, hcond2]
        · have hcond1 : (x.member == some t) = false := by
            rw [h0]; simp [hEq]
          simp only [List.filter_cons, hcond1, Bool.false_eq_true, ↓reduceIte, htail]
          by_cases hrange : base + 1 ≤ t ∧ t < base + 1 + xs.length
          · rw [ite_eq_left hrange, ite_eq_left (by simp; omega)]
          · rw [ite_eq_right hrange, ite_eq_right (by simp; omega)]
    have hlen1 := hidx (Ms.take k) 0 fun j hj => by
      have hjk : j < k := by omega
      have hget : (Ms.take k)[j]? = Ms[j]? := List.getElem?_take_of_lt hjk
      rw [hget]
      simpa using hpref j hjk
    have hcond : 0 ≤ t ∧ t < 0 + (Ms.take k).length := by omega
    rw [ite_eq_left hcond] at hlen1
    -- we only need the length = 1, proved below directly
    cases hfilt : (Ms.take k).filter (·.member == some t) with
    | nil => simp [hfilt] at hlen1
    | cons a as =>
      cases as with
      | nil =>
        have haMem : a ∈ (Ms.take k).filter (·.member == some t) := by rw [hfilt]; exact List.mem_cons_self
        obtain ⟨haIn, haEq⟩ := List.mem_filter.mp haMem
        obtain ⟨idx, hidxLt, haGet⟩ := List.getElem_of_mem haIn
        have hidxK : idx < k := by omega
        have hget : (Ms.take k)[idx]? = Ms[idx]? := List.getElem?_take_of_lt hidxK
        have hEqIdx : idx = t := by
          have hp := hpref idx hidxK
          rw [← hget, List.getElem?_eq_getElem hidxLt, haGet] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          have haEq' : a.member = some t := eq_of_beq haEq
          rw [haEq'] at hp
          exact Option.some.inj hp.symm
        subst hEqIdx
        have : a = Ms[idx]'(Nat.lt_of_lt_of_le hidxK hlen) := by
          rw [← haGet, List.getElem_take]
        rw [this]
      | cons b bs => simp [hfilt] at hlen1
  rw [hsplit, List.filter_append, hdrop, List.append_nil, htake]
  rfl

theorem checkBlockClasses_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p : BlockShape .anon}
    {params : List (Expr .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {rd : ClassRead .anon}
    (hread : classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs = some rd)
    (hkeyScope : ∀ k ∈ rd.classes,
      ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hkeyAnnot : ∀ k ∈ rd.classes, ∀ x ∈ (classKeyCanon params k).ds,
      ∃ x', rulesJ.annot env₁ p.nP x x')
    (hmajor : ∀ k ∈ rd.classes, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p.nP) = .ok ds' →
      ClassMajorOk eqLvl T env₁ p ctorsAs params { classKeyCanon params k with ds := ds' })
    (hmembers : ∀ t < p.k,
      (rd.classes.filter fun k => p.memberNames.findIdx? (· == k.ind) == some t).length = 1) :
    ∃ Ms : List (TargetMajor .anon),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv env₁) env₁ p params ctorsAs = .ok (rd, Ms) ∧
      Ms.length = rd.classes.length ∧
      ∀ (i : Nat) (k : ClassKey .anon), rd.classes[i]? = some k →
        ∃ M, Ms[i]? = some M ∧ M.ind = k.ind ∧ M.lvls = k.lvls ∧
          M.member = p.memberNames.findIdx? (· == k.ind) := by
  obtain ⟨keys, hkeys, hkeysLen, hkeysAt⟩ := except_mapM_ok rd.classes fun k hk => by
    obtain ⟨ds', hck, _, _⟩ := classKeyOf_ok (T := T) (hkeyScope k hk) (hkeyAnnot k hk)
    exact ⟨{ classKeyCanon params k with ds := ds' }, hck⟩
  have hkeysMaj : ∀ key ∈ keys, ClassMajorOk eqLvl T env₁ p ctorsAs params key := by
    intro key hkey
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hkey
    have hi' : i < rd.classes.length := by omega
    obtain ⟨key', hkey'Get, hck⟩ := hkeysAt i (rd.classes[i]'hi') (List.getElem?_eq_getElem hi')
    have hkeyEq : key' = key := by
      rw [List.getElem?_eq_getElem hi] at hkey'Get
      exact (Option.some.inj hkey'Get).symm.trans hget
    subst hkeyEq
    unfold classKeyOf at hck
    have hsc := hkeyScope (rd.classes[i]'hi') (List.getElem_mem hi')
    simp only [hsc, ↓reduceIte] at hck
    cases hmap : (classKeyCanon params (rd.classes[i]'hi')).ds.mapM ((oracleOps T).annotate env₁ p.nP) with
    | error e => rw [hmap] at hck; cases hck
    | ok ds' =>
      rw [hmap] at hck
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hck
      subst hck
      exact hmajor (rd.classes[i]'hi') (List.getElem_mem hi') ds' hmap
  have hclassMajors : ∀ (ks : List (ClassKey .anon)),
      (∀ key ∈ ks, ClassMajorOk eqLvl T env₁ p ctorsAs params key) →
      ∃ Ms : List (TargetMajor .anon),
        classMajorsAt eqLvl (oracleOps T) (mkFEnv env₁) p ctorsAs params ks = .ok Ms ∧
        Ms.length = ks.length ∧
        ∀ (i : Nat) (key : ClassKey .anon), ks[i]? = some key →
          ∃ M, Ms[i]? = some M ∧ M.ind = key.ind ∧ M.lvls = key.lvls ∧
            M.member = p.memberNames.findIdx? (· == key.ind) := by
    intro ks
    induction ks with
    | nil => intro _; exact ⟨[], rfl, rfl, fun _ _ h => by simp at h⟩
    | cons key ks ih =>
      intro hks
      obtain ⟨M, hM, hpins, hMind, hMlvls, hMmem⟩ :=
        targetMajorOf_and_pins_ok (hks key List.mem_cons_self)
      obtain ⟨Ms, hMs, hMsLen, hMsAt⟩ := ih fun a ha => hks a (List.mem_cons_of_mem _ ha)
      refine ⟨M :: Ms, ?_, by simp [hMsLen], ?_⟩
      · have hfe : (mkFEnv env₁).env = env₁ := rfl
        simp [classMajorsAt, hM, hfe, hpins, hMs, bind, Except.bind, pure, Except.pure]
      · intro i a ha
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨M, rfl, hMind, hMlvls, hMmem⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact hMsAt i a ha
  obtain ⟨Ms, hMs, hMsLen, hMsAt⟩ := hclassMajors keys hkeysMaj
  have hMsRdAt : ∀ (i : Nat) (k : ClassKey .anon), rd.classes[i]? = some k →
      ∃ M, Ms[i]? = some M ∧ M.ind = k.ind ∧ M.lvls = k.lvls ∧
        M.member = p.memberNames.findIdx? (· == k.ind) := by
    intro i k hk
    obtain ⟨key, hkeyGet, hck⟩ := hkeysAt i k hk
    obtain ⟨M, hMGet, hMind, hMlvls, hMmem⟩ := hMsAt i key hkeyGet
    unfold classKeyOf at hck
    have hsc := hkeyScope k (List.mem_of_getElem? hk)
    simp only [hsc, ↓reduceIte] at hck
    cases hmap : (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p.nP) with
    | error e => rw [hmap] at hck; cases hck
    | ok ds' =>
      rw [hmap] at hck
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hck
      subst hck
      exact ⟨M, hMGet, hMind, hMlvls, hMmem⟩
  have hcount : ((List.range p.k).all fun t => (Ms.filter (·.member == some t)).length == 1) = true := by
    rw [List.all_eq_true]
    intro t ht
    have htk : t < p.k := List.mem_range.mp ht
    have hfilterLen : ∀ (as : List (TargetMajor .anon)) (bs : List (ClassKey .anon)),
        as.length = bs.length →
        (∀ (i : Nat) (a : TargetMajor .anon) (b : ClassKey .anon), as[i]? = some a → bs[i]? = some b →
          a.member = p.memberNames.findIdx? (· == b.ind)) →
        (as.filter (·.member == some t)).length =
          (bs.filter fun k => p.memberNames.findIdx? (· == k.ind) == some t).length := by
      intro as
      induction as with
      | nil =>
        intro bs hlen _
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons a as ih =>
        intro bs hlen hrel
        cases bs with
        | nil => simp at hlen
        | cons b bs =>
          have h0 := hrel 0 a b rfl rfl
          have htail := ih bs (by simpa using hlen) fun i a' b' ha' hb' =>
            hrel (i + 1) a' b' (by simpa using ha') (by simpa using hb')
          by_cases hEq : p.memberNames.findIdx? (· == b.ind) = some t
          · simp [h0, hEq, htail]
          · simp [h0, hEq, htail]
    have hEq := hfilterLen Ms rd.classes (hMsLen.trans hkeysLen) fun i a b ha hb => by
      obtain ⟨M, hM, _, _, hmem⟩ := hMsRdAt i b hb
      have : a = M := Option.some.inj (ha.symm.trans hM)
      subst this
      exact hmem
    rw [hEq, hmembers t htk]
    rfl
  refine ⟨Ms, ?_, hMsLen.trans hkeysLen, hMsRdAt⟩
  unfold checkBlockClassesAt
  simp only [unwrapOr, hread, hkeys, hMs, hcount, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-! ## Section 4: `checkBlockPositivity` and `nestSeeds` -/

theorem nestUniform_ok {ctx : NestCtx .anon} {ctorss : List (List (ConstantVal .anon × Nat))}
    (h : ∀ cs ∈ ctorss, ∀ c ∈ cs, nestUniformOk ctx c.1 = true) :
    nestUniform (m := CheckM .anon) ctx ctorss = .ok () := by
  unfold nestUniform
  have hnone : ctorss.findSome? (·.find? (!nestUniformOk ctx ·.1)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro cs hcs
    rw [List.find?_eq_none]
    intro c hc
    simp [h cs hcs c hc]
  rw [hnone]
  rfl

theorem nestInstType_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {ctx : NestCtx .anon} {hi : Nat} {key : NestKey .anon}
    {cvC : ConstantVal .anon} {capsC : IndCaps .anon} {ty : Expr .anon} {s : Level}
    (hfind : ctx.find? key.cname = some (.indInfo cvC capsC))
    (hlvls : key.lvls.length = cvC.levelParams.length)
    (hstrip : (cvC.type.stripPis key.ds.length).isSome = true)
    (hinst : instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort s)
    (hidxFree : ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP hi) = false)
    (hequiv : eqLvl s ctx.sort = .ok true) :
    nestInstTypeAt (m := CheckM .anon) eqLvl ctx hi key = .ok (ty.piBinders.1.length, ty) := by
  unfold nestInstTypeAt
  simp only [hfind, unwrapOr, hlvls, ↓reduceIte, hstrip, hinst, hsort, hidxFree,
    Bool.false_eq_true, hequiv, bind, Except.bind, pure, Except.pure]

mutual
  /-- Inductive witness that `nestPosAt eqLvl` succeeds at `(fuel, prog, dep, kb, e)` from any
  `NestState` with `st.active = active`, yielding `(k, nf)` and restoring `st.active`. -/
  inductive PosFieldOk (eqLvl : Level → Level → CheckM .anon Bool)
      (ops : CheckerOps .anon (CheckM .anon)) (env : Env .anon) (ctx : NestCtx .anon) :
      Nat → List (NestHole .anon) → List (NestKey .anon) → Nat → Nat → Expr .anon →
      NestFieldKind → Expr .anon → Prop where
    | const {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {dep kb : Nat} {e w : Expr .anon}
        (hwhnf : ops.whnf env dep e = .ok w)
        (hfree : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
        PosFieldOk eqLvl ops env ctx (fuel + 1) prog active dep kb e
          .ordinary (if e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) then w else e)
    | pi {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {dep kb : Nat} {e a b nb : Expr .anon} {bm : BinderMeta} {k : NestFieldKind}
        (hwhnf : ops.whnf env dep e = .ok (.forallE a b bm))
        (hocc : (Expr.forallE a b bm).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
        (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
        (hb : PosFieldOk eqLvl ops env ctx fuel prog active (dep + 1) (kb + 1)
          (b.instantiate1 (.fvar dep a)) k nb) :
        PosFieldOk eqLvl ops env ctx (fuel + 1) prog active dep kb e k (.forallE a (nb.abstract1 dep) bm)
    | holeApp {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {dep kb i : Nat} {e w ty : Expr .anon} {h : NestHole .anon}
        (hwhnf : ops.whnf env dep e = .ok w)
        (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
        (hnotPi : ∀ a b bm, w ≠ .forallE a b bm)
        (hfn : w.getAppFn = .fvar i ty)
        (hhole : nestHoleAt ctx prog i = some h)
        (hargsFree : w.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true)
        (harity : w.getAppArgs.length + h.key.ds.length = nestArity ctx h.key.cname) :
        PosFieldOk eqLvl ops env ctx (fuel + 1) prog active dep kb e
          (if i < ctx.hiAt 0 then (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
           else .inProgress) w
    | contApp {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {dep kb nPc nIdx : Nat} {e w cty : Expr .anon} {n : Key .anon} {us : List Level}
        {ctors : List (ConstantVal .anon × Nat)}
        (hwhnf : ops.whnf env dep e = .ok w)
        (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
        (hnotPi : ∀ a b bm, w ≠ .forallE a b bm)
        (hfn : w.getAppFn = .const n us)
        (hnotMem : ctx.names.contains n = false)
        (hcont : nestContainer ctx n = some (nPc, ctors))
        (hres : nestCtorsResolved ctx.find? n = true)
        (hlen : nPc ≤ w.getAppArgs.length)
        (hidxFree : (w.getAppArgs.drop nPc).all
          (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true)
        (hquot : n ≠ quotName)
        (hparamScope : (w.getAppArgs.take nPc).all
          (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) = true)
        (hinst : nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt prog.length)
          ⟨n, us, w.getAppArgs.take nPc⟩ = .ok (nIdx, cty))
        (hfull : w.getAppArgs.length = nPc + nIdx)
        (hkey : ContKeyOk eqLvl ops env ctx fuel prog active n us (w.getAppArgs.take nPc) nPc cty) :
        PosFieldOk eqLvl ops env ctx (fuel + 1) prog active dep kb e (.nested (kb != 0)) w

  /-- Inductive witness that `nestContKeyAt eqLvl` succeeds on `(n, us, ds)` (whether cached or walked
  as a new frame) from any `NestState` with `st.active = active`. -/
  inductive ContKeyOk (eqLvl : Level → Level → CheckM .anon Bool)
      (ops : CheckerOps .anon (CheckM .anon)) (env : Env .anon) (ctx : NestCtx .anon) :
      Nat → List (NestHole .anon) → List (NestKey .anon) →
      Key .anon → List Level → List (Expr .anon) → Nat → Expr .anon → Prop where
    | mk {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {n : Key .anon} {us : List Level} {ds : List (Expr .anon)} {nPc : Nat} {cty tyInf : Expr .anon}
        {grp : List (Key .anon × Expr .anon)} {ctors : List (ConstantVal .anon × Nat)}
        {outs : List (List NestFieldKind × Expr .anon)}
        (hnotAct : active.contains ⟨n, us, ds⟩ = false)
        (hgrow : nestGrowGroupAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt (nestWalkStack ctx prog ds).length)
          us ds (nestFrameMates ctx n) [(n, cty)] = .ok grp)
        (hinf : ops.inferType env (ctx.hiAt (nestWalkStack ctx prog ds).length)
          (Expr.mkAppN (.const (grp.headD default).1 us) ds) = .ok tyInf)
        (hctors : nestGroupCtors (m := CheckM .anon) ctx nPc (grp.map (·.1)) = .ok ctors)
        (hwalk : CtorsPosOk eqLvl ops env ctx (fun _ => fuel)
          ((grp.mapIdx fun _ (c, _) =>
            ({ key := ⟨c, us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
            ++ nestWalkStack ctx prog ds)
          (grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active)
          (ctx.hiAt (nestWalkStack ctx prog ds).length + grp.length)
          us ds (grp.map (·.1))
          (grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt (nestWalkStack ctx prog ds).length + i) ty)
          ctors outs) :
        ContKeyOk eqLvl ops env ctx fuel prog active n us ds nPc cty

  /-- Inductive witness that `nestFields` succeeds on `nF` fields starting at `j` from `cur`. -/
  inductive FieldsPosOk (eqLvl : Level → Level → CheckM .anon Bool)
      (ops : CheckerOps .anon (CheckM .anon)) (env : Env .anon) (ctx : NestCtx .anon) :
      Nat → List (NestHole .anon) → List (NestKey .anon) → Nat → Nat → Nat → Expr .anon →
      List NestFieldKind → List (Expr .anon × BinderMeta) → Expr .anon → Prop where
    | nil {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {base j : Nat} {cur : Expr .anon} :
        FieldsPosOk eqLvl ops env ctx fuel prog active base 0 j cur [] [] cur
    | cons {fuel : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
        {base nF j : Nat} {a b nd res : Expr .anon} {bm : BinderMeta}
        {k : NestFieldKind} {ks : List NestFieldKind} {nds : List (Expr .anon × BinderMeta)}
        (hfield : PosFieldOk eqLvl ops env ctx fuel prog active (base + j) 0 a k nd)
        (hrest : FieldsPosOk eqLvl ops env ctx fuel prog active base nF (j + 1)
          (b.instantiate1 (.fvar (base + j) a)) ks nds res) :
        FieldsPosOk eqLvl ops env ctx fuel prog active base (nF + 1) j (.forallE a b bm)
          (k :: ks) ((nd, bm) :: nds) res

  /-- Inductive witness that `nestCtors` succeeds on a list of constructors `cs`. -/
  inductive CtorsPosOk (eqLvl : Level → Level → CheckM .anon Bool)
      (ops : CheckerOps .anon (CheckM .anon)) (env : Env .anon) (ctx : NestCtx .anon) :
      (Expr .anon → Nat) →
      List (NestHole .anon) → List (NestKey .anon) → Nat →
      List Level → List (Expr .anon) → List (Key .anon) → List (Expr .anon) →
      List (ConstantVal .anon × Nat) → List (List NestFieldKind × Expr .anon) → Prop where
    | nil {fuelOf : Expr .anon → Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)} {hi : Nat}
        {us : List Level} {ds : List (Expr .anon)} {names : List (Key .anon)} {holes : List (Expr .anon)} :
        CtorsPosOk eqLvl ops env ctx fuelOf prog active hi us ds names holes [] []
    | cons {fuelOf : Expr .anon → Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)} {hi nF : Nat}
        {us : List Level} {ds : List (Expr .anon)} {names : List (Key .anon)} {holes : List (Expr .anon)}
        {cv : ConstantVal .anon} {crest ty cur : Expr .anon} {u : Level}
        {ks : List NestFieldKind} {nds : List (Expr .anon × BinderMeta)}
        {cs : List (ConstantVal .anon × Nat)} {os : List (List NestFieldKind × Expr .anon)}
        (hnodup : LevelParam.nodup cv.levelParams = true)
        (hcrest : nestCrest names us ds holes
          (cv.type.instantiateLevelParams cv.levelParams us) = some crest)
        (hinf : ops.inferType env hi crest = .ok ty)
        (hsort : ops.ensureSort env hi ty = .ok u)
        (hfields : FieldsPosOk eqLvl ops env ctx (fuelOf crest) prog active hi nF 0 crest ks nds cur)
        (horder : ((List.range nF).any fun i =>
          ks.getD i .ordinary != .ordinary &&
          structUsedLater (closeTelescope nds hi cur) 0 i) = false)
        (hhead : nestResHead cur = true)
        (hresArgs : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
        (hrest : CtorsPosOk eqLvl ops env ctx fuelOf prog active hi us ds names holes cs os) :
        CtorsPosOk eqLvl ops env ctx fuelOf prog active hi us ds names holes ((cv, nF) :: cs)
          ((ks, closeTelescope nds hi cur) :: os)
end

mutual
  theorem PosFieldOk.mono_fuel {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {ctx : NestCtx .anon}
      {fuel fuel' : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
      {dep kb : Nat} {e nf : Expr .anon} {k : NestFieldKind} :
      PosFieldOk eqLvl ops env ctx fuel prog active dep kb e k nf → fuel ≤ fuel' →
      PosFieldOk eqLvl ops env ctx fuel' prog active dep kb e k nf
    | .const hwhnf hfree, hle => by
      cases fuel' with
      | zero => omega
      | succ f' => exact .const hwhnf hfree
    | .pi hwhnf hocc ha hb, hle => by
      cases fuel' with
      | zero => omega
      | succ f' => exact .pi hwhnf hocc ha (hb.mono_fuel (by omega))
    | .holeApp hwhnf hocc hnotPi hfn hhole hargsFree harity, hle => by
      cases fuel' with
      | zero => omega
      | succ f' => exact .holeApp hwhnf hocc hnotPi hfn hhole hargsFree harity
    | .contApp hwhnf hocc hnotPi hfn hnotMem hcont hres hlen hidxFree hquot hparamScope
        hinst hfull hkey, hle => by
      cases fuel' with
      | zero => omega
      | succ f' =>
        exact .contApp hwhnf hocc hnotPi hfn hnotMem hcont hres hlen hidxFree hquot hparamScope
          hinst hfull (hkey.mono_fuel (by omega))

  theorem ContKeyOk.mono_fuel {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {ctx : NestCtx .anon}
      {fuel fuel' : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
      {n : Key .anon} {us : List Level} {ds : List (Expr .anon)} {nPc : Nat} {cty : Expr .anon} :
      ContKeyOk eqLvl ops env ctx fuel prog active n us ds nPc cty → fuel ≤ fuel' →
      ContKeyOk eqLvl ops env ctx fuel' prog active n us ds nPc cty
    | .mk hnotAct hgrow hinf hctors hwalk, hle =>
      .mk hnotAct hgrow hinf hctors (hwalk.mono_fuel (fun _ => hle))

  theorem FieldsPosOk.mono_fuel {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {ctx : NestCtx .anon}
      {fuel fuel' : Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
      {base nF j : Nat} {cur res : Expr .anon}
      {ks : List NestFieldKind} {nds : List (Expr .anon × BinderMeta)} :
      FieldsPosOk eqLvl ops env ctx fuel prog active base nF j cur ks nds res → fuel ≤ fuel' →
      FieldsPosOk eqLvl ops env ctx fuel' prog active base nF j cur ks nds res
    | .nil, _ => .nil
    | .cons hfield hrest, hle => .cons (hfield.mono_fuel hle) (hrest.mono_fuel hle)

  theorem CtorsPosOk.mono_fuel {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {ctx : NestCtx .anon}
      {fuelOf fuelOf' : Expr .anon → Nat} {prog : List (NestHole .anon)}
      {active : List (NestKey .anon)} {hi : Nat} {us : List Level} {ds : List (Expr .anon)}
      {names : List (Key .anon)} {holes : List (Expr .anon)}
      {cs : List (ConstantVal .anon × Nat)} {outs : List (List NestFieldKind × Expr .anon)} :
      CtorsPosOk eqLvl ops env ctx fuelOf prog active hi us ds names holes cs outs →
      (∀ e, fuelOf e ≤ fuelOf' e) →
      CtorsPosOk eqLvl ops env ctx fuelOf' prog active hi us ds names holes cs outs
    | .nil, _ => .nil
    | .cons hnodup hcrest hinf hsort hfields horder hhead hresArgs hrest, hle =>
      .cons hnodup hcrest hinf hsort (hfields.mono_fuel (hle _)) horder hhead hresArgs
        (hrest.mono_fuel hle)
end

mutual
  theorem PosFieldOk.run {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
      {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
      {active : List (NestKey .anon)} {dep kb : Nat} {e nf : Expr .anon} {k : NestFieldKind} :
      PosFieldOk eqLvl ops env ctx fuel prog active dep kb e k nf →
      ∀ st : NestState .anon, st.active = active →
        ∃ st', nestPosAt eqLvl ops env ctx fuel prog dep kb e st = .ok (k, nf, st') ∧ st'.active = active
    | .const (w := w) hwhnf hfree => by
      intro st hact
      refine ⟨st, ?_, hact⟩
      unfold nestPosAt
      simp [hwhnf, hfree, bind, Except.bind, pure, Except.pure]
    | .pi hwhnf hocc ha hb => by
      intro st hact
      obtain ⟨st', hrun, hact'⟩ := hb.run st hact
      refine ⟨st', ?_, hact'⟩
      unfold nestPosAt
      simp [hwhnf, hocc, ha, hrun, bind, Except.bind, pure, Except.pure]
    | .holeApp hwhnf hocc hnotPi hfn hhole hargsFree harity => by
      intro st hact
      refine ⟨st, ?_, hact⟩
      unfold nestPosAt
      rw [hwhnf]
      simp only [bind, Except.bind, hocc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases nf with
      | forallE a b bm => exact absurd rfl (hnotPi a b bm)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hfn]
        simp [hhole, hargsFree, harity, pure, Except.pure]
    | .contApp (nPc := nPc) (nIdx := nIdx) (n := n)
        hwhnf hocc hnotPi hfn hnotMem hcont hres _hlen hidxFree hquot hparamScope hinst hfull hkey => by
      intro st hact
      obtain ⟨st', hrun, hact'⟩ := hkey.run kb st hact
      refine ⟨st', ?_, hact'⟩
      unfold nestPosAt
      rw [hwhnf]
      simp only [bind, Except.bind, hocc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnotLt : decide (nPc + nIdx < nPc) = false := decide_eq_false (by omega)
      have hquotB : (n == quotName) = false := beq_false_of_ne hquot
      cases nf with
      | forallE a b bm => exact absurd rfl (hnotPi a b bm)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hfn]
        simp only [hnotMem, Bool.false_eq_true, ↓reduceIte]
        unfold nestContAt
        simp only [hcont, unwrapOr, hres, hfull, hnotLt, hidxFree, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hquotB, hparamScope, hinst, beq_self_eq_true,
          hrun, bind, Except.bind, pure, Except.pure]

  theorem ContKeyOk.run {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
      {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
      {active : List (NestKey .anon)} {n : Key .anon} {us : List Level}
      {ds : List (Expr .anon)} {nPc : Nat} {cty : Expr .anon} :
      ContKeyOk eqLvl ops env ctx fuel prog active n us ds nPc cty →
      ∀ (kb : Nat) (st : NestState .anon), st.active = active →
        ∃ st', nestContKeyAt eqLvl ctx ops env (nestPosAt eqLvl ops env ctx fuel) prog kb n us ds nPc cty st =
          .ok (.nested (kb != 0), st') ∧ st'.active = active
    | .mk (grp := grp) hnotAct hgrow hinf hctors hwalk => by
      intro kb st hact
      unfold nestContKeyAt
      rw [hact, hnotAct]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hhit : (ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) && st.keys.contains ⟨n, us, ds⟩) = true
      · rw [ite_eq_left hhit]
        exact ⟨st, rfl, hact⟩
      · rw [ite_eq_right hhit]
        unfold nestContNewAt
        dsimp only
        rw [hgrow]
        simp only [bind, Except.bind]
        unfold nestFrame
        rw [hinf, hctors]
        simp only [bind, Except.bind]
        let st0 : NestState .anon :=
          { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ st.active }
        have hact0 : st0.active = grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active := by
          simp [st0, hact]
        obtain ⟨st1, hrun, _⟩ := hwalk.run st0 hact0
        rw [hrun]
        simp only [pure, Except.pure]
        refine ⟨{ st1 with active := st.active,
                           keys := if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then
                             nestAcceptGroup us ds grp st1.keys else st1.keys }, rfl, hact⟩

  theorem FieldsPosOk.run {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
      {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
      {active : List (NestKey .anon)} {base nF j : Nat} {cur res : Expr .anon}
      {ks : List NestFieldKind} {nds : List (Expr .anon × BinderMeta)} :
      FieldsPosOk eqLvl ops env ctx fuel prog active base nF j cur ks nds res →
      ∀ (err : CheckError .anon) (st : NestState .anon), st.active = active →
        ∃ st', nestFields (nestPosAt eqLvl ops env ctx fuel) prog base err nF j cur st =
          .ok (ks, nds, res, st') ∧ st'.active = active
    | .nil => by
      intro err st hact
      exact ⟨st, rfl, hact⟩
    | .cons hfield hrest => by
      intro err st hact
      obtain ⟨st1, h1, hact1⟩ := hfield.run st hact
      obtain ⟨st2, h2, hact2⟩ := hrest.run err st1 hact1
      refine ⟨st2, ?_, hact2⟩
      unfold nestFields
      simp [h1, h2, bind, Except.bind, pure, Except.pure]

  theorem CtorsPosOk.run {eqLvl : Level → Level → CheckM .anon Bool}
      {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
      {ctx : NestCtx .anon} {fuelOf : Expr .anon → Nat} {prog : List (NestHole .anon)}
      {active : List (NestKey .anon)} {hi : Nat} {us : List Level} {ds : List (Expr .anon)}
      {names : List (Key .anon)} {holes : List (Expr .anon)}
      {cs : List (ConstantVal .anon × Nat)} {outs : List (List NestFieldKind × Expr .anon)} :
      CtorsPosOk eqLvl ops env ctx fuelOf prog active hi us ds names holes cs outs →
      ∀ st : NestState .anon, st.active = active →
        ∃ st', nestCtors ctx ops env (fun crest => nestPosAt eqLvl ops env ctx (fuelOf crest))
          prog hi us ds names holes cs st = .ok (outs, st') ∧ st'.active = active
    | .nil => by
      intro st hact
      exact ⟨st, rfl, hact⟩
    | .cons (cv := cv) (nds := nds) (cur := cur) hnodup hcrest hinf hsort hfields horder hhead hresArgs hrest => by
      intro st hact
      obtain ⟨st1, h1, hact1⟩ := hfields.run
        (.invalid "nested positivity: invalid nested inductive datatype, its constructor type \
          does not bind its fields (Lean: ill-formed constructor)") st hact
      let st2 : NestState .anon :=
        { st1 with ctorNfs := st1.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) }
      have hact2 : st2.active = active := hact1
      obtain ⟨st3, h3, hact3⟩ := hrest.run st2 hact2
      refine ⟨st3, ?_, hact3⟩
      unfold nestCtors
      simp only [hnodup, ↓reduceIte, hcrest, unwrapOr, hinf, hsort, h1, horder,
        Bool.false_eq_true, hhead, hresArgs, Bool.and_self, bind, Except.bind, pure, Except.pure]
      rw [h3]
end

theorem nestRoot_ok {eqLvl : Level → Level → CheckM .anon Bool} {rootFuel : Expr .anon → Nat}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)} :
    ∀ (ctorss : List (List (ConstantVal .anon × Nat)))
      (outss : List (List (List NestFieldKind × Expr .anon)))
      (st : NestState .anon),
      st.active = [] →
      ctorss.length = outss.length →
      (∀ (i : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
        ctorss[i]? = some cs → outss[i]? = some os →
        CtorsPosOk eqLvl ops env ctx rootFuel [] [] (ctx.hiAt 0) (ctx.lps.map .param)
          ctx.params ctx.names holes cs os) →
      ∃ st', nestRootAt eqLvl rootFuel ops env ctx holes ctorss st = .ok (outss, st') ∧ st'.active = []
  | [], [], st, hact, _, _ => ⟨st, rfl, hact⟩
  | cs :: css, os :: oss, st, hact, hlen, hall => by
    have h0 := hall 0 cs os rfl rfl
    obtain ⟨st1, h1, hact1⟩ := h0.run st hact
    obtain ⟨st2, h2, hact2⟩ := nestRoot_ok css oss st1 hact1 (by simpa using hlen)
      fun i cs' os' hcs hos => hall (i + 1) cs' os' (by simpa using hcs) (by simpa using hos)
    refine ⟨st2, ?_, hact2⟩
    unfold nestRootAt
    simp [h1, h2, bind, Except.bind, pure, Except.pure]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem checkStructFieldSortsI_ok {T : OracleTables} {env : Env .anon} {isProp : Bool}
    {s : Level} {nP : Nat} {fvs idxArgs : List (Expr .anon)} :
    ∀ (nF : Nat),
      (∀ j < nF, ∃ fv ty u,
        fvs[j]? = some fv ∧
        (oracleOps T).inferType env (nP + j) fv.fvarTypeD = .ok ty ∧
        (oracleOps T).ensureSort env (nP + j) ty = .ok u ∧
        (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ s)) →
      ∃ sorts : List Level,
        checkStructFieldSortsI (oracleOps T) env isProp false s nP fvs idxArgs nF = .ok sorts
  | 0, _ => ⟨[], rfl⟩
  | j + 1, h => by
    obtain ⟨fv, ty, u, hfv, hinf, hsort, hle⟩ := h j (Nat.lt_succ_self j)
    obtain ⟨rest, hrest⟩ := checkStructFieldSortsI_ok (idxArgs := idxArgs) j
      fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self j))
    refine ⟨rest ++ [u], ?_⟩
    unfold checkStructFieldSortsI
    simp only [hfv, unwrapOr, pure, Except.pure, bind, Except.bind, hinf, hsort]
    cases isProp with
    | true =>
      simp [hrest]
    | false =>
      have hleq := oracleOps_leqLevel_true (T := T) (hle rfl)
      simp [hleq, hrest]

theorem checkAbsCtorSorts_ok {T : OracleTables} {env : Env .anon} {ctx : NestCtx .anon} :
    ∀ (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
      cs.length = os.length →
      (∀ (i : Nat) (c : ConstantVal .anon × Nat) (o : List NestFieldKind × Expr .anon),
        cs[i]? = some c → os[i]? = some o →
        o.2.allLevelParamsDefined ctx.lps = true ∧
        ∃ xq : List (Expr .anon) × Expr .anon,
          openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
          ∀ j < c.2, ∃ fv ty u,
            xq.1[j]? = some fv ∧
            (oracleOps T).inferType env (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
            (oracleOps T).ensureSort env (ctx.hiAt 0 + j) ty = .ok u ∧
            ((Level.isEquiv ctx.sort .zero == some true) = false →
              ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) →
      checkAbsCtorSorts (oracleOps T) env ctx cs os = .ok ()
  | [], [], _, _ => rfl
  | c :: cs, o :: os, hlen, hall => by
    obtain ⟨hlp, xq, hopen, hsorts⟩ := hall 0 c o rfl rfl
    obtain ⟨sorts, hfs⟩ := checkStructFieldSortsI_ok (T := T) (idxArgs := []) c.2 hsorts
    have htail := checkAbsCtorSorts_ok cs os (by simpa using hlen)
      fun i c' o' hc ho => hall (i + 1) c' o' (by simpa using hc) (by simpa using ho)
    unfold checkAbsCtorSorts
    simp [hlp, hopen, unwrapOr, hfs, htail, bind, Except.bind, pure, Except.pure]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem checkAbsCtorSortsAll_ok {T : OracleTables} {env : Env .anon} {ctx : NestCtx .anon} :
    ∀ (css : List (List (ConstantVal .anon × Nat)))
      (oss : List (List (List NestFieldKind × Expr .anon))),
      css.length = oss.length →
      (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
        css[m]? = some cs → oss[m]? = some os →
        cs.length = os.length ∧
        ∀ (i : Nat) (c : ConstantVal .anon × Nat) (o : List NestFieldKind × Expr .anon),
          cs[i]? = some c → os[i]? = some o →
          o.2.allLevelParamsDefined ctx.lps = true ∧
          ∃ xq : List (Expr .anon) × Expr .anon,
            openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
            ∀ j < c.2, ∃ fv ty u,
              xq.1[j]? = some fv ∧
              (oracleOps T).inferType env (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
              (oracleOps T).ensureSort env (ctx.hiAt 0 + j) ty = .ok u ∧
              ((Level.isEquiv ctx.sort .zero == some true) = false →
                ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) →
      checkAbsCtorSortsAll (oracleOps T) env ctx css oss = .ok ()
  | [], [], _, _ => rfl
  | cs :: css, os :: oss, hlen, hall => by
    obtain ⟨hclen, hcs⟩ := hall 0 cs os rfl rfl
    have h0 := checkAbsCtorSorts_ok (T := T) cs os hclen hcs
    have htail := checkAbsCtorSortsAll_ok css oss (by simpa using hlen)
      fun m cs' os' hcm hom => hall (m + 1) cs' os' (by simpa using hcm) (by simpa using hom)
    unfold checkAbsCtorSortsAll
    simp [h0, htail, bind, Except.bind]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem checkBlockPositivity_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {T : OracleTables} {env₁ : Env .anon}
    {find? : Key .anon → Option (ConstantInfo .anon)} {p : BlockParts .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {outss : List (List (List NestFieldKind × Expr .anon))}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas find? = .ok (ctx, holes))
    (hunif : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, nestUniformOk ctx c.1 = true)
    (hlen : ctorsAs.length = outss.length)
    (hroot : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      CtorsPosOk eqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0) (ctx.lps.map .param)
        ctx.params ctx.names holes cs os)
    (hsorts : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      cs.length = os.length ∧
      ∀ (i : Nat) (c : ConstantVal .anon × Nat) (o : List NestFieldKind × Expr .anon),
        cs[i]? = some c → os[i]? = some o →
        o.2.allLevelParamsDefined ctx.lps = true ∧
        ∃ xq : List (Expr .anon) × Expr .anon,
          openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
          ∀ j < c.2, ∃ fv ty u,
            xq.1[j]? = some fv ∧
            (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
            (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
            ((Level.isEquiv ctx.sort .zero == some true) = false →
              ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    ∃ pos : NestState .anon,
      checkBlockPositivityAt eqLvl rootFuel (oracleOps T) env₁ find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) ∧
      pos.active = [] := by
  have hu := nestUniform_ok (ctx := ctx) hunif
  obtain ⟨pos, hpos, hact⟩ := nestRoot_ok (eqLvl := eqLvl) (rootFuel := rootFuel)
    (ops := oracleOps T) (env := env₁) (ctx := ctx)
    (holes := holes) ctorsAs outss {} rfl hlen hroot
  have habs := checkAbsCtorSortsAll_ok (T := T) (env := env₁) (ctx := ctx) ctorsAs outss hlen hsorts
  refine ⟨pos, ?_, hact⟩
  unfold checkBlockPositivityAt
  simp [hctx, hu, hpos, habs, bind, Except.bind, pure, Except.pure]

theorem nestSeeds_ok {eqLvl : Level → Level → CheckM .anon Bool} {seedFuel : NestKey .anon → Nat}
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} :
    ∀ (seeds : List (NestKey .anon × Nat)) (st : NestState .anon),
      st.active = [] →
      (∀ s ∈ seeds, ∃ nIdx cty,
        nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) s.1 = .ok (nIdx, cty) ∧
        ContKeyOk eqLvl (oracleOps T) env₁ ctx (seedFuel s.1)
          [] [] s.1.cname s.1.lvls s.1.ds s.2 cty) →
      ∃ st', nestSeedsAt eqLvl seedFuel (oracleOps T) env₁ ctx seeds st = .ok st' ∧ st'.active = []
  | [], st, hact, _ => ⟨st, rfl, hact⟩
  | (key, nPc) :: ks, st, hact, hall => by
    obtain ⟨nIdx, cty, hinst, hkey⟩ := hall (key, nPc) List.mem_cons_self
    obtain ⟨st1, h1, hact1⟩ := hkey.run 0 st hact
    obtain ⟨st2, h2, hact2⟩ := nestSeeds_ok ks st1 hact1
      fun s hs => hall s (List.mem_cons_of_mem _ hs)
    refine ⟨st2, ?_, hact2⟩
    unfold nestSeedsAt
    simp [hinst, h1, h2, bind, Except.bind]

theorem nestSeeds_classSeeds_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {seedFuel : NestKey .anon → Nat}
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon}
    {holes : List (Expr .anon)} {Ms : List (TargetMajor .anon)} {pos : NestState .anon}
    (hact : pos.active = [])
    (houtside : ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ nIdx cty,
        nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) s.1 = .ok (nIdx, cty) ∧
        ContKeyOk eqLvl (oracleOps T) env₁ ctx (seedFuel s.1)
          [] [] s.1.cname s.1.lvls s.1.ds s.2 cty) :
    ∃ st', nestSeedsAt eqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st' ∧
      st'.active = [] := by
  apply nestSeeds_ok (eqLvl := eqLvl) (seedFuel := seedFuel) (T := T) (classSeeds ctx holes Ms) pos hact
  intro s hs
  unfold classSeeds at hs
  obtain ⟨M, hM, hEq⟩ := List.mem_filterMap.mp hs
  cases hmem : M.member with
  | some _ => simp [hmem] at hEq
  | none =>
    simp only [hmem, Option.isNone_none, ↓reduceIte, Option.some.injEq] at hEq
    subst hEq
    exact houtside M hM hmem

theorem nestSeeds_classSeeds_exists_fuel {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon}
    {holes : List (Expr .anon)} {Ms : List (TargetMajor .anon)} {pos : NestState .anon}
    (hact : pos.active = [])
    (houtside : ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ nIdx cty F,
        nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) s.1 = .ok (nIdx, cty) ∧
        ContKeyOk eqLvl (oracleOps T) env₁ ctx F [] [] s.1.cname s.1.lvls s.1.ds s.2 cty) :
    ∃ (seedFuel : NestKey .anon → Nat) (st' : NestState .anon),
      nestSeedsAt eqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st' ∧
      st'.active = [] := by
  have hmax : ∀ (xs : List (TargetMajor .anon)),
      (∀ M ∈ xs, M.member = none →
        let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
        ∃ nIdx cty F,
          nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) s.1 = .ok (nIdx, cty) ∧
          ContKeyOk eqLvl (oracleOps T) env₁ ctx F [] [] s.1.cname s.1.lvls s.1.ds s.2 cty) →
      ∃ Fmax : Nat, ∀ M ∈ xs, M.member = none →
        let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
        ∃ nIdx cty,
          nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) s.1 = .ok (nIdx, cty) ∧
          ContKeyOk eqLvl (oracleOps T) env₁ ctx Fmax [] [] s.1.cname s.1.lvls s.1.ds s.2 cty := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨0, fun _ h => nomatch h⟩
    | cons M xs ih =>
      intro hxs
      obtain ⟨Ftl, htl⟩ := ih (fun M' hM' => hxs M' (List.mem_cons_of_mem _ hM'))
      cases hmem : M.member with
      | some _ =>
        refine ⟨Ftl, fun M' hM' hnone => ?_⟩
        rcases List.mem_cons.mp hM' with rfl | hM'
        · rw [hmem] at hnone; cases hnone
        · exact htl M' hM' hnone
      | none =>
        obtain ⟨nIdx, cty, Fm, hinst, hkey⟩ := hxs M List.mem_cons_self hmem
        refine ⟨max Fm Ftl, fun M' hM' hnone => ?_⟩
        rcases List.mem_cons.mp hM' with rfl | hM'
        · exact ⟨nIdx, cty, hinst, hkey.mono_fuel (Nat.le_max_left _ _)⟩
        · obtain ⟨nIdx', cty', hinst', hkey'⟩ := htl M' hM' hnone
          exact ⟨nIdx', cty', hinst', hkey'.mono_fuel (Nat.le_max_right _ _)⟩
  obtain ⟨Fmax, hFmax⟩ := hmax Ms houtside
  obtain ⟨st', hst', hstAct⟩ := nestSeeds_classSeeds_ok (seedFuel := fun _ => Fmax) hact hFmax
  exact ⟨fun _ => Fmax, st', hst', hstAct⟩

/-! ## Section 5: `Inductives.Gate.memberFree` -/

private theorem memKey_eq_contains (names : List (Key .anon)) (n : Key .anon) :
    Inductives.Gate.memKey names n = names.contains n := by
  induction names with
  | nil => rfl
  | cons m ms ih =>
    simp only [Inductives.Gate.memKey, ih, List.contains_cons]
    by_cases h : m = n
    · subst h; simp
    · have h1 : (m == n) = false := beq_false_of_ne h
      have h2 : (n == m) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2]

private theorem gateOccDeep_eq_exprOccDeep (names : List (Key .anon)) :
    ∀ (e : Expr .anon), Inductives.Gate.occDeep names e = e.occDeep names
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const n _ => memKey_eq_contains names n
  | .fvar _ ty => gateOccDeep_eq_exprOccDeep names ty
  | .app f a => by
    simp [Inductives.Gate.occDeep, Expr.occDeep,
      gateOccDeep_eq_exprOccDeep names f, gateOccDeep_eq_exprOccDeep names a]
  | .lam t b _ | .forallE t b _ => by
    simp [Inductives.Gate.occDeep, Expr.occDeep,
      gateOccDeep_eq_exprOccDeep names t, gateOccDeep_eq_exprOccDeep names b]
  | .letE t v b _ => by
    simp [Inductives.Gate.occDeep, Expr.occDeep,
      gateOccDeep_eq_exprOccDeep names t, gateOccDeep_eq_exprOccDeep names v,
      gateOccDeep_eq_exprOccDeep names b]
  | .proj _ _ e => gateOccDeep_eq_exprOccDeep names e

theorem memberFree_ok_of_forall {names : List (Key .anon)} :
    ∀ (es : List (Expr .anon)), (∀ e ∈ es, e.occDeep names = false) →
      Inductives.Gate.memberFree names es = .ok
  | [], _ => rfl
  | e :: es, h => by
    have he := h e List.mem_cons_self
    have hrest := memberFree_ok_of_forall es fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [Inductives.Gate.memberFree, gateOccDeep_eq_exprOccDeep, he, hrest]

private theorem nestPos_occDeep {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon}
    (hwhnf : ∀ d e w, ops.whnf env d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false) :
    ∀ (fuel : Nat) (prog : List (NestHole .anon)) (dep kb : Nat) (e nf : Expr .anon)
      (k : NestFieldKind) (st st' : NestState .anon),
      nestPosAt eqLvl ops env ctx fuel prog dep kb e st = .ok (k, nf, st') →
      e.occDeep ctx.names = false →
      nf.occDeep ctx.names = false
  | 0, _, _, _, _, _, _, _, _, h, _ => by simp [nestPosAt] at h
  | fuel + 1, prog, dep, kb, e, nf, k, st, st', h, he => by
    unfold nestPosAt at h
    cases hw : ops.whnf env dep e with
    | error err => rw [hw] at h; simp [bind, Except.bind] at h
    | ok w =>
      rw [hw] at h
      simp only [bind, Except.bind] at h
      have hwFree : w.occDeep ctx.names = false := hwhnf dep e w hw he
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h
        split
        · exact hwFree
        · exact he
      · cases w with
        | forallE a b bm =>
          dsimp only at h
          split at h
          · cases h
          · cases hrec : nestPosAt eqLvl ops env ctx fuel prog (dep + 1) (kb + 1)
                (b.instantiate1 (.fvar dep a)) st with
            | error err => rw [hrec] at h; cases h
            | ok res =>
              rw [hrec] at h
              obtain ⟨k', nb, st1⟩ := res
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _⟩ := h
              simp only [Expr.occDeep, Bool.or_eq_false_iff] at hwFree ⊢
              refine ⟨hwFree.1, Expr.occDeep_abstract1 _ _ 0 ?_⟩
              exact nestPos_occDeep hwhnf fuel prog (dep + 1) (kb + 1)
                (b.instantiate1 (.fvar dep a)) nb k' st st1 hrec
                (Expr.occDeep_instantiate1 (by simpa [Expr.occDeep] using hwFree.1) _ 0 hwFree.2)
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          dsimp only at h
          split at h
          · split at h
            · split at h
              · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl, _⟩ := h
                exact hwFree
              · cases h
            · cases h
          · split at h
            · cases h
            · cases hc : nestContAt eqLvl ctx ops env (nestPosAt eqLvl ops env ctx fuel) prog kb _ _ _ st with
              | error err => rw [hc] at h; cases h
              | ok res =>
                rw [hc] at h
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl, _⟩ := h
                exact hwFree
          · cases h

private theorem nestFields_occDeep {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon}
    (hwhnf : ∀ d e w, ops.whnf env d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false)
    (fuel : Nat) (prog : List (NestHole .anon)) (base : Nat) (err : CheckError .anon) :
    ∀ (nF j : Nat) (cur res : Expr .anon) (ks : List NestFieldKind)
      (nds : List (Expr .anon × BinderMeta)) (st st' : NestState .anon),
      nestFields (nestPosAt eqLvl ops env ctx fuel) prog base err nF j cur st = .ok (ks, nds, res, st') →
      cur.occDeep ctx.names = false →
      (∀ p ∈ nds, p.1.occDeep ctx.names = false) ∧ res.occDeep ctx.names = false
  | 0, _, cur, res, ks, nds, st, st', h, hcur => by
    simp only [nestFields, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl, _⟩ := h
    exact ⟨(fun _ hp => nomatch hp), hcur⟩
  | nF + 1, j, cur, res, ks, nds, st, st', h, hcur => by
    unfold nestFields at h
    cases cur with
    | forallE a b bm =>
      dsimp only at h
      cases h1 : nestPosAt eqLvl ops env ctx fuel prog (base + j) 0 a st with
      | error e => rw [h1] at h; cases h
      | ok r1 =>
        rw [h1] at h
        obtain ⟨k, nd, st1⟩ := r1
        simp only [bind, Except.bind] at h
        cases h2 : nestFields (nestPosAt eqLvl ops env ctx fuel) prog base err nF (j + 1)
            (b.instantiate1 (.fvar (base + j) a)) st1 with
        | error e => rw [h2] at h; cases h
        | ok r2 =>
          rw [h2] at h
          obtain ⟨ks', nds', res', st2⟩ := r2
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl, _⟩ := h
          simp only [Expr.occDeep, Bool.or_eq_false_iff] at hcur
          have hnd : nd.occDeep ctx.names = false :=
            nestPos_occDeep hwhnf fuel prog (base + j) 0 a nd k st st1 h1 hcur.1
          obtain ⟨hnds', hres'⟩ := nestFields_occDeep hwhnf fuel prog base err nF (j + 1)
            (b.instantiate1 (.fvar (base + j) a)) res' ks' nds' st1 st2 h2
            (Expr.occDeep_instantiate1 (by simpa [Expr.occDeep] using hcur.1) _ 0 hcur.2)
          refine ⟨?_, hres'⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hnd
          · exact hnds' p hp
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      cases h

private theorem nestCtors_root_occDeep {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hwhnf : ∀ d e w, ops.whnf env d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false)
    (hlen : ctx.params.length = ctx.nP)
    (hparams : ∀ x ∈ ctx.params, x.occDeep ctx.names = false)
    (hholes : ∀ x ∈ holes, x.occDeep ctx.names = false) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon))
      (st st' : NestState .anon),
      nestCtors ctx ops env (fun crest => nestPosAt eqLvl ops env ctx (rootFuel crest))
        [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st = .ok (os, st') →
      (∀ c ∈ cs, nestUniformOk ctx c.1 = true ∧ c.1.type.hasFvar = false) →
      ∀ o ∈ os, o.2.occDeep ctx.names = false
  | [], os, st, st', h, _ => by
    simp only [nestCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    intro o ho; cases ho
  | (cv, nF) :: cs, os, st, st', h, hall => by
    unfold nestCtors at h
    obtain ⟨hu, hfv⟩ := hall (cv, nF) List.mem_cons_self
    split at h
    · cases hcr : nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param)) with
      | none => rw [hcr] at h; simp [unwrapOr, bind, Except.bind] at h
      | some crest =>
        rw [hcr] at h
        simp only [unwrapOr, bind, Except.bind] at h
        obtain ⟨ty, _, h⟩ := exceptBind_ok h
        obtain ⟨u, _, h⟩ := exceptBind_ok h
        obtain ⟨⟨ks, nds, cur, st1⟩, hfields, h⟩ := exceptBind_ok h
        dsimp only at h
        split at h
        · cases h
        · split at h
          · obtain ⟨⟨os', st2⟩, hrest, h⟩ := exceptBind_ok h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            have hcrestFree : crest.occDeep ctx.names = false :=
              rootCrest_occDeep hu hfv hlen hcr hparams hholes
            obtain ⟨hnds, hcur⟩ := nestFields_occDeep hwhnf (rootFuel crest) [] (ctx.hiAt 0) _
              nF 0 crest cur ks nds st st1 hfields hcrestFree
            have htail := nestCtors_root_occDeep hwhnf hlen hparams hholes cs os' _ st2 hrest
              fun c hc => hall c (List.mem_cons_of_mem _ hc)
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact closeTelescope_occDeep nds (ctx.hiAt 0) hnds hcur
            · exact htail o ho
          · cases h
    · cases h

private theorem nestRoot_occDeep {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hwhnf : ∀ d e w, ops.whnf env d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false)
    (hlen : ctx.params.length = ctx.nP)
    (hparams : ∀ x ∈ ctx.params, x.occDeep ctx.names = false)
    (hholes : ∀ x ∈ holes, x.occDeep ctx.names = false) :
    ∀ (css : List (List (ConstantVal .anon × Nat)))
      (oss : List (List (List NestFieldKind × Expr .anon)))
      (st st' : NestState .anon),
      nestRootAt eqLvl rootFuel ops env ctx holes css st = .ok (oss, st') →
      (∀ cs ∈ css, ∀ c ∈ cs, nestUniformOk ctx c.1 = true ∧ c.1.type.hasFvar = false) →
      ∀ os ∈ oss, ∀ o ∈ os, o.2.occDeep ctx.names = false
  | [], oss, st, st', h, _ => by
    simp only [nestRootAt, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    intro os hos; cases hos
  | cs :: css, oss, st, st', h, hall => by
    unfold nestRootAt at h
    obtain ⟨⟨o, st1⟩, h1, h⟩ := exceptBind_ok h
    obtain ⟨⟨os', st2⟩, h2, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    have hhead := nestCtors_root_occDeep hwhnf hlen hparams hholes cs o st st1 h1
      (hall cs List.mem_cons_self)
    have htail := nestRoot_occDeep hwhnf hlen hparams hholes css os' st1 st2 h2
      fun cs' hcs' => hall cs' (List.mem_cons_of_mem _ hcs')
    intro os hos
    rcases List.mem_cons.mp hos with rfl | hos
    · exact hhead
    · exact htail os hos

theorem checkBlockPositivity_memberFree {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {ops : CheckerOps .anon (CheckM .anon)} {env₁ : Env .anon}
    {find? : Key .anon → Option (ConstantInfo .anon)} {p : BlockParts .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))}
    {pos : NestState .anon}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas find? = .ok (ctx, holes))
    (hpos : checkBlockPositivityAt eqLvl rootFuel ops env₁ find? p cvTas ctorsAs = .ok (kinds, nfs, pos))
    (hwhnf : ∀ d e w, ops.whnf env₁ d e = .ok w →
      e.occDeep p.memberNames = false → w.occDeep p.memberNames = false)
    (hlen : ctx.params.length = ctx.nP)
    (hparams : ∀ x ∈ ctx.params, x.occDeep p.memberNames = false)
    (hholes : ∀ x ∈ holes, x.occDeep p.memberNames = false)
    (hctors : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false) :
    Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok := by
  have hnames : ctx.names = p.memberNames := by
    unfold blockNestCtx at hctx
    obtain ⟨cvTa0, _, hctx⟩ := exceptBind_ok hctx
    obtain ⟨pq, _, hctx⟩ := exceptBind_ok hctx
    obtain ⟨holes', _, hctx⟩ := exceptBind_ok hctx
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hctx
    obtain ⟨rfl, _⟩ := hctx
    rfl
  unfold checkBlockPositivityAt at hpos
  rw [hctx] at hpos
  simp only [bind, Except.bind] at hpos
  obtain ⟨_, hunif, hpos⟩ := exceptBind_ok hpos
  obtain ⟨⟨outs, st⟩, hroot, hpos⟩ := exceptBind_ok hpos
  obtain ⟨_, _, hpos⟩ := exceptBind_ok hpos
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpos
  obtain ⟨_, rfl, _⟩ := hpos
  have hunifAll : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, nestUniformOk ctx c.1 = true := by
    unfold nestUniform at hunif
    cases hfs : ctorsAs.findSome? (·.find? (!nestUniformOk ctx ·.1)) with
    | some c => rw [hfs] at hunif; cases hunif
    | none =>
      intro cs hcs c hc
      have hnone := List.findSome?_eq_none_iff.mp hfs cs hcs
      have hc' := List.find?_eq_none.mp hnone c hc
      simpa using hc'
  have hwhnf' : ∀ d e w, ops.whnf env₁ d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false := by
    rw [hnames]; exact hwhnf
  have hparams' : ∀ x ∈ ctx.params, x.occDeep ctx.names = false := by
    rw [hnames]; exact hparams
  have hholes' : ∀ x ∈ holes, x.occDeep ctx.names = false := by
    rw [hnames]; exact hholes
  have hall := nestRoot_occDeep hwhnf' hlen hparams' hholes' ctorsAs outs {} st hroot
    (fun cs hcs c hc => ⟨hunifAll cs hcs c hc, hctors cs hcs c hc⟩)
  apply memberFree_ok_of_forall
  intro e he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
  obtain ⟨os, hos, rfl⟩ := List.mem_map.mp hl
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hel
  rw [← hnames]
  exact hall os hos o ho

#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_annotate_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_inferType_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_ensureSort_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_whnf_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_isSome_of_stripPis [propext]
#guard_kernel_axioms IxVM_A.Ordinary.instPisWith_isSome_of_stripPis [propext]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_closeTelescope_isSome [propext]
#guard_kernel_axioms IxVM_A.Ordinary.nestHoles_ok_of_forall [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockNestCtx_ok [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classKeyOf_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetMajorOf_and_pins_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memberCount_one_of_prefix [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockClasses_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestUniform_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestInstType_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosFieldOk.run [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ContKeyOk.run [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.FieldsPosOk.run [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.CtorsPosOk.run [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestRoot_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStructFieldSortsI_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkAbsCtorSorts_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkAbsCtorSortsAll_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockPositivity_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestSeeds_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestSeeds_classSeeds_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memberFree_ok_of_forall [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockPositivity_memberFree [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
