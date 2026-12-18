module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the generated-recursor stage: the scans (`BlockRenRecA`)

The parts of `genRecCheck` (`IxCK/Kernel/Inductives/GenRec.lean`) that read
neither the generated terms nor the target matches: the defaults the stage
reads past a list's end, the Gate G4 class lookup (`auxTargetClassIdx?`), the
minor-premise slot (`classMinorSlot`), the field classification
(`classFieldsOf`), the stream's checked recursors (`classStreamRecs`), the
class formers (`classFormerTy`), the bare recursor environment (`classFeR`),
the recursor lookup (`classRecOf`), one rule's checks (`classRuleOk`) and the
two-way elimination rule (`blockElimOnlyAtZero`), each at renamed arguments.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel.RenRec

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

/-! ## Defaults -/

theorem key_default_good (hpre : P.Pre) : (default : Key md).Good P :=
  hpre .nat (by decide)

theorem targetMajor_default_map : (default : TargetMajor md).mapKeys f = default := rfl

theorem targetMajor_default_good (hpre : P.Pre) : (default : TargetMajor md).Good P := by
  refine ⟨key_default_good hpre, ?_, ?_, ?_, ?_⟩ <;> intro _ h <;> exact absurd h List.not_mem_nil

theorem getD_map_targetMajor (Ms : List (TargetMajor md)) (c : Nat) :
    (Ms.map (TargetMajor.mapKeys f)).getD c default = (Ms.getD c default).mapKeys f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Ms[c]? <;> rfl

theorem getD_good_targetMajor (hpre : P.Pre) {Ms : List (TargetMajor md)}
    (h : ∀ M ∈ Ms, M.Good P) (c : Nat) : (Ms.getD c default).Good P := by
  simp only [List.getD_eq_getElem?_getD]
  cases hc : Ms[c]? with
  | none => exact targetMajor_default_good hpre
  | some M => exact h M (List.mem_of_getElem? hc)

theorem getD_map_constantVal (cvs : List (ConstantVal md)) (t : Nat) :
    (cvs.map (ConstantVal.mapKeys f)).getD t default = (cvs.getD t default).mapKeys f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cvs[t]? <;> rfl

theorem getD_good_constantVal (hpre : P.Pre) {cvs : List (ConstantVal md)}
    (h : ∀ cv ∈ cvs, cv.Good P) (t : Nat) : (cvs.getD t default).Good P := by
  simp only [List.getD_eq_getElem?_getD]
  cases hc : cvs[t]? with
  | none => exact ⟨key_default_good hpre, trivial⟩
  | some cv => exact h cv (List.mem_of_getElem? hc)

theorem getD_good_constantVal_type {cvs : List (ConstantVal md)} (h : ∀ cv ∈ cvs, cv.Good P)
    (t : Nat) : (cvs.getD t default).type.Good P := by
  simp only [List.getD_eq_getElem?_getD]
  cases hc : cvs[t]? with
  | none => exact trivial
  | some cv => exact (h cv (List.mem_of_getElem? hc)).2

theorem goodList_take {l : List (Expr md)} (h : Expr.GoodList P l) (n : Nat) :
    Expr.GoodList P (l.take n) :=
  fun e he => h e (List.mem_of_mem_take he)

/-! ## Generic simulation helpers -/

theorem SimV.unwrapOr_same {α : Type} (o : Option α) (e : CheckError md) (e' : CheckError md') :
    SimV (unwrapOr (m := CheckM md) o e) (unwrapOr (m := CheckM md') o e') := by
  cases o with
  | none => exact SimE.throw'
  | some a => exact SimE.pure' trivial rfl

/-- A `for … in` loop with a key-free state whose body is simulated pointwise. -/
theorem SimV.forIn_unit {α α' : Type} (g : α → α') {body : α → PUnit → CheckM md (ForInStep PUnit)}
    {body' : α' → PUnit → CheckM md' (ForInStep PUnit)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ u, SimV (body a u) (body' (g a) u)) →
      ∀ u, SimV (forIn l u body) (forIn (l.map g) u body')
  | [], _, u => by
    simp only [List.map_nil, List.forIn_nil]
    exact SimE.pure' trivial rfl
  | a :: as, h, u => by
    simp only [List.map_cons, List.forIn_cons]
    refine SimE.bind (h a List.mem_cons_self u) (fun step _ => ?_)
    cases step with
    | done b => exact SimE.pure' trivial rfl
    | yield b => exact SimV.forIn_unit g as (fun x hx => h x (List.mem_cons_of_mem _ hx)) b

theorem findIdx?_map_congr {α β : Type} {g : α → β} {p : β → Bool} {q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p (g a) = q a) → (l.map g).findIdx? p = l.findIdx? q
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.map_cons, List.findIdx?_cons, h a List.mem_cons_self,
      findIdx?_map_congr (fun b hb => h b (List.mem_cons_of_mem _ hb))]

@[simp] theorem mapBinders_length (bs : List (Expr md × BinderMeta)) :
    (Expr.mapBinders f bs).length = bs.length := by
  simp [Expr.mapBinders]

theorem all_mapBinders {bs : List (Expr md × BinderMeta)} {p' : Expr md' × BinderMeta → Bool}
    {p : Expr md × BinderMeta → Bool} (h : ∀ b ∈ bs, p' (b.1.mapKeys f, b.2) = p b) :
    (Expr.mapBinders f bs).all p' = bs.all p := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨t, m⟩ := b
    simp only [Expr.mapBinders_cons, List.all_cons, h (t, m) List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-! ## Gate G4's class lookup -/

theorem auxTargetClassIdx?_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) (lvls : List Level) (nP : Nat) {params : List (Expr md)}
    (hps : Expr.GoodList P params) {aux : List (AuxClassEntry md)} (haux : ∀ a ∈ aux, a.Good P)
    {I : Key md} (hI : I.Good P) (us : List Level) {args : List (Expr md)}
    (hargs : Expr.GoodList P args) :
    auxTargetClassIdx? (names.map (Key.map f)) lvls nP (params.map (Expr.mapKeys f))
        (aux.map (AuxClassEntry.mapKeys f)) (I.map f) us (args.map (Expr.mapKeys f)) =
      auxTargetClassIdx? names lvls nP params aux I us args := by
  unfold auxTargetClassIdx?
  rw [findIdx?_beq_map hf hn hI, ← List.map_take,
    exprListEqGeran_map hf (goodList_take hargs nP) hps, List.length_map]
  rw [findIdx?_map_congr (q := fun e => e.ind == I && levelListEquiv us e.lvls &&
      exprListEqGeran (args.take e.ds.length) e.ds) (fun a ha => ?_)]
  simp only [AuxClassEntry.mapKeys_ind, AuxClassEntry.mapKeys_lvls, AuxClassEntry.mapKeys_ds,
    List.length_map, ← List.map_take, Key.map_beq hf (haux a ha).1 hI,
    exprListEqGeran_map hf (goodList_take hargs _) (haux a ha).2]

/-! ## The minor premise's slot -/

/-- One slot's hit in `classMinorSlot`. -/
def minorHit (c : Nat) (C : Key md) (slots : List (ClassSlot md)) (s : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  match (slots[s]? : Option (ClassSlot md)) with
  | some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs) else none
  | _ => none

theorem minorHit_map (hf : InjOn f P) {slots : List (ClassSlot md)} (hs : ∀ s ∈ slots, s.Good P)
    (c : Nat) {C : Key md} (hC : C.Good P) (s : Nat) :
    minorHit c (C.map f) (slots.map (ClassSlot.mapKeys f)) s = minorHit c C slots s := by
  unfold minorHit
  rw [List.getElem?_map]
  cases hsl : slots[s]? with
  | none => rfl
  | some sl =>
    cases sl with
    | motive k => rfl
    | minor c' C' ihs =>
      have hC' : C'.Good P := hs _ (List.mem_of_getElem? hsl)
      simp only [Option.map_some, ClassSlot.mapKeys, Key.map_beq hf hC' hC]

theorem classMinorSlot_sim (hf : InjOn f P) {rd : ClassRead md} (hrd : rd.Good P) (c : Nat)
    {C : Key md} (hC : C.Good P) :
    SimV (classMinorSlot (m := CheckM md) rd c C)
      (classMinorSlot (m := CheckM md') (rd.mapKeys f) c (C.map f)) := by
  have hH : (List.range (rd.mapKeys f).slots.length).filterMap
        (minorHit c (C.map f) (rd.mapKeys f).slots) =
      (List.range rd.slots.length).filterMap (minorHit c C rd.slots) := by
    simp only [ClassRead.mapKeys_slots, List.length_map]
    congr 1
    funext s
    exact minorHit_map hf hrd c hC s
  unfold classMinorSlot
  dsimp only []
  split
  · rename_i x heq
    change (List.range rd.slots.length).filterMap (minorHit c C rd.slots) = [x] at heq
    split
    · rename_i y heq'
      change (List.range (rd.mapKeys f).slots.length).filterMap
        (minorHit c (C.map f) (rd.mapKeys f).slots) = [y] at heq'
      rw [hH, heq] at heq'
      cases heq'
      exact SimE.pure' trivial rfl
    · rename_i hne
      exact absurd (by
        change (List.range (rd.mapKeys f).slots.length).filterMap
          (minorHit c (C.map f) (rd.mapKeys f).slots) = [x]
        rw [hH, heq]) (hne x)
  · exact SimE.throw'

/-! ## The fields' classes -/

theorem classFieldsOf_sim (hf : InjOn f P) {p : BlockShape md} (hp : p.Good P)
    {params : List (Expr md)} (hps : Expr.GoodList P params) {aux : List (AuxClassEntry md)}
    (haux : ∀ a ∈ aux, a.Good P) {C : Key md} (ihs : List (Nat × Nat)) :
    ∀ (i : Nat) (fvs : List (Expr md)), Expr.GoodList P fvs →
      SimV (classFieldsOf (m := CheckM md) p params aux C ihs i fvs)
        (classFieldsOf (m := CheckM md') (p.mapKeys f) (params.map (Expr.mapKeys f))
          (aux.map (AuxClassEntry.mapKeys f)) (C.map f) ihs i (fvs.map (Expr.mapKeys f)))
  | _, [], _ => SimE.pure' trivial rfl
  | i, fv :: fvs, hfvs => by
    simp only [Expr.goodList_cons] at hfvs
    have hdom : fv.fvarTypeD.Good P := hfvs.1.fvarTypeD
    simp only [List.map_cons, classFieldsOf, ← Expr.mapKeys_fvarTypeD, Expr.piBinders_mapKeys]
    have hpb := Expr.piBinders_good hdom
    rcases hpbe : fv.fvarTypeD.piBinders with ⟨tele, leaf⟩
    rw [hpbe] at hpb
    simp only [Expr.mapTele, BlockShape.mapKeys_memberNames,
      Expr.nestOccMemo_map hf hp.memberNames 0 0 hdom]
    have hrest : ∀ kind : ClassField,
        SimV (classFieldsOf (m := CheckM md) p params aux C ihs (i + 1) fvs >>=
            fun rest => pure (kind :: rest))
          (classFieldsOf (m := CheckM md') (p.mapKeys f) (params.map (Expr.mapKeys f))
            (aux.map (AuxClassEntry.mapKeys f)) (C.map f) ihs (i + 1) (fvs.map (Expr.mapKeys f)) >>=
            fun rest => pure (kind :: rest)) := fun kind =>
      SimE.bind (classFieldsOf_sim hf hp hps haux ihs (i + 1) fvs hfvs.2)
        (fun _ _ => SimE.pure' trivial rfl)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
    · refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
      exact SimE.bind (SimV.pureT _) (fun kind _ => hrest kind)
    · rw [← Expr.mapKeys_getAppFn]
      cases hfn : leaf.getAppFn with
      | const I us =>
        have hI : I.Good P := by
          have := hpb.2.getAppFn
          rw [hfn] at this
          exact this
        simp only [Expr.mapKeys, Expr.getAppArgs_mapKeys, BlockShape.mapKeys_lps,
          BlockShape.mapKeys_nP, auxTargetClassIdx?_map hf hp.memberNames _ p.nP hps haux hI us
            hpb.2.getAppArgs, mapBinders_length]
        refine SimE.bind (SimV.unwrapOr_same _ _ _) (fun t _ => ?_)
        refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
        exact SimE.bind (SimV.pureT _) (fun kind _ => hrest kind)
      | _ => exact SimE.throw_bind

/-! ## The stream's checked recursors -/

theorem classStreamRecs_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') :
    ∀ (rcs : List (RecShape md)), (∀ rc ∈ rcs, rc.Good P) →
      SimE (fun cvs => ∀ cv ∈ cvs, cv.Good P) (List.map (ConstantVal.mapKeys f))
        (classStreamRecs ops (mkFEnv env) rcs)
        (classStreamRecs ops' (mkFEnv env') (rcs.map (RecShape.mapKeys f)))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | rc :: rcs, h => by
    simp only [List.map_cons, classStreamRecs, checkConstantValF_eq, RecShape.mapKeys_cvR]
    refine SimE.bind (checkConstantVal_sim hops hE (h rc List.mem_cons_self).1)
      (fun cv hcv => ?_)
    refine SimE.bind (classStreamRecs_sim hops hE rcs
      (fun r hr => h r (List.mem_cons_of_mem _ hr))) (fun cvs hcvs => ?_)
    exact SimE.pure' (List.forall_mem_cons.mpr ⟨hcv, hcvs⟩) rfl

/-! ## The class formers -/

theorem classFormerTy_sim {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {cvTas : List (ConstantVal md)} (hcv : ∀ cv ∈ cvTas, cv.Good P) {M : TargetMajor md}
    (hM : M.Good P) :
    SimX P f (classFormerTy (m := CheckM md) (mkFEnv env) cvTas M)
      (classFormerTy (m := CheckM md') (mkFEnv env') (cvTas.map (ConstantVal.mapKeys f))
        (M.mapKeys f)) := by
  unfold classFormerTy
  simp only [TargetMajor.mapKeys_member, TargetMajor.mapKeys_ind, TargetMajor.mapKeys_lvls,
    mkFEnv_find?_fun]
  cases hm : M.member with
  | some t =>
    simp only [getD_map_constantVal, ConstantVal.mapKeys_type]
    exact SimE.pure' (getD_good_constantVal_type hcv t) rfl
  | none =>
    simp only [hE.find _ hM.1]
    cases hc : env.find? M.ind with
    | none => exact SimE.throw'
    | some c =>
      have hg := hE.good _ _ hM.1 hc
      cases c with
      | indInfo cv caps =>
        simp only [Option.map_some, ConstantInfo.mapKeys]
        refine SimE.pure' (Expr.Good.instantiateLevelParams hg.1.2 _ _) ?_
        simp only [ConstantVal.mapKeys_type, ConstantVal.mapKeys_levelParams,
          Expr.mapKeys_instantiateLevelParams]
      | _ => exact SimE.throw'

/-! ## The bare recursor environment -/

theorem consBlockRecsBare_rel (p : BlockShape md) :
    ∀ (m : Nat) (l : List (ConstantVal md × Nat)), (∀ x ∈ l, x.1.Good P) →
      ∀ {e : Env md} {e' : Env md'}, EnvRelG P f L e e' →
        EnvRelG P f L (consBlockRecsBare p m l e)
          (consBlockRecsBare (p.mapKeys f) m (l.map fun x => (x.1.mapKeys f, x.2)) e')
  | _, [], _, _, _, hE => hE
  | m, (cv, n) :: rest, hl, e, e', hE => by
    simp only [List.map_cons, consBlockRecsBare, BlockShape.mapKeys_majorIdxAt,
      BlockShape.mapKeys_rulePrefixAt]
    have hc : (ConstantInfo.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) []).Good P :=
      ⟨hl _ List.mem_cons_self, fun _ h => nomatch h⟩
    exact consBlockRecsBare_rel p (m + 1) rest (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (hE.push hc)

/-- The list `classFeR` conses. -/
def feRList (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md)) (recCls : List Nat) :
    List (ConstantVal md × Nat) :=
  (cvGs.zip recCls).map fun x => (x.1, (Ms.getD x.2 default).nIdx)

theorem classFeR_eq (p : BlockShape md) (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md))
    (recCls : List Nat) (env : Env md) :
    classFeR p Ms cvGs recCls (mkFEnv env) =
      mkFEnv (consBlockRecsBare p 0 (feRList Ms cvGs recCls) env) := by
  unfold classFeR
  rw [consBlockRecsBareF_mkFEnv]
  rfl

theorem feRList_map (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md))
    (recCls : List Nat) :
    feRList (Ms.map (TargetMajor.mapKeys f)) (cvGs.map (ConstantVal.mapKeys f)) recCls =
      (feRList Ms cvGs recCls).map fun x => (x.1.mapKeys f, x.2) := by
  unfold feRList
  simp only [List.zip_map_left, List.map_map]
  congr 1
  funext x
  simp only [Function.comp, Prod.map, id, getD_map_targetMajor, TargetMajor.mapKeys_nIdx]

theorem feRList_good {Ms : List (TargetMajor md)} {cvGs : List (ConstantVal md)}
    (h : ∀ cv ∈ cvGs, cv.Good P) (recCls : List Nat) : ∀ x ∈ feRList Ms cvGs recCls, x.1.Good P := by
  intro x hx
  simp only [feRList, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y.1 (List.of_mem_zip hy).1

theorem classFeR_rel {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    (p : BlockShape md) (Ms : List (TargetMajor md)) {cvGs : List (ConstantVal md)}
    (hcv : ∀ cv ∈ cvGs, cv.Good P) (recCls : List Nat) :
    ∃ e e', classFeR p Ms cvGs recCls (mkFEnv env) = mkFEnv e ∧
      classFeR (p.mapKeys f) (Ms.map (TargetMajor.mapKeys f)) (cvGs.map (ConstantVal.mapKeys f))
        recCls (mkFEnv env') = mkFEnv e' ∧ EnvRelG P f L e e' := by
  refine ⟨_, _, classFeR_eq p Ms cvGs recCls env, classFeR_eq _ _ _ recCls env', ?_⟩
  rw [feRList_map]
  exact consBlockRecsBare_rel p 0 _ (feRList_good hcv recCls) hE

/-! ## The recursor lookup -/

theorem classRecOf_map (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    classRecOf recCls (cvGs.map (ConstantVal.mapKeys f)) t =
      (classRecOf recCls cvGs t).map (Key.map f) := by
  unfold classRecOf
  rw [List.length_map, Option.map_map]
  congr 1
  funext r
  simp only [Function.comp, getD_map_constantVal, ConstantVal.mapKeys_name]

theorem classRecOf_good (hpre : P.Pre) (recCls : List Nat) {cvGs : List (ConstantVal md)}
    (h : ∀ cv ∈ cvGs, cv.Good P) (t : Nat) {r : Key md} (hr : classRecOf recCls cvGs t = some r) :
    r.Good P := by
  unfold classRecOf at hr
  rw [Option.map_eq_some_iff] at hr
  obtain ⟨i, _, rfl⟩ := hr
  exact (getD_good_constantVal hpre h i).1

/-! ## One rule's checks -/

theorem classRuleOk_sim (hops : OpsSim P f L ops ops') {eT eR : Env md} {eT' eR' : Env md'}
    (hT : EnvRelG P f L eT eT') (hR : EnvRelG P f L eR eR') {cvR : ConstantVal md}
    (pw : PropWhen) (n : Nat) {gen : Expr md} (hgen : gen.Good P) :
    SimX P f (classRuleOk ops StructWalkers.plain (mkFEnv eT) (mkFEnv eR) cvR pw n gen)
      (classRuleOk ops' StructWalkers.plain (mkFEnv eT') (mkFEnv eR') (cvR.mapKeys f) pw n
        (gen.mapKeys f)) := by
  unfold classRuleOk
  simp only [Expr.looseBVarsBounded_mapKeys, Expr.hasFvar_mapKeys, mkFEnv_env,
    ConstantVal.mapKeys_levelParams]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (hops.annotate hR 0 gen hgen) (fun genA hA => ?_)
  simp only [Expr.allLevelParamsDefined_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  simp only [StructWalkers.plain_resolve_mkFEnv, constsResolve_ren hR hA]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (hops.inferType hR 0 genA hA) (fun _ _ => ?_)
  rw [Expr.stripLams_mapKeys]
  refine SimE.bind (SimE.unwrapOr'
    (G := fun q : List (Expr md × BinderMeta) × Expr md => Expr.BindersGood P q.1)
    (fun q hq => (Expr.stripLams_good hA hq).1)) (fun q hq => ?_)
  obtain ⟨rbs, body⟩ := q
  refine SimE.ite (by
    simp only [Expr.mapTele]
    rw [all_mapBinders (p := fun b => b.1.constsResolve eT)
      (fun b hb => constsResolve_ren hT (hq b hb))]) (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.ite (by
    simp only [Expr.mapTele]
    rw [all_mapBinders (p := fun b => b.2.pw == pw) (fun b _ => rfl)])
    (fun _ => ?_) (fun _ => SimE.throw_bind)
  simp only [Expr.mapKeys_beq hR.inj hA hgen, exprEqPW_map hR.inj hgen hA]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  exact SimE.pure' hA rfl

/-! ## Key-free readings of the shape -/

theorem blockElimOnlyAtZero_map (p : BlockShape md) (n : Nat) (b s : Bool) :
    blockElimOnlyAtZero (p.mapKeys f) n b s = blockElimOnlyAtZero p n b s := by
  simp only [blockElimOnlyAtZero, BlockShape.mapKeys_resSort, BlockShape.mapKeys_k,
    BlockShape.mapKeys_numCtors]

theorem isMinor_mapKeys (s : ClassSlot md) : (s.mapKeys f).isMinor = s.isMinor := by
  cases s <;> rfl

theorem minorCount_map (slots : List (ClassSlot md)) :
    ((slots.map (ClassSlot.mapKeys f)).filter ClassSlot.isMinor).length =
      (slots.filter ClassSlot.isMinor).length := by
  rw [List.filter_map, List.length_map]
  congr 2
  funext s
  exact isMinor_mapKeys s

end Ix.Kernel.RenRec
