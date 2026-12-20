import IxVM_A_Refinement.Ordinary.ClassicalOps
import IxCK.Kernel.Semantics.Inductives.DeclNativeJ
import IxCK.Kernel.Model.Inductives.BlockData

/-! # The `checkBlockCtors` stage of `DeclBlockRunJ rulesJ` under `oracleOps`

Proves that under `OracleTables` pinning the annotated constructor types and
per-field sorts at the post-formers environment `env₁`, the executed constructor
stages `checkDeclCtor`, `checkDeclCtors`, and `checkBlockCtors` succeed at
`oracleOps T` with the pinned annotated constructors and field sorts. -/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false

/-! ## Basic `oracleOps`, level, and telescope helpers -/

theorem oracleOps_inf_of_some {T : OracleTables} {env : Env .anon} {d : Nat} {e t : Expr .anon}
    (h : T.inf env d e = some t) :
    (oracleOps T).inferType env d e = .ok t := by
  unfold oracleOps; dsimp only; rw [h]

theorem oracleOps_sort_ok_of_exists {T : OracleTables} {env : Env .anon} {d : Nat}
    {t : Expr .anon} (h : ∃ u, rulesJ.sort env d t u) :
    ∃ u, (oracleOps T).ensureSort env d t = .ok u := by
  unfold oracleOps
  dsimp only
  cases hs : T.srt env d t with
  | some u => exact ⟨u, rfl⟩
  | none =>
    classical
    exact ⟨Classical.choose h, by rw [dite_eq_left h]⟩

private theorem level_simplify_eq_zero_of_eval : ∀ (u : Level),
    (∀ φ : LevelParam → Nat, Level.eval φ u = 0) → Level.simplify u = .zero
  | .zero, _ => rfl
  | .succ v, h => by
    have h0 := h (fun _ => 0)
    simp [Level.eval] at h0
  | .param p, h => by
    have h1 := h (fun _ => 1)
    simp [Level.eval] at h1
  | .max a b, h => by
    have ha : ∀ φ, Level.eval φ a = 0 := fun φ => by
      have hφ := h φ
      simp only [Level.eval] at hφ
      omega
    have hb : ∀ φ, Level.eval φ b = 0 := fun φ => by
      have hφ := h φ
      simp only [Level.eval] at hφ
      omega
    simp [Level.simplify, level_simplify_eq_zero_of_eval a ha,
      level_simplify_eq_zero_of_eval b hb, Level.combining]
  | .imax a b, h => by
    have hb : ∀ φ, Level.eval φ b = 0 := fun φ => by
      have hφ := h φ
      simp only [Level.eval] at hφ
      split at hφ
      · assumption
      · omega
    have hsb := level_simplify_eq_zero_of_eval b hb
    simp [Level.simplify, hsb]

private theorem level_isZero_of_eval_zero {u : Level}
    (h : ∀ φ : LevelParam → Nat, Level.eval φ u = 0) :
    Level.isZero u = true := by
  simp [Level.isZero, level_simplify_eq_zero_of_eval u h]

private theorem openPisAtFvars_len :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {o : Expr .anon},
      openPisAtFvars n e d = some (fvs, o) → fvs.length = n
  | 0, _, _, _, _, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.1]; rfl
  | n + 1, e, d, fvs, o, hop => by
    cases e with
    | forallE dom bd bm =>
      simp only [openPisAtFvars] at hop
      cases h1 : openPisAtFvars n (bd.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [h1] at hop; exact nomatch hop
      | some p =>
        rw [h1] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        rw [← hop.1, List.length_cons, openPisAtFvars_len n h1]
    | _ => simp [openPisAtFvars] at hop

private theorem openPisAtFvars_mem_fvar :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {o : Expr .anon},
      openPisAtFvars n e d = some (fvs, o) →
      ∀ x ∈ fvs, ∃ q ty, x = .fvar q ty
  | 0, _, _, _, _, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.1]
    intro _ hx; exact nomatch hx
  | n + 1, e, d, fvs, o, hop => by
    cases e with
    | forallE dom bd bm =>
      simp only [openPisAtFvars] at hop
      cases h1 : openPisAtFvars n (bd.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [h1] at hop; exact nomatch hop
      | some p =>
        rw [h1] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        rw [← hop.1]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨d, dom, rfl⟩
        · exact openPisAtFvars_mem_fvar n h1 x hx
    | _ => simp [openPisAtFvars] at hop

private theorem getAppArgs_mkAppN_const (Tkey : Key .anon) (us : List Level)
    (args : List (Expr .anon)) :
    (Expr.mkAppN (.const Tkey us) args).getAppArgs = args := by
  rw [Expr.getAppArgs_mkAppN]
  simp [Expr.getAppArgs]

private theorem structPsAt_length (o n : Nat) : (structPsAt (md := .anon) o n).length = n := by
  simp [structPsAt]

theorem structCtorResidOk_mkAppN (Tkey : Key .anon) (lps : List LevelParam)
    (nP nF nIdx : Nat) (es : List (Expr .anon)) (hes : es.length = nIdx) :
    structCtorResidOk Tkey lps nP nF nIdx
      (Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) = true := by
  unfold structCtorResidOk
  rw [Expr.getAppFn_mkAppN, getAppArgs_mkAppN_const]
  have hlen : (structPsAt (md := .anon) nF nP).length = nP := structPsAt_length nF nP
  have htake : (structPsAt (md := .anon) nF nP ++ es).take nP = structPsAt nF nP :=
    List.take_left' hlen
  simp [Expr.getAppFn, hlen, hes, htake]

/-! ## Sub-stage runs under `oracleOps` -/

theorem checkConstantVal_oracleOps {T : OracleTables} {env : Env .anon}
    {cv : ConstantVal .anon} {tyA stype : Expr .anon} {u : Level}
    (hfresh : (env.find? cv.name).isNone = true)
    (hres : reservedBasisNames.contains cv.name = false)
    (hproj : cv.name.isProjFnShape = false)
    (hnodup : LevelParam.nodup cv.levelParams = true)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hfv : cv.type.hasFvar = false)
    (hann : T.ann env 0 cv.type = some tyA)
    (hrawLp : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hannLp : tyA.allLevelParamsDefined cv.levelParams = true)
    (hcr : tyA.constsResolve env = true)
    (hinf : T.inf env 0 tyA = some stype)
    (hsrt : (oracleOps T).ensureSort env 0 stype = .ok u) :
    checkConstantVal (oracleOps T) env cv = .ok { cv with type := tyA } := by
  have hisSome : (env.find? cv.name).isSome = false := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hfresh; exact nomatch hfresh
  unfold checkConstantVal
  simp only [hisSome, Bool.false_eq_true, ↓reduceIte, hres, hproj, hnodup, hlb, hfv,
    oracleOps_ann_of_some hann, hrawLp, hannLp, Bool.and_self, hcr,
    oracleOps_inf_of_some hinf, hsrt, bind, Except.bind, pure, Except.pure]

theorem checkConstantVal_oracleOps_of_runJ {T : OracleTables} {env : Env .anon}
    {cv : ConstantVal .anon} {tyA stype : Expr .anon}
    (hrun : ConstantValRunJ rulesJ env cv tyA)
    (hrawLp : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hann : T.ann env 0 cv.type = some tyA)
    (hinf : T.inf env 0 tyA = some stype)
    (hsrt : ∃ u, rulesJ.sort env 0 stype u) :
    checkConstantVal (oracleOps T) env cv = .ok { cv with type := tyA } := by
  obtain ⟨hfresh, hres, hproj, hnodup, hlb, hfv, _, hannLp, hcr, _⟩ := hrun
  obtain ⟨u, hu⟩ := oracleOps_sort_ok_of_exists (T := T) hsrt
  exact checkConstantVal_oracleOps hfresh hres hproj hnodup hlb hfv hann hrawLp hannLp hcr hinf hu

theorem checkStructDomsAt_oracleOps {T : OracleTables} {env : Env .anon} {off : Nat}
    {fvs doms : List (Expr .anon)} :
    ∀ (n : Nat), StructDomsJ rulesJ env off fvs doms n →
      checkStructDomsAt (oracleOps T) env off fvs doms n = .ok ()
  | 0, _ => rfl
  | j + 1, hdoms => by
    obtain ⟨a, b, ha, hb, hde⟩ := hdoms j (Nat.lt_succ_self j)
    have hih := checkStructDomsAt_oracleOps (T := T) j (fun i hi => hdoms i (Nat.lt_succ_of_lt hi))
    unfold checkStructDomsAt
    simp only [ha, hb, unwrapOr, oracleOps_isDefEq_true (T := T) hde,
      bind, Except.bind, pure, Except.pure, ↓reduceIte, hih]

private theorem checkStructFieldSortsI_oracleOps_take {T : OracleTables} {env : Env .anon}
    {isProp large : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr .anon)}
    {sorts : List Level} :
    ∀ (k : Nat), k ≤ sorts.length →
      (∀ i < k, ∃ fv ty u,
        fvs[i]? = some fv ∧
        sorts[i]? = some u ∧
        T.inf env (nP + i) fv.fvarTypeD = some ty ∧
        T.srt env (nP + i) ty = some u ∧
        (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ s) ∧
        (isProp = true → large = true →
          (∀ φ : LevelParam → Nat, Level.eval φ u = 0) ∨ idxArgs.contains fv = true)) →
      checkStructFieldSortsI (oracleOps T) env isProp large s nP fvs idxArgs k =
        .ok (sorts.take k)
  | 0, _, _ => rfl
  | j + 1, hle, hfields => by
    obtain ⟨fv, ty, u, hfv, hu, hinf, hsrt, hdata, hprop⟩ := hfields j (Nat.lt_succ_self j)
    have hih := checkStructFieldSortsI_oracleOps_take j (Nat.le_of_succ_le hle)
      (fun i hi => hfields i (Nat.lt_succ_of_lt hi))
    have htake : sorts.take j ++ [u] = sorts.take (j + 1) := by
      have hj : j < sorts.length := Nat.lt_of_succ_le hle
      have hu' : sorts[j] = u := by
        rw [List.getElem?_eq_getElem hj] at hu
        exact Option.some.inj hu
      rw [← hu', List.take_succ_eq_append_getElem hj]
    unfold checkStructFieldSortsI
    simp only [hfv, unwrapOr, oracleOps_inf_of_some hinf, oracleOps_sort_of_some hsrt,
      bind, Except.bind, pure, Except.pure]
    cases isProp with
    | false =>
      simp only [Bool.not_false, ↓reduceIte,
        oracleOps_leqLevel_true (T := T) (hdata rfl), hih, htake]
    | true =>
      cases large with
      | false =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hih, htake]
      | true =>
        have hcond : (Level.isZero u || idxArgs.contains fv) = true := by
          rcases hprop rfl rfl with hz | hmem
          · rw [level_isZero_of_eval_zero hz]; rfl
          · rw [hmem]; simp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond, hih, htake]

theorem checkStructFieldSortsI_oracleOps {T : OracleTables} {env : Env .anon}
    {isProp large : Bool} {s : Level} {nP n : Nat} {fvs idxArgs : List (Expr .anon)}
    {sorts : List Level}
    (hlen : sorts.length = n)
    (hfields : ∀ i < n, ∃ fv ty u,
      fvs[i]? = some fv ∧
      sorts[i]? = some u ∧
      T.inf env (nP + i) fv.fvarTypeD = some ty ∧
      T.srt env (nP + i) ty = some u ∧
      (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ s) ∧
      (isProp = true → large = true →
        (∀ φ : LevelParam → Nat, Level.eval φ u = 0) ∨ idxArgs.contains fv = true)) :
    checkStructFieldSortsI (oracleOps T) env isProp large s nP fvs idxArgs n = .ok sorts := by
  have h := checkStructFieldSortsI_oracleOps_take (T := T) (env := env) (isProp := isProp)
    (large := large) (s := s) (nP := nP) (fvs := fvs) (idxArgs := idxArgs) (sorts := sorts)
    n (Nat.le_of_eq hlen.symm) hfields
  subst hlen
  simpa [List.take_length] using h

theorem checkStructFieldSortsI_oracleOps_of_fieldSortsJ {T : OracleTables} {env : Env .anon}
    {isProp large : Bool} {s : Level} {nP n : Nat} {fvs idxArgs : List (Expr .anon)}
    {sorts : List Level}
    (hfs : FieldSortsJ rulesJ env isProp large s nP fvs idxArgs n sorts)
    (hpin : ∀ i < n, ∀ fv u, fvs[i]? = some fv → sorts[i]? = some u →
      ∃ ty, T.inf env (nP + i) fv.fvarTypeD = some ty ∧ T.srt env (nP + i) ty = some u) :
    checkStructFieldSortsI (oracleOps T) env isProp large s nP fvs idxArgs n = .ok sorts := by
  refine checkStructFieldSortsI_oracleOps hfs.1 fun i hi => ?_
  obtain ⟨fv, _, u, hfv, hu, _, _, hdata, hprop⟩ := hfs.2 i hi
  obtain ⟨ty, hinf, hsrt⟩ := hpin i hi fv u hfv hu
  exact ⟨fv, ty, u, hfv, hu, hinf, hsrt, hdata, hprop⟩

/-! ## `checkDeclCtor`, `checkDeclCtors`, and `checkBlockCtors` under `oracleOps` -/

/-- Oracle pinning and `rulesJ` witness for one constructor in `checkDeclCtor`. -/
structure CtorOracleSpec (T : OracleTables) (env₀ env : Env .anon)
    (Tkey : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal .anon) (nF : Nat) (cvTa cvCa : ConstantVal .anon)
    (sorts : List Level) : Prop where
  cvRun : ConstantValRunJ rulesJ env cvC cvCa.type
  cvEq : cvCa = { cvC with type := cvCa.type }
  rawLp : cvC.type.allLevelParamsDefined cvC.levelParams = true
  pinAnn : T.ann env 0 cvC.type = some cvCa.type
  pinSort : ∃ stype u, T.inf env 0 cvCa.type = some stype ∧
    (oracleOps T).ensureSort env 0 stype = .ok u
  strip : ∃ cbs es,
    cvCa.type.stripPis (nP + nF) =
      some (cbs, Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) ∧
    es.length = nIdx
  openP : ∃ fvsP crest tfvs trest xFvs idxArgs,
    openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
    openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
    StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP ∧
    openPisAtFvars nF crest nP =
      some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) ∧
    idxArgs.length = nIdx ∧
    (∀ x ∈ xFvs, x.fvarTypeD.constsResolve env₀ = true) ∧
    (∀ e ∈ idxArgs, e.constsResolve env₀ = true) ∧
    FieldSortsJ rulesJ env isProp large resSort nP xFvs idxArgs nF sorts ∧
    (∀ i < nF, ∀ fv u, xFvs[i]? = some fv → sorts[i]? = some u →
      ∃ ty, T.inf env (nP + i) fv.fvarTypeD = some ty ∧ T.srt env (nP + i) ty = some u)

/-- When `env₀ = env` (as in `checkBlockCtors ops env₁ env₁`), the field-domain and
index-expression `constsResolve` guards follow automatically from `cvCa.type.constsResolve env`. -/
theorem CtorOracleSpec.ofSameEnv {T : OracleTables} {env : Env .anon}
    {Tkey : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool}
    {cvC : ConstantVal .anon} {nF : Nat} {cvTa cvCa : ConstantVal .anon}
    {sorts : List Level}
    (cvRun : ConstantValRunJ rulesJ env cvC cvCa.type)
    (cvEq : cvCa = { cvC with type := cvCa.type })
    (rawLp : cvC.type.allLevelParamsDefined cvC.levelParams = true)
    (pinAnn : T.ann env 0 cvC.type = some cvCa.type)
    (pinSort : ∃ stype u, T.inf env 0 cvCa.type = some stype ∧
      (oracleOps T).ensureSort env 0 stype = .ok u)
    (strip : ∃ cbs es,
      cvCa.type.stripPis (nP + nF) =
        some (cbs, Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) ∧
      es.length = nIdx)
    (openP : ∃ fvsP crest tfvs trest xFvs idxArgs,
      openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
      openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
      StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP ∧
      openPisAtFvars nF crest nP =
        some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) ∧
      idxArgs.length = nIdx ∧
      FieldSortsJ rulesJ env isProp large resSort nP xFvs idxArgs nF sorts ∧
      (∀ i < nF, ∀ fv u, xFvs[i]? = some fv → sorts[i]? = some u →
        ∃ ty, T.inf env (nP + i) fv.fvarTypeD = some ty ∧ T.srt env (nP + i) ty = some u)) :
    CtorOracleSpec T env env Tkey lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen, hfs, hpin⟩ :=
    openP
  have hcr : cvCa.type.constsResolve env = true := cvRun.2.2.2.2.2.2.2.2.1
  have hcrestRes : crest.constsResolve env = true :=
    (openPisAtFvars_constsResolve nP hcr hopP).2
  obtain ⟨hxRes, hresidRes⟩ := openPisAtFvars_constsResolve nF hcrestRes hopF
  have hxDomRes : ∀ x ∈ xFvs, x.fvarTypeD.constsResolve env = true := by
    intro x hx
    obtain ⟨q, ty, rfl⟩ := openPisAtFvars_mem_fvar nF hopF x hx
    simpa [Expr.fvarTypeD, Expr.constsResolve] using hxRes (.fvar q ty) hx
  have hidxRes : ∀ e ∈ idxArgs, e.constsResolve env = true := by
    intro e he
    apply Expr.constsResolve_of_mem_getAppArgs _ e hresidRes
    rw [getAppArgs_mkAppN_const]
    exact List.mem_append_right _ he
  exact ⟨cvRun, cvEq, rawLp, pinAnn, pinSort, strip,
    ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen,
      hxDomRes, hidxRes, hfs, hpin⟩⟩

theorem checkDeclCtor_oracleOps {T : OracleTables} {env₀ env : Env .anon}
    {Tkey : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool}
    {cvC : ConstantVal .anon} {nF : Nat} {cvTa cvCa : ConstantVal .anon}
    {sorts : List Level}
    (h : CtorOracleSpec T env₀ env Tkey lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    checkDeclCtor (oracleOps T) env₀ env Tkey lps nP nIdx resSort isProp large cvC nF cvTa =
      .ok (cvCa, sorts) := by
  obtain ⟨hfresh, hres, hproj, hnodup, hlb, hfv, _, hannLp, hcr, _⟩ := h.cvRun
  obtain ⟨stype, u, hinf, hsrt⟩ := h.pinSort
  have hcv : checkConstantVal (oracleOps T) env cvC = .ok cvCa := by
    rw [h.cvEq]
    exact checkConstantVal_oracleOps hfresh hres hproj hnodup hlb hfv h.pinAnn h.rawLp
      hannLp hcr hinf hsrt
  obtain ⟨cbs, es, hstrip, hesLen⟩ := h.strip
  have hresidOk : structCtorResidOk Tkey lps nP nF nIdx
      (Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) = true :=
    structCtorResidOk_mkAppN Tkey lps nP nF nIdx es hesLen
  obtain ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen,
    hxRes, hidxRes, hfs, hpin⟩ := h.openP
  have hfvsLen : fvsP.length = nP := openPisAtFvars_len nP hopP
  have hdomsRun : checkStructDomsAt (oracleOps T) env 0 fvsP (tfvs.map Expr.fvarTypeD) nP =
      .ok () :=
    checkStructDomsAt_oracleOps nP hdoms
  have htakeP : (fvsP ++ idxArgs).take nP = fvsP := List.take_left' hfvsLen
  have hdropP : (fvsP ++ idxArgs).drop nP = idxArgs := List.drop_left' hfvsLen
  have hopenOk :
      ((Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)).getAppFn ==
          Expr.const Tkey (lps.map .param) &&
        (Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)).getAppArgs.take nP == fvsP &&
        (Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)).getAppArgs.length ==
          nP + nIdx) = true := by
    rw [Expr.getAppFn_mkAppN, getAppArgs_mkAppN_const, htakeP]
    simp [Expr.getAppFn, hfvsLen, hidxLen]
  have hxAll : (xFvs.all fun x => x.fvarTypeD.constsResolve env₀) = true :=
    List.all_eq_true.mpr hxRes
  have hidxAll : ((Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)).getAppArgs.drop nP
      |>.all fun e => e.constsResolve env₀) = true := by
    rw [getAppArgs_mkAppN_const, hdropP]
    exact List.all_eq_true.mpr hidxRes
  have hsortsRun : checkStructFieldSortsI (oracleOps T) env isProp large resSort nP xFvs
      ((Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)).getAppArgs.drop nP) nF =
      .ok sorts := by
    rw [getAppArgs_mkAppN_const, hdropP]
    exact checkStructFieldSortsI_oracleOps_of_fieldSortsJ hfs hpin
  unfold checkDeclCtor
  simp only [hcv, hstrip, hresidOk, hopP, hopT, hdomsRun, hopF, hopenOk, hxAll, hidxAll, hsortsRun,
    unwrapOr, bind, Except.bind, pure, Except.pure, ↓reduceIte]

theorem checkDeclCtors_oracleOps {T : OracleTables} {env₀ env : Env .anon}
    {Tkey : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal .anon} :
    ∀ {ctors ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)},
      ctorsA.length = ctors.length →
      sortss.length = ctors.length →
      (∀ j < ctors.length,
        ∃ c cvCa sorts,
          ctors[j]? = some c ∧
          ctorsA[j]? = some (cvCa, c.2) ∧
          sortss[j]? = some sorts ∧
          CtorOracleSpec T env₀ env Tkey lps nP nIdx resSort isProp large
            c.1 c.2 cvTa cvCa sorts) →
      checkDeclCtors (oracleOps T) env₀ env Tkey lps nP nIdx resSort isProp large cvTa ctors =
        .ok (ctorsA, sortss)
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, hlenA, _, _ => by simp at hlenA
  | [], [], _ :: _, _, hlenS, _ => by simp at hlenS
  | _ :: _, [], _, hlenA, _, _ => by simp at hlenA
  | _ :: _, _ :: _, [], _, hlenS, _ => by simp at hlenS
  | c :: cs, ca :: cas, s :: ss, hlenA, hlenS, hctors => by
    obtain ⟨c0, cvCa, sorts0, hc0, hca0, hs0, hspec0⟩ := hctors 0 (Nat.zero_lt_succ _)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc0 hca0 hs0
    subst c0 ca sorts0
    have hhead := checkDeclCtor_oracleOps hspec0
    have htail := checkDeclCtors_oracleOps (ctors := cs) (ctorsA := cas) (sortss := ss)
      (by simpa using hlenA) (by simpa using hlenS) (fun j hj => by
        obtain ⟨cj, cvCaj, sortsj, hcj, hcaj, hsj, hspecj⟩ := hctors (j + 1) (Nat.succ_lt_succ hj)
        exact ⟨cj, cvCaj, sortsj, hcj, hcaj, hsj, hspecj⟩)
    unfold checkDeclCtors
    simp only [hhead, htail, bind, Except.bind, pure, Except.pure]

theorem checkBlockCtors_oracleOps_pairs {T : OracleTables} {env₀ env : Env .anon}
    {p : BlockShape .anon} :
    ∀ {pairs : List (MemberShape .anon × ConstantVal .anon)}
      {ctorsAs : List (List (ConstantVal .anon × Nat))}
      {sortsss : List (List (List Level))},
      ctorsAs.length = pairs.length →
      sortsss.length = pairs.length →
      (∀ i < pairs.length,
        ∃ ms cvTa ctorsA sortss,
          pairs[i]? = some (ms, cvTa) ∧
          ctorsAs[i]? = some ctorsA ∧
          sortsss[i]? = some sortss ∧
          ctorsA.length = ms.ctors.length ∧
          sortss.length = ms.ctors.length ∧
          ∀ j < ms.ctors.length,
            ∃ c cvCa sorts,
              ms.ctors[j]? = some c ∧
              ctorsA[j]? = some (cvCa, c.2) ∧
              sortss[j]? = some sorts ∧
              CtorOracleSpec T env₀ env ms.cvT.name p.lps p.nP ms.nIdx
                p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts) →
      checkBlockCtors (oracleOps T) env₀ env p pairs = .ok (ctorsAs, sortsss)
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, hlenC, _, _ => by simp at hlenC
  | [], [], _ :: _, _, hlenS, _ => by simp at hlenS
  | _ :: _, [], _, hlenC, _, _ => by simp at hlenC
  | _ :: _, _ :: _, [], _, hlenS, _ => by simp at hlenS
  | (ms, cvTa) :: rest, cA :: cAs, sS :: sSs, hlenC, hlenS, hmembers => by
    obtain ⟨ms0, cvTa0, cA0, sS0, hp0, hcA0, hsS0, hlenA0, hlenS0, hctors0⟩ :=
      hmembers 0 (Nat.zero_lt_succ _)
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp0 hcA0 hsS0
    obtain ⟨rfl, rfl⟩ := hp0
    subst cA0 sS0
    have hhead := checkDeclCtors_oracleOps hlenA0 hlenS0 hctors0
    have htail := checkBlockCtors_oracleOps_pairs (pairs := rest) (ctorsAs := cAs)
      (sortsss := sSs) (by simpa using hlenC) (by simpa using hlenS) (fun i hi => by
        obtain ⟨msi, cvTai, cAi, sSi, hpi, hcAi, hsSi, hlenAi, hlenSi, hctorsi⟩ :=
          hmembers (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨msi, cvTai, cAi, sSi, hpi, hcAi, hsSi, hlenAi, hlenSi, hctorsi⟩)
    unfold checkBlockCtors
    simp only [hhead, htail, bind, Except.bind, pure, Except.pure]

theorem checkBlockCtors_oracleOps {T : OracleTables} {env₁ : Env .anon}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hlenT : cvTas.length = p.members.length)
    (hlenC : ctorsAs.length = p.members.length)
    (hlenS : sortsss.length = p.members.length)
    (hmembers : ∀ i < p.members.length,
      ∃ ms cvTa ctorsA sortss,
        p.members[i]? = some ms ∧
        cvTas[i]? = some cvTa ∧
        ctorsAs[i]? = some ctorsA ∧
        sortsss[i]? = some sortss ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorOracleSpec T env₁ env₁ ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts) :
    checkBlockCtors (oracleOps T) env₁ env₁ p.toBlockShape (p.members.zip cvTas) =
      .ok (ctorsAs, sortsss) := by
  have hzipLen : (p.members.zip cvTas).length = p.members.length := by
    simp [List.length_zip, hlenT]
  refine checkBlockCtors_oracleOps_pairs (hlenC.trans hzipLen.symm) (hlenS.trans hzipLen.symm)
    fun i hi => ?_
  have hi' : i < p.members.length := by omega
  obtain ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hcA, hsS, hlenA, hlenS', hctors⟩ :=
    hmembers i hi'
  have hzipAt : (p.members.zip cvTas)[i]? = some (ms, cvTa) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨hms, hcvTa⟩
  exact ⟨ms, cvTa, ctorsA, sortss, hzipAt, hcA, hsS, hlenA, hlenS', hctors⟩

/-! ## `DeclCtorRunJ`, `DeclCtorsRunJ`, and `BlockCtorsRunJ` over `rulesJ` -/

/-- `rulesJ` witness for one constructor in `DeclCtorRunJ`, accepting either `StructDomsJ`
or `SharedStructDomsJ` for parameter-domain agreement. -/
structure CtorSpecJ (env₀ env : Env .anon)
    (Tkey : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal .anon) (nF : Nat) (cvTa cvCa : ConstantVal .anon)
    (sorts : List Level) : Prop where
  cvRun : ConstantValRunJ rulesJ env cvC cvCa.type
  cvEq : cvCa = { cvC with type := cvCa.type }
  strip : ∃ cbs es,
    cvCa.type.stripPis (nP + nF) =
      some (cbs, Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) ∧
    es.length = nIdx
  openP : ∃ fvsP crest tfvs trest xFvs idxArgs,
    openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
    openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
    (StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP ∨
      SharedStructDomsJ rulesJ env fvsP tfvs nP) ∧
    openPisAtFvars nF crest nP =
      some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) ∧
    idxArgs.length = nIdx ∧
    (∀ x ∈ xFvs, x.fvarTypeD.constsResolve env₀ = true) ∧
    (∀ e ∈ idxArgs, e.constsResolve env₀ = true) ∧
    FieldSortsJ rulesJ env isProp large resSort nP xFvs idxArgs nF sorts

/-- When `env₀ = env`, the field-domain and index-expression `constsResolve` guards follow
automatically from `cvCa.type.constsResolve env`. -/
theorem CtorSpecJ.ofSameEnv {env : Env .anon}
    {Tkey : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool}
    {cvC : ConstantVal .anon} {nF : Nat} {cvTa cvCa : ConstantVal .anon}
    {sorts : List Level}
    (cvRun : ConstantValRunJ rulesJ env cvC cvCa.type)
    (cvEq : cvCa = { cvC with type := cvCa.type })
    (strip : ∃ cbs es,
      cvCa.type.stripPis (nP + nF) =
        some (cbs, Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) ∧
      es.length = nIdx)
    (openP : ∃ fvsP crest tfvs trest xFvs idxArgs,
      openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
      openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
      (StructDomsJ rulesJ env 0 fvsP (tfvs.map Expr.fvarTypeD) nP ∨
        SharedStructDomsJ rulesJ env fvsP tfvs nP) ∧
      openPisAtFvars nF crest nP =
        some (xFvs, Expr.mkAppN (.const Tkey (lps.map .param)) (fvsP ++ idxArgs)) ∧
      idxArgs.length = nIdx ∧
      FieldSortsJ rulesJ env isProp large resSort nP xFvs idxArgs nF sorts) :
    CtorSpecJ env env Tkey lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen, hfs⟩ :=
    openP
  have hcr : cvCa.type.constsResolve env = true := cvRun.2.2.2.2.2.2.2.2.1
  have hcrestRes : crest.constsResolve env = true :=
    (openPisAtFvars_constsResolve nP hcr hopP).2
  obtain ⟨hxRes, hresidRes⟩ := openPisAtFvars_constsResolve nF hcrestRes hopF
  have hxDomRes : ∀ x ∈ xFvs, x.fvarTypeD.constsResolve env = true := by
    intro x hx
    obtain ⟨q, ty, rfl⟩ := openPisAtFvars_mem_fvar nF hopF x hx
    simpa [Expr.fvarTypeD, Expr.constsResolve] using hxRes (.fvar q ty) hx
  have hidxRes : ∀ e ∈ idxArgs, e.constsResolve env = true := by
    intro e he
    apply Expr.constsResolve_of_mem_getAppArgs _ e hresidRes
    rw [getAppArgs_mkAppN_const]
    exact List.mem_append_right _ he
  exact ⟨cvRun, cvEq, strip,
    ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen,
      hxDomRes, hidxRes, hfs⟩⟩

theorem declCtorRunJ_rulesJ {env₀ env : Env .anon}
    {Tkey : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool}
    {cvC : ConstantVal .anon} {nF : Nat} {cvTa cvCa : ConstantVal .anon}
    {sorts : List Level}
    (h : CtorSpecJ env₀ env Tkey lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    DeclCtorRunJ rulesJ env₀ env Tkey lps nP nIdx resSort isProp large
      cvC nF cvTa cvCa sorts := by
  have hcv : ConstantValCheckJ rulesJ env cvC cvCa := ⟨cvCa.type, h.cvRun, h.cvEq⟩
  obtain ⟨cbs, es, hstrip, hesLen⟩ := h.strip
  have hresidOk : structCtorResidOk Tkey lps nP nF nIdx
      (Expr.mkAppN (.const Tkey (lps.map .param)) (structPsAt nF nP ++ es)) = true :=
    structCtorResidOk_mkAppN Tkey lps nP nF nIdx es hesLen
  obtain ⟨fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen,
    hxRes, hidxRes, hfs⟩ := h.openP
  exact ⟨hcv, ⟨cbs, _, hstrip, hresidOk⟩,
    fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, hopT, hdoms, hopF, hidxLen,
    hxRes, hidxRes, hfs⟩

theorem declCtorsRunJ_rulesJ {env₀ env : Env .anon}
    {Tkey : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal .anon}
    {ctors ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    (hlenA : ctorsA.length = ctors.length)
    (hlenS : sortss.length = ctors.length)
    (hctors : ∀ j < ctors.length,
      ∃ c cvCa sorts,
        ctors[j]? = some c ∧
        ctorsA[j]? = some (cvCa, c.2) ∧
        sortss[j]? = some sorts ∧
        CtorSpecJ env₀ env Tkey lps nP nIdx resSort isProp large
          c.1 c.2 cvTa cvCa sorts) :
    DeclCtorsRunJ rulesJ env₀ env Tkey lps nP nIdx resSort isProp large
      cvTa ctors ctorsA sortss := by
  refine ⟨hlenA, hlenS, fun j c cA hc hcA => ?_⟩
  have hj : j < ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨c', cvCa, sorts, hc', hcA', hs, hspec⟩ := hctors j hj
  have hcEq : c' = c := Option.some.inj (hc'.symm.trans hc)
  have hcAEq : (cvCa, c'.2) = cA := Option.some.inj (hcA'.symm.trans hcA)
  subst hcEq
  rw [← hcAEq]
  exact ⟨rfl, sorts, hs, declCtorRunJ_rulesJ hspec⟩

theorem blockCtorsRunJ_rulesJ_pairs {env₀ env : Env .anon}
    {p : BlockShape .anon}
    {pairs : List (MemberShape .anon × ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hlenC : ctorsAs.length = pairs.length)
    (hlenS : sortsss.length = pairs.length)
    (hmembers : ∀ i < pairs.length,
      ∃ ms cvTa ctorsA sortss,
        pairs[i]? = some (ms, cvTa) ∧
        ctorsAs[i]? = some ctorsA ∧
        sortsss[i]? = some sortss ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ env₀ env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts) :
    BlockCtorsRunJ rulesJ env₀ env p pairs ctorsAs sortsss := by
  refine ⟨hlenC, hlenS, fun i mc hmc => ?_⟩
  have hi : i < pairs.length := (List.getElem?_eq_some_iff.mp hmc).1
  obtain ⟨ms, cvTa, ctorsA, sortss, hp, hcA, hsS, hlenA, hlenS', hctors⟩ := hmembers i hi
  have hmcEq : (ms, cvTa) = mc := Option.some.inj (hp.symm.trans hmc)
  rw [← hmcEq]
  exact ⟨ctorsA, sortss, hcA, hsS, declCtorsRunJ_rulesJ hlenA hlenS' hctors⟩

theorem blockCtorsRunJ_rulesJ {env₁ : Env .anon}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hlenT : cvTas.length = p.members.length)
    (hlenC : ctorsAs.length = p.members.length)
    (hlenS : sortsss.length = p.members.length)
    (hmembers : ∀ i < p.members.length,
      ∃ ms cvTa ctorsA sortss,
        p.members[i]? = some ms ∧
        cvTas[i]? = some cvTa ∧
        ctorsAs[i]? = some ctorsA ∧
        sortsss[i]? = some sortss ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ env₁ env₁ ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts) :
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas)
      ctorsAs sortsss := by
  have hzipLen : (p.members.zip cvTas).length = p.members.length := by
    simp [List.length_zip, hlenT]
  refine blockCtorsRunJ_rulesJ_pairs (hlenC.trans hzipLen.symm) (hlenS.trans hzipLen.symm)
    fun i hi => ?_
  have hi' : i < p.members.length := by omega
  obtain ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hcA, hsS, hlenA, hlenS', hctors⟩ :=
    hmembers i hi'
  have hzipAt : (p.members.zip cvTas)[i]? = some (ms, cvTa) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨hms, hcvTa⟩
  exact ⟨ms, cvTa, ctorsA, sortss, hzipAt, hcA, hsS, hlenA, hlenS', hctors⟩

#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_inf_of_some
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_sort_ok_of_exists
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structCtorResidOk_mkAppN
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkConstantVal_oracleOps
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkConstantVal_oracleOps_of_runJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStructDomsAt_oracleOps
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStructFieldSortsI_oracleOps
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStructFieldSortsI_oracleOps_of_fieldSortsJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.CtorOracleSpec.ofSameEnv
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkDeclCtor_oracleOps
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkDeclCtors_oracleOps
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockCtors_oracleOps_pairs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockCtors_oracleOps
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.CtorSpecJ.ofSameEnv
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declCtorRunJ_rulesJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declCtorsRunJ_rulesJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCtorsRunJ_rulesJ_pairs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCtorsRunJ_rulesJ
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
