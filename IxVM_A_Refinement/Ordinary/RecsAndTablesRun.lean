import IxVM_A_Refinement.Ordinary.ClassicalOps
import IxCK.Kernel.Semantics.Inductives.DeclNativeRecLateSplitJ
import IxCK.Kernel.Verify.CheckerF

/-! # Recursor, stored-recursor, rule-firing, and projection-table stages over `oracleOps`

Constructs the `.ok` results for the four tail stages of `Ix.Kernel.Semantics.DeclBlockRunJ rulesJ`
over `oracleOps T`:
1. `tgtStoredRules` firing (`rl.fire ≠ .inert`) and `checkTgtRulesFire`,
2. `checkBlockRec` / `genRecCheck`,
3. `checkStoredRecs` / `checkStoredRec`,
4. `checkBlockTables` / `checkStructProjTable`.
-/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false

/-! ## Section 0: Oracle operation helpers -/

theorem oracleOps_infer_of_some {T : OracleTables} {env : Env .anon} {d : Nat}
    {e t : Expr .anon} (h : T.inf env d e = some t) :
    (oracleOps T).inferType env d e = .ok t := by
  unfold oracleOps; dsimp only; rw [h]

theorem oracleOps_infer_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {d : Nat} {e : Expr .anon}
    (hex : ∃ t, rulesJ.infer env d e t) :
    ∃ t, (oracleOps T).inferType env d e = .ok t ∧ rulesJ.infer env d e t := by
  unfold oracleOps; dsimp only
  cases hi : T.inf env d e with
  | some t => exact ⟨t, rfl, hT.inf env d e t hi⟩
  | none =>
    classical
    exact ⟨Classical.choose hex, by rw [dite_eq_left hex], Classical.choose_spec hex⟩

theorem oracleOps_ensureSort_ok {T : OracleTables} {env : Env .anon} {d : Nat}
    {t : Expr .anon} (hex : ∃ u, rulesJ.sort env d t u) :
    ∃ u, (oracleOps T).ensureSort env d t = .ok u := by
  unfold oracleOps; dsimp only
  cases hs : T.srt env d t with
  | some u => exact ⟨u, rfl⟩
  | none =>
    classical
    exact ⟨Classical.choose hex, by rw [dite_eq_left hex]⟩

theorem oracleOps_ensureSort_sound {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {d : Nat} {t : Expr .anon}
    (hex : ∃ u, rulesJ.sort env d t u) :
    ∃ u, (oracleOps T).ensureSort env d t = .ok u ∧ rulesJ.sort env d t u := by
  unfold oracleOps; dsimp only
  cases hs : T.srt env d t with
  | some u => exact ⟨u, rfl, hT.srt env d t u hs⟩
  | none =>
    classical
    exact ⟨Classical.choose hex, by rw [dite_eq_left hex], Classical.choose_spec hex⟩

theorem oracleOps_infer_ensureSort_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {d : Nat} {e : Expr .anon}
    (hinf : ∃ t, rulesJ.infer env d e t)
    (hsort : ∀ t, rulesJ.infer env d e t → ∃ u, rulesJ.sort env d t u) :
    ∃ t u, (oracleOps T).inferType env d e = .ok t ∧
      (oracleOps T).ensureSort env d t = .ok u := by
  obtain ⟨t, ht, hjt⟩ := oracleOps_infer_ok hT hinf
  obtain ⟨u, hu⟩ := oracleOps_ensureSort_ok (T := T) (hsort t hjt)
  exact ⟨t, u, ht, hu⟩

/-! ## Section 1: `tgtStoredRules` firing and `checkTgtRulesFire` -/

theorem sumRules_fire_ne_inert {find? : Key .anon → Option (ConstantInfo .anon)}
    {recName : Key .anon} {nP mI rP : Nat} {recTy : Expr .anon} :
    ∀ {ctors : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)},
      (∀ c ∈ ctors, Expr.recRulePlain recTy mI rP nP c.1.levelParams = true) →
      ∀ rl ∈ sumRules find? recName nP mI rP recTy ctors rhss, rl.fire ≠ .inert
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | c :: cs, rhs :: rhss, hplain, rl, hmem => by
    simp only [sumRules, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · rw [recRuleBits_fire]
      simp only [hplain c List.mem_cons_self, ↓reduceIte]
      intro h; cases h
    · exact sumRules_fire_ne_inert
        (fun c' hc' => hplain c' (List.mem_cons_of_mem _ hc')) rl hrest

theorem auxRuleFireR_ne_inert {resolves : Expr .anon → Bool}
    {cv : ConstantVal .anon} {mI rP nPc : Nat}
    (hsyn : (Expr.nestedRuleSyn resolves cv.levelParams cv.type mI rP nPc).isSome = true) :
    auxRuleFireR resolves cv mI rP nPc ≠ .inert := by
  unfold auxRuleFireR
  cases h : Expr.nestedRuleSyn resolves cv.levelParams cv.type mI rP nPc with
  | none => rw [h] at hsyn; exact nomatch hsyn
  | some p => intro hne; cases hne

theorem tgtStoredRules_fire_ne_inert_of_member
    {find? : Key .anon → Option (ConstantInfo .anon)} {resolves : Expr .anon → Bool}
    {cv : ConstantVal .anon} {mI rP : Nat} {M : TargetMajor .anon} {rhss : List (Expr .anon)}
    {m : Nat} (hmem : M.member = some m)
    (hplain : ∀ c ∈ M.ctors, Expr.recRulePlain cv.type mI rP M.nPc c.1.levelParams = true) :
    ∀ rl ∈ tgtStoredRules find? resolves cv mI rP M rhss, rl.fire ≠ .inert := by
  unfold tgtStoredRules
  rw [hmem]
  exact sumRules_fire_ne_inert hplain

theorem tgtStoredRules_fire_ne_inert_of_aux
    {find? : Key .anon → Option (ConstantInfo .anon)} {resolves : Expr .anon → Bool}
    {cv : ConstantVal .anon} {mI rP : Nat} {M : TargetMajor .anon} {rhss : List (Expr .anon)}
    (haux : M.member = none)
    (hsyn : (Expr.nestedRuleSyn resolves cv.levelParams cv.type mI rP M.nPc).isSome = true) :
    ∀ rl ∈ tgtStoredRules find? resolves cv mI rP M rhss, rl.fire ≠ .inert := by
  unfold tgtStoredRules
  rw [haux]
  intro rl hrl
  obtain ⟨rl₀, _, rfl⟩ := List.mem_map.mp hrl
  exact auxRuleFireR_ne_inert hsyn

theorem tgtStoredRules_fire_ne_inert
    {find? : Key .anon → Option (ConstantInfo .anon)} {resolves : Expr .anon → Bool}
    {cv : ConstantVal .anon} {mI rP : Nat} {M : TargetMajor .anon} {rhss : List (Expr .anon)}
    (hfire : match M.member with
      | some _ => ∀ c ∈ M.ctors, Expr.recRulePlain cv.type mI rP M.nPc c.1.levelParams = true
      | none => (Expr.nestedRuleSyn resolves cv.levelParams cv.type mI rP M.nPc).isSome = true) :
    ∀ rl ∈ tgtStoredRules find? resolves cv mI rP M rhss, rl.fire ≠ .inert := by
  cases hm : M.member with
  | some m =>
    rw [hm] at hfire
    exact tgtStoredRules_fire_ne_inert_of_member hm hfire
  | none =>
    rw [hm] at hfire
    exact tgtStoredRules_fire_ne_inert_of_aux hm hfire

theorem auxRuleFireR_of_auxMajorRead {p : BlockShape .anon} {i nPc : Nat}
    {lps : List LevelParam} {tyG tyS : Expr .anon} {resolves : Expr .anon → Bool}
    {lvls : List Level} {pins : List (Expr .anon)}
    (heq : auxMajorRead p i nPc lps tyS = auxMajorRead p i nPc lps tyG)
    (hgen : auxMajorRead p i nPc lps tyG = some (lvls, pins))
    (hres : ∀ q ∈ pins, resolves q = true) :
    Expr.nestedRuleSyn resolves lps tyS (p.majorIdxAt i) (p.rulePrefixAt i) nPc =
      some (lvls, pins) := by
  have hs : Expr.nestedRuleSyn (fun _ => true) lps tyS (p.majorIdxAt i) (p.rulePrefixAt i) nPc =
      some (lvls, pins) := heq.trans hgen
  unfold Expr.nestedRuleSyn at hs ⊢
  split at hs
  · next hle =>
    rw [ite_eq_left hle]
    cases hst : tyS.stripPis (p.majorIdxAt i) with
    | none => rw [hst] at hs; exact nomatch hs
    | some pair =>
      rcases pair with ⟨bs, body⟩
      rw [hst] at hs
      cases h2 : body with
      | forallE dom body' bm =>
        rw [h2] at hs
        dsimp only at hs ⊢
        cases hfn : dom.getAppFn with
        | const D ls =>
          rw [hfn] at hs
          dsimp only at hs ⊢
          split at hs
          · next hcond =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
            obtain ⟨h1, h2', h3, h4, h5⟩ := hcond
            have h4' : ((dom.getAppArgs.take nPc).map
                (Expr.lowerBVars (p.majorIdxAt i - p.rulePrefixAt i) 0)).all
                (fun q => !q.hasFvar && q.looseBVarsBounded (p.rulePrefixAt i) &&
                  resolves q && q.allLevelParamsDefined lps) = true := by
              rw [List.all_eq_true] at h4 ⊢
              intro q hq
              have hq0 := h4 q hq
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq0 ⊢
              exact ⟨⟨⟨hq0.1.1.1, hq0.1.1.2⟩, hres q hq⟩, hq0.2⟩
            exact ite_eq_left ⟨h1, h2', h3, h4', h5⟩
          · exact nomatch hs
        | _ => rw [hfn] at hs; exact nomatch hs
      | _ => rw [h2] at hs; exact nomatch hs
  · exact nomatch hs

theorem checkTgtRulesFire_ok {find? : Key .anon → Option (ConstantInfo .anon)}
    {resolves : Expr .anon → Bool} {p : BlockShape .anon} :
    ∀ (i : Nat) (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      (∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some t →
        ∀ rl ∈ tgtStoredRules find? resolves t.1 (p.majorIdxAt (i + j)) (p.rulePrefixAt (i + j))
          t.2.1 t.2.2, rl.fire ≠ .inert) →
      checkTgtRulesFire (m := CheckM .anon) find? resolves p i out = .ok ()
  | _, [], _ => rfl
  | i, (cv, M, rhss) :: rest, hfire => by
    have hhead : (tgtStoredRules find? resolves cv (p.majorIdxAt i) (p.rulePrefixAt i) M rhss).all
        (·.fire != .inert) = true := by
      rw [List.all_eq_true]
      intro rl hrl
      have hne := hfire 0 (cv, M, rhss) rfl rl (by simpa using hrl)
      exact bne_iff_ne.mpr hne
    have htail : checkTgtRulesFire (m := CheckM .anon) find? resolves p (i + 1) rest = .ok () := by
      refine checkTgtRulesFire_ok (i + 1) rest fun j t ht rl hrl => ?_
      have := hfire (j + 1) t (by simpa using ht) rl
      rw [show i + (j + 1) = i + 1 + j by omega] at this
      exact this hrl
    unfold checkTgtRulesFire
    simp only [hhead, ↓reduceIte, htail]

/-! ## Section 2: `checkBlockRec` and `genRecCheck` over `oracleOps T` -/

theorem blockRecLeanKeysOk_anon {p : BlockShape .anon} (hk : 0 < p.k) :
    blockRecLeanKeysOk p = true := by
  unfold blockRecLeanKeysOk
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro rc hrc
    have hlt : rc.tgt < p.k := of_decide_eq_true (List.mem_filter.mp hrc).2
    have hlen : rc.tgt < p.memberNames.length := by
      simpa [BlockShape.memberNames, BlockShape.k] using hlt
    cases hget : p.memberNames[rc.tgt]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
    | some n =>
      cases n <;> rfl
  · intro x _
    cases hhd : p.memberNames.head? with
    | none =>
      have hnil := List.head?_eq_none_iff.mp hhd
      have : p.memberNames.length = 0 := by simp [hnil]
      simp only [BlockShape.memberNames, List.length_map] at this
      unfold BlockShape.k at hk
      omega
    | some n0 =>
      cases n0 <;> rfl

theorem blockLargeElimAllowed_of_eq {p : BlockShape .anon} {nested : Bool}
    (heq : p.large = p.resSort.isNeverZero) :
    (p.large && !blockLargeElimAllowed p nested) = false := by
  cases hz : p.resSort.isNeverZero <;> simp [blockLargeElimAllowed, heq, hz]

theorem targetRecPins_ok {p : BlockShape .anon} {block : List (ConstantInfo .anon)}
    (hk : 0 < p.k)
    (hlps : blockRecLpsOk p = true)
    (hunres : blockRecNamesUnreserved p = true)
    (hown : (p.recs.filter (fun rc => decide (rc.tgt < p.k))).map (·.tgt) = List.range p.k)
    (hnd : (p.recs.map (·.cvR.name)).Nodup)
    (hsplit : ∃ cvTs cs rs, blockSplit block = some (cvTs, cs, rs) ∧
      cvTs.length = p.k ∧ rs.length = p.recs.length ∧
      p.allCtors.map (·.1.name) = cs.map (·.1.name)) :
    targetRecPins (m := CheckM .anon) p block = .ok () := by
  have hnameSet : blockRecNameSetOk { p with recs := p.recs.filter fun rc => decide (rc.tgt < p.k) } = true := by
    unfold blockRecNameSetOk
    rw [Bool.and_eq_true]
    constructor
    · have hlen : (p.recs.filter fun rc => decide (rc.tgt < p.k)).length = p.k := by
        have := congrArg List.length hown
        simpa using this
      rw [List.length_map, hlen]
      exact beq_self_eq_true _
    · rw [decide_eq_true_eq]
      exact hnd.sublist ((List.filter_sublist).map _)
  have hlean : blockRecLeanKeysOk p = true := blockRecLeanKeysOk_anon hk
  obtain ⟨cvTs, cs, rs, hs, hcvLen, hrsLen, hctors⟩ := hsplit
  unfold targetRecPins
  simp only [hlps, hunres, hnameSet, hown, beq_self_eq_true, hlean, hnd, hs, hcvLen, hrsLen,
    hctors, Bool.and_self, ↓reduceIte, pure, Except.pure]

theorem checkConstantValF_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {cv : ConstantVal .anon} {tyA : Expr .anon}
    (hfresh : env.find? cv.name = none)
    (hunres : reservedBasisNames.contains cv.name = false)
    (hnproj : cv.name.isProjFnShape = false)
    (hlpsNd : LevelParam.nodup cv.levelParams = true)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hnfv : cv.type.hasFvar = false)
    (hlpsDef : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hann : T.ann env 0 cv.type = some tyA)
    (hlpsDefA : tyA.allLevelParamsDefined cv.levelParams = true)
    (hresA : tyA.constsResolve env = true)
    (hinf : ∃ s, rulesJ.infer env 0 tyA s)
    (hsort : ∀ s, rulesJ.infer env 0 tyA s → ∃ u, rulesJ.sort env 0 s u) :
    checkConstantValF (oracleOps T) (mkFEnv env) cv = .ok { cv with type := tyA } := by
  obtain ⟨s, u, hs, hu⟩ := oracleOps_infer_ensureSort_ok hT hinf hsort
  have hfindF : (mkFEnv env).find? cv.name = none := by
    rw [mkFEnv_find?]; exact hfresh
  have hresF : tyA.constsResolveF (mkFEnv env) = true := by
    rw [constsResolveF_eq]; exact hresA
  unfold checkConstantValF
  simp only [hfindF, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hunres, hnproj,
    hlpsNd, hlb, hnfv, hlpsDef, hlpsDefA, Bool.and_self, hresF, mkFEnv_env,
    oracleOps_ann_of_some hann, hs, hu, bind, Except.bind, pure, Except.pure]

theorem classStreamRecs_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} :
    ∀ {rcs : List (RecShape .anon)} {tyAs : List (Expr .anon)},
      rcs.length = tyAs.length →
      (∀ (j : Nat) (rc : RecShape .anon) (tyA : Expr .anon),
        rcs[j]? = some rc → tyAs[j]? = some tyA →
        env.find? rc.cvR.name = none ∧
        reservedBasisNames.contains rc.cvR.name = false ∧
        rc.cvR.name.isProjFnShape = false ∧
        LevelParam.nodup rc.cvR.levelParams = true ∧
        rc.cvR.type.looseBVarsBounded 0 = true ∧
        rc.cvR.type.hasFvar = false ∧
        rc.cvR.type.allLevelParamsDefined rc.cvR.levelParams = true ∧
        T.ann env 0 rc.cvR.type = some tyA ∧
        tyA.allLevelParamsDefined rc.cvR.levelParams = true ∧
        tyA.constsResolve env = true ∧
        (∃ s, rulesJ.infer env 0 tyA s) ∧
        (∀ s, rulesJ.infer env 0 tyA s → ∃ u, rulesJ.sort env 0 s u)) →
      classStreamRecs (oracleOps T) (mkFEnv env) rcs =
        .ok ((rcs.zip tyAs).map fun (rc, tyA) => { rc.cvR with type := tyA })
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | rc :: rcs, tyA :: tyAs, hlen, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h 0 rc tyA rfl rfl
    have hhead := checkConstantValF_oracle_ok hT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have htail := classStreamRecs_oracle_ok hT (by simpa using hlen)
      (fun j rc' tyA' hrc' htyA' => h (j + 1) rc' tyA' (by simpa using hrc') (by simpa using htyA'))
    unfold classStreamRecs
    simp only [hhead, htail, bind, Except.bind, pure, Except.pure, List.zip_cons_cons, List.map_cons]

theorem classConstOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {cv : ConstantVal .anon}
    (hfresh : env.find? cv.name = none)
    (hunres : reservedBasisNames.contains cv.name = false)
    (hnproj : cv.name.isProjFnShape = false)
    (hlpsNd : LevelParam.nodup cv.levelParams = true)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hnfv : cv.type.hasFvar = false)
    (hlpsDef : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hres : cv.type.constsResolve env = true)
    (hinf : ∃ s, rulesJ.infer env 0 cv.type s)
    (hsort : ∀ s, rulesJ.infer env 0 cv.type s → ∃ u, rulesJ.sort env 0 s u) :
    classConstOk (oracleOps T) (mkFEnv env) cv = .ok cv := by
  obtain ⟨s, u, hs, hu⟩ := oracleOps_infer_ensureSort_ok hT hinf hsort
  have hfindF : (mkFEnv env).find? cv.name = none := by
    rw [mkFEnv_find?]; exact hfresh
  have hresF : cv.type.constsResolveF (mkFEnv env) = true := by
    rw [constsResolveF_eq]; exact hres
  unfold classConstOk
  simp only [hfindF, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hunres, hnproj,
    hlpsNd, hlb, hnfv, hlpsDef, hresF, mkFEnv_env, hs, hu, bind, Except.bind, pure,
    Except.pure]

theorem classRecTyOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {g : ClassGen .anon} {k : Nat} {rc : RecShape .anon}
    {cvRi : ConstantVal .anon} {c : Nat} {gty : Expr .anon}
    (htgt : rc.tgt = (g.cls.getD c default).member.getD k)
    (hrP : rc.rP = g.nP + g.slots.length)
    (hmI : rc.mI = rc.rP + (g.cls.getD c default).nIdx)
    (hgty : classGenRecTy g c = some gty)
    (hfresh : env.find? rc.cvR.name = none)
    (hunres : reservedBasisNames.contains rc.cvR.name = false)
    (hnproj : rc.cvR.name.isProjFnShape = false)
    (hlpsNd : LevelParam.nodup rc.cvR.levelParams = true)
    (hlb : gty.looseBVarsBounded 0 = true)
    (hnfv : gty.hasFvar = false)
    (hlpsDef : gty.allLevelParamsDefined rc.cvR.levelParams = true)
    (hres : gty.constsResolve env = true)
    (hinf : ∃ s, rulesJ.infer env 0 gty s)
    (hsort : ∀ s, rulesJ.infer env 0 gty s → ∃ u, rulesJ.sort env 0 s u)
    (hdefeq : rulesJ.defeq env 0 cvRi.type gty) :
    classRecTyOk (oracleOps T) (mkFEnv env) g k rc cvRi c = .ok { rc.cvR with type := gty } := by
  have hconst := classConstOk_oracle_ok (cv := { rc.cvR with type := gty })
    hT hfresh hunres hnproj hlpsNd hlb hnfv hlpsDef hres hinf hsort
  have hdeq : (oracleOps T).isDefEq env 0 cvRi.type gty = .ok true :=
    oracleOps_isDefEq_true hdefeq
  unfold classRecTyOk
  simp only [htgt, hrP, hmI, beq_self_eq_true, Bool.and_self, ↓reduceIte, hgty, unwrapOr,
    hconst, mkFEnv_env, hdeq, bind, Except.bind, pure, Except.pure]

theorem classRecTysOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {g : ClassGen .anon} {k : Nat} :
    ∀ {rcs : List (RecShape .anon)} {cvRis : List (ConstantVal .anon)} {cs : List Nat}
      {gtys : List (Expr .anon)},
      rcs.length = cvRis.length →
      rcs.length = cs.length →
      rcs.length = gtys.length →
      (∀ (j : Nat) (rc : RecShape .anon) (cvRi : ConstantVal .anon) (c : Nat) (gty : Expr .anon),
        rcs[j]? = some rc → cvRis[j]? = some cvRi → cs[j]? = some c → gtys[j]? = some gty →
        rc.tgt = (g.cls.getD c default).member.getD k ∧
        rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx ∧
        classGenRecTy g c = some gty ∧
        env.find? rc.cvR.name = none ∧
        reservedBasisNames.contains rc.cvR.name = false ∧
        rc.cvR.name.isProjFnShape = false ∧
        LevelParam.nodup rc.cvR.levelParams = true ∧
        gty.looseBVarsBounded 0 = true ∧
        gty.hasFvar = false ∧
        gty.allLevelParamsDefined rc.cvR.levelParams = true ∧
        gty.constsResolve env = true ∧
        (∃ s, rulesJ.infer env 0 gty s) ∧
        (∀ s, rulesJ.infer env 0 gty s → ∃ u, rulesJ.sort env 0 s u) ∧
        rulesJ.defeq env 0 cvRi.type gty) →
      classRecTysOk (oracleOps T) (mkFEnv env) g k rcs cvRis cs =
        .ok ((rcs.zip gtys).map fun (rc, gty) => { rc.cvR with type := gty })
  | [], [], [], [], _, _, _, _ => rfl
  | rc :: rcs, cvRi :: cvRis, c :: cs, gty :: gtys, h1, h2, h3, hall => by
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩ :=
      hall 0 rc cvRi c gty rfl rfl rfl rfl
    have hhead := classRecTyOk_oracle_ok hT p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    have htail := classRecTysOk_oracle_ok hT (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (fun j rc' cvRi' c' gty' a b c0 d =>
        hall (j + 1) rc' cvRi' c' gty' (by simpa using a) (by simpa using b)
          (by simpa using c0) (by simpa using d))
    unfold classRecTysOk
    simp only [hhead, htail, bind, Except.bind, pure, Except.pure, List.zip_cons_cons, List.map_cons]
  | [], _ :: _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3

theorem classRuleDatumOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {pw : PropWhen} {rP : Nat} {rest ty : Expr .anon}
    (hdatum : rP = 0 ∨
      match rest.lamPw with
      | some pwI => pw = pwI
      | none =>
        typeSortPW (fun _ => none) ty = some pw ∨
        ((∃ tt, rulesJ.infer env rP ty tt) ∧
          ∀ tt, rulesJ.infer env rP ty tt →
            (∃ v, rulesJ.sort env rP tt v) ∧
            ∀ v, rulesJ.sort env rP tt v → Level.zeronessOf v = pw)) :
    classRuleDatumOk (oracleOps T) env pw rP rest ty = .ok () := by
  unfold classRuleDatumOk
  rcases hdatum with rfl | h
  · simp [pure, Except.pure]
  · by_cases hr0 : rP = 0
    · simp [hr0, pure, Except.pure]
    · have hne : (rP == 0) = false := beq_false_of_ne hr0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hlam : rest.lamPw with
      | some pwI =>
        rw [hlam] at h
        simp [h, pure, Except.pure]
      | none =>
        rw [hlam] at h
        rcases h with hpw | ⟨hinf, hsort⟩
        · simp [hpw, pure, Except.pure]
        · by_cases hpw : (typeSortPW (fun _ => none) ty == some pw) = true
          · simp [hpw, pure, Except.pure]
          · simp only [hpw, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨tt, htt, hjtt⟩ := oracleOps_infer_ok hT hinf
            obtain ⟨hvs, hzv⟩ := hsort tt hjtt
            obtain ⟨v, hv, hjv⟩ := oracleOps_ensureSort_sound hT hvs
            simp only [htt, hv, hzv v hjv, beq_self_eq_true, ↓reduceIte,
              bind, Except.bind, pure, Except.pure]

theorem classRuleOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {feT feR : FEnv .anon} {cvR : ConstantVal .anon} {pw : PropWhen}
    {rP n : Nat} {gen rest : Expr .anon} {rbs : List (Expr .anon × BinderMeta)}
    {rbody : Expr .anon}
    (hlb : gen.looseBVarsBounded 0 = true)
    (hnfv : gen.hasFvar = false)
    (hlps : gen.allLevelParamsDefined cvR.levelParams = true)
    (hresR : gen.constsResolveF feR = true)
    (hopen : ∃ fvs, openLamsAtFvars rP gen 0 = some (fvs, rest))
    (hinf : ∃ ty, rulesJ.infer feR.env rP rest ty)
    (hdatum : ∀ ty, rulesJ.infer feR.env rP rest ty →
      rP = 0 ∨
      match rest.lamPw with
      | some pwI => pw = pwI
      | none =>
        typeSortPW (fun _ => none) ty = some pw ∨
        ((∃ tt, rulesJ.infer feR.env rP ty tt) ∧
          ∀ tt, rulesJ.infer feR.env rP ty tt →
            (∃ v, rulesJ.sort feR.env rP tt v) ∧
            ∀ v, rulesJ.sort feR.env rP tt v → Level.zeronessOf v = pw))
    (hstrip : gen.stripLams n = some (rbs, rbody))
    (hresT : rbs.all (fun b => b.1.constsResolveF feT) = true)
    (hpw : rbs.all (fun b => b.2.pw == pw) = true) :
    classRuleOk (oracleOps T) .plain feT feR cvR pw rP n gen = .ok gen := by
  obtain ⟨fvs, hfvs⟩ := hopen
  obtain ⟨ty, hty, hjty⟩ := oracleOps_infer_ok hT hinf
  have hd := classRuleDatumOk_oracle_ok hT (hdatum ty hjty)
  unfold classRuleOk
  simp only [hlb, hnfv, Bool.not_false, Bool.and_self, ↓reduceIte, hlps, StructWalkers.plain,
    hresR, hfvs, unwrapOr, hty, hd, hstrip, hresT, hpw, bind, Except.bind, pure, Except.pure]

theorem classRulesOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {feT feR : FEnv .anon} {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {cvR : ConstantVal .anon} {pw : PropWhen} {c : Nat} :
    ∀ {xs : List (ClassCtor .anon)} {gens : List (Expr .anon)},
      xs.length = gens.length →
      (∀ (j : Nat) (x : ClassCtor .anon) (gen : Expr .anon),
        xs[j]? = some x → gens[j]? = some gen →
        classGenRule g recOf (cvR.levelParams.map .param) c x = some gen ∧
        let n := g.nP + g.slots.length + x.nF
        gen.looseBVarsBounded 0 = true ∧
        gen.hasFvar = false ∧
        gen.allLevelParamsDefined cvR.levelParams = true ∧
        gen.constsResolveF feR = true ∧
        (∃ fvs rest, openLamsAtFvars n gen 0 = some (fvs, rest) ∧
          (∃ ty, rulesJ.infer feR.env n rest ty) ∧
          (∀ ty, rulesJ.infer feR.env n rest ty →
            n = 0 ∨
            match rest.lamPw with
            | some pwI => pw = pwI
            | none =>
              typeSortPW (fun _ => none) ty = some pw ∨
              ((∃ tt, rulesJ.infer feR.env n ty tt) ∧
                ∀ tt, rulesJ.infer feR.env n ty tt →
                  (∃ v, rulesJ.sort feR.env n tt v) ∧
                  ∀ v, rulesJ.sort feR.env n tt v → Level.zeronessOf v = pw))) ∧
        ∃ rbs rbody, gen.stripLams n = some (rbs, rbody) ∧
          rbs.all (fun b => b.1.constsResolveF feT) = true ∧
          rbs.all (fun b => b.2.pw == pw) = true) →
      classRulesOk (oracleOps T) .plain feT feR g recOf cvR pw c xs = .ok gens
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | x :: xs, gen :: gens, hlen, hall => by
    obtain ⟨hgen, hlb, hnfv, hlps, hresR, ⟨fvs, rest, hopen, hinf, hdatum⟩,
      ⟨rbs, rbody, hstrip, hresT, hpw⟩⟩ := hall 0 x gen rfl rfl
    have hhead := classRuleOk_oracle_ok hT hlb hnfv hlps hresR ⟨fvs, hopen⟩
      hinf hdatum hstrip hresT hpw
    have htail := classRulesOk_oracle_ok hT (by simpa using hlen)
      (fun j x' gen' hx' hgen' =>
        hall (j + 1) x' gen' (by simpa using hx') (by simpa using hgen'))
    unfold classRulesOk
    simp only [hgen, unwrapOr, hhead, htail, bind, Except.bind, pure, Except.pure]

theorem classRecsRulesOk_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {feT feR : FEnv .anon} {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {pw : PropWhen} :
    ∀ {cvGs : List (ConstantVal .anon)} {recCls : List Nat} {rhssList : List (List (Expr .anon))},
      cvGs.length = recCls.length →
      cvGs.length = rhssList.length →
      (∀ (j : Nat) (cvG : ConstantVal .anon) (c : Nat) (gens : List (Expr .anon)),
        cvGs[j]? = some cvG → recCls[j]? = some c → rhssList[j]? = some gens →
        (g.ctors.getD c []).length = gens.length ∧
        ∀ (k : Nat) (x : ClassCtor .anon) (gen : Expr .anon),
          (g.ctors.getD c [])[k]? = some x → gens[k]? = some gen →
          classGenRule g recOf (cvG.levelParams.map .param) c x = some gen ∧
          let n := g.nP + g.slots.length + x.nF
          gen.looseBVarsBounded 0 = true ∧
          gen.hasFvar = false ∧
          gen.allLevelParamsDefined cvG.levelParams = true ∧
          gen.constsResolveF feR = true ∧
          (∃ fvs rest, openLamsAtFvars n gen 0 = some (fvs, rest) ∧
            (∃ ty, rulesJ.infer feR.env n rest ty) ∧
            (∀ ty, rulesJ.infer feR.env n rest ty →
              n = 0 ∨
              match rest.lamPw with
              | some pwI => pw = pwI
              | none =>
                typeSortPW (fun _ => none) ty = some pw ∨
                ((∃ tt, rulesJ.infer feR.env n ty tt) ∧
                  ∀ tt, rulesJ.infer feR.env n ty tt →
                    (∃ v, rulesJ.sort feR.env n tt v) ∧
                    ∀ v, rulesJ.sort feR.env n tt v → Level.zeronessOf v = pw))) ∧
          ∃ rbs rbody, gen.stripLams n = some (rbs, rbody) ∧
            rbs.all (fun b => b.1.constsResolveF feT) = true ∧
            rbs.all (fun b => b.2.pw == pw) = true) →
      classRecsRulesOk (oracleOps T) .plain feT feR g recOf pw cvGs recCls =
        .ok ((cvGs.zip (recCls.zip rhssList)).map fun (cvG, c, gens) =>
          (cvG, g.cls.getD c default, gens))
  | [], [], [], _, _, _ => rfl
  | cvG :: cvGs, c :: cs, gens :: rhssList, h1, h2, hall => by
    obtain ⟨hlen, hrules⟩ := hall 0 cvG c gens rfl rfl rfl
    have hhead := classRulesOk_oracle_ok hT hlen hrules
    have htail := classRecsRulesOk_oracle_ok hT (by simpa using h1) (by simpa using h2)
      (fun j cvG' c' gens' a b d =>
        hall (j + 1) cvG' c' gens' (by simpa using a) (by simpa using b) (by simpa using d))
    unfold classRecsRulesOk
    simp only [hhead, htail, bind, Except.bind, pure, Except.pure, List.zip_cons_cons, List.map_cons]
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

/-- Per-component parameter defeq over `oracleOps T`. -/
theorem targetParamsDefEq_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {d : Nat} {absM : Expr .anon → Expr .anon} {pfvs : List (Expr .anon)} :
    ∀ {as bs : List (Expr .anon)},
      as.length = bs.length →
      (∀ (j : Nat) (a b : Expr .anon), as[j]? = some a → bs[j]? = some b →
        a.bvarB = 0 ∧ b.bvarB = 0 ∧ a.fvarB ≤ pfvs.length ∧ b.fvarB ≤ pfvs.length ∧
        let a' := absM (targetCanonParams pfvs a)
        let b' := absM (targetCanonParams pfvs b)
        a' = b' ∨
          ((∃ ta, rulesJ.infer env d a' ta) ∧ (∃ tb, rulesJ.infer env d b' tb) ∧
            rulesJ.defeq env d a' b')) →
      targetParamsDefEq (oracleOps T) env d absM pfvs as bs = .ok true
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hall => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall 0 a b rfl rfl
    have htail := targetParamsDefEq_oracle_ok hT (by simpa using hlen)
      (fun j a' b' ha' hb' => hall (j + 1) a' b' (by simpa using ha') (by simpa using hb'))
    unfold targetParamsDefEq
    simp only [h1, h2, h3, h4, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    rcases h5 with heq | ⟨ha, hb, hdeq⟩
    · simp [heq, htail]
    · by_cases hsyn : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = true
      · simp [hsyn, htail]
      · obtain ⟨ta, hta, _⟩ := oracleOps_infer_ok hT ha
        obtain ⟨tb, htb, _⟩ := oracleOps_infer_ok hT hb
        have hdeq' := oracleOps_isDefEq_true (T := T) hdeq
        simp only [hsyn, Bool.false_eq_true, ↓reduceIte, hta, htb, hdeq', bind, Except.bind, htail]

/-- Class-node matching over `oracleOps T`. -/
theorem targetClassMatch_oracle_ok {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {pfvs : List (Expr .anon)} {us lvls : List Level} {ds eds : List (Expr .anon)}
    (hlvls : Level.isEquivList us lvls = some true)
    (hlen : ds.length = eds.length)
    (hds : ∀ (j : Nat) (a b : Expr .anon), ds[j]? = some a → eds[j]? = some b →
      a.bvarB = 0 ∧ b.bvarB = 0 ∧ a.fvarB ≤ pfvs.length ∧ b.fvarB ≤ pfvs.length ∧
      let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length)
      let a' := absM (targetCanonParams pfvs a)
      let b' := absM (targetCanonParams pfvs b)
      a' = b' ∨
        ((∃ ta, rulesJ.infer env (pfvs.length + formerTys.length) a' ta) ∧
          (∃ tb, rulesJ.infer env (pfvs.length + formerTys.length) b' tb) ∧
          rulesJ.defeq env (pfvs.length + formerTys.length) a' b')) :
    targetClassMatch (oracleOps T) env p formerTys pfvs us ds lvls eds = .ok true := by
  unfold targetClassMatch
  simp only [hlvls, beq_self_eq_true, ↓reduceIte]
  exact targetParamsDefEq_oracle_ok hT hlen hds

/-- Class former type lookup at `mkFEnv env`. -/
theorem classFormerTy_ok {env : Env .anon} {cvTas : List (ConstantVal .anon)}
    {M : TargetMajor .anon} {ty : Expr .anon}
    (h : match M.member with
      | some t => ty = (cvTas.getD t default).type
      | none => ∃ cv caps, env.find? M.ind = some (.indInfo cv caps) ∧
          ty = cv.type.instantiateLevelParams cv.levelParams M.lvls) :
    classFormerTy (m := CheckM .anon) (mkFEnv env) cvTas M = .ok ty := by
  unfold classFormerTy
  cases hm : M.member with
  | some t =>
    rw [hm] at h
    subst h
    rfl
  | none =>
    rw [hm] at h
    obtain ⟨cv, caps, hfind, rfl⟩ := h
    rw [mkFEnv_find?, hfind]
    rfl

/-- Full `genRecCheck` over `oracleOps T`, parameterized cleanly by its sub-stages. -/
theorem genRecCheck_oracle_ok {T : OracleTables}
    {env : Env .anon} {p : BlockShape .anon} {nestedBit : Bool}
    {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {cvTas cvRis cvGs : List (ConstantVal .anon)} {block : List (ConstantInfo .anon)}
    {ctors : List (List (ClassCtor .anon))} {formerTysC : List (Expr .anon)}
    {pre : List (Expr .anon × BinderMeta)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hpins : targetRecPins (m := CheckM .anon) p block = .ok ())
    (hstream : classStreamRecs (oracleOps T) (mkFEnv env) p.recs = .ok cvRis)
    (hk : 0 < p.k)
    (helim : (p.large && !blockLargeElimAllowed p (nestedBit || Ms.any (·.member.isNone))) = false)
    (hnfs : classesNfs (oracleOps T) env p (cvTas.map (·.type)) tbl Ms = .ok Ms')
    (hctors : classesCtors (oracleOps T) env p (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors)
    (hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum)
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env) cvTas) = .ok formerTysC)
    (hpre : (⟨p.nP, params, Ms', formerTysC, rd.slots, ctors, structElimLevel p.elim p.large, []⟩ :
      ClassGen .anon).prefixBinders = some pre)
    (hrecTys : classRecTysOk (oracleOps T) (mkFEnv env)
      ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors, structElimLevel p.elim p.large, pre⟩
      p.k p.recs cvRis rd.recCls = .ok cvGs)
    (hrules : classRecsRulesOk (oracleOps T) .plain (mkFEnv env)
      (classFeR p Ms' cvGs rd.recCls (mkFEnv env))
      ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors, structElimLevel p.elim p.large, pre⟩
      (classRecOf rd.recCls cvGs) (Level.zeronessOf (structElimLevel p.elim p.large))
      cvGs rd.recCls = .ok out) :
    genRecCheck (ShadowOps.ofOps (oracleOps T)) (mkFEnv env) p nestedBit params tbl rd Ms
      cvTas block = .ok out := by
  unfold genRecCheck
  simp only [ShadowOps.ofOps, hpins, hstream, hk, ↓reduceIte,
    helim, Bool.false_eq_true, mkFEnv_env, hnfs, hctors, hminors, beq_self_eq_true,
    hformers, hpre, unwrapOr, hrecTys, hrules, bind, Except.bind, pure, Except.pure]

/-- Full `checkBlockRec` stage over `oracleOps T` (DeclBlockRunJ conjunct 7). -/
theorem checkBlockRec_oracle_ok {T : OracleTables}
    {env : Env .anon} {p : BlockParts .anon} {nested : Bool}
    {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    {block : List (ConstantInfo .anon)} {cvTas : List (ConstantVal .anon)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hgen : genRecCheck (ShadowOps.ofOps (oracleOps T)) (mkFEnv env) p.toBlockShape nested
      params tbl rd Ms cvTas block = .ok out)
    (hfire : ∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some t →
      ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) t.1
        (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) :
    checkBlockRec (oracleOps T) env p nested params tbl rd Ms block cvTas = .ok out := by
  have hchk := checkTgtRulesFire_ok (find? := env.find?) (resolves := (·.constsResolve env))
    (p := p.toBlockShape) 0 out (by simpa using hfire)
  unfold checkBlockRec
  simp only [hgen, hchk, bind, Except.bind, pure, Except.pure]

/-! ## Section 3: `checkStoredRecs` -/

theorem kShapeOk_of_aux {find? : Key .anon → Option (ConstantInfo .anon)}
    {rP : Nat} {M : TargetMajor .anon} (haux : M.member = none) :
    kShapeOk find? rP M = true := by
  simp [kShapeOk, haux]

theorem kShapeOk_of_no_k {find? : Key .anon → Option (ConstantInfo .anon)}
    {rP : Nat} {M : TargetMajor .anon}
    (hnok : ∀ c ∈ M.ctors, recRuleKOf find? c.1.name = false) :
    kShapeOk find? rP M = true := by
  unfold kShapeOk
  rw [Bool.or_eq_true]
  right
  rw [List.all_eq_true]
  intro c hc
  simp [hnok c hc]

theorem checkStoredRec_ok {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {lets : Bool} {i : Nat}
    {cvS cvG : ConstantVal .anon} {mIS rPS : Nat} {rulesS : List (RecRule .anon)}
    {M : TargetMajor .anon} {rhssG : List (Expr .anon)}
    {sh : LeanRecShape} {ty : Expr .anon} {rhss : List (Expr .anon)}
    (hname : cvS.name = cvG.name)
    (hlps : cvS.levelParams = cvG.levelParams)
    (hlenG : rulesS.length = rhssG.length)
    (hlenC : rulesS.length = M.ctors.length)
    (hzip : ∀ (j : Nat) (r : RecRule .anon) (c : ConstantVal .anon × Nat),
      rulesS[j]? = some r → M.ctors[j]? = some c → r.ctor = c.1.name ∧ r.nfields = c.2)
    (hk : kShapeOk find? (p.rulePrefixAt i) M = true)
    (hsh : storedRecShape p rd i M = some sh)
    (heq : leanRecEq find? cvG.levelParams { sh with lets } cvG.type rhssG cvS.type
      (rulesS.map (·.rhs)) = .ok (ty, rhss))
    (haux : M.member.isNone = true →
      auxMajorRead p i M.nPc cvG.levelParams ty =
        auxMajorRead p i M.nPc cvG.levelParams cvG.type)
    (hlets : lets = true →
      M.member.isSome = true ∧ checkStoredLets find? p rd M.ctors cvS.type
        (rulesS.map (·.rhs)) = true) :
    checkStoredRec (m := CheckM .anon) find? p rd lets i (cvS, mIS, rPS, rulesS) (cvG, M, rhssG) =
      .ok ({ cvG with type := ty }, M, rhss) := by
  have hall : (rulesS.zip M.ctors).all
      (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2) = true := by
    rw [List.all_eq_true]
    intro pair hpair
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hpair
    have hlt1 : j < rulesS.length := by
      simp only [List.length_zip] at hj; omega
    have hlt2 : j < M.ctors.length := by omega
    have h1 : rulesS[j]? = some rulesS[j] := List.getElem?_eq_getElem hlt1
    have h2 : M.ctors[j]? = some M.ctors[j] := List.getElem?_eq_getElem hlt2
    have hpairEq : pair = (rulesS[j], M.ctors[j]) := by
      rw [← hget]; simp
    rw [hpairEq]
    obtain ⟨hc, hf⟩ := hzip j rulesS[j] M.ctors[j] h1 h2
    simp [hc, hf]
  have hlenGC : rhssG.length = M.ctors.length := hlenG.symm.trans hlenC
  unfold checkStoredRec
  simp only [hname, hlps, beq_self_eq_true, Bool.and_self, ↓reduceIte, hlenG, hlenGC, hall,
    hk, hsh, heq]
  cases hm : M.member.isNone with
  | false =>
    cases hl : lets with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := hlets hl
      simp [h1, h2, pure, Except.pure]
  | true =>
    have hmaj := haux hm
    cases hl : lets with
    | false => simp [hmaj, pure, Except.pure]
    | true =>
      obtain ⟨h1, h2⟩ := hlets hl
      simp [hmaj, h1, h2, pure, Except.pure]

theorem checkStoredRecsFrom_ok {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {lets : Bool} :
    ∀ (i : Nat)
      (rs : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon)))
      (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      rs.length = out.length →
      out.length = out'.length →
      (∀ (j : Nat) (s : ConstantVal .anon × Nat × Nat × List (RecRule .anon))
        (g g' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        rs[j]? = some s → out[j]? = some g → out'[j]? = some g' →
        checkStoredRec (m := CheckM .anon) find? p rd lets (i + j) s g = .ok g') →
      checkStoredRecsFrom (m := CheckM .anon) find? p rd lets i rs out = .ok out'
  | _, [], [], [], _, _, _ => rfl
  | i, s :: rs, g :: out, g' :: out', h1, h2, hall => by
    have hhead : checkStoredRec (m := CheckM .anon) find? p rd lets i s g = .ok g' := by
      simpa using hall 0 s g g' rfl rfl rfl
    have htail := checkStoredRecsFrom_ok (i + 1) rs out out' (by simpa using h1)
      (by simpa using h2) (fun j s' g0 g0' hs hg hg' => by
        have := hall (j + 1) s' g0 g0' (by simpa using hs) (by simpa using hg) (by simpa using hg')
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
    unfold checkStoredRecsFrom
    simp only [hhead, htail, bind, Except.bind, pure, Except.pure]
  | _, [], _ :: _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, h1, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | _, [], [], _ :: _, _, h2, _ => by simp at h2

/-- Full `checkStoredRecs` stage (DeclBlockRunJ conjunct 8). -/
theorem checkStoredRecs_ok {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {block : List (ConstantInfo .anon)}
    {cvTs : List (ConstantVal .anon)} {cs : List (ConstantVal .anon × Nat × Nat)}
    {rs : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hsplit : blockSplit block = some (cvTs, cs, rs))
    (h1 : rs.length = out.length)
    (h2 : out.length = out'.length)
    (hall : ∀ (j : Nat) (s : ConstantVal .anon × Nat × Nat × List (RecRule .anon))
      (g g' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      rs[j]? = some s → out[j]? = some g → out'[j]? = some g' →
      checkStoredRec (m := CheckM .anon) find? p rd (blockHasLet p) j s g = .ok g') :
    checkStoredRecs (m := CheckM .anon) find? p rd block out = .ok out' := by
  unfold checkStoredRecs
  rw [hsplit]
  exact checkStoredRecsFrom_ok 0 rs out out' h1 h2 (by simpa using hall)

/-! ## Section 4: `checkBlockTables` and `structProjBodies` -/

private theorem hasFvar_liftLooseBVars (n : Nat) :
    ∀ (e : Expr .anon) (c : Nat), (e.liftLooseBVars n c).hasFvar = e.hasFvar
  | .bvar _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars n f c,
      hasFvar_liftLooseBVars n a c]
  | .lam t b _, c => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars n t c,
      hasFvar_liftLooseBVars n b (c + 1)]
  | .forallE t b _, c => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars n t c,
      hasFvar_liftLooseBVars n b (c + 1)]
  | .letE t v b _, c => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars n t c,
      hasFvar_liftLooseBVars n v c, hasFvar_liftLooseBVars n b (c + 1)]
  | .proj _ _ e, c => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars n e c]

private theorem hasFvar_instantiate1Lift {v : Expr .anon} (hv : v.hasFvar = false) :
    ∀ (e : Expr .anon) (d : Nat), e.hasFvar = false → (e.instantiate1Lift v d).hasFvar = false
  | .bvar _, _, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · rw [hasFvar_liftLooseBVars]; exact hv
    · split <;> rfl
  | .fvar _ _, _, h => nomatch h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, d, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, hasFvar_instantiate1Lift hv f d h.1,
      hasFvar_instantiate1Lift hv a d h.2]
  | .lam t b _, d, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, hasFvar_instantiate1Lift hv t d h.1,
      hasFvar_instantiate1Lift hv b (d + 1) h.2]
  | .forallE t b _, d, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, hasFvar_instantiate1Lift hv t d h.1,
      hasFvar_instantiate1Lift hv b (d + 1) h.2]
  | .letE t v' b _, d, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, hasFvar_instantiate1Lift hv t d h.1.1,
      hasFvar_instantiate1Lift hv v' d h.1.2, hasFvar_instantiate1Lift hv b (d + 1) h.2]
  | .proj _ _ e, d, h => by
    simp [Expr.instantiate1Lift, Expr.hasFvar, hasFvar_instantiate1Lift hv e d h]

private theorem allLevelParamsDefined_liftLooseBVars (lps : List LevelParam) (n : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (e.liftLooseBVars n c).allLevelParamsDefined lps = e.allLevelParamsDefined lps
  | .bvar _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_liftLooseBVars lps n f c,
      allLevelParamsDefined_liftLooseBVars lps n a c]
  | .lam t b _, c => by
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_liftLooseBVars lps n t c,
      allLevelParamsDefined_liftLooseBVars lps n b (c + 1)]
  | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_liftLooseBVars lps n t c,
      allLevelParamsDefined_liftLooseBVars lps n b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_liftLooseBVars lps n t c,
      allLevelParamsDefined_liftLooseBVars lps n v c,
      allLevelParamsDefined_liftLooseBVars lps n b (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_liftLooseBVars lps n e c]

private theorem allLevelParamsDefined_instantiate1Lift {lps : List LevelParam} {v : Expr .anon}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ (e : Expr .anon) (d : Nat), e.allLevelParamsDefined lps = true →
      (e.instantiate1Lift v d).allLevelParamsDefined lps = true
  | .bvar _, _, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · rw [allLevelParamsDefined_liftLooseBVars]; exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      allLevelParamsDefined_instantiate1Lift hv f d h.1,
      allLevelParamsDefined_instantiate1Lift hv a d h.2]
  | .lam t b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      allLevelParamsDefined_instantiate1Lift hv t d h.1.1,
      allLevelParamsDefined_instantiate1Lift hv b (d + 1) h.1.2, h.2]
  | .forallE t b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      allLevelParamsDefined_instantiate1Lift hv t d h.1.1,
      allLevelParamsDefined_instantiate1Lift hv b (d + 1) h.1.2, h.2]
  | .letE t v' b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      allLevelParamsDefined_instantiate1Lift hv t d h.1.1,
      allLevelParamsDefined_instantiate1Lift hv v' d h.1.2,
      allLevelParamsDefined_instantiate1Lift hv b (d + 1) h.2]
  | .proj _ _ e, d, h => by
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      allLevelParamsDefined_instantiate1Lift hv e d h]

private theorem looseBVarsBounded_liftLooseBVars (n : Nat) :
    ∀ (e : Expr .anon) (c k : Nat),
      e.looseBVarsBounded k = true → (e.liftLooseBVars n c).looseBVarsBounded (k + n) = true
  | .bvar i, c, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.liftLooseBVars]
    split <;> simp only [Expr.looseBVarsBounded, decide_eq_true_eq] <;> omega
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars n f c k h.1,
      looseBVarsBounded_liftLooseBVars n a c k h.2]
  | .lam t b _, c, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_liftLooseBVars n b (c + 1) (k + 1) h.2
    rw [show k + 1 + n = k + n + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars n t c k h.1, hb]
  | .forallE t b _, c, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_liftLooseBVars n b (c + 1) (k + 1) h.2
    rw [show k + 1 + n = k + n + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars n t c k h.1, hb]
  | .letE t v b _, c, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_liftLooseBVars n b (c + 1) (k + 1) h.2
    rw [show k + 1 + n = k + n + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars n t c k h.1.1,
      looseBVarsBounded_liftLooseBVars n v c k h.1.2, hb]
  | .proj _ _ e, c, k, h => by
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars n e c k h]

private theorem looseBVarsBounded_mono :
    ∀ (e : Expr .anon) {k₁ k₂ : Nat}, k₁ ≤ k₂ →
      e.looseBVarsBounded k₁ = true → e.looseBVarsBounded k₂ = true
  | .bvar i, _, _, hle, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢; omega
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, _, _, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨looseBVarsBounded_mono f hle h.1, looseBVarsBounded_mono a hle h.2⟩
  | .lam t b _, _, _, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨looseBVarsBounded_mono t hle h.1, looseBVarsBounded_mono b (by omega) h.2⟩
  | .forallE t b _, _, _, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨looseBVarsBounded_mono t hle h.1, looseBVarsBounded_mono b (by omega) h.2⟩
  | .letE t v b _, _, _, hle, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨looseBVarsBounded_mono t hle h.1.1, looseBVarsBounded_mono v hle h.1.2⟩,
      looseBVarsBounded_mono b (by omega) h.2⟩
  | .proj _ _ e, _, _, hle, h => looseBVarsBounded_mono e hle h

private theorem looseBVarsBounded_instantiate1Lift {v : Expr .anon} {B : Nat}
    (hv : v.looseBVarsBounded B = true) :
    ∀ (e : Expr .anon) (d : Nat), e.looseBVarsBounded (B + d + 1) = true →
      (e.instantiate1Lift v d).looseBVarsBounded (B + d) = true
  | .bvar i, d, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1Lift]
    split
    · exact looseBVarsBounded_liftLooseBVars d v 0 B hv
    · split <;> simp only [Expr.looseBVarsBounded, decide_eq_true_eq] <;> omega
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift hv f d h.1,
      looseBVarsBounded_instantiate1Lift hv a d h.2]
  | .lam t b _, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_instantiate1Lift hv b (d + 1) (by
      rw [show B + (d + 1) + 1 = B + d + 1 + 1 by omega]; exact h.2)
    rw [show B + (d + 1) = B + d + 1 by omega] at hb
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift hv t d h.1, hb]
  | .forallE t b _, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_instantiate1Lift hv b (d + 1) (by
      rw [show B + (d + 1) + 1 = B + d + 1 + 1 by omega]; exact h.2)
    rw [show B + (d + 1) = B + d + 1 by omega] at hb
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift hv t d h.1, hb]
  | .letE t v' b _, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_instantiate1Lift hv b (d + 1) (by
      rw [show B + (d + 1) + 1 = B + d + 1 + 1 by omega]; exact h.2)
    rw [show B + (d + 1) = B + d + 1 by omega] at hb
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift hv t d h.1.1,
      looseBVarsBounded_instantiate1Lift hv v' d h.1.2, hb]
  | .proj _ _ e, d, h => by
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift hv e d h]

private theorem stripPis_instantiate1Lift (v : Expr .anon) :
    ∀ (k : Nat) (e : Expr .anon) (d : Nat),
      (e.stripPis k).isSome = true →
      ((e.instantiate1Lift v d).stripPis k).isSome = true
  | 0, _, _, _ => rfl
  | k + 1, .forallE t b bm, d, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiate1Lift, Expr.stripPis, Option.isSome_map]
    exact stripPis_instantiate1Lift v k b (d + 1) h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => nomatch h

private theorem instPisAtLift_of_stripPis {lps : List LevelParam} {B : Nat} :
    ∀ (as : List (Expr .anon)) (nF : Nat) (e : Expr .anon),
      (e.stripPis (as.length + nF)).isSome = true →
      e.hasFvar = false →
      e.allLevelParamsDefined lps = true →
      e.looseBVarsBounded B = true →
      (∀ a ∈ as, a.hasFvar = false ∧ a.allLevelParamsDefined lps = true ∧
        a.looseBVarsBounded B = true) →
      ∃ r, Expr.instPisAtLift as e = some r ∧
        (r.stripPis nF).isSome = true ∧
        r.hasFvar = false ∧
        r.allLevelParamsDefined lps = true ∧
        r.looseBVarsBounded B = true
  | [], _, e, hst, hnfv, hlps, hlb, _ => ⟨e, rfl, by simpa using hst, hnfv, hlps, hlb⟩
  | a :: as, nF, .forallE t b bm, hst, hnfv, hlps, hlb, ha => by
    simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.isSome_map] at hst
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hnfv
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlps
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    obtain ⟨hanfv, halps, halb⟩ := ha a List.mem_cons_self
    have hst' := stripPis_instantiate1Lift a (as.length + nF) b 0 hst
    have hnfv' := hasFvar_instantiate1Lift hanfv b 0 hnfv.2
    have hlps' := allLevelParamsDefined_instantiate1Lift halps b 0 hlps.1.2
    have hlb' := looseBVarsBounded_instantiate1Lift halb b 0 (by simpa using hlb.2)
    obtain ⟨r, hr, h1, h2, h3, h4⟩ := instPisAtLift_of_stripPis as nF (b.instantiate1Lift a 0)
      hst' hnfv' hlps' (by simpa using hlb') (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    exact ⟨r, hr, h1, h2, h3, h4⟩
  | _ :: _, _, .bvar _, hst, _, _, _, _ | _ :: _, _, .fvar _ _, hst, _, _, _, _
  | _ :: _, _, .sort _, hst, _, _, _, _ | _ :: _, _, .const _ _, hst, _, _, _, _
  | _ :: _, _, .app _ _, hst, _, _, _, _ | _ :: _, _, .lam _ _ _, hst, _, _, _, _
  | _ :: _, _, .letE _ _ _ _, hst, _, _, _, _ | _ :: _, _, .lit _, hst, _, _, _, _
  | _ :: _, _, .proj _ _ _, hst, _, _, _, _ => by
    simp [Nat.succ_add, Expr.stripPis] at hst

private theorem structProjBodiesGo_of_stripPis {T : Key .anon} {lps : List LevelParam} {nP : Nat} :
    ∀ (k i : Nat) (r : Expr .anon),
      (r.stripPis k).isSome = true →
      r.hasFvar = false →
      r.allLevelParamsDefined lps = true →
      r.looseBVarsBounded (nP + 1) = true →
      ∃ bs, structProjBodiesGo T k i r = some bs ∧
        bs.length = k ∧
        ∀ b ∈ bs, b.hasFvar = false ∧ b.allLevelParamsDefined lps = true ∧
          b.looseBVarsBounded (nP + 1) = true
  | 0, _, _, _, _, _, _ => ⟨[], rfl, rfl, fun _ h => nomatch h⟩
  | k + 1, i, .forallE t b bm, hst, hnfv, hlps, hlb => by
    simp only [Expr.stripPis, Option.isSome_map] at hst
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hnfv
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlps
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hargNfv : (structProjArgP T i).hasFvar = false := rfl
    have hargLps : (structProjArgP T i).allLevelParamsDefined lps = true := rfl
    have hargLb : (structProjArgP T i).looseBVarsBounded (nP + 1) = true := by
      simp [structProjArgP, Expr.looseBVarsBounded]
    have hst' := stripPis_instantiate1Lift (structProjArgP T i) k b 0 hst
    have hnfv' := hasFvar_instantiate1Lift hargNfv b 0 hnfv.2
    have hlps' := allLevelParamsDefined_instantiate1Lift hargLps b 0 hlps.1.2
    have hlb' := looseBVarsBounded_instantiate1Lift hargLb b 0 (by simpa using hlb.2)
    obtain ⟨bs, hbs, hlen, hall⟩ :=
      structProjBodiesGo_of_stripPis (T := T) k (i + 1) (b.instantiate1Lift (structProjArgP T i) 0)
        hst' hnfv' hlps' (by simpa using hlb')
    refine ⟨t :: bs, by simp [structProjBodiesGo, hbs], by simp [hlen], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hnfv.1, hlps.1.1, hlb.1⟩
    · exact hall x hx'
  | _ + 1, _, .bvar _, hst, _, _, _ | _ + 1, _, .fvar _ _, hst, _, _, _
  | _ + 1, _, .sort _, hst, _, _, _ | _ + 1, _, .const _ _, hst, _, _, _
  | _ + 1, _, .app _ _, hst, _, _, _ | _ + 1, _, .lam _ _ _, hst, _, _, _
  | _ + 1, _, .letE _ _ _ _, hst, _, _, _ | _ + 1, _, .lit _, hst, _, _, _
  | _ + 1, _, .proj _ _ _, hst, _, _, _ => nomatch hst

theorem structProjBodies_of_stripPis {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP nF : Nat} {cty : Expr .anon}
    (hst : (cty.stripPis (nP + nF)).isSome = true)
    (hnfv : cty.hasFvar = false)
    (hlps : cty.allLevelParamsDefined lps = true)
    (hres : cty.constsResolve env = true)
    (hlb : cty.looseBVarsBounded 0 = true)
    (hT : (env.find? T).isSome = true) :
    ∃ bodies, structProjBodies T nP nF cty = some bodies ∧
      bodies.size = nF ∧
      bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
        b.constsResolve env && b.looseBVarsBounded (nP + 1)) = true := by
  have hpsLen : (structProjPs (md := .anon) nP).length = nP := by simp [structProjPs]
  have hst' : (cty.stripPis ((structProjPs (md := .anon) nP).length + nF)).isSome = true := by
    rwa [hpsLen]
  have hlb' : cty.looseBVarsBounded (nP + 1) = true :=
    looseBVarsBounded_mono cty (Nat.zero_le _) hlb
  have hpsOk : ∀ a ∈ structProjPs (md := .anon) nP,
      a.hasFvar = false ∧ a.allLevelParamsDefined lps = true ∧
      a.looseBVarsBounded (nP + 1) = true := by
    intro a ha
    simp only [structProjPs, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    refine ⟨rfl, rfl, ?_⟩
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq]
    omega
  obtain ⟨r, hr, hrSt, hrNfv, hrLps, hrLb⟩ :=
    instPisAtLift_of_stripPis (structProjPs nP) nF cty hst' hnfv hlps hlb' hpsOk
  obtain ⟨bs, hbs, hlen, hball⟩ :=
    structProjBodiesGo_of_stripPis (T := T) (lps := lps) (nP := nP) nF 0 r hrSt hrNfv hrLps hrLb
  have hbodies : structProjBodies T nP nF cty = some bs.toArray := by
    simp [structProjBodies, hr, hbs]
  have hresB := constsResolve_structProjBodies hT hres hbodies
  refine ⟨bs.toArray, hbodies, by simp [hlen], ?_⟩
  rw [Array.all_eq_true]
  intro i hi
  have hmem : bs.toArray[i] ∈ bs.toArray := Array.getElem_mem hi
  have hmemL : bs.toArray[i] ∈ bs := List.mem_toArray.mp hmem
  obtain ⟨h1, h2, h3⟩ := hball _ hmemL
  have h4 := hresB _ hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩

private theorem projTableName_ne_projFnName (T T' : Key .anon) (j : Nat) :
    projTableName T ≠ projFnName T' j := by
  intro h
  simp only [projTableName, projFnName, auxKey] at h
  cases h

private theorem projTableName_ne_of_ne {T T' : Key .anon} (hne : T ≠ T') :
    projTableName T ≠ projTableName T' := by
  intro h
  simp only [projTableName, auxKey] at h
  exact hne (Key.aux.inj h).1

private theorem find?_cons_projInfo_of_ne {env : Env .anon} {tbl : ProjTable .anon}
    {k : Key .anon} (hne : k ≠ projTableName tbl.structName) :
    (⟨.projInfo tbl :: env.consts⟩ : Env .anon).find? k = env.find? k := by
  rw [Env.find?_cons]
  have hname : (ConstantInfo.projInfo tbl).name = projTableName tbl.structName := rfl
  rw [hname]
  simp [Ne.symm hne]

private theorem constsResolve_cons_projInfo {env : Env .anon} {tbl : ProjTable .anon}
    {e : Expr .anon} (h : e.constsResolve env = true) :
    e.constsResolve ⟨.projInfo tbl :: env.consts⟩ = true := by
  refine Expr.constsResolve_le (fun k hk => ?_) h
  rw [Env.find?_cons]
  split
  · rfl
  · exact hk

private theorem isSome_find?_cons_projInfo {env : Env .anon} {tbl : ProjTable .anon}
    {k : Key .anon} (h : (env.find? k).isSome = true) :
    ((⟨.projInfo tbl :: env.consts⟩ : Env .anon).find? k).isSome = true := by
  rw [Env.find?_cons]
  split
  · rfl
  · exact h

/-- Full `checkBlockTables` stage (DeclBlockRunJ conjunct 10). -/
theorem checkBlockTables_ok {p : BlockShape .anon} :
    ∀ (entries : List (MemberShape .anon × List (ConstantVal .anon × Nat) ×
        List (List Level) × Level))
      (env : Env .anon),
      (entries.map (·.1.cvT.name)).Nodup →
      (∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat) (sorts : List Level) (s : Level),
        (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
        (cA.1.type.stripPis (p.nP + cA.2)).isSome = true ∧
        cA.1.type.hasFvar = false ∧
        cA.1.type.allLevelParamsDefined p.lps = true ∧
        cA.1.type.constsResolve env = true ∧
        cA.1.type.looseBVarsBounded 0 = true ∧
        (env.find? ms.cvT.name).isSome = true ∧
        (∀ j < cA.2, env.find? (projFnName ms.cvT.name j) = none) ∧
        env.find? (projTableName ms.cvT.name) = none) →
      ∃ env₂, checkBlockTables (m := CheckM .anon) p entries env = .ok env₂
  | [], env, _, _ => ⟨env, rfl⟩
  | (ms, ctorsA, sortss, s) :: rest, env, hnd, hall => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrestOf : ∀ {env' : Env .anon},
        (∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true) →
        (∀ e : Expr .anon, e.constsResolve env = true → e.constsResolve env' = true) →
        (∀ T, T ∈ rest.map (·.1.cvT.name) →
          (∀ j, env'.find? (projFnName T j) = env.find? (projFnName T j)) ∧
          env'.find? (projTableName T) = env.find? (projTableName T)) →
        ∃ env₂, checkBlockTables (m := CheckM .anon) p rest env' = .ok env₂ := by
      intro env' hfind hres hnone
      refine checkBlockTables_ok rest env' hnd.2 fun ms' cA' sorts' s' hmem hz => ?_
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        hall ms' cA' sorts' s' (List.mem_cons_of_mem _ hmem) hz
      have hTmem : ms'.cvT.name ∈ rest.map (·.1.cvT.name) :=
        List.mem_map.mpr ⟨(ms', [cA'], [sorts'], s'), hmem, rfl⟩
      obtain ⟨hfnEq, htblEq⟩ := hnone ms'.cvT.name hTmem
      exact ⟨h1, h2, h3, hres _ h4, h5, hfind _ h6,
        fun j hj => (hfnEq j).trans (h7 j hj), htblEq.trans h8⟩
    unfold checkBlockTables
    cases ctorsA with
    | nil =>
      obtain ⟨env₂, h₂⟩ := hrestOf (fun _ h => h) (fun _ h => h) (fun _ _ => ⟨fun _ => rfl, rfl⟩)
      exact ⟨env₂, by simp only [bind, Except.bind, pure, Except.pure, h₂]⟩
    | cons cA cs =>
      cases cs with
      | cons _ _ =>
        obtain ⟨env₂, h₂⟩ := hrestOf (fun _ h => h) (fun _ h => h) (fun _ _ => ⟨fun _ => rfl, rfl⟩)
        exact ⟨env₂, by simp only [bind, Except.bind, pure, Except.pure, h₂]⟩
      | nil =>
        cases sortss with
        | nil =>
          obtain ⟨env₂, h₂⟩ := hrestOf (fun _ h => h) (fun _ h => h)
            (fun _ _ => ⟨fun _ => rfl, rfl⟩)
          exact ⟨env₂, by simp only [bind, Except.bind, pure, Except.pure, h₂]⟩
        | cons sorts ss =>
          cases ss with
          | cons _ _ =>
            obtain ⟨env₂, h₂⟩ := hrestOf (fun _ h => h) (fun _ h => h)
              (fun _ _ => ⟨fun _ => rfl, rfl⟩)
            exact ⟨env₂, by simp only [bind, Except.bind, pure, Except.pure, h₂]⟩
          | nil =>
            by_cases hz : ms.nIdx = 0
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
                hall ms cA sorts s List.mem_cons_self hz
              obtain ⟨bodies, hbodies, hsize, hsc⟩ :=
                structProjBodies_of_stripPis h1 h2 h3 h4 h5 h6
              have hfnAll : (List.range cA.2).all
                  (fun j => (env.find? (projFnName ms.cvT.name j)).isNone) = true := by
                rw [List.all_eq_true]
                intro j hj
                rw [h7 j (List.mem_range.mp hj)]
                rfl
              let tbl : ProjTable .anon :=
                ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2, s, bodies,
                  structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩
              have hstep := checkStructProjTable_of
                (Y := env) (T := ms.cvT.name) (C := cA.1.name) (lps := p.lps)
                (nP := p.nP) (nF := cA.2) (rs := s)
                (guards := structProjGuards cA.1.type p.nP cA.2 sorts) (off := 1)
                (cvCa := cA.1) hbodies ⟨hsize, hsc⟩ hfnAll h8
              obtain ⟨env₂, h₂⟩ := hrestOf (env' := ⟨.projInfo tbl :: env.consts⟩)
                (fun _ h => isSome_find?_cons_projInfo h)
                (fun _ h => constsResolve_cons_projInfo h)
                (fun T hT => by
                  have hne : T ≠ ms.cvT.name := fun heq => hnd.1 (heq ▸ hT)
                  exact ⟨fun j => find?_cons_projInfo_of_ne (Ne.symm (projTableName_ne_projFnName _ _ _)),
                    find?_cons_projInfo_of_ne (projTableName_ne_of_ne hne)⟩)
              exact ⟨env₂, by simp only [hz, beq_self_eq_true, ↓reduceIte, hstep,
                bind, Except.bind]; exact h₂⟩
            · have hne : (ms.nIdx == 0) = false := beq_false_of_ne hz
              obtain ⟨env₂, h₂⟩ := hrestOf (fun _ h => h) (fun _ h => h)
                (fun _ _ => ⟨fun _ => rfl, rfl⟩)
              exact ⟨env₂, by simp only [hne, Bool.false_eq_true, ↓reduceIte,
                bind, Except.bind, pure, Except.pure, h₂]⟩

#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_infer_of_some [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_infer_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_ensureSort_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_ensureSort_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_infer_ensureSort_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.sumRules_fire_ne_inert [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRuleFireR_ne_inert [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tgtStoredRules_fire_ne_inert_of_member [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tgtStoredRules_fire_ne_inert_of_aux [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tgtStoredRules_fire_ne_inert [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRuleFireR_of_auxMajorRead [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkTgtRulesFire_ok [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockRecLeanKeysOk_anon [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockLargeElimAllowed_of_eq [propext]
#guard_kernel_axioms IxVM_A.Ordinary.targetRecPins_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkConstantValF_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classStreamRecs_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classConstOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecTyOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecTysOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRuleDatumOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRuleOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRulesOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecsRulesOk_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetParamsDefEq_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetClassMatch_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classFormerTy_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.genRecCheck_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockRec_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.kShapeOk_of_aux [propext]
#guard_kernel_axioms IxVM_A.Ordinary.kShapeOk_of_no_k [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRec_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecsFrom_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecs_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.structProjBodies_of_stripPis [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockTables_ok [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
