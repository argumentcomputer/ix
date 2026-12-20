import IxVM_A_Refinement.Ordinary.ClassicalOps
import IxVM_A_Refinement.Ordinary.OrdinaryBlockParts
import IxCK.Kernel.Inductives.BlockInstall
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Rules.Transport
import IxCK.Kernel.Verify.Level

/-! # `checkBlockInds` and `checkBlockIdxSorts` over `oracleOps`

Proves the `checkBlockInds` and `checkBlockIdxSorts` stages of
`Ix.Kernel.Semantics.DeclBlockRunJ rulesJ` over `oracleOps T`, given `OracleTables`
pinning the annotated type formers from `check_originals` and parameter/sort agreement
from `peers_agree`. -/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

/-! ## Level and telescope helpers -/

theorem levelParam_nodup_of_nodup :
    ∀ {l : List LevelParam}, l.Nodup → LevelParam.nodup l = true
  | [], _ => rfl
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, levelParam_nodup_of_nodup h.2⟩
    cases hc : as.contains a with
    | false => rfl
    | true => exact absurd (List.mem_of_elem_eq_true hc) h.1

theorem levelParam_nodup_range (nl : Nat) : LevelParam.nodup (List.range nl) = true :=
  levelParam_nodup_of_nodup (List.nodup_range)

private theorem simplify_eq_zero_of_eval_zero :
    ∀ {l : Level}, (∀ φ : LevelParam → Nat, Level.eval φ l = 0) → Level.simplify l = .zero
  | .zero, _ => rfl
  | .param _, h => by
    have h1 := h (fun _ => 1)
    simp [Level.eval] at h1
  | .succ _, h => by
    have h0 := h (fun _ => 0)
    simp [Level.eval] at h0
  | .max l r, h => by
    have hl : ∀ φ, Level.eval φ l = 0 := fun φ => by
      have := h φ; simp only [Level.eval] at this; omega
    have hr : ∀ φ, Level.eval φ r = 0 := fun φ => by
      have := h φ; simp only [Level.eval] at this; omega
    simp [Level.simplify, simplify_eq_zero_of_eval_zero hl,
      simplify_eq_zero_of_eval_zero hr, Level.combining]
  | .imax l r, h => by
    have hr : ∀ φ, Level.eval φ r = 0 := fun φ => by
      have := h φ
      simp only [Level.eval] at this
      split at this
      · assumption
      · omega
    have hrs := simplify_eq_zero_of_eval_zero hr
    simp only [Level.simplify, hrs]
    split <;> rfl

private theorem isEquiv_zero_of_eval_zero {l : Level}
    (h : ∀ φ : LevelParam → Nat, Level.eval φ l = 0) :
    (Level.isEquiv l .zero == some true) = true := by
  have hs : Level.simplify l = Level.simplify .zero := simplify_eq_zero_of_eval_zero h
  rw [Level.isEquiv_eq_withoutPtr, ite_eq_left hs]
  rfl

private theorem eval_zero_of_isEquiv_zero {l : Level}
    (h : (Level.isEquiv l .zero == some true) = true) :
    ∀ φ : LevelParam → Nat, Level.eval φ l = 0 := by
  have heq : Level.isEquiv l .zero = some true := eq_of_beq h
  intro φ
  simpa [Level.eval] using Level.isEquiv_sound' heq φ

theorem isEquiv_zero_congr_of_eval_eq {s s0 : Level}
    (hev : ∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ s0) :
    (Level.isEquiv s .zero == some true) = (Level.isEquiv s0 .zero == some true) := by
  by_cases hs : (Level.isEquiv s .zero == some true) = true
  · have hs0 : (Level.isEquiv s0 .zero == some true) = true :=
      isEquiv_zero_of_eval_zero fun φ => by rw [← hev φ]; exact eval_zero_of_isEquiv_zero hs φ
    rw [hs, hs0]
  · simp only [Bool.not_eq_true] at hs
    by_cases hs0 : (Level.isEquiv s0 .zero == some true) = true
    · have hs' : (Level.isEquiv s .zero == some true) = true :=
        isEquiv_zero_of_eval_zero fun φ => by rw [hev φ]; exact eval_zero_of_isEquiv_zero hs0 φ
      rw [hs] at hs'; exact nomatch hs'
    · simp only [Bool.not_eq_true] at hs0
      rw [hs, hs0]

theorem isEquiv_zero_congr_of_isEquiv {s s0 : Level} (h : Level.isEquiv s s0 = some true) :
    (Level.isEquiv s .zero == some true) = (Level.isEquiv s0 .zero == some true) :=
  isEquiv_zero_congr_of_eval_eq (Level.isEquiv_sound' h)

theorem stripPis_instantiate1_sort :
    ∀ (m : Nat) {bo v : Expr .anon} {k : Nat}
      {bs : List (Expr .anon × BinderMeta)} {s : Level},
      bo.stripPis m = some (bs, .sort s) →
      ∃ bs', (bo.instantiate1 v k).stripPis m = some (bs', .sort s)
  | 0, bo, _, _, bs, s, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨[], rfl⟩
  | m + 1, bo, v, k, bs, s, hst => by
    cases bo with
    | forallE dom body bi =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁, body₁⟩, hst₁, hst⟩ := hst
      simp only [Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨bs', hst'⟩ := stripPis_instantiate1_sort m (v := v) (k := k + 1) hst₁
      exact ⟨(dom.instantiate1 v k, bi) :: bs',
        by simp [Expr.instantiate1, Expr.stripPis, hst']⟩
    | _ => simp [Expr.stripPis] at hst

theorem stripPis_abstract1_sort :
    ∀ (m : Nat) {bo : Expr .anon} {d k : Nat}
      {bs : List (Expr .anon × BinderMeta)} {s : Level},
      bo.stripPis m = some (bs, .sort s) →
      ∃ bs', (bo.abstract1 d k).stripPis m = some (bs', .sort s)
  | 0, bo, _, _, bs, s, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨[], rfl⟩
  | m + 1, bo, d, k, bs, s, hst => by
    cases bo with
    | forallE dom body bi =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁, body₁⟩, hst₁, hst⟩ := hst
      simp only [Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨bs', hst'⟩ := stripPis_abstract1_sort m (d := d) (k := k + 1) hst₁
      exact ⟨(dom.abstract1 d k, bi) :: bs',
        by simp [Expr.abstract1, Expr.stripPis, hst']⟩
    | _ => simp [Expr.stripPis] at hst

theorem stripPis_sort_of_annot :
    ∀ (n : Nat) {d : Nat} {e e' : Expr .anon}
      {bs : List (Expr .anon × BinderMeta)} {s : Level},
      Annot d e e' →
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', e'.stripPis n = some (bs', .sort s)
  | 0, _, _, _, bs, s, ha, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    cases ha with
    | sort => exact ⟨[], rfl⟩
  | n + 1, d, _, _, bs, s, ha, hst => by
    cases ha with
    | @forallE _ ty body ty' body' mb pw _ hbo =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁, body₁⟩, hst₁, hst⟩ := hst
      simp only [Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨bs₂, hst₂⟩ := stripPis_instantiate1_sort n (v := .fvar d ty') (k := 0) hst₁
      obtain ⟨bs₃, hst₃⟩ := stripPis_sort_of_annot n hbo hst₂
      obtain ⟨bs₄, hst₄⟩ := stripPis_abstract1_sort n (d := d) (k := 0) hst₃
      exact ⟨(ty', { mb with pw }) :: bs₄, by simp [Expr.stripPis, hst₄]⟩
    | bvar | fvar _ | sort | const | lit | app _ _ | lam _ _ | proj _ | letE _ | letE' _ _ =>
      simp [Expr.stripPis] at hst

theorem isSortOrPi_of_stripPis_sort {n : Nat} {e : Expr .anon}
    {bs : List (Expr .anon × BinderMeta)} {s : Level}
    (h : e.stripPis n = some (bs, .sort s)) : isSortOrPi e = true := by
  cases n with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ k =>
    cases e with
    | forallE => rfl
    | _ => simp [Expr.stripPis] at h

theorem stripPis_split :
    ∀ (a b : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis (a + b) = some (bs, body) →
      ∃ bs₁ mid bs₂,
        e.stripPis a = some (bs₁, mid) ∧
        mid.stripPis b = some (bs₂, body)
  | 0, b, e, bs, body, h => by
    rw [Nat.zero_add] at h
    exact ⟨[], e, bs, rfl, h⟩
  | a + 1, b, e, bs, body, h => by
    cases e with
    | forallE dom bo bi =>
      rw [Nat.add_right_comm a 1 b] at h
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', body'⟩, h', heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨bs₁, mid, bs₂, h₁, h₂⟩ := stripPis_split a b h'
      exact ⟨(dom, bi) :: bs₁, mid, bs₂, by simp [Expr.stripPis, h₁], h₂⟩
    | _ =>
      rw [Nat.add_right_comm a 1 b] at h
      simp [Expr.stripPis] at h

theorem stripPis_instantiate1 :
    ∀ (m : Nat) {bo v : Expr .anon} {k : Nat}
      {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      bo.stripPis m = some (bs, body) →
      ∃ bs' body', (bo.instantiate1 v k).stripPis m = some (bs', body')
  | 0, bo, v, k, _, _, _ => ⟨[], bo.instantiate1 v k, rfl⟩
  | m + 1, bo, v, k, bs, body, hst => by
    cases bo with
    | forallE dom b bi =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁, body₁⟩, hst₁, _⟩ := hst
      obtain ⟨bs', body', hst'⟩ := stripPis_instantiate1 m (v := v) (k := k + 1) hst₁
      exact ⟨(dom.instantiate1 v k, bi) :: bs', body',
        by simp [Expr.instantiate1, Expr.stripPis, hst']⟩
    | _ => simp [Expr.stripPis] at hst

theorem openPisAtFvars_of_stripPis :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat}
      {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis n = some (bs, body) →
      ∃ fvs body', openPisAtFvars n e d = some (fvs, body') ∧ fvs.length = n
  | 0, e, _, _, _, _ => ⟨[], e, rfl, rfl⟩
  | n + 1, e, d, bs, body, hst => by
    cases e with
    | forallE dom bo bi =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁, body₁⟩, hst₁, _⟩ := hst
      obtain ⟨bs₂, body₂, hst₂⟩ := stripPis_instantiate1 n (v := .fvar d dom) (k := 0) hst₁
      obtain ⟨fvs, body', hop, hlen⟩ := openPisAtFvars_of_stripPis n (d := d + 1) hst₂
      exact ⟨.fvar d dom :: fvs, body', by simp [openPisAtFvars, hop], by simp [hlen]⟩
    | _ => simp [Expr.stripPis] at hst

/-! ## `oracleOps` helpers and `checkConstantVal` -/

theorem oracleOps_inf_of_some {T : OracleTables} {env : Env .anon} {d : Nat} {e t : Expr .anon}
    (h : T.inf env d e = some t) :
    (oracleOps T).inferType env d e = .ok t := by
  unfold oracleOps; dsimp only; rw [h]

theorem oracleOps_infer_exists {T : OracleTables} (hT : OracleSound T) {env : Env .anon}
    {d : Nat} {e : Expr .anon} (hex : ∃ t, rulesJ.infer env d e t) :
    ∃ t, (oracleOps T).inferType env d e = .ok t ∧ rulesJ.infer env d e t := by
  unfold oracleOps
  dsimp only
  cases hi : T.inf env d e with
  | some t => exact ⟨t, rfl, hT.inf env d e t hi⟩
  | none => exact ⟨Classical.choose hex, by simp [hex], Classical.choose_spec hex⟩

theorem oracleOps_sort_exists {T : OracleTables} (hT : OracleSound T) {env : Env .anon}
    {d : Nat} {t : Expr .anon} (hex : ∃ u, rulesJ.sort env d t u) :
    ∃ u, (oracleOps T).ensureSort env d t = .ok u ∧ rulesJ.sort env d t u := by
  unfold oracleOps
  dsimp only
  cases hs : T.srt env d t with
  | some u => exact ⟨u, rfl, hT.srt env d t u hs⟩
  | none => exact ⟨Classical.choose hex, by simp [hex], Classical.choose_spec hex⟩

theorem checkConstantVal_oracleOps_of_sortOrPi {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {cv : ConstantVal .anon} {tyA : Expr .anon}
    (hfresh : env.find? cv.name = none)
    (hres : reservedBasisNames.contains cv.name = false)
    (hproj : cv.name.isProjFnShape = false)
    (hlps : LevelParam.nodup cv.levelParams = true)
    (hbv : cv.type.looseBVarsBounded 0 = true)
    (hfv : cv.type.hasFvar = false)
    (hann : T.ann env 0 cv.type = some tyA)
    (hlpsRaw : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hlpsAnn : tyA.allLevelParamsDefined cv.levelParams = true)
    (hconsts : tyA.constsResolve env = true)
    (hsp : isSortOrPi tyA = true)
    (htyped : ∃ stype, rulesJ.infer env 0 tyA stype) :
    checkConstantVal (oracleOps T) env cv = .ok { cv with type := tyA } := by
  obtain ⟨stype, hinfEq, hinfRule⟩ := oracleOps_infer_exists hT htyped
  obtain ⟨u₀, rfl⟩ := Infer.sort_of_sortOrPi hinfRule hsp
  obtain ⟨u, hsortEq, _⟩ := oracleOps_sort_exists hT (env := env) (d := 0) (t := .sort u₀) ⟨u₀, Red.refl⟩
  unfold checkConstantVal
  simp only [hfresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hres, hproj, hlps, hbv,
    hfv, oracleOps_ann_of_some hann, hlpsRaw, hlpsAnn, Bool.and_self, hconsts, hinfEq, hsortEq,
    bind, Except.bind, pure, Except.pure]

/-! ## `checkBlockTele`, `checkBlockTeles`, `checkBlockAgree`, and `checkBlockInds` -/

/-- `OracleTables`-independent per-member type-former certificate extracted from
`KernelModeled::check_originals`. -/
structure FormerCore (env : Env .anon) (nP : Nat)
    (ms : MemberShape .anon) (tyA : Expr .anon) (s : Level) : Prop where
  fresh : env.find? ms.cvT.name = none
  notReserved : reservedBasisNames.contains ms.cvT.name = false
  notProjFn : ms.cvT.name.isProjFnShape = false
  lpsNodup : LevelParam.nodup ms.cvT.levelParams = true
  bounded : ms.cvT.type.looseBVarsBounded 0 = true
  noFvar : ms.cvT.type.hasFvar = false
  lpsRaw : ms.cvT.type.allLevelParamsDefined ms.cvT.levelParams = true
  lpsAnn : tyA.allLevelParamsDefined ms.cvT.levelParams = true
  constsResolve : tyA.constsResolve env = true
  ann : rulesJ.annot env 0 ms.cvT.type tyA
  tele : ∃ bs, ms.cvT.type.stripPis (nP + ms.nIdx) = some (bs, .sort s)
  typed : ∃ stype, rulesJ.infer env 0 tyA stype

theorem FormerCore.stripPis_ann {env : Env .anon}
    {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerCore env nP ms tyA s) :
    ∃ bs', tyA.stripPis (nP + ms.nIdx) = some (bs', .sort s) := by
  obtain ⟨bs, hst⟩ := hf.tele
  exact stripPis_sort_of_annot (nP + ms.nIdx) hf.ann hst

theorem FormerCore.blockTeleRunJ {env : Env .anon} {nP : Nat}
    {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerCore env nP ms tyA s) :
    BlockTeleRunJ rulesJ env nP ms { ms.cvT with type := tyA } s := by
  obtain ⟨bs', hst'⟩ := hf.stripPis_ann
  have hsp : isSortOrPi tyA = true := isSortOrPi_of_stripPis_sort hst'
  obtain ⟨stype, hinf⟩ := hf.typed
  obtain ⟨u₀, rfl⟩ := Infer.sort_of_sortOrPi hinf hsp
  refine ⟨ms.cvT, bs', rfl, rfl,
    ⟨tyA, ⟨by simp [hf.fresh], hf.notReserved, hf.notProjFn, hf.lpsNodup,
      hf.bounded, hf.noFvar, hf.ann, hf.lpsAnn, hf.constsResolve,
      .sort u₀, u₀, hinf, Red.refl⟩, rfl⟩,
    hst'⟩

theorem blockTelesRunJ_of_formerCores {env : Env .anon} {nP : Nat}
    {mss : List (MemberShape .anon)} {anns : List (Expr .anon × Level)}
    (h : List.Forall₂ (fun ms a => FormerCore env nP ms a.1 a.2) mss anns) :
    BlockTelesRunJ rulesJ env nP mss
      (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) mss anns) := by
  have hlen : mss.length = anns.length := h.length_eq
  refine ⟨by simp [List.length_zipWith, hlen], fun i ms hms => ?_⟩
  have hi : i < mss.length := (List.getElem?_eq_some_iff.mp hms).1
  have hiA : i < anns.length := hlen ▸ hi
  have hmsEq : mss[i]'hi = ms := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hms)
  refine ⟨({ ms.cvT with type := (anns[i]'hiA).1 }, (anns[i]'hiA).2), ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (by simp [List.length_zipWith, hi, hiA])]
    simp only [List.getElem_zipWith, hmsEq]
  · have hfi : FormerCore env nP (mss[i]'hi) (anns[i]'hiA).1 (anns[i]'hiA).2 := by
      clear hms hmsEq hlen
      induction h generalizing i with
      | nil => exact absurd hi (Nat.not_lt_zero _)
      | cons hd tl ih =>
        cases i with
        | zero => exact hd
        | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiA)
    rw [hmsEq] at hfi
    exact hfi.blockTeleRunJ

/-- Per-member type-former hypotheses from `check_originals`, ready for `checkBlockTele`. -/
structure FormerOk (T : OracleTables) (env : Env .anon) (nP : Nat)
    (ms : MemberShape .anon) (tyA : Expr .anon) (s : Level) : Prop where
  fresh : env.find? ms.cvT.name = none
  notReserved : reservedBasisNames.contains ms.cvT.name = false
  notProjFn : ms.cvT.name.isProjFnShape = false
  lpsNodup : LevelParam.nodup ms.cvT.levelParams = true
  bounded : ms.cvT.type.looseBVarsBounded 0 = true
  noFvar : ms.cvT.type.hasFvar = false
  lpsRaw : ms.cvT.type.allLevelParamsDefined ms.cvT.levelParams = true
  lpsAnn : tyA.allLevelParamsDefined ms.cvT.levelParams = true
  constsResolve : tyA.constsResolve env = true
  ann : T.ann env 0 ms.cvT.type = some tyA
  tele : ∃ bs, ms.cvT.type.stripPis (nP + ms.nIdx) = some (bs, .sort s)
  typed : ∃ stype, rulesJ.infer env 0 tyA stype

theorem FormerOk.stripPis_ann {T : OracleTables} (hT : OracleSound T) {env : Env .anon}
    {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerOk T env nP ms tyA s) :
    ∃ bs', tyA.stripPis (nP + ms.nIdx) = some (bs', .sort s) := by
  obtain ⟨bs, hst⟩ := hf.tele
  exact stripPis_sort_of_annot (nP + ms.nIdx) (hT.ann env 0 ms.cvT.type tyA hf.ann) hst

theorem checkBlockTele_oracleOps {T : OracleTables} (hT : OracleSound T) {env : Env .anon}
    {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerOk T env nP ms tyA s) :
    checkBlockTele (oracleOps T) env nP ms = .ok ({ ms.cvT with type := tyA }, s) := by
  obtain ⟨bs', hst'⟩ := hf.stripPis_ann hT
  have hsp : isSortOrPi tyA = true := isSortOrPi_of_stripPis_sort hst'
  have hcv := checkConstantVal_oracleOps_of_sortOrPi hT hf.fresh hf.notReserved hf.notProjFn
    hf.lpsNodup hf.bounded hf.noFvar hf.ann hf.lpsRaw hf.lpsAnn hf.constsResolve hsp hf.typed
  unfold checkBlockTele
  simp only [hcv, checkSumTele, hst', unwrapOr, BEq.rfl, ↓reduceIte, bind, Except.bind, pure,
    Except.pure]

theorem checkBlockTeles_oracleOps {T : OracleTables} (hT : OracleSound T) {env : Env .anon}
    {nP : Nat} :
    ∀ {mss : List (MemberShape .anon)} {anns : List (Expr .anon × Level)},
      List.Forall₂ (fun ms a => FormerOk T env nP ms a.1 a.2) mss anns →
      checkBlockTeles (oracleOps T) env nP mss =
        .ok (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) mss anns)
  | [], [], .nil => rfl
  | ms :: mss, (tyA, s) :: anns, .cons hhead htail => by
    have h1 := checkBlockTele_oracleOps hT hhead
    have h2 := checkBlockTeles_oracleOps hT htail
    unfold checkBlockTeles
    simp only [h1, h2, List.zipWith_cons_cons, bind, Except.bind, pure, Except.pure]

/-- Positional definitional agreement of the first `nP` opened parameter domains of `ty`
against those of `ty0` at `env`. -/
def ParamsAgree (env : Env .anon) (nP : Nat) (ty0 ty : Expr .anon) : Prop :=
  ∀ fvs0 b0 fvs b,
    openPisAtFvars nP ty0 0 = some (fvs0, b0) →
    openPisAtFvars nP ty 0 = some (fvs, b) →
    ∀ j (hj : j < fvs.length) (hj0 : j < fvs0.length),
      rulesJ.defeq env j (fvs[j]'hj).fvarTypeD (fvs0[j]'hj0).fvarTypeD

theorem checkBlockDomsAt_oracleOps {T : OracleTables} {env : Env .anon} {off : Nat}
    {fvs doms : List (Expr .anon)} :
    ∀ (k : Nat) (hlf : k ≤ fvs.length) (hld : k ≤ doms.length),
      (∀ j (hj : j < k),
        rulesJ.defeq env (off + j)
          (fvs[j]'(Nat.lt_of_lt_of_le hj hlf)).fvarTypeD
          (doms[j]'(Nat.lt_of_lt_of_le hj hld))) →
      checkBlockDomsAt (oracleOps T) env off fvs doms k = .ok ()
  | 0, _, _, _ => rfl
  | k + 1, hlf, hld, hdef => by
    have hkf : k < fvs.length := by omega
    have hkd : k < doms.length := by omega
    have hdeq := oracleOps_isDefEq_true (T := T) (hdef k (Nat.lt_succ_self k))
    have hrest := checkBlockDomsAt_oracleOps (T := T) k (by omega) (by omega)
      (fun j hj => hdef j (Nat.lt_succ_of_lt hj))
    unfold checkBlockDomsAt
    simp only [List.getElem?_eq_getElem hkf, List.getElem?_eq_getElem hkd, unwrapOr, hdeq,
      ↓reduceIte, hrest, bind, Except.bind, pure, Except.pure]

theorem checkBlockAgree_oracleOps {T : OracleTables} {env : Env .anon} {nP : Nat}
    {cvTa0 : ConstantVal .anon} {s0 : Level}
    (hstrip0 : ∃ bs0 body0, cvTa0.type.stripPis nP = some (bs0, body0)) :
    ∀ {cvs : List (ConstantVal .anon × Level)},
      (∀ p ∈ cvs,
        (∃ bs body, p.1.type.stripPis nP = some (bs, body)) ∧
        ParamsAgree env nP cvTa0.type p.1.type ∧
        Level.isEquiv p.2 s0 = some true) →
      checkBlockAgree (oracleOps T) env nP cvTa0 s0 cvs = .ok ()
  | [], _ => rfl
  | (cvTa, s) :: rest, hall => by
    obtain ⟨hstrip, hparam, heqS⟩ := hall (cvTa, s) List.mem_cons_self
    obtain ⟨bs0, body0, hst0⟩ := hstrip0
    obtain ⟨bs, body, hst⟩ := hstrip
    obtain ⟨fvs0, b0, hop0, hlen0⟩ := openPisAtFvars_of_stripPis nP (d := 0) hst0
    obtain ⟨fvs, b, hop, hlen⟩ := openPisAtFvars_of_stripPis nP (d := 0) hst
    have hdoms : checkBlockDomsAt (oracleOps T) env 0 fvs (fvs0.map Expr.fvarTypeD) nP = .ok () := by
      apply checkBlockDomsAt_oracleOps nP (by omega) (by simp [hlen0])
      intro j hj
      have hjf : j < fvs.length := by omega
      have hj0 : j < fvs0.length := by omega
      simpa only [Nat.zero_add, List.getElem_map] using hparam fvs0 b0 fvs b hop0 hop j hjf hj0
    have hzero := isEquiv_zero_congr_of_isEquiv heqS
    have htail := checkBlockAgree_oracleOps (T := T) ⟨bs0, body0, hst0⟩
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    unfold checkBlockAgree
    simp only [hop0, hop, unwrapOr, hlen, hlen0, BEq.rfl, ↓reduceIte, hdoms, liftFueled, heqS,
      hzero, htail, bind, Except.bind, pure, Except.pure]

private theorem consBlockInds_eq_append (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat) (env : Env .anon),
      ∃ new : List (ConstantInfo .anon),
        consBlockInds p₁ isRec cvTas i env = ⟨new ++ env.consts⟩ ∧
        ∀ c ∈ new, ∃ cv ∈ cvTas, c.name = cv.name
  | [], _, env => ⟨[], rfl, fun _ hc => nomatch hc⟩
  | cvTa :: rest, i, env => by
    obtain ⟨new, heq, hmem⟩ :=
      consBlockInds_eq_append p₁ isRec rest (i + 1) ⟨.indInfo cvTa (blockCapsAt p₁ i isRec) :: env.consts⟩
    refine ⟨new ++ [.indInfo cvTa (blockCapsAt p₁ i isRec)], ?_, ?_⟩
    · simp only [consBlockInds, heq, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨cv, hcv, hnm⟩ := hmem c h1
        exact ⟨cv, List.mem_cons_of_mem _ hcv, hnm⟩
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨cvTa, List.mem_cons_self, rfl⟩

theorem envExt_consBlockInds (p₁ : BlockShape .anon) (isRec : Bool)
    (cvTas : List (ConstantVal .anon)) (i : Nat) (env : Env .anon)
    (hfresh : ∀ cv ∈ cvTas, env.find? cv.name = none)
    (hproj : ∀ cv ∈ cvTas, cv.name.isProjFnShape = false) :
    EnvExt env (consBlockInds p₁ isRec cvTas i env) := by
  obtain ⟨new, heq, hmem⟩ := consBlockInds_eq_append p₁ isRec cvTas i env
  rw [heq]
  apply EnvExt.append
  · intro c hc
    obtain ⟨cv, hcv, hnm⟩ := hmem c hc
    rw [hnm]
    exact hfresh cv hcv
  · intro c hc T _ _ _ hEq
    obtain ⟨cv, hcv, hnm⟩ := hmem c hc
    have hpf := hproj cv hcv
    rw [← hnm, hEq] at hpf
    exact nomatch hpf

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)
  | [], [], .nil, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons h _, 0, _, _ => h
  | _ :: _, _ :: _, .cons _ htail, i + 1, hx, hy =>
    forall₂_getElem htail i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem mem_zipWith_iff {α β γ : Type} {f : α → β → γ} :
    ∀ {xs : List α} {ys : List β} {z : γ} (hlen : xs.length = ys.length),
      (z ∈ List.zipWith f xs ys ↔
        ∃ (i : Nat) (hi : i < xs.length), f (xs[i]'hi) (ys[i]'(hlen ▸ hi)) = z)
  | [], [], _, _ => by simp
  | x :: xs, y :: ys, z, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, List.mem_cons, mem_zipWith_iff hlen]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩

/-- **Stage 1 (`checkBlockInds`) over `oracleOps T`**: given per-member `FormerOk` from
`check_originals` and pairwise `ParamsAgree` + `Level.isEquiv` from `peers_agree`,
`checkBlockInds (oracleOps T) env p₀ isRec` succeeds with the exact annotated formers,
completed shape `p₁`, and extended environment `env₁` (`EnvExt env env₁`). -/
theorem checkBlockInds_oracleOps {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (h0 : FormerOk T env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) :
    let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
    let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
    let cvTas := cvTa0 :: cvsRest.map (·.1)
    let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    checkBlockInds (oracleOps T) env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
    EnvExt env env₁ := by
  have htele0 := checkBlockTele_oracleOps hT h0
  have hteles := checkBlockTeles_oracleOps hT hrest
  have hlenEq : rest.length = annsRest.length := hrest.length_eq
  obtain ⟨bs0, hst0Full⟩ := h0.stripPis_ann hT
  obtain ⟨bs0P, mid0, _, hst0P, _⟩ := stripPis_split p₀.nP ms0.nIdx hst0Full
  have hAg : checkBlockAgree (oracleOps T) env p₀.nP { ms0.cvT with type := tyA0 } s0
      (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest) = .ok () := by
    apply checkBlockAgree_oracleOps ⟨bs0P, mid0, hst0P⟩
    intro pair hpair
    rw [mem_zipWith_iff hlenEq] at hpair
    obtain ⟨i, hi, rfl⟩ := hpair
    have hiA : i < annsRest.length := by omega
    have hfi : FormerOk T env p₀.nP rest[i] annsRest[i].1 annsRest[i].2 :=
      forall₂_getElem hrest i hi hiA
    obtain ⟨bsi, hstiFull⟩ := hfi.stripPis_ann hT
    obtain ⟨bsiP, midi, _, hstiP, _⟩ := stripPis_split p₀.nP rest[i].nIdx hstiFull
    obtain ⟨hpA, hsE⟩ := hagree annsRest[i] (List.getElem_mem hiA)
    exact ⟨⟨bsiP, midi, hstiP⟩, hpA, hsE⟩
  have hrun :
      checkBlockInds (oracleOps T) env p₀ isRec =
        .ok (consBlockInds
              (p₀.toBlockShape.withSorts s0
                (s0 :: (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest).map (·.2)))
              isRec
              ({ ms0.cvT with type := tyA0 } ::
                (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest).map (·.1))
              0 env,
            { ms0.cvT with type := tyA0 } ::
              (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest).map (·.1),
            p₀.toBlockShape.withSorts s0
              (s0 :: (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest).map (·.2))) := by
    unfold checkBlockInds
    rw [hmem]
    simp only [htele0, hteles, hAg, bind, Except.bind, pure, Except.pure]
  have hext : EnvExt env (consBlockInds
      (p₀.toBlockShape.withSorts s0
        (s0 :: (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest).map (·.2)))
      isRec
      ({ ms0.cvT with type := tyA0 } ::
        (List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest).map (·.1))
      0 env) := by
    apply envExt_consBlockInds
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv
      · exact h0.fresh
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
        rw [mem_zipWith_iff hlenEq] at hpair
        obtain ⟨i, hi, rfl⟩ := hpair
        exact (forall₂_getElem hrest i hi (by omega)).fresh
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv
      · exact h0.notProjFn
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
        rw [mem_zipWith_iff hlenEq] at hpair
        obtain ⟨i, hi, rfl⟩ := hpair
        exact (forall₂_getElem hrest i hi (by omega)).notProjFn
  exact ⟨hrun, hext⟩

/-- Parameter-domain agreement of the first `nP` binders of `ty` against `ty0` at `env`,
either directly via `StructDomsJ` or in member 0's variable annotations via `SharedStructDomsJ`. -/
def ParamsAgreeJ (env : Env .anon) (nP : Nat) (ty0 ty : Expr .anon) : Prop :=
  ∀ tfvs0 trest0 tfvs trest,
    openPisAtFvars nP ty0 0 = some (tfvs0, trest0) →
    openPisAtFvars nP ty 0 = some (tfvs, trest) →
    StructDomsJ rulesJ env 0 tfvs (tfvs0.map Expr.fvarTypeD) nP ∨
      SharedStructDomsJ rulesJ env tfvs tfvs0 nP

theorem openPisAtFvars_length :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {body : Expr .anon},
      openPisAtFvars n e d = some (fvs, body) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, e, d, fvs, body, h => by
    cases e with
    | forallE dom bo _ =>
      simp only [openPisAtFvars] at h
      cases htail : openPisAtFvars n (bo.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [htail] at h; exact nomatch h
      | some p =>
        rw [htail] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, openPisAtFvars_length n htail]
    | _ => simp [openPisAtFvars] at h

theorem paramsAgreeJ_refl (env : Env .anon) (nP : Nat) (ty : Expr .anon) :
    ParamsAgreeJ env nP ty ty := by
  intro tfvs0 trest0 tfvs trest hop0 hop
  have hpair := Option.some.inj (hop0.symm.trans hop)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hlen := openPisAtFvars_length nP hop0
  refine .inl fun i hi => ?_
  have hi' : i < tfvs0.length := by omega
  refine ⟨tfvs0[i]'hi', (tfvs0[i]'hi').fvarTypeD,
    List.getElem?_eq_getElem hi', ?_, DefEq.refl⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hi']
  rfl

theorem paramsAgreeJ_zero (env : Env .anon) (ty0 ty : Expr .anon) :
    ParamsAgreeJ env 0 ty0 ty :=
  fun _ _ _ _ _ _ => .inl fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- **Stage 1 (`BlockIndsRunJ`) directly from `FormerCore`**: given per-member `FormerCore`
from `check_originals`, parameter-domain agreement (`StructDomsJ` or `SharedStructDomsJ`), and
semantic sort equality against member 0, `BlockIndsRunJ rulesJ env p₀ isRec` holds with each
member's own annotated former, completed shape `p₁`, and extended environment `env₁`. -/
theorem blockIndsRunJ_of_formerCores
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (h0 : FormerCore env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
      (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0)) :
    let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
    let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
    let cvTas := cvTa0 :: cvsRest.map (·.1)
    let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
    EnvExt env env₁ := by
  have htele0 := h0.blockTeleRunJ
  have hteles := blockTelesRunJ_of_formerCores hrest
  have hlenEq : rest.length = annsRest.length := hrest.length_eq
  obtain ⟨bs0, hst0Full⟩ := h0.stripPis_ann
  obtain ⟨bs0P, mid0, _, hst0P, _⟩ := stripPis_split p₀.nP ms0.nIdx hst0Full
  obtain ⟨tfvs0, trest0, hop0, hlen0⟩ := openPisAtFvars_of_stripPis p₀.nP (d := 0) hst0P
  refine ⟨⟨ms0, rest, { ms0.cvT with type := tyA0 }, s0,
    List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest,
    hmem, htele0, hteles, ?_, rfl, rfl, rfl⟩, ?_⟩
  · intro q hq
    rw [mem_zipWith_iff hlenEq] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have hiA : i < annsRest.length := by omega
    have hfi : FormerCore env p₀.nP rest[i] annsRest[i].1 annsRest[i].2 :=
      forall₂_getElem hrest i hi hiA
    obtain ⟨bsi, hstiFull⟩ := hfi.stripPis_ann
    obtain ⟨bsiP, midi, _, hstiP, _⟩ := stripPis_split p₀.nP rest[i].nIdx hstiFull
    obtain ⟨tfvs, trest, hop, hlen⟩ := openPisAtFvars_of_stripPis p₀.nP (d := 0) hstiP
    obtain ⟨hpa, hev⟩ := hagree annsRest[i] (List.getElem_mem hiA)
    exact ⟨hev, isEquiv_zero_congr_of_eval_eq hev,
      tfvs0, trest0, tfvs, trest, hop0, hop, hlen.trans hlen0.symm,
      hpa tfvs0 trest0 tfvs trest hop0 hop⟩
  · apply envExt_consBlockInds
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv
      · exact h0.fresh
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
        rw [mem_zipWith_iff hlenEq] at hpair
        obtain ⟨i, hi, rfl⟩ := hpair
        exact (forall₂_getElem hrest i hi (by omega)).fresh
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv
      · exact h0.notProjFn
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
        rw [mem_zipWith_iff hlenEq] at hpair
        obtain ⟨i, hi, rfl⟩ := hpair
        exact (forall₂_getElem hrest i hi (by omega)).notProjFn

theorem FormerOk.toFormerCore {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerOk T env nP ms tyA s) :
    FormerCore env nP ms tyA s where
  fresh := hf.fresh
  notReserved := hf.notReserved
  notProjFn := hf.notProjFn
  lpsNodup := hf.lpsNodup
  bounded := hf.bounded
  noFvar := hf.noFvar
  lpsRaw := hf.lpsRaw
  lpsAnn := hf.lpsAnn
  constsResolve := hf.constsResolve
  ann := hT.ann env 0 ms.cvT.type tyA hf.ann
  tele := hf.tele
  typed := hf.typed

theorem blockIndsRunJ_oracleOps {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (h0 : FormerOk T env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
      (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0)) :
    let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
    let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
    let cvTas := cvTa0 :: cvsRest.map (·.1)
    let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
    EnvExt env env₁ :=
  blockIndsRunJ_of_formerCores hmem (h0.toFormerCore hT)
    (hrest.imp fun _ _ h => h.toFormerCore hT) hagree

/-! ## Index binder sorts and `checkBlockIdxSorts` -/

/-- Inverting `Rules.Infer` along `openPisAtFvars`: every opened binder domain infers a type
that reduces to a sort. -/
theorem infer_openPisAtFvars_doms {env : Env .anon} :
    ∀ (n : Nat) {d : Nat} {ty stype : Expr .anon} {fvs : List (Expr .anon)} {body : Expr .anon},
      Infer env .full d ty stype →
      openPisAtFvars n ty d = some (fvs, body) →
      ∀ j (hj : j < fvs.length),
        ∃ domTy u, rulesJ.infer env (d + j) (fvs[j]'hj).fvarTypeD domTy ∧
          rulesJ.sort env (d + j) domTy u
  | 0, _, _, _, fvs, _, _, hop, j, hj => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, _⟩ := hop
    exact absurd hj (Nat.not_lt_zero j)
  | n + 1, d, ty, stype, fvs, body, hinf, hop, j, hj => by
    cases ty with
    | forallE dom bo mb =>
      simp only [openPisAtFvars] at hop
      cases htail : openPisAtFvars n (bo.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [htail] at hop; exact nomatch hop
      | some p =>
        rw [htail] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        obtain ⟨s, u, bs, _, hs, hu, hbs, _, _, _⟩ := Infer.forallE_inv hinf
        cases j with
        | zero =>
          exact ⟨s, u, hs, hu⟩
        | succ j' =>
          have hj' : j' < p.1.length := by simpa using hj
          have ih := infer_openPisAtFvars_doms n hbs htail j' hj'
          rwa [show d + 1 + j' = d + (j' + 1) by omega] at ih
    | _ => simp [openPisAtFvars] at hop

/-- Every index binder domain of a checked type former has an inferred type and sort in any
environment extension `env₁` (`EnvExt env env₁`). -/
theorem former_idx_doms_have_sorts {env env₁ : Env .anon} (hext : EnvExt env env₁)
    {nP nIdx : Nat} {ty stype : Expr .anon} {fvs : List (Expr .anon)} {body : Expr .anon}
    (hinf : rulesJ.infer env 0 ty stype)
    (hop : openPisAtFvars (nP + nIdx) ty 0 = some (fvs, body))
    (j : Nat) (hj : j < (fvs.drop nP).length) :
    ∃ domTy u,
      rulesJ.infer env₁ (nP + j) ((fvs.drop nP)[j]'hj).fvarTypeD domTy ∧
      rulesJ.sort env₁ (nP + j) domTy u := by
  have hjFull : nP + j < fvs.length := by
    simp only [List.length_drop] at hj
    omega
  obtain ⟨domTy, u, hdi, hds⟩ := infer_openPisAtFvars_doms (nP + nIdx) hinf hop (nP + j) hjFull
  simp only [Nat.zero_add] at hdi hds
  refine ⟨domTy, u, ?_, ?_⟩
  · change Infer env₁ .full (nP + j) ((fvs.drop nP)[j]'hj).fvarTypeD domTy
    rw [List.getElem_drop]
    exact Infer.weaken hext hdi
  · exact Red.weaken hext hds

/-- Oracle pinning for a member's index binder domains at `env₁`: `T.inf` pins a type that
reduces to a sort under `rulesJ`. -/
def IdxSortsPinned (T : OracleTables) (env₁ : Env .anon) (nP : Nat)
    (ms : MemberShape .anon) (cvTa : ConstantVal .anon) : Prop :=
  ∀ fvs body, openPisAtFvars (nP + ms.nIdx) cvTa.type 0 = some (fvs, body) →
    ∀ j (hj : j < (fvs.drop nP).length),
      ∃ ty u,
        T.inf env₁ (nP + j) ((fvs.drop nP)[j]'hj).fvarTypeD = some ty ∧
        rulesJ.sort env₁ (nP + j) ty u

theorem checkStructFieldSortsI_idx_oracleOps {T : OracleTables} (hT : OracleSound T)
    {env₁ : Env .anon} {s : Level} {nP : Nat} {fvs : List (Expr .anon)} :
    ∀ (k : Nat) (hlen : k ≤ fvs.length),
      (∀ j (hj : j < k),
        ∃ ty u,
          T.inf env₁ (nP + j) (fvs[j]'(Nat.lt_of_lt_of_le hj hlen)).fvarTypeD = some ty ∧
          rulesJ.sort env₁ (nP + j) ty u) →
      ∃ isorts,
        checkStructFieldSortsI (oracleOps T) env₁ true false s nP fvs [] k = .ok isorts ∧
        isorts.length = k
  | 0, _, _ => ⟨[], rfl, rfl⟩
  | k + 1, hlen, hpin => by
    have hk : k < fvs.length := by omega
    obtain ⟨ty, u₀, hinfPin, hsortRule⟩ := hpin k (Nat.lt_succ_self k)
    obtain ⟨u, hsortEq, _⟩ := oracleOps_sort_exists hT ⟨u₀, hsortRule⟩
    obtain ⟨rest, hrestEq, hrestLen⟩ :=
      checkStructFieldSortsI_idx_oracleOps hT (s := s) k (by omega)
        (fun j hj => hpin j (Nat.lt_succ_of_lt hj))
    refine ⟨rest ++ [u], ?_, by simp [hrestLen]⟩
    unfold checkStructFieldSortsI
    simp only [List.getElem?_eq_getElem hk, unwrapOr, oracleOps_inf_of_some hinfPin, hsortEq,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrestEq, bind, Except.bind, pure, Except.pure]

/-- **Stage 6 (`checkBlockIdxSorts`) over `oracleOps T`**: given that each annotated former
is a syntactic telescope of `q.nP + ms.nIdx` binders ending in a sort and `T.inf` pins each
index domain to a type reducing to a sort, `checkBlockIdxSorts` succeeds. -/
theorem checkBlockIdxSorts_oracleOps {T : OracleTables} (hT : OracleSound T)
    {env₁ : Env .anon} {q : BlockShape .anon} :
    ∀ (pairs : List (MemberShape .anon × ConstantVal .anon)),
      (∀ mc ∈ pairs, ∃ bs s, mc.2.type.stripPis (q.nP + mc.1.nIdx) = some (bs, .sort s)) →
      (∀ mc ∈ pairs, IdxSortsPinned T env₁ q.nP mc.1 mc.2) →
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ q pairs = .ok isorts ∧
        isorts.length = pairs.length
  | [], _, _ => ⟨[], rfl, rfl⟩
  | (ms, cvTa) :: rest, htele, hpin => by
    obtain ⟨bs, s, hst⟩ := htele (ms, cvTa) List.mem_cons_self
    obtain ⟨fvs, body, hop, hlen⟩ := openPisAtFvars_of_stripPis (q.nP + ms.nIdx) (d := 0) hst
    have hdropLen : (fvs.drop q.nP).length = ms.nIdx := by simp [hlen]
    obtain ⟨isorts0, his0, _⟩ :=
      checkStructFieldSortsI_idx_oracleOps hT (env₁ := env₁) (s := q.resSort) (nP := q.nP)
        (fvs := fvs.drop q.nP) ms.nIdx (by omega)
        (fun j hj => hpin (ms, cvTa) List.mem_cons_self fvs body hop j (by omega))
    obtain ⟨isortsRest, hisRest, hlenRest⟩ :=
      checkBlockIdxSorts_oracleOps hT rest
        (fun mc hmc => htele mc (List.mem_cons_of_mem _ hmc))
        (fun mc hmc => hpin mc (List.mem_cons_of_mem _ hmc))
    refine ⟨isorts0 :: isortsRest, ?_, by simp [hlenRest]⟩
    unfold checkBlockIdxSorts
    simp only [hop, unwrapOr, his0, hisRest, bind, Except.bind, pure, Except.pure]

/-- Combined formers + index-sorts stages for `DeclBlockRunJ rulesJ`: runs
`checkBlockInds (oracleOps T) env p₀ isRec = .ok (env₁, cvTas, p₁)` and
`checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts`
with `p = p₀.complete p₁` and `EnvExt env env₁`. -/
theorem formers_and_idxSorts_oracleOps {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (h0 : FormerOk T env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true)
    (hidxPin :
      let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      ∀ mc ∈ (p₀.complete p₁).members.zip cvTas, IdxSortsPinned T env₁ p₁.nP mc.1 mc.2) :
    let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
    let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
    let cvTas := cvTa0 :: cvsRest.map (·.1)
    let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    checkBlockInds (oracleOps T) env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
    EnvExt env env₁ ∧
    ∃ isorts,
      checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
      isorts.length = p.members.length := by
  obtain ⟨hinds, hext⟩ := checkBlockInds_oracleOps hT hmem h0 hrest hagree
  refine ⟨hinds, hext, ?_⟩
  have hlenEq : rest.length = annsRest.length := hrest.length_eq
  set cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
  set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
  set cvTas := cvTa0 :: cvsRest.map (·.1)
  set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
  set env₁ := consBlockInds p₁ isRec cvTas 0 env
  have hteleAll : ∀ mc ∈ (p₀.complete p₁).members.zip cvTas,
      ∃ bs s, mc.2.type.stripPis (p₁.nP + mc.1.nIdx) = some (bs, .sort s) := by
    intro mc hmc
    have hmemP : (p₀.complete p₁).members = ms0 :: rest := by
      simp only [BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      exact hmem
    rw [hmemP] at hmc
    simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
    rcases hmc with rfl | hmc
    · obtain ⟨bs', hst'⟩ := h0.stripPis_ann hT
      exact ⟨bs', s0, hst'⟩
    · have hlenCvs : (cvsRest.map (·.1)).length = rest.length := by
        simp [cvsRest, List.length_zipWith, hlenEq]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
      simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
      simp only [List.getElem_zip] at hget
      rw [← hget]
      have hiA : i < annsRest.length := by omega
      have hfi : FormerOk T env p₀.nP rest[i] annsRest[i].1 annsRest[i].2 :=
        forall₂_getElem hrest i hi hiA
      obtain ⟨bs', hst'⟩ := hfi.stripPis_ann hT
      have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
          annsRest[i].1 := by
        simp [cvsRest]
      exact ⟨bs', annsRest[i].2, by simpa only [p₁, BlockShape.withSorts_nP, htyEq] using hst'⟩
  obtain ⟨isorts, his, hlen⟩ :=
    checkBlockIdxSorts_oracleOps hT ((p₀.complete p₁).members.zip cvTas) hteleAll hidxPin
  refine ⟨isorts, his, ?_⟩
  have hlenZip : ((p₀.complete p₁).members.zip cvTas).length = (p₀.complete p₁).members.length := by
    have hmemP : (p₀.complete p₁).members = ms0 :: rest := by
      simp only [BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      exact hmem
    rw [hmemP]
    simp [cvTas, cvsRest, hlenEq]
  exact hlen.trans hlenZip

/-- Combined `BlockIndsRunJ` + index-sorts stages for `DeclBlockRunJ rulesJ`: establishes
`BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁` and
`checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts`
with `p = p₀.complete p₁` and `EnvExt env env₁`. -/
theorem blockIndsRunJ_and_idxSorts_oracleOps {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (h0 : FormerCore env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
      (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0))
    (hidxPin :
      let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      ∀ mc ∈ (p₀.complete p₁).members.zip cvTas, IdxSortsPinned T env₁ p₁.nP mc.1 mc.2) :
    let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
    let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
    let cvTas := cvTa0 :: cvsRest.map (·.1)
    let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
    EnvExt env env₁ ∧
    ∃ isorts,
      checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
      isorts.length = p.members.length := by
  obtain ⟨hinds, hext⟩ := blockIndsRunJ_of_formerCores hmem h0 hrest hagree
  refine ⟨hinds, hext, ?_⟩
  have hlenEq : rest.length = annsRest.length := hrest.length_eq
  set cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
  set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
  set cvTas := cvTa0 :: cvsRest.map (·.1)
  set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
  set env₁ := consBlockInds p₁ isRec cvTas 0 env
  have hteleAll : ∀ mc ∈ (p₀.complete p₁).members.zip cvTas,
      ∃ bs s, mc.2.type.stripPis (p₁.nP + mc.1.nIdx) = some (bs, .sort s) := by
    intro mc hmc
    have hmemP : (p₀.complete p₁).members = ms0 :: rest := by
      simp only [BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      exact hmem
    rw [hmemP] at hmc
    simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
    rcases hmc with rfl | hmc
    · obtain ⟨bs', hst'⟩ := h0.stripPis_ann
      exact ⟨bs', s0, hst'⟩
    · have hlenCvs : (cvsRest.map (·.1)).length = rest.length := by
        simp [cvsRest, List.length_zipWith, hlenEq]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
      simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
      simp only [List.getElem_zip] at hget
      rw [← hget]
      have hiA : i < annsRest.length := by omega
      have hfi : FormerCore env p₀.nP rest[i] annsRest[i].1 annsRest[i].2 :=
        forall₂_getElem hrest i hi hiA
      obtain ⟨bs', hst'⟩ := hfi.stripPis_ann
      have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
          annsRest[i].1 := by
        simp [cvsRest]
      exact ⟨bs', annsRest[i].2, by simpa only [p₁, BlockShape.withSorts_nP, htyEq] using hst'⟩
  obtain ⟨isorts, his, hlen⟩ :=
    checkBlockIdxSorts_oracleOps hT ((p₀.complete p₁).members.zip cvTas) hteleAll hidxPin
  refine ⟨isorts, his, ?_⟩
  have hlenZip : ((p₀.complete p₁).members.zip cvTas).length = (p₀.complete p₁).members.length := by
    have hmemP : (p₀.complete p₁).members = ms0 :: rest := by
      simp only [BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      exact hmem
    rw [hmemP]
    simp [cvTas, cvsRest, hlenEq]
  exact hlen.trans hlenZip

#guard_kernel_axioms IxVM_A.Ordinary.isEquiv_zero_congr_of_eval_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_length [propext]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgreeJ_refl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgreeJ_zero [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockIndsRunJ_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockIndsRunJ_and_idxSorts_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.levelParam_nodup_of_nodup [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.levelParam_nodup_range [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.isEquiv_zero_congr_of_isEquiv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_instantiate1_sort [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_abstract1_sort [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_sort_of_annot [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.isSortOrPi_of_stripPis_sort [propext]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_split [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_instantiate1 [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_of_stripPis [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_inf_of_some [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_infer_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_sort_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkConstantVal_oracleOps_of_sortOrPi [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.FormerOk.stripPis_ann [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockTele_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockTeles_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockDomsAt_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockAgree_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.envExt_consBlockInds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockInds_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.infer_openPisAtFvars_doms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.former_idx_doms_have_sorts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStructFieldSortsI_idx_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockIdxSorts_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formers_and_idxSorts_oracleOps [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
