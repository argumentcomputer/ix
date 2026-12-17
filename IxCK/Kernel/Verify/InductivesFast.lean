module

public import IxCK.Kernel.Checker.Indexed
public import IxCK.Kernel.Verify.CoreFast
public import IxCK.Kernel.Verify.Silent
public import IxCK.Kernel.Verify.Rules.StoreClosed
public import IxCK.Kernel.Verify.Inductives.SumInv
public import IxCK.Kernel.Semantics.Inductives.DeclNativeJ
public import IxCK.Kernel.Semantics.DeclIndJ
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Shift
import IxCK.Kernel.Verify.Level
import IxCK.Kernel.Verify.EnvWF

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Soundness of first-order `fastOpsSilent` on `checkNative` and `checkModeledFast`

Proves that instantiating `checkNative` and `checkModeledFast` with the first-order
`CoreFast` + `LevelFast` record `fastOpsSilent fuel pre` produces:
* `Semantics.DeclNativeRunJ J env p₀ env₂` (`checkNative_fast_rulesJ`), and
* `Semantics.DeclIndRunJ J env block env₂` (`checkModeledFast_rulesJ`),

for any judgement package `J` satisfying `RulesPack J` and any `StoreClosed env`.
This completely eliminates `fueledOpsSilent` / `coreKnotSilent` / `checkProjIota`
from `checkDeclIndexed` and `checkDeclTrie` without touching `Model/` imports
(respecting `Tests/Ix/Kernel/Layering.lean`).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

/-! ## `SilentM` monad inversion helpers -/

private theorem silentBind_ok {α β : Type} {x : SilentM md α} {f : α → SilentM md β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

private theorem silentUnwrapOr_ok {α : Type} {o : Option α} {e : CheckError md} {a : α}
    (h : (unwrapOr o e : SilentM md α) = .ok a) : o = some a := by
  cases o with
  | none => exact nomatch h
  | some v => exact congrArg some (SilentM.ok.inj h)

private theorem liftOptSilent_ok' {α : Type} {o : Option α} {a : α}
    (h : liftOptSilent (md := md) o = .ok a) : o = some a := by
  cases o with
  | none => exact nomatch h
  | some v => exact congrArg some (SilentM.ok.inj h)

/-! ## `Rules.Annot` scoping and `StoreClosed` preservation -/

private theorem annot_wscoped_base {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    Expr.WScoped d e → Expr.WScoped d e' := by
  induction h with
  | bvar | fvar _ | sort | const | lit => exact id
  | app _ _ ihf iha =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨ihf hw.1, iha hw.2⟩
  | forallE _ _ ihty ihbody =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    have hwty' := ihty hw.1
    exact ⟨hwty', WScoped.abstract1 0 (ihbody (hwty'.instantiate1 0 hw.2))⟩
  | lam _ _ ihty ihbody =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    have hwty' := ihty hw.1
    exact ⟨hwty', WScoped.abstract1 0 (ihbody (hwty'.instantiate1 0 hw.2))⟩
  | proj _ ih =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    exact ih hw
  | letE _ ih =>
    intro hw
    simp only [Expr.WScoped] at hw
    exact ih (Expr.WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
  | letE' _ _ ihv ihb =>
    intro hw
    simp only [Expr.WScoped] at hw
    exact ihb (Expr.WScoped.instantiate1_gen (ihv hw.2.1) 0 hw.2.2)

private theorem annot_hasFvar_false {e e' : Expr md} (h : Rules.Annot 0 e e')
    (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  Expr.not_hasFvar_of_fvarsBelow_zero
    ((annot_wscoped_base h (Expr.WScoped.of_not_hasFvar hfv)).fvarsBelow)

private theorem storeClosed_cons_ind {env : Env md} (hSC : StoreClosed env)
    {cv : ConstantVal md} {caps : IndCaps md} (hty : cv.type.hasFvar = false) :
    StoreClosed ⟨.indInfo cv caps :: env.consts⟩ where
  type := by
    intro k c hf
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := by
    intro k cv' v h hf
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.defn hf
  rhs := by
    intro k cv' mI rP rules hf rl hrl
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.rhs hf rl hrl
  proj := by
    intro sn i entry hent
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact nomatch hft
    · exact hSC.proj (Env.findProj?_of_table hft hi)

private theorem storeClosed_cons_ctor {env : Env md} (hSC : StoreClosed env)
    {cv : ConstantVal md} {nP nF : Nat} (hty : cv.type.hasFvar = false) :
    StoreClosed ⟨.ctorInfo cv nP nF :: env.consts⟩ where
  type := by
    intro k c hf
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := by
    intro k cv' v h hf
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.defn hf
  rhs := by
    intro k cv' mI rP rules hf rl hrl
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.rhs hf rl hrl
  proj := by
    intro sn i entry hent
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact nomatch hft
    · exact hSC.proj (Env.findProj?_of_table hft hi)

private theorem storeClosed_cons_rec_nil {env : Env md} (hSC : StoreClosed env)
    {cv : ConstantVal md} {mI rP : Nat} (hty : cv.type.hasFvar = false) :
    StoreClosed ⟨.recInfo cv mI rP [] :: env.consts⟩ where
  type := by
    intro k c hf
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := by
    intro k cv' v h hf
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.defn hf
  rhs := by
    intro k cv' mI' rP' rules hf rl hrl
    rw [Env.find?_cons] at hf
    split at hf
    · obtain ⟨_, _, _, rfl⟩ := ConstantInfo.recInfo.inj (Option.some.inj hf)
      exact nomatch hrl
    · exact hSC.rhs hf rl hrl
  proj := by
    intro sn i entry hent
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact nomatch hft
    · exact hSC.proj (Env.findProj?_of_table hft hi)

private theorem storeClosed_consSumCtors {nP : Nat}
    {cs : List (ConstantVal md × Nat)} {env : Env md}
    (hSC : StoreClosed env)
    (hcs : ∀ c ∈ cs, c.1.type.hasFvar = false) :
    StoreClosed (consSumCtors nP cs env) := by
  induction cs generalizing env with
  | nil => exact hSC
  | cons c cs ih =>
    exact ih (storeClosed_cons_ctor hSC (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

/-! ## Soundness record for `SilentM` `CheckerOps` -/

/-- Soundness bundle connecting a `SilentM` `CheckerOps` instantiation to any
judgement package `J` at `StoreClosed` environments. -/
structure FastOpsPack (ops : CheckerOps md (SilentM md)) (J : Judgements md) : Prop where
  annot : ∀ env d e e', StoreClosed env → ops.annotate env d e = .ok e' → J.annot env d e e'
  annotClosed : ∀ env e e', StoreClosed env → ops.annotate env 0 e = .ok e' →
    e.hasFvar = false → e'.hasFvar = false
  infer : ∀ env d e t, StoreClosed env → ops.inferType env d e = .ok t → J.infer env d e t
  defeq : ∀ env d a b, StoreClosed env → ops.isDefEq env d a b = .ok true → J.defeq env d a b
  sort : ∀ env d t u, StoreClosed env → ops.ensureSort env d t = .ok u → J.sort env d t u
  whnf : ∀ env d e w, StoreClosed env → ops.whnf env d e = .ok w → J.whnf env d e w
  leq : ∀ l r, ops.leqLevel l r = .ok true → ∀ φ, Level.eval φ l ≤ Level.eval φ r

/-- `fastOpsSilentNat natOps fuel pre` satisfies `FastOpsPack` for any `RulesPack J`. -/
theorem fastOpsPackNat_of_rulesPack (natOps : Bool) {J : Judgements md} (hJ : RulesPack J)
    (fuel : Nat) (pre : Bool) : FastOpsPack (fastOpsSilentNat (md := md) natOps fuel pre) J where
  annot env d e e' hSC h :=
    hJ.annot env d e e' (annotateFast_soundP (mkTrieOfEnv_agree env) hSC h)
  annotClosed env _e _e' hSC h hfv :=
    annot_hasFvar_false (annotateFast_soundP (mkTrieOfEnv_agree env) hSC h) hfv
  infer env d e t hSC h :=
    hJ.infer env d e t (inferFast_soundP (mkTrieOfEnv_agree env) hSC (by simp [PrimEnableValid]) h)
  defeq env d a b hSC h :=
    hJ.defeq env d a b (isDefEqFast_soundP (mkTrieOfEnv_agree env) hSC (by simp [PrimEnableValid]) h)
  sort env d t u hSC h :=
    hJ.sort env d t u (ensureSortFast_soundP (mkTrieOfEnv_agree env) hSC (by simp [PrimEnableValid]) h)
  whnf env d e w hSC h :=
    hJ.whnf env d e w (whnfFast_soundP (mkTrieOfEnv_agree env) hSC (by simp [PrimEnableValid]) h)
  leq _l _r h := Level.leqPure_sound (liftOptSilent_ok' h)

/-- `fastOpsSilent fuel pre` satisfies `FastOpsPack` for any `RulesPack J`. -/
theorem fastOpsPack_of_rulesPack {J : Judgements md} (hJ : RulesPack J)
    (fuel : Nat) (pre : Bool) : FastOpsPack (fastOpsSilent (md := md) fuel pre) J :=
  fastOpsPackNat_of_rulesPack true hJ fuel pre

/-! ## Shared helper inversions under `FastOpsPack` -/

private theorem checkConstantVal_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env)
    {cv cvA : ConstantVal md} (h : checkConstantVal ops env cv = .ok cvA) :
    ConstantValCheckJ J env cv cvA ∧ cvA.type.hasFvar = false := by
  unfold checkConstantVal at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  simp only [if_neg hdup, pure_bind] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  simp only [if_neg hres, pure_bind] at h
  have hresF : reservedBasisNames.contains cv.name = false := by
    cases hr : reservedBasisNames.contains cv.name with
    | false => rfl
    | true => exact absurd hr hres
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  simp only [if_neg hpsh, pure_bind] at h
  have hpshF : cv.name.isProjFnShape = false := by
    cases hp : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd hp hpsh
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg hnd] at h; exact nomatch h
  simp only [if_pos hnd, pure_bind] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg hlb] at h; exact nomatch h
  simp only [if_pos hlb, pure_bind] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  simp only [if_neg hfv, pure_bind] at h
  have hfvF : cv.type.hasFvar = false := by
    cases hf : cv.type.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  obtain ⟨type', hann, h⟩ := silentBind_ok h
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => rw [if_neg hlp] at h; exact nomatch h
  simp only [if_pos hlp, pure_bind] at h
  obtain ⟨_, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
  by_cases hcr : type'.constsResolve env = true
  case neg => rw [if_neg hcr] at h; exact nomatch h
  simp only [if_pos hcr, pure_bind] at h
  obtain ⟨stype, hinf, h⟩ := silentBind_ok h
  obtain ⟨u, hsort, h⟩ := silentBind_ok h
  obtain rfl := SilentM.ok.inj h
  exact ⟨⟨type', ⟨hnone, hresF, hpshF, hnd, hlb, hfvF,
    hO.annot env 0 cv.type type' hSC hann, hlp2, hcr, stype, u,
    hO.infer env 0 type' stype hSC hinf, hO.sort env 0 stype u hSC hsort⟩, rfl⟩,
    hO.annotClosed env cv.type type' hSC hann hfvF⟩

private theorem checkStructDomsAt_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env)
    {off : Nat} {fvs doms : List (Expr md)} :
    ∀ {n : Nat},
      checkStructDomsAt ops env off fvs doms n = .ok () →
      StructDomsJ J env off fvs doms n
  | 0, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h => by
    unfold checkStructDomsAt at h
    obtain ⟨a, ha, h⟩ := silentBind_ok h
    have ha' := silentUnwrapOr_ok ha
    obtain ⟨b, hb, h⟩ := silentBind_ok h
    have hb' := silentUnwrapOr_ok hb
    obtain ⟨ok, hde, h⟩ := silentBind_ok h
    cases ok with
    | false => exact nomatch h
    | true =>
      simp only [↓reduceIte, pure_bind] at h
      have hrest := checkStructDomsAt_fast hO hSC h
      intro i hi
      by_cases hij : i < j
      · exact hrest i hij
      · have heq : i = j := by omega
        subst heq
        exact ⟨a, b, ha', hb', hO.defeq env (off + i) a.fvarTypeD b hSC hde⟩

private theorem level_isZero_eval {u : Level} (h : Level.isZero u = true) :
    ∀ φ : LevelParam → Nat, Level.eval φ u = 0 := by
  intro φ
  unfold Level.isZero at h
  have hs : u.simplify = .zero := of_decide_eq_true h
  rw [← Level.eval_simplify, hs]
  rfl

private theorem checkStructFieldSortsI_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env)
    {isProp large : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} :
    ∀ {n : Nat} {sorts : List Level},
      checkStructFieldSortsI ops env isProp large s nP fvs idxArgs n = .ok sorts →
      FieldSortsJ J env isProp large s nP fvs idxArgs n sorts
  | 0, sorts, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, sorts, h => by
    unfold checkStructFieldSortsI at h
    obtain ⟨fv, hfv, h⟩ := silentBind_ok h
    have hfv' := silentUnwrapOr_ok hfv
    obtain ⟨ty, hty, h⟩ := silentBind_ok h
    obtain ⟨u, hu, h⟩ := silentBind_ok h
    have hstep :
        (isProp = false → ∀ φ, Level.eval φ u ≤ Level.eval φ s) ∧
        (isProp = true → large = true → (∀ φ, Level.eval φ u = 0) ∨ idxArgs.contains fv = true) ∧
        (checkStructFieldSortsI ops env isProp large s nP fvs idxArgs j >>=
          fun rest => pure (rest ++ [u])) = .ok sorts := by
      cases isProp with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, bind_assoc] at h
        obtain ⟨ok, hleq, h⟩ := silentBind_ok h
        cases ok with
        | false => exact nomatch h
        | true =>
          simp only [↓reduceIte, pure_bind] at h
          exact ⟨fun _ => hO.leq u s hleq, (fun hf => nomatch hf), h⟩
      | true =>
        cases large with
        | false =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
          exact ⟨(fun hf => nomatch hf), (fun _ hf => nomatch hf), h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at h
          by_cases hz : (Level.isZero u || idxArgs.contains fv) = true
          · simp only [if_pos hz, pure_bind] at h
            refine ⟨(fun hf => nomatch hf), fun _ _ => ?_, h⟩
            rcases Bool.or_eq_true _ _ |>.mp hz with h0 | hc
            · exact Or.inl (level_isZero_eval h0)
            · exact Or.inr hc
          · rw [if_neg hz] at h; exact nomatch h
    obtain ⟨hleq, hprop, h⟩ := hstep
    obtain ⟨rest, hrest, h⟩ := silentBind_ok h
    obtain rfl := SilentM.ok.inj h
    obtain ⟨hlen, hall⟩ := checkStructFieldSortsI_fast hO hSC hrest
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    by_cases hij : i < j
    · obtain ⟨fv', ty', u', h1, h2, h3, h4, h5, h6⟩ := hall i hij
      have hget : (rest ++ [u])[i]? = some u' := by
        rw [List.getElem?_append_left (by omega)]; exact h2
      exact ⟨fv', ty', u', h1, hget, h3, h4, h5, h6⟩
    · have heq : i = j := by omega
      subst heq
      have hget : (rest ++ [u])[i]? = some u := by
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
      exact ⟨fv, ty, u, hfv', hget,
        hO.infer env (nP + i) fv.fvarTypeD ty hSC hty,
        hO.sort env (nP + i) ty u hSC hu, hleq, hprop⟩

private theorem checkDefEqList_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env) {depth : Nat} :
    ∀ {as bs : List (Expr md)},
      checkDefEqList ops env depth as bs = .ok () →
      DefEqListJ J env depth as bs
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, b :: bs, h => by
    unfold checkDefEqList at h
    obtain ⟨ok, hde, h⟩ := silentBind_ok h
    cases ok with
    | false => exact nomatch h
    | true =>
      simp only [↓reduceIte, pure_bind] at h
      exact ⟨hO.defeq env depth a b hSC hde, checkDefEqList_fast hO hSC h⟩

private theorem checkTypedList_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env) {depth : Nat} :
    ∀ {as ts : List (Expr md)},
      checkTypedList ops env depth as ts = .ok () →
      TypedListJ J env depth as ts
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, t :: ts, h => by
    unfold checkTypedList at h
    obtain ⟨ty, hinf, h⟩ := silentBind_ok h
    obtain ⟨ok, hde, h⟩ := silentBind_ok h
    cases ok with
    | false => exact nomatch h
    | true =>
      simp only [↓reduceIte, pure_bind] at h
      exact ⟨⟨ty, hO.infer env depth a ty hSC hinf, hO.defeq env depth ty t hSC hde⟩,
        checkTypedList_fast hO hSC h⟩

/-! ## Native inductive route (`checkNative` → `DeclNativeRunJ`) -/

private theorem checkSumInd_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env envI : Env md} (hSC : StoreClosed env)
    {p p' : InductiveShape md} {cvTa : ConstantVal md}
    {capsOf : InductiveShape md → IndCaps md}
    (h : checkSumInd ops env p capsOf = .ok (envI, cvTa, p')) :
    SumIndRunJ J env p capsOf envI cvTa p' ∧ StoreClosed envI ∧
      envI = ⟨.indInfo cvTa (capsOf p') :: env.consts⟩ ∧ cvTa.name = p.cvT.name := by
  unfold checkSumInd at h
  obtain ⟨cvTa₀, hccv₀, h⟩ := silentBind_ok h
  obtain ⟨hcv₀, hfv₀⟩ := checkConstantVal_fast hO hSC hccv₀
  obtain ⟨⟨cvTa', s⟩, htele, h⟩ := silentBind_ok h
  have hteleJ : (cvTa' = cvTa₀ ∨ ∃ ty, ConstantValCheckJ J env { p.cvT with type := ty } cvTa') ∧
      cvTa'.type.hasFvar = false := by
    unfold checkSumTele at htele
    cases hst : cvTa₀.type.stripPis (p.nP + p.nIdx) with
    | none =>
      simp only [hst] at htele
      obtain ⟨⟨bs, s'⟩, -, htele⟩ := silentBind_ok htele
      obtain ⟨cvTa₁, hccv₁, htele⟩ := silentBind_ok htele
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj htele)
      obtain ⟨hcv₁, hfv₁⟩ := checkConstantVal_fast hO hSC hccv₁
      exact ⟨Or.inr ⟨_, hcv₁⟩, hfv₁⟩
    | some pair =>
      obtain ⟨bs, body⟩ := pair
      cases body with
      | sort s' =>
        simp only [hst] at htele
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj htele)
        exact ⟨Or.inl rfl, hfv₀⟩
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp only [hst] at htele
        obtain ⟨⟨bs', s'⟩, -, htele⟩ := silentBind_ok htele
        obtain ⟨cvTa₁, hccv₁, htele⟩ := silentBind_ok htele
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj htele)
        obtain ⟨hcv₁, hfv₁⟩ := checkConstantVal_fast hO hSC hccv₁
        exact ⟨Or.inr ⟨_, hcv₁⟩, hfv₁⟩
  obtain ⟨⟨bs, tbody⟩, hq, h⟩ := silentBind_ok h
  dsimp only at h
  have hq' := silentUnwrapOr_ok hq
  by_cases hc : (tbody == Expr.sort s) = true
  case neg => rw [if_neg hc] at h; exact nomatch h
  simp only [if_pos hc, pure_bind] at h
  have htup := SilentM.ok.inj h
  have henvI : (⟨.indInfo cvTa' (capsOf (p.withSort s)) :: env.consts⟩ : Env md) = envI :=
    congrArg Prod.fst htup
  have hcvEq : cvTa' = cvTa := congrArg (fun x => x.2.1) htup
  have hpEq : p.withSort s = p' := congrArg (fun x => x.2.2) htup
  subst henvI; subst hcvEq; subst hpEq
  have hstrip : cvTa'.type.stripPis (p.nP + p.nIdx) = some (bs, .sort s) := by
    rw [hq', beq_iff_eq.mp hc]
  have hcvName : cvTa'.name = p.cvT.name := by
    rcases hteleJ.1 with rfl | ⟨_, hcv₁⟩
    · exact hcv₀.name_eq
    · exact hcv₁.name_eq
  exact ⟨⟨cvTa₀, s, bs, cvTa', hcv₀, hteleJ.1, hstrip, Or.inl rfl, rfl, rfl⟩,
    storeClosed_cons_ind hSC hteleJ.2, rfl, hcvName⟩

private theorem checkSumCtor_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env₀ env : Env md} (hSC : StoreClosed env)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : checkSumCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa = .ok (cvCa, sorts)) :
    SumCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts ∧
    cvCa.type.hasFvar = false := by
  unfold checkSumCtor at h
  obtain ⟨cvCa₀, hccv₀, h⟩ := silentBind_ok h
  obtain ⟨hcv₀, hfv₀⟩ := checkConstantVal_fast hO hSC hccv₀
  obtain ⟨cvCa', hnorm, h⟩ := silentBind_ok h
  have hnormJ : (cvCa' = cvCa₀ ∨ ∃ ty', ConstantValCheckJ J env { cvC with type := ty' } cvCa') ∧
      cvCa'.type.hasFvar = false := by
    unfold normCtorVal at hnorm
    obtain ⟨⟨cbs, _⟩, -, hnorm⟩ := silentBind_ok hnorm
    obtain ⟨⟨fvsP, crest⟩, -, hnorm⟩ := silentBind_ok hnorm
    dsimp only at hnorm
    obtain ⟨⟨fbs, resid⟩, -, hnorm⟩ := silentBind_ok hnorm
    dsimp only at hnorm
    by_cases heq : (closeTelescope
        (List.zipWith (fun (x : Expr md) (b : Expr md × BinderMeta) => (x.fvarTypeD, b.2)) fvsP cbs ++ fbs)
        0 resid == cvCa₀.type) = true
    · rw [if_pos heq] at hnorm
      obtain rfl := SilentM.ok.inj hnorm
      exact ⟨Or.inl rfl, hfv₀⟩
    · rw [if_neg heq] at hnorm
      obtain ⟨hcv₁, hfv₁⟩ := checkConstantVal_fast hO hSC hnorm
      exact ⟨Or.inr ⟨_, hcv₁⟩, hfv₁⟩
  obtain ⟨⟨cbs, cbody⟩, hst, h⟩ := silentBind_ok h
  dsimp only at h
  have hst' := silentUnwrapOr_ok hst
  by_cases hres : structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [if_neg hres] at h; exact nomatch h
  simp only [if_pos hres, pure_bind] at h
  simp only [structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
  obtain ⟨⟨hfn, hlen⟩, htake⟩ := hres
  obtain ⟨es, hes, hesLen⟩ := residual_shape hfn htake hlen
  obtain ⟨⟨fvsP, crest⟩, hcq, h⟩ := silentBind_ok h
  have hcq' := silentUnwrapOr_ok hcq
  obtain ⟨⟨tfvs, trest⟩, htq, h⟩ := silentBind_ok h
  have htq' := silentUnwrapOr_ok htq
  obtain ⟨u, hdoms, h⟩ := silentBind_ok h
  cases u
  obtain ⟨⟨xFvs, xrest⟩, hxq, h⟩ := silentBind_ok h
  dsimp only at h
  have hxq' := silentUnwrapOr_ok hxq
  by_cases g2 : (xrest.getAppFn == Expr.const T (lps.map .param) &&
      xrest.getAppArgs.take nP == fvsP && xrest.getAppArgs.length == nP + nIdx) = true
  case neg => rw [if_neg g2] at h; exact nomatch h
  simp only [if_pos g2, pure_bind] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at g2
  obtain ⟨⟨hxfn, hxtake⟩, hxlen⟩ := g2
  have hxShape : xrest = Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ xrest.getAppArgs.drop nP) := by
    rw [← hxtake, List.take_append_drop, ← hxfn, Expr.mkAppN_getApp]
  have hxLenDrop : (xrest.getAppArgs.drop nP).length = nIdx := by
    rw [List.length_drop, hxlen]; omega
  by_cases g3 : (xFvs.all fun x => x.fvarTypeD.constsResolve env₀) = true
  case neg => rw [if_neg g3] at h; exact nomatch h
  simp only [if_pos g3, pure_bind] at h
  by_cases g4 : ((xrest.getAppArgs.drop nP).all fun e => e.constsResolve env₀) = true
  case neg => rw [if_neg g4] at h; exact nomatch h
  simp only [if_pos g4, pure_bind] at h
  obtain ⟨sorts', hsorts, h⟩ := silentBind_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
  refine ⟨⟨⟨cvCa₀, hcv₀, hnormJ.1⟩,
    ⟨cbs, es, by rw [← hes]; exact hst', hesLen⟩,
    fvsP, crest, tfvs, trest, xFvs, xrest.getAppArgs.drop nP,
    hcq', htq', Or.inl (checkStructDomsAt_fast hO hSC hdoms),
    by rw [← hxShape]; exact hxq', hxLenDrop,
    fun x hx => List.all_eq_true.mp g3 x hx,
    fun e he => List.all_eq_true.mp g4 e he,
    checkStructFieldSortsI_fast hO hSC hsorts⟩, hnormJ.2⟩

private theorem checkSumCtors_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env₀ env : Env md} (hSC : StoreClosed env)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      checkSumCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs = .ok (ctorsA, sortss) →
      SumCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss ∧
      ∀ c ∈ ctorsA, c.1.type.hasFvar = false
  | [], ctorsA, sortss, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨⟨rfl, rfl, fun _ _ _ hc => nomatch hc⟩, fun _ hm => nomatch hm⟩
  | c :: cs, ctorsA, sortss, h => by
    unfold checkSumCtors at h
    obtain ⟨⟨cvCa, sorts⟩, hc1, h⟩ := silentBind_ok h
    obtain ⟨⟨rest, srest⟩, hrest, h⟩ := silentBind_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    obtain ⟨h1J, hfv1⟩ := checkSumCtor_fast hO hSC hc1
    obtain ⟨⟨hlenR, hlenSR, hallR⟩, hfvR⟩ := checkSumCtors_fast hO hSC hrest
    refine ⟨⟨by simp [hlenR], by simp [hlenSR], fun j cj cA hcj hcA => ?_⟩, fun x hx => ?_⟩
    · cases j with
      | zero =>
        obtain rfl := Option.some.inj hcj
        obtain rfl := Option.some.inj hcA
        exact ⟨rfl, sorts, rfl, h1J⟩
      | succ j =>
        exact hallR j cj cA hcj hcA
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hfv1
      · exact hfvR x hx

private theorem checkNativeRec_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env)
    {p : NativeParts md} {cvTa cvRa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} {rhss : List (Expr md)}
    (h : checkNativeRec ops env p cvTa ctorsA = .ok (cvRa, rhss)) :
    NativeRecRunJ J env p cvTa ctorsA cvRa rhss := by
  unfold checkNativeRec at h
  by_cases hlp : nativeRecLpsOk p.toInductiveShape = true
  case neg => rw [if_neg hlp] at h; exact nomatch h
  simp only [if_pos hlp, pure_bind] at h
  by_cases hpin : p.recPinned = true
  case neg => rw [if_neg hpin] at h; exact nomatch h
  simp only [if_pos hpin, pure_bind] at h
  obtain ⟨cvRi, hccv, h⟩ := silentBind_ok h
  obtain ⟨hcvRi, -⟩ := checkConstantVal_fast hO hSC hccv
  obtain ⟨recTy, hrt, h⟩ := silentBind_ok h
  have hrt' := silentUnwrapOr_ok hrt
  by_cases hsc : (recTy.allLevelParamsDefined p.cvR.levelParams && recTy.constsResolve env &&
      recTy.looseBVarsBounded 0 && !recTy.hasFvar) = true
  case neg => rw [if_neg hsc] at h; exact nomatch h
  simp only [if_pos hsc, pure_bind] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hsc
  obtain ⟨⟨⟨hlpR, hcrR⟩, hlbR⟩, hfvR⟩ := hsc
  obtain ⟨sty, -, h⟩ := silentBind_ok h
  obtain ⟨_u, -, h⟩ := silentBind_ok h
  obtain ⟨ok, hde, h⟩ := silentBind_ok h
  cases ok with
  | false => exact nomatch h
  | true =>
    simp only [↓reduceIte, pure_bind] at h
    obtain ⟨rhss', hrules, h⟩ := silentBind_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    rw [← toSilent_checkNativeRules] at hrules
    exact ⟨hlp, hpin, cvRi, recTy, hcvRi, hrt', hlpR, hcrR, hlbR, hfvR,
      hO.defeq env 0 cvRi.type recTy hSC hde, toSilent_eq_ok hrules, rfl⟩

private theorem checkNativeTail_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env env₂ : Env md} {p₀ : NativeParts md} {isRec : Bool}
    {q : NativePass md (Env md)}
    (hSC : StoreClosed env)
    (hnd : (p₀.ctors.map (·.1.name)).Nodup)
    (hP : checkNativePass ops env p₀ isRec = .ok (q, true))
    (hT : checkNativeTail ops env q = .ok env₂) :
    DeclNativeRunJ J env p₀ env₂ := by
  unfold checkNativePass at hP
  obtain ⟨⟨env₁, cvTa, p₁⟩, hInd, hP⟩ := silentBind_ok hP
  dsimp only at hP
  obtain ⟨⟨ctorsA, sortss⟩, hCtors, hP⟩ := silentBind_ok hP
  obtain ⟨kinds, hK, hP⟩ := silentBind_ok hP
  dsimp only at hP
  obtain ⟨hqEq, hb⟩ := Prod.mk.inj (SilentM.ok.inj hP)
  subst hqEq
  obtain ⟨hIndJ, hSC₁, henv₁, hcvName⟩ := checkSumInd_fast hO hSC hInd
  obtain ⟨hCtorsJ, hfvCtors⟩ := checkSumCtors_fast hO hSC₁ hCtors
  rw [← toSilent_classifyFixKinds] at hK
  have hK' := toSilent_eq_ok hK
  have hcaps : nativeCaps ((p₀.complete p₁).withKinds kinds) = nativeCapsAt p₁ isRec :=
    beq_iff_eq.mp hb
  unfold checkNativeTail at hT
  dsimp only at hT
  by_cases hg : (((p₀.complete p₁).withKinds kinds).large &&
      !(((p₀.complete p₁).withKinds kinds).resSort.isNeverZero) &&
      decide (2 ≤ ((p₀.complete p₁).withKinds kinds).ctors.length)) = true
  · rw [if_pos hg] at hT; exact nomatch hT
  simp only [if_neg hg, pure_bind] at hT
  have helim : ((p₀.complete p₁).withKinds kinds).large = true →
      (∀ φ : LevelParam → Nat, Level.eval φ ((p₀.complete p₁).withKinds kinds).resSort ≠ 0) ∨
      ((p₀.complete p₁).withKinds kinds).ctors.length < 2 := by
    intro hl
    cases hz : ((p₀.complete p₁).withKinds kinds).resSort.isNeverZero with
    | true => exact Or.inl fun φ => Level.isNeverZero_sound φ _ hz
    | false =>
      exact Or.inr (Nat.lt_of_not_ge fun hge' => hg (by rw [hl, hz, decide_eq_true hge']; rfl))
  obtain ⟨⟨tfvs, trest⟩, htq, hT⟩ := silentBind_ok hT
  have htq' := silentUnwrapOr_ok htq
  obtain ⟨isorts, hsorts, hT⟩ := silentBind_ok hT
  by_cases hfok : nativeFieldsOk env ((p₀.complete p₁).withKinds kinds).cvT.name
      ((p₀.complete p₁).withKinds kinds).cvT.levelParams
      ((p₀.complete p₁).withKinds kinds).nP
      ((p₀.complete p₁).withKinds kinds).nIdx ctorsA
      ((p₀.complete p₁).withKinds kinds).kinds = true
  case neg => rw [if_neg hfok] at hT; exact nomatch hT
  simp only [if_pos hfok, pure_bind] at hT
  by_cases hrok : nativeRulesOk ((p₀.complete p₁).withKinds kinds).cvR.name
      (((p₀.complete p₁).withKinds kinds).cvR.levelParams.map .param) .never
      ((p₀.complete p₁).withKinds kinds).nP
      ((p₀.complete p₁).withKinds kinds).ctors.length ctorsA
      ((p₀.complete p₁).withKinds kinds).kinds
      ((p₀.complete p₁).withKinds kinds).rhss
      ((p₀.complete p₁).withKinds kinds).cvR.type = true
  case neg => rw [if_neg hrok] at hT; exact nomatch hT
  simp only [if_pos hrok, pure_bind] at hT
  obtain ⟨⟨cvRa, rhss⟩, hRec, hT⟩ := silentBind_ok hT
  by_cases hpl : ctorsA.all (fun c => Expr.recRulePlain cvRa.type
      ((p₀.complete p₁).withKinds kinds).majorIdx
      ((p₀.complete p₁).withKinds kinds).rulePrefix
      ((p₀.complete p₁).withKinds kinds).nP c.1.levelParams) = true
  case neg => rw [if_neg hpl] at hT; exact nomatch hT
  simp only [if_pos hpl, pure_bind] at hT
  rw [← toSilent_checkNativeTable] at hT
  have hTbl := toSilent_eq_ok hT
  have hSC₂ : StoreClosed (consSumCtors ((p₀.complete p₁).withKinds kinds).nP ctorsA env₁) :=
    storeClosed_consSumCtors hSC₁ hfvCtors
  have hRecJ := checkNativeRec_fast hO hSC₂ hRec
  have hFR : FormerReadJ env₁ ((p₀.complete p₁).withKinds kinds) cvTa ctorsA := by
    obtain ⟨-, s, -, -, -, -, -, -, hp₁, -⟩ := hIndJ
    refine Or.inl ⟨nativeCapsAt p₁ isRec, ?_⟩
    rw [henv₁]
    have hnm : ((p₀.complete p₁).withKinds kinds).cvT.name = cvTa.name := by
      rw [hp₁]; exact hcvName.symm
    rw [hnm]
    exact Env.find?_cons_self _ _
  exact ⟨hnd, isRec, env₁, cvTa, p₁, (p₀.complete p₁).withKinds kinds, ctorsA, sortss, kinds,
    cvRa, rhss, tfvs, trest, isorts, hIndJ, rfl, hCtorsJ, hK', hcaps, helim, htq',
    checkStructFieldSortsI_fast hO hSC₁ hsorts, hfok, ⟨cvRa, rhss, hRecJ, Or.inl ⟨rfl, rfl⟩⟩,
    hTbl, hFR⟩

/-- Soundness of `checkNative` under any `FastOpsPack`: yields `DeclNativeRunJ J`. -/
theorem checkNative_fast_rulesJ {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env env₂ : Env md} (hSC : StoreClosed env)
    {p₀ : NativeParts md} (h : checkNative ops env p₀ = .ok env₂) :
    DeclNativeRunJ J env p₀ env₂ := by
  unfold checkNative at h
  by_cases hnd : (p₀.ctors.map (·.1.name)).Nodup
  case neg => rw [if_neg hnd] at h; exact nomatch h
  simp only [if_pos hnd, pure_bind] at h
  obtain ⟨⟨q, settled⟩, hP, h⟩ := silentBind_ok h
  cases settled with
  | true => exact checkNativeTail_fast hO hSC hnd hP h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨q', settled'⟩, hP₂, h⟩ := silentBind_ok h
    cases settled' with
    | false => exact nomatch h
    | true =>
      simp only [↓reduceIte, pure_bind] at h
      exact checkNativeTail_fast hO hSC hnd hP₂ h

/-! ## Generic modeled inductive route (`checkModeledFast` → `DeclIndRunJ`) -/

private theorem checkMemberVal_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env : Env md} (hSC : StoreClosed env)
    {blockNames : List (Key md)} {cv cvA : ConstantVal md}
    (h : checkMemberVal ops blockNames env cv = .ok cvA) :
    MemberValRunJ J env blockNames cv cvA ∧ cvA.type.hasFvar = false := by
  unfold checkMemberVal at h
  dsimp only at h
  obtain ⟨cvA', hccv, h⟩ := silentBind_ok h
  obtain ⟨⟨type', hcvRun, rfl⟩, hfv⟩ := checkConstantVal_fast hO hSC hccv
  by_cases hms : cv.name.isModelSuffix = true
  · rw [if_pos hms] at h; exact nomatch h
  simp only [if_neg hms, pure_bind] at h
  have hmsF : cv.name.isModelSuffix = false := by
    cases hm : cv.name.isModelSuffix with
    | false => rfl
    | true => exact absurd hm hms
  cases hfm : env.find? (auxKey cv.name .model) with
  | none => simp only [hfm] at h; exact nomatch h
  | some ci =>
    cases ci with
    | defnInfo cvm mval hint =>
      simp only [hfm] at h
      by_cases hlp : cvm.levelParams = cv.levelParams
      case neg => rw [if_neg hlp] at h; exact nomatch h
      simp only [if_pos hlp, pure_bind] at h
      by_cases hty : (type'.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)
          == cvm.type) = true
      case neg => rw [if_neg hty] at h; exact nomatch h
      simp only [if_pos hty, pure_bind] at h
      obtain rfl := SilentM.ok.inj h
      exact ⟨⟨type', hcvRun, rfl, hmsF, cvm, mval, hint, hfm, hlp, hty⟩, hfv⟩
    | axiomInfo _ | thmInfo _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [hfm] at h; exact nomatch h

private theorem indMembers_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {blockNames : List (Key md)} {caps : IndCaps md} :
    ∀ {nonrecs : List (ConstantInfo md)} {env env₂ : Env md},
      StoreClosed env →
      nonrecs.foldlM (checkIndMember ops blockNames caps) env = .ok env₂ →
      IndMembersRunJ J blockNames caps env nonrecs env₂ ∧ StoreClosed env₂
  | [], env, env₂, hSC, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, hSC⟩
  | ci :: rest, env, env₂, hSC, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨env1, h1, hrest⟩ := silentBind_ok h
    unfold checkIndMember at h1
    obtain ⟨cvA, hmv, h1⟩ := silentBind_ok h1
    obtain ⟨hmvJ, hfv⟩ := checkMemberVal_fast hO hSC hmv
    cases ci with
    | indInfo cv _ =>
      obtain rfl := SilentM.ok.inj h1
      obtain ⟨hrestJ, hSC₂⟩ := indMembers_fast hO (storeClosed_cons_ind hSC hfv) hrest
      exact ⟨⟨cvA, hmvJ, hrestJ⟩, hSC₂⟩
    | ctorInfo cv nP nF =>
      obtain rfl := SilentM.ok.inj h1
      obtain ⟨hrestJ, hSC₂⟩ := indMembers_fast hO (storeClosed_cons_ctor hSC hfv) hrest
      exact ⟨⟨cvA, hmvJ, hrestJ⟩, hSC₂⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact nomatch h1

private theorem provisionRecs_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {blockNames : List (Key md)} :
    ∀ {recs : List (ConstantInfo md)} {envAcc envSelf : Env md}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      StoreClosed envAcc →
      provisionRecs ops blockNames envAcc recs = .ok (envSelf, checked) →
      ProvisionRecsRunJ J blockNames envAcc recs envSelf checked ∧ StoreClosed envSelf
  | [], envAcc, envSelf, checked, hSC, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨⟨rfl, rfl⟩, hSC⟩
  | ci :: rest, envAcc, envSelf, checked, hSC, h => by
    unfold provisionRecs at h
    cases ci with
    | recInfo cv mI rP rules =>
      obtain ⟨cvA, hmv, h⟩ := silentBind_ok h
      obtain ⟨hmvJ, hfv⟩ := checkMemberVal_fast hO hSC hmv
      obtain ⟨⟨envSelf', others⟩, hrest, h⟩ := silentBind_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      obtain ⟨hrestJ, hSCs⟩ := provisionRecs_fast hO (storeClosed_cons_rec_nil hSC hfv) hrest
      exact ⟨⟨cvA, mI, rP, rules, others, rfl, hmvJ, hrestJ, rfl⟩, hSCs⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
      exact nomatch h

private theorem checkIotaSidesTy_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {envSelf : Env md} (hSC : StoreClosed envSelf)
    {depth : Nat} {alphaS lhsS rhsS : Expr md} {ℓA : Level} {cvName : Key md}
    (h : checkIotaSidesTy .verified ops envSelf depth alphaS lhsS rhsS ℓA cvName = .ok ()) :
    (∃ tl, J.infer envSelf depth lhsS tl ∧ J.defeq envSelf depth tl alphaS) ∧
    (∃ tr, J.infer envSelf depth rhsS tr ∧ J.defeq envSelf depth tr alphaS) := by
  unfold checkIotaSidesTy at h
  obtain ⟨tl, htl, h⟩ := silentBind_ok h
  obtain ⟨okl, hdel, h⟩ := silentBind_ok h
  cases okl with
  | false => exact nomatch h
  | true =>
    simp only [↓reduceIte, pure_bind] at h
    obtain ⟨tr, htr, h⟩ := silentBind_ok h
    obtain ⟨okr, hder, h⟩ := silentBind_ok h
    cases okr with
    | false => exact nomatch h
    | true =>
      exact ⟨⟨tl, hO.infer envSelf depth lhsS tl hSC htl, hO.defeq envSelf depth tl alphaS hSC hdel⟩,
        ⟨tr, hO.infer envSelf depth rhsS tr hSC htr, hO.defeq envSelf depth tr alphaS hSC hder⟩⟩

private theorem checkIotaThm_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env' envSelf : Env md} (hSC : StoreClosed envSelf)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    (h : checkIotaThm .verified ops env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA = .ok ()) :
    IotaThmRunJ J env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  unfold checkIotaThm at h
  obtain ⟨cvt, hcvt, h⟩ := silentBind_ok h
  have hcvt' := silentUnwrapOr_ok hcvt
  by_cases hlps : cvt.levelParams = lps
  case neg => rw [if_neg hlps] at h; exact nomatch h
  simp only [if_pos hlps, pure_bind] at h
  obtain ⟨⟨fvs, tbody⟩, hop, h⟩ := silentBind_ok h
  have hop' := silentUnwrapOr_ok hop
  dsimp only at h
  by_cases heqH : isEqHead tbody.getAppFn = true
  case neg => rw [if_neg heqH] at h; exact nomatch h
  simp only [if_pos heqH, pure_bind] at h
  by_cases hlen3 : tbody.getAppArgs.length = 3
  case neg => rw [if_neg hlen3] at h; exact nomatch h
  simp only [if_pos hlen3, pure_bind] at h
  by_cases hfn : ((tbody.getAppArgs.getD 1 (.bvar 0)).getAppFn == Expr.const (f cvName) (lps.map .param)) = true
  case neg => rw [if_neg hfn] at h; exact nomatch h
  simp only [if_pos hfn, pure_bind] at h
  by_cases hlar : (tbody.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length = mI + 1
  case neg => rw [if_neg hlar] at h; exact nomatch h
  simp only [if_pos hlar, pure_bind] at h
  by_cases hpre : ((tbody.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == fvs.take rP) = true
  case neg => rw [if_neg hpre] at h; exact nomatch h
  simp only [if_pos hpre, pure_bind] at h
  by_cases hmaj : ((tbody.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
      Expr.mkAppN (.const (f r.ctor) (cvj.levelParams.map .param)) (fvs.take cnP ++ fvs.drop rP)) = true
  case neg => rw [if_neg hmaj] at h; exact nomatch h
  simp only [if_pos hmaj, pure_bind] at h
  by_cases hct : Expr.ctorTeleOk cvj.type (cnP + cnF) = true
  case neg => rw [if_neg hct] at h; exact nomatch h
  simp only [if_pos hct, pure_bind] at h
  obtain ⟨⟨cdoms, cres⟩, hcins, h⟩ := silentBind_ok h
  have hcins' := silentUnwrapOr_ok hcins
  by_cases hclen : cres.getAppArgs.length = cnP + (mI - rP)
  case neg => rw [if_neg hclen] at h; exact nomatch h
  simp only [if_pos hclen, pure_bind] at h
  obtain ⟨u1, hd1, h⟩ := silentBind_ok h; cases u1
  obtain ⟨u2, hd2, h⟩ := silentBind_ok h; cases u2
  obtain ⟨⟨rdoms, lrest⟩, hrins, h⟩ := silentBind_ok h
  have hrins' := silentUnwrapOr_ok hrins
  obtain ⟨u3, hd3, h⟩ := silentBind_ok h; cases u3
  obtain ⟨⟨fvsP, crest2⟩, hfvsP, h⟩ := silentBind_ok h
  have hfvsP' := silentUnwrapOr_ok hfvsP
  obtain ⟨⟨cdomsP, crestP⟩, hcP, h⟩ := silentBind_ok h
  have hcP' := silentUnwrapOr_ok hcP
  obtain ⟨u4, hd4, h⟩ := silentBind_ok h; cases u4
  obtain ⟨⟨xFvsP, ldoms⟩, hxP, h⟩ := silentBind_ok h
  have hxP' := silentUnwrapOr_ok hxP
  obtain ⟨⟨ldomsL, lrest2⟩, hlL, h⟩ := silentBind_ok h
  have hlL' := silentUnwrapOr_ok hlL
  obtain ⟨u5, hd5, h⟩ := silentBind_ok h; cases u5
  obtain ⟨okRhs, hdeRhs, h⟩ := silentBind_ok h
  cases okRhs with
  | false => exact nomatch h
  | true =>
    simp only [↓reduceIte, pure_bind] at h
    obtain ⟨hsideL, hsideR⟩ := checkIotaSidesTy_fast hO hSC h
    exact ⟨cvt, fvs, tbody, hcvt', hlps, hop', heqH, hlen3, hfn, hlar, hpre, hmaj, hct,
      cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
      hcins', hclen, hrins', hfvsP', hcP', hxP', ldomsL, lrest2, hlL',
      checkDefEqList_fast hO hSC hd4,
      checkDefEqList_fast hO hSC hd1,
      checkDefEqList_fast hO hSC hd2,
      checkDefEqList_fast hO hSC hd3,
      checkDefEqList_fast hO hSC hd5,
      hO.defeq envSelf (rP + cnF) _ _ hSC hdeRhs,
      hsideL, hsideR⟩

private theorem checkIotaThmN_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env' envSelf : Env md} (hSC : StoreClosed envSelf)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    {fire : RecRuleFire md}
    (h : checkIotaThmN .verified ops env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA = .ok fire) :
    ∃ lvls pins, fire = .nested lvls pins ∧
      IotaThmNRunJ J env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins := by
  unfold checkIotaThmN at h
  cases hns : nestedRuleShape env' envSelf cvName lps tyA mI rP cnP j with
  | none => simp only [hns] at h; exact nomatch h
  | some pair =>
    obtain ⟨lvls, pins⟩ := pair
    simp only [hns] at h
    obtain ⟨cvt, hcvt, h⟩ := silentBind_ok h
    have hcvt' := silentUnwrapOr_ok hcvt
    by_cases hlps : cvt.levelParams = lps
    case neg => rw [if_neg hlps] at h; exact nomatch h
    simp only [if_pos hlps, pure_bind] at h
    obtain ⟨⟨fvs, tbody⟩, hop, h⟩ := silentBind_ok h
    have hop' := silentUnwrapOr_ok hop
    dsimp only at h
    by_cases heqH : isEqHead tbody.getAppFn = true
    case neg => rw [if_neg heqH] at h; exact nomatch h
    simp only [if_pos heqH, pure_bind] at h
    by_cases hlen3 : tbody.getAppArgs.length = 3
    case neg => rw [if_neg hlen3] at h; exact nomatch h
    simp only [if_pos hlen3, pure_bind] at h
    by_cases hfn : ((tbody.getAppArgs.getD 1 (.bvar 0)).getAppFn == Expr.const (f cvName) (lps.map .param)) = true
    case neg => rw [if_neg hfn] at h; exact nomatch h
    simp only [if_pos hfn, pure_bind] at h
    by_cases hlar : (tbody.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length = mI + 1
    case neg => rw [if_neg hlar] at h; exact nomatch h
    simp only [if_pos hlar, pure_bind] at h
    by_cases hpre : ((tbody.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == fvs.take rP) = true
    case neg => rw [if_neg hpre] at h; exact nomatch h
    simp only [if_pos hpre, pure_bind] at h
    by_cases hmaj : ((tbody.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
        Expr.mkAppN (.const (f r.ctor) lvls)
          (pins.map (fun p => Expr.instSpine (fvs.take rP) (rP - 1) (p.renameConsts f)) ++ fvs.drop rP)) = true
    case neg => rw [if_neg hmaj] at h; exact nomatch h
    simp only [if_pos hmaj, pure_bind] at h
    obtain ⟨⟨cbinders, cbody0⟩, hcst, h⟩ := silentBind_ok h
    dsimp only at h
    have hcst' := silentUnwrapOr_ok hcst
    cases hcfn : cbody0.getAppFn with
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _
    | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp only [hcfn, Bool.false_eq_true, ↓reduceIte] at h
      exact nomatch h
    | const _ _ =>
      simp only [hcfn, ↓reduceIte, pure_bind] at h
      have hchd : (match cbody0.getAppFn with | .const _ _ => true | _ => false) = true := by
        rw [hcfn]
      obtain ⟨⟨cdoms, cres⟩, hcins, h⟩ := silentBind_ok h
      have hcins' := silentUnwrapOr_ok hcins
      by_cases hclen : cres.getAppArgs.length = cnP + (mI - rP)
      case neg => rw [if_neg hclen] at h; exact nomatch h
      simp only [if_pos hclen, pure_bind] at h
      obtain ⟨u1, hd1, h⟩ := silentBind_ok h; cases u1
      obtain ⟨u2, hd2, h⟩ := silentBind_ok h; cases u2
      obtain ⟨⟨rdoms, lrest⟩, hrins, h⟩ := silentBind_ok h
      have hrins' := silentUnwrapOr_ok hrins
      obtain ⟨u3, hd3, h⟩ := silentBind_ok h; cases u3
      obtain ⟨⟨fvsP, crest2⟩, hfvsP, h⟩ := silentBind_ok h
      have hfvsP' := silentUnwrapOr_ok hfvsP
      dsimp only at h
      obtain ⟨uAnn, -, h⟩ := silentBind_ok h; cases uAnn
      obtain ⟨⟨cdomsP, crestP⟩, hcP, h⟩ := silentBind_ok h
      have hcP' := silentUnwrapOr_ok hcP
      obtain ⟨uTy, htyP, h⟩ := silentBind_ok h; cases uTy
      obtain ⟨⟨xFvsP, ldoms⟩, hxP, h⟩ := silentBind_ok h
      have hxP' := silentUnwrapOr_ok hxP
      by_cases hldlen : (ldoms.getAppArgs.length == cnP + (mI - rP)) = true
      case neg => rw [if_neg hldlen] at h; exact nomatch h
      simp only [if_pos hldlen, pure_bind] at h
      obtain ⟨⟨ldomsL, lrest2⟩, hlL, h⟩ := silentBind_ok h
      have hlL' := silentUnwrapOr_ok hlL
      obtain ⟨u5, hd5, h⟩ := silentBind_ok h; cases u5
      obtain ⟨okRhs, hdeRhs, h⟩ := silentBind_ok h
      cases okRhs with
      | false => exact nomatch h
      | true =>
        simp only [↓reduceIte, pure_bind] at h
        obtain ⟨uSide, hside, h⟩ := silentBind_ok h; cases uSide
        obtain rfl := SilentM.ok.inj h
        obtain ⟨hsideL, hsideR⟩ := checkIotaSidesTy_fast hO hSC hside
        exact ⟨lvls, pins, rfl, hns, cvt, fvs, tbody, hcvt', hlps, hop', heqH, hlen3,
          hfn, hlar, hpre, Expr.ErasedEq.of_eq (beq_iff_eq.mp hmaj),
          ⟨cbinders, cbody0, hcst', hchd⟩,
          cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
          hcins', hclen, hrins', hfvsP', ⟨hcP', hxP', hldlen⟩, ldomsL, lrest2, hlL',
          checkTypedList_fast hO hSC htyP,
          checkDefEqList_fast hO hSC hd1,
          checkDefEqList_fast hO hSC hd2,
          checkDefEqList_fast hO hSC hd3,
          checkDefEqList_fast hO hSC hd5,
          hO.defeq envSelf (rP + cnF) _ _ hSC hdeRhs,
          hsideL, hsideR⟩

private theorem checkIotaRule_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env' envSelf : Env md} (hSC : StoreClosed envSelf)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r r' : RecRule md}
    (h : checkIotaRule .verified ops env' envSelf f cvName lps tyA mI rP j r = .ok r') :
    IotaRuleRunJ J env' envSelf f cvName lps tyA mI rP j r r' := by
  unfold checkIotaRule at h
  cases hfc : env'.find? r.ctor with
  | none => simp only [hfc] at h; exact nomatch h
  | some ci =>
    cases ci with
    | ctorInfo cvj cnP cnF =>
      simp only [hfc] at h
      by_cases hnf : r.nfields = cnF
      case neg => rw [if_neg hnf] at h; exact nomatch h
      simp only [if_pos hnf, pure_bind] at h
      by_cases hlb : r.rhs.looseBVarsBounded 0 = true
      case neg => rw [if_neg hlb] at h; exact nomatch h
      simp only [if_pos hlb, pure_bind] at h
      by_cases hfv : r.rhs.hasFvar = true
      · rw [if_pos hfv] at h; exact nomatch h
      simp only [if_neg hfv, pure_bind] at h
      have hfvF : r.rhs.hasFvar = false := by
        cases hf : r.rhs.hasFvar with
        | false => rfl
        | true => exact absurd hf hfv
      obtain ⟨rhsA, hann, h⟩ := silentBind_ok h
      by_cases hlp : rhsA.allLevelParamsDefined lps = true
      case neg => rw [if_neg hlp] at h; exact nomatch h
      simp only [if_pos hlp, pure_bind] at h
      by_cases hcr : rhsA.constsResolve envSelf = true
      case neg => rw [if_neg hcr] at h; exact nomatch h
      simp only [if_pos hcr, pure_bind] at h
      by_cases hsl : (rhsA.stripLams (rP + cnF)).isSome = true
      case neg => rw [if_neg hsl] at h; exact nomatch h
      simp only [if_pos hsl, pure_bind] at h
      obtain ⟨rhsTy, hinf, h⟩ := silentBind_ok h
      by_cases hpl : Expr.recRulePlain tyA mI rP cnP cvj.levelParams = true
      · simp only [if_pos hpl, bind_assoc, pure_bind] at h
        obtain ⟨u, hthm, h⟩ := silentBind_ok h; cases u
        obtain rfl := SilentM.ok.inj h
        exact ⟨cvj, cnP, cnF, rhsA, hfc, hnf, hlb, hfvF,
          hO.annot envSelf 0 r.rhs rhsA hSC hann, hlp, hcr, hsl,
          ⟨rhsTy, hO.infer envSelf 0 rhsA rhsTy hSC hinf⟩, .plain, rfl,
          Or.inl ⟨hpl, rfl, checkIotaThm_fast hO hSC hthm⟩⟩
      · simp only [if_neg hpl] at h
        have hplF : Expr.recRulePlain tyA mI rP cnP cvj.levelParams = false := by
          cases hp : Expr.recRulePlain tyA mI rP cnP cvj.levelParams with
          | false => rfl
          | true => exact absurd hp hpl
        obtain ⟨fire, hfire, h⟩ := silentBind_ok h
        obtain rfl := SilentM.ok.inj h
        obtain ⟨lvls, pins, rfl, hthmN⟩ := checkIotaThmN_fast hO hSC hfire
        exact ⟨cvj, cnP, cnF, rhsA, hfc, hnf, hlb, hfvF,
          hO.annot envSelf 0 r.rhs rhsA hSC hann, hlp, hcr, hsl,
          ⟨rhsTy, hO.infer envSelf 0 rhsA rhsTy hSC hinf⟩, .nested lvls pins, rfl,
          Or.inr ⟨hplF, lvls, pins, rfl, hthmN⟩⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [hfc] at h; exact nomatch h

private theorem checkIotaRules_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env' envSelf : Env md} (hSC : StoreClosed envSelf)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP : Nat} :
    ∀ {j : Nat} {rules rules' : List (RecRule md)},
      checkIotaRules .verified ops env' envSelf f cvName lps tyA mI rP j rules = .ok rules' →
      IotaRulesRunJ J env' envSelf f cvName lps tyA mI rP j rules rules'
  | _, [], rules', h => (SilentM.ok.inj h).symm
  | j, r :: rest, rules', h => by
    unfold checkIotaRules at h
    obtain ⟨r', hr', h⟩ := silentBind_ok h
    obtain ⟨rest', hrest, h⟩ := silentBind_ok h
    obtain rfl := SilentM.ok.inj h
    exact ⟨r', rest', checkIotaRule_fast hO hSC hr', checkIotaRules_fast hO hSC hrest, rfl⟩

private theorem indRecsFold_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {blockNames : List (Key md)} {envBase envSelf : Env md}
    (hSC : StoreClosed envSelf) :
    ∀ {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))} {acc out : Env md},
      checked.foldlM (fun (acc : Env md) c => do
          let rules' ← checkIotaRules .verified ops envBase envSelf
            (fun n => if blockNames.contains n then auxKey n .model else n)
            c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 0 c.2.2.2
          pure (⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc.consts⟩ : Env md))
        acc = .ok out →
      IndRecsFoldRunJ J blockNames envBase envSelf acc checked out
  | [], acc, out, h => (SilentM.ok.inj h).symm
  | c :: rest, acc, out, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, hrest⟩ := silentBind_ok h
    obtain ⟨rules', hrules, h1⟩ := silentBind_ok h1
    obtain rfl := SilentM.ok.inj h1
    exact ⟨rules', checkIotaRules_fast hO hSC hrules, indRecsFold_fast hO hSC hrest⟩

private theorem checkIndRecs_fast {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {blockNames : List (Key md)} {envM env₂ : Env md}
    (hSC : StoreClosed envM) {recs : List (ConstantInfo md)}
    (hrecs : checkIndRecs .verified ops blockNames envM recs = .ok env₂) :
    IndRecsRunJ J blockNames envM recs env₂ := by
  unfold checkIndRecs at hrecs
  cases recs with
  | nil =>
    obtain rfl := SilentM.ok.inj hrecs
    exact Or.inl ⟨rfl, rfl⟩
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hrecs
    by_cases heq : envM.find? eqName = some eqA
    case neg =>
      simp only [if_neg heq] at hrecs
      exact nomatch hrecs
    simp only [if_pos heq, pure_bind] at hrecs
    obtain ⟨⟨envSelf, checked⟩, hprov, hfold⟩ := silentBind_ok hrecs
    obtain ⟨hprovJ, hSCs⟩ := provisionRecs_fast hO hSC hprov
    exact Or.inr ⟨List.cons_ne_nil r rs, heq, envSelf, checked, hprovJ,
      indRecsFold_fast hO hSCs hfold⟩

/-- Soundness of `checkModeledFast` under any `FastOpsPack`: yields `DeclIndRunJ J`. -/
theorem checkModeledFast_rulesJ {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {env env₂ : Env md} (hSC : StoreClosed env)
    {block : List (ConstantInfo md)}
    (h : checkModeledFast ops env block = .ok env₂) :
    DeclIndRunJ J env block env₂ := by
  unfold checkModeledFast at h
  dsimp only at h
  by_cases hsuf : recsFormSuffix block = true
  case neg => rw [if_neg hsuf] at h; exact nomatch h
  simp only [if_pos hsuf, pure_bind] at h
  have hsplit := (recsFormSuffix_iff block).mp hsuf
  obtain ⟨envM, hmem, hrecs⟩ := silentBind_ok h
  obtain ⟨hmemJ, hSCM⟩ := indMembers_fast hO hSC hmem
  exact ⟨hsplit, envM, hmemJ, checkIndRecs_fast hO hSCM hrecs⟩

end Ix.Kernel
