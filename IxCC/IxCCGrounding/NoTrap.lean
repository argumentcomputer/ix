import IxCCGrounding.Fundamental
import IxCCGrounding.ArrayLt
import IxCCGrounding.EmptyRec

/-!
# SrcEval never traps on related arguments (`IxCCGrounding.NoTrap`)

**Statement.** The eight statements of `AllP` (`IxCCGrounding.Fundamental`) with the conclusion
`≠ .trap` in place of `= .ok v → RelV …` (`NoTrapP k`), under `FundHypsK` and `TrapOrigins`: the
three places SrcEval produces a trap are closed by the model.

| origin | closed by |
| --- | --- |
| F6a `Array.getInternal` out of range | `ArrayNoTrap` (`IxCCGrounding.ArrayLt`) |
| F4 a recursor of kind `empty` | `emptyRecB`, `emptyRec_unfit` (`IxCCGrounding.EmptyRec`) |
| F4 a `casesOn` whose recursor has kind `empty` | `emptyCasesB`, `emptyCases_unfit` |

Every other `.trap` is a sub-result passed on, closed by this induction at the same or a smaller
clock; the hypotheses for the sub-call that follows an `.ok` sub-result come from the proved `AllP`
(`allPK`), so the two inductions are not mutual.

**The induction.** As `allPK`'s: strong induction on the clock, inside one clock in the order
`force`, `forceAll`, `fire`, `headValue`, `apply`, `applyAll`, `evalConst`, `eval`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Result later later_succ later_zero)

universe w

section NoTrap

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} (strict : Bool) (M : Model V env)
  (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop)

/-- `force` at clock `k` never traps on a related slot. -/
def ForceNTS (k : Nat) : Prop :=
  ∀ (s : Slot) (X : V), RelSlotS strict M p κ lpsOf S Ok s X → IxCC.Src.force p k s ≠ .trap

/-- `forceAll` at clock `k` never traps on related slots. -/
def ForceAllNTS (k : Nat) : Prop :=
  ∀ (ss : List Slot) (Xs : List V), RelSlotsS strict M p κ lpsOf S Ok ss Xs →
    IxCC.Src.forceAll p k ss ≠ .trap

/-- `fire` at clock `k` never traps on a saturated head whose arguments fit its stored type, the
last applied at a graph-regime site. -/
def FireNTS (k : Nat) : Prop :=
  ∀ (h : IxCC.Src.Head) (ls : Levels) (args : List Slot) (φ : LevelParam → Nat)
    (kk : KKey) (T : KExpr) (ρ σ : BVarIdx → V) (R : KExpr) (As : List V),
    RelSlotsS strict M p κ lpsOf S Ok args As →
    HeadAt M p κ lpsOf S Ok h ls φ kk T → Fits M.cval env φ ρ T As σ R →
    args.length = p.headArity h → LastSiteOk (M.cval kk φ) As →
    IxCC.Src.fire p k h ls args ≠ .trap

/-- `headValue` at clock `k` never traps. -/
def HeadValueNT (k : Nat) : Prop :=
  ∀ (h : IxCC.Src.Head) (ls : Levels) (φ : LevelParam → Nat) (kk : KKey) (T : KExpr),
    HeadAt M p κ lpsOf S Ok h ls φ kk T → IxCC.Src.headValue p k ls h ≠ .trap

/-- `apply` at clock `k` never traps at a graph-regime site. -/
def ApplyNTS (k : Nat) : Prop :=
  ∀ (f : Value) (s : Slot) (X Y : V) (v : Nat) (A : V) (B : V → V),
    RelVS strict M p κ lpsOf S Ok f X → RelSlotS strict M p κ lpsOf S Ok s Y →
    v ≠ 0 → X ∈ˢ piR v A B → Y ∈ˢ A → IxCC.Src.apply p k f s ≠ .trap

/-- `applyAll` at clock `k` never traps along a graph-regime chain. -/
def ApplyAllNTS (k : Nat) : Prop :=
  ∀ (f : Value) (ss : List Slot) (X : V) (Ys : List V),
    RelVS strict M p κ lpsOf S Ok f X → RelSlotsS strict M p κ lpsOf S Ok ss Ys → AppChain X Ys →
    IxCC.Src.applyAll p k f ss ≠ .trap

/-- `evalConst` at clock `k` never traps at an instance `Ok` admits. -/
def EvalConstNT (k : Nat) : Prop :=
  ∀ (ls : Levels) (c : CId) (φ : LevelParam → Nat),
    S c → Ok c ls → LvAt φ (lpsOf c) ls → IxCC.Src.evalConst p k ls c ≠ .trap

/-- `eval` at clock `k` never traps on a term that runs. -/
def EvalNTS (k : Nat) : Prop :=
  ∀ (lps : List Nat) (ls : Levels) (φ : LevelParam → Nat) (σ : Sig) (Γ : List KExpr) (t : Term)
    (e : KExpr), RunsS strict M κ Ok lps ls φ σ Γ t e →
    ∀ (ρ : IxCC.Src.Env) (ρk : BVarIdx → V),
    TermIn p S t → LvAt φ lps ls → RelEnvS strict M p κ lpsOf S Ok φ ρ σ ρk → CtxSat M φ Γ ρk →
    IxCC.Src.eval p k ls ρ t ≠ .trap

/-- **All eight no-trap statements at clock `k`.** -/
structure NoTrapPS (k : Nat) : Prop where
  force : ForceNTS strict M p κ lpsOf S Ok k
  forceAll : ForceAllNTS strict M p κ lpsOf S Ok k
  fire : FireNTS strict M p κ lpsOf S Ok k
  headValue : HeadValueNT M p κ lpsOf S Ok k
  apply : ApplyNTS strict M p κ lpsOf S Ok k
  applyAll : ApplyAllNTS strict M p κ lpsOf S Ok k
  evalConst : EvalConstNT p lpsOf S Ok k
  eval : EvalNTS strict M p κ lpsOf S Ok k

abbrev ForceNT (M : Model V env) := ForceNTS false M
abbrev ForceAllNT (M : Model V env) := ForceAllNTS false M
abbrev FireNT (M : Model V env) := FireNTS false M
abbrev ApplyNT (M : Model V env) := ApplyNTS false M
abbrev ApplyAllNT (M : Model V env) := ApplyAllNTS false M
abbrev EvalNT (M : Model V env) := EvalNTS false M
abbrev NoTrapP (M : Model V env) := NoTrapPS false M

/-- **The three trap origins, closed**: F6a never traps at the `Array` entries of `S`
(`ArrayNoTrap`), and every recursor or `case` entry of `S` whose recursor has the static kind
`empty` has the empty-eliminator shape (`emptyRecB`, `emptyCasesB`), so no arguments fit it. -/
structure TrapOrigins : Prop where
  arrays : ArrayNoTrap M p κ lpsOf S Ok
  recs : ∀ r, S r → p.table.recKindOf r = some .empty → emptyRecB p env κ r = true
  cases : ∀ c r, S c → p.table.resolveOf c = some (.case r) →
    p.table.recKindOf r = some .empty → emptyCasesB p env κ c = true

/-- A relevant dead `let`'s value (`zcopy b e = none`: the stored ζ-reduct has no copy of it)
never traps at clock `k` where SrcEval evaluates it. `Runs.letDead` asks nothing of that value. -/
def DeadLetsNT (k : Nat) : Prop :=
  ∀ (lps : List Nat) (ls : Levels) (φ : LevelParam → Nat) (σ : Sig) (Γ : List KExpr)
    (nonDep : Bool) (m : IxCC.Ixon.V3.LetMode) (r : IxCC.Src.Rel) (ty v b : Term) (e : KExpr)
    (ρ : IxCC.Src.Env) (ρk : BVarIdx → V), zcopy b e = none →
    Runs M κ Ok lps ls φ (none :: σ) Γ b e → r.irrAt ls = false →
    TermIn p S (.letE nonDep m r ty v b) → LvAt φ lps ls →
    RelEnv M p κ lpsOf S Ok φ ρ σ ρk → CtxSat M φ Γ ρk → IxCC.Src.eval p k ls ρ v ≠ .trap

/-- At a relevant `let` that runs in the closure-capture shape, the λ's domain is inhabited in
every environment satisfying the `let`'s context: `Runs.letClo` relates the value only there. -/
def CloLetsInhabited : Prop :=
  ∀ (lps : List Nat) (ls : Levels) (φ : LevelParam → Nat) (σ : Sig) (Γ : List KExpr)
    (nonDep : Bool) (m : IxCC.Ixon.V3.LetMode) (r : IxCC.Src.Rel) (ty v : Term)
    (bz : IxCC.Src.Binder) (d body : Term) (A b' : KExpr) (mb : BinderMeta) (ρk : BVarIdx → V),
    Runs M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v (.lam bz d body)) (.lam A b' mb) →
    r.irrAt ls = false → CtxSat M φ Γ ρk → ∃ XA x, Denotes M.cval env φ ρk A XA ∧ x ∈ˢ XA

variable {strict M p κ lpsOf S Ok}

/-! ## Results that never trap -/

theorem ctorResult_ne_trap (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) :
    IxCC.Src.ctorResult p c ls ps fs ≠ .trap := by
  unfold IxCC.Src.ctorResult
  split
  · simp
  · split
    · split <;> simp
    · simp

theorem boolValue_ne_trap (b : Bool) : p.boolValue b ≠ .trap := by
  unfold Program.boolValue
  split <;> simp

theorem primValue_ne_trap (op : IxCC.Src.PrimOp) (vs : List Value) :
    IxCC.Src.primValue p op vs ≠ .trap := by
  unfold IxCC.Src.primValue
  split
  · split
    · simp
    · exact boolValue_ne_trap _
    · simp
  · simp

theorem wordResult_ne_trap (r : IxCC.Src.WordResult) : p.wordResult r ≠ .trap := by
  cases r <;> simp [Program.wordResult, ofOption_ne_trap]

theorem wordValue_ne_trap (w : IxCC.Src.Width) (op : IxCC.Src.WordOp) (vs : List Value) :
    p.wordValue w op vs ≠ .trap := by
  intro h
  unfold Program.wordValue at h
  repeat' split at h
  all_goals (try simp_all [wordResult_ne_trap])
  all_goals (split at h <;> simp_all [wordResult_ne_trap])

theorem limbValue_ne_trap (op : IxCC.Src.LimbOp) (vs : List Value) :
    p.limbValue op vs ≠ .trap := by
  intro h
  unfold Program.limbValue at h
  repeat' split at h
  all_goals (try simp_all [ofOption_ne_trap])
  all_goals (split at h <;> simp_all [ofOption_ne_trap])

theorem projectField_ne_trap (s : CId) (i : Nat) (v : Value) :
    p.projectField s i v ≠ .trap := by
  unfold Program.projectField
  repeat' split
  all_goals first | exact ofOption_ne_trap _ | simp

/-- An inert value (`deadInertB`) evaluates without trap at every clock. -/
theorem eval_inert_ne_trap {k : Nat} {ls : Levels} {ρ : IxCC.Src.Env} {v : Term}
    (h : deadInertB v = true) : IxCC.Src.eval p k ls ρ v ≠ .trap := by
  cases v <;> simp [deadInertB] at h <;>
    simp [IxCC.Src.eval_sort, IxCC.Src.eval_pi, IxCC.Src.eval_natLit, IxCC.Src.eval_strLit,
      IxCC.Src.eval_lam]

/-! ## The steps -/

theorem force_stepNT {k : Nat} (ih : ∀ k' < k, NoTrapPS strict M p κ lpsOf S Ok k') :
    ForceNTS strict M p κ lpsOf S Ok k := by
  intro s X hs
  cases hs with
  | val hv => rw [IxCC.Src.force_val]; simp
  | name hlv henv hctx hruns hcs hden =>
    rw [IxCC.Src.force_name]
    cases k with
    | zero => simp
    | succ k' =>
      rw [later_succ]
      exact (ih k' (Nat.lt_succ_self k')).eval _ _ _ _ _ _ _ hruns _ _ hcs hlv henv hctx

theorem forceAll_stepNT {k : Nat} (hf : ForceNTS strict M p κ lpsOf S Ok k)
    (_hfo : ForcePS strict M p κ lpsOf S Ok k) : ForceAllNTS strict M p κ lpsOf S Ok k := by
  intro ss
  induction ss with
  | nil => intro Xs _; rw [IxCC.Src.forceAll_nil]; simp
  | cons s ss ih =>
    intro Xs hss
    cases hss with
    | cons hs hss' =>
      rw [IxCC.Src.forceAll_cons]
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨v, _, hrest⟩
      · exact hf _ _ hs h
      · rcases Result.bind_eq_trap_iff.mp hrest with h | ⟨_, _, h⟩
        · exact ih _ hss' h
        · cases h

theorem headValue_stepNT {k : Nat} (hfire : FireNTS strict M p κ lpsOf S Ok k) :
    HeadValueNT M p κ lpsOf S Ok k := by
  intro h ls φ kk T hh
  rw [IxCC.Src.headValue_eq]
  split
  · rename_i h0
    exact hfire h ls [] φ kk T (fun _ => empty) (fun _ => empty) T [] .nil hh .nil
      (by simp only [List.length_nil]; exact (beq_iff_eq.mp h0).symm) (lastSiteOk_nil _)
  · simp

/-- A1 and A2. -/
theorem apply_stepNT (H : FundHypsKS strict M p κ lpsOf S Ok) {k : Nat}
    (ih : ∀ k' < k, NoTrapPS strict M p κ lpsOf S Ok k') (hfire : FireNTS strict M p κ lpsOf S Ok k) :
    ApplyNTS strict M p κ lpsOf S Ok k := by
  intro f s X Y v A B hf hs hv hX hY
  cases f with
  | clo b d body ρ' ls' =>
    rw [IxCC.Src.apply_clo]
    split
    · cases k with
      | zero => simp
      | succ k' =>
        rw [later_succ]
        obtain ⟨φ, lps, Γ, σ, ρk, Ak, Bk, Z, hlv, henv, hctx, hruns, hcs, hZ, hXY⟩ :=
          apply_clo hf hs hv hX hY
        exact (ih k' (Nat.lt_succ_self k')).eval _ _ _ _ _ _ _ hruns _ _ hcs hlv henv hctx
    · simp
  | pap h ls' args =>
    rw [IxCC.Src.apply_pap]
    have htele : args.length < p.headArity h → ∀ (φ : LevelParam → Nat) (kk : KKey) (T : KExpr)
        (ρ σ : BVarIdx → V) (R : KExpr) (As : List V), HeadAt M p κ lpsOf S Ok h ls' φ kk T →
        Fits M.cval env φ ρ T As σ R → As.length = args.length → ∃ D Bk m, R = .forallE D Bk m := by
      intro hlt φ kk T ρ σ R As hh hfit hl
      exact fits_pi_of_lt hfit (by have := head_teleK H hh; omega)
    split
    · rename_i heq
      have hl1 : args.length + 1 = p.headArity h := by simpa using heq
      obtain ⟨φ, kk, T, As, ρ, σ, R, hh, hrel, hfit, hXe, hXY⟩ :=
        apply_pap hf hs hv hX hY (htele (by omega))
      exact hfire h ls' (args ++ [s]) φ kk T ρ σ R (As ++ [Y]) hrel hh hfit
        (by simpa using hl1) (lastSiteOk_snoc hv (by rw [← hXe]; exact hX) hY)
    · split <;> simp
  | _ =>
    rw [IxCC.Src.apply_other p k _ s (by intros; simp) (by intros; simp)]
    simp

theorem applyAll_stepNT {k : Nat} (ha : ApplyNTS strict M p κ lpsOf S Ok k)
    (hA : ApplyPS strict M p κ lpsOf S Ok k) : ApplyAllNTS strict M p κ lpsOf S Ok k := by
  intro f ss
  induction ss generalizing f with
  | nil => intro X Ys _ _ _; rw [IxCC.Src.applyAll_nil]; simp
  | cons s ss ih =>
    intro X Ys hf hss hch
    cases hss with
    | @cons _ _ X1 Xs hs hss' =>
      cases hch with
      | cons hv hX hy hch' =>
        rw [IxCC.Src.applyAll_cons]
        intro htrap
        rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨f', hf', hrest⟩
        · exact ha _ _ _ _ _ _ _ hf hs hv hX hy h
        · exact ih f' (app X X1) Xs (hA _ _ _ _ _ _ _ _ hf' hf hs hv hX hy) hss' hch' hrest

/-- E8: δ, `eqn`, and the special heads. -/
theorem evalConst_stepNT (H : FundHypsKS strict M p κ lpsOf S Ok) {k : Nat}
    (ih : ∀ k' < k, NoTrapPS strict M p κ lpsOf S Ok k') (hhv : HeadValueNT M p κ lpsOf S Ok k) :
    EvalConstNT p lpsOf S Ok k := by
  intro ls c φ hSc hOk hlv
  obtain ⟨ci, hfind, hlps⟩ := H.faith.stored c hSc
  rw [IxCC.Src.evalConst_eq]
  cases hres : p.table.resolveOf c with
  | some res =>
    cases res with
    | prim op =>
      obtain ⟨_, ci', hf', hlp', har'⟩ := H.faith.prim c op hSc hres
      exact hhv _ _ φ _ _ (.prim hf' hlp' har')
    | csimp g us thm => exact absurd hres (H.faith.noCsimp c g us thm hSc)
    | word w op thm =>
      obtain ⟨⟨ci', hf', hlp', har'⟩, -⟩ := H.words c w op thm hSc hres
      exact hhv _ _ φ _ _ (.word hSc hres hf' hlp' har')
    | array op thm =>
      obtain ⟨⟨ci', hf', hlen', har'⟩, -⟩ := H.arrays c op thm hSc hres
      rw [hfind] at hf'
      cases hf'
      exact hhv _ _ φ _ _ (.array hSc hlv hres hfind hlps hlen' har' hOk)
    | limb op thm =>
      obtain ⟨⟨ci', hf', hlp', har'⟩, -⟩ := H.limbs c op thm hSc hres
      exact hhv _ _ φ _ _ (.limb hSc hres hf' hlp' har')
    | eqn thm body =>
      obtain ⟨e, hcomp, hrunsE⟩ := H.eqn c thm body hSc hres
      cases k with
      | zero => simp
      | succ k' =>
        simp only [later_succ]
        exact (ih k' (Nat.lt_succ_self k')).eval _ _ _ _ _ _ _ (hrunsE ls φ hOk hlv) []
          (fun _ => empty)
          (termIn_of_run hSc (by simp [runTerms, hres]) (H.faith.eqnClosed c thm body hSc hres)) hlv
          .nil .nil
    | case r => exact hhv _ _ φ _ _ (.cases hSc hlv hfind hOk)
  | none =>
    cases hd : p.decl? c with
    | none => simp
    | some d =>
      cases d with
      | ctor sf lvls ind cidx np nf ty => exact hhv _ _ φ _ _ (.ctor hSc hlv hfind hOk)
      | recr sf kk lvls np nmot nmin ni ind rules ty =>
        exact hhv _ _ φ _ _ (.recr hSc hlv hfind hOk)
      | quot qk lvls ty => exact absurd hd (H.faith.noQuot c hSc qk lvls ty)
      | defn kind safety lvls ty v' =>
        cases kind with
        | defn =>
          cases safety with
          | safe =>
            obtain ⟨⟨cv, val, hint, hfv⟩, hcs⟩ := H.faith.defn c hSc hres lvls ty v' hd
            cases k with
            | zero => simp
            | succ k' =>
              simp only [later_succ]
              have hruns := H.value c ls lvls ty v' cv val hint hSc hOk hres hd hfv φ hlv
              exact (ih k' (Nat.lt_succ_self k')).eval _ _ _ _ _ _ _ hruns []
                (fun _ => empty) (termIn_of_run hSc (by simp [runTerms, hres, hd]) hcs) hlv .nil .nil
          | _ => simp
        | opaq =>
          cases safety with
          | safe => simp [H.faith.noOpaque c hSc]
          | _ => simp
        | thm => simp
      | _ => simp

/-- F2 at a recursor of class `noParams` never traps: the major's force by `force`, the rule body's
run by `eval`, both at the smaller clock, with the body's hypotheses built as in
`fire_noParamsK`. -/
theorem fire_noParamsNT (H : FundHypsKS strict M p κ lpsOf S Ok) {k' : Nat}
    (ih : AllPS strict M p κ lpsOf S Ok k') (ihT : NoTrapPS strict M p κ lpsOf S Ok k') {r : CId}
    (hcl : recClassB p env κ r = some .noParams)
    {ls : Levels} {args : List Slot} {φ : LevelParam → Nat} {T : KExpr}
    {ρ σ : BVarIdx → V} {R : KExpr} {As : List V}
    (hrun : IxCC.Src.fire p (k' + 1) (.recr r) ls args = .trap)
    (hargs : RelSlotsS strict M p κ lpsOf S Ok args As) (hh : HeadAt M p κ lpsOf S Ok (.recr r) ls φ (κ r) T)
    (hfit : Fits M.cval env φ ρ T As σ R) (hlen : args.length = p.headArity (.recr r))
    (hlast : LastSiteOk (M.cval (κ r) φ) As) : False := by
  have hN := H.natBasis
  cases hh with
  | @recr _ _ _ ci hSr hlv hfind _ =>
  rw [IxCC.Src.fire_recr, later_succ] at hrun
  obtain ⟨hkind, sf, kk', lvls, nmot, nmin, ind, rules, ty, hd, hnp⟩ := recClassB_noParams hcl
  obtain ⟨hTele, hProg, hCtors, hFields, hBodies, hSites⟩ := H.faith.recs.noParams r hSr hcl
  -- the checked shape (`RecStored`)
  obtain ⟨⟨_, _, _, np', nmot', nmin', ni', _, rules', _, cvr, krules, hdS, hfS, _, _, hlenS,
    hruleS⟩⟩ := H.faith.recs.stored r hSr _ _ _ _ _ _ _ _ _ _ hd
  rw [hd] at hdS
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hdS
  obtain ⟨-, -, -, rfl, rfl, rfl, rfl, -, rfl, -⟩ := hdS
  have hmI : 0 + nmot + nmin + 0 = nmot + nmin := by omega
  have hrP : 0 + nmot + nmin = nmot + nmin := by omega
  rw [hmI, hrP] at hfS
  rw [hfS] at hfind
  cases hfind
  have hfit : Fits M.cval env φ ρ cvr.type As σ R := hfit
  -- the rules' telescopes (`RecTele`)
  obtain ⟨cvr1, mI1, rP1, krules1, tbs, C, hf1, hty, htbs, hruleT⟩ := hTele
  rw [hfS] at hf1
  injection hf1 with hf1
  injection hf1 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  -- the rules' constructors (`RecCtorsRaw`)
  obtain ⟨_, _, _, np2, _, _, _, ind2, _, _, cvr2, mI2, rP2, krules2, dom, body, mb, ls0, hd2, hf2,
    hpb, hdom, hctors⟩ := hCtors
  rw [hd] at hd2
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd2
  obtain ⟨-, -, -, rfl, -, -, -, rfl, -, -⟩ := hd2
  rw [hfS] at hf2
  injection hf2 with hf2
  injection hf2 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  have hdomE : dom.getAppFn = .const (κ ind) ls0 := by rw [hdom, getAppFn_mkAppN]; rfl
  -- the rules' fields (`RecFields`)
  obtain ⟨cvr3, mI3, rP3, krules3, dom3, body3, m3, D3, ls3, hf3, hpb3, hdom3, hflds⟩ := hFields
  rw [hfS] at hf3
  injection hf3 with hf3
  injection hf3 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  rw [hpb] at hpb3
  injection hpb3 with e5 e6 e7
  subst e5 e6 e7
  rw [hdomE] at hdom3
  injection hdom3 with e8 e9
  subst e8 e9
  -- the rule bodies (`RecBodies`)
  obtain ⟨_, _, _, np4, nmot4, nmin4, _, _, rules4, _, cvr4, mI4, rP4, krules4, hd4, hf4, hbodies,
    hclosed⟩ := hBodies
  rw [hd] at hd4
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd4
  obtain ⟨-, -, -, rfl, rfl, rfl, -, -, rfl, -⟩ := hd4
  rw [hfS] at hf4
  injection hf4 with hf4
  injection hf4 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  -- the rule bodies' sites (`RecSites`)
  obtain ⟨_, _, _, _, _, _, _, _, rules5, _, cvr5, mI5, rP5, krules5, dom5, body5, m5, hd5, hf5,
    hpb5, hpwd, hrefs⟩ := hSites
  rw [hd] at hd5
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd5
  obtain ⟨-, -, -, -, -, -, -, -, rfl, -⟩ := hd5
  rw [hfS] at hf5
  injection hf5 with hf5
  injection hf5 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  rw [hpb] at hpb5
  injection hpb5 with e5 e6 e7
  subst e5 e6 e7
  -- the program side (`RecProg`)
  obtain ⟨_, _, _, np3, _, _, _, ind3, rules3, _, hd3, hctP, hnat⟩ := hProg
  rw [hd] at hd3
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd3
  obtain ⟨-, -, -, rfl, -, -, -, rfl, rfl, -⟩ := hd3
  -- SrcEval's F2: the major, forced; the rule of its constructor
  have harity : args.length = nmot + nmin + 1 := by
    rw [hlen]; simp [Program.headArity, hd, IxCC.Src.Decl.recArity]
  have hAsl : As.length = nmot + nmin + 1 := by rw [relSlots_length hargs, harity]
  simp only [hd, hkind, Option.map_some, atLevels_ordinary, IxCC.Src.recChosen] at hrun
  rcases Result.bind_eq_trap_iff.mp hrun with hsel | ⟨⟨j, fields⟩, hsel, hrest⟩
  · obtain ⟨sM, hsM⟩ : ∃ s, args[nmot + nmin]? = some s :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_, _, hrelM⟩ := relSlots_get hargs hsM
    rcases Result.bind_eq_trap_iff.mp hsel with hmaj | ⟨_, _, h⟩
    · rw [List.getD_eq_getElem?_getD, hmI, hsM, Option.getD_some] at hmaj
      exact ihT.force _ _ hrelM hmaj
    · exact ofOption_ne_trap _ h
  obtain ⟨major, hmaj, hsel'⟩ := Result.bind_eq_ok_iff.mp hsel
  obtain ⟨sM, hsM⟩ : ∃ s, args[nmot + nmin]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨Tm, hTm, hrelM⟩ := relSlots_get hargs hsM
  rw [List.getD_eq_getElem?_getD, hmI, hsM, Option.getD_some] at hmaj
  have hmajR := ih.force _ _ _ hmaj hrelM
  have hsel2 := ofOption_eq_ok.mp hsel'
  rw [← Program.selectRule_ctorForm] at hsel2
  replace hmajR := relV_ctorForm hmajR
  generalize hw : p.ctorForm major = major at hsel2 hmajR
  unfold Program.selectRule at hsel2
  -- the arguments before the major, and the major's domain
  have hxl : (As.take (nmot + nmin)).length = nmot + nmin := by simp; omega
  have hsplitA : As = As.take (nmot + nmin) ++ [Tm] := by
    have hdrop : As.drop (nmot + nmin) = [Tm] := by
      rw [List.getElem?_eq_getElem (by omega)] at hTm
      rw [List.drop_eq_getElem_cons (by omega), Option.some.inj hTm,
        List.drop_eq_nil_of_le (by omega)]
    rw [← hdrop, List.take_append_drop]
  have hfitA := hfit
  rw [hsplitA] at hfitA
  obtain ⟨σ1, R1, hfp, hfm⟩ := fits_append hfitA
  have hR1 : R1 = .forallE dom body mb := by rw [fits_piBody hfp, hxl, hpb]
  subst hR1
  obtain ⟨X, hX, hTmX⟩ : ∃ X, Denotes M.cval env φ σ1 dom X ∧ Tm ∈ˢ X := by
    cases hfm with
    | cons hA hx _ => exact ⟨_, hA, hx⟩
  -- the regime at the major premise's binder, from the graph-regime site that saturated the head
  obtain ⟨vv, AA, BB, hvv, hXm, -⟩ := hlast (As.take (nmot + nmin)) Tm hsplitA
  obtain ⟨TT, hTT, hHT⟩ := mem_key M hfS φ ρ
  have hTT' : Denotes M.cval env φ ρ cvr.type TT := hTT
  have hreg : regime φ mb.pw ≠ 0 := last_regime hfp hTT' hHT hvv hXm
  -- the common part: ι and β, the body runs, SrcEval's value related
  have tail : ∀ (j : Nat) (fields : List Slot) (rl : IxCC.Src.Rule) (krl : RecRule .anon)
      (cvC : ConstantVal .anon) (K : V) (Fs : List V) (σC : BVarIdx → V) (RC : KExpr),
      rules[j]? = some rl → krules[j]? = some krl →
      env.find? krl.ctor = some (.ctorInfo cvC 0 krl.nfields) →
      Denotes M.cval env φ ρ (.const krl.ctor ls0) K →
      Fits M.cval env φ ρ (cvC.type.instantiateLevelParams cvC.levelParams ls0) Fs σC RC →
      Fs.length = krl.nfields → Tm = Fs.foldl app K → RelSlotsS strict M p κ lpsOf S Ok fields Fs →
      (∀ t', IxCC.Src.peelLams (args.take (nmot + nmin) ++ fields).length rl.rhs = some t' →
        IxCC.Src.eval p k' ls (args.take (nmot + nmin) ++ fields).reverse t' = .trap) →
      False := by
    intro j fields rl krl cvC K Fs σC RC hrl hkrl hcC hK hFs hFl hTmK hrelF hev
    have hkm := List.mem_of_getElem? hkrl
    have hrm := List.mem_of_getElem? hrl
    -- the stored rule: its telescope, its fields, the constructor's codomain
    obtain ⟨hkc, hknf, hcorr⟩ := hruleS j rl krl hrl hkrl
    obtain ⟨bs, b, hrhs, hbsl, hbsd⟩ := hruleT krl hkm
    obtain ⟨cvC', fbs, bs', Cc, b', hcC', hcl, hdef, hcty, hfbl, hrhs', hbsl', hflds'⟩ :=
      hflds krl hkm
    rw [hcC] at hcC'
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hcC'
    obtain ⟨rfl, -, -⟩ := hcC'
    obtain ⟨rfl, rfl⟩ := lamTele_inj bs bs' b b' (by omega) (hrhs.symm.trans hrhs')
    obtain ⟨cvC'', nF'', hfC'', -, -, hargs0⟩ := hctors krl hkm
    rw [hcC] at hfC''
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfC''
    obtain ⟨rfl, -, rfl⟩ := hfC''
    have hpbC : (piBody krl.nfields cvC.type).instantiateLevelParams cvC.levelParams ls0 = Cc := by
      rw [← piBody_inst, hcty, ← hfbl, piBody_piTele]
    have hcod : Cc.getAppArgs = [] := by
      rw [← hpbC, getAppArgs_inst]
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_map]
      simp only [Nat.zero_add] at hargs0
      omega
    -- ι and β
    have hTm' : As[nmot + nmin]? = some (Fs.foldl app K) := by rw [hTm, hTmK]
    rw [hcty] at hFs
    obtain ⟨Hs, _, hH, -, -, hctx⟩ := noParamsIota M H.laws.iota_rule hfS hty htbs hkm hcC
      hrhs (by omega) hbsd hcty hfbl hcod hflds' hfit hAsl hpb hdomE hK hFs hFl hTm'
    -- the body runs
    obtain ⟨⟨t', ht', hnoc⟩, hrels⟩ := hbodies rl hrm
    have hden : DenotesIn M φ [] krl.rhs := fun ρ' _ => ⟨Hs, den_closed (hclosed krl hkm) hH⟩
    have hsites := ruleSites_ok H.laws hN hlv hrels hpwd hreg hden (hrefs j rl krl hrl hkrl)
    have hruns : RunsS strict M κ Ok (lpsOf r) ls φ (idσ 0) [] rl.rhs krl.rhs :=
      runs_of_corrS (termCorrS_of_termCorr hcorr (hclosed krl hkm)) hden hsites (fun d us hdu => by
        rw [evalConsts_peel ls _ rl.rhs t' ht'] at hdu
        have hm := evalConsts_mentions ls t' hdu
        rw [hnoc d] at hm
        cases hm) (fun A h => by rw [witDoms_of_termCorr hcorr] at h; cases h)
        (fun _ => ⟨fun v h => (by simp [strictDeads_of_termCorr hcorr] at h),
          fun A h => (by simp [strictCloDoms_of_termCorr hcorr] at h)⟩)
    rw [hrhs] at hruns
    have hpeel : IxCC.Src.peelLams bs.length rl.rhs = some t' := by
      rw [show bs.length = 0 + nmot + nmin + rl.fields by omega]; exact ht'
    have hrunsB := runs_peel bs hruns hpeel
    -- SrcEval: the body, in the slots of the arguments before the major and the fields
    have hslen : (args.take (nmot + nmin) ++ fields).length = bs.length := by
      rw [List.length_append, ← relSlots_length hrelF, hFl]; simp; omega
    have hev' := hev t' (by rw [hslen]; exact hpeel)
    have henv : RelEnvS strict M p κ lpsOf S Ok φ (args.take (nmot + nmin) ++ fields).reverse
        (idσ (0 + bs.length)) (pushAll (As.take (nmot + nmin) ++ Fs) ρ) := by
      rw [Nat.zero_add, ← hslen]
      exact relEnv_pushAll (relSlots_append (relSlots_take (nmot + nmin) hargs) hrelF)
    have hcs : TermIn p S t' := termIn_rule hSr hd hrm ht'
      fun c hc => by rw [hnoc c] at hc; cases hc
    exact ihT.eval (lpsOf r) ls φ _ _ t' b hrunsB _ _ hcs hlv henv (by simpa using hctx) hev'
  cases major with
  | lit n =>
    -- a literal major only at the pinned `Nat`: rule `Nat.zero` or `Nat.succ`
    simp only at hsel2
    split at hsel2
    · rename_i hnatc
      obtain ⟨-, hrow⟩ := hnat (by simpa using hnatc)
      have hlenR : rules.length = 2 := by
        have := congrArg List.length hrow
        simpa using this
      have hrowAt : ∀ (i : Nat) (rl : IxCC.Src.Rule), rules[i]? = some rl →
          ([((natZeroName : KKey), 0), ((natSuccName : KKey), 1)])[i]? =
            some (κ rl.ctor, rl.fields) := by
        intro i rl hi
        rw [← hrow, List.getElem?_map, hi]
        rfl
      have hkrAt : ∀ (i : Nat) (rl : IxCC.Src.Rule), rules[i]? = some rl →
          ∃ krl, krules[i]? = some krl ∧ krl.ctor = κ rl.ctor ∧ krl.nfields = rl.fields := by
        intro i rl hi
        obtain ⟨krl, hk⟩ : ∃ krl, krules[i]? = some krl :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hlenS]; exact (List.getElem?_eq_some_iff.mp hi).1)⟩
        obtain ⟨h1, h2, -⟩ := hruleS i rl krl hi hk
        exact ⟨krl, hk, h1.symm, h2.symm⟩
      have hF0 := natFacts M hN φ
      have hTe := relV_lit_eq H.laws hN φ hmajR
      obtain ⟨cvZ, hfZ, -, -, hlZ⟩ := hN.zero
      obtain ⟨cvS, hfSu, -, htS, hlS⟩ := hN.succ
      -- the major domain's levels: none (`Nat.zero` has no level parameter)
      obtain ⟨rl0, hrl0⟩ : ∃ rl, rules[0]? = some rl := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have h0 := hrowAt 0 rl0 hrl0
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨krl0, hkrl0, hk0c, hk0f⟩ := hkrAt 0 rl0 hrl0
      rw [← h0.1] at hk0c
      rw [← h0.2] at hk0f
      have hls0 : ls0 = [] := by
        obtain ⟨cvC'', nF'', hfC'', hlsC, -, -⟩ := hctors krl0 (List.mem_of_getElem? hkrl0)
        rw [hk0c, hfZ] at hfC''
        simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfC''
        obtain ⟨rfl, -, -⟩ := hfC''
        rw [hlZ] at hlsC
        exact List.eq_nil_of_length_eq_zero hlsC.symm
      cases n with
      | zero =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
        obtain ⟨rfl, rfl⟩ := hsel2
        rw [hrl0] at hrest
        simp only [hrP] at hrest
        exact tail 0 [] rl0 krl0 cvZ (M.cval natZeroName φ) [] ρ
          (cvZ.type.instantiateLevelParams cvZ.levelParams ls0) hrl0 hkrl0
          (by rw [hk0c, hk0f]; exact hfZ)
          (by rw [hk0c, hls0]; exact (den_const0 hfZ hlZ).mpr rfl) .nil (by rw [hk0f]; rfl)
          (by rw [hTe]; rfl) .nil (fun t' ht => by rw [ht] at hrest; exact hrest)
      | succ n =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
        obtain ⟨rfl, rfl⟩ := hsel2
        obtain ⟨rl1, hrl1⟩ : ∃ rl, rules[1]? = some rl :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have h1 := hrowAt 1 rl1 hrl1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1
        obtain ⟨krl1, hkrl1, hk1c, hk1f⟩ := hkrAt 1 rl1 hrl1
        rw [← h1.1] at hk1c
        rw [← h1.2] at hk1f
        rw [hrl1] at hrest
        simp only [hrP] at hrest
        have hi0 := inst_self ([] : List LevelParam) cvS.type
        simp only [List.map_nil] at hi0
        exact tail 1 [.val (.lit n)] rl1 krl1 cvS (M.cval natSuccName φ) [litSet M φ n]
          (push (litSet M φ n) ρ) natK hrl1 hkrl1
          (by rw [hk1c, hk1f]; exact hfSu)
          (by rw [hk1c, hls0]; exact (den_const0 hfSu hlS).mpr rfl)
          (by rw [hls0, hlS, hi0, htS]; exact .cons ((hF0.natD _ _).mpr rfl) (lit_mem M hF0 n) .nil)
          (by rw [hk1f]; rfl) (by rw [hTe]; rfl) (.cons (.val (relV_lit_intro hN φ n)) .nil)
          (fun t' ht => by rw [ht] at hrest; exact hrest)
    · simp at hsel2
  | con c lsc ps fs =>
    simp only at hsel2
    cases hdc : p.decl? c with
    | none => simp [hdc] at hsel2
    | some dc =>
      cases dc with
      | ctor sfc lvc indc cidx npc nfc tyc =>
        simp only [hdc] at hsel2
        split at hsel2
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, -⟩ := hcond
          cases hmajR with
          | @con _ _ _ _ ψ cvC' np'' nf'' Ps Fs ρc σc Rc hSc' _ hfc' hPl hFl _ hfs' hfitc =>
          obtain ⟨hnp0, rl, hrl, hkey, hnF⟩ := hctP c hSc' sfc lvc cidx npc nfc tyc hdc
          obtain ⟨cv, hfcv, _⟩ := H.faith.ctor c hSc' sfc lvc _ cidx npc nfc tyc hdc
          rw [hfcv] at hfc'
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
          obtain ⟨rfl, rfl, rfl⟩ := hfc'
          subst hnp0
          obtain rfl : Ps = [] := List.eq_nil_of_length_eq_zero hPl
          -- the stored rule at the constructor's index
          obtain ⟨krl, hkrl⟩ : ∃ krl, krules[cidx]? = some krl := by
            have hlt : cidx < krules.length := by
              rw [← hlenS]; exact (List.getElem?_eq_some_iff.mp hrl).1
            exact ⟨_, List.getElem?_eq_getElem hlt⟩
          obtain ⟨hkc, hknf, -⟩ := hruleS cidx rl krl hrl hkrl
          have hkc' : krl.ctor = κ c := hkc.symm.trans hkey
          have hkm := List.mem_of_getElem? hkrl
          -- the constructor: closed and covered (`RecFields`), its codomain's head, its levels
          obtain ⟨cvF, -, -, -, -, hcF, hcl, hdef, -, -, -, -, -⟩ := hflds krl hkm
          rw [hkc', hfcv] at hcF
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hcF
          obtain ⟨rfl, -, hnfk⟩ := hcF
          have hcC : env.find? krl.ctor = some (.ctorInfo cv 0 krl.nfields) := by
            rw [hkc', hfcv, hnfk]
          obtain ⟨cvH, nFH, hfH, hlsC, hhead, -⟩ := hctors krl hkm
          rw [hcC] at hfH
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfH
          obtain ⟨rfl, -, rfl⟩ := hfH
          have hfitc' : Fits M.cval env ψ ρc cv.type Fs σc Rc := by simpa using hfitc
          have hFlk : Fs.length = krl.nfields := by rw [hFl, hnfk]
          rw [hrl] at hrest
          simp only [hrP] at hrest
          by_cases hlp : cv.levelParams = []
          · -- no level parameter: the image is one set at every assignment
            have hls0 : ls0 = [] := by
              rw [hlp] at hlsC; exact List.eq_nil_of_length_eq_zero hlsC.symm
            obtain ⟨hK, σ', R', hFfit⟩ :=
              ctorFields_noLevels M H.laws hfcv hlp hcl (by rw [← hlp]; exact hdef) hfitc'
            have hi0 := inst_self ([] : List LevelParam) cv.type
            simp only [List.map_nil] at hi0
            exact tail cidx (fs.map .val) rl krl cv (M.cval (κ c) ψ) Fs σ' R' hrl hkrl hcC
              (by rw [hkc', hls0]; exact hK) (by rw [hlp, hls0, hi0]; exact hFfit) hFlk
              (by simp) (relSlots_of_relVs hfs') (fun t' ht => by rw [ht] at hrest; exact hrest)
          · -- level parameters: canonicity at the inductive, never a proposition
            have hnd : cv.levelParams.Nodup := by
              obtain ⟨ci, hci, hlps⟩ := H.faith.stored c hSc'
              rw [hfcv] at hci
              cases hci
              have := H.faith.nodup c hSc'
              rwa [← hlps] at this
            -- (the law; or no constructor with level parameters, `FundHyps.canon`)
            have hcc : CtorCanon M := H.canon.resolve_right fun hno =>
              hlp (recNoLevels_ctor (hno r hSr (.inr (by assumption))) hfS hkm hcC)
            obtain ⟨K, hK, heqK, σ', R', hFfit⟩ := ctorFields_canon M H.laws hcc hfcv hnd hcl hdef
              (by simpa [hnfk] using hhead) (neverProp_of_check hnp) hlsC hfitc' hFl hdomE hX
              (by simpa using hTmX)
            exact tail cidx (fs.map .val) rl krl cv K Fs σ' R' hrl hkrl hcC
              (by rw [hkc']; exact hK) hFfit hFlk (by simpa using heqK) (relSlots_of_relVs hfs')
              (fun t' ht => by rw [ht] at hrest; exact hrest)
        · simp at hsel2
      | _ => simp [hdc] at hsel2
  | str t => simp [Program.ctorForm_str hw] at hsel2
  | _ => simp at hsel2

/-- F2 at a recursor with `ordinary`'s facts never traps (classes `ordinary` and `noParamsRec`):
the major's force by `force`, the rule body's run by `eval`, both at the smaller clock, with the
body's hypotheses built as in `fire_ordinaryGK`. -/
theorem fire_ordinaryGNT (H : FundHypsKS strict M p κ lpsOf S Ok) {k' : Nat}
    (ih : AllPS strict M p κ lpsOf S Ok k') (ihT : NoTrapPS strict M p κ lpsOf S Ok k')
    {r : CId} {sf kk' : Bool} {lvls np nmot nmin : Nat} {ind : CId} {rules : List IxCC.Src.Rule}
    {ty : Term} (hkind : p.table.recKindOf r = some .ordinary)
    (hd : p.decl? r = some (.recr sf kk' lvls np nmot nmin 0 ind rules ty))
    (hnv : neverPropB env (κ ind) = true) (hlit : some ind = p.known.nat → np ≠ 0)
    (hF : RecTele env (κ r) ∧ RecProg p κ S r ∧ RecCtorsRaw p env κ r ∧ RecOrdRules env (κ r) ∧
      RecBodiesSelf p env κ lpsOf r ∧ RecSites p env κ lpsOf r)
    (hO : OrdLevels M p κ lpsOf Ok r)
    {ls : Levels} {args : List Slot} {φ : LevelParam → Nat} {T : KExpr}
    {ρ σ : BVarIdx → V} {R : KExpr} {As : List V}
    (hrun : IxCC.Src.fire p (k' + 1) (.recr r) ls args = .trap)
    (hargs : RelSlotsS strict M p κ lpsOf S Ok args As) (hh : HeadAt M p κ lpsOf S Ok (.recr r) ls φ (κ r) T)
    (hfit : Fits M.cval env φ ρ T As σ R) (hlen : args.length = p.headArity (.recr r))
    (hlast : LastSiteOk (M.cval (κ r) φ) As) : False := by
  have hN := H.natBasis
  cases hh with
  | @recr _ _ _ ci hSr hlv hfind hOkr =>
  rw [IxCC.Src.fire_recr, later_succ] at hrun
  obtain ⟨hTele, hProg, hCtors, hRules, hBodies, hSites⟩ := hF
  -- the checked shape (`RecStored`)
  obtain ⟨⟨_, _, _, np', nmot', nmin', ni', _, rules', _, cvr, krules, hdS, hfS, _, _, hlenS,
    hruleS⟩⟩ := H.faith.recs.stored r hSr _ _ _ _ _ _ _ _ _ _ hd
  rw [hd] at hdS
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hdS
  obtain ⟨-, -, -, rfl, rfl, rfl, rfl, -, rfl, -⟩ := hdS
  have hmI : np + nmot + nmin + 0 = np + nmot + nmin := by omega
  rw [hmI] at hfS
  rw [hfS] at hfind
  cases hfind
  have hfit : Fits M.cval env φ ρ cvr.type As σ R := hfit
  -- the rules' telescopes (`RecTele`)
  obtain ⟨cvr1, mI1, rP1, krules1, tbs, C, hf1, hty, htbs, hruleT⟩ := hTele
  rw [hfS] at hf1
  injection hf1 with hf1
  injection hf1 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  -- the rules' constructors (`RecCtorsRaw`)
  obtain ⟨_, _, _, np2, _, _, _, ind2, _, _, cvr2, mI2, rP2, krules2, dom, body, mb, ls0, hd2, hf2,
    hpb, hdom, hctors⟩ := hCtors
  rw [hd] at hd2
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd2
  obtain ⟨-, -, -, rfl, -, -, -, rfl, -, -⟩ := hd2
  rw [hfS] at hf2
  injection hf2 with hf2
  injection hf2 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  have hdomE : dom.getAppFn = .const (κ ind) ls0 := by rw [hdom, getAppFn_mkAppN]; rfl
  -- the rules, as ι with parameters reads them (`RecOrdRules`)
  obtain ⟨cvr6, mI6, rP6, krules6, dom6, body6, m6, hf6, hpb6, hrls⟩ := hRules
  rw [hfS] at hf6
  injection hf6 with hf6
  injection hf6 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  rw [hpb] at hpb6
  injection hpb6 with e5 e6 e7
  subst e5 e6 e7
  -- the rule bodies, with self-calls (`RecBodiesSelf`)
  obtain ⟨_, _, _, np4, nmot4, nmin4, _, _, rules4, _, cvr4, mI4, rP4, krules4, hd4, hf4, hbodies,
    hclosed⟩ := hBodies
  rw [hd] at hd4
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd4
  obtain ⟨-, -, -, rfl, rfl, rfl, -, -, rfl, -⟩ := hd4
  rw [hfS] at hf4
  injection hf4 with hf4
  injection hf4 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  -- the rule bodies' sites (`RecSites`)
  obtain ⟨_, _, _, _, _, _, _, _, rules5, _, cvr5, mI5, rP5, krules5, dom5, body5, m5, hd5, hf5,
    hpb5, hpwd, hrefs⟩ := hSites
  rw [hd] at hd5
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd5
  obtain ⟨-, -, -, -, -, -, -, -, rfl, -⟩ := hd5
  rw [hfS] at hf5
  injection hf5 with hf5
  injection hf5 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  rw [hpb] at hpb5
  injection hpb5 with e5 e6 e7
  subst e5 e6 e7
  -- the program side (`RecProg`)
  obtain ⟨_, _, _, np3, _, _, _, ind3, rules3, _, hd3, hctP, hnat⟩ := hProg
  rw [hd] at hd3
  simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd3
  obtain ⟨-, -, -, rfl, -, -, -, rfl, rfl, -⟩ := hd3
  -- SrcEval's F2: the major, forced; the rule of its constructor
  have harity : args.length = np + nmot + nmin + 1 := by
    rw [hlen]; simp [Program.headArity, hd, IxCC.Src.Decl.recArity]
  have hAsl : As.length = np + nmot + nmin + 1 := by rw [relSlots_length hargs, harity]
  simp only [hd, hkind, Option.map_some, atLevels_ordinary, IxCC.Src.recChosen] at hrun
  rcases Result.bind_eq_trap_iff.mp hrun with hsel | ⟨⟨j, fields⟩, hsel, hrest⟩
  · obtain ⟨sM, hsM⟩ : ∃ s, args[np + nmot + nmin]? = some s :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_, _, hrelM⟩ := relSlots_get hargs hsM
    rcases Result.bind_eq_trap_iff.mp hsel with hmaj | ⟨_, _, h⟩
    · rw [List.getD_eq_getElem?_getD, hmI, hsM, Option.getD_some] at hmaj
      exact ihT.force _ _ hrelM hmaj
    · exact ofOption_ne_trap _ h
  obtain ⟨major, hmaj, hsel'⟩ := Result.bind_eq_ok_iff.mp hsel
  obtain ⟨sM, hsM⟩ : ∃ s, args[np + nmot + nmin]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨Tm, hTm, hrelM⟩ := relSlots_get hargs hsM
  rw [List.getD_eq_getElem?_getD, hmI, hsM, Option.getD_some] at hmaj
  have hmajR := ih.force _ _ _ hmaj hrelM
  have hsel2 := ofOption_eq_ok.mp hsel'
  rw [← Program.selectRule_ctorForm] at hsel2
  replace hmajR := relV_ctorForm hmajR
  generalize hw : p.ctorForm major = major at hsel2 hmajR
  unfold Program.selectRule at hsel2
  -- the arguments before the major, and the major's domain
  have hxl : (As.take (np + nmot + nmin)).length = np + nmot + nmin := by simp; omega
  have hsplitA : As = As.take (np + nmot + nmin) ++ [Tm] := by
    have hdrop : As.drop (np + nmot + nmin) = [Tm] := by
      rw [List.getElem?_eq_getElem (by omega)] at hTm
      rw [List.drop_eq_getElem_cons (by omega), Option.some.inj hTm,
        List.drop_eq_nil_of_le (by omega)]
    rw [← hdrop, List.take_append_drop]
  have hfitA := hfit
  rw [hsplitA] at hfitA
  obtain ⟨σ1, R1, hfp, hfm⟩ := fits_append hfitA
  have hR1 : R1 = .forallE dom body mb := by rw [fits_piBody hfp, hxl, hpb]
  subst hR1
  obtain ⟨X, hX, hTmX⟩ : ∃ X, Denotes M.cval env φ σ1 dom X ∧ Tm ∈ˢ X := by
    cases hfm with
    | cons hA hx _ => exact ⟨_, hA, hx⟩
  -- the regime at the major premise's binder, from the graph-regime site that saturated the head
  obtain ⟨vv, AA, BB, hvv, hXm, -⟩ := hlast (As.take (np + nmot + nmin)) Tm hsplitA
  obtain ⟨TT, hTT, hHT⟩ := mem_key M hfS φ ρ
  have hTT' : Denotes M.cval env φ ρ cvr.type TT := hTT
  have hreg : regime φ mb.pw ≠ 0 := last_regime hfp hTT' hHT hvv hXm
  -- the common part: ι and β, the body runs, SrcEval's value related
  have tail : ∀ (j : Nat) (fields : List Slot) (rl : IxCC.Src.Rule) (krl : RecRule .anon)
      (cvC : ConstantVal .anon) (K : V) (ys : List V) (σC : BVarIdx → V) (RC : KExpr),
      rules[j]? = some rl → krules[j]? = some krl →
      env.find? krl.ctor = some (.ctorInfo cvC np krl.nfields) →
      Denotes M.cval env φ ρ (.const krl.ctor ls0) K →
      Fits M.cval env φ ρ (cvC.type.instantiateLevelParams cvC.levelParams ls0) ys σC RC →
      ys.length = np + krl.nfields → Tm = ys.foldl app K →
      RelSlotsS strict M p κ lpsOf S Ok fields (ys.drop np) →
      (∀ t', IxCC.Src.peelLams (args.take (np + nmot + nmin) ++ fields).length rl.rhs = some t' →
        IxCC.Src.eval p k' ls (args.take (np + nmot + nmin) ++ fields).reverse t' = .trap) →
      False := by
    intro j fields rl krl cvC K ys σC RC hrl hkrl hcC hK hys hyl hTmK hrelF hev
    have hkm := List.mem_of_getElem? hkrl
    have hrm := List.mem_of_getElem? hrl
    obtain ⟨hkc, hknf, hcorr⟩ := hruleS j rl krl hrl hkrl
    obtain ⟨bs, b, hrhs, hbsl, -⟩ := hruleT krl hkm
    obtain ⟨hcmp, hpwR, -⟩ := hrls krl hkm
    have hregs : ∀ q ∈ bs, regime φ q.2.pw ≠ 0 := fun q hq => by
      rw [hpwR bs b hrhs hbsl q hq]; exact hreg
    -- ι and β, along the law's spine
    have hTm' : As[np + nmot + nmin]? = some (ys.foldl app K) := by rw [hTm, hTmK]
    obtain ⟨Hs, _, hH, -, -, hfitsB⟩ := paramsBlindIotaG M H.laws.iota_rule hfS hkm hcmp hcC
      hrhs hbsl hregs hfit hAsl hpb hdomE hK hys hyl hTm'
    have hxsl : (As.take (np + nmot + nmin) ++ ys.drop np).length = bs.length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hctx := ctxSat_of_fits (M := M) bs b (Γ0 := []) .nil (hfitsB b) hxsl
    -- the body runs
    obtain ⟨⟨t', ht', hself⟩, hrels⟩ := hbodies rl hrm
    have hden : DenotesIn M φ [] krl.rhs := fun ρ' _ => ⟨Hs, den_closed (hclosed krl hkm) hH⟩
    have hsites := ruleSites_ok H.laws hN hlv hrels hpwd hreg hden (hrefs j rl krl hrl hkrl)
    -- the recursive call: the recursor at its own levels, the head's `Ok` instance
    have hruns : RunsS strict M κ Ok (lpsOf r) ls φ (idσ 0) [] rl.rhs krl.rhs :=
      runs_of_corrS (termCorrS_of_termCorr hcorr (hclosed krl hkm)) hden hsites (fun d us hdu => by
        rw [evalConsts_peel ls _ rl.rhs t' ht'] at hdu
        obtain ⟨rfl, hid⟩ := selfCalls_evalConsts ls hself hdu
        rw [idUnivs_eval hid (hO.1 ls hOkr)]
        exact hOkr) (fun A h => by rw [witDoms_of_termCorr hcorr] at h; cases h)
        (fun _ => ⟨fun v h => (by simp [strictDeads_of_termCorr hcorr] at h),
          fun A h => (by simp [strictCloDoms_of_termCorr hcorr] at h)⟩)
    rw [hrhs] at hruns
    have hpeel : IxCC.Src.peelLams bs.length rl.rhs = some t' := by
      rw [show bs.length = np + nmot + nmin + rl.fields by omega]; exact ht'
    have hrunsB := runs_peel bs hruns hpeel
    -- SrcEval: the body, in the slots of the arguments before the major and the fields
    have hslen : (args.take (np + nmot + nmin) ++ fields).length = bs.length := by
      rw [List.length_append, ← relSlots_length hrelF]; simp only [List.length_take,
        List.length_drop]; omega
    have hev' := hev t' (by rw [hslen]; exact hpeel)
    have henv : RelEnvS strict M p κ lpsOf S Ok φ (args.take (np + nmot + nmin) ++ fields).reverse
        (idσ (0 + bs.length)) (pushAll (As.take (np + nmot + nmin) ++ ys.drop np) ρ) := by
      rw [Nat.zero_add, ← hslen]
      exact relEnv_pushAll (relSlots_append (relSlots_take (np + nmot + nmin) hargs) hrelF)
    have hcs : TermIn p S t' := termIn_rule hSr hd hrm ht'
      fun c hc => by rw [selfCalls_mentions hself hc]; exact hSr
    exact ihT.eval (lpsOf r) ls φ _ _ t' b hrunsB _ _ hcs hlv henv (by simpa using hctx) hev'
  cases major with
  | lit n =>
    -- a literal major only at the pinned `Nat`, which has no parameter
    simp only at hsel2
    split at hsel2
    · rename_i hnatc
      have hn' : some ind = p.known.nat := by simpa using hnatc
      exact absurd (hnat hn').1 (hlit hn')
    · simp at hsel2
  | con c lsc ps fs =>
    simp only at hsel2
    cases hdc : p.decl? c with
    | none => simp [hdc] at hsel2
    | some dc =>
      cases dc with
      | ctor sfc lvc indc cidx npc nfc tyc =>
        simp only [hdc] at hsel2
        split at hsel2
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, -⟩ := hcond
          cases hmajR with
          | @con _ _ _ _ ψ cvC' np'' nf'' Ps Fs ρc σc Rc hSc' hlvψ hfc' hPl hFl _ hfs' hfitc
              hOkv =>
          obtain ⟨hnpc, rl, hrl, hkey, hnF⟩ := hctP c hSc' sfc lvc cidx npc nfc tyc hdc
          obtain ⟨cv, hfcv, _⟩ := H.faith.ctor c hSc' sfc lvc _ cidx npc nfc tyc hdc
          rw [hfcv] at hfc'
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
          obtain ⟨rfl, rfl, rfl⟩ := hfc'
          subst npc
          -- the stored rule at the constructor's index
          obtain ⟨krl, hkrl⟩ : ∃ krl, krules[cidx]? = some krl := by
            have hlt : cidx < krules.length := by
              rw [← hlenS]; exact (List.getElem?_eq_some_iff.mp hrl).1
            exact ⟨_, List.getElem?_eq_getElem hlt⟩
          obtain ⟨hkc, hknf, -⟩ := hruleS cidx rl krl hrl hkrl
          have hkc' : krl.ctor = κ c := hkc.symm.trans hkey
          have hkm := List.mem_of_getElem? hkrl
          -- the constructor: its parameter count, levels and codomain (`RecCtorsRaw`), closed and
          -- covered (`RecOrdRules`)
          obtain ⟨cvH, nFH, hfH, hlsC, hhead, -⟩ := hctors krl hkm
          rw [hkc', hfcv] at hfH
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfH
          obtain ⟨rfl, -, rfl⟩ := hfH
          have hnfk : nfc = krl.nfields := by rw [← hnF, hknf]
          have hcC : env.find? krl.ctor = some (.ctorInfo cv np krl.nfields) := by
            rw [hkc', hfcv, hnfk]
          obtain ⟨-, -, cvF, nPF, nFF, hfF, hcl, hdef⟩ := hrls krl hkm
          rw [hcC] at hfF
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfF
          obtain ⟨rfl, -, -⟩ := hfF
          have hlpsC : cv.levelParams = lpsOf c := by
            obtain ⟨ci, hci, hlps⟩ := H.faith.stored c hSc'
            rw [hfcv] at hci
            cases hci
            exact hlps
          have hnd : cv.levelParams.Nodup := by rw [hlpsC]; exact H.faith.nodup c hSc'
          have hFlk : Fs.length = krl.nfields := by rw [hFl, hnfk]
          rw [hrl] at hrest
          simp only at hrest
          -- the major's set, as the constructor's image at the major domain's levels applied to
          -- arguments that fit there and end in the value's fields
          obtain ⟨K, ys, σC, RC, hK, hys, hyl, hTmK, hyd⟩ : ∃ (K : V) (ys : List V)
              (σC : BVarIdx → V) (RC : KExpr),
              Denotes M.cval env φ ρ (.const krl.ctor ls0) K ∧
              Fits M.cval env φ ρ (cv.type.instantiateLevelParams cv.levelParams ls0) ys σC RC ∧
              ys.length = np + krl.nfields ∧
              (Ps ++ Fs).foldl app (M.cval (κ c) ψ) = ys.foldl app K ∧ ys.drop np = Fs := by
            have viaAgree : LevelsAgree cv.levelParams ls0 φ ψ → ∃ (K : V) (ys : List V)
                (σC : BVarIdx → V) (RC : KExpr),
                Denotes M.cval env φ ρ (.const krl.ctor ls0) K ∧
                Fits M.cval env φ ρ (cv.type.instantiateLevelParams cv.levelParams ls0) ys σC RC ∧
                ys.length = np + krl.nfields ∧
                (Ps ++ Fs).foldl app (M.cval (κ c) ψ) = ys.foldl app K ∧ ys.drop np = Fs := by
              intro hag
              obtain ⟨⟨K, hK, heqK⟩, σC, RC, hys⟩ :=
                majorAt_of_agree M H.laws.cval_params hfcv hcl hdef hnd hag hfitc ρ
              exact ⟨K, Ps ++ Fs, σC, RC, by rw [hkc']; exact hK, hys,
                by rw [List.length_append, hPl, hFlk], heqK, List.drop_left' hPl⟩
            by_cases hlp : cv.levelParams = []
            · -- no level parameter: the agreement is vacuous
              exact viaAgree ⟨hlsC.symm, fun k q l hq _ => by simp [hlp] at hq⟩
            · rcases hO.2 with hcc | hnl | hagr
              · -- canonicity (the legacy laws): the image at the domain's levels and parameters
                have hX' := hX
                rw [hdom] at hX'
                obtain ⟨F0, Es, -, hEs, -⟩ := (den_mkAppN _).mp hX'
                have hbl : (bvarsFrom (np + nmot + nmin - np) np).length = np := by
                  simp [bvarsFrom]
                have hEl : Es.length = np := by rw [denotesList_length hEs, hbl]
                have hargsD : dom.getAppArgs.take np = bvarsFrom (np + nmot + nmin - np) np := by
                  have h0 : ∀ (k : KKey) (l : List Level), (Expr.const k l : KExpr).getAppArgs = [] :=
                    fun _ _ => by simp [Expr.getAppArgs]
                  rw [hdom, getAppArgs_mkAppN, h0, List.nil_append,
                    List.take_of_length_le (Nat.le_of_eq hbl)]
                obtain ⟨K, hK, heqK, σ', R', hFC⟩ := ctorFields_canonP M H.laws hcc hfcv hnd hcl
                  hdef hhead (neverProp_of_check hnv) hlsC hfitc hPl hFl hdomE hX
                  (by rw [hargsD]; exact hEs) hEl hTmX
                exact ⟨K, Es ++ Fs, σ', R', by rw [hkc']; exact hK, hFC,
                  by rw [List.length_append, hEl, hFlk], heqK, List.drop_left' hEl⟩
              · exact absurd (recNoLevels_ctor hnl hfS hkm hcC) hlp
              · -- level agreement at the F2 site: the recursor head's `Ok` and the value's
                have hOkc : Ok c lsc := hOkv.resolve_left fun h => hlp (by rw [hlpsC]; exact h)
                obtain ⟨-, hl2⟩ := hagr _ _ _ _ _ _ _ _ _ _ hd _ _ _ _ _ _ _ _ _ hfS hpb hdomE ls φ
                  hOkr hlv c lsc _ _ _ _ _ _ hdc hOkc
                exact viaAgree ⟨hlsC.symm, fun k q l hq hl => by
                  rw [hlvψ k q (by rw [← hlpsC]; exact hq), List.getD_eq_getElem?_getD, hl2 k l hl,
                    Option.getD_some]⟩
          exact tail cidx (fs.map .val) rl krl cv K ys σC RC hrl hkrl hcC hK hys hyl hTmK
            (by rw [hyd]; exact relSlots_of_relVs hfs') (fun t' ht => by rw [ht] at hrest; exact hrest)
        · simp at hsel2
      | _ => simp [hdc] at hsel2
  | str t => simp [Program.ctorForm_str hw] at hsel2
  | _ => simp at hsel2

/-- F1, F3 at `Eq.rec`, F4, F5 and F6 never trap: F4 by `emptyRec_unfit`/`emptyCases_unfit`
(no arguments fit an empty eliminator), F6a's in-range read by `ArrayNoTrap`; every other trap is a
forced argument's, a rule body's or a minor premise's application's, at this clock or the one
below. -/
theorem fire_stepNT (H : FundHypsKS strict M p κ lpsOf S Ok) (hO : TrapOrigins M p κ lpsOf S Ok)
    {k : Nat} (ih : ∀ k' < k, NoTrapPS strict M p κ lpsOf S Ok k')
    (hfa : ForceAllNTS strict M p κ lpsOf S Ok k) : FireNTS strict M p κ lpsOf S Ok k := by
  intro h ls args φ kk T ρ σ R As hargs hh hfit hlen hlast hrun
  have hAll := allPK H
  have hAsl0 : As.length = p.headArity h := (relSlots_length hargs).trans hlen
  cases hh with
  | @ctor c _ _ _ _ _ _ _ =>
    -- F1
    rw [IxCC.Src.fire_ctor] at hrun
    cases hd : p.decl? c with
    | none => rw [hd] at hrun; exact absurd hrun (by simp)
    | some d =>
      rw [hd] at hrun
      cases d with
      | ctor _ _ _ _ np _ _ =>
        rcases Result.bind_eq_trap_iff.mp hrun with h1 | ⟨_, _, h2⟩
        · exact hfa _ _ (relSlots_drop np hargs) h1
        · exact ctorResult_ne_trap _ _ _ _ h2
      | _ => exact absurd hrun (by simp)
  | @cases c _ _ ci hSc hlv hfind hOkc =>
    -- F5; at kind `empty`, F4
    cases k with
    | zero => rw [IxCC.Src.fire_cases, later_zero] at hrun; exact absurd hrun (by simp)
    | succ k' =>
      have ihk := ih k' (Nat.lt_succ_self k')
      rw [IxCC.Src.fire_cases, later_succ] at hrun
      cases hres : p.table.resolveOf c with
      | none => rw [hres] at hrun; exact absurd hrun (by simp)
      | some res =>
        cases res with
        | case r =>
          rw [hres] at hrun
          have hkind' := H.kindAt c r ls hSc hres hOkc
          cases hd : p.decl? r with
          | none => simp [hd] at hrun
          | some d =>
            cases d with
            | recr sf kk lvls np nmot nmin ni ind rules ty =>
              have harity : args.length = np + 1 + ni + 1 + nmin := by
                rw [hlen]; simp [Program.headArity, hres, hd]
              have hAsl : As.length = np + 1 + ni + 1 + nmin := by
                rw [relSlots_length hargs, harity]
              rcases hkind' with hkind | hkind | ⟨w, hkind⟩
              · simp only [hd, hkind, IxCC.Src.recChosen] at hrun
                obtain ⟨sM, hsM⟩ : ∃ s, args[np + 1 + ni]? = some s :=
                  ⟨_, List.getElem?_eq_getElem (by omega)⟩
                obtain ⟨Tm, hTm, hrelM⟩ := relSlots_get hargs hsM
                rcases Result.bind_eq_trap_iff.mp hrun with hsel | ⟨⟨j, fields⟩, hsel, hrest⟩
                · rcases Result.bind_eq_trap_iff.mp hsel with hmaj | ⟨_, _, h⟩
                  · rw [List.getD_eq_getElem?_getD, hsM, Option.getD_some] at hmaj
                    exact ihk.force _ _ hrelM hmaj
                  · exact ofOption_ne_trap _ h
                obtain ⟨major, hmaj, hsel'⟩ := Result.bind_eq_ok_iff.mp hsel
                rw [List.getD_eq_getElem?_getD, hsM, Option.getD_some] at hmaj
                have hmajR := (hAll k').force _ _ _ hmaj hrelM
                -- F5's meaning
                obtain ⟨Mn, Ys, hMn, hYs, -, hchain⟩ :=
                  H.cases c r hSc hres ⟨ls, hOkc, hkind⟩ r sf kk lvls np nmot nmin ni ind rules ty hres hd
                    ls φ _
                    ρ σ R As (.cases hSc hlv hfind hOkc) hfit hAsl hlast Tm major j fields hTm hmajR
                    (ofOption_eq_ok.mp hsel')
                -- the minor
                obtain ⟨sm, hsm, hrelm⟩ := relSlots_get' hargs hMn
                rcases Result.bind_eq_trap_iff.mp hrest with hmin | ⟨minor, hmin, happ⟩
                · rw [List.getD_eq_getElem?_getD, hsm, Option.getD_some] at hmin
                  exact ihk.force _ _ hrelm hmin
                · rw [List.getD_eq_getElem?_getD, hsm, Option.getD_some] at hmin
                  exact ihk.applyAll _ _ _ _ ((hAll k').force _ _ _ hmin hrelm) hYs hchain happ
              · exact emptyCases_unfit (hO.cases c r hSc hres hkind) (.cases hSc hlv hfind hOkc)
                  hfit hAsl0
              · simp only [hd, hkind, IxCC.Src.recChosen, List.map_nil, Result.bind_ok,
                  Nat.add_zero] at hrun
                obtain ⟨Mn, hMn, -⟩ :=
                  H.subCases c r hSc hres ⟨ls, w, hOkc, hkind⟩ r sf kk lvls np nmot nmin ni ind
                    rules ty w hres hd ls φ _ ρ σ R As hkind (.cases hSc hlv hfind hOkc) hfit hAsl
                    hlast
                obtain ⟨sm, hsm, hrelm⟩ := relSlots_get' hargs hMn
                rcases Result.bind_eq_trap_iff.mp hrun with hmin | ⟨_, _, happ⟩
                · rw [List.getD_eq_getElem?_getD, hsm, Option.getD_some] at hmin
                  exact ihk.force _ _ hrelm hmin
                · rw [IxCC.Src.applyAll_nil] at happ
                  cases happ
            | _ => simp [hd] at hrun
        | _ => rw [hres] at hrun; exact absurd hrun (by simp)
  | @recr r _ _ ci hSr hlv hfind hOkr =>
    -- F2–F4: the recursor's class is admitted (`RecFacts`); at `empty`, F4
    cases k with
    | zero => rw [IxCC.Src.fire_recr, later_zero] at hrun; exact absurd hrun (by simp)
    | succ k' =>
      have ihk := ih k' (Nat.lt_succ_self k')
      have hrun0 := hrun
      rw [IxCC.Src.fire_recr, later_succ] at hrun
      cases hd : p.decl? r with
      | none => simp [hd] at hrun
      | some d =>
        cases d with
        | recr sf kk' lvls np nmot nmin ni ind rules ty =>
          obtain ⟨cl, hcl, hadm⟩ :=
            H.faith.recs.cls r hSr sf kk' lvls np nmot nmin ni ind rules ty hd
          simp only [admittedClasses, List.mem_cons, List.not_mem_nil, or_false] at hadm
          rcases hadm with rfl | rfl | rfl | rfl | rfl | rfl
          · -- `empty`: no arguments fit the recursor
            exact emptyRec_unfit (hO.recs r hSr (recClassB_empty hcl)) (.recr hSr hlv hfind hOkr)
              hfit hAsl0
          · -- `eqRec`: F3 at every level; the rule's body is the minor premise's slot
            obtain ⟨hκ, hkind, sf', kk'', lvls', ind', rl, ty', hd'⟩ := recClassB_eqRec hcl
            rw [hd] at hd'
            simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd'
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd'
            obtain ⟨-, hB⟩ := H.faith.recs.eqRec r hSr hcl
            obtain ⟨⟨_, _, _, np', nmot', nmin', ni', _, rules', _, cvr, krules, hdS, hfS, _, _, _,
              hruleS⟩⟩ := H.faith.recs.stored r hSr _ _ _ _ _ _ _ _ _ _ hd
            rw [hd] at hdS
            simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hdS
            obtain ⟨-, -, -, rfl, rfl, rfl, rfl, -, rfl, -⟩ := hdS
            have hB' := hB
            obtain ⟨cvr0, krl0, hfr0, hty0, _, hrhs0⟩ := hB'
            rw [hκ, hfr0] at hfS
            injection hfS with hfS
            injection hfS with e1 _ _ e4
            subst e1 e4
            rw [hκ, hfr0] at hfind
            cases hfind
            obtain ⟨-, -, hcorr⟩ := hruleS 0 rl krl0 rfl rfl
            rw [hrhs0] at hcorr
            have hpeel := peelLams_eqRecRhs hcorr
            -- the six arguments, and SrcEval's F3: the minor premise's slot, forced
            have harity : args.length = 6 := by
              rw [hlen]; simp [Program.headArity, hd, IxCC.Src.Decl.recArity]
            obtain ⟨s0, s1, s2, s3, s4, s5, rfl⟩ :
                ∃ s0 s1 s2 s3 s4 s5, args = [s0, s1, s2, s3, s4, s5] := by
              match args, harity with
              | [s0, s1, s2, s3, s4, s5], _ => exact ⟨s0, s1, s2, s3, s4, s5, rfl⟩
              | [], hl | [_], hl | [_, _], hl | [_, _, _], hl | [_, _, _, _], hl
              | [_, _, _, _, _], hl => simp only [List.length_cons, List.length_nil] at hl <;> omega
              | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hl =>
                simp only [List.length_cons] at hl <;> omega
            have hrun' : IxCC.Src.force p k' s3 = .trap := by
              simpa [hd, hkind, IxCC.Src.RecKind.atLevels, IxCC.Src.PropWhen.holds,
                IxCC.Src.recChosen, Result.bind, hpeel, IxCC.Src.eval_var] using hrun
            obtain ⟨_, _, hrel3⟩ := relSlots_get (i := 3) hargs rfl
            exact ihk.force _ _ hrel3 hrun'
          · -- `flat`: the major forced, then the body, a variable, forced
            obtain ⟨hkind, sf', kk'', lvls', nmot', nmin', ind', rules', ty', hd', -, hrules⟩ :=
              recClassB_flat hcl
            rw [hd] at hd'
            simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd'
            obtain ⟨-, -, -, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hd'
            obtain ⟨-, hProg, -⟩ := H.faith.recs.flat r hSr hcl
            obtain ⟨_, _, _, np3, _, _, _, ind3, rules3, _, hd3, hctP, hnat⟩ := hProg
            rw [hd] at hd3
            simp only [Option.some.injEq, IxCC.Src.Decl.recr.injEq] at hd3
            obtain ⟨-, -, -, rfl, -, -, -, rfl, rfl, -⟩ := hd3
            have hmI : 0 + nmot + nmin + 0 = nmot + nmin := by omega
            have harity : args.length = nmot + nmin + 1 := by
              rw [hlen]; simp [Program.headArity, hd, IxCC.Src.Decl.recArity]
            simp only [hd, hkind, Option.map_some, atLevels_ordinary, IxCC.Src.recChosen] at hrun
            obtain ⟨sM, hsM⟩ : ∃ s, args[nmot + nmin]? = some s :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            obtain ⟨_, _, hrelM⟩ := relSlots_get hargs hsM
            rcases Result.bind_eq_trap_iff.mp hrun with hsel | ⟨⟨j, fields⟩, hsel, hrest⟩
            · rcases Result.bind_eq_trap_iff.mp hsel with hmaj | ⟨_, _, h⟩
              · rw [List.getD_eq_getElem?_getD, hmI, hsM, Option.getD_some] at hmaj
                exact ihk.force _ _ hrelM hmaj
              · exact ofOption_ne_trap _ h
            obtain ⟨major, hmaj, hsel'⟩ := Result.bind_eq_ok_iff.mp hsel
            rw [List.getD_eq_getElem?_getD, hmI, hsM, Option.getD_some] at hmaj
            have hmajR := (hAll k').force _ _ _ hmaj hrelM
            have hsel2 := ofOption_eq_ok.mp hsel'
            rw [← Program.selectRule_ctorForm] at hsel2
            replace hmajR := relV_ctorForm hmajR
            generalize hw : p.ctorForm major = major at hsel2 hmajR
            unfold Program.selectRule at hsel2
            cases major with
            | lit n =>
              -- a literal major only at the pinned `Nat`, whose recursor has a rule with a field
              simp only at hsel2
              split at hsel2
              · rename_i hnatc
                obtain ⟨-, hrow⟩ := hnat (by simpa using hnatc)
                have hfl : rules.map (·.fields) = [0, 1] := by
                  have h2 := congrArg (List.map Prod.snd) hrow
                  simp only [List.map_map, List.map_cons, List.map_nil] at h2
                  rw [← h2]
                  rfl
                have hmem : (1 : Nat) ∈ rules.map (·.fields) := by rw [hfl]; simp
                obtain ⟨rl, hrl, h1⟩ := List.mem_map.mp hmem
                have := (hrules rl hrl).1
                omega
              · simp at hsel2
            | con c lsc ps fs =>
              simp only at hsel2
              cases hdc : p.decl? c with
              | none => simp [hdc] at hsel2
              | some dc =>
                cases dc with
                | ctor sfc lvc indc cidx npc nfc tyc =>
                  simp only [hdc] at hsel2
                  split at hsel2
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
                    obtain ⟨rfl, rfl⟩ := hsel2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨rfl, -⟩ := hcond
                    cases hmajR with
                    | @con _ _ _ _ ψ cvC' np'' nf'' Ps Fs ρc σc Rc hSc' _ hfc' hPl hFl _ hfs' _ =>
                    obtain ⟨-, rl, hrl, -, hnF⟩ := hctP c hSc' sfc lvc cidx npc nfc tyc hdc
                    obtain ⟨cv, hfcv, _⟩ := H.faith.ctor c hSc' sfc lvc _ cidx npc nfc tyc hdc
                    rw [hfcv] at hfc'
                    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
                    obtain ⟨rfl, rfl, rfl⟩ := hfc'
                    obtain ⟨hf0, i, hpeel, -⟩ := hrules rl (List.mem_of_getElem? hrl)
                    have hnf0 : nfc = 0 := by rw [← hnF, hf0]
                    subst hnf0
                    obtain rfl : Fs = [] := List.eq_nil_of_length_eq_zero hFl
                    obtain rfl : fs = [] := relVs_nil_right hfs'
                    -- the body, `.var i`, in the slots of the first arguments reversed
                    have hslots : args.take (0 + nmot + nmin) ++ ([] : List Value).map Slot.val =
                        args.take (nmot + nmin) := by simp
                    rw [hrl] at hrest
                    simp only [hslots] at hrest
                    have hlenT : (args.take (nmot + nmin)).length = nmot + nmin := by simp; omega
                    rw [hlenT, hpeel] at hrest
                    simp only [IxCC.Src.eval_var] at hrest
                    cases hsi : (args.take (nmot + nmin)).reverse[i]? with
                    | none => rw [hsi] at hrest; simp at hrest
                    | some s =>
                      rw [hsi] at hrest
                      simp only at hrest
                      obtain ⟨_, _, hrelS⟩ :=
                        relSlots_get (relSlots_reverse (relSlots_take (nmot + nmin) hargs)) hsi
                      exact ihk.force _ _ hrelS hrest
                  · simp at hsel2
                | _ => simp [hdc] at hsel2
            | str t => simp [Program.ctorForm_str hw] at hsel2
            | _ => simp at hsel2
          · -- `noParams`: `fire_noParamsNT`
            exact fire_noParamsNT H (hAll k') ihk hcl hrun0 hargs (.recr hSr hlv hfind hOkr) hfit
              hlen hlast
          · -- `ordinary`: `fire_ordinaryGNT`
            obtain ⟨hkind, _, _, _, _, _, _, _, _, _, hd', hnv, hnp⟩ := recClassB_ordinary hcl
            exact fire_ordinaryGNT H (hAll k') ihk hkind hd' hnv (fun _ => hnp)
              (H.faith.recs.ordinary r hSr hcl) (H.ordinary r hSr hcl) hrun0 hargs
              (.recr hSr hlv hfind hOkr) hfit hlen hlast
          · -- `noParamsRec`: `fire_ordinaryGNT` with no parameter
            obtain ⟨hkind, _, _, _, _, _, _, _, _, hd', hnv, hnn⟩ := recClassB_noParamsRec hcl
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H.faith.recs.noParamsRec r hSr hcl
            exact fire_ordinaryGNT H (hAll k') ihk hkind hd' hnv (fun h => absurd h hnn)
              ⟨h1, h2, h3, h4, h5, h6⟩ ⟨H.noParamsRec r hSr hcl, .inr (.inl h7)⟩ hrun0 hargs
              (.recr hSr hlv hfind hOkr) hfit hlen hlast
        | _ => simp [hd] at hrun
  | prim =>
    -- F6
    rw [IxCC.Src.fire_prim] at hrun
    rcases Result.bind_eq_trap_iff.mp hrun with h1 | ⟨_, _, h2⟩
    · exact hfa _ _ hargs h1
    · exact primValue_ne_trap _ _ h2
  | word =>
    -- F6w
    rw [IxCC.Src.fire_word] at hrun
    cases hfs : Program.wordForceSlots _ _ args with
    | none => rw [hfs] at hrun; cases hrun
    | some toForce =>
      rw [hfs] at hrun
      rcases Result.bind_eq_trap_iff.mp hrun with h1 | ⟨_, _, h2⟩
      · have hrelF : ∃ As', RelSlotsS strict M p κ lpsOf S Ok toForce As' := by
          unfold Program.wordForceSlots at hfs
          split at hfs
          · rcases hargs with _ | ⟨hs1, r2⟩; · simp at hfs
            rcases r2 with _ | ⟨hs2, r3⟩; · simp at hfs
            rcases r3 with _ | ⟨hs3, r4⟩; · simp at hfs
            rcases r4 with _ | ⟨hs4, r5⟩; · simp at hfs
            cases r5 with
            | nil =>
              simp only [Option.some.injEq] at hfs; subst hfs
              exact ⟨_, .cons hs1 (.cons hs2 (.cons hs3 .nil))⟩
            | cons _ _ => simp at hfs
          · simp only [Option.some.injEq] at hfs
            subst hfs; exact ⟨_, hargs⟩
        obtain ⟨As', hAs'⟩ := hrelF
        exact hfa _ _ hAs' h1
      · exact wordValue_ne_trap _ _ _ h2
  | @array c op thm ls _ ci hSc hlv hres hfind hlps _ _ _ =>
    -- F6a: the in-range read by `ArrayNoTrap`
    rw [IxCC.Src.fire_array] at hrun
    cases hfs : Program.arrayForceSlots op args with
    | none => rw [hfs] at hrun; exact absurd hrun (by simp)
    | some pair =>
      rcases pair with ⟨sα, toForce⟩
      rw [hfs] at hrun
      have hsplit : ∃ A toForceAs, RelSlotS strict M p κ lpsOf S Ok sα A ∧
          RelSlotsS strict M p κ lpsOf S Ok toForce toForceAs ∧ ArrayForceAs op A As toForceAs := by
        cases hargs with
        | nil => simp [Program.arrayForceSlots] at hfs
        | @cons s0 ss0 A0 As0 hs0 hss0 =>
          cases op <;> simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at hfs
          case set =>
            cases hss0 with
            | nil => cases hfs
            | @cons s1 ss1 A1 As1 hs1 hss1 =>
              cases hss1 with
              | nil => cases hfs
              | @cons s2 ss2 A2 As2 hs2 hss2 =>
                cases hss2 with
                | nil => cases hfs
                | @cons s3 ss3 A3 As3 hs3 hss3 =>
                  cases hss3 with
                  | nil => cases hfs
                  | @cons s4 ss4 A4 As4 hs4 hss4 =>
                    cases hss4 with
                    | cons => cases hfs
                    | nil =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hfs
                      obtain ⟨rfl, rfl⟩ := hfs
                      exact ⟨A0, [A1, A2, A3], hs0, .cons hs1 (.cons hs2 (.cons hs3 .nil)),
                        by simp [ArrayForceAs]⟩
          case toLimbs | ofLimbs =>
            cases hss0 with
            | cons => simp at hfs
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfs
              obtain ⟨rfl, rfl⟩ := hfs
              exact ⟨_, [A0], .val .irrNone, .cons hs0 .nil, by simp [ArrayForceAs]⟩
          case getInternal =>
            cases hss0 with
            | nil => cases hfs
            | @cons s1 ss1 A1 As1 hs1 hss1 =>
              cases hss1 with
              | nil => cases hfs
              | @cons s2 ss2 A2 As2 hs2 hss2 =>
                cases hss2 with
                | nil => cases hfs
                | @cons s3 ss3 A3 As3 hs3 hss3 =>
                  cases hss3 with
                  | cons => cases hfs
                  | nil =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hfs
                    obtain ⟨rfl, rfl⟩ := hfs
                    exact ⟨A0, [A1, A2], hs0, .cons hs1 (.cons hs2 .nil),
                      by simp [ArrayForceAs]⟩
          all_goals
            obtain ⟨rfl, rfl⟩ := hfs
            exact ⟨A0, As0, hs0, hss0, by simp [ArrayForceAs]⟩
      obtain ⟨A, toForceAs, -, htf, hAs⟩ := hsplit
      rcases Result.bind_eq_trap_iff.mp hrun with h1 | ⟨vs, hvs, h2⟩
      · exact hfa _ _ htf h1
      · exact hO.arrays c op thm hSc hres ls φ ci ρ σ R sα A As toForceAs vs hlv hfind hlps hfit
          ((hAll k).forceAll _ _ _ hvs htf).lax hAs h2
  | @limb _ op _ _ _ _ _ _ _ _ _ =>
    -- F6l
    rw [IxCC.Src.fire_limb] at hrun
    cases hfs : Program.limbForceSlots op args with
    | none => rw [hfs] at hrun; exact absurd hrun (by simp)
    | some toForce =>
      rw [hfs] at hrun
      have hsplit : ∃ toForceAs, RelSlotsS strict M p κ lpsOf S Ok toForce toForceAs ∧
          LimbForceAs op As toForceAs := by
        cases op <;> simp only [Program.limbForceSlots, Option.some.injEq] at hfs
        case divWide64 =>
          cases hargs with
          | nil => cases hfs
          | @cons s1 ss1 A1 As1 hs1 hss1 =>
            cases hss1 with
            | nil => cases hfs
            | @cons s2 ss2 A2 As2 hs2 hss2 =>
              cases hss2 with
              | nil => cases hfs
              | @cons s3 ss3 A3 As3 hs3 hss3 =>
                cases hss3 with
                | nil => cases hfs
                | @cons s4 ss4 A4 As4 hs4 hss4 =>
                  cases hss4 with
                  | cons => cases hfs
                  | nil =>
                    simp only [Option.some.injEq] at hfs
                    subst hfs
                    exact ⟨[A1, A2, A3], .cons hs1 (.cons hs2 (.cons hs3 .nil)),
                      by simp [LimbForceAs]⟩
        all_goals
          subst hfs
          exact ⟨As, hargs, by simp [LimbForceAs]⟩
      obtain ⟨toForceAs, htf, -⟩ := hsplit
      rcases Result.bind_eq_trap_iff.mp hrun with h1 | ⟨_, _, h2⟩
      · exact hfa _ _ htf h1
      · exact limbValue_ne_trap _ _ h2

/-- **E1–E8 never trap, by induction on `Runs`, given the two `let` forms whose value `Runs` does
not relate where SrcEval evaluates it.** A relevant dead `let` (`zcopy b e = none`) has no kernel
term for its value, so nothing about the value is known (`hDead` asks that it never traps); a
relevant closure-captured `let` relates its value only in the λ's context `A :: Γ`, so the value is
reached from the `let`'s own context only through a member of `A`'s set (`hClo`, at `letClo` and
`letCloDen`). Every other trap is a sub-result's, at this clock.
At strict, `RunsS` itself gives both: the dead value is inert (`eval_inert_ne_trap`) and the λ's domain
is inhabited; the premises are asked only when lax. -/
theorem eval_stepNTS (H : FundHypsKS strict M p κ lpsOf S Ok) {k : Nat}
    (hforce : ForceNTS strict M p κ lpsOf S Ok k) (happly : ApplyNTS strict M p κ lpsOf S Ok k)
    (hec : EvalConstNT p lpsOf S Ok k) (hDead : strict = false → DeadLetsNT M p κ lpsOf S Ok k)
    (hClo : strict = false → CloLetsInhabited M κ Ok) : EvalNTS strict M p κ lpsOf S Ok k := by
  have hEv := (allPK H k).eval
  intro lps ls φ σ Γ t e hruns
  induction hruns with
  | @var σ Γ i e hσ =>
    intro ρ ρk _ _ henv _
    rw [IxCC.Src.eval_var]
    obtain ⟨s, X, hs, -, hrel⟩ := relEnv_get henv hσ
    rw [hs]
    exact hforce s X hrel
  | @letRel σ Γ nonDep m r ty v b e v' hr _ hv _ ihv ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    intro htrap
    rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨x, hx, hb⟩
    · exact ihv ρ ρk (termIn_let_val hcs) hlv henv hctx h
    · obtain ⟨Y, hY, hrelY⟩ := hEv _ _ _ _ _ _ _ hv ρ ρk x (termIn_let_val hcs) hlv henv hctx hx
      exact ihb (.val x :: ρ) ρk (termIn_let_body hcs) hlv (.some (.val hrelY) hY henv) hctx hb
  | @letIrr σ Γ nonDep m r ty v b e v' hr _ htc hdv _ ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    simp only [hr, ↓reduceIte]
    obtain ⟨Y, hY⟩ := hdv ρk hctx
    exact ihb _ ρk (termIn_let_body hcs) hlv (.some (.val (.irr hlv henv htc hY)) hY henv) hctx
  | @letDead σ Γ nonDep m r ty v b e hz hb hin ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    split
    · exact ihb _ ρk (termIn_let_body hcs) hlv (.none henv) hctx
    · rename_i hi
      have hi' : r.irrAt ls = false := by simpa using hi
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨x, _, hb'⟩
      · cases strict with
        | true => exact eval_inert_ne_trap (hin rfl hi') h
        | false => exact hDead rfl _ _ _ _ _ _ _ _ _ _ _ _ ρ ρk hz hb hi' hcs hlv henv hctx h
      · exact ihb _ ρk (termIn_let_body hcs) hlv (.none henv) hctx hb'
  | @letDeadRun σ Γ nonDep m r ty v b e _ _ _ _ ihv ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    split
    · exact ihb _ ρk (termIn_let_body hcs) hlv (.none henv) hctx
    · rename_i hi
      have hi' : r.irrAt ls = false := by simpa using hi
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨x, _, hb'⟩
      · exact ihv hi' ρ ρk (termIn_let_val hcs) hlv henv hctx h
      · exact ihb _ ρk (termIn_let_body hcs) hlv (.none henv) hctx hb'
  | @letClo σ Γ nonDep m r ty v bz d body A b' v' mb hsub hrv hiv hlam hin ihv _ =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    have hctx' : ∀ (XA x : V), Denotes M.cval env φ ρk A XA → x ∈ˢ XA →
        CtxSat M φ (A :: Γ) (push x ρk) := fun XA x hA hx =>
      .cons (by rw [push_tail]; exact hctx) (by rw [push_tail]; exact hA) hx
    cases hr : r.irrAt ls with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨_, _, hb⟩
      · obtain ⟨XA, x, hA, hx⟩ : ∃ XA x, Denotes M.cval env φ ρk A XA ∧ x ∈ˢ XA := by
          cases strict with
          | true => exact hin rfl hr ρk hctx
          | false =>
            exact hClo rfl _ _ _ σ Γ nonDep m r ty v bz d body A b' mb ρk
              (.letClo hsub hrv hiv hlam hin) hr hctx
        exact ihv hr ρ (push x ρk) (termIn_let_val hcs) hlv (relEnv_liftAll x henv)
          (hctx' XA x hA hx) h
      · rw [IxCC.Src.eval_lam] at hb
        cases hb
    | true =>
      simp only [↓reduceIte]
      rw [IxCC.Src.eval_lam]
      simp
  | @letWit σ Γ nonDep m r ty v b e v' Δ _ hext hrv hiv _ ihv ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    obtain ⟨ρ', hctx', hk⟩ := hext ρk hctx
    have henv' := relEnv_liftN hk henv
    have hdown : ∀ Y, Denotes M.cval env φ ρ' (v'.liftLooseBVars Δ.length 0) Y →
        Denotes M.cval env φ ρk v' Y := fun Y h => by
      have hsk : skipEnv ρ' Δ.length 0 = ρk := funext fun i => by simp [skipEnv, hk]
      rw [den_lift Δ.length v' 0 ρ' Y, hsk] at h
      exact h
    cases hr : r.irrAt ls with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨x, hx, hb⟩
      · exact ihv hr ρ ρ' (termIn_let_val hcs) hlv henv' hctx' h
      · obtain ⟨Y, hY, hrelY⟩ :=
          hEv _ _ _ _ _ _ _ (hrv hr) ρ ρ' x (termIn_let_val hcs) hlv henv' hctx' hx
        exact ihb (.val x :: ρ) ρk (termIn_let_body hcs) hlv
          (.some (.val hrelY) (hdown Y hY) henv) hctx hb
    | true =>
      simp only [↓reduceIte]
      obtain ⟨htc, hdv⟩ := hiv hr
      obtain ⟨Y, hY⟩ := hdv ρ' hctx'
      exact ihb _ ρk (termIn_let_body hcs) hlv
        (.some (.val (.irr hlv henv' htc hY)) (hdown Y hY) henv) hctx
  | @appDen σ Γ f a m r f' a' hf ha _ hsite ihf iha =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_app]
    intro htrap
    rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨fv, hfv, hrest⟩
    · exact ihf ρ ρk (termIn_app_left hcs) hlv henv hctx h
    obtain ⟨F, hF, hrelF⟩ := hEv _ _ _ _ _ _ _ hf ρ ρk fv (termIn_app_left hcs) hlv henv hctx hfv
    obtain ⟨F', Xa, vv, A, B, hF', hXa, hvv, hFm, hXaA⟩ := hsite ρk hctx
    rw [Denotes_functional hF' hF] at hFm
    split at hrest
    · exact happly fv _ F Xa vv A B hrelF (.val (.irrDen hXa)) hvv hFm hXaA hrest
    · rename_i hi
      have hi' : r.irrAt ls = false := by simpa using hi
      cases m with
      | strict =>
        rcases Result.bind_eq_trap_iff.mp hrest with h | ⟨x, hx, hap⟩
        · exact iha hi' ρ ρk (termIn_app_right hcs) hlv henv hctx h
        · obtain ⟨Xa', hXa', hrelx⟩ :=
            hEv _ _ _ _ _ _ _ (ha hi') ρ ρk x (termIn_app_right hcs) hlv henv hctx hx
          obtain rfl := Denotes_functional hXa hXa'
          exact happly fv _ F Xa vv A B hrelF (.val hrelx) hvv hFm hXaA hap
      | byName =>
        exact happly fv _ F Xa vv A B hrelF
          (.name hlv henv hctx (ha hi') (termIn_app_right hcs) hXa) hvv hFm hXaA hrest
  | @lamDen σ Γ b d body d' body' mb _ _ _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_lam]
    simp
  | @piDen σ Γ b d c d' c' mb _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_pi]
    simp
  | @letIrrDen σ Γ nonDep m r ty v b e v' hr _ hdv _ ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    simp only [hr, ↓reduceIte]
    obtain ⟨Y, hY⟩ := hdv ρk hctx
    exact ihb _ ρk (termIn_let_body hcs) hlv (.some (.val (.irrDen hY)) hY henv) hctx
  | @letCloDen σ Γ nonDep m r ty v bz d body A b' v' mb hsub hrv hlam hin ihv _ =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    have hctx' : ∀ (XA x : V), Denotes M.cval env φ ρk A XA → x ∈ˢ XA →
        CtxSat M φ (A :: Γ) (push x ρk) := fun XA x hA hx =>
      .cons (by rw [push_tail]; exact hctx) (by rw [push_tail]; exact hA) hx
    cases hr : r.irrAt ls with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨_, _, hb⟩
      · obtain ⟨XA, x, hA, hx⟩ : ∃ XA x, Denotes M.cval env φ ρk A XA ∧ x ∈ˢ XA := by
          cases strict with
          | true => exact hin rfl hr ρk hctx
          | false =>
            exact hClo rfl _ _ _ σ Γ nonDep m r ty v bz d body A b' mb ρk
              (.letCloDen hsub hrv hlam hin) hr hctx
        exact ihv hr ρ (push x ρk) (termIn_let_val hcs) hlv (relEnv_liftAll x henv)
          (hctx' XA x hA hx) h
      · rw [IxCC.Src.eval_lam] at hb
        cases hb
    | true =>
      simp only [↓reduceIte]
      rw [IxCC.Src.eval_lam]
      simp
  | @letWitDen σ Γ nonDep m r ty v b e v' Δ _ hext hrv hiv _ ihv ihb =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_letE]
    obtain ⟨ρ', hctx', hk⟩ := hext ρk hctx
    have henv' := relEnv_liftN hk henv
    have hdown : ∀ Y, Denotes M.cval env φ ρ' (v'.liftLooseBVars Δ.length 0) Y →
        Denotes M.cval env φ ρk v' Y := fun Y h => by
      have hsk : skipEnv ρ' Δ.length 0 = ρk := funext fun i => by simp [skipEnv, hk]
      rw [den_lift Δ.length v' 0 ρ' Y, hsk] at h
      exact h
    cases hr : r.irrAt ls with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro htrap
      rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨x, hx, hb⟩
      · exact ihv hr ρ ρ' (termIn_let_val hcs) hlv henv' hctx' h
      · obtain ⟨Y, hY, hrelY⟩ :=
          hEv _ _ _ _ _ _ _ (hrv hr) ρ ρ' x (termIn_let_val hcs) hlv henv' hctx' hx
        exact ihb (.val x :: ρ) ρk (termIn_let_body hcs) hlv
          (.some (.val hrelY) (hdown Y hY) henv) hctx hb
    | true =>
      simp only [↓reduceIte]
      obtain ⟨Y, hY⟩ := hiv hr ρ' hctx'
      exact ihb _ ρk (termIn_let_body hcs) hlv
        (.some (.val (.irrDen hY)) (hdown Y hY) henv) hctx
  | @sort σ Γ u l _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_sort]
    simp
  | @const σ Γ c us ls' htc hok hden =>
    intro ρ ρk hcs hlv _ hctx
    rw [IxCC.Src.eval_const]
    have hSc := termIn_const hcs
    obtain ⟨ci, hfind, hlps⟩ := H.faith.stored c hSc
    obtain ⟨X, hX⟩ := hden ρk hctx
    cases hX with
    | const hf hlen =>
      rw [hfind] at hf
      cases hf
      cases htc with
      | const hlen' hcorr =>
        exact hec _ c _ hSc hok
          (lvAt_inst hlv (H.faith.nodup c hSc) hlen' (hlen.trans (congrArg List.length hlps)) hcorr)
  | @natLit σ Γ n _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_natLit]
    simp
  | @strLit σ Γ s _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_strLit]
    simp
  | @app σ Γ f a m r f' a' hf ha hirr hsite ihf iha =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_app]
    intro htrap
    rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨fv, hfv, hrest⟩
    · exact ihf ρ ρk (termIn_app_left hcs) hlv henv hctx h
    obtain ⟨F, hF, hrelF⟩ := hEv _ _ _ _ _ _ _ hf ρ ρk fv (termIn_app_left hcs) hlv henv hctx hfv
    obtain ⟨F', Xa, vv, A, B, hF', hXa, hvv, hFm, hXaA⟩ := hsite ρk hctx
    rw [Denotes_functional hF' hF] at hFm
    split at hrest
    · rename_i hi
      exact happly fv _ F Xa vv A B hrelF (.val (.irr hlv henv (hirr hi).1 hXa)) hvv hFm hXaA
        hrest
    · rename_i hi
      have hi' : r.irrAt ls = false := by simpa using hi
      cases m with
      | strict =>
        rcases Result.bind_eq_trap_iff.mp hrest with h | ⟨x, hx, hap⟩
        · exact iha hi' ρ ρk (termIn_app_right hcs) hlv henv hctx h
        · obtain ⟨Xa', hXa', hrelx⟩ :=
            hEv _ _ _ _ _ _ _ (ha hi') ρ ρk x (termIn_app_right hcs) hlv henv hctx hx
          obtain rfl := Denotes_functional hXa hXa'
          exact happly fv _ F Xa vv A B hrelF (.val hrelx) hvv hFm hXaA hap
      | byName =>
        exact happly fv _ F Xa vv A B hrelF
          (.name hlv henv hctx (ha hi') (termIn_app_right hcs) hXa) hvv hFm hXaA hrest
  | @lam σ Γ b d body d' body' mb _ _ _ _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_lam]
    simp
  | @pi σ Γ b d c d' c' mb _ _ =>
    intro ρ ρk _ _ _ _
    rw [IxCC.Src.eval_pi]
    simp
  | @proj σ Γ s i e e' _ _ ihe =>
    intro ρ ρk hcs hlv henv hctx
    rw [IxCC.Src.eval_proj]
    intro htrap
    obtain ⟨_, hcse⟩ := termIn_proj hcs
    rcases Result.bind_eq_trap_iff.mp htrap with h | ⟨_, _, h⟩
    · exact ihe ρ ρk hcse hlv henv hctx h
    · exact projectField_ne_trap _ _ _ h

/-- `eval_stepNTS` lax, with the two `let` premises. -/
theorem eval_stepNT_of (H : FundHypsK M p κ lpsOf S Ok) {k : Nat}
    (hforce : ForceNT M p κ lpsOf S Ok k) (happly : ApplyNT M p κ lpsOf S Ok k)
    (hec : EvalConstNT p lpsOf S Ok k) (hDead : DeadLetsNT M p κ lpsOf S Ok k)
    (hClo : CloLetsInhabited M κ Ok) : EvalNT M p κ lpsOf S Ok k :=
  eval_stepNTS H hforce happly hec (fun _ => hDead) (fun _ => hClo)

/-- **The no-trap induction with the two unrelated `let` values as premises**: under `FundHypsK`
and `TrapOrigins`, all eight statements at every clock, given that relevant dead `let` values never
trap (`DeadLetsNT`) and relevant closure-captured `let`s have inhabited λ domains
(`CloLetsInhabited`). `Runs` as it stands does not give either; they are not discharged here. -/
theorem noTrapK_of_lets (H : FundHypsK M p κ lpsOf S Ok) (hO : TrapOrigins M p κ lpsOf S Ok)
    (hDead : ∀ k, DeadLetsNT M p κ lpsOf S Ok k) (hClo : CloLetsInhabited M κ Ok) :
    ∀ k, NoTrapP M p κ lpsOf S Ok k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hAll := allPK H k
    have hforce := force_stepNT ih
    have hforceAll := forceAll_stepNT hforce hAll.force
    have hfire := fire_stepNT H hO ih hforceAll
    have hhv := headValue_stepNT hfire
    have happly := apply_stepNT H ih hfire
    have happlyAll := applyAll_stepNT happly hAll.apply
    have hec := evalConst_stepNT H ih hhv
    have heval := eval_stepNT_of H hforce happly hec (hDead k) hClo
    exact ⟨hforce, hforceAll, hfire, hhv, happly, happlyAll, hec, heval⟩

/-- **SrcEval never traps at strict**: under `FundHypsKS true` and `TrapOrigins` (the A1 and A2
checks), all eight no-trap statements at every clock, with no premise on `let`s: `RunsS true`
asks of a relevant dead `let` an inert value and of a relevant closure-capture `let` an inhabited
λ domain. -/
theorem noTrapK (H : FundHypsKS true M p κ lpsOf S Ok) (hO : TrapOrigins M p κ lpsOf S Ok) :
    ∀ k, NoTrapPS true M p κ lpsOf S Ok k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hAll := allPK H k
    have hforce := force_stepNT ih
    have hforceAll := forceAll_stepNT hforce hAll.force
    have hfire := fire_stepNT H hO ih hforceAll
    have hhv := headValue_stepNT hfire
    have happly := apply_stepNT H ih hfire
    have happlyAll := applyAll_stepNT happly hAll.apply
    have hec := evalConst_stepNT H ih hhv
    have heval := eval_stepNTS H hforce happly hec (fun h => nomatch h) (fun h => nomatch h)
    exact ⟨hforce, hforceAll, hfire, hhv, happly, happlyAll, hec, heval⟩

/-- **A term with a strict derivation never traps**, at every clock, in an environment related at
strict. -/
theorem noTrap_term (H : FundHypsKS true M p κ lpsOf S Ok) (hO : TrapOrigins M p κ lpsOf S Ok)
    {lps : List Nat} {ls : Levels} {φ : LevelParam → Nat} {σ : Sig} {Γ : List KExpr} {t : Term}
    {e : KExpr} {ρ : IxCC.Src.Env} {ρk : BVarIdx → V}
    (hruns : RunsS true M κ Ok lps ls φ σ Γ t e) (hcs : TermIn p S t) (hlv : LvAt φ lps ls)
    (henv : RelEnvS true M p κ lpsOf S Ok φ ρ σ ρk) (hctx : CtxSat M φ Γ ρk) :
    ∀ k, IxCC.Src.eval p k ls ρ t ≠ .trap :=
  fun k => (noTrapK H hO k).eval lps ls φ σ Γ t e hruns ρ ρk hcs hlv henv hctx

/-- **A constant never traps** at an instance `Ok` admits, at every clock. -/
theorem noTrap_const (H : FundHypsKS true M p κ lpsOf S Ok) (hO : TrapOrigins M p κ lpsOf S Ok)
    {ls : Levels} {c : CId} {φ : LevelParam → Nat} (hSc : S c) (hOk : Ok c ls)
    (hlv : LvAt φ (lpsOf c) ls) : ∀ k, IxCC.Src.evalConst p k ls c ≠ .trap :=
  fun k => (noTrapK H hO k).evalConst ls c φ hSc hOk hlv


end NoTrap

end IxCC.Grounding
