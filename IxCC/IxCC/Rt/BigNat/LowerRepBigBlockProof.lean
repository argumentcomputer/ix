import IxCC.Rt.BigNat.LowerRepBigInstrProof
import IxCC.Rt.Proof.SwitchSim
import IxCC.Rt.Proof.StepTerm
import IxCC.Rt.Proof.LayoutFun

/-! # Block, Edge, Switch, Terminator & Function Layout Proofs for `lowerRepBig`

Proves block- and function-level lowering properties for `IxCC.Rt.BigNat.LowerBig`
when `rc.enabled = false`:

1. Pure operand simulation (`pureOperandAtRepBig_sim`, `pureOperandsAtRepsBig_sim`).
2. Edge lowering monotonicity, trampoline representation (`EdgeOkRepBig`), and
   complete edge transfer (`edgeRepBig_complete`) with zero `.natOverflow`.
3. Arbitrary-precision `Nat` and tag switch simulation (`switchRepBig_sim`).
4. Fused strict raw-64 comparison switch simulation (`fusedSwitchRepBig_sim`) and
   terminator monotonicity (`termRepBig_grows`).
5. Remainder-of-block decomposition (`restActRepBig`, `restActRepBig_body`,
   `restActRepBig_cons_single`, `restActRepBig_cons_limbPair`, `restActRepBig_grows`)
   and function-level chunk layout (`LoweredRepBig`, `functionRawRepBig_lowered`). -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Src (NatMap Width WordOp)
open IxCC.X86 (Memory)

/-! ## Section 1: Pure Operand Simulation (`pureOperandAtRepBig`, `pureOperandsAtRepsBig`) -/

/-- Zero-step simulation of `pureOperandBig` when it returns `some la`. -/
theorem pureOperandBig_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup : Nat}
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {b lim : Word}
    {a : Fir.Arg} {la : Lir.Arg} {v : Own.RVal}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hpure : pureOperandBig f sc bc a = .ok (some la))
    (ha : Own.evalArg ρ a = some v)
    (hvar : ∀ y, a = .var y → ¬ D y ∧ fc.varRep y = .tobj) :
    ∃ w, la.eval ρl = some w ∧ RepValBig T Pw ctx b lim mem .tobj v w := by
  cases a with
  | var y =>
    simp only [pureOperandBig, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
    subst hpure
    simp only [Own.evalArg] at ha
    obtain ⟨hyD, hyRep⟩ := hvar y rfl
    obtain ⟨w, hw, hrep⟩ := hρ.val ha hyD
    rw [hyRep] at hrep
    exact ⟨w, by simp [Lir.Arg.eval, hw], hrep⟩
  | erased =>
    simp only [pureOperandBig, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
    subst hpure
    simp only [Own.evalArg, Option.some.injEq] at ha
    subst ha
    exact ⟨erasedWord, rfl, rfl⟩
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at ha
      subst ha
      simp only [pureOperandBig] at hpure
      split at hpure
      · rename_i hlt
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
        subst hpure
        refine ⟨UInt64.ofNat (2 * n + 1), rfl, ?_⟩
        show SafeNatVal ctx b lim mem n (UInt64.ofNat (2 * n + 1))
        exact SafeNatVal.small (natWord_of_lt hlt)
      · rename_i hge
        cases hlu : bc.rodataAddrs.lookup n with
        | some addr =>
          simp only [hlu, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
          subst hpure
          exact ⟨addr, rfl, henv.rodataNat_ok mem b lim n addr hb hlu (Nat.le_of_not_lt hge)⟩
        | none =>
          simp only [hlu] at hpure
          split at hpure
          · simp [pure, Except.pure] at hpure
          · simp [throw, throwThe, MonadExceptOf.throw] at hpure
    | str s =>
      simp only [Own.evalArg, Option.some.injEq] at ha
      subst ha
      simp only [pureOperandBig] at hpure
      cases hlu : sc.rodataAddrs.lookup s with
      | some addr =>
        simp only [hlu, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
        subst hpure
        exact ⟨addr, rfl, henv.rodataStr_ok s addr hlu⟩
      | none =>
        simp only [hlu] at hpure
        split at hpure
        · simp [pure, Except.pure] at hpure
        · simp [throw, throwThe, MonadExceptOf.throw] at hpure

/-- Zero-step simulation of `pureOperandAtRepBig` when it returns `some la`. -/
theorem pureOperandAtRepBig_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup : Nat}
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {b lim : Word}
    {a : Fir.Arg} {expected : Fir.Rep} {la : Lir.Arg} {v : Own.RVal}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hpure : pureOperandAtRepBig f fc a expected sc bc = .ok (some la))
    (ha : Own.evalArg ρ a = some v)
    (hcompat : ArgCompatRep fc a expected)
    (hvar : ∀ y, a = .var y → ¬ D y)
    (hvalWord : expected = .word → (∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (v = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) :
    ∃ w, la.eval ρl = some w ∧ RepValBig T Pw ctx b lim mem expected v w := by
  cases expected with
  | erased =>
    simp only [pureOperandAtRepBig, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
    subst hpure
    exact ⟨erasedWord, rfl, trivial⟩
  | word =>
    cases a with
    | var y =>
      simp only [pureOperandAtRepBig] at hpure
      split at hpure
      · rename_i hyw
        simp only [beq_iff_eq] at hyw
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
        subst hpure
        simp only [Own.evalArg] at ha
        obtain ⟨w, hw, hrep⟩ := hρ.val ha (hvar y rfl)
        rw [hyw] at hrep
        exact ⟨w, by simp [Lir.Arg.eval, hw], hrep⟩
      · simp [pure, Except.pure] at hpure
    | lit l =>
      cases l with
      | nat n =>
        simp only [pureOperandAtRepBig, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
        subst hpure
        simp only [Own.evalArg, Option.some.injEq] at ha
        subst ha
        rcases hvalWord rfl with ⟨n', hnEq, hnLt⟩ | ⟨hbad, -⟩
        · simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hnEq
          subst hnEq
          refine ⟨UInt64.ofNat (n % 2 ^ 64), rfl, ?_⟩
          refine ⟨hnLt, ?_⟩
          simp [Nat.mod_eq_of_lt hnLt]
        · cases hbad
      | str s =>
        simp [pureOperandAtRepBig, throw, throwThe, MonadExceptOf.throw] at hpure
    | erased =>
      simp only [pureOperandAtRepBig, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
      subst hpure
      simp only [Own.evalArg, Option.some.injEq] at ha
      subst ha
      exact ⟨0, rfl, rfl⟩
  | tobj =>
    cases a with
    | var y =>
      simp only [pureOperandAtRepBig] at hpure
      split at hpure
      · simp [pure, Except.pure] at hpure
      · rename_i hyne
        simp only [beq_iff_eq] at hyne
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
        subst hpure
        simp only [Own.evalArg] at ha
        obtain ⟨w, hw, hrep⟩ := hρ.val ha (hvar y rfl)
        simp only [ArgCompatRep] at hcompat
        cases hry : fc.varRep y with
        | word => exact absurd hry hyne
        | tobj => rw [hry] at hrep; exact ⟨w, by simp [Lir.Arg.eval, hw], hrep⟩
        | obj => rw [hry] at hcompat; rcases hcompat with h | h <;> cases h
        | erased => rw [hry] at hcompat; rcases hcompat with h | h <;> cases h
    | lit l =>
      simp only [pureOperandAtRepBig] at hpure
      exact pureOperandBig_sim henv hb hρ hpure ha (fun y h => by cases h)
    | erased =>
      simp only [pureOperandAtRepBig] at hpure
      exact pureOperandBig_sim henv hb hρ hpure ha (fun y h => by cases h)
  | obj =>
    cases a with
    | var y =>
      simp only [pureOperandAtRepBig] at hpure
      split at hpure
      · simp [pure, Except.pure] at hpure
      · rename_i hyne
        simp only [beq_iff_eq] at hyne
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
        subst hpure
        simp only [Own.evalArg] at ha
        obtain ⟨w, hw, hrep⟩ := hρ.val ha (hvar y rfl)
        simp only [ArgCompatRep] at hcompat
        cases hry : fc.varRep y with
        | word => exact absurd hry hyne
        | tobj => rw [hry] at hrep; exact ⟨w, by simp [Lir.Arg.eval, hw], hrep.tobj_to_obj⟩
        | obj => rw [hry] at hrep; exact ⟨w, by simp [Lir.Arg.eval, hw], hrep⟩
        | erased => exact absurd hry hcompat
    | lit l =>
      simp only [pureOperandAtRepBig] at hpure
      obtain ⟨w, hw, hrep⟩ := pureOperandBig_sim henv hb hρ hpure ha (fun y h => by cases h)
      exact ⟨w, hw, hrep.tobj_to_obj⟩
    | erased =>
      simp only [pureOperandAtRepBig] at hpure
      obtain ⟨w, hw, hrep⟩ := pureOperandBig_sim henv hb hρ hpure ha (fun y h => by cases h)
      exact ⟨w, hw, hrep.tobj_to_obj⟩

/-- Zero-step simulation of `pureOperandsAtRepsBig` when it returns `some las`. -/
theorem pureOperandsAtRepsBig_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup : Nat}
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {b lim : Word}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl) :
    ∀ {as : List Fir.Arg} {rs : List Fir.Rep} {las : List Lir.Arg} {vs : List Own.RVal},
      pureOperandsAtRepsBig f fc as rs sc bc = .ok (some las) →
      Own.evalArgs ρ as = some vs →
      (∀ i a, as[i]? = some a → ArgCompatRep fc a (rs.getD i .tobj)) →
      (∀ a ∈ as, ∀ y, a = .var y → ¬ D y) →
      (∀ i a v, as[i]? = some a → vs[i]? = some v → rs.getD i .tobj = .word →
        (∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64) ∨
        (v = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) →
      ∃ ws, Lir.evalArgs ρl las = some ws ∧ ws.length = vs.length ∧
        ∀ i v w, vs[i]? = some v → ws[i]? = some w →
          RepValBig T Pw ctx b lim mem (rs.getD i .tobj) v w
  | [], rs, las, vs, hpure, hvs, _, _, _ => by
    simp only [pureOperandsAtRepsBig, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
    subst hpure
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    exact ⟨[], rfl, rfl, fun i v w hv => by simp at hv⟩
  | a :: as, rs, las, vs, hpure, hvs, hcompat, hvars, hvalWord => by
    simp only [pureOperandsAtRepsBig, bind, Except.bind] at hpure
    cases h1 : pureOperandAtRepBig f fc a (rs.headD .tobj) sc bc with
    | error e => rw [h1] at hpure; cases hpure
    | ok o1 =>
      cases o1 with
      | none => rw [h1] at hpure; cases hpure
      | some la =>
        rw [h1] at hpure; dsimp only at hpure
        cases h2 : pureOperandsAtRepsBig f fc as rs.tail sc bc with
        | error e => rw [h2] at hpure; cases hpure
        | ok o2 =>
          cases o2 with
          | none => rw [h2] at hpure; cases hpure
          | some las' =>
            rw [h2] at hpure
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hpure
            subst hpure
            simp only [Own.evalArgs] at hvs
            cases ha : Own.evalArg ρ a with
            | none => simp [ha] at hvs
            | some v =>
              cases hrest : Own.evalArgs ρ as with
              | none => simp [ha, hrest] at hvs
              | some vs' =>
                simp only [ha, hrest, Option.some.injEq] at hvs
                subst hvs
                have hhd : rs.headD .tobj = rs.getD 0 .tobj := by
                  cases rs <;> rfl
                have htl : ∀ i, rs.tail.getD i .tobj = rs.getD (i + 1) .tobj := by
                  intro i; cases rs <;> simp [List.getD]
                rw [hhd] at h1
                obtain ⟨w, hw, hrep⟩ := pureOperandAtRepBig_sim henv hb hρ h1 ha
                  (hcompat 0 a rfl) (hvars a (by simp)) (hvalWord 0 a v rfl rfl)
                obtain ⟨ws', hws', hlen', hrep'⟩ := pureOperandsAtRepsBig_sim henv hb hρ h2 hrest
                  (fun i a' ha' => by rw [htl i]; exact hcompat (i + 1) a' (by simpa using ha'))
                  (fun a' ha' => hvars a' (by simp [ha']))
                  (fun i a' v' ha' hv' hrw => by
                    rw [htl i] at hrw
                    exact hvalWord (i + 1) a' v' (by simpa using ha') (by simpa using hv') hrw)
                refine ⟨w :: ws', ?_, by simp [hlen'], ?_⟩
                · simp [Lir.evalArgs_cons, hw, hws']
                · intro i v' w' hv' hw'
                  cases i with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv' hw'
                    subst hv'; subst hw'; exact hrep
                  | succ j =>
                    simp only [List.getElem?_cons_succ] at hv' hw'
                    rw [← htl j]
                    exact hrep' j v' w' hv' hw'

/-! ## Section 2: `edgeRepBig` Monotonicity, Trampoline Invariant & Completion -/

/-- When `rc.enabled = false`, `edgeIncVars` is empty. -/
theorem edgeIncVars_disabled (fc : Fir.Rep.FunCert) {rc : RcCtx} (hrc : rc.enabled = false)
    (e : Cfg.Edge) : edgeIncVars fc rc e = [] := by
  simp [edgeIncVars, hrc]

/-- When `rc.enabled = false`, `edgeRepBig` produces either a direct pure edge to `e.target`
or a trampoline chunk at label `tramp` that evaluates `operandsAtRepsBig` and jumps to `e.target`. -/
def EdgeOkRepBig (C : List PBlock) (f : FunId) (fc : Fir.Rep.FunCert)
    (blockReps : NatMap (List Fir.Rep)) (sc : StrCtx) (bc : BigNatLitCtx)
    (sup : Nat) (e : Cfg.Edge) (pe : PEdge) : Prop :=
  let targetReps := blockReps.getD e.target (List.replicate e.args.length .tobj)
  (∃ las, pureOperandsAtRepsBig f fc e.args targetReps sc bc = .ok (some las) ∧
      pe = ⟨.blk e.target, las⟩) ∨
  (∃ tramp stT las stT',
      pe = loc tramp ∧
      stT.cur = tramp ∧ stT.params = [] ∧ stT.acc = [] ∧
      sup ≤ stT.fresh ∧ Labels stT ∧ Open stT ∧
      (operandsAtRepsBig f fc e.args targetReps sc bc).run stT = .ok (las, stT') ∧
      Ext C (closeSt stT' (.jump ⟨.blk e.target, las⟩)))

/-- State transition that keeps `cur ≥ lo` and leaves all `done` entries `< lo` unchanged. -/
structure Above (lo : Nat) (st st' : St) : Prop where
  curGe : lo ≤ st'.cur
  doneBelow : ∀ j, j < lo → st'.done.get? j = st.done.get? j

theorem Above.refl {lo : Nat} {st : St} (h : lo ≤ st.cur) : Above lo st st :=
  ⟨h, fun _ _ => rfl⟩

theorem Above.trans {lo : Nat} {st₁ st₂ st₃ : St} (h₁ : Above lo st₁ st₂) (h₂ : Above lo st₂ st₃) :
    Above lo st₁ st₃ :=
  ⟨h₂.curGe, fun j hj => (h₂.doneBelow j hj).trans (h₁.doneBelow j hj)⟩

/-- `AboveM act`: running `act` from any state with `Labels st`, `Open st`, and `lo ≤ st.cur`
keeps `cur ≥ lo` and preserves all `done` entries `< lo`. -/
def AboveM {α : Type} (act : M α) : Prop :=
  ∀ {lo : Nat} {st st' : St} {a : α},
    act.run st = .ok (a, st') → Labels st → Open st → lo ≤ st.cur → Above lo st st'

namespace AboveM

theorem of_pure {α : Type} (a : α) : AboveM (pure a : M α) := by
  intro lo st st' _ hr _ _ hlo
  simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  exact Above.refl hlo

theorem of_throw {α : Type} (e : Error) : AboveM (throw e : M α) := by
  intro lo st st' _ hr
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hr

theorem of_bind {α β : Type} {a : M α} {g : α → M β}
    (hs : SafeM a) (ha : AboveM a) (hg : ∀ x, AboveM (g x)) : AboveM (a >>= g) := by
  intro lo st st' b hr hl ho hlo
  obtain ⟨x, st₁, h₁, h₂⟩ := run_bind hr
  obtain ⟨-, hl₁, ho₁⟩ := hs h₁ hl ho
  have hab₁ := ha h₁ hl ho hlo
  have hab₂ := hg x h₂ hl₁ ho₁ hab₁.curGe
  exact hab₁.trans hab₂

theorem emit_above (s : Lir.Stmt) : AboveM (emit s) := by
  intro lo st st' _ hr _ _ hlo
  rw [emit_run] at hr; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr; subst hr
  exact ⟨hlo, fun _ _ => rfl⟩

theorem assign_above (x : VReg) (r : Lir.Rhs) : AboveM (assign x r) := emit_above _

theorem freshReg_above : AboveM freshReg := by
  intro lo st st' _ hr _ _ hlo
  rw [freshReg_run] at hr; simp only [Except.ok.injEq, Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  exact ⟨hlo, fun _ _ => rfl⟩

theorem temp_above (r : Lir.Rhs) : AboveM (temp r) :=
  of_bind SafeM.freshReg_safe freshReg_above fun v =>
    of_bind (SafeM.assign_safe v r) (assign_above v r) fun _ => of_pure (Lir.Arg.v v)

private theorem doneBelow_insAll {lo : Nat} {m : NatMap PBlock} {ks : List (Nat × PBlock)}
    (hks : ∀ p ∈ ks, lo ≤ p.1) :
    ∀ j, j < lo → (SafeM.insAll m ks).get? j = m.get? j := by
  induction ks with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro j hj
    simp only [SafeM.insAll, NatMap.get?_insert]
    have hne : j ≠ p.1 := by have := hks p (by simp); omega
    rw [ite_eq_right hne]
    exact ih (fun q hq => hks q (by simp [hq])) j hj

theorem check_above (res : Sem.Resource) (mk : PEdge → PEdge → PTerm) :
    AboveM (check res mk) := by
  intro lo st st' _ hr hl _ hlo
  simp only [check, coldBlock, newLabel, close, openAt, put, loc, StateT.run, bind, StateT.bind, pure,
    StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
    Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hr
  subst hr
  have hcur := hl.cur
  refine ⟨by dsimp only; omega, fun j hj => ?_⟩
  simp only [NatMap.get?_insert]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem promoteRaw64ToNatVal_above (x : VReg) (r : Lir.Arg) :
    AboveM (promoteRaw64ToNatVal x r) := by
  intro lo st st' _ hr hl _ hlo
  rw [promoteRaw64ToNatVal_run] at hr
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
  subst hr
  have hcur := hl.cur
  refine ⟨by simp only [promoteRaw64St]; omega, fun j hj => ?_⟩
  simp only [promoteRaw64St, NatMap.get?_insert]
  repeat rw [ite_eq_right (by omega)]

theorem box64_above (x : VReg) (r : Lir.Arg) : AboveM (box64 x r) := by
  unfold box64
  by_cases h : (r == .v x) = true
  · simp only [h, ↓reduceIte]
    exact of_bind (SafeM.temp_safe (.arg r)) (temp_above (.arg r)) fun r' =>
      of_bind (SafeM.assign_safe x _) (assign_above x _) fun _ =>
      of_bind SafeM.freshReg_safe freshReg_above fun e =>
      of_bind (SafeM.assign_safe e _) (assign_above e _) fun _ =>
      of_bind (SafeM.temp_safe _) (temp_above _) fun l =>
      of_bind (SafeM.check_safe .heap _) (check_above .heap _) fun _ =>
      of_bind (SafeM.emit_safe _) (emit_above _) fun _ =>
      of_bind (SafeM.emit_safe _) (emit_above _) fun _ =>
      of_bind (SafeM.emit_safe _) (emit_above _) fun _ =>
      emit_above _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact of_bind (SafeM.of_pure r) (of_pure r) fun r' =>
      of_bind (SafeM.assign_safe x _) (assign_above x _) fun _ =>
      of_bind SafeM.freshReg_safe freshReg_above fun e =>
      of_bind (SafeM.assign_safe e _) (assign_above e _) fun _ =>
      of_bind (SafeM.temp_safe _) (temp_above _) fun l =>
      of_bind (SafeM.check_safe .heap _) (check_above .heap _) fun _ =>
      of_bind (SafeM.emit_safe _) (emit_above _) fun _ =>
      of_bind (SafeM.emit_safe _) (emit_above _) fun _ =>
      of_bind (SafeM.emit_safe _) (emit_above _) fun _ =>
      emit_above _

theorem natValLow64_above (x : VReg) (a : Lir.Arg) : AboveM (natValLow64 x a) := by
  intro lo st st' _ hr hl ho hlo
  cases a with
  | imm w =>
    simp only [natValLow64] at hr
    exact assign_above x _ hr hl ho hlo
  | v y =>
    simp only [natValLow64, newLabel, close, openAt, freshReg, put, loc, StateT.run, bind,
      StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    have hcur := hl.cur
    refine ⟨by dsimp only; omega, fun j hj => ?_⟩
    simp only [NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]

theorem unbox64OrBigNat_above (x : VReg) (a : Lir.Arg) : AboveM (unbox64OrBigNat x a) := by
  intro lo st st' _ hr hl ho hlo
  cases a with
  | imm w =>
    simp only [unbox64OrBigNat] at hr
    exact assign_above x _ hr hl ho hlo
  | v y =>
    simp only [unbox64OrBigNat, newLabel, close, openAt, freshReg, put, loc, StateT.run, bind,
      StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    have hcur := hl.cur
    refine ⟨by dsimp only; omega, fun j hj => ?_⟩
    simp only [NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]

theorem operandBig_above (f : FunId) (sc : StrCtx) (bc : BigNatLitCtx) (a : Fir.Arg) :
    AboveM (operandBig f sc bc a) := by
  cases a with
  | var x => exact of_pure (Lir.Arg.v x)
  | erased => exact of_pure (Lir.Arg.imm erasedWord)
  | lit l =>
    cases l with
    | nat n =>
      unfold operandBig; dsimp only
      split
      · exact of_pure _
      · cases bc.rodataAddrs.lookup n with
        | some addr => exact of_pure _
        | none =>
          cases bc.litFns.lookup n with
          | none => exact of_throw _
          | some fnId =>
            exact of_bind SafeM.freshReg_safe freshReg_above fun r =>
              of_bind (SafeM.emit_safe _) (emit_above _) fun _ => of_pure (Lir.Arg.v r)
    | str s =>
      unfold operandBig; dsimp only
      cases sc.rodataAddrs.lookup s with
      | some addr => exact of_pure _
      | none =>
        cases sc.strFns.lookup s with
        | none => exact of_throw _
        | some fnId =>
          exact of_bind SafeM.freshReg_safe freshReg_above fun r =>
            of_bind (SafeM.emit_safe _) (emit_above _) fun _ => of_pure (Lir.Arg.v r)

theorem operandRaw64Big_above (f : FunId) (fc : Fir.Rep.FunCert) (a : Fir.Arg) :
    AboveM (operandRaw64Big f fc a) := by
  cases a with
  | var y =>
    unfold operandRaw64Big; dsimp only
    cases fc.varRep y with
    | word => exact of_pure (Lir.Arg.v y)
    | tobj =>
      exact of_bind SafeM.freshReg_safe freshReg_above fun r =>
        of_bind (SafeM.natValLow64_safe r _) (natValLow64_above r _) fun _ => of_pure (Lir.Arg.v r)
    | obj =>
      exact of_bind SafeM.freshReg_safe freshReg_above fun r =>
        of_bind (SafeM.unbox64OrBigNat_safe r _) (unbox64OrBigNat_above r _) fun _ => of_pure (Lir.Arg.v r)
    | erased => exact of_pure (Lir.Arg.v y)
  | lit l =>
    cases l with
    | nat _ => exact of_pure _
    | str _ => exact of_throw _
  | erased => exact of_pure _

theorem operandAtRepBig_above (f : FunId) (fc : Fir.Rep.FunCert) (a : Fir.Arg) (expected : Fir.Rep)
    (sc : StrCtx) (bc : BigNatLitCtx) :
    AboveM (operandAtRepBig f fc a expected sc bc) := by
  unfold operandAtRepBig
  cases expected with
  | erased => exact of_pure _
  | word => exact operandRaw64Big_above f fc a
  | tobj =>
    cases a with
    | var y =>
      dsimp only
      split
      · exact of_bind SafeM.freshReg_safe freshReg_above fun r =>
          of_bind (SafeM.promoteRaw64ToNatVal_safe r _) (promoteRaw64ToNatVal_above r _) fun _ => of_pure (Lir.Arg.v r)
      · exact of_pure (Lir.Arg.v y)
    | lit l => exact operandBig_above f sc bc (.lit l)
    | erased => exact operandBig_above f sc bc .erased
  | obj =>
    cases a with
    | var y =>
      dsimp only
      split
      · exact of_bind SafeM.freshReg_safe freshReg_above fun r =>
          of_bind (SafeM.box64_safe r _) (box64_above r _) fun _ => of_pure (Lir.Arg.v r)
      · exact of_pure (Lir.Arg.v y)
    | lit l =>
      cases l with
      | nat n =>
        dsimp only
        split
        · exact of_pure _
        · exact operandBig_above f sc bc (.lit (.nat n))
      | str s => exact operandBig_above f sc bc (.lit (.str s))
    | erased => exact operandBig_above f sc bc .erased

theorem operandsAtRepsBig_above (f : FunId) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) :
    ∀ (as : List Fir.Arg) (rs : List Fir.Rep), AboveM (operandsAtRepsBig f fc as rs sc bc)
  | [], _ => of_pure []
  | a :: as, rs =>
    of_bind (SafeM.operandAtRepBig_safe f fc a (rs.headD .tobj) sc bc)
      (operandAtRepBig_above f fc a (rs.headD .tobj) sc bc) fun la =>
      of_bind (SafeM.operandsAtRepsBig_safe f fc as rs.tail sc bc)
        (operandsAtRepsBig_above f fc sc bc as rs.tail) fun las =>
        of_pure (la :: las)

end AboveM

/-- Exact state facts and `EdgeOkRepBig` produced by `edgeRepBig` when `rc.enabled = false`. -/
theorem edgeRepBig_facts {f : FunId} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat} {e : Cfg.Edge}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {st st' : St} {pe : PEdge}
    (h : (edgeRepBig f fc blockReps src e sc bc rc).run st = .ok (pe, st'))
    (hl : Labels st) :
    e.back = decide (e.target ≤ src) ∧ Grows st st' ∧ Labels st' ∧
      st'.cur = st.cur ∧ st'.acc = st.acc ∧ st'.params = st.params ∧
      st.fresh ≤ st'.fresh ∧ (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St} {sup : Nat},
        sup ≤ st.fresh → Grows st' stF → Ext C stF →
        EdgeOkRepBig C f fc blockReps sc bc sup e pe := by
  unfold edgeRepBig at h
  by_cases hbk : (e.back == decide (e.target ≤ src)) = true
  · have hbk' : e.back = decide (e.target ≤ src) := by simpa using hbk
    have hinc : edgeIncVars fc rc e = [] := edgeIncVars_disabled fc hrc e
    simp only [hbk, ↓reduceIte, hinc, List.isEmpty_nil] at h
    simp only [Bind.bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
      StateT.lift, Except.bind, Pure.pure, Except.pure] at h
    cases hp : pureOperandsAtRepsBig f fc e.args (blockReps.getD e.target (List.replicate e.args.length .tobj)) sc bc with
    | error err => rw [hp] at h; cases h
    | ok po =>
      rw [hp] at h; dsimp only at h
      cases po with
      | some las =>
        cases h
        exact ⟨hbk', Grows.refl _, hl, rfl, rfl, rfl, Nat.le_refl _, id,
          fun _ _ _ => Or.inl ⟨las, hp, rfl⟩⟩
      | none =>
        let targetReps := blockReps.getD e.target (List.replicate e.args.length .tobj)
        let stT : St := { st with cur := st.next, params := [], acc := [], next := st.next + 1 }
        simp only [get, getThe, MonadStateOf.get, StateT.get, newLabel, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, Bind.bind, StateT.bind, Except.bind,
          List.forM, Pure.pure, StateT.pure, Except.pure, close] at h
        cases hops : (operandsAtRepsBig f fc e.args targetReps sc bc).run stT with
        | error err =>
          have hops' : operandsAtRepsBig f fc e.args (blockReps.getD e.target (List.replicate e.args.length .tobj)) sc bc
              { done := st.done, cur := st.next, next := st.next + 1, fresh := st.fresh } = Except.error err := hops
          rw [hops'] at h; cases h
        | ok res =>
          obtain ⟨las, stT'⟩ := res
          have hops' : operandsAtRepsBig f fc e.args (blockReps.getD e.target (List.replicate e.args.length .tobj)) sc bc
              { done := st.done, cur := st.next, next := st.next + 1, fresh := st.fresh } = Except.ok (las, stT') := hops
          rw [hops'] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlT : Labels stT := {
            cur := by simp [stT]
            done := fun h => by have := hl.done h; simp [stT]; omega
          }
          have hoT : Open stT := by
            simp only [Open, stT]
            cases hq : st.done.get? st.next with
            | none => rfl
            | some _ => have := hl.done hq; omega
          obtain ⟨hgT, hlT', hoT'⟩ := SafeM.operandsAtRepsBig_safe f fc e.args targetReps sc bc hops hlT hoT
          have habT := AboveM.operandsAtRepsBig_above f fc sc bc e.args targetReps hops hlT hoT (Nat.le_refl _)
          let st'' : St := closeSt stT' (.jump ⟨.blk e.target, las⟩)
          let stOut : St := { st'' with cur := st.cur, params := st.params, acc := st.acc }
          have hcurLt : st.cur < st.next := hl.cur
          have hcurGe : st.next ≤ stT'.cur := habT.curGe
          have hnextGe : st.next + 1 ≤ stT'.next := hgT.next
          have hdoneBelow : ∀ j, j < st.next → stOut.done.get? j = st.done.get? j := by
            intro j hj
            simp only [stOut, st'', closeSt, NatMap.get?_insert]
            rw [ite_eq_right (by omega)]
            exact habT.doneBelow j hj
          have hgOut : Grows st stOut := {
            next := by simp only [stOut, st'', closeSt]; omega
            fresh := by simpa [stOut, st'', closeSt, stT] using hgT.fresh
            done := fun {j b} hj => by rw [hdoneBelow j (hl.done hj)]; exact hj
            cur := fun ho => Or.inl ⟨rfl, by rw [Open, hdoneBelow st.cur hcurLt]; exact ho, rfl, List.prefix_refl _⟩
          }
          have hlOut : Labels stOut := {
            cur := by simp only [stOut, st'', closeSt]; omega
            done := fun {j b} hj => by
              simp only [stOut, st'', closeSt, NatMap.get?_insert] at hj
              split at hj
              · subst_vars; exact hlT'.cur
              · exact hlT'.done hj
          }
          have hoOut : Open st → Open stOut := fun ho => by
            rw [Open, hdoneBelow st.cur hcurLt]; exact ho
          refine ⟨hbk', hgOut, hlOut, rfl, rfl, rfl, by simpa [stT] using hgT.fresh, hoOut, ?_⟩
          intro C stF sup hsup hgF hCF
          right
          refine ⟨st.next, stT, las, stT', rfl, rfl, rfl, rfl, hsup, hlT, hoT, hops, ?_⟩
          refine ⟨fun {j b} hj => hCF.done (hgF.done hj), fun ho'' => ?_⟩
          simp [Open, closeSt, NatMap.get?_insert] at ho''
  · simp only [Bool.not_eq_true] at hbk
    simp [hbk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
      StateT.bind, StateT.run] at h

/-- Binding block parameters preserves `RepEnvRel`. -/
theorem bind_rel_repBig {T : Tables} {fc : Fir.Rep.FunCert} {Pw : List Word}
    {D : Nat → Prop} {sup : Nat} {ctx b lim : Word} {mem : Memory}
    {ps : List Nat} {vs : List Own.RVal} {ws : List Word} {ρ : Own.Env} {ρl : Lir.Env}
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hlen : ps.length = vs.length)
    (hwlen : ws.length = vs.length)
    (hrel : ∀ i v w, vs[i]? = some v → ws[i]? = some w →
      RepValBig T Pw ctx b lim mem ((ps.map fc.varRep).getD i .tobj) v w)
    (hps : ∀ y ∈ ps, y < sup) :
    ∃ ρt, Lir.bindParams ρl ps ws = some ρt ∧
      RepEnvRel T fc Pw D sup ctx b lim mem (Own.bindAll ρ ps vs) ρt := by
  induction ps generalizing vs ws ρ ρl with
  | nil =>
    cases vs with
    | cons _ _ => simp at hlen
    | nil =>
      cases ws with
      | cons _ _ => simp at hwlen
      | nil => exact ⟨ρl, rfl, hρ⟩
  | cons y ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      cases ws with
      | nil => simp at hwlen
      | cons w ws =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hwlen
        have hv0 : RepValBig T Pw ctx b lim mem (fc.varRep y) v w := by
          simpa [List.getD] using hrel 0 v w rfl rfl
        have hrel' : ∀ i v' w', vs[i]? = some v' → ws[i]? = some w' →
            RepValBig T Pw ctx b lim mem ((ps.map fc.varRep).getD i .tobj) v' w' := by
          intro i v' w' hv' hw'
          simpa [List.getD] using hrel (i + 1) v' w' (by simpa using hv') (by simpa using hw')
        have hρ' := hρ.insert_frame (hps y (by simp)) (Lir.env_insert_self _ _ _) hv0
          (fun z _ hzy => Lir.env_insert_ne _ _ (Ne.symm hzy))
        exact ih hρ' hlen hwlen hrel' (fun z hz => hps z (by simp [hz]))

/-- **Complete edge transfer for `lowerRepBig`**: from a state reaching the resolved edge `le`
of an `EdgeOkRepBig` edge (either direct or via a trampoline block), Lir either enters the target
chunk at `(ot, 0)` with all parameters bound to related words and `e.back.toNat ≤ c`, or fails
without `.natOverflow`. -/
theorem edgeRepBig_complete {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)} {sc : StrCtx} {bc : BigNatLitCtx}
    {tWord fWord : Word} {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {e : Cfg.Edge} {pe : PEdge} {le : Lir.Edge}
    (hok : EdgeOkRepBig C f fc blockReps sc bc sup e pe)
    (hres : resolveEdge f off starts pe = .ok le)
    {Pw : List Word} {H : Own.Heap} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {b lim : Word} {low : Nat} {s : Lir.State}
    (hreach : ReachesEdge lp fn F mem ctx rest low s le ρl)
    (hheap : BigHeapAt T cert Pw H ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ e.args = some vs)
    {ps : List Nat} (hlen : ps.length = vs.length) (hps : ∀ y ∈ ps, y < sup)
    (hbrEq : blockReps.getD e.target (List.replicate e.args.length .tobj) = ps.map fc.varRep)
    (hcompat : ∀ i a, e.args[i]? = some a → ArgCompatRep fc a ((ps.map fc.varRep).getD i .tobj))
    (hvars : ∀ a ∈ e.args, ∀ y, a = .var y → ¬ D y)
    (hvalWord : ∀ i a va, e.args[i]? = some a → vs[i]? = some va →
      (ps.map fc.varRep).getD i .tobj = .word →
      (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word)))
    (hvalProm : ∀ i a va, e.args[i]? = some a → vs[i]? = some va →
      ((ps.map fc.varRep).getD i .tobj = .tobj ∨ (ps.map fc.varRep).getD i .tobj = .obj) →
      ∀ y, a = .var y → fc.varRep y = .word → ∃ n, va = .lit (.nat n))
    {ot : Nat} {tb : Lir.Block}
    (hot : starts.get? e.target = some ot) (htb : F.blocks[ot]? = some tb) (htp : tb.params = ps)
    (hback : e.back = true → ot ≤ off ∧ ot ≤ low) :
    (∃ c ρt mem' b',
      Sem.Star (Lir.semStep lp) s c (Lir.atState mem' ctx fn ot 0 ρt rest) ∧
      e.back.toNat ≤ c ∧
      BigHeapExt ctx mem mem' ∧ BigHeapAt T cert Pw H ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      RepEnvRel T fc Pw D sup ctx b' lim mem' (Own.bindAll ρ ps vs) ρt) ∨
    FailsNoOvf lp s := by
  obtain ⟨c0, L, pos, hL, hst0, hstep0⟩ := hreach
  rcases hok with ⟨las, hpure, rfl⟩ | ⟨tramp, stT, las, stT', rfl, hTcur, hTpar, hTacc, hTsup, hlT, hoT, hops, hCT'⟩
  · -- Direct pure edge
    simp only [resolveEdge, resolveTgt, hot, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hres
    subst hres
    rw [hbrEq] at hpure
    obtain ⟨ws, hws, hwlen, hrel⟩ :=
      pureOperandsAtRepsBig_sim henv hheap.bumpAt hρ hpure hvs hcompat hvars hvalWord
    obtain ⟨ρt, hbind, hρt⟩ := bind_rel_repBig hρ hlen hwlen hrel hps
    have h1 := hstep0 ws tb ρt hws htb (htp ▸ hbind)
    left
    refine ⟨c0 + (decide (ot ≤ L)).toNat, ρt, mem, b, hst0.trans (Lir.star_of_step h1), ?_,
      .refl ctx mem, hheap, Nat.le_refl _, hρt⟩
    cases hbk : e.back
    · simp
    · have hle := (hback hbk).2
      simp only [Bool.toNat_true]
      rw [decide_eq_true (by omega)]; simp
  · -- Trampoline edge at `loc tramp`
    simp only [resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hres
    subst hres
    have hbT := hheap.bumpAt
    obtain ⟨hgT, hlT', hoT'⟩ := SafeM.operandsAtRepsBig_safe f fc e.args _ sc bc hops hlT hoT
    have hCT1 : Ext C stT' := (grows_close hoT' (.jump ⟨.blk e.target, las⟩)).ext hCT'
    -- Find trampoline entry block `off + tramp`
    have htb0' : ∃ tb0, F.blocks[off + tramp]? = some tb0 ∧ tb0.params = [] := by
      rcases (hgT.trans (grows_close hoT' (.jump ⟨.blk e.target, las⟩))).cur hoT with ⟨-, hoBad, -⟩ | ⟨pb, hpb, hp, -⟩
      · exact absurd hoBad (by simp [Open, closeSt, NatMap.get?_insert])
      · obtain ⟨lb, hres', hlb⟩ := hH (hCT'.done hpb)
        obtain ⟨hlp, -, -⟩ := resolveBlock_ok hres'
        exact ⟨lb, by rwa [← hTcur], hlp.trans (hp.trans hTpar)⟩
    obtain ⟨lb0, hlb0, hlb0p⟩ := htb0'
    -- Step 1: jump from `s` into trampoline block `(off + tramp, 0)`
    have hjTramp := hstep0 [] lb0 ρl rfl hlb0 (by simp [hlb0p, Lir.bindParams])
    have htoTramp : Sem.Star (Lir.semStep lp) s (c0 + (decide (off + tramp ≤ L)).toNat)
        (Lir.atState mem ctx fn (off + stT.cur) stT.acc.length ρl rest) := by
      simpa [hTcur, hTacc] using hst0.trans (Lir.star_of_step hjTramp)
    -- Step 2: run `operandsAtRepsBig` inside the trampoline
    rw [hbrEq] at hops
    rcases operandsAtRepsBig_full_sim (rest := rest) henv hF hH hops hCT1 hlT hoT hTsup hbT hρ hvs
        hcompat hvars hvalWord hvalProm with
      ⟨c1, ρl1, mem1, b1, ws, hst1, hext1, hb1, hble1, hlas1, -, hwsLen, hrel1, hfr1⟩ | hfail1
    · -- Step 3: take the final `.jump ⟨.blk e.target, las⟩` from `(off + stT'.cur, stT'.acc.length)`
      obtain ⟨b1', hheap1, hble1'⟩ := hheap.of_ext hext1
      have hb1eq : b1' = b1 := by
        have h1' := hheap1.bumpAt.bumpWord.read64
        have h2' := hb1.bumpWord.read64
        rw [h1'] at h2'; exact Except.ok.inj h2'
      subst hb1eq
      have hρ1 : RepEnvRel T fc Pw D sup ctx b1' lim mem1 ρ ρl1 :=
        (hρ.mono hbT hb1 hext1 hble1 (List.prefix_refl Pw)).frame
          (fun z hz => hfr1 z (Nat.lt_of_lt_of_le hz hTsup))
      obtain ⟨ρt, hbind, hρt⟩ := bind_rel_repBig hρ1 hlen hwsLen hrel1 hps
      obtain ⟨lbEnd, hlbEnd, hsizeEnd, htermEnd⟩ := closedAt_of hH (Grows.refl _) hCT'
        (lt := .jump ⟨ot, las⟩) (by simp [resolveTerm, resolveEdge, resolveTgt, hot]; rfl)
      have hjFinal := Lir.jump_at (p := lp) (mem := mem1) (ctx := ctx) (rest := rest)
        (pos := stT'.acc.length) (ρ := ρl1) (e := ⟨ot, las⟩) (vals := ws) (ρ' := ρt)
        hF hlbEnd hsizeEnd.symm htermEnd hlas1 htb (htp ▸ hbind)
      left
      refine ⟨_, ρt, mem1, b1', (htoTramp.trans hst1).trans (Lir.star_of_step hjFinal), ?_,
        hext1, hheap1, hble1, hρt⟩
      cases hbk : e.back
      · simp
      · have hotLeOff : ot ≤ off := (hback hbk).1
        have hle : ot ≤ off + stT'.cur := Nat.le_trans hotLeOff (Nat.le_add_right off stT'.cur)
        simp only [Bool.toNat_true, decide_eq_true hle]
        omega
    · exact Or.inr (hfail1.prepend htoTramp)

/-! ## Section 3: `switchRepBig` Monotonicity & Arbitrary-Precision Simulation -/

/-- When `rc.enabled = false`, `switchAltRepBig` lowers one switch alternative cleanly. -/
theorem switchAltRepBig_facts {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat} {ke : Key.CtorKey × Cfg.Edge}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {st st' : St} {q : KeyKind × PEdge}
    (h : (switchAltRepBig f T fc blockReps src ke sc bc rc).run st = .ok (q, st'))
    (hl : Labels st) :
    keyKind T ke.1 = some q.1 ∧ ke.2.back = decide (ke.2.target ≤ src) ∧
      Grows st st' ∧ Labels st' ∧ st'.cur = st.cur ∧ st'.acc = st.acc ∧
      st'.params = st.params ∧ st.fresh ≤ st'.fresh ∧ (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St} {sup : Nat},
        sup ≤ st.fresh → Grows st' stF → Ext C stF →
        EdgeOkRepBig C f fc blockReps sc bc sup ke.2 q.2 := by
  unfold switchAltRepBig at h
  cases hk : keyKind T ke.1 with
  | none =>
    simp [hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at h
  | some kind =>
    simp only [hk] at h
    obtain ⟨pe, st1, he, hpure⟩ := run_bind h
    simp only [pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    obtain ⟨hb, hg, hl1, hc, ha, hp, hf, ho, hok⟩ := edgeRepBig_facts hrc he hl
    exact ⟨rfl, hb, hg, hl1, hc, ha, hp, hf, ho, hok⟩

/-- Relation between a Cfg switch alternative and its lowered `switchAltRepBig` pair. -/
def AltRelRepBig (C : List PBlock) (f : FunId) (T : Tables) (fc : Fir.Rep.FunCert)
    (blockReps : NatMap (List Fir.Rep)) (sc : StrCtx) (bc : BigNatLitCtx)
    (sup src : Nat) (p : Key.CtorKey × Cfg.Edge) (q : KeyKind × PEdge) : Prop :=
  keyKind T p.1 = some q.1 ∧ EdgeOkRepBig C f fc blockReps sc bc sup p.2 q.2 ∧
    p.2.back = decide (p.2.target ≤ src)

theorem altsRepBig_run {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false) :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {es : List (KeyKind × PEdge)} {st st' : St},
      (alts.mapM (switchAltRepBig f T fc blockReps src · sc bc rc)).run st = .ok (es, st') →
      Labels st →
      Grows st st' ∧ Labels st' ∧ st'.cur = st.cur ∧ st'.acc = st.acc ∧
        st'.params = st.params ∧ st.fresh ≤ st'.fresh ∧ (Open st → Open st') ∧
        ∀ {C : List PBlock} {stF : St} {sup : Nat},
          sup ≤ st.fresh → Grows st' stF → Ext C stF →
          ListRel (AltRelRepBig C f T fc blockReps sc bc sup src) alts es
  | [], es, st, st', h, hl => by
    simp only [List.mapM_nil, pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, hl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ _ _ => .nil⟩
  | p :: alts, es, st, st', h, hl => by
    simp only [List.mapM_cons] at h
    obtain ⟨q, st1, h1, h2⟩ := run_bind h
    obtain ⟨qs, st2, h3, h4⟩ := run_bind h2
    simp only [pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    obtain ⟨hk, hb, hg1, hl1, hc1, ha1, hp1, hf1, ho1, hok1⟩ := switchAltRepBig_facts hrc h1 hl
    obtain ⟨hg2, hl2, hc2, ha2, hp2, hf2, ho2, hrel2⟩ := altsRepBig_run hrc h3 hl1
    exact ⟨hg1.trans hg2, hl2, hc2.trans hc1, ha2.trans ha1, hp2.trans hp1, Nat.le_trans hf1 hf2,
      fun ho => ho2 (ho1 ho), fun hsup hgF hCF =>
        .cons ⟨hk, hok1 hsup (hg2.trans hgF) hCF, hb⟩
          (hrel2 (Nat.le_trans hsup hf1) hgF hCF)⟩

theorem dfltRepBig_run {f : FunId} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {d : Option Cfg.Edge} {dd : Option PEdge} {st st' : St}
    (h : (d.mapM (edgeRepBig f fc blockReps src · sc bc rc)).run st = .ok (dd, st'))
    (hl : Labels st) :
    Grows st st' ∧ Labels st' ∧ st'.cur = st.cur ∧ st'.acc = st.acc ∧
      st'.params = st.params ∧ st.fresh ≤ st'.fresh ∧ (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St} {sup : Nat},
        sup ≤ st.fresh → Grows st' stF → Ext C stF →
        ((d = none ∧ dd = none) ∨
         ∃ e pe, d = some e ∧ dd = some pe ∧
           EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧ e.back = decide (e.target ≤ src)) := by
  cases d with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, hl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ _ _ => Or.inl ⟨rfl, rfl⟩⟩
  | some e =>
    simp only [Option.mapM, Functor.map, StateT.map, StateT.run] at h
    cases he : (edgeRepBig f fc blockReps src e sc bc rc).run st with
    | error err =>
      have he' : edgeRepBig f fc blockReps src e sc bc rc st = .error err := he
      rw [he'] at h; cases h
    | ok res =>
      obtain ⟨pe, st1⟩ := res
      have he' : edgeRepBig f fc blockReps src e sc bc rc st = .ok (pe, st1) := he
      rw [he'] at h
      cases h
      obtain ⟨hb, hg, hl1, hc, ha, hp, hf, ho, hok⟩ := edgeRepBig_facts hrc he hl
      exact ⟨hg, hl1, hc, ha, hp, hf, ho, fun hsup hgF hCF =>
        Or.inr ⟨e, pe, rfl, rfl, hok hsup hgF hCF, hb⟩⟩

/-- Helper: when `rc.enabled = false`, `switchRepBig` strips its unused RC array-switch prefix. -/
theorem switchRepBig_disabled {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat} {x : VReg}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false) :
    switchRepBig f T cert fc blockReps src x alts d sc bc rc =
    (do
      let es ← alts.mapM (switchAltRepBig f T fc blockReps src · sc bc rc)
      let dd ← d.mapM (edgeRepBig f fc blockReps src · sc bc rc)
      let nats := es.filter (·.1.isNat)
      if !nats.isEmpty then
        unless nats.length == es.length do throw (.switch f src "Nat keys mixed with other keys")
        if fc.varRep x == .obj then do
          let xn ← freshReg
          objToNatVal xn (.v x)
          natSwitch xn es dd
        else natSwitch x es dd
      else tagSwitch x es dd) := by
  unfold switchRepBig
  cases alts with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil =>
      cases d with
      | none => simp [hrc]
      | some _ => simp
    | cons _ _ => simp

theorem switchRepBig_grows {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat} {x : VReg}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {st st' : St}
    (h : (switchRepBig f T cert fc blockReps src x alts d sc bc rc).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  rw [switchRepBig_disabled hrc] at h
  obtain ⟨es, st1, h1, h2⟩ := run_bind h
  obtain ⟨dd, st2, h3, h4⟩ := run_bind h2
  obtain ⟨hg1, hl1, -, -, -, -, ho1, -⟩ := altsRepBig_run hrc h1 hl
  obtain ⟨hg2, hl2, -, -, -, -, ho2, -⟩ := dfltRepBig_run hrc h3 hl1
  have ho2' := ho2 (ho1 ho)
  dsimp only at h4
  split at h4
  · split at h4
    · split at h4
      · obtain ⟨xn, st3, hfr, h5⟩ := run_bind h4
        obtain ⟨_, st4, hobj, hnat⟩ := run_bind h5
        obtain ⟨hg3, hl3, ho3⟩ := SafeM.freshReg_safe hfr hl2 ho2'
        obtain ⟨hg4, -, ho4⟩ := SafeM.objToNatVal_safe xn (.v x) hobj hl3 ho3
        obtain ⟨t, rfl⟩ := natSwitch_grows hnat
        exact ((hg1.trans hg2).trans (hg3.trans hg4)).trans (grows_close ho4 t)
      · obtain ⟨t, rfl⟩ := natSwitch_grows h4
        exact (hg1.trans hg2).trans (grows_close ho2' t)
    · exfalso
      obtain ⟨_, _, h5, -⟩ := run_bind h4
      exact throw_not_ok _ _ (by rw [h5]; rfl)
  · exact (hg1.trans hg2).trans (tagSwitch_grows h4 hl2 ho2')

/-- Switch dispatch requirement for `lowerRepBig`: `Dispatches` plus non-`Nat` switches do not
scrutinize `Nat` literals. -/
def DispatchesBig (T : Tables) (H : Own.Heap) (v : Own.RVal)
    (alts : List (Key.CtorKey × Cfg.Edge)) : Prop :=
  Dispatches T H v alts ∧
  ((∀ p ∈ alts, (keyKind T p.1).map KeyKind.isNat ≠ some true) →
    ∀ n, v ≠ .lit (.nat n))

/-- `AltInRepBig`: membership-enriched `AltRelRepBig` for `pick_tests` / `pick_nat`. -/
private def AltInRepBig (C : List PBlock) (f : FunId) (T : Tables) (fc : Fir.Rep.FunCert)
    (blockReps : NatMap (List Fir.Rep)) (sc : StrCtx) (bc : BigNatLitCtx)
    (sup src : Nat) (alts : List (Key.CtorKey × Cfg.Edge)) (es : List (KeyKind × PEdge))
    (p : Key.CtorKey × Cfg.Edge) (q : KeyKind × PEdge) : Prop :=
  AltRelRepBig C f T fc blockReps sc bc sup src p q ∧ p ∈ alts ∧ q ∈ es

private theorem pick_tests_repBig {C : List PBlock} {f : FunId} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {sc : StrCtx} {bc : BigNatLitCtx} {sup src : Nat}
    {R : Key.CtorKey × Cfg.Edge → KeyKind × PEdge → Prop}
    (hR : ∀ p q, R p q → EdgeOkRepBig C f fc blockReps sc bc sup p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src))
    {alts : List (Key.CtorKey × Cfg.Edge)} {c : Key.CtorKey} {wx : Word} {tests : List (Lir.Arg × PEdge)}
    (hlink : (∀ e, Cfg.selectEdge c alts none = some e → ∃ p q, R p q ∧ p.2 = e ∧ firstMatch wx tests = some q.2) ∧
      (Cfg.selectEdge c alts none = none → firstMatch wx tests = none))
    {d : Option Cfg.Edge} {dd : Option PEdge}
    (hdd : (d = none ∧ dd = none) ∨
      ∃ e pe, d = some e ∧ dd = some pe ∧ EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧ e.back = decide (e.target ≤ src))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e) :
    ∃ pe, chainOrPick wx tests dd = some pe ∧ EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧
      e.back = decide (e.target ≤ src) := by
  rw [selectEdge_dflt] at hsel
  cases hs : Cfg.selectEdge c alts none with
  | some e' =>
    rw [hs] at hsel; cases hsel
    obtain ⟨p, q, hpq, rfl, hfm⟩ := hlink.1 _ hs
    exact ⟨q.2, chainOrPick_of_match hfm dd, hR p q hpq⟩
  | none =>
    rw [hs] at hsel
    rcases hdd with ⟨rfl, -⟩ | ⟨e', pe, rfl, rfl, hok, hb⟩
    · cases hsel
    · cases hsel; exact ⟨pe, chainOrPick_dflt (hlink.2 hs) pe, hok, hb⟩

private theorem pick_nat_repBig {C : List PBlock} {f : FunId} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {sc : StrCtx} {bc : BigNatLitCtx} {sup src : Nat}
    {R : Key.CtorKey × Cfg.Edge → KeyKind × PEdge → Prop}
    (hR : ∀ p q, R p q → EdgeOkRepBig C f fc blockReps sc bc sup p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src))
    {alts : List (Key.CtorKey × Cfg.Edge)} {c : Key.CtorKey} {first other : Option PEdge}
    (hlink : (∀ e, Cfg.selectEdge c alts none = some e → ∃ p q, R p q ∧ p.2 = e ∧ first = some q.2) ∧
      (Cfg.selectEdge c alts none = none → first = none))
    {d : Option Cfg.Edge} {dd : Option PEdge}
    (hdd : (d = none ∧ dd = none) ∨
      ∃ e pe, d = some e ∧ dd = some pe ∧ EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧ e.back = decide (e.target ≤ src))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e) :
    ∃ pe, pick3 first dd other = some pe ∧ EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧
      e.back = decide (e.target ≤ src) := by
  rw [selectEdge_dflt] at hsel
  cases hs : Cfg.selectEdge c alts none with
  | some e' =>
    rw [hs] at hsel; cases hsel
    obtain ⟨p, q, hpq, rfl, hfm⟩ := hlink.1 _ hs
    exact ⟨q.2, by rw [hfm]; rfl, hR p q hpq⟩
  | none =>
    rw [hs] at hsel
    rcases hdd with ⟨rfl, -⟩ | ⟨e', pe, rfl, rfl, hok, hb⟩
    · cases hsel
    · cases hsel; exact ⟨pe, by rw [hlink.2 hs]; rfl, hok, hb⟩

/-- **Switch simulation for `lowerRepBig`**: covers arbitrary-precision `Nat` switches (for both
`.tobj` and `.obj` scrutinees via `objToNatVal_full_sim` and `NatVal.eq_one_iff_zero`) as well as
general tag/immediate constructor switches (`tagSwitch_even` / `tagSwitch_odd`). Zero memory
modification, zero `.natOverflow`. -/
theorem switchRepBig_sim {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    (hrc : rc.enabled = false)
    {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' stF : St}
    (hrun : (switchRepBig f T cert fc blockReps src x alts d sc bc rc).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) (hg : Grows st' stF) (hC : Ext C stF)
    {Pw : List Word} {H : Own.Heap} {ctx : Word} {mem : Memory} {b lim : Word}
    {rest : List Lir.Frame} {D : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (hheap : BigHeapAt T cert Pw H ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hsup : sup ≤ st.fresh) (hxD : ¬ D x)
    (hxRep : fc.varRep x = .tobj ∨ fc.varRep x = .obj)
    {v : Own.RVal} (hv : ρ.get? x = some v)
    {c : Key.CtorKey} {fs : List Own.RVal} (hac : v.asCtor T.known H = some (c, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e)
    (hdis : DispatchesBig T H v alts) :
    (∃ pe le ρl' mem' b',
      EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧
      e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      BigHeapExt ctx mem mem' ∧ BigHeapAt T cert Pw H ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
      ReachesEdge lp fn F mem' ctx rest off
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      RepEnvRel T fc Pw D sup ctx b' lim mem' ρ ρl') ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨wx, hwx, hrel⟩ := hρ.val hv hxD
  rw [switchRepBig_disabled hrc] at hrun
  obtain ⟨es, st1, h1, h2⟩ := run_bind hrun
  obtain ⟨dd, st2, h3, h4⟩ := run_bind h2
  obtain ⟨hg1, hl1, hc1, ha1, -, hf1, ho1, hrel1⟩ := altsRepBig_run hrc h1 hl
  obtain ⟨hg2, hl2, hc2, ha2, -, hf2, ho2, hdd⟩ := dfltRepBig_run hrc h3 hl1
  have ho2' := ho2 (ho1 ho)
  have hcur : st2.cur = st.cur := hc2.trans hc1
  have hacc : st2.acc = st.acc := ha2.trans ha1
  have hfresh : st.fresh ≤ st2.fresh := Nat.le_trans hf1 hf2
  have hsup2 : sup ≤ st2.fresh := Nat.le_trans hsup hfresh
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltInRepBig C f T fc blockReps sc bc sup src alts es p q →
      EdgeOkRepBig C f fc blockReps sc bc sup p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun _ _ h => ⟨h.1.2.1, h.1.2.2⟩
  dsimp only at h4
  split at h4
  · -- Arbitrary-precision `Nat` switch (`natSwitch`)
    rename_i hnats
    obtain ⟨hall, h6⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
        (if fc.varRep x == .obj then do
          let xn ← freshReg
          objToNatVal xn (.v x)
          natSwitch xn es dd
        else natSwitch x es dd).run st2 = .ok ((), st') := by
      split at h4
      · exact ⟨by assumption, h4⟩
      · exfalso
        obtain ⟨_, _, h5, -⟩ := run_bind h4
        exact throw_not_ok _ _ (by rw [h5]; rfl)
    have hallNat : ∀ q ∈ es, q.1.isNat = true := by
      have h' : ∀ (a : KeyKind) (b : PEdge), (a, b) ∈ es → a.isNat = true := by simpa using hall
      intro q hq; exact h' q.1 q.2 hq
    have hnatStep : (∃ (stN : St) (xn : VReg) (cPre : Nat) (ρlN : Lir.Env) (memN : Memory)
        (bN wn : Word) (n : Nat),
        v = .lit (.nat n) ∧
        Grows st2 stN ∧ Open stN ∧
        (natSwitch xn es dd).run stN = .ok ((), st') ∧
        Sem.Star (Lir.semStep lp)
          (Lir.atState mem ctx fn (off + st2.cur) st2.acc.length ρl rest) cPre
          (Lir.atState memN ctx fn (off + stN.cur) stN.acc.length ρlN rest) ∧
        BigHeapExt ctx mem memN ∧ BigHeapAt T cert Pw H ctx memN bN lim ∧ b.toNat ≤ bN.toNat ∧
        ρlN[xn]? = some wn ∧ SafeNatVal ctx bN lim memN n wn ∧
        RepEnvRel T fc Pw D sup ctx bN lim memN ρ ρlN) ∨
      FailsNoOvf lp (Lir.atState mem ctx fn (off + st2.cur) st2.acc.length ρl rest) := by
      have hg2F : Grows st2 stF := by
        split at h6
        · obtain ⟨xn, st3, hfr, h6a⟩ := run_bind h6
          obtain ⟨_, st4, hobj, hnat⟩ := run_bind h6a
          obtain ⟨hg3, hl3, ho3⟩ := SafeM.freshReg_safe hfr hl2 ho2'
          obtain ⟨hg4, -, ho4⟩ := SafeM.objToNatVal_safe xn (.v x) hobj hl3 ho3
          obtain ⟨t, rfl⟩ := natSwitch_grows hnat
          exact ((hg3.trans hg4).trans (grows_close ho4 t)).trans hg
        · obtain ⟨t, rfl⟩ := natSwitch_grows h6
          exact (grows_close ho2' t).trans hg
      obtain ⟨q0, hq0⟩ : ∃ q, q ∈ es := by
        cases es with | nil => simp at hnats | cons q _ => exact ⟨q, by simp⟩
      obtain ⟨p0, hp0, hpq0⟩ := (hrel1 hsup (hg2.trans hg2F) hC).exists_left hq0
      obtain ⟨n, rfl⟩ := hdis.1.1 p0 hp0 (by rw [hpq0.1]; simp [hallNat q0 hq0])
      by_cases hobjX : fc.varRep x = .obj
      · have hobjB : (fc.varRep x == .obj) = true := by simp [hobjX]
        simp only [hobjB, ↓reduceIte] at h6
        obtain ⟨xn, st3, hfr, h6a⟩ := run_bind h6
        rw [freshReg_run] at hfr; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        obtain ⟨_, st4, hobj, hnat⟩ := run_bind h6a
        have hl3 : Labels { st2 with fresh := st2.fresh + 1 } := ⟨hl2.cur, hl2.done⟩
        obtain ⟨hg4, hl4, ho4⟩ := SafeM.objToNatVal_safe st2.fresh (.v x) hobj hl3 ho2'
        obtain ⟨t, rfl⟩ := natSwitch_grows hnat
        have hC4 : Ext C st4 := ((grows_close ho4 t).trans hg).ext hC
        rw [hobjX] at hrel
        rcases objToNatVal_full_sim (sup := st2.fresh + 1) hF hH hobj hC4 hl3 (Nat.le_refl _)
            (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hρ.dom hv) hsup2))
            ρl mem rest hheap.bumpAt hwx hrel with
          ⟨cPre, ρlN, memN, bN, wn, hstarPre, hextN, hbN, hbleN, hsnv, hxn, hfrPre⟩ | hfailPre
        · obtain ⟨bN', hheapN, -⟩ := hheap.of_ext hextN
          have hbNeq : bN' = bN := by
            have h1' := hheapN.bumpAt.bumpWord.read64
            have h2' := hbN.bumpWord.read64
            rw [h1'] at h2'; exact Except.ok.inj h2'
          subst hbNeq
          have hg23 : Grows st2 { st2 with fresh := st2.fresh + 1 } :=
            ⟨Nat.le_refl _, Nat.le_succ _, fun h => h, fun ho' => Or.inl ⟨rfl, ho', rfl, List.prefix_refl _⟩⟩
          have hρN : RepEnvRel T fc Pw D sup ctx bN' lim memN ρ ρlN :=
            (hρ.mono hheap.bumpAt hbN hextN hbleN (List.prefix_refl Pw)).frame
              (fun z hz => hfrPre z (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hz hsup2))
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le hz hsup2)))
          exact Or.inl ⟨st4, st2.fresh, cPre, ρlN, memN, bN', wn, n, rfl, hg23.trans hg4, ho4, hnat,
            hstarPre, hextN, hheapN, hbleN, hxn, hsnv, hρN⟩
        · exact Or.inr hfailPre
      · have htobjX : fc.varRep x = .tobj := by
          rcases hxRep with h | h
          · exact h
          · exact absurd h hobjX
        have hobjB : (fc.varRep x == .obj) = false := by simp [hobjX]
        simp only [hobjB, Bool.false_eq_true, ↓reduceIte] at h6
        rw [htobjX] at hrel
        exact Or.inl ⟨st2, x, 0, ρl, mem, b, wx, n, rfl, Grows.refl _, ho2', h6, .refl _,
          .refl ctx mem, hheap, Nat.le_refl _, hwx, hrel, hρ⟩
    rcases hnatStep with ⟨stN, xn, cPre, ρlN, memN, bN, wn, n, rfl, hg2N, hoN, hnatRun,
      hstarPre, hextN, hheapN, hbleN, hxn, hsnv, hρN⟩ | hfailPre
    · obtain ⟨tN, rfl⟩ := natSwitch_grows hnatRun
      have hg2F : Grows st2 stF := (hg2N.trans (grows_close hoN tN)).trans hg
      have hg1F : Grows st1 stF := hg2.trans hg2F
      have hrelM : ListRel (AltInRepBig C f T fc blockReps sc bc sup src alts es) alts es :=
        ListRel.with_mem (hrel1 hsup hg1F hC)
      have hddF := hdd (Nat.le_trans hsup hf1) hg2F hC
      have hnv : NatVal memN n wn := hsnv.toNatVal
      cases n with
      | zero =>
        have hw1 : wn = 1 := (NatVal.eq_one_iff_zero hnv).2 rfl
        have hc : T.known.natZero = some c := by
          simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
          obtain ⟨k, hk, rfl, -⟩ := hac; exact hk
        have hlink := link_find (P := isZero) (c := c)
          (R := AltInRepBig C f T fc blockReps sc bc sup src alts es) (fun p q hpq => by
            rw [← keyKind_zero.trans (by rw [hc]; exact ⟨fun h => Option.some.inj h.symm ▸ rfl, fun h => h ▸ rfl⟩ :
              T.known.natZero = some p.1 ↔ p.1 = c)]
            obtain ⟨k, e'⟩ := q
            rw [hpq.1.1]
            cases k <;> simp [isZero]) hrelM
        obtain ⟨pe, hpick, hok, hb⟩ := pick_nat_repBig hR hlink hddF hsel (other := succEdge es)
        obtain ⟨le, hle, hr⟩ := natSwitch_reaches (mem := memN) (ctx := ctx) (rest := rest) hF hH hnatRun hg hC hxn
          (pe := pe) (by simp only [natPick, hw1, ↓reduceIte]; exact hpick)
        exact Or.inl ⟨pe, le, ρlN, memN, bN, hok, hb, hle, hextN, hheapN, hbleN,
          hr.prepend hstarPre (Nat.le_add_right off stN.cur), hρN⟩
      | succ m =>
        have hw1 : wn ≠ 1 := fun h => by
          have hz : m + 1 = 0 := (NatVal.eq_one_iff_zero hnv).1 h
          omega
        have hc : T.known.natSucc = some c := by
          simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
          obtain ⟨k, hk, rfl, -⟩ := hac; exact hk
        have hlink := link_find (P := isSucc) (c := c)
          (R := AltInRepBig C f T fc blockReps sc bc sup src alts es) (fun p q hpq => by
            obtain ⟨⟨hk, -, -⟩, hp, -⟩ := hpq
            constructor
            · intro hs
              obtain ⟨k, e'⟩ := q
              cases k <;> simp [isSucc] at hs
              have := (keyKind_succ hk).2
              rw [hc] at this
              exact (Option.some.inj this).symm
            · intro hpc
              have hA := (hdis.1.2 p hp c fs hac).2 hpc
              by_cases hz : T.known.natZero = some p.1
              · have hk0 := keyKind_zero.2 hz
                simp only [Accepts, hk0] at hA; cases hA
              · rw [keyKind_succ_of hz (hpc ▸ hc)] at hk
                obtain ⟨k, e'⟩ := q; cases hk; rfl) hrelM
        obtain ⟨pe, hpick, hok, hb⟩ := pick_nat_repBig hR hlink hddF hsel (other := zeroEdge es)
        obtain ⟨le, hle, hr⟩ := natSwitch_reaches (mem := memN) (ctx := ctx) (rest := rest) hF hH hnatRun hg hC hxn
          (pe := pe) (by simp only [natPick, hw1, ↓reduceIte]; exact hpick)
        exact Or.inl ⟨pe, le, ρlN, memN, bN, hok, hb, hle, hextN, hheapN, hbleN,
          hr.prepend hstarPre (Nat.le_add_right off stN.cur), hρN⟩
    · exact Or.inr hfailPre
  · -- Non-`Nat` constructor/immediate switch (`tagSwitch`)
    rename_i hnats
    have hnone : ∀ q ∈ es, q.1.isNat = false := by
      intro q hq
      cases hqn : q.1.isNat
      · rfl
      · exfalso
        apply hnats
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
    have hg2F : Grows st2 stF := (tagSwitch_grows h4 hl2 ho2').trans hg
    have hg1F : Grows st1 stF := hg2.trans hg2F
    have hrelM : ListRel (AltInRepBig C f T fc blockReps sc bc sup src alts es) alts es :=
      ListRel.with_mem (hrel1 hsup hg1F hC)
    have hddF := hdd (Nat.le_trans hsup hf1) hg2F hC
    have hnoNatAlt : ∀ p ∈ alts, (keyKind T p.1).map KeyKind.isNat ≠ some true := by
      intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      obtain ⟨q, hq, hpq⟩ := (hrel1 hsup hg1F hC).get hi
      rw [hpq.1]; simp [hnone q (List.mem_of_getElem? hq)]
    cases v with
    | loc ℓ =>
      simp only [Own.RVal.asCtor, Own.Heap.cell?] at hac
      split at hac
      · rename_i rc0 mode0 body0 hcell
        simp only [Option.some.injEq, Prod.mk.injEq] at hac
        obtain ⟨rfl, -⟩ := hac
        have hPwx : Pw[ℓ]? = some wx := by
          rcases hxRep with h | h <;> (rw [h] at hrel; exact hrel)
        obtain ⟨-, hcellAt, -, hhi⟩ := hheap.cell hPwx hcell
        have hlim := hheap.bumpAt.limitLt
        have hbl := hheap.bumpAt.bumpLe
        have heven : wx &&& 1 = 0 := even_and (by have := hcellAt.aligned; omega)
        have htag := hcellAt.tag_mem (by simp only [cellSize] at hhi; omega)
        obtain ⟨pe, hpick, hok, hb⟩ : ∃ pe, (if cellTests es = [] then chainOrPick wx (immTests es) dd
            else chainOrPick (UInt64.ofNat body0.ctor.tag) (cellTests es) dd) = some pe ∧
            EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧ e.back = decide (e.target ≤ src) := by
          by_cases hce : cellTests es = []
          · simp only [hce, ↓reduceIte]
            have hnoCell : ∀ q ∈ es, cellTest q = none := List.filterMap_eq_nil_iff.1 hce
            refine pick_tests_repBig hR (link_tests (g := immTest) (fun _ _ _ h => immTest_snd h)
              (fun p q hpq => ?_) hrelM) hddF hsel
            obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
            constructor
            · rintro ⟨a, pe', hga, ha⟩
              obtain ⟨w, hw, rfl, -⟩ := immTest_some.1 hga
              simp only [immOf, Option.some.injEq] at ha; subst ha
              rw [hw] at hk
              obtain ⟨t, rfl⟩ := keyKind_imm hk
              have := ctor0Word_odd t
              have h0 := and_one_toNat (ctor0Word t)
              rw [heven] at h0; simp at h0; omega
            · intro hpc
              have hAcc := (hdis.1.2 p hp body0.ctor.key body0.fields (by simp [Own.RVal.asCtor, Own.Heap.cell?, hcell])).2 hpc
              obtain ⟨k, e'⟩ := q
              cases k with
              | imm w => simp only at hk; simp only [Accepts, hk, valWord] at hAcc; cases hAcc
              | cell t => exact absurd (hnoCell _ hq) (by simp [cellTest])
              | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
              | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
          · simp only [hce, ↓reduceIte]
            refine pick_tests_repBig hR (link_tests (g := cellTest) (fun _ _ _ h => cellTest_snd h)
              (fun p q hpq => ?_) hrelM) hddF hsel
            obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
            have hiff := hdis.1.2 p hp body0.ctor.key body0.fields (by simp [Own.RVal.asCtor, Own.Heap.cell?, hcell])
            rw [← hiff]
            obtain ⟨k, e'⟩ := q; simp only at hk
            cases k with
            | cell t =>
              simp only [Accepts, hk]
              constructor
              · rintro ⟨a, pe', hga, ha⟩
                obtain ⟨t', ht', rfl, -⟩ := cellTest_some.1 hga; cases ht'
                simp only [immOf, Option.some.injEq] at ha
                exact ⟨ℓ, rc0, mode0, body0, rfl, hcell, ha.symm⟩
              · rintro ⟨ℓ', rc', mode', b', hℓ, hcell', htag'⟩
                cases hℓ; rw [hcell] at hcell'; cases hcell'
                exact ⟨_, _, rfl, by simp [immOf, htag']⟩
            | imm w =>
              simp only [Accepts, hk, valWord]
              constructor
              · rintro ⟨a, pe', hga, -⟩; simp [cellTest] at hga
              · intro h; cases h
            | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
            | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
        obtain ⟨le, ρl', hle, hρl', hr⟩ := tagSwitch_even (mem := mem) (ctx := ctx) (rest := rest) hF hH h4 hl2
          ho2' hg hC hwx heven htag hpick
        refine Or.inl ⟨pe, le, ρl', mem, b, hok, hb, hle, .refl ctx mem, hheap, Nat.le_refl _,
          hr.prepend (.refl _) (Nat.le_add_right off st2.cur), ?_⟩
        rcases hρl' with rfl | rfl
        · exact hρ
        · exact hρ.frame (fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz hsup2)))
      · cases hac
    | erased => simp [Own.RVal.asCtor] at hac
    | lit l =>
      cases l with
      | str s => simp [Own.RVal.asCtor] at hac
      | nat n => exact absurd rfl (hdis.2 hnoNatAlt n)
    | ctor0 c0 =>
      have hvw : valWord (.ctor0 c0) = some wx ∧ wx.toNat % 2 = 1 := by
        have hwEq : wx = ctor0Word c0.tag := by
          rcases hxRep with h | h <;> (rw [h] at hrel; exact hrel.1)
        subst hwEq
        exact ⟨rfl, ctor0Word_odd c0.tag⟩
      have hodd' : wx &&& 1 ≠ 0 := odd_and hvw.2
      have hiff : ∀ p ∈ alts, ∀ q, AltRelRepBig C f T fc blockReps sc bc sup src p q → q ∈ es →
          ((∃ a pe, immTest q = some (a, pe) ∧ immOf a = some wx) ↔ p.1 = c) := by
        intro p hp q hpq hq
        rw [← hdis.1.2 p hp c fs hac]
        obtain ⟨k, e'⟩ := q
        have hk := hpq.1; simp only at hk
        cases k with
        | imm w =>
          simp only [Accepts, hk, hvw.1, Option.some.injEq]
          constructor
          · rintro ⟨a, pe', hga, ha⟩
            obtain ⟨w', hw', rfl, -⟩ := immTest_some.1 hga; cases hw'
            exact (by simpa [immOf] using ha : _ = wx).symm
          · intro h; subst h; exact ⟨_, _, rfl, rfl⟩
        | cell t =>
          simp only [Accepts, hk]
          constructor
          · rintro ⟨a, pe', hga, -⟩; simp [immTest] at hga
          · rintro ⟨ℓ, -, -, -, h, -⟩; cases h
        | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
        | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
      obtain ⟨pe, hpick, hok, hb⟩ := pick_tests_repBig hR (link_tests (g := immTest)
        (fun _ _ _ h => immTest_snd h) (fun p q hpq => hiff p hpq.2.1 q hpq.1 hpq.2.2) hrelM)
        hddF hsel
      have hshape : cellTests es = [] ∨ immTests es ≠ [] ∨ dd ≠ none := by
        by_cases hce : cellTests es = []
        · exact Or.inl hce
        · by_cases hie : immTests es = []
          · right; right; intro hddn; subst hddn
            rcases hddF with ⟨rfl, -⟩ | ⟨_, _, _, h, -⟩
            · have hsel' := hsel
              rw [selectEdge_dflt] at hsel'
              rw [selectEdge_none (fun p hp hpc => ?_)] at hsel'
              · cases hsel'
              · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
                obtain ⟨q, hq, hpq⟩ := (hrel1 hsup hg1F hC).get hi
                obtain ⟨a, pe', hga, -⟩ := (hiff p hp q hpq (List.mem_of_getElem? hq)).2 hpc
                have hnoImm : ∀ q ∈ es, immTest q = none := List.filterMap_eq_nil_iff.1 hie
                rw [hnoImm q (List.mem_of_getElem? hq)] at hga; cases hga
            · cases h
          · exact Or.inr (Or.inl hie)
      obtain ⟨le, hle, hr⟩ := tagSwitch_odd (mem := mem) (ctx := ctx) (rest := rest) hF hH h4 hl2 ho2' hg hC hwx
        hodd' hshape hpick
      exact Or.inl ⟨pe, le, ρl, mem, b, hok, hb, hle, .refl ctx mem, hheap, Nat.le_refl _,
        hr.prepend (.refl _) (Nat.le_add_right off st2.cur), hρ⟩

/-! ## Section 4: `termRepBig` Monotonicity & Fused Strict Raw-64 Switch Simulation -/

/-- `termRepBig` grows the chunk when `rc.enabled = false`. -/
theorem termRepBig_grows {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat} {t : Cfg.Term}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {st st' : St}
    (h : (termRepBig f T cert fc blockReps src t sc bc rc).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  cases t with
  | jump e =>
    simp only [termRepBig] at h
    obtain ⟨pe, st1, h1, h2⟩ := run_bind h
    rw [close_run] at h2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h2; subst h2
    obtain ⟨-, hg1, -, -, -, -, -, ho1, -⟩ := edgeRepBig_facts hrc h1 hl
    exact hg1.trans (grows_close (ho1 ho) _)
  | switch x alts d =>
    exact switchRepBig_grows hrc h hl ho
  | ret a =>
    simp only [termRepBig] at h
    obtain ⟨la, st1, h1, h2⟩ := run_bind h
    rw [close_run] at h2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h2; subst h2
    obtain ⟨hg1, -, ho1⟩ := SafeM.operandAtRepBig_safe f fc a fc.ret sc bc h1 hl ho
    exact hg1.trans (grows_close ho1 _)
  | tcall g as =>
    simp only [termRepBig] at h
    obtain ⟨_, st0, hinc, hrest⟩ := run_bind h
    rw [emitIncCallArgs_disabled hrc] at hinc
    simp only [pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hinc
    subst hinc
    obtain ⟨las, st1, h1, h2⟩ := run_bind hrest
    rw [close_run] at h2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h2; subst h2
    obtain ⟨hg1, -, ho1⟩ := SafeM.operandsAtRepsBig_safe f fc as (cert.funCert g).params sc bc h1 hl ho
    exact hg1.trans (grows_close ho1 _)
  | trap =>
    simp only [termRepBig] at h
    rw [close_run] at h; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h
    exact grows_close ho .trap

/-- Fused strict raw-64 comparison switch suffix in `blockCodeRepBig`. -/
def fusedEndRepBig (f : FunId) (T : Tables) (cert : Fir.Rep.Cert) (fc : Fir.Rep.FunCert)
    (blockReps : NatMap (List Fir.Rep)) (src : Nat) (b : Cfg.Block)
    (c : Lir.Cond) (a a' : Fir.Arg)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) : M Unit := do
  let [la, la'] ← operandsRaw64Big f fc [a, a'] | throw (.internal f "raw cmp arity")
  match b.term with
  | .switch _ alts d =>
    let te ← (boolEdge alts d T.known.boolTrue).mapM (edgeRepBig f fc blockReps src · sc bc rc)
    let fe ← (boolEdge alts d T.known.boolFalse).mapM (edgeRepBig f fc blockReps src · sc bc rc)
    fusedClose c la la' te fe
  | t => termRepBig f T cert fc blockReps src t sc bc rc

theorem fusedEndRepBig_grows {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {src : Nat} {b : Cfg.Block}
    {c : Lir.Cond} {a a' : Fir.Arg}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {st st' : St}
    (h : (fusedEndRepBig f T cert fc blockReps src b c a a' sc bc rc).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  unfold fusedEndRepBig at h
  obtain ⟨las, st1, hops, hrest⟩ := run_bind h
  obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc [a, a'] hops hl ho
  rcases las with _ | ⟨la, _ | ⟨la', _ | ⟨_, _⟩⟩⟩
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest
  · dsimp only at hrest
    cases ht : b.term with
    | switch _ alts d =>
      rw [ht] at hrest; dsimp only at hrest
      obtain ⟨te, st2, hte, hrest2⟩ := run_bind hrest
      obtain ⟨fe, st3, hfe, hclose⟩ := run_bind hrest2
      obtain ⟨hg2, hl2, -, -, -, -, ho2, -⟩ := dfltRepBig_run hrc hte hl1
      obtain ⟨hg3, -, -, -, -, -, ho3, -⟩ := dfltRepBig_run hrc hfe hl2
      obtain ⟨t, rfl, -, -, -⟩ := fusedClose_run hclose
      exact ((hg1.trans hg2).trans hg3).trans (grows_close (ho3 (ho2 ho1)) t)
    | jump _ | ret _ | tcall _ _ | trap =>
      rw [ht] at hrest; dsimp only at hrest
      exact hg1.trans (termRepBig_grows hrc hrest hl1 ho1)
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest

/-- **Fused strict raw-64 switch simulation**: runs `operandsRaw64Big` on `[a, a']` (with
`cmpIsStrictWord64 fc a a' = true`), evaluates the raw 64-bit branch condition, and reaches the
resolved `EdgeOkRepBig` edge selected by Cfg. Zero memory modification, zero `.natOverflow`. -/
theorem fusedSwitchRepBig_sim {f : FunId} {T : Tables} {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert}
    {blockReps : NatMap (List Fir.Rep)} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    (hrc : rc.enabled = false)
    {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src : Nat} {b : Cfg.Block} {x : VReg} {op : Lam.Prim} {c : Lir.Cond} {a a' : Fir.Arg}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hterm : b.term = .switch x alts d)
    (hcmp : compareOf op = some c)
    (hstrict : cmpIsStrictWord64 fc a a' = true)
    {st st' stF : St}
    (hrun : (fusedEndRepBig f T cert fc blockReps src b c a a' sc bc rc).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) (hg : Grows st' stF) (hC : Ext C stF)
    {Pw : List Word} {H : Own.Heap} {ctx : Word} {mem : Memory} {b0 lim : Word}
    {rest : List Lir.Frame} {D : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (hρ : RepEnvRel T fc Pw D sup ctx b0 lim mem ρ ρl)
    (hsup : sup ≤ st.fresh)
    (hvars : ∀ arg ∈ [a, a'], ∀ y, arg = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    {va vb v : Own.RVal} (hvs : Own.evalArgs ρ [a, a'] = some [va, vb])
    (hprim : Own.primResult (ownTables T) op [va, vb] = .ok v)
    {key : Key.CtorKey} {fs : List Own.RVal} (hac : v.asCtor T.known H = some (key, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge key alts d = some e) :
    ∃ pe le ρl',
      EdgeOkRepBig C f fc blockReps sc bc sup e pe ∧
      e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest off
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      RepEnvRel T fc Pw D sup ctx b0 lim mem ρ ρl' := by
  unfold fusedEndRepBig at hrun
  obtain ⟨las, st1, hops, hrest⟩ := run_bind hrun
  obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc [a, a'] hops hl ho
  rcases las with _ | ⟨la, _ | ⟨la', _ | ⟨_, _⟩⟩⟩
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest
  · rw [hterm] at hrest
    dsimp only at hrest
    obtain ⟨te, st2, hte, hrest2⟩ := run_bind hrest
    obtain ⟨fe, st3, hfe, hclose⟩ := run_bind hrest2
    obtain ⟨hg2, hl2, hc2, ha2, -, hf2, ho2, hteF⟩ := dfltRepBig_run hrc hte hl1
    obtain ⟨hg3, -, hc3, ha3, -, hf3, ho3, hfeF⟩ := dfltRepBig_run hrc hfe hl2
    obtain ⟨t, rfl, hbr, hjt, hjf⟩ := fusedClose_run hclose
    have ho3' := ho3 (ho2 ho1)
    have hg3F : Grows st3 stF := (grows_close ho3' t).trans hg
    have hg2F : Grows st2 stF := hg3.trans hg3F
    have hg1F : Grows st1 stF := hg2.trans hg2F
    have hC1 : Ext C st1 := hg1F.ext hC
    -- Extract the two Nat literals `(p, q)` from `hprim`
    simp only [Own.primResult] at hprim
    cases hna : Own.natArgs [va, vb] with
    | none => simp [hna] at hprim
    | some ns =>
      simp only [hna] at hprim
      have hvsMap : [va, vb] = ns.map (fun n => Own.RVal.lit (.nat n)) := natArgs_eq_map hna
      rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩
      all_goals try (simp at hvsMap; done)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvsMap
      obtain ⟨rfl, rfl⟩ := hvsMap
      have hvsN : Own.evalArgs ρ [a, a'] = some ([p, q].map (fun n => Own.RVal.lit (.nat n))) := hvs
      obtain ⟨c1, ρl1, ws1, hst1, hlas1, -, hrel1, hfr1⟩ :=
        operandsRaw64Big_full_sim (rest := rest) hF hH hops hC1 hl ho hsup hρ hvsN hvars
      rcases hrel1 with _ | ⟨hwa, hrel1'⟩
      rcases hrel1' with _ | ⟨hwb, hnil⟩
      cases hnil
      rename_i wa wb
      simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
      cases hla : la.eval ρl1 with | none => simp [hla] at hlas1 | some wa' =>
      cases hlb : la'.eval ρl1 with | none => simp [hla, hlb] at hlas1 | some wb' =>
      simp only [hla, hlb, Option.bind_some] at hlas1
      cases hlas1
      -- Both `p < 2^64` and `q < 2^64` by `cmpIsStrictWord64`
      have hstrict' : isStrictWord64Arg fc a = true ∧ isStrictWord64Arg fc a' = true := by
        simpa [cmpIsStrictWord64, Bool.and_eq_true] using hstrict
      simp only [Own.evalArgs] at hvs
      cases ha1' : Own.evalArg ρ a with | none => simp [ha1'] at hvs | some va1 =>
      cases ha2' : Own.evalArg ρ a' with | none => simp [ha1', ha2'] at hvs | some vb1 =>
      simp only [ha1', ha2', Option.some.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨rfl, rfl⟩ := hvs
      have getLt : ∀ (arg : Fir.Arg) (n : Nat), isStrictWord64Arg fc arg = true →
          Own.evalArg ρ arg = some (.lit (.nat n)) →
          (∀ y, arg = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) → n < 2 ^ 64 := by
        intro arg n his ha hv
        cases arg with
        | var y =>
          simp only [isStrictWord64Arg, beq_iff_eq] at his
          obtain ⟨_, _, hvy⟩ := hρ.val ha (hv y rfl).1
          rw [his] at hvy; exact hvy.1
        | lit l =>
          cases l with
          | nat k' =>
            simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at ha; subst ha
            simpa [isStrictWord64Arg] using his
          | str _ => simp [isStrictWord64Arg] at his
        | erased => simp [isStrictWord64Arg] at his
      have hpLt : p < 2 ^ 64 := getLt a p hstrict'.1 ha1' (hvars a (by simp))
      have hqLt : q < 2 ^ 64 := getLt a' q hstrict'.2 ha2' (hvars a' (by simp))
      have hwaTo : wa.toNat = p := by rw [hwa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpLt, Nat.mod_eq_of_lt hpLt]
      have hwbTo : wb.toNat = q := by rw [hwb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hqLt, Nat.mod_eq_of_lt hqLt]
      obtain ⟨heqC, huleC, hultC⟩ := IxCC.Rt.Proof.LowerRep.rawCmp_sound hwaTo hwbTo
      -- Match `c.holds .w64 wa wb` with `op.sem [p, q]` and `key`
      have hkey : (if c.holds .w64 wa wb then T.known.boolTrue else T.known.boolFalse) = some key := by
        have hsemBool : op.sem [p, q] = some (.bool (c.holds .w64 wa wb)) := by
          cases op <;> simp [compareOf] at hcmp
          · subst hcmp; simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, heqC]
          · subst hcmp; simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, huleC]
          · subst hcmp; simp [Lam.Prim.sem, hultC]
        rw [hsemBool] at hprim
        exact key_of_bool hprim hac
      have hsel' : boolEdge alts d (some key) = some e := by
        rw [boolEdge_some]; rw [selectEdge_dflt] at hsel
        cases h : Cfg.selectEdge key alts none <;> simp only [h] at hsel ⊢ <;> exact hsel
      have hsup1 : sup ≤ st1.fresh := Nat.le_trans hsup hg1.fresh
      have hteE := hteF hsup1 hg2F hC
      have hfeE := hfeF (Nat.le_trans hsup1 hf2) hg3F hC
      have hcur3 : st3.cur = st1.cur := hc3.trans hc2
      have hacc3 : st3.acc = st1.acc := ha3.trans ha2
      have hρ1 : RepEnvRel T fc Pw D sup ctx b0 lim mem ρ ρl1 :=
        hρ.frame (fun z hz => hfr1 z (Nat.lt_of_lt_of_le hz hsup))
      have hst1' : Sem.Star (Lir.semStep lp)
          (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c1
          (Lir.atState mem ctx fn (off + st3.cur) st3.acc.length ρl1 rest) := by
        rwa [hcur3, hacc3]
      cases hcw : c.holds .w64 wa wb with
      | true =>
        simp only [hcw, ↓reduceIte] at hkey
        rw [hkey, hsel'] at hteE
        rcases hteE with ⟨hbad, -⟩ | ⟨e', pt, he', rfl, hok, hback⟩
        · cases hbad
        · cases he'
          cases hfe'' : fe with
          | some pf =>
            have htEq := hbr pt pf rfl hfe''; subst htEq
            obtain ⟨lt, lf, hlt, -, hr⟩ := closed_br (mem := mem) (ctx := ctx) (rest := rest) hF hH hg hC hla hlb
            rw [hcw] at hr
            exact ⟨pt, lt, ρl1, hok, hback, hlt, hr.prepend hst1' (Nat.le_add_right off st3.cur), hρ1⟩
          | none =>
            have htEq := hjt pt rfl hfe''; subst htEq
            obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH hg hC ρl1
            exact ⟨pt, le, ρl1, hok, hback, hle, hr.prepend hst1' (Nat.le_add_right off st3.cur), hρ1⟩
      | false =>
        simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hkey
        rw [hkey, hsel'] at hfeE
        rcases hfeE with ⟨hbad, -⟩ | ⟨e', pf, he', rfl, hok, hback⟩
        · cases hbad
        · cases he'
          cases hte'' : te with
          | some pt =>
            have htEq := hbr pt pf hte'' rfl; subst htEq
            obtain ⟨lt, lf, -, hlf, hr⟩ := closed_br (mem := mem) (ctx := ctx) (rest := rest) hF hH hg hC hla hlb
            rw [hcw] at hr
            exact ⟨pf, lf, ρl1, hok, hback, hlf, hr.prepend hst1' (Nat.le_add_right off st3.cur), hρ1⟩
          | none =>
            have htEq := hjf pf hte'' rfl; subst htEq
            obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH hg hC ρl1
            exact ⟨pf, le, ρl1, hok, hback, hle, hr.prepend hst1' (Nat.le_add_right off st3.cur), hρ1⟩
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest

/-! ## Section 5: `restActRepBig`, `LoweredRepBig` & `functionRawRepBig_lowered` -/

/-- A block is fused in `lowerRepBig` iff `fusable` fires AND `cmpIsStrictWord64` holds. -/
def fusableRepBig (T : Tables) (fc : Fir.Rep.FunCert) (uses : NatMap Nat) (b : Cfg.Block) :
    Option (List Cfg.Instr × Lir.Cond × Fir.Arg × Fir.Arg) :=
  match fusable T uses b with
  | some (init, c, a, a') => if cmpIsStrictWord64 fc a a' then some (init, c, a, a') else none
  | none => none

theorem fusableRepBig_some {T : Tables} {fc : Fir.Rep.FunCert} {uses : NatMap Nat} {b : Cfg.Block}
    {init : List Cfg.Instr} {c : Lir.Cond} {a a' : Fir.Arg}
    (h : fusableRepBig T fc uses b = some (init, c, a, a')) :
    fusable T uses b = some (init, c, a, a') ∧ cmpIsStrictWord64 fc a a' = true := by
  unfold fusableRepBig at h
  cases hf : fusable T uses b with
  | none => simp [hf] at h
  | some p =>
    obtain ⟨init', c', a1, a2⟩ := p
    simp only [hf] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hs⟩
    · cases h

/-- Variables defined by a fused strict raw-64 comparison in `fd`. -/
def FusedRepBig (T : Tables) (fc : Fir.Rep.FunCert) (fd : Cfg.Fun) (y : Nat) : Prop :=
  ∃ (i : Nat) (b : Cfg.Block) (init : List Cfg.Instr) (c : Lir.Cond) (a a' : Fir.Arg)
    (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge), fd.blocks[i]? = some b ∧
    fusableRepBig T fc (useCounts fd) b = some (init, c, a, a') ∧
    b.term = .switch y alts d

theorem FusedRepBig.toFused {T : Tables} {fc : Fir.Rep.FunCert} {fd : Cfg.Fun} {y : Nat}
    (h : FusedRepBig T fc fd y) : Fused T fd y := by
  obtain ⟨i, b, init, c, a, a', alts, d, hb, hf, ht⟩ := h
  exact ⟨i, b, init, c, a, a', alts, d, hb, (fusableRepBig_some hf).1, ht⟩

/-- A fused comparison can never be the second instruction of a `matchLimbPair`. -/
theorem matchLimbPair_not_fused_last {T : Tables} {fc : Fir.Rep.FunCert} {uses : NatMap Nat}
    {b : Cfg.Block} {init : List Cfg.Instr} {c : Lir.Cond} {a a' : Fir.Arg}
    (hf : fusableRepBig T fc uses b = some (init, c, a, a'))
    {pre : List Cfg.Instr} {i1 i2 : Cfg.Instr} {kind : LimbPairKind} {r1 r2 : VReg} {as : List Fir.Arg}
    (hbody : pre ++ [i1, i2] = b.body)
    (hmatch : matchLimbPair i1 i2 = some (kind, r1, r2, as)) : False := by
  obtain ⟨x, op, alts, d, hbEq, hcmp, -, -, -⟩ := fusable_some (fusableRepBig_some hf).1
  have h1 : (pre ++ [i1]) ++ [i2] = init ++ [.bind x (.fir (.prim op [a, a']))] := by
    rw [List.append_assoc, ← hbEq]; simpa using hbody
  obtain ⟨-, hi2Eq⟩ := List.append_inj' h1 rfl
  simp only [List.cons.injEq, and_true] at hi2Eq
  subst hi2Eq
  cases i1 with
  | bind x1 rhs1 =>
    cases op <;> simp [compareOf] at hcmp <;> simp [matchLimbPair] at hmatch

/-- Remainder of a block's lowering from instruction suffix `is` on (when `rc.enabled = false`). -/
def restActRepBig (f : FunId) (T : Tables) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (fc : Fir.Rep.FunCert) (blockReps : NatMap (List Fir.Rep)) (uses : NatMap Nat)
    (src : Nat) (b : Cfg.Block) (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx)
    (is : List Cfg.Instr) : M Unit :=
  match fusableRepBig T fc uses b with
  | some (_, c, a, a') => do
    instrsRepBigAnn f T procs cert fc sc bc rc .leaf (is.dropLast.map (·, .leaf))
    fusedEndRepBig f T cert fc blockReps src b c a a' sc bc rc
  | none => do
    instrsRepBigAnn f T procs cert fc sc bc rc .leaf (is.map (·, .leaf))
    termRepBig f T cert fc blockReps src b.term sc bc rc

theorem restActRepBig_body {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    (hrc : rc.enabled = false) :
    restActRepBig f T procs cert fc blockReps uses src b sc bc rc b.body =
      blockCodeRepBig f T procs cert fc blockReps uses src b sc bc rc := by
  unfold restActRepBig blockCodeRepBig fusableRepBig fusedEndRepBig
  simp only [hrc, Bool.false_eq_true, ↓reduceIte]
  cases hf : fusable T uses b with
  | none => rfl
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    dsimp only
    by_cases hs : cmpIsStrictWord64 fc a a' = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨x, op, -, -, hbody, -⟩ := fusable_some hf
      rw [hbody, List.dropLast_concat]
      congr 1
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]

theorem restActRepBig_nil {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    {st stF : St}
    (h : (restActRepBig f T procs cert fc blockReps uses src b sc bc rc []).run st = .ok ((), stF)) :
    (match fusableRepBig T fc uses b with
     | some (_, c, a, a') => (fusedEndRepBig f T cert fc blockReps src b c a a' sc bc rc).run st
     | none => (termRepBig f T cert fc blockReps src b.term sc bc rc).run st) = .ok ((), stF) := by
  unfold restActRepBig at h
  cases hf : fusableRepBig T fc uses b with
  | none =>
    simp only [hf, List.map_nil, instrsRepBigAnn] at h
    obtain ⟨_, s, h1, h2⟩ := run_bind h
    simp only [pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h1
    subst h1; exact h2
  | some p =>
    simp only [hf, List.dropLast_nil, List.map_nil, instrsRepBigAnn] at h
    obtain ⟨_, s, h1, h2⟩ := run_bind h
    simp only [pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h1
    subst h1; exact h2

private theorem instrsRepBigAnn_then_single {f : FunId} {T : Tables} {procs : BigNatProcs}
    {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    {i : Cfg.Instr} {is : List Cfg.Instr} {k : M Unit} {st stF : St}
    (hnoPair : ∀ i2 is', is = i2 :: is' → matchLimbPair i i2 = none)
    (h : (do instrsRepBigAnn f T procs cert fc sc bc rc .leaf ((i :: is).map (·, .leaf)); k).run st = .ok ((), stF)) :
    ∃ st1, (instrRepBig f T procs cert fc i sc bc rc .leaf .leaf is).run st = .ok ((), st1) ∧
      (do instrsRepBigAnn f T procs cert fc sc bc rc .leaf (is.map (·, .leaf)); k).run st1 = .ok ((), stF) := by
  cases is with
  | nil =>
    obtain ⟨_, st1, h1, h2⟩ := run_bind h
    simp only [List.map_cons, List.map_nil, instrsRepBigAnn] at h1
    refine ⟨st1, h1, ?_⟩
    simpa [List.map_nil, instrsRepBigAnn, StateT.run, bind, StateT.bind, pure, StateT.pure,
      Except.pure, Except.bind] using h2
  | cons i2 is' =>
    obtain ⟨_, st2, h12, hk⟩ := run_bind h
    simp only [List.map_cons, instrsRepBigAnn, hnoPair i2 is' rfl] at h12
    obtain ⟨_, st1, hi1, hrest⟩ := run_bind h12
    have hmap : List.map Prod.fst (List.map (fun x => (x, (NatMap.leaf : Src.NatSet))) is') = is' := by
      simp [List.map_map, Function.comp_def]
    rw [hmap] at hi1
    exact ⟨st1, hi1, run_bind_of hrest hk⟩

private theorem instrsRepBigAnn_then_limbPair {f : FunId} {T : Tables} {procs : BigNatProcs}
    {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    {i1 i2 : Cfg.Instr} {is' : List Cfg.Instr} {kind : LimbPairKind} {r1 r2 : VReg} {as : List Fir.Arg}
    {k : M Unit} {st stF : St}
    (hmatch : matchLimbPair i1 i2 = some (kind, r1, r2, as))
    (h : (do instrsRepBigAnn f T procs cert fc sc bc rc .leaf ((i1 :: i2 :: is').map (·, .leaf)); k).run st = .ok ((), stF)) :
    ∃ st1, (emitLimbPairBig f fc kind r1 r2 as).run st = .ok ((), st1) ∧
      (do instrsRepBigAnn f T procs cert fc sc bc rc .leaf (is'.map (·, .leaf)); k).run st1 = .ok ((), stF) := by
  obtain ⟨_, st2, h12, hk⟩ := run_bind h
  simp only [List.map_cons, instrsRepBigAnn, hmatch] at h12
  obtain ⟨_, st1, hlp, hrest⟩ := run_bind h12
  exact ⟨st1, hlp, run_bind_of hrest hk⟩

/-- Unfold one non-fused, non-limb-pair instruction from `restActRepBig`. -/
theorem restActRepBig_cons_single {f : FunId} {T : Tables} {procs : BigNatProcs}
    {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)}
    {uses : NatMap Nat} {src : Nat} {b : Cfg.Block} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    {i : Cfg.Instr} {is : List Cfg.Instr} {st stF : St}
    (h : (restActRepBig f T procs cert fc blockReps uses src b sc bc rc (i :: is)).run st = .ok ((), stF))
    (hfused : (fusableRepBig T fc uses b).isSome = true → is ≠ [])
    (hnoPair : ∀ i2 is', is = i2 :: is' → matchLimbPair i i2 = none) :
    ∃ st1 restInstrs,
      (instrRepBig f T procs cert fc i sc bc rc .leaf .leaf restInstrs).run st = .ok ((), st1) ∧
      (restActRepBig f T procs cert fc blockReps uses src b sc bc rc is).run st1 = .ok ((), stF) := by
  unfold restActRepBig at h ⊢
  cases hf : fusableRepBig T fc uses b with
  | none =>
    simp only [hf] at h ⊢
    obtain ⟨st1, hi, hrest⟩ := instrsRepBigAnn_then_single hnoPair h
    exact ⟨st1, is, hi, hrest⟩
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    simp only [hf] at h ⊢
    have hne := hfused (by simp [hf])
    rw [List.dropLast_cons_of_ne_nil hne] at h
    have hnoPair' : ∀ i2 is', is.dropLast = i2 :: is' → matchLimbPair i i2 = none := by
      intro i2 is' hdl
      cases is with
      | nil => exact absurd rfl hne
      | cons j js =>
        cases js with
        | nil => simp at hdl
        | cons j2 js2 =>
          rw [List.dropLast_cons_of_ne_nil (by simp)] at hdl
          simp only [List.cons.injEq] at hdl
          rw [← hdl.1]
          exact hnoPair j (j2 :: js2) rfl
    obtain ⟨st1, hi, hrest⟩ := instrsRepBigAnn_then_single hnoPair' h
    exact ⟨st1, is.dropLast, hi, hrest⟩

/-- Unfold a matched `matchLimbPair i1 i2` from `restActRepBig`. -/
theorem restActRepBig_cons_limbPair {f : FunId} {T : Tables} {procs : BigNatProcs}
    {cert : Fir.Rep.Cert} {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)}
    {uses : NatMap Nat} {src : Nat} {b : Cfg.Block} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    {pre : List Cfg.Instr} {i1 i2 : Cfg.Instr} {is' : List Cfg.Instr}
    {kind : LimbPairKind} {r1 r2 : VReg} {as : List Fir.Arg} {st stF : St}
    (hbody : pre ++ i1 :: i2 :: is' = b.body)
    (hmatch : matchLimbPair i1 i2 = some (kind, r1, r2, as))
    (h : (restActRepBig f T procs cert fc blockReps uses src b sc bc rc (i1 :: i2 :: is')).run st = .ok ((), stF)) :
    ∃ st1, (emitLimbPairBig f fc kind r1 r2 as).run st = .ok ((), st1) ∧
      (restActRepBig f T procs cert fc blockReps uses src b sc bc rc is').run st1 = .ok ((), stF) := by
  unfold restActRepBig at h ⊢
  cases hf : fusableRepBig T fc uses b with
  | none =>
    simp only [hf] at h ⊢
    exact instrsRepBigAnn_then_limbPair hmatch h
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    simp only [hf] at h ⊢
    have hne : is' ≠ [] := by
      intro hnil; subst hnil
      exact matchLimbPair_not_fused_last hf hbody hmatch
    rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hne] at h
    exact instrsRepBigAnn_then_limbPair hmatch h

/-- `restActRepBig` grows the chunk when `rc.enabled = false`. -/
theorem restActRepBig_grows {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    (hrc : rc.enabled = false) {is : List Cfg.Instr} {st stF : St}
    (h : (restActRepBig f T procs cert fc blockReps uses src b sc bc rc is).run st = .ok ((), stF))
    (hl : Labels st) (ho : Open st) : Grows st stF := by
  unfold restActRepBig at h
  cases hf : fusableRepBig T fc uses b with
  | none =>
    simp only [hf] at h
    obtain ⟨_, st1, h1, h2⟩ := run_bind h
    obtain ⟨hg1, hl1, ho1⟩ := SafeM.instrsRepBigAnn_safe f T procs cert fc sc bc rc hrc NatMap.leaf _ h1 hl ho
    exact hg1.trans (termRepBig_grows hrc h2 hl1 ho1)
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    simp only [hf] at h
    obtain ⟨_, st1, h1, h2⟩ := run_bind h
    obtain ⟨hg1, hl1, ho1⟩ := SafeM.instrsRepBigAnn_safe f T procs cert fc sc bc rc hrc NatMap.leaf _ h1 hl ho
    exact hg1.trans (fusedEndRepBig_grows hrc h2 hl1 ho1)

theorem blockCodeRepBig_grows {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    (hrc : rc.enabled = false) {st stF : St}
    (h : (blockCodeRepBig f T procs cert fc blockReps uses src b sc bc rc).run st = .ok ((), stF))
    (hl : Labels st) (ho : Open st) : Grows st stF := by
  rw [← restActRepBig_body hrc] at h
  exact restActRepBig_grows hrc h hl ho

private theorem foldl_ofDense_get? {α : Type} :
    ∀ (xs : List α) (k : Nat) (m : NatMap α) (i : Nat),
      ((((xs.zipIdx k).map (fun (x, j) => (j, x))).foldl (fun m (j, x) => m.insert j x) m).get? i) =
        if k ≤ i ∧ i < k + xs.length then xs[i - k]? else m.get? i
  | [], k, m, i => by simp; omega
  | x :: xs, k, m, i => by
    simp only [List.zipIdx_cons, List.map_cons, List.foldl_cons, List.length_cons]
    rw [foldl_ofDense_get? xs (k + 1) (m.insert k x) i]
    by_cases h1 : k + 1 ≤ i ∧ i < k + 1 + xs.length
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub]; rfl
    · rw [ite_eq_right h1, NatMap.get?_insert]
      by_cases hk : i = k
      · subst hk; simp
      · rw [ite_eq_right hk, ite_eq_right (by omega)]

/-- Block parameter representation map constructed by `functionRawRepBig`. -/
def blockRepsOf (fc : Fir.Rep.FunCert) (fd : Cfg.Fun) : NatMap (List Fir.Rep) :=
  NatMap.ofDense (fd.blocks.map fun b => b.params.map fun (v, _) => fc.varRep v)

theorem blockRepsOf_getD {fc : Fir.Rep.FunCert} {fd : Cfg.Fun} {i : Nat} {b : Cfg.Block}
    (hb : fd.blocks[i]? = some b) (d : List Fir.Rep) :
    (blockRepsOf fc fd).getD i d = b.params.map (fun p => fc.varRep p.1) := by
  unfold blockRepsOf NatMap.ofDense NatMap.ofList
  have hlt : i < fd.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have hget := foldl_ofDense_get?
    (fd.blocks.map fun b => b.params.map fun (v, _) => fc.varRep v) 0 .leaf i
  rw [ite_eq_left (by simp; omega)] at hget
  simp only [Nat.sub_zero, List.getElem?_map, hb, Option.map_some] at hget
  simp [NatMap.getD, hget]

/-- Tail-loop compaction is a no-op on function `f`'s raw blocks. -/
def NoCompactionFun (procs : BigNatProcs) (fc : Fir.Rep.FunCert) (f : FunId)
    (b0 : Cfg.Block) (params : List VReg) (raw : List Lir.Block) : Prop :=
  let isBoxed := b0.params.map fun (v, _) => fc.varRep v != .word
  let F0 : Lir.Func := { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := .internal }
  (addTailLoopCompaction (procs.shr + 1) (procs.shr + 2) (procs.shr + 3) isBoxed F0).blocks.toList = raw

/-- Sufficient condition: when `fd` has no boxed entry parameters, `addTailLoopCompaction` is
definitionally the identity. -/
theorem noCompactionFun_of_all_word {procs : BigNatProcs} {fc : Fir.Rep.FunCert} {f : FunId}
    {b0 : Cfg.Block} {params : List VReg} {raw : List Lir.Block}
    (hall : ∀ p ∈ b0.params, fc.varRep p.1 = .word) :
    NoCompactionFun procs fc f b0 params raw := by
  unfold NoCompactionFun addTailLoopCompaction
  by_cases hsz : raw.toArray.size < 2
  · simp only [hsz, ↓reduceDIte]
  · simp only [hsz, ↓reduceDIte]
    have hemp : ((List.range params.length).filter fun i =>
        ((b0.params.map fun (v, _) => fc.varRep v != .word).getD i false)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      cases hbi : b0.params[i]? with
      | none => simp [List.getD, hbi]
      | some p =>
        have hp := hall p (List.mem_of_getElem? hbi)
        simp [List.getD, hbi, hp]
    simp only [List.getD, List.getElem?_map] at hemp ⊢
    simp only [hemp, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.not_false, ↓reduceIte]

/-- **What `functionRawRepBig` lays out** (when `rc.enabled = false` and `NoCompactionFun`). -/
structure LoweredRepBig (T : Tables) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx)
    (f : FunId) (fd : Cfg.Fun) (F : Lir.Func) (starts : NatMap Nat) : Prop where
  edges : ∀ {i : Nat} {b : Cfg.Block} {e : Cfg.Edge}, fd.blocks[i]? = some b → e ∈ b.term.edges →
    e.back = decide (e.target ≤ i)
  chunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
    starts.get? i = some off ∧
    Holds f F off starts C ∧
    supOf fd ≤ fr ∧
    (blockCodeRepBig f T procs cert (cert.funCert f) (blockRepsOf (cert.funCert f) fd)
      (useCounts fd) i b sc bc rc).run (openSt fr (headParams fd i b)) = .ok ((), stF) ∧
    Ext C stF ∧ ¬ Open stF
  mono : ∀ {i j oi oj : Nat}, starts.get? i = some oi → starts.get? j = some oj → i ≤ j → oi ≤ oj
  head : ∀ {i : Nat} {b : Cfg.Block} {oi : Nat}, fd.blocks[i]? = some b → starts.get? i = some oi →
    ∃ tb, F.blocks[oi]? = some tb ∧ tb.params = headParams fd i b
  entry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 → ∃ o0, starts.get? 0 = some o0 ∧
    ((mergedOf fd = true ∧ o0 = 0 ∧ F.params = b0.params.map (·.1)) ∨
     (mergedOf fd = false ∧ F.blocks[0]? = some { term := .jump { target := o0, args := F.params.map .v } } ∧
      0 < o0 ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length))

theorem blockRepBig_run (f : FunId) (T : Tables) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (fc : Fir.Rep.FunCert) (blockReps : NatMap (List Fir.Rep)) (uses : NatMap Nat)
    (i : Nat) (e : Bool) (b : Cfg.Block) (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (fr : Nat) :
    (blockRepBig f T procs cert fc blockReps uses i e b sc bc rc).run { fresh := fr } =
      (blockCodeRepBig f T procs cert fc blockReps uses i b sc bc rc).run
        (openSt fr (if e then [] else b.params.map (·.1))) := rfl

theorem chunksRepBig_spec {f : FunId} {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {fc : Fir.Rep.FunCert} {blockReps : NatMap (List Fir.Rep)} {uses : NatMap Nat}
    {merged : Bool} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false) :
    ∀ {bs : List Cfg.Block} {k fresh : Nat} {cs : List (List PBlock)} {fresh' : Nat},
      chunksRepBig f T procs cert fc blockReps uses merged (bs.zipIdx k) fresh sc bc rc = .ok (cs, fresh') →
      cs.length = bs.length ∧ ∀ {i : Nat} {b : Cfg.Block}, bs[i]? = some b →
        ∃ C fr stF, cs[i]? = some C ∧ fresh ≤ fr ∧
          (blockCodeRepBig f T procs cert fc blockReps uses (k + i) b sc bc rc).run
            (openSt fr (if merged && k + i == 0 then [] else b.params.map (·.1))) = .ok ((), stF) ∧
          chunkBlocks f stF = .ok C
  | [], k, fresh, cs, fresh', h => by
    simp only [List.zipIdx_nil, chunksRepBig, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun hb => by simp at hb⟩
  | b :: bs, k, fresh, cs, fresh', h => by
    simp only [List.zipIdx_cons, chunksRepBig, bind, Except.bind] at h
    cases hb : (blockRepBig f T procs cert fc blockReps uses k (merged && k == 0) b sc bc rc).run { fresh } with
    | error e => simp [hb] at h
    | ok p =>
      obtain ⟨_, st⟩ := p
      simp only [hb] at h
      cases hC : chunkBlocks f st with
      | error e => simp [hC] at h
      | ok C =>
        simp only [hC] at h
        cases hrest : chunksRepBig f T procs cert fc blockReps uses merged (bs.zipIdx (k + 1)) st.fresh sc bc rc with
        | error e => simp [hrest] at h
        | ok p' =>
          obtain ⟨cs', fr'⟩ := p'
          simp only [hrest, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨hlen, hspec⟩ := chunksRepBig_spec hrc hrest
          rw [blockRepBig_run] at hb
          have hfreshLe : fresh ≤ st.fresh :=
            (blockCodeRepBig_grows hrc hb (labels_openSt _ _) (open_openSt _ _)).fresh
          refine ⟨by simp [hlen], fun {i b'} hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
            exact ⟨C, fresh, st, rfl, Nat.le_refl _, by simpa using hb, hC⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hi
            obtain ⟨Cj, frj, stj, hCj, hle, hrunj, hcbj⟩ := hspec hi
            exact ⟨Cj, frj, stj, hCj, Nat.le_trans hfreshLe hle,
              by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrunj, hcbj⟩

theorem loweredRepBig_of {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {f : FunId} {fd : Cfg.Fun} {F : Lir.Func} {cs : List (List PBlock)}
    {sup' fr' first : Nat} {entry body : List Lir.Block}
    (hm : misordered fd = none)
    (hc : chunksRepBig f T procs cert (cert.funCert f) (blockRepsOf (cert.funCert f) fd)
      (useCounts fd) (mergedOf fd) fd.blocks.zipIdx sup' sc bc rc = .ok (cs, fr'))
    (hr : resolveChunks f (chunkStarts first cs).1 cs.zipIdx = .ok body)
    (hsup : supOf fd ≤ sup')
    (hF : F.blocks = (entry ++ body).toArray) (hfirst : entry.length = first)
    (hentry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 →
      (mergedOf fd = true ∧ first = 0 ∧ F.params = b0.params.map (·.1)) ∨
      (mergedOf fd = false ∧ F.blocks[0]? = some { term := .jump { target := first, args := F.params.map .v } } ∧
        0 < first ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length)) :
    LoweredRepBig T procs cert sc bc rc f fd F (chunkStarts first cs).1 ∧
      cs.length = fd.blocks.length ∧
      ∀ i < cs.length, (chunkStarts first cs).1.get? i = some (chunkOff first cs i) := by
  obtain ⟨hlen, hcs⟩ := chunksRepBig_spec hrc (k := 0) hc
  have hst : ∀ i < cs.length, (chunkStarts first cs).1.get? i = some (chunkOff first cs i) := by
    intro i hi; rw [chunkStarts_get, ite_eq_left hi]
  have hchunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
      (chunkStarts first cs).1.get? i = some off ∧ Holds f F off (chunkStarts first cs).1 C ∧ supOf fd ≤ fr ∧
      (blockCodeRepBig f T procs cert (cert.funCert f) (blockRepsOf (cert.funCert f) fd)
        (useCounts fd) i b sc bc rc).run (openSt fr (headParams fd i b)) = .ok ((), stF) ∧
      Ext C stF ∧ ¬ Open stF := by
    intro i b hb
    obtain ⟨C, fr, stF, hC, hfr, hrun, hcb⟩ := hcs hb
    have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hC).1
    obtain ⟨hext, hno, -⟩ := chunkBlocks_ok hcb
    refine ⟨chunkOff first cs i, C, fr, stF, hst i hi, fun {j b'} hj => ?_, Nat.le_trans hsup hfr,
      by simpa [headParams] using hrun, hext, hno⟩
    obtain ⟨lb, hres, hbody⟩ := resolveChunks_spec (k := 0) hr hC hj
    refine ⟨lb, ?_, ?_⟩
    · rw [Nat.zero_add] at hres
      simpa [NatMap.getD, hst i hi] using hres
    · rw [hF, List.getElem?_toArray, chunkOff, ← hfirst, Nat.add_assoc, List.getElem?_append_right (by omega)]
      simpa using hbody
  refine ⟨⟨fun hb he => misordered_none hm hb he, hchunk, ?_, ?_, ?_⟩, by simpa using hlen, hst⟩
  · intro i j oi oj hi hj hij
    rw [chunkStarts_get] at hi hj
    split at hi
    · split at hj
      · cases hi; cases hj; exact chunkOff_mono first cs hij
      · cases hj
    · cases hi
  · intro i b oi hb hoi
    obtain ⟨off, C, fr, stF, hoff, hH, -, hrun, hext, hno⟩ := hchunk hb
    rw [hoi] at hoff; cases hoff
    exact chunk_head hH (blockCodeRepBig_grows hrc hrun (labels_openSt _ _) (open_openSt _ _)) hext hno
  · intro b0 hb0
    have h0 : 0 < cs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hb0).1
    refine ⟨first, by simpa [chunkOff] using hst 0 h0, ?_⟩
    rcases hentry hb0 with ⟨h1, h2, h3⟩ | h
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr h

/-- **`functionRawRepBig` lays its function out as `LoweredRepBig` says** (when `rc.enabled = false`
and tail-loop compaction leaves the raw blocks unchanged). -/
theorem functionRawRepBig_lowered {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} (hrc : rc.enabled = false)
    {f : FunId} {fd : Cfg.Fun} {params : List VReg} {raw : List Lir.Block}
    (h : functionRawRepBig T procs cert f fd sc bc rc = .ok (params, raw))
    (hnoc : ∀ b0 entry body, fd.blocks[0]? = some b0 →
      NoCompactionFun procs (cert.funCert f) f b0 params (entry ++ body))
    (name : String) (conv : Lir.Conv) :
    ∃ starts, LoweredRepBig T procs cert sc bc rc f fd
      { name, params, results := 1, blocks := raw.toArray, conv } starts := by
  unfold functionRawRepBig at h
  cases hb : fd.blocks.head? with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    have hb0 : fd.blocks[0]? = some b0 := by
      cases hbl : fd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
    simp only [hb, bind, Except.bind, hrc, Bool.not_false, ↓reduceIte] at h
    cases hm : misordered fd with
    | some b => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [hm] at h
      generalize hmg : (!fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = mg at h
      have hmerged : mergedOf fd = mg := hmg
      generalize hsup : max fd.vars (maxVar fd + 1) = sup at h
      have hsupOf : supOf fd = sup := hsup
      have hbrDef : NatMap.ofDense (fd.blocks.map fun b => b.params.map fun (v, _) => (cert.funCert f).varRep v) =
          blockRepsOf (cert.funCert f) fd := rfl
      rw [hbrDef] at h
      cases mg with
      | true =>
        simp only [↓reduceIte] at h
        cases hc : chunksRepBig f T procs cert (cert.funCert f) (blockRepsOf (cert.funCert f) fd)
            (useCounts fd) true fd.blocks.zipIdx sup sc bc rc with
        | error e => rw [hc] at h; cases h
        | ok v =>
          obtain ⟨cs, fr'⟩ := v
          rw [hc] at h; dsimp only at h
          cases hr : resolveChunks f (chunkStarts 0 cs).1 cs.zipIdx with
          | error e => rw [hr] at h; cases h
          | ok body =>
            rw [hr] at h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hcomp := hnoc b0 [] body hb0
            unfold NoCompactionFun at hcomp
            let F : Lir.Func :=
              { name, params := b0.params.map (·.1), results := 1,
                blocks := (addTailLoopCompaction (procs.shr + 1) (procs.shr + 2) (procs.shr + 3)
                  (b0.params.map fun (v, _) => (cert.funCert f).varRep v != .word)
                  { name := s!"f{f}", params := b0.params.map (·.1), results := 1,
                    blocks := ([] ++ body).toArray, conv := .internal }).blocks.toList.toArray,
                conv }
            have hblocks : F.blocks = ([] ++ body).toArray := by
              show (addTailLoopCompaction _ _ _ _ _).blocks.toList.toArray = ([] ++ body).toArray
              rw [hcomp]
            refine ⟨_, (loweredRepBig_of (F := F) hrc (entry := []) (first := 0) hm
              (by rw [hmerged]; exact hc) hr (Nat.le_of_eq hsupOf) hblocks rfl ?_).1⟩
            intro b0' hb0'
            rw [hb0] at hb0'; cases hb0'
            exact Or.inl ⟨hmerged, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hc : chunksRepBig f T procs cert (cert.funCert f) (blockRepsOf (cert.funCert f) fd)
            (useCounts fd) false fd.blocks.zipIdx (sup + b0.params.length) sc bc rc with
        | error e => rw [hc] at h; cases h
        | ok v =>
          obtain ⟨cs, fr'⟩ := v
          rw [hc] at h; dsimp only at h
          cases hr : resolveChunks f (chunkStarts 1 cs).1 cs.zipIdx with
          | error e => rw [hr] at h; cases h
          | ok body =>
            rw [hr] at h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hlen, -⟩ := chunksRepBig_spec hrc (k := 0) hc
            have h0 : 0 < cs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hb0).1
            have hs0 : (chunkStarts 1 cs).1.getD 0 1 = 1 := by
              simp [NatMap.getD, chunkStarts_get, h0, chunkOff]
            let entry0 : List Lir.Block :=
              [{ term := .jump ⟨(chunkStarts 1 cs).1.getD 0 1,
                   ((List.range b0.params.length).map (sup + ·)).map Lir.Arg.v⟩ }]
            have hcomp := hnoc b0 entry0 body hb0
            unfold NoCompactionFun at hcomp
            let F : Lir.Func :=
              { name, params := (List.range b0.params.length).map (sup + ·), results := 1,
                blocks := (addTailLoopCompaction (procs.shr + 1) (procs.shr + 2) (procs.shr + 3)
                  (b0.params.map fun (v, _) => (cert.funCert f).varRep v != .word)
                  { name := s!"f{f}", params := (List.range b0.params.length).map (sup + ·), results := 1,
                    blocks := (entry0 ++ body).toArray, conv := .internal }).blocks.toList.toArray,
                conv }
            have hblocks : F.blocks = (entry0 ++ body).toArray := by
              show (addTailLoopCompaction _ _ _ _ _).blocks.toList.toArray = (entry0 ++ body).toArray
              rw [hcomp]
            refine ⟨_, (loweredRepBig_of (F := F) hrc (entry := entry0) (first := 1) hm
              (by rw [hmerged]; exact hc) hr (by rw [hsupOf]; omega) hblocks rfl ?_).1⟩
            intro b0' hb0'
            rw [hb0] at hb0'; cases hb0'
            refine Or.inr ⟨hmerged, ?_, by simp, ?_, ?_, by simp [F]⟩
            · rw [hblocks]; simp [entry0, hs0, F]
            · exact List.Pairwise.map _ (fun a b h e => h (by simp at e; omega)) List.nodup_range
            · intro p hp
              simp only [F, List.mem_map, List.mem_range] at hp
              obtain ⟨a, -, rfl⟩ := hp; rw [hsupOf]; omega

end IxCC.Rt.BigNat

