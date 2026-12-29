import IxDE.AgentM.Core
import IxDE.AgentM.Meter

/-!
# `IxDE.AgentM.Turn` — Turn Resumption by Replay & Restart-Safe Metering

Ported from `Ant.ix` / `Cybernet.ix` (`Cybernetix/Harness/Turn.lean`, `Episode.lean`) and
upgraded with 12-D restart-safe `Meter` folding:

- **`Turn.resume`**: folds a committed event prefix through a plan without re-executing tools.
- **`Turn.resume_of_reaches`**: replay lands on the exact tau-normalized residual.
- **`Turn.resume_append`**: commit boundaries / crashes / restarts are semantically invisible.
- **`Turn.replay_adequate`**: `resume t tr = some (.ret a) ↔ Runs t tr a`.
- **`Turn.runs_machineRun` & `Turn.machineRun_runs`**: step-by-step replay machine realizes
  exactly the trace semantics of `AgentM`.
- **Restart-safe metering (`Turn.meter` & `Turn.meter12`)**: budget consumed is a pure fold
  over the committed prefix (`meter_append`, `meter12_append`), proving crashes/restarts can
  NEVER reset resource accounting!

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.AgentM.Turn

open IxDE.AgentM AgentM

variable {S : Sig} {α : Type}

/-- Strip leading `tau` ticks; resumption always stops at `ret` or `vis`. -/
def skipTaus : AgentM S α → AgentM S α
  | .tau t => skipTaus t
  | t => t

/-- Resume a plan against a recorded event prefix. `none` means corrupt or mismatched log. -/
def resume [DecidableEq S.Op] (t : AgentM S α) :
    List (Event S) → Option (AgentM S α)
  | [] => some (skipTaus t)
  | e :: tr =>
    match skipTaus t with
    | .vis o k => if h : o = e.1 then resume (k (h ▸ e.2)) tr else none
    | _ => none

/-- Partial execution relation: from `t`, recorded responses `tr` reach residual `u`. -/
inductive Reaches : AgentM S α → List (Event S) → AgentM S α → Prop where
  | refl (t : AgentM S α) : Reaches t [] t
  | tau {t u : AgentM S α} {tr} : Reaches t tr u → Reaches (.tau t) tr u
  | vis {o : S.Op} {k : S.Res o → AgentM S α} {r tr u} :
      Reaches (k r) tr u → Reaches (.vis o k) (⟨o, r⟩ :: tr) u

@[simp] theorem resume_tau [DecidableEq S.Op] (t : AgentM S α) (tr : List (Event S)) :
    resume (.tau t) tr = resume t tr := by
  cases tr <;> simp [resume, skipTaus]

@[simp] theorem skipTaus_idem (t : AgentM S α) : skipTaus (skipTaus t) = skipTaus t := by
  induction t with
  | ret _ => rfl
  | tau t ih => simpa [skipTaus] using ih
  | vis _ _ => rfl

theorem skipTaus_ne_tau (t t' : AgentM S α) : skipTaus t ≠ .tau t' := by
  induction t with
  | ret _ => simp [skipTaus]
  | tau t ih => simpa [skipTaus] using ih
  | vis _ _ => simp [skipTaus]

theorem resume_skipTaus [DecidableEq S.Op] (t : AgentM S α) (tr : List (Event S)) :
    resume (skipTaus t) tr = resume t tr := by
  cases tr <;> simp [resume, skipTaus_idem]

/-- **Replay soundness**: replaying a recorded prefix lands deterministically on the residual. -/
theorem resume_of_reaches [DecidableEq S.Op] {t u : AgentM S α} {tr : List (Event S)}
    (h : Reaches t tr u) : resume t tr = some (skipTaus u) := by
  induction h with
  | refl _ => rfl
  | tau _ ih => rw [resume_tau]; exact ih
  | @vis o k r tr u _ ih =>
      show resume (.vis o k) (⟨o, r⟩ :: tr) = some (skipTaus u)
      simp only [resume, skipTaus, ↓reduceDIte]
      exact ih

/-- **Turn-chopping adequacy (`resume_append`)**: replaying `tr₁` and resuming `tr₂`
    equals replaying `tr₁ ++ tr₂`. Crash/restart boundaries cannot change plan semantics! -/
theorem resume_append [DecidableEq S.Op] (t : AgentM S α) (tr₁ tr₂ : List (Event S)) :
    resume t (tr₁ ++ tr₂) = (resume t tr₁).bind fun u => resume u tr₂ := by
  induction tr₁ generalizing t with
  | nil => simp [resume, Option.bind, resume_skipTaus]
  | cons e tr₁ ih =>
      show resume t (e :: (tr₁ ++ tr₂)) = _
      simp only [resume]
      cases skipTaus t with
      | ret _ => rfl
      | tau _ => rfl
      | vis o k =>
          by_cases h : o = e.1
          · simp only [h, ↓reduceDIte]; exact ih _
          · simp only [h, ↓reduceDIte]; rfl

theorem Reaches.trans {t u v : AgentM S α} {tr₁ tr₂ : List (Event S)}
    (h₁ : Reaches t tr₁ u) (h₂ : Reaches u tr₂ v) : Reaches t (tr₁ ++ tr₂) v := by
  induction h₁ with
  | refl _ => exact h₂
  | tau _ ih => exact .tau (ih h₂)
  | vis _ ih => exact .vis (ih h₂)

theorem Reaches.toSkipTaus (t : AgentM S α) : Reaches t [] (skipTaus t) := by
  induction t with
  | ret _ => exact .refl _
  | tau _ ih => exact .tau ih
  | vis _ _ => exact .refl _

theorem runs_of_skipTaus {u : AgentM S α} {tr : List (Event S)} {a : α}
    (h : Runs (skipTaus u) tr a) : Runs u tr a := by
  induction u with
  | ret _ => exact h
  | tau _ ih => exact .tau (ih (by simpa [skipTaus] using h))
  | vis _ _ => exact h

theorem runs_toReaches {t : AgentM S α} {tr : List (Event S)} {a : α}
    (h : Runs t tr a) : Reaches t tr (.ret a) := by
  induction h with
  | ret => exact .refl _
  | tau _ ih => exact .tau ih
  | vis _ ih => exact .vis ih

theorem resume_of_runs [DecidableEq S.Op] {t : AgentM S α} {tr : List (Event S)} {a : α}
    (h : Runs t tr a) : resume t tr = some (.ret a) := by
  simpa [skipTaus] using resume_of_reaches (runs_toReaches h)

theorem runs_of_resume [DecidableEq S.Op] {t : AgentM S α} {tr : List (Event S)} {a : α}
    (h : resume t tr = some (.ret a)) : Runs t tr a := by
  induction tr generalizing t with
  | nil =>
      have hs : skipTaus t = .ret a := by simpa [resume] using h
      exact runs_of_skipTaus (by rw [hs]; exact .ret)
  | cons e tr ih =>
      obtain ⟨o', r⟩ := e
      simp only [resume] at h
      split at h
      · rename_i o k hsk
        split at h
        · rename_i heq
          subst heq
          exact runs_of_skipTaus (by rw [hsk]; exact .vis (ih h))
        · exact absurd h (by simp)
      · exact absurd h (by simp)

/-- **Replay adequacy**: replaying a recorded log to `.ret a` is equivalent to `Runs t tr a`. -/
theorem replay_adequate [DecidableEq S.Op] {t : AgentM S α} {tr : List (Event S)} {a : α} :
    resume t tr = some (.ret a) ↔ Runs t tr a :=
  ⟨runs_of_resume, resume_of_runs⟩

/-! ## Step-by-Step Replay Machine & Restart-Safe Metering -/

inductive TurnOutput (S : Sig) (α : Type) where
  | need (o : S.Op)
  | done (a : α)
  | stuck

structure TurnState (S : Sig) where
  events : List (Event S)

def machineStep [DecidableEq S.Op] (plan : AgentM S α) (st : TurnState S) : TurnOutput S α :=
  match resume plan st.events with
  | none => .stuck
  | some u =>
    match skipTaus u with
    | .ret a => .done a
    | .vis o _ => .need o
    | .tau _ => .stuck

def TurnState.feed (st : TurnState S) (e : Event S) : TurnState S :=
  ⟨st.events ++ [e]⟩

/-- Scalar restart-safe meter: pure fold over committed prefix. -/
def meter (c : S.Op → Nat) (st : TurnState S) : Nat :=
  traceCost c st.events

theorem meter_feed (c : S.Op → Nat) (st : TurnState S) (e : Event S) :
    meter c (st.feed e) = meter c st + c e.1 := by
  simp [meter, TurnState.feed, traceCost_append, traceCost]

/-- **Crash/restart cannot reset scalar budget**: splitting a committed prefix at any
    crash boundary `tr₁ ++ tr₂` preserves total meter identically. -/
theorem meter_append (c : S.Op → Nat) (tr₁ tr₂ : List (Event S)) :
    meter c ⟨tr₁ ++ tr₂⟩ = meter c ⟨tr₁⟩ + meter c ⟨tr₂⟩ :=
  traceCost_append c tr₁ tr₂

/-- 12-D restart-safe `Meter` fold over a committed event prefix (fail-closed on `UInt64` overflow). -/
def meter12 (price : S.Op → Meter) : List (Event S) → Option Meter
  | [] => some Meter.zero
  | e :: rest => do
      let tail ← meter12 price rest
      (price e.1).checkedAdd tail

private theorem meter_checkedAdd_zero_right (m : Meter) :
    m.checkedAdd Meter.zero = some m := by
  have h0 : ∀ w : UInt64, Meter.addU64? w 0 = some w := by
    intro w
    have hlt : w.toNat < UInt64.size := w.toBitVec.isLt
    simp [Meter.addU64?, hlt]
  cases m
  simp [Meter.checkedAdd, Meter.zero, h0]

theorem meter_checkedAdd_assoc (a b c : Meter) :
    (a.checkedAdd b).bind (·.checkedAdd c) = (b.checkedAdd c).bind (a.checkedAdd ·) := by
  cases hL : (a.checkedAdd b).bind (·.checkedAdd c) with
  | some mL =>
    cases hR : (b.checkedAdd c).bind (a.checkedAdd ·) with
    | some mR =>
      congr 1
      simp only [Bind.bind, pure, Option.bind_eq_some_iff, Meter.checkedAdd, Option.some.injEq] at hL hR
      rcases hL with ⟨ab, ⟨l1, hl1, l2, hl2, l3, hl3, l4, hl4, l5, hl5, l6, hl6,
        l7, hl7, l8, hl8, l9, hl9, l10, hl10, l11, hl11, l12, hl12, rfl⟩,
        m1, hm1, m2, hm2, m3, hm3, m4, hm4, m5, hm5, m6, hm6,
        m7, hm7, m8, hm8, m9, hm9, m10, hm10, m11, hm11, m12, hm12, rfl⟩
      rcases hR with ⟨bc, ⟨r1, hr1, r2, hr2, r3, hr3, r4, hr4, r5, hr5, r6, hr6,
        r7, hr7, r8, hr8, r9, hr9, r10, hr10, r11, hr11, r12, hr12, rfl⟩,
        n1, hn1, n2, hn2, n3, hn3, n4, hn4, n5, hn5, n6, hn6,
        n7, hn7, n8, hn8, n9, hn9, n10, hn10, n11, hn11, n12, hn12, rfl⟩
      have eqU : ∀ {x y z u v : UInt64},
          Meter.addU64? x y = some u → Meter.addU64? u z = some v →
          ∀ {u' v' : UInt64}, Meter.addU64? y z = some u' → Meter.addU64? x u' = some v' →
          v = v' := by
        intro x y z u v h1 h2 u' v' h3 h4
        apply UInt64.toNat_inj.mp
        have a1 := (Meter.addU64?_some_iff.mp h1).2
        have a2 := (Meter.addU64?_some_iff.mp h2).2
        have a3 := (Meter.addU64?_some_iff.mp h3).2
        have a4 := (Meter.addU64?_some_iff.mp h4).2
        omega
      congr 1
      · exact eqU hl1 hm1 hr1 hn1
      · exact eqU hl2 hm2 hr2 hn2
      · exact eqU hl3 hm3 hr3 hn3
      · exact eqU hl4 hm4 hr4 hn4
      · exact eqU hl5 hm5 hr5 hn5
      · exact eqU hl6 hm6 hr6 hn6
      · exact eqU hl7 hm7 hr7 hn7
      · exact eqU hl8 hm8 hr8 hn8
      · exact eqU hl9 hm9 hr9 hn9
      · exact eqU hl10 hm10 hr10 hn10
      · exact eqU hl11 hm11 hr11 hn11
      · exact eqU hl12 hm12 hr12 hn12
    | none =>
      exfalso
      have okAxis : ∀ {x y z u v : UInt64},
          Meter.addU64? x y = some u → Meter.addU64? u z = some v →
          ∃ u' v', Meter.addU64? y z = some u' ∧ Meter.addU64? x u' = some v' := by
        intro x y z u v h1 h2
        have h1' := Meter.addU64?_some_iff.mp h1
        have h2' := Meter.addU64?_some_iff.mp h2
        have hyz : y.toNat + z.toNat < UInt64.size := by omega
        refine ⟨y + z, x + (y + z), ?_, ?_⟩
        · simp only [Meter.addU64?, hyz, ↓reduceIte]
        · have hyzEq : (y + z).toNat = y.toNat + z.toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt hyz]
          have hxyz : x.toNat + (y + z).toNat < UInt64.size := by omega
          simp only [Meter.addU64?, hxyz, ↓reduceIte]
      simp only [Bind.bind, pure, Option.bind_eq_some_iff, Meter.checkedAdd, Option.some.injEq] at hL
      rcases hL with ⟨ab, ⟨l1, hl1, l2, hl2, l3, hl3, l4, hl4, l5, hl5, l6, hl6,
        l7, hl7, l8, hl8, l9, hl9, l10, hl10, l11, hl11, l12, hl12, rfl⟩,
        m1, hm1, m2, hm2, m3, hm3, m4, hm4, m5, hm5, m6, hm6,
        m7, hm7, m8, hm8, m9, hm9, m10, hm10, m11, hm11, m12, hm12, rfl⟩
      obtain ⟨r1, n1, hr1, hn1⟩ := okAxis hl1 hm1
      obtain ⟨r2, n2, hr2, hn2⟩ := okAxis hl2 hm2
      obtain ⟨r3, n3, hr3, hn3⟩ := okAxis hl3 hm3
      obtain ⟨r4, n4, hr4, hn4⟩ := okAxis hl4 hm4
      obtain ⟨r5, n5, hr5, hn5⟩ := okAxis hl5 hm5
      obtain ⟨r6, n6, hr6, hn6⟩ := okAxis hl6 hm6
      obtain ⟨r7, n7, hr7, hn7⟩ := okAxis hl7 hm7
      obtain ⟨r8, n8, hr8, hn8⟩ := okAxis hl8 hm8
      obtain ⟨r9, n9, hr9, hn9⟩ := okAxis hl9 hm9
      obtain ⟨r10, n10, hr10, hn10⟩ := okAxis hl10 hm10
      obtain ⟨r11, n11, hr11, hn11⟩ := okAxis hl11 hm11
      obtain ⟨r12, n12, hr12, hn12⟩ := okAxis hl12 hm12
      simp [Meter.checkedAdd, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12,
        hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12] at hR
  | none =>
    cases hR : (b.checkedAdd c).bind (a.checkedAdd ·) with
    | none => rfl
    | some mR =>
      exfalso
      have okAxis : ∀ {x y z u' v' : UInt64},
          Meter.addU64? y z = some u' → Meter.addU64? x u' = some v' →
          ∃ u v, Meter.addU64? x y = some u ∧ Meter.addU64? u z = some v := by
        intro x y z u' v' h1 h2
        have h1' := Meter.addU64?_some_iff.mp h1
        have h2' := Meter.addU64?_some_iff.mp h2
        have hxy : x.toNat + y.toNat < UInt64.size := by omega
        refine ⟨x + y, (x + y) + z, ?_, ?_⟩
        · simp only [Meter.addU64?, hxy, ↓reduceIte]
        · have hxyEq : (x + y).toNat = x.toNat + y.toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt hxy]
          have hxyz : (x + y).toNat + z.toNat < UInt64.size := by omega
          simp only [Meter.addU64?, hxyz, ↓reduceIte]
      simp only [Bind.bind, pure, Option.bind_eq_some_iff, Meter.checkedAdd, Option.some.injEq] at hR
      rcases hR with ⟨bc, ⟨r1, hr1, r2, hr2, r3, hr3, r4, hr4, r5, hr5, r6, hr6,
        r7, hr7, r8, hr8, r9, hr9, r10, hr10, r11, hr11, r12, hr12, rfl⟩,
        n1, hn1, n2, hn2, n3, hn3, n4, hn4, n5, hn5, n6, hn6,
        n7, hn7, n8, hn8, n9, hn9, n10, hn10, n11, hn11, n12, hn12, rfl⟩
      obtain ⟨l1, m1, hl1, hm1⟩ := okAxis hr1 hn1
      obtain ⟨l2, m2, hl2, hm2⟩ := okAxis hr2 hn2
      obtain ⟨l3, m3, hl3, hm3⟩ := okAxis hr3 hn3
      obtain ⟨l4, m4, hl4, hm4⟩ := okAxis hr4 hn4
      obtain ⟨l5, m5, hl5, hm5⟩ := okAxis hr5 hn5
      obtain ⟨l6, m6, hl6, hm6⟩ := okAxis hr6 hn6
      obtain ⟨l7, m7, hl7, hm7⟩ := okAxis hr7 hn7
      obtain ⟨l8, m8, hl8, hm8⟩ := okAxis hr8 hn8
      obtain ⟨l9, m9, hl9, hm9⟩ := okAxis hr9 hn9
      obtain ⟨l10, m10, hl10, hm10⟩ := okAxis hr10 hn10
      obtain ⟨l11, m11, hl11, hm11⟩ := okAxis hr11 hn11
      obtain ⟨l12, m12, hl12, hm12⟩ := okAxis hr12 hn12
      simp [Meter.checkedAdd, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12,
        hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12] at hL

/-- **12-D restart-safe budget conservation**: splitting an event log across a crash/restart
    boundary `tr₁ ++ tr₂` yields the exact checked sum of the 12-D meters of `tr₁` and `tr₂`. -/
theorem meter12_append (price : S.Op → Meter) (tr₁ tr₂ : List (Event S)) :
    meter12 price (tr₁ ++ tr₂) =
      (meter12 price tr₁).bind fun m₁ =>
        (meter12 price tr₂).bind fun m₂ => m₁.checkedAdd m₂ := by
  induction tr₁ with
  | nil =>
      simp only [List.nil_append, meter12, Option.bind_some]
      cases hm₂ : meter12 price tr₂ with
      | none => rfl
      | some m₂ =>
          have h0 : Meter.zero.checkedAdd m₂ = some m₂ := by
            have h0u : ∀ w : UInt64, Meter.addU64? 0 w = some w := by
              intro w
              have hlt : w.toNat < UInt64.size := w.toBitVec.isLt
              simp [Meter.addU64?, hlt]
            cases m₂
            simp [Meter.checkedAdd, Meter.zero, h0u]
          simp [h0]
  | cons e rest ih =>
      simp only [List.cons_append, meter12, Bind.bind, Option.bind, ih]
      cases h1 : meter12 price rest with
      | none => simp
      | some m₁ =>
          cases h2 : meter12 price tr₂ with
          | none =>
              cases hadd : (price e.1).checkedAdd m₁ <;> simp [hadd]
          | some m₂ =>
              exact (meter_checkedAdd_assoc (price e.1) m₁ m₂).symm

/-- Drive the replay machine against a deterministic environment. -/
def machineRun [DecidableEq S.Op] (plan : AgentM S α)
    (env : ∀ o : S.Op, S.Res o) : Nat → TurnState S → Option α
  | 0, _ => none
  | n + 1, st =>
    match machineStep plan st with
    | .done a => some a
    | .need o => machineRun plan env n (st.feed ⟨o, env o⟩)
    | .stuck => none

def Consistent (env : ∀ o : S.Op, S.Res o) (tr : List (Event S)) : Prop :=
  ∀ e ∈ tr, e.2 = env e.1

/-- **Machine completeness**: every env-consistent run is realized by `machineRun`. -/
theorem runs_machineRun [DecidableEq S.Op] {plan : AgentM S α} {env : ∀ o : S.Op, S.Res o} :
    ∀ {u : AgentM S α} {p tr : List (Event S)} {a : α},
      Reaches plan p u → Runs u tr a → Consistent env tr →
      machineRun plan env (tr.length + 1) ⟨p⟩ = some a := by
  intro u p tr a hre hru hc
  induction hru generalizing p with
  | @ret a =>
      show machineRun plan env 1 ⟨p⟩ = some a
      simp [machineRun, machineStep, resume_of_reaches hre, skipTaus]
  | @tau t tr a _ ih =>
      exact ih (by simpa using hre.trans (Reaches.tau (.refl t))) hc
  | @vis o k r tr a _ ih =>
      have hstep : machineStep plan ⟨p⟩ = .need o := by
        simp [machineStep, resume_of_reaches hre, skipTaus]
      have hr : r = env o := hc ⟨o, r⟩ (by simp)
      have hre' : Reaches plan (p ++ [⟨o, env o⟩]) (k r) := by
        rw [← hr]
        exact hre.trans (.vis (.refl _))
      simp only [List.length_cons, machineRun, hstep]
      exact ih hre' fun e he => hc e (by simp [he])

/-- **Machine soundness**: every result of `machineRun` corresponds to a genuine `Runs` trace. -/
theorem machineRun_runs [DecidableEq S.Op] {plan : AgentM S α} {env : ∀ o : S.Op, S.Res o} :
    ∀ {n : Nat} {p : List (Event S)} {u : AgentM S α} {a : α},
      Reaches plan p u → machineRun plan env n ⟨p⟩ = some a →
      ∃ tr, Runs u tr a ∧ Consistent env tr := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact absurd h (by simp [machineRun])
  | succ n ih =>
      intro p u a hre hrun
      rw [machineRun] at hrun
      have hres : resume plan p = some (skipTaus u) := resume_of_reaches hre
      match hsk : skipTaus u with
      | .ret a' =>
          rw [show machineStep plan ⟨p⟩ = .done a' by
            simp [machineStep, hres, hsk, skipTaus]] at hrun
          cases hrun
          exact ⟨[], runs_of_skipTaus (by rw [hsk]; exact .ret),
            fun _ he => absurd he (by simp)⟩
      | .tau t' => exact absurd hsk (skipTaus_ne_tau u t')
      | .vis o k =>
          rw [show machineStep plan ⟨p⟩ = .need o by
            simp [machineStep, hres, hsk, skipTaus]] at hrun
          have h₁ : Reaches u [⟨o, env o⟩] (k (env o)) := by
            have h₂ : Reaches (skipTaus u) [⟨o, env o⟩] (k (env o)) := by
              rw [hsk]; exact .vis (.refl _)
            simpa using (Reaches.toSkipTaus u).trans h₂
          obtain ⟨tr, hr, hcons⟩ := ih (hre.trans h₁) hrun
          refine ⟨⟨o, env o⟩ :: tr, runs_of_skipTaus (by rw [hsk]; exact .vis hr), ?_⟩
          intro e he
          rcases List.mem_cons.mp he with rfl | h
          · rfl
          · exact hcons e h

end IxDE.AgentM.Turn
