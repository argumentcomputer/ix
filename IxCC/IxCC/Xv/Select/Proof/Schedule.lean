import IxCC.Xv.Select.Schedule
import IxCC.Xv.Select.Proof.XvSteps
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Soundness of Translation-Validated Intra-Block DAG Instruction Scheduler (`Xv.Select.Proof.Schedule`)

Proves that every adjacent swap accepted by `canSwap` preserves execution up to
pointwise register-environment equality (`EnvRel`), lifts that across
`swapAt`, `applyValidSwaps`, `scheduleSeg`, and `scheduleBody`, and establishes
whole-program lock-step simulation `optProgram_sim` (`Sem.Sim Eq id`) without
trusting the untrusted DAG scheduler (`planOrder`, `orderToSwaps`).
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof.Schedule

open IxCC.X86 (Memory)
open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.Xv
open IxCC.Xv.Select.Schedule

/-! ## 1. Pointwise environment equality (`EnvRel`) and `execXmmSeq` -/

/-- Pointwise equality of virtual-register environments. -/
def EnvRel (ρ σ : Env) : Prop :=
  ∀ r : VReg, ρ[r]? = σ[r]?

theorem EnvRel.refl (ρ : Env) : EnvRel ρ ρ := fun _ => rfl
theorem EnvRel.symm {ρ σ : Env} (h : EnvRel ρ σ) : EnvRel σ ρ := fun r => (h r).symm
theorem EnvRel.trans {ρ σ τ : Env} (h1 : EnvRel ρ σ) (h2 : EnvRel σ τ) : EnvRel ρ τ :=
  fun r => (h1 r).trans (h2 r)

theorem EnvRel.insert {ρ σ : Env} (h : EnvRel ρ σ) (x : VReg) (v : Word) :
    EnvRel (ρ.insert x v) (σ.insert x v) := by
  intro r
  by_cases hxr : x = r
  · subst hxr; simp
  · simp [Std.HashMap.getElem?_insert, hxr, h r]

private def execXmmSeq (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word) :
    List (Inst VReg) → Option (Env × X86.Xmms × Memory)
  | [] => some (ρ, xmms, mem)
  | i :: is => do
      let (ρ', xmms', mem') ← Inst.execXmm ρ xmms mem ctx i
      execXmmSeq ρ' xmms' mem' ctx is

private theorem execXmmSeq_append {ρ ρ' : Env} {xmms xmms' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} :
    ∀ {is js : List (Inst VReg)},
      execXmmSeq ρ xmms mem ctx is = some (ρ', xmms', mem') →
      execXmmSeq ρ xmms mem ctx (is ++ js) = execXmmSeq ρ' xmms' mem' ctx js
  | [], _, h => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | i :: is, js, h => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := h
      simp only [List.cons_append, execXmmSeq, bind, h1, Option.bind_some]
      exact execXmmSeq_append hrest

/-! ## 2. Footprint, memory-effect, and `execBound` lemmas -/

private theorem readBack_not_mem (core : X86.Core) {ρ : Env} {reads : List (VReg × X86.GPR)}
    {r : VReg} (hr : ∀ p ∈ reads, p.1 ≠ r) :
    (readBack core ρ reads)[r]? = ρ[r]? := by
  induction reads generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
      rw [readBack, List.foldl_cons]
      have h1 : p.1 ≠ r := hr p (.head _)
      have h2 := ih (ρ := ρ.insert p.1 (core.readReg p.2)) (fun q hq => hr q (.tail _ hq))
      rw [readBack] at h2
      rw [h2]
      simp [Std.HashMap.getElem?_insert, h1]

private theorem readBack_mem_eq (core : X86.Core) {ρ σ : Env} {reads : List (VReg × X86.GPR)}
    {r : VReg} (hr : ∃ p ∈ reads, p.1 = r) :
    (readBack core ρ reads)[r]? = (readBack core σ reads)[r]? := by
  induction reads generalizing ρ σ with
  | nil => obtain ⟨_, hp, _⟩ := hr; cases hp
  | cons p ps ih =>
      simp only [readBack, List.foldl_cons]
      by_cases hps : ∃ q ∈ ps, q.1 = r
      · exact ih (ρ := ρ.insert p.1 (core.readReg p.2)) (σ := σ.insert p.1 (core.readReg p.2)) hps
      · have hp1 : p.1 = r := by
          obtain ⟨q, hq, hqr⟩ := hr
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact hqr
          · exact absurd ⟨q, hq', hqr⟩ hps
        have hnot : ∀ q ∈ ps, q.1 ≠ r := fun q hq hqr => hps ⟨q, hq, hqr⟩
        have hL := readBack_not_mem core (ρ := ρ.insert p.1 (core.readReg p.2)) hnot
        have hR := readBack_not_mem core (ρ := σ.insert p.1 (core.readReg p.2)) hnot
        rw [readBack] at hL hR
        rw [hL, hR]
        subst hp1; simp

private theorem readBack_congr (core : X86.Core) {ρ σ : Env} (h : EnvRel ρ σ)
    (reads : List (VReg × X86.GPR)) :
    EnvRel (readBack core ρ reads) (readBack core σ reads) := by
  induction reads generalizing ρ σ with
  | nil => exact h
  | cons p ps ih => exact ih (h.insert p.1 (core.readReg p.2))

private theorem bindSlots_cons_inv {s : X86.Slot} {ss : List X86.Slot} {ds : List VReg} {as : List (XArg VReg)}
    {bs : List (Bound VReg)} {ds' : List VReg} {as' : List (XArg VReg)}
    (h : bindSlots (s :: ss) ds as = some (bs, ds', as')) :
    (∃ a as0 bs1, (s.role = .read ∨ s.role = .address) ∧ as = a :: as0 ∧
      bindSlots ss ds as0 = some (bs1, ds', as') ∧ bs = .input s a :: bs1) ∨
    (∃ a x ds0 as0 bs1, s.role = .readWrite ∧ as = .r a :: as0 ∧ ds = x :: ds0 ∧
      bindSlots ss ds0 as0 = some (bs1, ds', as') ∧ bs = .tied s a x :: bs1) ∨
    (∃ m as0 bs1, (s.role = .readWrite ∨ s.role = .write) ∧ as = .m m :: as0 ∧
      bindSlots ss ds as0 = some (bs1, ds', as') ∧ bs = .memory s m :: bs1) ∨
    (∃ x ds0 bs1, s.role = .write ∧ ds = x :: ds0 ∧
      bindSlots ss ds0 as = some (bs1, ds', as') ∧ bs = .output s x :: bs1) := by
  unfold bindSlots at h
  cases hrole : s.role with
  | read =>
      simp only [hrole] at h
      cases as with
      | nil => cases h
      | cons a as0 =>
          cases hsub : bindSlots ss ds as0 with
          | none => simp [hsub] at h
          | some res =>
              rcases res with ⟨bs1, ds1, as1⟩
              simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .inl ⟨a, as0, bs1, .inl rfl, rfl, hsub, rfl⟩
  | address =>
      simp only [hrole] at h
      cases as with
      | nil => cases h
      | cons a as0 =>
          cases hsub : bindSlots ss ds as0 with
          | none => simp [hsub] at h
          | some res =>
              rcases res with ⟨bs1, ds1, as1⟩
              simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .inl ⟨a, as0, bs1, .inr rfl, rfl, hsub, rfl⟩
  | readWrite =>
      simp only [hrole] at h
      cases as with
      | nil => cases h
      | cons a as0 =>
          cases a with
          | r ra =>
              cases ds with
              | nil => cases h
              | cons x ds0 =>
                  cases hsub : bindSlots ss ds0 as0 with
                  | none => simp [hsub] at h
                  | some res =>
                      rcases res with ⟨bs1, ds1, as1⟩
                      simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl⟩ := h
                      exact .inr (.inl ⟨ra, x, ds0, as0, bs1, rfl, rfl, rfl, hsub, rfl⟩)
          | m am =>
              cases hsub : bindSlots ss ds as0 with
              | none => simp [hsub] at h
              | some res =>
                  rcases res with ⟨bs1, ds1, as1⟩
                  simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  exact .inr (.inr (.inl ⟨am, as0, bs1, .inl rfl, rfl, hsub, rfl⟩))
          | i _ => cases h
  | write =>
      simp only [hrole] at h
      cases as with
      | nil =>
          cases ds with
          | nil => cases h
          | cons x ds0 =>
              cases hsub : bindSlots ss ds0 [] with
              | none => simp [hsub] at h
              | some res =>
                  rcases res with ⟨bs1, ds1, as1⟩
                  simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  exact .inr (.inr (.inr ⟨x, ds0, bs1, rfl, rfl, hsub, rfl⟩))
      | cons a as0 =>
          cases a with
          | m am =>
              by_cases hm : s.kinds.contains .mem = true
              · simp only [hm, ↓reduceIte] at h
                cases hsub : bindSlots ss ds as0 with
                | none => simp [hsub] at h
                | some res =>
                    rcases res with ⟨bs1, ds1, as1⟩
                    simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl⟩ := h
                    exact .inr (.inr (.inl ⟨am, as0, bs1, .inr rfl, rfl, hsub, rfl⟩))
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
                cases ds with
                | nil => cases h
                | cons x ds0 =>
                    cases hsub : bindSlots ss ds0 (.m am :: as0) with
                    | none => simp [hsub] at h
                    | some res =>
                        rcases res with ⟨bs1, ds1, as1⟩
                        simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl, rfl⟩ := h
                        exact .inr (.inr (.inr ⟨x, ds0, bs1, rfl, rfl, hsub, rfl⟩))
          | r rx =>
              cases ds with
              | nil => cases h
              | cons x ds0 =>
                  cases hsub : bindSlots ss ds0 (.r rx :: as0) with
                  | none => simp [hsub] at h
                  | some res =>
                      rcases res with ⟨bs1, ds1, as1⟩
                      simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl⟩ := h
                      exact .inr (.inr (.inr ⟨x, ds0, bs1, rfl, rfl, hsub, rfl⟩))
          | i w =>
              cases ds with
              | nil => cases h
              | cons x ds0 =>
                  cases hsub : bindSlots ss ds0 (.i w :: as0) with
                  | none => simp [hsub] at h
                  | some res =>
                      rcases res with ⟨bs1, ds1, as1⟩
                      simp only [Functor.map, Option.map, hsub, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl⟩ := h
                      exact .inr (.inr (.inr ⟨x, ds0, bs1, rfl, rfl, hsub, rfl⟩))

private theorem bindImplicits_cons_inv {imp : X86.Implicit} {imps : List X86.Implicit}
    {ds : List VReg} {as : List (XArg VReg)} {bs : List (Bound VReg)}
    (h : bindImplicits (imp :: imps) ds as = some bs) :
    (∃ a x ds0 as0 bs1, as = .r a :: as0 ∧ ds = x :: ds0 ∧
      bindImplicits imps ds0 as0 = some bs1 ∧ bs = .fixedTied imp a x :: bs1) ∨
    (∃ a as0 bs1, as = .r a :: as0 ∧
      bindImplicits imps ds as0 = some bs1 ∧ bs = .fixedUse imp a :: bs1) ∨
    (∃ x ds0 bs1, ds = x :: ds0 ∧
      bindImplicits imps ds0 as = some bs1 ∧ bs = .fixedDef imp x :: bs1) := by
  unfold bindImplicits at h
  cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
  · cases h
  · cases ds with
    | nil => cases h
    | cons x ds0 =>
        cases hsub : bindImplicits imps ds0 as with
        | none => simp [hsub] at h
        | some bs1 => simp only [Functor.map, Option.map, hsub, Option.some.injEq] at h; subst h; exact .inr (.inr ⟨x, ds0, bs1, rfl, hsub, rfl⟩)
  · cases as with
    | nil => cases h
    | cons a as0 =>
        cases a with
        | r ra =>
            cases hsub : bindImplicits imps ds as0 with
            | none => simp [hsub] at h
            | some bs1 => simp only [Functor.map, Option.map, hsub, Option.some.injEq] at h; subst h; exact .inr (.inl ⟨ra, as0, bs1, rfl, hsub, rfl⟩)
        | m _ | i _ => cases h
  · cases as with
    | nil => cases h
    | cons a as0 =>
        cases a with
        | r ra =>
            cases ds with
            | nil => cases h
            | cons x ds0 =>
                cases hsub : bindImplicits imps ds0 as0 with
                | none => simp [hsub] at h
                | some bs1 => simp only [Functor.map, Option.map, hsub, Option.some.injEq] at h; subst h; exact .inl ⟨ra, x, ds0, as0, bs1, rfl, rfl, hsub, rfl⟩
        | m _ | i _ => cases h

private theorem bindSlots_uses_defs (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
    (bs : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg))
    (h : bindSlots ss ds as = some (bs, ds', as')) :
    (∀ b ∈ bs, ∀ u ∈ b.uses, u ∈ xargsRegs as) ∧
    (∀ u ∈ xargsRegs as', u ∈ xargsRegs as) ∧
    (∀ b ∈ bs, ∀ d ∈ b.defs, d ∈ ds) ∧
    (∀ d ∈ ds', d ∈ ds) := by
  induction ss generalizing ds as bs ds' as' with
  | nil =>
      simp only [bindSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨(fun _ hb => nomatch hb), (fun _ hu => hu), (fun _ hb => nomatch hb), (fun _ hd => hd)⟩
  | cons s ss ih =>
      rcases bindSlots_cons_inv h with
        ⟨a, as0, bs1, _, rfl, hsub, rfl⟩ |
        ⟨a, x, ds0, as0, bs1, _, rfl, rfl, hsub, rfl⟩ |
        ⟨m, as0, bs1, _, rfl, hsub, rfl⟩ |
        ⟨x, ds0, bs1, _, rfl, hsub, rfl⟩
      · obtain ⟨hu1, hu2, hd1, hd2⟩ := ih ds as0 bs1 ds' as' hsub
        refine ⟨fun b hb u hu => ?_, fun u hu => List.mem_append_right _ (hu2 u hu), fun b hb d hd => ?_, hd2⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · exact List.mem_append_left _ hu
          · exact List.mem_append_right _ (hu1 b hb' u hu)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · cases hd
          · exact hd1 b hb' d hd
      · obtain ⟨hu1, hu2, hd1, hd2⟩ := ih ds0 as0 bs1 ds' as' hsub
        refine ⟨fun b hb u hu => ?_, fun u hu => List.mem_append_right _ (hu2 u hu), fun b hb d hd => ?_, fun d hd => List.mem_cons_of_mem _ (hd2 d hd)⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.uses, List.mem_singleton] at hu; subst hu
            exact List.mem_append_left _ (by simp [XArg.regs])
          · exact List.mem_append_right _ (hu1 b hb' u hu)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hd1 b hb' d hd)
      · obtain ⟨hu1, hu2, hd1, hd2⟩ := ih ds as0 bs1 ds' as' hsub
        refine ⟨fun b hb u hu => ?_, fun u hu => List.mem_append_right _ (hu2 u hu), fun b hb d hd => ?_, hd2⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · exact List.mem_append_left _ hu
          · exact List.mem_append_right _ (hu1 b hb' u hu)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · cases hd
          · exact hd1 b hb' d hd
      · obtain ⟨hu1, hu2, hd1, hd2⟩ := ih ds0 as bs1 ds' as' hsub
        refine ⟨fun b hb u hu => ?_, hu2, fun b hb d hd => ?_, fun d hd => List.mem_cons_of_mem _ (hd2 d hd)⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · cases hu
          · exact hu1 b hb' u hu
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hd1 b hb' d hd)

private theorem bindImplicits_uses_defs (imps : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
    (bs : List (Bound VReg)) (h : bindImplicits imps ds as = some bs) :
    (∀ b ∈ bs, ∀ u ∈ b.uses, u ∈ xargsRegs as) ∧
    (∀ b ∈ bs, ∀ d ∈ b.defs, d ∈ ds) := by
  induction imps generalizing ds as bs with
  | nil =>
      cases ds <;> cases as <;> simp [bindImplicits] at h
      subst h; exact ⟨(fun _ hb => nomatch hb), (fun _ hb => nomatch hb)⟩
  | cons imp imps ih =>
      rcases bindImplicits_cons_inv h with
        ⟨a, x, ds0, as0, bs1, rfl, rfl, hsub, rfl⟩ |
        ⟨a, as0, bs1, rfl, hsub, rfl⟩ |
        ⟨x, ds0, bs1, rfl, hsub, rfl⟩
      · obtain ⟨hu1, hd1⟩ := ih ds0 as0 bs1 hsub
        refine ⟨fun b hb u hu => ?_, fun b hb d hd => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.uses, List.mem_singleton] at hu; subst hu
            exact List.mem_append_left _ (by simp [XArg.regs])
          · exact List.mem_append_right _ (hu1 b hb' u hu)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hd1 b hb' d hd)
      · obtain ⟨hu1, hd1⟩ := ih ds as0 bs1 hsub
        refine ⟨fun b hb u hu => ?_, fun b hb d hd => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.uses, List.mem_singleton] at hu; subst hu
            exact List.mem_append_left _ (by simp [XArg.regs])
          · exact List.mem_append_right _ (hu1 b hb' u hu)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · cases hd
          · exact hd1 b hb' d hd
      · obtain ⟨hu1, hd1⟩ := ih ds0 as bs1 hsub
        refine ⟨fun b hb u hu => ?_, fun b hb d hd => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · cases hu
          · exact hu1 b hb' u hu
        · rcases List.mem_cons.1 hb with rfl | hb'
          · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hd1 b hb' d hd)

private theorem bindRow_uses_defs {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (h : bindRow o defs args = some bs) :
    (∀ b ∈ bs, ∀ u ∈ b.uses, u ∈ xargsRegs args) ∧
    (∀ b ∈ bs, ∀ d ∈ b.defs, d ∈ defs) := by
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨bs1, ds1, as1⟩, hs, bs2, hi, rfl⟩ := h
  obtain ⟨hu1, hu2, hd1, hd2⟩ := bindSlots_uses_defs _ _ _ _ _ _ hs
  obtain ⟨hu3, hd3⟩ := bindImplicits_uses_defs _ _ _ _ hi
  refine ⟨fun b hb u hu => ?_, fun b hb d hd => ?_⟩
  · rcases List.mem_append.1 hb with h1 | h2
    · exact hu1 b h1 u hu
    · exact hu2 u (hu3 b h2 u hu)
  · rcases List.mem_append.1 hb with h1 | h2
    · exact hd1 b h1 d hd
    · exact hd2 d (hd3 b h2 d hd)

private theorem bindParts_uses_defs (ps : List (X86.Op × List VReg × List (XArg VReg)))
    (bss : List (X86.Op × List (Bound VReg))) (h : bindParts ps = some bss) :
    (∀ pt ∈ bss, ∀ b ∈ pt.2, ∀ u ∈ b.uses, u ∈ ps.flatMap (fun q => xargsRegs q.2.2)) ∧
    (∀ pt ∈ bss, ∀ b ∈ pt.2, ∀ d ∈ b.defs, d ∈ ps.flatMap (fun q => q.2.1)) := by
  induction ps generalizing bss with
  | nil => simp [bindParts] at h; subst h; exact ⟨(fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
  | cons q qs ih =>
      simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        pure, Option.some.injEq] at h
      obtain ⟨_, ⟨bs0, hbr, rfl⟩, bss', hrest, rfl⟩ := h
      obtain ⟨hu0, hd0⟩ := bindRow_uses_defs hbr
      obtain ⟨hu1, hd1⟩ := ih bss' hrest
      refine ⟨fun pt hpt b hb u hu => ?_, fun pt hpt b hb d hd => ?_⟩
      · rcases List.mem_cons.1 hpt with rfl | ht
        · exact List.mem_append_left _ (hu0 b hb u hu)
        · exact List.mem_append_right _ (hu1 pt ht b hb u hu)
      · rcases List.mem_cons.1 hpt with rfl | ht
        · exact List.mem_append_left _ (hd0 b hb d hd)
        · exact List.mem_append_right _ (hd1 pt ht b hb d hd)

private theorem placer_loads_reads (parts : List (X86.Op × List (Bound VReg)))
    (ms ms' : List (X86.Op × List X86.Arg)) (pl0 pl' : Placer)
    (hfold : parts.foldlM placePart (ms, pl0) = some (ms', pl')) :
    (∀ p ∈ pl'.loads, p ∈ pl0.loads ∨ ∃ part ∈ parts, ∃ b ∈ part.2, p.2 ∈ b.uses) ∧
    (∀ p ∈ pl'.reads, p ∈ pl0.reads ∨ ∃ part ∈ parts, ∃ b ∈ part.2, p.1 ∈ b.defs) := by
  have htake : ∀ {q0 : Placer} {r : X86.GPR} {q1 : Placer}, q0.take = some (r, q1) →
      q1.loads = q0.loads ∧ q1.reads = q0.reads := by
    intro q0 r q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; exact ⟨rfl, rfl⟩
  have huse : ∀ {q0 : Placer} {x : VReg} {r : X86.GPR} {q1 : Placer}, q0.use x = some (r, q1) →
      q1.loads = (r, x) :: q0.loads ∧ q1.reads = q0.reads := by
    intro q0 x r q1 hu
    simp only [Placer.use, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hu
    obtain ⟨⟨r', q'⟩, ht, he⟩ := hu; cases he; simp [htake ht]
  have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer},
      q0.amode am = some (m, q1) →
      (∀ p ∈ q1.loads, p ∈ q0.loads ∨ p.2 ∈ am.regs) ∧ q1.reads = q0.reads := by
    intro q0 am m q1 h
    rcases am with ⟨base, index, disp⟩
    cases base with
    | none =>
        cases index with
        | none =>
            simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hp => .inl hp, rfl⟩
        | some iv =>
            rcases iv with ⟨ix, sc⟩
            simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨r, q2⟩, hu, ri, _, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, hr⟩
            rw [hl] at hp
            rcases List.mem_cons.1 hp with rfl | hp'
            · exact .inr (by simp [Amode.regs])
            · exact .inl hp'
    | some bv =>
        cases bv with
        | ctx =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hp => .inl hp, rfl⟩
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨r, q2⟩, hu, ri, _, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact .inr (by simp [Amode.regs])
                · exact .inl hp'
        | r br =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨r1, q1'⟩, hu1, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu1
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact .inr (by simp [Amode.regs])
                · exact .inl hp'
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨r1, q1'⟩, hu1, ⟨r2, q2'⟩, hu2, ri, _, _, rfl⟩ := h
                obtain ⟨hl1, hr1⟩ := huse hu1
                obtain ⟨hl2, hr2⟩ := huse hu2
                refine ⟨fun p hp => ?_, hr2.trans hr1⟩
                rw [hl2] at hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact .inr (by simp [Amode.regs])
                · rw [hl1] at hp'
                  rcases List.mem_cons.1 hp' with rfl | hp''
                  · exact .inr (by simp [Amode.regs])
                  · exact .inl hp''
  have hbnd : ∀ {q0 : Placer} {b : Bound VReg} {a : Option X86.Arg} {q1 : Placer},
      q0.bound b = some (a, q1) →
      (∀ p ∈ q1.loads, p ∈ q0.loads ∨ p.2 ∈ b.uses) ∧
      (∀ p ∈ q1.reads, p ∈ q0.reads ∨ p.1 ∈ b.defs) := by
    intro q0 b a q1 h
    cases b with
    | input s arg =>
        cases arg with
        | r x =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
            obtain ⟨⟨r, q⟩, hu, he⟩ := h; cases he; obtain ⟨hl, hr⟩ := huse hu
            exact ⟨fun p hp => by rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | h'
                                  · exact .inr (by simp [Bound.uses, XArg.regs])
                                  · exact .inl h',
                   fun p hp => .inl (hr ▸ hp)⟩
        | m am =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
            obtain ⟨⟨m, q⟩, ha, he⟩ := h; cases he; obtain ⟨hl, hr⟩ := ham ha
            exact ⟨fun p hp => by rcases hl p hp with h' | h'
                                  · exact .inl h'
                                  · exact .inr (by simpa [Bound.uses, XArg.regs] using h'),
                   fun p hp => .inl (hr ▸ hp)⟩
        | i w => simp only [Placer.bound, pure, Option.some.injEq] at h; cases h; exact ⟨fun _ hp => .inl hp, fun _ hp => .inl hp⟩
    | memory s am =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨⟨m, q⟩, ha, he⟩ := h; cases he; obtain ⟨hl, hr⟩ := ham ha
        exact ⟨fun p hp => by rcases hl p hp with h' | h'
                              · exact .inl h'
                              · exact .inr (by simpa [Bound.uses] using h'),
               fun p hp => .inl (hr ▸ hp)⟩
    | output s x =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨⟨r, q⟩, ht, he⟩ := h; cases he; obtain ⟨hl, hr⟩ := htake ht
        exact ⟨fun p hp => .inl (hl ▸ hp),
               fun p hp => by rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.defs])
                              · exact .inl (hr ▸ h')⟩
    | tied s a x =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨⟨r, q⟩, hu, he⟩ := h; cases he; obtain ⟨hl, hr⟩ := huse hu
        exact ⟨fun p hp => by rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.uses])
                              · exact .inl h',
               fun p hp => by rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.defs])
                              · exact .inl (hr ▸ h')⟩
    | fixedUse i a =>
        simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
        exact ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.uses])
                              · exact .inl h',
               fun _ hp => .inl hp⟩
    | fixedDef i x =>
        simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
        exact ⟨fun _ hp => .inl hp,
               fun p hp => by rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.defs])
                              · exact .inl h'⟩
    | fixedTied i a x =>
        simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
        exact ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.uses])
                              · exact .inl h',
               fun p hp => by rcases List.mem_cons.1 hp with rfl | h'
                              · exact .inr (by simp [Bound.defs])
                              · exact .inl h'⟩
  have hbnds : ∀ (bs : List (Bound VReg)) (q0 : Placer) (as : List X86.Arg) (q1 : Placer),
      q0.bounds bs = some (as, q1) →
      (∀ p ∈ q1.loads, p ∈ q0.loads ∨ ∃ b ∈ bs, p.2 ∈ b.uses) ∧
      (∀ p ∈ q1.reads, p ∈ q0.reads ∨ ∃ b ∈ bs, p.1 ∈ b.defs) := by
    intro bs; induction bs with
    | nil => intro q0 _ q1 h; simp [Placer.bounds] at h; obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hp => .inl hp, fun _ hp => .inl hp⟩
    | cons b bs ih =>
        intro q0 as q1 h
        simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨a, qm⟩, h1, ⟨as', q2⟩, h2, _, rfl⟩ := h
        obtain ⟨hl1, hr1⟩ := hbnd h1
        obtain ⟨hl2, hr2⟩ := ih qm as' q2 h2
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · rcases hl2 p hp with hm | ⟨b', hb', hu'⟩
          · rcases hl1 p hm with h0 | hu0
            · exact .inl h0
            · exact .inr ⟨b, .head _, hu0⟩
          · exact .inr ⟨b', .tail _ hb', hu'⟩
        · rcases hr2 p hp with hm | ⟨b', hb', hd'⟩
          · rcases hr1 p hm with h0 | hd0
            · exact .inl h0
            · exact .inr ⟨b, .head _, hd0⟩
          · exact .inr ⟨b', .tail _ hb', hd'⟩
  induction parts generalizing ms pl0 with
  | nil =>
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hfold
      obtain ⟨_, rfl⟩ := hfold
      exact ⟨fun _ hp => .inl hp, fun _ hp => .inl hp⟩
  | cons part rest ih =>
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hfold
      obtain ⟨⟨ms1, pl1⟩, hp1, hrest⟩ := hfold
      simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
      obtain ⟨⟨as, pl1'⟩, hbs, rfl, rfl⟩ := hp1
      obtain ⟨hl1, hr1⟩ := hbnds part.2 pl0 as pl1' hbs
      obtain ⟨hl2, hr2⟩ := ih (ms ++ [(part.1, as)]) pl1' hrest
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rcases hl2 p hp with hm | ⟨pt, hpt, b, hb, hu⟩
        · rcases hl1 p hm with h0 | ⟨b, hb, hu⟩
          · exact .inl h0
          · exact .inr ⟨part, .head _, b, hb, hu⟩
        · exact .inr ⟨pt, .tail _ hpt, b, hb, hu⟩
      · rcases hr2 p hp with hm | ⟨pt, hpt, b, hb, hd⟩
        · rcases hr1 p hm with h0 | ⟨b, hb, hd⟩
          · exact .inl h0
          · exact .inr ⟨part, .head _, b, hb, hd⟩
        · exact .inr ⟨pt, .tail _ hpt, b, hb, hd⟩

/-! ### Row memory-effect lemmas -/

private theorem arg_store_nonMem_memory (before core : X86.Core) (w : X86.Width) (v : Word)
    (a : X86.Arg) (hnm : ∀ m, a ≠ .mem m) (core' : X86.Core)
    (h : a.store before w v core = .ok core') :
    core'.memory = core.memory := by
  cases a with
  | reg r => simp [X86.Arg.store] at h; subst h; cases w <;> simp [X86.Core.writeReg, X86.Core.setReg]
  | xmm x => simp [X86.Arg.store] at h; subst h; rfl
  | mem m => exact absurd rfl (hnm m)
  | imm k => simp [X86.Arg.store] at h; subst h; rfl

private theorem writeImplicits_memory (core : X86.Core) (imps : List X86.Implicit) (res : List Word) :
    (X86.writeImplicits core imps res).memory = core.memory := by
  induction imps generalizing core res with
  | nil => simp [X86.writeImplicits_nil]
  | cons imp imps ih =>
      unfold X86.writeImplicits
      split
      · rw [ih]; cases imp.width <;> simp [X86.Core.writeReg, X86.Core.setReg]
      · exact ih core res

private theorem writeImplicits_mem_indep (regs : X86.Registers) (xmms : X86.XMMRegisters)
    (zmms : X86.ZMMRegisters) (m1 m2 : Memory)
    (imps : List X86.Implicit) (res : List Word) :
    X86.writeImplicits { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } imps res =
      { X86.writeImplicits { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } imps res with memory := m2 } := by
  induction imps generalizing regs xmms res with
  | nil => simp [X86.writeImplicits_nil]
  | cons imp imps ih =>
      unfold X86.writeImplicits
      split
      · cases imp.width <;> simp only [X86.Core.writeReg, X86.Core.setReg, X86.Core.readReg] <;> exact ih _ xmms res.tail
      · exact ih regs xmms res

private theorem readSlots_mem_indep (regs : X86.Registers) (xmms : X86.XMMRegisters)
    (zmms : X86.ZMMRegisters) (m1 m2 : Memory)
    (ss : List X86.Slot) (as : List X86.Arg) (hnm : ∀ a ∈ as, ∀ m, a ≠ .mem m) :
    X86.readSlots { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } ss as =
      X86.readSlots { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } ss as := by
  induction ss generalizing as with
  | nil => rfl
  | cons s ss ih =>
      cases as with
      | nil => rfl
      | cons a as =>
          have ha : ∀ m, a ≠ .mem m := hnm a (.head _)
          have htl := ih as (fun x hx => hnm x (.tail _ hx))
          unfold X86.readSlots
          cases s.role with
          | read | readWrite =>
              have hld : a.load { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } s.width =
                  a.load { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } s.width := by
                cases a with
                | reg _ | xmm _ | imm _ => rfl
                | mem m => exact absurd rfl (ha m)
              rw [hld, htl]
          | address =>
              have had : a.address { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } =
                  a.address { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } := by
                cases a with
                | reg _ | xmm _ | imm _ => rfl
                | mem m => exact absurd rfl (ha m)
              rw [had, htl]
          | write => exact htl

private theorem writeSlots_mem_indep (bRegs : X86.Registers) (bXmms : X86.XMMRegisters)
    (bZmms : X86.ZMMRegisters) (m1 m2 : Memory)
    (ss : List X86.Slot) (regs : X86.Registers) (xmms : X86.XMMRegisters)
    (zmms : X86.ZMMRegisters) (as : List X86.Arg) (res : List Word)
    (hnm : ∀ a ∈ as, ∀ m, a ≠ .mem m) (c1 : X86.Core)
    (h : X86.writeSlots { registers := bRegs, xmms := bXmms, zmms := bZmms, memory := m1 }
          { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } ss as res = .ok c1) :
    X86.writeSlots { registers := bRegs, xmms := bXmms, zmms := bZmms, memory := m2 }
      { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } ss as res = .ok { c1 with memory := m2 } := by
  induction ss generalizing regs xmms as res with
  | nil =>
      simp only [X86.writeSlots, pure, Except.pure, Except.ok.injEq] at h ⊢
      subst h; rfl
  | cons s ss ih =>
      cases as with
      | nil =>
          simp only [X86.writeSlots, pure, Except.pure, Except.ok.injEq] at h ⊢
          subst h; rfl
      | cons a as =>
          have ha : ∀ m, a ≠ .mem m := hnm a (.head _)
          unfold X86.writeSlots at h ⊢
          cases hrole : s.role with
          | write =>
              simp only [hrole] at h
              cases a with
              | reg r =>
                  cases hw : s.width <;>
                    simp only [hw, X86.Arg.store, bind, Except.bind, X86.Core.writeReg, X86.Core.setReg, X86.Core.readReg] at h ⊢ <;>
                    exact ih _ xmms as res.tail (fun x hx => hnm x (.tail _ hx)) h
              | xmm x =>
                  simp only [X86.Arg.store, bind, Except.bind] at h ⊢
                  exact ih regs xmms as res.tail (fun x hx => hnm x (.tail _ hx)) h
              | imm k =>
                  simp only [X86.Arg.store, bind, Except.bind] at h ⊢
                  exact ih regs xmms as res.tail (fun x hx => hnm x (.tail _ hx)) h
              | mem m => exact absurd rfl (ha m)
          | readWrite =>
              simp only [hrole] at h
              cases a with
              | reg r =>
                  cases hw : s.width <;>
                    simp only [hw, X86.Arg.store, bind, Except.bind, X86.Core.writeReg, X86.Core.setReg, X86.Core.readReg] at h ⊢ <;>
                    exact ih _ xmms as res.tail (fun x hx => hnm x (.tail _ hx)) h
              | xmm x =>
                  simp only [X86.Arg.store, bind, Except.bind] at h ⊢
                  exact ih regs xmms as res.tail (fun x hx => hnm x (.tail _ hx)) h
              | imm k =>
                  simp only [X86.Arg.store, bind, Except.bind] at h ⊢
                  exact ih regs xmms as res.tail (fun x hx => hnm x (.tail _ hx)) h
              | mem m => exact absurd rfl (ha m)
          | read =>
              simp only [hrole] at h
              exact ih regs xmms as res (fun x hx => hnm x (.tail _ hx)) h
          | address =>
              simp only [hrole] at h
              exact ih regs xmms as res (fun x hx => hnm x (.tail _ hx)) h

private theorem op_exec_mem_indep {o : X86.Op} {as : List X86.Arg}
    {regs : X86.Registers} {xmms : X86.XMMRegisters} {zmms : X86.ZMMRegisters}
    {m1 : Memory} {fl fl' : X86.ByteEval.Flags} {c1 : X86.Core}
    (hst : (X86.desc o).stack = .none) (hv : (X86.desc o).vecSem = none)
    (hnm : ∀ a ∈ as, ∀ m, a ≠ .mem m)
    (h : o.exec as { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } fl = .ok (c1, fl')) :
    ∀ m2 : Memory,
      o.exec as { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } fl = .ok ({ c1 with memory := m2 }, fl') := by
  intro m2
  unfold X86.Op.exec X86.Op.run at h ⊢
  simp only [hv] at h ⊢
  unfold X86.Op.inputs X86.Op.stage at h ⊢
  simp only [hst, bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
  rw [readSlots_mem_indep regs xmms zmms m1 m2 (X86.desc o).slots as hnm]
  cases hread : X86.readSlots { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } (X86.desc o).slots as with
  | error e => simp [hread] at h
  | ok ins =>
      simp only [hread] at h ⊢
      have himp : X86.readImplicits { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } (X86.desc o).implicit =
          X86.readImplicits { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } (X86.desc o).implicit := rfl
      rw [himp]
      cases hsem : (X86.desc o).sem ⟨ins ++ X86.readImplicits { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } (X86.desc o).implicit, fl.restrict (X86.desc o).flagsIn⟩ with
      | error e => simp [hsem] at h
      | ok out =>
          simp only [hsem] at h ⊢
          cases hwr : X86.writeSlots { registers := regs, xmms := xmms, zmms := zmms, memory := m1 }
              { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } (X86.desc o).slots as out.results with
          | error e => simp [hwr] at h
          | ok cMid =>
              simp only [hwr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hwr2 := writeSlots_mem_indep regs xmms zmms m1 m2 (X86.desc o).slots regs xmms zmms as out.results hnm cMid hwr
              rw [hwr2]
              simp only [Except.ok.injEq, Prod.mk.injEq]
              refine ⟨?_, trivial⟩
              rcases cMid with ⟨rMid, mMid, xMid, zMid⟩
              exact writeImplicits_mem_indep rMid xMid zMid mMid m2 (X86.desc o).implicit out.implicit

private theorem writeSlots_preserves_memory_of_noMemWrite (before : X86.Core) :
    ∀ (ss : List X86.Slot) (as : List X86.Arg) (core : X86.Core) (res : List Word) (core' : X86.Core),
      (∀ s a, (s, a) ∈ ss.zip as → (s.role = .write ∨ s.role = .readWrite) → ∀ m, a ≠ .mem m) →
      X86.writeSlots before core ss as res = .ok core' →
      core'.memory = core.memory
  | [], _, core, _, core', _, h => by simp [X86.writeSlots] at h; cases h; rfl
  | _ :: _, [], core, _, core', _, h => by simp [X86.writeSlots] at h; cases h; rfl
  | s :: ss, a :: as, core, res, core', hno, h => by
      unfold X86.writeSlots at h
      cases hrole : s.role with
      | read =>
          simp only [hrole] at h
          exact writeSlots_preserves_memory_of_noMemWrite before ss as core res core'
            (fun s' a' hmem => hno s' a' (.tail _ hmem)) h
      | address =>
          simp only [hrole] at h
          exact writeSlots_preserves_memory_of_noMemWrite before ss as core res core'
            (fun s' a' hmem => hno s' a' (.tail _ hmem)) h
      | write =>
          simp only [hrole] at h
          cases hst : a.store before s.width (res.headD 0) core with
          | error e => simp only [bind, Except.bind, hst] at h; cases h
          | ok c1 =>
              simp only [bind, Except.bind, hst] at h
              have hnm : ∀ m, a ≠ .mem m := hno s a (.head _) (.inl hrole)
              have hm1 := arg_store_nonMem_memory before core s.width (res.headD 0) a hnm c1 hst
              have hm2 := writeSlots_preserves_memory_of_noMemWrite before ss as c1 res.tail core'
                (fun s' a' hmem => hno s' a' (.tail _ hmem)) h
              exact hm2.trans hm1
      | readWrite =>
          simp only [hrole] at h
          cases hst : a.store before s.width (res.headD 0) core with
          | error e => simp only [bind, Except.bind, hst] at h; cases h
          | ok c1 =>
              simp only [bind, Except.bind, hst] at h
              have hnm : ∀ m, a ≠ .mem m := hno s a (.head _) (.inr hrole)
              have hm1 := arg_store_nonMem_memory before core s.width (res.headD 0) a hnm c1 hst
              have hm2 := writeSlots_preserves_memory_of_noMemWrite before ss as c1 res.tail core'
                (fun s' a' hmem => hno s' a' (.tail _ hmem)) h
              exact hm2.trans hm1

private theorem op_exec_preserves_memory {o : X86.Op} {as : List X86.Arg}
    {core c1 : X86.Core} {fl fl' : X86.ByteEval.Flags}
    (hst : (X86.desc o).stack = .none) (hv : (X86.desc o).vecSem = none)
    (hno : ∀ s a, (s, a) ∈ (X86.desc o).slots.zip as → (s.role = .write ∨ s.role = .readWrite) → ∀ m, a ≠ .mem m)
    (h : o.exec as core fl = .ok (c1, fl')) :
    c1.memory = core.memory := by
  unfold X86.Op.exec X86.Op.run at h
  simp only [hv] at h
  unfold X86.Op.stage at h
  simp only [hst, bind, Except.bind, Except.mapError, pure, Except.pure] at h
  cases hin : o.inputs as core with
  | error _ => simp [hin] at h
  | ok ins =>
      simp only [hin] at h
      cases hsem : (X86.desc o).sem ⟨ins, fl.restrict (X86.desc o).flagsIn⟩ with
      | error _ => simp [hsem] at h
      | ok out =>
          simp only [hsem] at h
          cases hwr : X86.writeSlots core core (X86.desc o).slots as out.results with
          | error _ => simp [hwr] at h
          | ok cMid =>
              simp only [hwr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [writeImplicits_memory]
              exact writeSlots_preserves_memory_of_noMemWrite core _ _ _ _ _ hno hwr

private theorem placer_bound_slot_noMem {q0 q1 : Placer} {b : Bound VReg} {a : Option X86.Arg}
    (hb : q0.bound b = some (a, q1)) :
    (∀ s m, b ≠ .input s (.m m)) → (∀ s m, b ≠ .memory s m) →
    ∀ x ∈ a.toList, ∀ m, x ≠ .mem m := by
  intro hni hnm x hx m
  cases b with
  | input s arg =>
      cases arg with
      | r _ =>
          simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
          obtain ⟨⟨_, _⟩, _, he⟩ := hb; cases he; simp at hx; subst hx; intro hc; cases hc
      | m am => exact absurd rfl (hni s am)
      | i _ =>
          simp only [Placer.bound, pure, Option.some.injEq] at hb; cases hb
          simp at hx; subst hx; intro hc; cases hc
  | memory s am => exact absurd rfl (hnm s am)
  | output s _ =>
      simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
      obtain ⟨⟨_, _⟩, _, he⟩ := hb; cases he; simp at hx; subst hx; intro hc; cases hc
  | tied s _ _ =>
      simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
      obtain ⟨⟨_, _⟩, _, he⟩ := hb; cases he; simp at hx; subst hx; intro hc; cases hc
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ =>
      simp only [Placer.bound, pure, Option.some.injEq] at hb; cases hb; simp at hx

private theorem placer_bounds_noMem (bs : List (Bound VReg)) (q0 q1 : Placer) (as : List X86.Arg)
    (h : q0.bounds bs = some (as, q1))
    (hni : ∀ b ∈ bs, ∀ s m, b ≠ .input s (.m m))
    (hnm : ∀ b ∈ bs, ∀ s m, b ≠ .memory s m) :
    ∀ a ∈ as, ∀ m, a ≠ .mem m := by
  induction bs generalizing q0 as with
  | nil => simp [Placer.bounds] at h; obtain ⟨rfl, _⟩ := h; intro _ ha; cases ha
  | cons b bs ih =>
      simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨oa, qm⟩, h1, ⟨as', q2⟩, h2, rfl, rfl⟩ := h
      intro a ha
      rcases List.mem_append.1 ha with h0 | h0
      · exact placer_bound_slot_noMem h1 (hni b (.head _)) (hnm b (.head _)) a h0
      · exact ih qm as' h2 (fun b' hb' => hni b' (.tail _ hb')) (fun b' hb' => hnm b' (.tail _ hb')) a h0

private theorem bindSlots_noMemArgs (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
    (bs : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg))
    (h : bindSlots ss ds as = some (bs, ds', as'))
    (hno : ∀ a ∈ as, !xargIsMem a = true) :
    (∀ b ∈ bs, ∀ s m, b ≠ .input s (.m m)) ∧
    (∀ b ∈ bs, ∀ s m, b ≠ .memory s m) ∧
    (∀ a ∈ as', !xargIsMem a = true) := by
  induction ss generalizing ds as bs ds' as' with
  | nil =>
      simp only [bindSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨(fun _ hb => nomatch hb), (fun _ hb => nomatch hb), hno⟩
  | cons s ss ih =>
      rcases bindSlots_cons_inv h with
        ⟨a, as0, bs1, _, rfl, hsub, rfl⟩ |
        ⟨a, x, ds0, as0, bs1, _, rfl, rfl, hsub, rfl⟩ |
        ⟨m, as0, bs1, _, rfl, hsub, rfl⟩ |
        ⟨x, ds0, bs1, _, rfl, hsub, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := ih ds as0 bs1 ds' as' hsub (fun x hx => hno x (.tail _ hx))
        refine ⟨fun b hb s0 m0 => ?_, fun b hb s0 m0 => ?_, h3⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc; have := hno (.m m0) (.head _); simp [xargIsMem] at this
          · exact h1 b hb' s0 m0
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h2 b hb' s0 m0
      · obtain ⟨h1, h2, h3⟩ := ih ds0 as0 bs1 ds' as' hsub (fun x hx => hno x (.tail _ hx))
        refine ⟨fun b hb s0 m0 => ?_, fun b hb s0 m0 => ?_, h3⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h1 b hb' s0 m0
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h2 b hb' s0 m0
      · have := hno (.m m) (.head _); simp [xargIsMem] at this
      · obtain ⟨h1, h2, h3⟩ := ih ds0 as bs1 ds' as' hsub hno
        refine ⟨fun b hb s0 m0 => ?_, fun b hb s0 m0 => ?_, h3⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h1 b hb' s0 m0
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h2 b hb' s0 m0

private theorem bindImplicits_noMem (imps : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
    (bs : List (Bound VReg)) (h : bindImplicits imps ds as = some bs) :
    (∀ b ∈ bs, ∀ s m, b ≠ .input s (.m m)) ∧ (∀ b ∈ bs, ∀ s m, b ≠ .memory s m) := by
  induction imps generalizing ds as bs with
  | nil =>
      cases ds <;> cases as <;> simp [bindImplicits] at h
      subst h; exact ⟨(fun _ hb => nomatch hb), (fun _ hb => nomatch hb)⟩
  | cons imp imps ih =>
      rcases bindImplicits_cons_inv h with
        ⟨_, _, ds0, as0, bs1, rfl, rfl, hsub, rfl⟩ |
        ⟨_, as0, bs1, rfl, hsub, rfl⟩ |
        ⟨_, ds0, bs1, rfl, hsub, rfl⟩
      · obtain ⟨h1, h2⟩ := ih ds0 as0 bs1 hsub
        refine ⟨fun b hb s0 m0 => ?_, fun b hb s0 m0 => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h1 b hb' s0 m0
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h2 b hb' s0 m0
      · obtain ⟨h1, h2⟩ := ih ds as0 bs1 hsub
        refine ⟨fun b hb s0 m0 => ?_, fun b hb s0 m0 => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h1 b hb' s0 m0
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h2 b hb' s0 m0
      · obtain ⟨h1, h2⟩ := ih ds0 as bs1 hsub
        refine ⟨fun b hb s0 m0 => ?_, fun b hb s0 m0 => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h1 b hb' s0 m0
        · rcases List.mem_cons.1 hb with rfl | hb'
          · intro hc; cases hc
          · exact h2 b hb' s0 m0

private theorem bindSlots_zip_noMemWrite (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
    (bs : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg))
    (h : bindSlots ss ds as = some (bs, ds', as'))
    (hnm : ∀ b ∈ bs, ∀ s m, b ≠ .memory s m)
    (q0 q1 : Placer) (margs : List X86.Arg) (hp : q0.bounds bs = some (margs, q1)) :
    ss.length = margs.length ∧
    ∀ s a, (s, a) ∈ ss.zip margs → (s.role = .write ∨ s.role = .readWrite) → ∀ m, a ≠ .mem m := by
  induction ss generalizing ds as bs ds' as' q0 margs with
  | nil =>
      simp only [bindSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Placer.bounds] at hp; obtain ⟨rfl, _⟩ := hp
      exact ⟨rfl, fun _ _ hm => nomatch hm⟩
  | cons s ss ih =>
      rcases bindSlots_cons_inv h with
        ⟨a0, as0, bs1, hrole, rfl, hsub, rfl⟩ |
        ⟨ra, x, ds0, as0, bs1, _, rfl, rfl, hsub, rfl⟩ |
        ⟨am, as0, bs1, _, rfl, _, rfl⟩ |
        ⟨x, ds0, bs1, _, rfl, hsub, rfl⟩
      · simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨⟨oa, qm⟩, hb1, ⟨ms', q2⟩, hb2, rfl, rfl⟩ := hp
        have hoa : ∃ ma, oa = some ma := by
          cases a0 <;> simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb1
          · obtain ⟨⟨r, _⟩, _, he⟩ := hb1; cases he; exact ⟨_, rfl⟩
          · obtain ⟨⟨m, _⟩, _, he⟩ := hb1; cases he; exact ⟨_, rfl⟩
          · cases hb1; exact ⟨_, rfl⟩
        obtain ⟨ma, rfl⟩ := hoa
        obtain ⟨hlen, hzip⟩ := ih ds as0 bs1 ds' as' hsub (fun b hb => hnm b (.tail _ hb)) qm ms' hb2
        refine ⟨by simp [hlen], fun s' a' hmem hwr => ?_⟩
        simp only [Option.toList_some, List.singleton_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem'
        · rcases hrole with hr | hr <;> rcases hwr with h1 | h1 <;> rw [hr] at h1 <;> cases h1
        · exact hzip s' a' hmem' hwr
      · simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨⟨oa, qm⟩, hb1, ⟨ms', q2⟩, hb2, rfl, rfl⟩ := hp
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb1
        obtain ⟨⟨r, qm'⟩, _, he⟩ := hb1; cases he
        obtain ⟨hlen, hzip⟩ := ih ds0 as0 bs1 ds' as' hsub (fun b hb => hnm b (.tail _ hb)) _ ms' hb2
        refine ⟨by simp [hlen], fun s' a' hmem hwr => ?_⟩
        simp only [Option.toList_some, List.singleton_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem'
        · intro m hc; cases hc
        · exact hzip s' a' hmem' hwr
      · exact absurd rfl (hnm (.memory s am) (.head _) s am)
      · simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨⟨oa, qm⟩, hb1, ⟨ms', q2⟩, hb2, rfl, rfl⟩ := hp
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb1
        obtain ⟨⟨r, qm'⟩, _, he⟩ := hb1; cases he
        obtain ⟨hlen, hzip⟩ := ih ds0 as bs1 ds' as' hsub (fun b hb => hnm b (.tail _ hb)) _ ms' hb2
        refine ⟨by simp [hlen], fun s' a' hmem hwr => ?_⟩
        simp only [Option.toList_some, List.singleton_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem'
        · intro m hc; cases hc
        · exact hzip s' a' hmem' hwr

private theorem placer_bounds_append (bs1 bs2 : List (Bound VReg)) (q0 q2 : Placer) (as : List X86.Arg)
    (h : q0.bounds (bs1 ++ bs2) = some (as, q2)) :
    ∃ as1 as2 q1, q0.bounds bs1 = some (as1, q1) ∧ q1.bounds bs2 = some (as2, q2) ∧ as = as1 ++ as2 := by
  induction bs1 generalizing q0 as with
  | nil => exact ⟨[], as, q0, rfl, h, rfl⟩
  | cons b bs1 ih =>
      simp only [List.cons_append, Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨oa, qm⟩, h1, ⟨as', q3⟩, h2, rfl, rfl⟩ := h
      obtain ⟨as1, as2, q1, hb1, hb2, rfl⟩ := ih qm as' h2
      exact ⟨oa.toList ++ as1, as2, q1, by simp [Placer.bounds, h1, hb1], hb2, by simp⟩

private theorem placer_bounds_implicits_nil (imps : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
    (bs : List (Bound VReg)) (hi : bindImplicits imps ds as = some bs)
    (q0 q1 : Placer) (ms : List X86.Arg) (hp : q0.bounds bs = some (ms, q1)) :
    ms = [] := by
  induction imps generalizing ds as bs q0 ms with
  | nil =>
      cases ds <;> cases as <;> simp [bindImplicits] at hi
      subst hi; simp [Placer.bounds] at hp; exact hp.1
  | cons imp imps ih =>
      rcases bindImplicits_cons_inv hi with
        ⟨_, _, ds0, as0, bs1, rfl, rfl, hsub, rfl⟩ |
        ⟨_, as0, bs1, rfl, hsub, rfl⟩ |
        ⟨_, ds0, bs1, rfl, hsub, rfl⟩
      · simp only [Placer.bounds, Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, ⟨ms', _⟩, h2, rfl, rfl⟩ := hp
        exact ih ds0 as0 bs1 hsub _ ms' h2
      · simp only [Placer.bounds, Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, ⟨ms', _⟩, h2, rfl, rfl⟩ := hp
        exact ih ds as0 bs1 hsub _ ms' h2
      · simp only [Placer.bounds, Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, ⟨ms', _⟩, h2, rfl, rfl⟩ := hp
        exact ih ds0 as bs1 hsub _ ms' h2

private theorem foldlM_execRow_mem_indep :
    ∀ (margs : List (X86.Op × List X86.Arg)) (regs : X86.Registers) (xmms : X86.XMMRegisters)
      (zmms : X86.ZMMRegisters) (m1 : Memory) (fl : X86.ByteEval.Flags) (c1 : X86.Core) (fl' : X86.ByteEval.Flags),
      (∀ p ∈ margs, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ ∀ a ∈ p.2, ∀ m, a ≠ .mem m) →
      margs.foldlM (fun (core, flags) (o, args) => execRow o args core flags)
          ({ registers := regs, xmms := xmms, zmms := zmms, memory := m1 }, fl) = some (c1, fl') →
      c1.memory = m1 ∧
      ∀ m2 : Memory,
        margs.foldlM (fun (core, flags) (o, args) => execRow o args core flags)
          ({ registers := regs, xmms := xmms, zmms := zmms, memory := m2 }, fl) = some ({ c1 with memory := m2 }, fl')
  | [], regs, xmms, zmms, m1, fl, c1, fl', _, h => by
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ => rfl⟩
  | (o, as) :: rest, regs, xmms, zmms, m1, fl, c1, fl', hok, h => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨cMid, flMid⟩, h1, h2⟩ := h
      obtain ⟨hst, hv, hnm⟩ := hok (o, as) (.head _)
      unfold execRow at h1
      cases hex : o.exec as { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } fl with
      | error e => simp [hex] at h1
      | ok res =>
          simp only [hex, Option.some.injEq] at h1; subst h1
          have hex1 := op_exec_mem_indep hst hv hnm hex m1
          have hcMidMem : cMid.memory = m1 := by
            have := Except.ok.inj (hex.symm.trans hex1)
            exact congrArg (fun p : X86.Core × X86.ByteEval.Flags => p.1.memory) this
          have hcoreEq : ({ registers := cMid.registers, xmms := cMid.xmms, zmms := cMid.zmms, memory := m1 } : X86.Core) = cMid := by
            cases cMid; simp at hcMidMem; subst hcMidMem; rfl
          rw [← hcoreEq] at h2
          obtain ⟨hc1Mem, hrestIndep⟩ := foldlM_execRow_mem_indep rest cMid.registers cMid.xmms cMid.zmms m1 flMid c1 fl'
            (fun p hp => hok p (.tail _ hp)) h2
          refine ⟨hc1Mem, fun m2 => ?_⟩
          have hex2 := op_exec_mem_indep hst hv hnm hex m2
          have hstep2 : execRow o as { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } fl = some ({ cMid with memory := m2 }, flMid) := by
            simp [execRow, hex2]
          simp only [List.foldlM_cons, bind, hstep2, Option.bind_some]
          exact hrestIndep m2

private theorem execRows_mem_indep {margs : List (X86.Op × List X86.Arg)} {regs : X86.Registers}
    {xmms : X86.XMMRegisters} {zmms : X86.ZMMRegisters} {m1 : Memory} {c1 : X86.Core} {fl' : X86.ByteEval.Flags}
    (hok : ∀ p ∈ margs, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ ∀ a ∈ p.2, ∀ m, a ≠ .mem m)
    (h : execRows margs { registers := regs, xmms := xmms, zmms := zmms, memory := m1 } = some (c1, fl')) :
    c1.memory = m1 ∧
    ∀ m2 : Memory,
      execRows margs { registers := regs, xmms := xmms, zmms := zmms, memory := m2 } = some ({ c1 with memory := m2 }, fl') :=
  foldlM_execRow_mem_indep margs regs xmms zmms m1 {} c1 fl' hok h

private theorem foldlM_placePart_margs_noMem (parts : List (X86.Op × List (Bound VReg)))
    (ms ms' : List (X86.Op × List X86.Arg)) (pl0 pl' : Placer)
    (hfold : parts.foldlM placePart (ms, pl0) = some (ms', pl'))
    (hms : ∀ p ∈ ms, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ ∀ a ∈ p.2, ∀ m, a ≠ .mem m)
    (hpts : ∀ pt ∈ parts,
      (X86.desc pt.1).stack = .none ∧ (X86.desc pt.1).vecSem = none ∧
      (∀ b ∈ pt.2, ∀ s m, b ≠ .input s (.m m)) ∧ (∀ b ∈ pt.2, ∀ s m, b ≠ .memory s m)) :
    ∀ p ∈ ms', (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ ∀ a ∈ p.2, ∀ m, a ≠ .mem m := by
  induction parts generalizing ms pl0 with
  | nil =>
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hfold
      obtain ⟨rfl, _⟩ := hfold; exact hms
  | cons pt rest ih =>
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hfold
      obtain ⟨⟨ms1, pl1⟩, hp1, hrest⟩ := hfold
      simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
      obtain ⟨⟨as, pl1'⟩, hbs, rfl, rfl⟩ := hp1
      obtain ⟨hst, hv, hni, hnm⟩ := hpts pt (.head _)
      have has := placer_bounds_noMem pt.2 pl0 pl1' as hbs hni hnm
      refine ih (ms ++ [(pt.1, as)]) pl1' hrest ?_ (fun q hq => hpts q (.tail _ hq))
      intro p hp
      rcases List.mem_append.1 hp with hm | hs
      · exact hms p hm
      · simp only [List.mem_singleton] at hs; subst hs; exact ⟨hst, hv, has⟩

/-! ## 3. Three key properties of `isSchedInst` & soundness of `canSwap` -/

private theorem sched_xmms_and_only_defs {i : Inst VReg} (hs : isSchedInst i = true)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : i.execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    xmms' = xmms ∧ ∀ r, r ∉ i.defs → ρ'[r]? = ρ[r]? := by
  cases i with
  | op o defs args =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, fun r hr => ?_⟩
      unfold execBound at hex
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨⟨margs, pl⟩, hfold, vals, _, u, _, ⟨core, fl'⟩, _, rfl, rfl, rfl⟩ := hex
      obtain ⟨_, hdefs⟩ := bindRow_uses_defs hbs
      obtain ⟨_, hreads⟩ := placer_loads_reads [(o, bs)] [] margs _ pl hfold
      apply readBack_not_mem
      intro p hp
      rcases hreads p (List.mem_reverse.1 hp) with h0 | ⟨pt, hpt, b, hb, hd⟩
      · cases h0
      · simp only [List.mem_singleton] at hpt; subst hpt
        intro hEq; subst hEq; exact hr (hdefs b hb p.1 hd)
  | chain parts =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, fun r hr => ?_⟩
      unfold execBound at hex
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨⟨margs, pl⟩, hfold, vals, _, u, _, ⟨core, fl'⟩, _, rfl, rfl, rfl⟩ := hex
      obtain ⟨_, hdefs⟩ := bindParts_uses_defs parts bss hbss
      obtain ⟨_, hreads⟩ := placer_loads_reads bss [] margs _ pl hfold
      apply readBack_not_mem
      intro p hp
      rcases hreads p (List.mem_reverse.1 hp) with h0 | ⟨pt, hpt, b, hb, hd⟩
      · cases h0
      · intro hEq; subst hEq; exact hr (hdefs pt hpt b hb p.1 hd)
  | move dst src =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, _, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, fun r hr => ?_⟩
      have hne : dst ≠ r := fun heq => hr (by simp [Inst.defs, heq])
      simp [Std.HashMap.getElem?_insert, hne]
  | zero x =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core, fl⟩, _, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, fun r hr => ?_⟩
      have hne : x ≠ r := fun heq => hr (by simp [Inst.defs, heq])
      simp [Std.HashMap.getElem?_insert, hne]
  | _ => simp [isSchedInst] at hs

private theorem sched_depends_uses {i : Inst VReg} (hs : isSchedInst i = true)
    {ρ σ ρ' : Env} {xmms : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (hag : ∀ u ∈ i.uses, ρ[u]? = σ[u]?)
    (h : i.execXmm ρ xmms mem ctx = some (ρ', xmms, mem')) :
    ∃ (σ' : Env) (written : List VReg),
      i.execXmm σ xmms mem ctx = some (σ', xmms, mem') ∧
      (∀ r ∈ written, r ∈ i.defs ∧ σ'[r]? = ρ'[r]?) ∧
      (∀ r, r ∉ written → σ'[r]? = σ[r]? ∧ ρ'[r]? = ρ[r]?) := by
  have hbound : ∀ (parts : List (X86.Op × List (Bound VReg))) {fl : X86.ByteEval.Flags} (D : List VReg),
      (∀ pt ∈ parts, ∀ b ∈ pt.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      (∀ pt ∈ parts, ∀ b ∈ pt.2, ∀ d ∈ b.defs, d ∈ D) →
      execBound parts ρ mem ctx = some (ρ', mem', fl) →
      ∃ (σ' : Env) (written : List VReg),
        execBound parts σ mem ctx = some (σ', mem', fl) ∧
        (∀ r ∈ written, r ∈ D ∧ σ'[r]? = ρ'[r]?) ∧
        (∀ r, r ∉ written → σ'[r]? = σ[r]? ∧ ρ'[r]? = ρ[r]?) := by
    intro parts fl D hu hd hx
    unfold execBound at hx ⊢
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
    obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hx
    obtain ⟨hloads, hreads⟩ := placer_loads_reads parts [] margs _ pl hfold
    have hmap : ∀ (ls : List (X86.GPR × VReg)), (∀ p ∈ ls, ρ[p.2]? = σ[p.2]?) →
        ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro h'; simp only [List.mapM_cons, loadValue, (h' x (.head _)).symm]
          rw [ih (fun p hp => h' p (.tail _ hp))]
    have hvals' : pl.loads.mapM (loadValue σ) = some vals := by
      rw [hmap pl.loads (fun p hp => by
        rcases hloads p hp with h0 | ⟨pt, hpt, b, hb, hub⟩
        · cases h0
        · exact hu pt hpt b hb p.2 hub)]
      exact hvals
    refine ⟨readBack core σ pl.reads.reverse, pl.reads.reverse.map Prod.fst,
      ⟨(margs, pl), hfold, vals, hvals', u, hguard, (core, fl'), hrun, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      have hpin : p.1 ∈ D := by
        rcases hreads p (List.mem_reverse.1 hp) with h0 | ⟨pt, hpt, b, hb, hdb⟩
        · cases h0
        · exact hd pt hpt b hb p.1 hdb
      exact ⟨hpin, readBack_mem_eq core ⟨p, hp, rfl⟩⟩
    · intro r hr
      have hnot : ∀ p ∈ pl.reads.reverse, p.1 ≠ r := fun p hp heq => hr (List.mem_map.2 ⟨p, hp, heq⟩)
      exact ⟨readBack_not_mem core hnot, readBack_not_mem core hnot⟩
  cases i with
  | op o defs args =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, m1, fl1⟩, hex, rfl, _, rfl⟩ := h
      obtain ⟨huses, hdefs⟩ := bindRow_uses_defs hbs
      obtain ⟨σ', w, hex', hw1, hw2⟩ := hbound [(o, bs)] defs
        (fun pt hpt b hb u hu => by simp at hpt; subst hpt; exact hag u (huses b hb u hu))
        (fun pt hpt b hb d hd => by simp at hpt; subst hpt; exact hdefs b hb d hd) hex
      exact ⟨σ', w, by simp [Inst.execXmm, hbs, hex'], hw1, hw2⟩
  | chain parts =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρ1, m1, fl1⟩, hex, rfl, _, rfl⟩ := h
      obtain ⟨huses, hdefs⟩ := bindParts_uses_defs parts bss hbss
      obtain ⟨σ', w, hex', hw1, hw2⟩ := hbound bss (parts.flatMap fun p => p.2.1)
        (fun pt hpt b hb u hu => hag u (huses pt hpt b hb u hu))
        (fun pt hpt b hb d hd => hdefs pt hpt b hb d hd) hex
      exact ⟨σ', w, by simp [Inst.execXmm, hbss, hex'], hw1, hw2⟩
  | move dst src =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, _, rfl⟩ := h
      have hv' : σ[src]? = some v := by rw [← hag src (by simp [Inst.uses]), hv]
      refine ⟨σ.insert dst v, [dst], by simp [Inst.execXmm, hv'], ?_, ?_⟩
      · intro r hr; simp at hr; subst hr; exact ⟨by simp [Inst.defs], by simp⟩
      · intro r hr
        have hne : dst ≠ r := fun heq => hr (by simp [heq])
        simp [Std.HashMap.getElem?_insert, hne]
  | zero x =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core, fl⟩, hrun, rfl, _, rfl⟩ := h
      refine ⟨σ.insert x (core.readReg .rax), [x], by simp [Inst.execXmm, hrun], ?_, ?_⟩
      · intro r hr; simp at hr; subst hr; exact ⟨by simp [Inst.defs], by simp⟩
      · intro r hr
        have hne : x ≠ r := fun heq => hr (by simp [heq])
        simp [Std.HashMap.getElem?_insert, hne]
  | _ => simp [isSchedInst] at hs

private theorem sched_noTouch_mem_indep {i : Inst VReg} (hs : isSchedInst i = true)
    (hnt : touchesMem i = false)
    {ρ ρ' : Env} {xmms : X86.Xmms} {m1 m1' : Memory} {ctx : Word}
    (h : i.execXmm ρ xmms m1 ctx = some (ρ', xmms, m1')) :
    m1' = m1 ∧ ∀ m2 : Memory, i.execXmm ρ xmms m2 ctx = some (ρ', xmms, m2) := by
  cases i with
  | op o defs args =>
      simp only [isSchedInst, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hs
      obtain ⟨⟨⟨⟨_, _⟩, hst⟩, hv⟩, _⟩ := hs
      have hnoArgs : ∀ a ∈ args, !xargIsMem a = true := by
        simp only [touchesMem, List.any_eq_false] at hnt
        intro a ha; simp [hnt a ha]
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, mem1, fl1⟩, hex, rfl, _, rfl⟩ := h
      unfold execBound at hex
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hex
      have hnoMem : (∀ b ∈ bs, ∀ s m, b ≠ .input s (.m m)) ∧ (∀ b ∈ bs, ∀ s m, b ≠ .memory s m) := by
        simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbs
        obtain ⟨⟨bs1, ds1, as1⟩, hsl, bs2, himp, rfl⟩ := hbs
        obtain ⟨h1, h2, _⟩ := bindSlots_noMemArgs _ _ _ _ _ _ hsl hnoArgs
        obtain ⟨h3, h4⟩ := bindImplicits_noMem _ _ _ _ himp
        refine ⟨fun b hb => ?_, fun b hb => ?_⟩
        · rcases List.mem_append.1 hb with hm | hm
          · exact h1 b hm
          · exact h3 b hm
        · rcases List.mem_append.1 hb with hm | hm
          · exact h2 b hm
          · exact h4 b hm
      have hmargs := foldlM_placePart_margs_noMem [(o, bs)] [] margs _ pl hfold
        (fun _ hp => nomatch hp)
        (fun pt hpt => by simp at hpt; subst hpt; exact ⟨hst, hv, hnoMem.1, hnoMem.2⟩)
      obtain ⟨hcmem, hindep⟩ := execRows_mem_indep hmargs hrun
      refine ⟨hcmem, fun m2 => ?_⟩
      have hrun2 := hindep m2
      have hrb : readBack { core with memory := m2 } ρ pl.reads.reverse = readBack core ρ pl.reads.reverse := rfl
      simp only [Inst.execXmm, hbs, bind, Option.bind_some, execBound, hfold, hvals, hguard, hrun2, pure, hrb]
  | chain parts =>
      simp only [isSchedInst, Bool.and_eq_true, List.all_eq_true] at hs
      obtain ⟨_, hall⟩ := hs
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρ1, mem1, fl1⟩, hex, rfl, _, rfl⟩ := h
      unfold execBound at hex
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hex
      have hptsOk : ∀ pt ∈ bss,
          (X86.desc pt.1).stack = .none ∧ (X86.desc pt.1).vecSem = none ∧
          (∀ b ∈ pt.2, ∀ s m, b ≠ .input s (.m m)) ∧ (∀ b ∈ pt.2, ∀ s m, b ≠ .memory s m) := by
        have hgo : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg)))
            (bsl : List (X86.Op × List (Bound VReg))),
            (∀ q ∈ ps, (X86.desc q.1).stack = .none ∧ (X86.desc q.1).vecSem = none ∧
              ∀ a ∈ q.2.2, !xargIsMem a = true) →
            bindParts ps = some bsl →
            ∀ pt ∈ bsl, (X86.desc pt.1).stack = .none ∧ (X86.desc pt.1).vecSem = none ∧
              (∀ b ∈ pt.2, ∀ s m, b ≠ .input s (.m m)) ∧ (∀ b ∈ pt.2, ∀ s m, b ≠ .memory s m) := by
          intro ps; induction ps with
          | nil => intro bsl _ hbp; simp [bindParts] at hbp; subst hbp; intro _ hp; cases hp
          | cons q qs ih =>
              intro bsl hq hbp
              simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
                pure, Option.some.injEq] at hbp
              obtain ⟨_, ⟨bs0, hbr, rfl⟩, bsl', hrest, rfl⟩ := hbp
              obtain ⟨hst, hv, hna⟩ := hq q (.head _)
              have hnm0 : (∀ b ∈ bs0, ∀ s m, b ≠ .input s (.m m)) ∧ (∀ b ∈ bs0, ∀ s m, b ≠ .memory s m) := by
                simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbr
                obtain ⟨⟨bs1, ds1, as1⟩, hsl, bs2, himp, rfl⟩ := hbr
                obtain ⟨h1, h2, _⟩ := bindSlots_noMemArgs _ _ _ _ _ _ hsl hna
                obtain ⟨h3, h4⟩ := bindImplicits_noMem _ _ _ _ himp
                refine ⟨fun b hb => ?_, fun b hb => ?_⟩
                · rcases List.mem_append.1 hb with hm | hm
                  · exact h1 b hm
                  · exact h3 b hm
                · rcases List.mem_append.1 hb with hm | hm
                  · exact h2 b hm
                  · exact h4 b hm
              intro pt hpt
              rcases List.mem_cons.1 hpt with rfl | ht
              · exact ⟨hst, hv, hnm0.1, hnm0.2⟩
              · exact ih bsl' (fun x hx => hq x (.tail _ hx)) hrest pt ht
        refine hgo parts bss (fun q hq => ?_) hbss
        have h1 := hall q hq
        simp only [beq_iff_eq, Option.isNone_iff_eq_none] at h1
        exact ⟨h1.1.1.1.2, h1.1.1.2, fun a ha => by simpa using h1.1.2 a ha⟩
      have hmargs := foldlM_placePart_margs_noMem bss [] margs _ pl hfold (fun _ hp => nomatch hp) hptsOk
      obtain ⟨hcmem, hindep⟩ := execRows_mem_indep hmargs hrun
      refine ⟨hcmem, fun m2 => ?_⟩
      have hrun2 := hindep m2
      have hrb : readBack { core with memory := m2 } ρ pl.reads.reverse = readBack core ρ pl.reads.reverse := rfl
      simp only [Inst.execXmm, hbss, bind, Option.bind_some, execBound, hfold, hvals, hguard, hrun2, pure, hrb]
  | move dst src =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, _, rfl⟩ := h
      exact ⟨rfl, fun m2 => by simp [Inst.execXmm, hv]⟩
  | zero x =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core, fl⟩, hrun, rfl, _, rfl⟩ := h
      have hok : ∀ p ∈ [(zeroRow, [X86.Arg.reg .rax, X86.Arg.reg .rax])],
          (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ ∀ a ∈ p.2, ∀ m, a ≠ .mem m := by
        intro p hp; simp at hp; subst hp
        refine ⟨rfl, rfl, fun a ha m hc => ?_⟩
        simp at ha; rcases ha with rfl | rfl <;> cases hc
      obtain ⟨hcmem, hindep⟩ := execRows_mem_indep hok hrun
      exact ⟨hcmem, fun m2 => by
        have h2 := hindep m2
        simp [Inst.execXmm, h2, X86.Core.readReg]⟩
  | _ => simp [isSchedInst] at hs

private theorem sched_noWrite_preserves_mem {i : Inst VReg} (hs : isSchedInst i = true)
    (hnw : writesMem i = false)
    {ρ ρ' : Env} {xmms : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : i.execXmm ρ xmms mem ctx = some (ρ', xmms, mem')) :
    mem' = mem := by
  cases i with
  | op o defs args =>
      simp only [isSchedInst, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hs
      obtain ⟨⟨⟨⟨_, _⟩, hst⟩, hv⟩, _⟩ := hs
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, mem1, fl1⟩, hex, rfl, _, rfl⟩ := h
      simp only [writesMem, hbs, List.any_eq_false] at hnw
      have hnoMemB : ∀ b ∈ bs, ∀ s m, b ≠ .memory s m := by
        intro b hb s m heq; subst heq; have := hnw (.memory s m) hb; simp at this
      unfold execBound at hex
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨⟨margs, pl⟩, hfold, vals, _, u, _, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hex
      simp only [List.foldlM_cons, List.foldlM_nil, placePart, bind, Option.bind_eq_some_iff,
        pure, Option.some.injEq] at hfold
      obtain ⟨⟨_, _⟩, ⟨⟨as, pl1⟩, hbounds, rfl, rfl⟩, rfl, rfl⟩ := hfold
      simp only [List.nil_append, execRows, List.foldlM_cons, List.foldlM_nil, bind, Option.bind_eq_some_iff,
        pure, Option.some.injEq] at hrun
      obtain ⟨⟨c1, fl1'⟩, herow, heq1⟩ := hrun; cases heq1
      unfold execRow at herow
      cases hexOp : o.exec as { registers := loadRegisters ctx vals, memory := mem } {} with
      | error _ => simp [hexOp] at herow
      | ok res =>
          simp only [hexOp, Option.some.injEq] at herow; subst herow
          simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbs
          obtain ⟨⟨bs1, ds1, as1⟩, hsl, bs2, himp, rfl⟩ := hbs
          obtain ⟨asSlot, asImp, qMid, hb1, hb2, rfl⟩ := placer_bounds_append bs1 bs2 _ pl1 as hbounds
          have himpNil := placer_bounds_implicits_nil _ _ _ _ himp qMid pl1 asImp hb2
          subst himpNil; simp only [List.append_nil] at hexOp
          obtain ⟨_, hzip⟩ := bindSlots_zip_noMemWrite _ _ _ _ _ _ hsl
            (fun b hb => hnoMemB b (List.mem_append_left _ hb)) _ qMid asSlot hb1
          exact op_exec_preserves_memory hst hv hzip hexOp
  | chain parts =>
      have hnt : touchesMem (.chain parts) = false := hnw
      exact (sched_noTouch_mem_indep hs hnt h).1
  | move dst src =>
      exact (sched_noTouch_mem_indep hs rfl h).1
  | zero x =>
      exact (sched_noTouch_mem_indep hs rfl h).1
  | _ => simp [isSchedInst] at hs

private theorem regsDisjoint_mem {xs ys : List VReg} (h : regsDisjoint xs ys = true) :
    ∀ r, r ∈ xs → r ∉ ys := by
  simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true'] at h
  intro r hr hmem
  have := h r hr
  have hc : ys.contains r = true := List.contains_iff_mem.mpr hmem
  rw [hc] at this; cases this

/-- **Core commutation theorem**: if `canSwap i j = true`, executing `[i, j]`
is simulated identically by executing `[j, i]` up to pointwise `EnvRel`. -/
theorem canSwap_execXmm {i j : Inst VReg} (hswap : canSwap i j = true)
    {ρ ρ2 : Env} {xmms xmms2 : X86.Xmms} {mem mem2 : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx [i, j] = some (ρ2, xmms2, mem2)) :
    ∃ σ2, execXmmSeq ρ xmms mem ctx [j, i] = some (σ2, xmms2, mem2) ∧ EnvRel ρ2 σ2 := by
  simp only [canSwap, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hswap
  obtain ⟨⟨⟨⟨⟨hsi, hsj⟩, hdiuj⟩, hdjui⟩, hdidj⟩, hmem⟩ := hswap
  have h1 := regsDisjoint_mem hdiuj
  have h2 := regsDisjoint_mem hdjui
  have h3 := regsDisjoint_mem hdidj
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hi, ⟨ρ2', xm2', m2'⟩, hj, heq⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨hρ2, hxm2, hmem2⟩ := heq
  dsimp only at hi hj
  rw [hρ2, hxm2, hmem2] at hj
  obtain ⟨hxm1, hid⟩ := sched_xmms_and_only_defs hsi hi
  rw [hxm1] at hi hj
  obtain ⟨hxm2', _⟩ := sched_xmms_and_only_defs hsj hj
  rw [hxm2'] at hj ⊢
  have hjUses : ∀ u ∈ j.uses, ρ1[u]? = ρ[u]? := fun u hu => hid u (fun hmemI => h1 u hmemI hu)
  have finish : ∀ (σ1 : Env) (wj : List VReg) (mMid : Memory),
      j.execXmm ρ xmms mem ctx = some (σ1, xmms, mMid) →
      (∀ r ∈ wj, r ∈ j.defs ∧ σ1[r]? = ρ2[r]?) →
      (∀ r, r ∉ wj → σ1[r]? = ρ[r]? ∧ ρ2[r]? = ρ1[r]?) →
      i.execXmm ρ xmms mMid ctx = some (ρ1, xmms, mem2) →
      ∃ σ2, execXmmSeq ρ xmms mem ctx [j, i] = some (σ2, xmms, mem2) ∧ EnvRel ρ2 σ2 := by
    intro σ1 wj mMid hj' hwj1 hwj2 hiAtMid
    have hiUses : ∀ u ∈ i.uses, ρ[u]? = σ1[u]? := fun u hu => by
      by_cases hmw : u ∈ wj
      · exact absurd hu (h2 u (hwj1 u hmw).1)
      · exact (hwj2 u hmw).1.symm
    obtain ⟨σ2, wi, hi', hwi1, hwi2⟩ := sched_depends_uses hsi hiUses hiAtMid
    refine ⟨σ2, by simp [execXmmSeq, hj', hi'], fun r => ?_⟩
    by_cases hri : r ∈ wi
    · have hrid : r ∈ i.defs := (hwi1 r hri).1
      have hrnwj : r ∉ wj := fun hrj => h3 r hrid (hwj1 r hrj).1
      rw [(hwj2 r hrnwj).2, (hwi1 r hri).2]
    · by_cases hrj : r ∈ wj
      · rw [(hwi2 r hri).1, (hwj1 r hrj).2]
      · rw [(hwj2 r hrj).2, (hwi2 r hri).2, (hwi2 r hri).1, (hwj2 r hrj).1]
  rcases hmem with (⟨hnwi, hnwj⟩ | hnti) | hntj
  · have hm1 : m1 = mem := sched_noWrite_preserves_mem hsi hnwi hi
    rw [hm1] at hi hj
    have hm2 : mem2 = mem := sched_noWrite_preserves_mem hsj hnwj hj
    rw [hm2] at hj finish ⊢
    obtain ⟨σ1, wj, hj', hwj1, hwj2⟩ := sched_depends_uses hsj hjUses hj
    exact finish σ1 wj mem hj' hwj1 hwj2 hi
  · obtain ⟨hm1, hiIndep⟩ := sched_noTouch_mem_indep hsi hnti hi
    rw [hm1] at hi hj
    obtain ⟨σ1, wj, hj', hwj1, hwj2⟩ := sched_depends_uses hsj hjUses hj
    exact finish σ1 wj mem2 hj' hwj1 hwj2 (hiIndep mem2)
  · obtain ⟨hm2, hjIndep⟩ := sched_noTouch_mem_indep hsj hntj hj
    rw [hm2] at hj finish ⊢
    obtain ⟨σ1, wj, hj', hwj1, hwj2⟩ := sched_depends_uses hsj hjUses (hjIndep mem)
    exact finish σ1 wj mem hj' hwj1 hwj2 hi

/-! ## 4. Lifting `canSwap` across `swapAt`, `applyValidSwaps`, and `scheduleSeg` -/

private theorem execXmm_congr {ρ σ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (heq : EnvRel ρ σ)
    (h : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) :
    ∃ σ', i.execXmm σ xmms mem ctx ext = some (σ', xmms', mem') ∧ EnvRel ρ' σ' := by
  have hbound : ∀ (parts : List (X86.Op × List (Bound VReg))) {fl : X86.ByteEval.Flags},
      execBound parts ρ mem ctx = some (ρ', mem', fl) →
      ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧ EnvRel ρ' σ' := by
    intro parts fl hx
    unfold execBound at hx ⊢
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
    obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hx
    have hmap : ∀ (ls : List (X86.GPR × VReg)), ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls; induction ls with
      | nil => rfl
      | cons x xs ih => simp [List.mapM_cons, loadValue, heq x.2, ih]
    refine ⟨readBack core σ pl.reads.reverse,
      ⟨(margs, pl), hfold, vals, by rw [hmap]; exact hvals, u, hguard, (core, fl'), hrun, rfl, rfl, rfl⟩,
      readBack_congr core heq pl.reads.reverse⟩
  have hevalAmode : ∀ am, evalAmode σ ctx am = evalAmode ρ ctx am := by
    intro am; rcases am with ⟨base, index, disp⟩
    cases base with
    | none =>
        cases index with
        | none => rfl
        | some p => rcases p with ⟨x, s⟩; simp [evalAmode, heq x]
    | some bv =>
        cases bv with
        | ctx =>
            cases index with
            | none => rfl
            | some p => rcases p with ⟨x, s⟩; simp [evalAmode, heq x]
        | r b =>
            cases index with
            | none => simp [evalAmode, heq b]
            | some p => rcases p with ⟨x, s⟩; simp [evalAmode, heq b, heq x]
  cases i with
  | op o defs args =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      obtain ⟨σ', hex', hr⟩ := hbound [(o, bs)] hex
      exact ⟨σ', by simp [Inst.execXmm, hbs, hex'], hr⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨pb, hpb, cb, hcb, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      obtain ⟨σ', hex', hr⟩ := hbound [(p, pb), (c, cb)] hex
      exact ⟨σ', by simp [Inst.execXmm, hpb, hcb, hex'], hr⟩
  | chain parts =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      obtain ⟨σ', hex', hr⟩ := hbound bss hex
      exact ⟨σ', by simp [Inst.execXmm, hbss, hex'], hr⟩
  | move dst src =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      exact ⟨σ.insert dst v, by simp [Inst.execXmm, ← heq src, hv], heq.insert dst v⟩
  | zero x =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core, fl⟩, hrun, rfl, rfl, rfl⟩ := h
      exact ⟨σ.insert x (core.readReg .rax), by simp [Inst.execXmm, hrun], heq.insert x _⟩
  | vec16 vop dst s1 s2 =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, hd, a1, ha1, a2, ha2, m1, hm, rfl, rfl, rfl⟩ := h
      have hs1 : s1.mapM (evalAmode σ ctx) = some a1 := by cases s1 <;> simpa [hevalAmode] using ha1
      have hs2 : s2.mapM (evalAmode σ ctx) = some a2 := by cases s2 <;> simpa [hevalAmode] using ha2
      exact ⟨σ, by simp [Inst.execXmm, hevalAmode dst, hd, hs1, hs2, hm], heq⟩
  | vec vi =>
      cases vi with
      | vload128 d src =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff] at h ⊢
          obtain ⟨a, ha, hmem⟩ := h
          cases hr : mem.read128? a with
          | error _ => simp [hr] at hmem
          | ok v =>
              simp only [hr, pure, Option.some.injEq, Prod.mk.injEq] at hmem
              obtain ⟨rfl, rfl, rfl⟩ := hmem
              exact ⟨σ, ⟨a, by rw [hevalAmode]; exact ha, by simp [hr]⟩, heq⟩
      | vstore128 dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff] at h ⊢
          obtain ⟨a, ha, v, hv, hmem⟩ := h
          cases hw : mem.write128? a v with
          | error _ => simp [hw] at hmem
          | ok m1 =>
              simp only [hw, pure, Option.some.injEq, Prod.mk.injEq] at hmem
              obtain ⟨rfl, rfl, rfl⟩ := hmem
              exact ⟨σ, ⟨a, by rw [hevalAmode]; exact ha, v, hv, by simp [hw]⟩, heq⟩
      | vmov d s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
          exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
      | vzero d =>
          simp only [Inst.execXmm, VecInst.exec] at h
          cases h; exact ⟨σ, rfl, heq⟩
      | vbin op d s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩ := h
          exact ⟨σ, ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩, heq⟩
      | vshift op d imm =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
          exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
      | vpshufd d s imm =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
          exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
      | vmovdFromGpr d src =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
          exact ⟨σ, ⟨w, by rw [← heq src]; exact hw, rfl, rfl, rfl⟩, heq⟩
      | vmovdToGpr dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
          exact ⟨σ.insert dst _, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
      | vmovqFromGpr d src =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
          exact ⟨σ, ⟨w, by rw [← heq src]; exact hw, rfl, rfl, rfl⟩, heq⟩
      | vmovqToGpr dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
          exact ⟨σ.insert dst v.lo, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst v.lo⟩
      | vpmovmskb dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
          exact ⟨σ.insert dst _, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
  | call _ _ _ => simp [Inst.execXmm] at h
  | externCall k args rets =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨op, hop, _, hguard, argVals, hargs, ⟨retVals, m'⟩, hk, ρ1, hbp, rfl, rfl, rfl⟩ := h
      have hread : ∀ (xs : List VReg), xs.mapM (fun x => σ[x]?) = xs.mapM (fun x => ρ[x]?) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => simp [List.mapM_cons, heq x, ih]
      have hbpCon : ∀ ps vs (r1 r2 r1' : Env), EnvRel r1 r2 → Lir.bindParams r1 ps vs = some r1' →
          ∃ r2', Lir.bindParams r2 ps vs = some r2' ∧ EnvRel r1' r2' := by
        intro ps; induction ps with
        | nil =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨r2, rfl, hr⟩
            | cons _ _ => simp [Lir.bindParams] at hb
        | cons p ps ih =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp [Lir.bindParams] at hb
            | cons v vs => exact ih vs (r1.insert p v) (r2.insert p v) r1' (hr.insert p v) hb
      obtain ⟨σ1, hbp2, hrel'⟩ := hbpCon rets retVals ρ σ ρ1 heq hbp
      exact ⟨σ1, by simp only [Inst.execXmm, bind, hop, hguard, Option.bind_some, hread args, hargs, hk, hbp2, pure], hrel'⟩

private theorem execXmmSeq_congr {ρ σ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {is : List (Inst VReg)} (heq : EnvRel ρ σ)
    (h : execXmmSeq ρ xmms mem ctx is = some (ρ', xmms', mem')) :
    ∃ σ', execXmmSeq σ xmms mem ctx is = some (σ', xmms', mem') ∧ EnvRel ρ' σ' := by
  induction is generalizing ρ σ xmms mem with
  | nil =>
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨σ, rfl, heq⟩
  | cons hd tl ih =>
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := h
      obtain ⟨σ1, hs1, hrel1⟩ := execXmm_congr heq h1
      obtain ⟨σ', hst, hrel'⟩ := ih hrel1 hrest
      exact ⟨σ', by simp [execXmmSeq, hs1, hst], hrel'⟩

theorem swapAt_execXmm (k : Nat) (is : List (Inst VReg))
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx is = some (ρ', xmms', mem')) :
    ∃ σ', execXmmSeq ρ xmms mem ctx (swapAt k is) = some (σ', xmms', mem') ∧ EnvRel ρ' σ' := by
  induction k generalizing is ρ xmms mem with
  | zero =>
      cases is with
      | nil => exact ⟨ρ', h, .refl _⟩
      | cons x rest =>
          cases rest with
          | nil => exact ⟨ρ', h, .refl _⟩
          | cons y tl =>
              simp only [swapAt]
              by_cases hsw : canSwap x y = true
              · simp only [hsw, ↓reduceIte]
                simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
                obtain ⟨⟨ρ1, xm1, m1⟩, hx, ⟨ρ2, xm2, m2⟩, hy, htl⟩ := h
                have h2 : execXmmSeq ρ xmms mem ctx [x, y] = some (ρ2, xm2, m2) := by
                  simp [execXmmSeq, hx, hy]
                obtain ⟨σ2, h2', hrel2⟩ := canSwap_execXmm hsw h2
                obtain ⟨σ', htl', hrel'⟩ := execXmmSeq_congr hrel2 htl
                have hfull : execXmmSeq ρ xmms mem ctx ([y, x] ++ tl) = some (σ', xmms', mem') := by
                  rw [execXmmSeq_append h2']; exact htl'
                exact ⟨σ', hfull, hrel'⟩
              · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
                exact ⟨ρ', h, .refl _⟩
  | succ k ih =>
      cases is with
      | nil => exact ⟨ρ', h, .refl _⟩
      | cons x rest =>
          cases rest with
          | nil => exact ⟨ρ', h, .refl _⟩
          | cons y tl =>
              simp only [swapAt]
              unfold execXmmSeq at h
              simp only [bind, Option.bind_eq_some_iff] at h
              obtain ⟨⟨ρ1, xm1, m1⟩, hx, hrest⟩ := h
              obtain ⟨σ', hrest', hrel'⟩ := ih (y :: tl) (ρ := ρ1) (xmms := xm1) (mem := m1) hrest
              exact ⟨σ', by simp [execXmmSeq, hx, hrest'], hrel'⟩

theorem applyValidSwaps_execXmm (swaps : List Nat) (is : List (Inst VReg))
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx is = some (ρ', xmms', mem')) :
    ∃ σ', execXmmSeq ρ xmms mem ctx (applyValidSwaps is swaps) = some (σ', xmms', mem') ∧ EnvRel ρ' σ' := by
  induction swaps generalizing is ρ' with
  | nil => exact ⟨ρ', h, .refl _⟩
  | cons k ks ih =>
      simp only [applyValidSwaps, List.foldl_cons]
      obtain ⟨σ1, h1, hrel1⟩ := swapAt_execXmm k is h
      obtain ⟨σ2, h2, hrel2⟩ := ih (swapAt k is) h1
      exact ⟨σ2, h2, hrel1.trans hrel2⟩

theorem scheduleSeg_execXmm (seg : List (Inst VReg))
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx seg = some (ρ', xmms', mem')) :
    ∃ σ', execXmmSeq ρ xmms mem ctx (scheduleSeg seg) = some (σ', xmms', mem') ∧ EnvRel ρ' σ' := by
  unfold scheduleSeg
  split
  · exact ⟨ρ', h, .refl _⟩
  · dsimp only
    split
    · exact ⟨ρ', h, .refl _⟩
    · split
      · exact ⟨ρ', h, .refl _⟩
      · exact applyValidSwaps_execXmm _ seg h

private theorem swapAt_mem (k : Nat) (is : List (Inst VReg)) :
    ∀ x ∈ swapAt k is, x ∈ is := by
  induction k generalizing is with
  | zero =>
      cases is with
      | nil => intro _ h; exact h
      | cons a rest =>
          cases rest with
          | nil => intro _ h; exact h
          | cons b tl =>
              simp only [swapAt]; split
              · intro x hx
                simp only [List.mem_cons] at hx ⊢
                rcases hx with rfl | rfl | ht
                · exact .inr (.inl rfl)
                · exact .inl rfl
                · exact .inr (.inr ht)
              · intro _ h; exact h
  | succ k ih =>
      cases is with
      | nil => intro _ h; exact h
      | cons a rest =>
          cases rest with
          | nil => intro _ h; exact h
          | cons b tl =>
              simp only [swapAt]
              intro x hx
              rcases List.mem_cons.1 hx with rfl | ht
              · exact .head _
              · exact .tail _ (ih (b :: tl) x ht)

private theorem applyValidSwaps_mem (swaps : List Nat) (is : List (Inst VReg)) :
    ∀ x ∈ applyValidSwaps is swaps, x ∈ is := by
  induction swaps generalizing is with
  | nil => intro _ h; exact h
  | cons k ks ih =>
      intro x hx
      exact swapAt_mem k is x (ih (swapAt k is) x hx)

private theorem scheduleSeg_mem (seg : List (Inst VReg)) :
    ∀ x ∈ scheduleSeg seg, x ∈ seg := by
  unfold scheduleSeg
  split
  · intro _ h; exact h
  · dsimp only; split
    · intro _ h; exact h
    · split
      · intro _ h; exact h
      · exact applyValidSwaps_mem _ seg

private theorem swapAt_length (k : Nat) (is : List (Inst VReg)) :
    (swapAt k is).length = is.length := by
  induction k generalizing is with
  | zero =>
      cases is with
      | nil => rfl
      | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b tl => simp only [swapAt]; split <;> simp
  | succ k ih =>
      cases is with
      | nil => rfl
      | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b tl => simp [swapAt, ih]

private theorem applyValidSwaps_length (swaps : List Nat) (is : List (Inst VReg)) :
    (applyValidSwaps is swaps).length = is.length := by
  induction swaps generalizing is with
  | nil => rfl
  | cons k ks ih =>
      show (applyValidSwaps (swapAt k is) ks).length = is.length
      rw [ih (swapAt k is), swapAt_length]

private theorem scheduleSeg_length (seg : List (Inst VReg)) :
    (scheduleSeg seg).length = seg.length := by
  unfold scheduleSeg
  split
  · rfl
  · dsimp only; split
    · rfl
    · split
      · rfl
      · exact applyValidSwaps_length _ seg

/-! ## 5. Chunk decomposition of `scheduleBody` -/

private def bodyChunksAux : List (Inst VReg) → List (Inst VReg) → List (List (Inst VReg))
  | accRev, [] => if accRev.isEmpty then [] else [accRev.reverse]
  | accRev, i :: rest =>
      if isSchedInst i then bodyChunksAux (i :: accRev) rest
      else (if accRev.isEmpty then [] else [accRev.reverse]) ++ [[i]] ++ bodyChunksAux [] rest

private def bodyChunks (is : List (Inst VReg)) : List (List (Inst VReg)) :=
  bodyChunksAux [] is

private def schedChunk (c : List (Inst VReg)) : List (Inst VReg) :=
  if c.all isSchedInst then scheduleSeg c else c

private theorem bodyChunksAux_flatten (accRev is : List (Inst VReg)) :
    (bodyChunksAux accRev is).flatten = accRev.reverse ++ is := by
  induction is generalizing accRev with
  | nil =>
      unfold bodyChunksAux
      cases accRev <;> simp
  | cons i rest ih =>
      unfold bodyChunksAux
      split
      · rw [ih (i :: accRev)]; simp
      · cases accRev <;> simp [ih []]

private theorem bodyChunksAux_sched (accRev is : List (Inst VReg))
    (hacc : accRev.all isSchedInst = true) :
    ((bodyChunksAux accRev is).map schedChunk).flatten = scheduleBodyAux accRev is := by
  induction is generalizing accRev with
  | nil =>
      unfold bodyChunksAux scheduleBodyAux
      cases accRev with
      | nil => rfl
      | cons a as =>
          have hall : (a :: as).reverse.all isSchedInst = true := by
            simp only [List.all_eq_true] at hacc ⊢
            intro x hx; exact hacc x (List.mem_reverse.1 hx)
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.flatten_cons, List.flatten_nil, List.append_nil, schedChunk, hall]
  | cons i rest ih =>
      unfold bodyChunksAux scheduleBodyAux
      by_cases hsi : isSchedInst i = true
      · simp only [hsi, ↓reduceIte]
        exact ih (i :: accRev) (by simp [hsi, hacc])
      · simp only [hsi, Bool.false_eq_true, ↓reduceIte]
        have hbar : schedChunk [i] = [i] := by simp [schedChunk, hsi]
        cases accRev with
        | nil =>
            simp [hbar, ih [] (by simp)]
        | cons a as =>
            have hall : (a :: as).reverse.all isSchedInst = true := by
              simp only [List.all_eq_true] at hacc ⊢
              intro x hx; exact hacc x (List.mem_reverse.1 hx)
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons,
              List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
              hbar, ih [] (by simp)]
            simp only [schedChunk, hall, ↓reduceIte]

private theorem bodyChunksAux_valid (accRev is : List (Inst VReg))
    (hacc : accRev.all isSchedInst = true) :
    ∀ c ∈ bodyChunksAux accRev is,
      c ≠ [] ∧ (c.all isSchedInst = true ∨ ∃ bar, c = [bar] ∧ isSchedInst bar = false) := by
  induction is generalizing accRev with
  | nil =>
      unfold bodyChunksAux
      cases accRev with
      | nil => intro _ h; cases h
      | cons a as =>
          intro c hc; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
          subst hc
          refine ⟨by simp, .inl ?_⟩
          simp only [List.all_eq_true] at hacc ⊢
          intro x hx; exact hacc x (List.mem_reverse.1 hx)
  | cons i rest ih =>
      unfold bodyChunksAux
      by_cases hsi : isSchedInst i = true
      · simp only [hsi, ↓reduceIte]
        exact ih (i :: accRev) (by simp [hsi, hacc])
      · simp only [hsi, Bool.false_eq_true, ↓reduceIte]
        intro c hc
        rcases List.mem_append.1 hc with h1 | h2
        · rcases List.mem_append.1 h1 with hpre | hbar
          · cases accRev with
            | nil => simp at hpre
            | cons a as =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hpre
                subst hpre
                refine ⟨by simp, .inl ?_⟩
                simp only [List.all_eq_true] at hacc ⊢
                intro x hx; exact hacc x (List.mem_reverse.1 hx)
          · simp only [List.mem_singleton] at hbar; subst hbar
            exact ⟨by simp, .inr ⟨i, rfl, Bool.eq_false_iff.mpr hsi⟩⟩
        · exact ih [] (by simp) c h2

private theorem bodyChunks_flatten (is : List (Inst VReg)) :
    (bodyChunks is).flatten = is := by
  simpa [bodyChunks] using bodyChunksAux_flatten [] is

private theorem bodyChunks_sched (is : List (Inst VReg)) :
    ((bodyChunks is).map schedChunk).flatten = scheduleBody is := by
  simpa [bodyChunks, scheduleBody] using bodyChunksAux_sched [] is (by simp)

private theorem bodyChunks_valid (is : List (Inst VReg)) :
    ∀ c ∈ bodyChunks is,
      c ≠ [] ∧ (c.all isSchedInst = true ∨ ∃ bar, c = [bar] ∧ isSchedInst bar = false) :=
  bodyChunksAux_valid [] is (by simp)

private theorem schedChunk_length (c : List (Inst VReg)) :
    (schedChunk c).length = c.length := by
  unfold schedChunk; split
  · exact scheduleSeg_length c
  · rfl

private theorem schedChunk_execXmm {c : List (Inst VReg)}
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx c = some (ρ', xmms', mem')) :
    ∃ σ', execXmmSeq ρ xmms mem ctx (schedChunk c) = some (σ', xmms', mem') ∧ EnvRel ρ' σ' := by
  unfold schedChunk; split
  · exact scheduleSeg_execXmm c h
  · exact ⟨ρ', h, .refl _⟩

private theorem schedChunk_noCall {c : List (Inst VReg)} (h : c.all isSchedInst = true) :
    ∀ i ∈ schedChunk c, ∀ g vs rs, i ≠ .call g vs rs := by
  simp only [schedChunk, h, ↓reduceIte]
  intro i hi g vs rs hc; subst hc
  have hmem := scheduleSeg_mem c _ hi
  simp only [List.all_eq_true] at h
  have := h (.call g vs rs) hmem
  simp [isSchedInst] at this

private theorem schedChunk_noExt {c : List (Inst VReg)} (h : c.all isSchedInst = true) :
    ∀ i ∈ schedChunk c, ∀ id a r, i ≠ .externCall id a r := by
  simp only [schedChunk, h, ↓reduceIte]
  intro i hi id a r hc; subst hc
  have hmem := scheduleSeg_mem c _ hi
  simp only [List.all_eq_true] at h
  have := h (.externCall id a r) hmem
  simp [isSchedInst] at this

private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem scheduleBody_length (is : List (Inst VReg)) :
    (scheduleBody is).length = is.length := by
  have h1 := congrArg List.length (bodyChunks_sched is)
  have h2 := congrArg List.length (bodyChunks_flatten is)
  rw [← h1, ← h2]
  have hlen : ∀ (cs : List (List (Inst VReg))),
      (cs.map schedChunk).flatten.length = cs.flatten.length := by
    intro cs; induction cs with
    | nil => rfl
    | cons c cs ih => simp [schedChunk_length, ih]
  exact hlen (bodyChunks is)

private theorem take_flatten_length (cs : List (List (Inst VReg))) (ci : Nat) :
    ((cs.take ci).map schedChunk).flatten.length = (cs.take ci).flatten.length := by
  have hlen : ∀ (ds : List (List (Inst VReg))),
      (ds.map schedChunk).flatten.length = ds.flatten.length := by
    intro ds; induction ds with
    | nil => rfl
    | cons c ds ih => simp [schedChunk_length, ih]
  exact hlen (cs.take ci)

/-! ## 6. Whole-program lock-step simulation (`optProgram_sim`) -/

private theorem execXmm_ext_irrel {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word}
    {i : Inst VReg} {ext₁ ext₂ : ExternSpec.ExternEnv}
    (hne : ∀ id a r, i ≠ .externCall id a r) :
    i.execXmm ρ xmms mem ctx ext₁ = i.execXmm ρ xmms mem ctx ext₂ := by
  cases i <;> first | rfl | exact absurd rfl (hne _ _ _)

private theorem step_noncall_eq {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size)
    (hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match Inst.execXmm fr.env xmms mem ctx (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
      | some (ρ, xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases hi : blk.body[fr.pos]'hlt with
  | call g vs rs => exact absurd hi (hnc g vs rs)
  | _ => rfl

private theorem execXmmSeq_star {q : VProgram} {xf : Func VReg} {xb : Block VReg}
    {fr : Frame} {rest : List Frame} {ctx : Word}
    (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb) :
    ∀ (is A B : List (Inst VReg)) (fr₀ : Frame) (xmms₀ xmms' : X86.Xmms)
      (mem₀ mem' : Memory) (σ' : Env),
      fr₀.fn = fr.fn → fr₀.label = fr.label →
      xb.body.toList = A ++ is ++ B →
      (∀ i ∈ is, ∀ g vs rs, i ≠ .call g vs rs) →
      (∀ i ∈ is, ∀ id a r, i ≠ .externCall id a r) →
      fr₀.pos = A.length →
      execXmmSeq fr₀.env xmms₀ mem₀ ctx is = some (σ', xmms', mem') →
      Sem.Star (Xv.step q)
        { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr₀ with pos := A.length + is.length, env := σ' } :: rest }
  | [], A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', _, _, _, _, _, hpos, hx => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨fn₀, l₀, p₀, e₀, d₀⟩ := fr₀
      simp only at hpos ⊢; subst hpos
      exact .refl _
  | i :: is, A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', hfn, hl, hbody, hnc, hneExt, hpos, hx => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := hx
      have hlt : fr₀.pos < xb.body.size := by
        have := congrArg List.length hbody
        simp only [Array.length_toList, List.length_append, List.length_cons] at this
        omega
      have hget : xb.body[fr₀.pos]'hlt = i := by
        have h1' : xb.body.toList[fr₀.pos]? = some i := by rw [hbody, hpos]; simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
        exact Option.some.inj h1'
      have hnc0 : ∀ g vs rs, xb.body[fr₀.pos]'hlt ≠ .call g vs rs := by
        rw [hget]; exact hnc i (.head _)
      have hstep : Xv.step q { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } =
          .next { mem := m1, ctx, xmms := xm1, stack := { fr₀ with pos := fr₀.pos + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (by rw [hfn]; exact hf) (by rw [hl]; exact hb) hlt hnc0, hget,
          execXmm_ext_irrel (ext₂ := ExternSpec.ExternEnv.empty) (hneExt i (.head _)), h1]
      have htail := execXmmSeq_star (rest := rest) hf hb is (A ++ [i]) B
        { fr₀ with pos := fr₀.pos + 1, env := ρ1 } xm1 xmms' m1 mem' σ' hfn hl
        (by rw [hbody]; simp) (fun j hj => hnc j (.tail _ hj)) (fun j hj => hneExt j (.tail _ hj)) (by simp [hpos]) hrest
      have hfrEq : ({ { fr₀ with pos := fr₀.pos + 1, env := ρ1 } with pos := (A ++ [i]).length + is.length, env := σ' } : Frame) =
          { fr₀ with pos := A.length + (i :: is).length, env := σ' } := by
        simp; omega
      rw [hfrEq] at htail
      exact Sem.Star.free hstep htail

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Inactive caller frames sit at identical chunk-boundary positions with `EnvRel` environments. -/
private def CallerFrameRel (q : VProgram) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.pos = fr.pos ∧ fr'.dsts = fr.dsts ∧
  EnvRel fr.env fr'.env ∧
  ∀ f blk, q.funcs[fr.fn]? = some f → f.blocks[fr.label]? = some blk →
    ∃ ci, ci ≤ (bodyChunks blk.body.toList).length ∧
      fr.pos = ((bodyChunks blk.body.toList).take ci).flatten.length

/-- Top-frame relation: either at a chunk boundary (with matching `mem`/`xmms` and `EnvRel` env),
or strictly inside a schedulable chunk `c = chunks[ci]` while the target waits at the chunk start. -/
private def TopFrameRel (q : VProgram) (ctx : Word) (mem1 mem2 : Memory)
    (xm1 xm2 : X86.Xmms) (fr1 fr2 : Frame) : Prop :=
  fr2.fn = fr1.fn ∧ fr2.label = fr1.label ∧ fr2.dsts = fr1.dsts ∧
  ( (fr2.pos = fr1.pos ∧ EnvRel fr1.env fr2.env ∧ mem2 = mem1 ∧ xm2 = xm1 ∧
     ∀ f blk, q.funcs[fr1.fn]? = some f → f.blocks[fr1.label]? = some blk →
       (fr1.pos ≥ blk.body.size ∨
        ∃ ci, ci ≤ (bodyChunks blk.body.toList).length ∧
          fr1.pos = ((bodyChunks blk.body.toList).take ci).flatten.length))
  ∨ (∃ f blk ci c off ρ0,
      q.funcs[fr1.fn]? = some f ∧ f.blocks[fr1.label]? = some blk ∧
      (bodyChunks blk.body.toList)[ci]? = some c ∧
      c.all isSchedInst = true ∧
      0 < off ∧ off < c.length ∧
      fr2.pos = ((bodyChunks blk.body.toList).take ci).flatten.length ∧
      fr1.pos = fr2.pos + off ∧
      EnvRel ρ0 fr2.env ∧
      execXmmSeq ρ0 xm2 mem2 ctx (c.take off) = some (fr1.env, xm1, mem1)) )

private def StateRel (q : VProgram) (s1 s2 : Xv.State) : Prop :=
  s2.ctx = s1.ctx ∧
  match s1.stack, s2.stack with
  | [], [] => s2.mem = s1.mem ∧ s2.xmms = s1.xmms
  | fr1 :: rest1, fr2 :: rest2 =>
      TopFrameRel q s1.ctx s1.mem s2.mem s1.xmms s2.xmms fr1 fr2 ∧
      ListRel (CallerFrameRel q) rest1 rest2
  | _, _ => False

private theorem readAll_congr {ρ σ : Env} (heq : EnvRel ρ σ) (vs : List VReg) :
    readAll ρ vs = readAll σ vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [readAll, List.mapM_cons, heq v]
      have htl : vs.mapM (fun r => ρ[r]?) = vs.mapM (fun r => σ[r]?) := ih
      rw [htl]

private theorem bindParams_congr {ρ σ ρ' : Env} {ps : List VReg} {vals : List Word}
    (heq : EnvRel ρ σ) (h : Lir.bindParams ρ ps vals = some ρ') :
    ∃ σ', Lir.bindParams σ ps vals = some σ' ∧ EnvRel ρ' σ' := by
  induction ps generalizing ρ σ vals with
  | nil =>
      cases vals with
      | nil => simp [Lir.bindParams] at h; subst h; exact ⟨σ, rfl, heq⟩
      | cons _ _ => simp [Lir.bindParams] at h
  | cons p ps ih =>
      cases vals with
      | nil => simp [Lir.bindParams] at h
      | cons v vs =>
          simp only [Lir.bindParams] at h ⊢
          exact ih (heq.insert p v) h

private theorem execJcc_congr {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {c : X86.Condition} {taken : Bool}
    (heq : EnvRel ρ σ)
    (h : execJcc p pargs defs c ρ mem ctx = some (ρ', mem', taken)) :
    ∃ σ', execJcc p pargs defs c σ mem ctx = some (σ', mem', taken) ∧ EnvRel ρ' σ' := by
  simp only [execJcc, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨bs, hbs, ⟨ρ1, m1, fl⟩, hex, t, ht, rfl, rfl, rfl⟩ := h
  unfold execBound at hex
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hex
  have hmap : ∀ (ls : List (X86.GPR × VReg)), ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
    intro ls; induction ls with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, loadValue, heq x.2, ih]
  refine ⟨readBack core σ pl.reads.reverse,
    ⟨bs, hbs, (readBack core σ pl.reads.reverse, core.memory, fl'),
      by unfold execBound; simp only [bind, Option.bind_some, hfold, hmap, hvals, hguard, hrun, pure],
      t, ht, rfl, rfl, rfl⟩,
    readBack_congr core heq pl.reads.reverse⟩

private theorem getFunc_optProgram {q : VProgram} {fn : FunId} {f : Func VReg}
    (h : q.funcs[fn]? = some f) : (optProgram q).funcs[fn]? = some (optFunc f) := by
  simp [optProgram, h]

private theorem getBlock_optFunc {f : Func VReg} {l : Label} {b : Block VReg}
    (h : f.blocks[l]? = some b) :
    (optFunc f).blocks[l]? = some { b with body := (scheduleBody b.body.toList).toArray } := by
  simp [optFunc, h]

private theorem enter_optProgram {q : VProgram} {g : FunId} {vs : List Word} {fr : Frame}
    (h : Xv.enter q g vs = some fr) :
    Xv.enter (optProgram q) g vs = some fr ∧ fr.pos = 0 := by
  simp only [Xv.enter, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨f, hf, env, hbp, rfl⟩ := h
  have hf' := getFunc_optProgram hf
  refine ⟨?_, rfl⟩
  simp [Xv.enter, hf', optFunc, hbp]

private theorem takeEdge_congr {q : VProgram} {f : Func VReg}
    {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {ρ1 ρ2 : Env} {e : Edge VReg} {s1' : Xv.State} {tick : Bool}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (heq : EnvRel ρ1 ρ2)
    (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (h : Xv.takeEdge f { mem, ctx, xmms, stack := fr1 :: rest1 } fr1 rest1 ρ1 e = .next s1' tick) :
    ∃ s2', Xv.takeEdge (optFunc f) { mem, ctx, xmms, stack := fr2 :: rest2 } fr2 rest2 ρ2 e = .next s2' tick ∧
      StateRel q s1' s2' := by
  unfold Xv.takeEdge at h ⊢
  cases hvals : readAll ρ1 e.args with
  | none => simp [hvals] at h
  | some vals =>
      have hvals' : readAll ρ2 e.args = some vals := by rw [← readAll_congr heq]; exact hvals
      simp only [hvals] at h
      simp only [hvals']
      cases hblk : f.blocks[e.target]? with
      | none => simp [hblk] at h
      | some target =>
          have hblk' := getBlock_optFunc hblk
          simp only [hblk] at h
          simp only [hblk']
          cases hbp : Lir.bindParams ρ1 target.params vals with
          | none => simp [hbp] at h
          | some env1 =>
              obtain ⟨env2, hbp2, heq'⟩ := bindParams_congr heq hbp
              rw [hbp] at h
              simp only [Sem.Step.next.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hbp2]
              refine ⟨{ mem, ctx, xmms, stack := { fr2 with label := e.target, pos := 0, env := env2 } :: rest2 },
                by rw [hlab], ⟨rfl, ?_, hrest⟩⟩
              refine ⟨hfn, rfl, hdest, .inl ⟨rfl, heq', rfl, rfl, ?_⟩⟩
              intro f0 blk0 _ _
              exact .inr ⟨0, Nat.zero_le _, rfl⟩

private theorem list_take_succ_eq {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.take (i + 1) = xs.take i ++ [x] := by
  have hlt : i < xs.length := by
    cases hlt : decide (i < xs.length) with
    | true => exact of_decide_eq_true hlt
    | false => rw [List.getElem?_eq_none (by have := of_decide_eq_false hlt; omega)] at h; cases h
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h; subst h
  exact List.take_succ_eq_append_getElem hlt

private theorem list_split_at_chunk {α : Type} (xs : List (List α)) (i : Nat) (x : List α)
    (h : xs[i]? = some x) :
    xs.flatten = (xs.take i).flatten ++ x ++ (xs.drop (i + 1)).flatten := by
  have hlt : i < xs.length := by
    cases hlt : decide (i < xs.length) with
    | true => exact of_decide_eq_true hlt
    | false => rw [List.getElem?_eq_none (by have := of_decide_eq_false hlt; omega)] at h; cases h
  have hsp : xs = xs.take i ++ x :: xs.drop (i + 1) := by
    have h1 := (List.take_append_drop i xs).symm
    have h2 : xs.drop i = x :: xs.drop (i + 1) := by
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h; subst h
      exact List.drop_eq_getElem_cons hlt
    rw [h2] at h1; exact h1
  have hf := congrArg List.flatten hsp
  simpa [List.append_assoc] using hf

private theorem step_boundary_body_sched {q : VProgram} {ctx1 : Word} {mem1' : Memory}
    {xm1 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk : Block VReg} {ci : Nat} {c : List (Inst VReg)}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (hpos : fr2.pos = fr1.pos) (henv : EnvRel fr1.env fr2.env) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hlt : fr1.pos < blk.body.size)
    (hciLt : ci < (bodyChunks blk.body.toList).length)
    (hciPos : fr1.pos = ((bodyChunks blk.body.toList).take ci).flatten.length)
    (hcGet : (bodyChunks blk.body.toList)[ci]? = some c)
    (hcLenPos : 0 < c.length)
    (hcAll : c.all isSchedInst = true)
    (hinstEq : blk.body[fr1.pos]'hlt = c[0]'hcLenPos)
    (hsplit2 : scheduleBody blk.body.toList =
      (((bodyChunks blk.body.toList).take ci).map schedChunk).flatten ++ schedChunk c ++
      (((bodyChunks blk.body.toList).drop (ci + 1)).map schedChunk).flatten)
    (hstep : Xv.step q { mem := mem1', ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optProgram q)) { mem := mem1', ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  let chunks := bodyChunks blk.body.toList
  have hf' := getFunc_optProgram hf
  have hb' := getBlock_optFunc hb
  have hnc0 : ∀ g vs rs, blk.body[fr1.pos]'hlt ≠ .call g vs rs := by
    rw [hinstEq]; intro g vs rs heq
    have hmem : Inst.call g vs rs ∈ c := heq ▸ List.getElem_mem hcLenPos
    simp only [List.all_eq_true] at hcAll
    have := hcAll _ hmem; simp [isSchedInst] at this
  have hinstExec : ∃ ρ1 xm1' m1',
      (c[0]'hcLenPos).execXmm fr1.env xm1 mem1' ctx1 = some (ρ1, xm1', m1') ∧
      s1' = { mem := m1', ctx := ctx1, xmms := xm1', stack := { fr1 with pos := fr1.pos + 1, env := ρ1 } :: rest1 } ∧
      tick = false := by
    have hne0 : ∀ id a r, (c[0]'hcLenPos) ≠ .externCall id a r := fun id a r heq => by
      have hmem : Inst.externCall id a r ∈ c := heq ▸ List.getElem_mem hcLenPos
      simp only [List.all_eq_true] at hcAll; have := hcAll _ hmem; simp [isSchedInst] at this
    rw [step_noncall_eq hf hb hlt hnc0, hinstEq, execXmm_ext_irrel (ext₂ := ExternSpec.ExternEnv.empty) hne0] at hstep
    cases hex : (c[0]'hcLenPos).execXmm fr1.env xm1 mem1' ctx1 with
    | none => simp [hex] at hstep
    | some res =>
        obtain ⟨ρ1, xm1', m1'⟩ := res
        simp only [hex, Sem.Step.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact ⟨ρ1, xm1', m1', rfl, rfl, rfl⟩
  obtain ⟨ρ1, xm1', m1', hex0, rfl, rfl⟩ := hinstExec
  by_cases hlen1 : c.length = 1
  · have hcSing : c = [c[0]'hcLenPos] := by
      have haux : ∀ (l : List (Inst VReg)) (h1 : l.length = 1) (hp : 0 < l.length), l = [l[0]'hp] := by
        intro l h1 hp; cases l with
        | nil => cases h1
        | cons a tl => cases tl with | nil => rfl | cons _ _ => cases h1
      exact haux c hlen1 hcLenPos
    have hseq1 : execXmmSeq fr1.env xm1 mem1' ctx1 c = some (ρ1, xm1', m1') := by
      have h0 : execXmmSeq fr1.env xm1 mem1' ctx1 [c[0]'hcLenPos] = some (ρ1, xm1', m1') := by
        simp [execXmmSeq, hex0]
      exact hcSing.symm ▸ h0
    obtain ⟨σ1, hseq2, hrel1⟩ := execXmmSeq_congr henv hseq1
    obtain ⟨σ2, hseq2', hrel2⟩ := schedChunk_execXmm hseq2
    have hstar := execXmmSeq_star (rest := rest2) (fr := fr2)
      (by rw [hfn]; exact hf') (by rw [hlab]; exact hb')
      (schedChunk c) ((chunks.take ci).map schedChunk).flatten ((chunks.drop (ci + 1)).map schedChunk).flatten
      fr2 xm1 xm1' mem1' m1' σ2 rfl rfl
      (by simpa using hsplit2) (schedChunk_noCall hcAll)
      (schedChunk_noExt hcAll)
      (by rw [hpos, hciPos, take_flatten_length]) hseq2'
    have hnextPos : ((chunks.take ci).map schedChunk).flatten.length + (schedChunk c).length =
        ((chunks.take (ci + 1)).flatten).length := by
      rw [take_flatten_length, schedChunk_length, list_take_succ_eq hcGet]
      simp [chunks]
    have hpos1Eq : fr1.pos + 1 = ((chunks.take (ci + 1)).flatten).length := by
      rw [hciPos, list_take_succ_eq hcGet]; simp [hlen1]
    refine ⟨_, hstar, ⟨rfl, ?_, hrest⟩⟩
    refine ⟨hfn, hlab, hdest, .inl ⟨by rw [hnextPos, hpos1Eq], hrel1.trans hrel2, rfl, rfl, ?_⟩⟩
    intro f0 blk0 hf0 hb0
    rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
    exact .inr ⟨ci + 1, by omega, hpos1Eq⟩
  · have hoffLt1 : 1 < c.length := by omega
    have htake1 : c.take 1 = [c[0]'hcLenPos] := by
      have haux : ∀ (l : List (Inst VReg)) (hp : 0 < l.length), l.take 1 = [l[0]'hp] := by
        intro l hp; cases l with
        | nil => cases hp
        | cons _ _ => rfl
      exact haux c hcLenPos
    refine ⟨_, .refl _, ⟨rfl, ?_, hrest⟩⟩
    refine ⟨hfn, hlab, hdest, .inr ⟨f, blk, ci, c, 1, fr1.env, hf, hb, hcGet, hcAll,
      Nat.zero_lt_one, hoffLt1, by rw [hpos, hciPos], by simp [hpos], henv, ?_⟩⟩
    rw [htake1]; simp [execXmmSeq, hex0]

private theorem step_boundary_body_bar {q : VProgram} {mem1 : Memory} {ctx1 : Word}
    {xm1 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk : Block VReg} {ci : Nat} {c : List (Inst VReg)} {bar : Inst VReg}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (hpos : fr2.pos = fr1.pos) (henv : EnvRel fr1.env fr2.env) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hlt : fr1.pos < blk.body.size)
    (hciLt : ci < (bodyChunks blk.body.toList).length)
    (hciPos : fr1.pos = ((bodyChunks blk.body.toList).take ci).flatten.length)
    (hcGet : (bodyChunks blk.body.toList)[ci]? = some c)
    (hcEq : c = [bar]) (hbarFalse : isSchedInst bar = false)
    (hsplit1 : blk.body.toList = ((bodyChunks blk.body.toList).take ci).flatten ++ c ++ ((bodyChunks blk.body.toList).drop (ci + 1)).flatten)
    (hsplit2 : scheduleBody blk.body.toList =
      (((bodyChunks blk.body.toList).take ci).map schedChunk).flatten ++ schedChunk c ++
      (((bodyChunks blk.body.toList).drop (ci + 1)).map schedChunk).flatten)
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optProgram q)) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  let chunks := bodyChunks blk.body.toList
  have hf' := getFunc_optProgram hf
  have hb' := getBlock_optFunc hb
  have hlenEq : (scheduleBody blk.body.toList).length = blk.body.size := by
    simpa using scheduleBody_length blk.body.toList
  have hbarEq : blk.body[fr1.pos]'hlt = bar := by
    have h1' : blk.body.toList[fr1.pos]? = some bar := by
      rw [hsplit1, hcEq, hciPos, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
    exact Option.some.inj h1'
  have hlt2 : fr2.pos < (scheduleBody blk.body.toList).toArray.size := by
    simp [hpos, hlenEq, hlt]
  have hbarEq2 : (scheduleBody blk.body.toList).toArray[fr2.pos]'hlt2 = bar := by
    have hscBar : schedChunk c = [bar] := by rw [hcEq]; simp [schedChunk, hbarFalse]
    have hget2 : (scheduleBody blk.body.toList)[fr2.pos]? = some bar := by
      rw [hsplit2, hscBar, hpos, hciPos, ← take_flatten_length, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hget2' : (scheduleBody blk.body.toList).toArray[fr2.pos]? = some bar := by
      simpa [Array.getElem?_toList] using hget2
    rw [Array.getElem?_eq_getElem hlt2] at hget2'
    exact Option.some.inj hget2'
  have hposNext : fr1.pos + 1 = ((chunks.take (ci + 1)).flatten).length := by
    rw [hciPos, list_take_succ_eq hcGet, hcEq]; simp
  by_cases hcall : ∃ g args rets, bar = .call g args rets
  · obtain ⟨g, args, rets, hbar⟩ := hcall
    rw [hbar] at hbarEq hbarEq2
    unfold Xv.step at hstep
    simp only [hf, hb, hlt, ↓reduceDIte, hbarEq] at hstep
    cases hvals : readAll fr1.env args with
    | none => simp [hvals] at hstep
    | some vals =>
        simp only [hvals, bind, Option.bind_some] at hstep
        cases hent : Xv.enter q g vals with
        | none => simp [hent] at hstep
        | some callee =>
            simp only [hent, Sem.Step.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hvals2 : readAll fr2.env args = some vals := by
              rw [← readAll_congr henv]; exact hvals
            obtain ⟨hent2, hcalleePos⟩ := enter_optProgram hent
            have hstep2 : Xv.step (optProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
                .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty,
                        stack := callee :: { fr2 with pos := fr2.pos + 1, dsts := rets } :: rest2 } true := by
              unfold Xv.step
              simp only [hfn, hlab, hf', hb', hlt2, ↓reduceDIte, hbarEq2, hvals2, bind, Option.bind_some, hent2]
            refine ⟨_, Sem.Star.charge hstep2 (.refl _), ⟨rfl, ?_, .cons ?_ hrest⟩⟩
            · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, .refl _, rfl, rfl, ?_⟩⟩
              intro _ _ _ _; exact .inr ⟨0, Nat.zero_le _, by simp [hcalleePos]⟩
            · refine ⟨hfn, hlab, by simp [hpos], rfl, henv, ?_⟩
              intro f0 blk0 hf0 hb0
              rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
              exact ⟨ci + 1, by omega, hposNext⟩
  · have hncBar : ∀ g vs rs, bar ≠ .call g vs rs := fun g vs rs heq => hcall ⟨g, vs, rs, heq⟩
    have hnc1 : ∀ g vs rs, blk.body[fr1.pos]'hlt ≠ .call g vs rs := by rw [hbarEq]; exact hncBar
    have hnc2 : ∀ g vs rs, (scheduleBody blk.body.toList).toArray[fr2.pos]'hlt2 ≠ .call g vs rs := by
      rw [hbarEq2]; exact hncBar
    rw [step_noncall_eq hf hb hlt hnc1, hbarEq] at hstep
    cases hex : bar.execXmm fr1.env xm1 mem1 ctx1 (ExternSpec.defaultEnv q.externs) with
    | none => simp [hex] at hstep
    | some res =>
        obtain ⟨ρ1, xm1', m1'⟩ := res
        simp only [hex, Sem.Step.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨σ1, hex2, hrel1⟩ := execXmm_congr henv hex
        have hst2 : Xv.step (optProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
            .next { mem := m1', ctx := ctx1, xmms := xm1', stack := { fr2 with pos := fr2.pos + 1, env := σ1 } :: rest2 } false := by
          rw [step_noncall_eq (by rw [hfn]; exact hf') (by rw [hlab]; exact hb') hlt2 hnc2, optProgram_externs, hbarEq2, hex2]
        refine ⟨_, Sem.Star.free hst2 (.refl _), ⟨rfl, ?_, hrest⟩⟩
        refine ⟨hfn, hlab, hdest, .inl ⟨by simp [hpos], hrel1, rfl, rfl, ?_⟩⟩
        intro f0 blk0 hf0 hb0
        rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
        exact .inr ⟨ci + 1, by omega, hposNext⟩

private theorem step_boundary_term {q : VProgram} {mem1 : Memory} {ctx1 : Word}
    {xm1 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk : Block VReg}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (hpos : fr2.pos = fr1.pos) (henv : EnvRel fr1.env fr2.env) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hlt : ¬ fr1.pos < blk.body.size)
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optProgram q)) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  have hf' := getFunc_optProgram hf
  have hb' := getBlock_optFunc hb
  have hlenEq : (scheduleBody blk.body.toList).length = blk.body.size := by
    simpa using scheduleBody_length blk.body.toList
  have hlt2 : ¬ fr2.pos < (scheduleBody blk.body.toList).toArray.size := by
    simp [hpos, hlenEq, hlt]
  unfold Xv.step at hstep
  simp only [hf, hb, hlt, ↓reduceDIte] at hstep
  have hstep2_eq : Xv.step (optProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
      match blk.term with
      | .jmp e => Xv.takeEdge (optFunc f) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } fr2 rest2 fr2.env e
      | .jcc p pargs defs c t fl =>
          match execJcc p pargs defs c fr2.env mem1 ctx1 with
          | some (ρ, mem', taken) =>
              Xv.takeEdge (optFunc f) { mem := mem', ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } fr2 rest2 ρ (if taken then t else fl)
          | none => .stuck
      | .ret vs =>
          match readAll fr2.env vs with
          | none => .stuck
          | some vals =>
              match rest2 with
              | [] => .done (vals, mem1)
              | caller :: rest =>
                  match Lir.bindParams caller.env caller.dsts vals with
                  | some env => .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty, stack := { caller with env, dsts := [] } :: rest } false
                  | none => .stuck
      | .tail g args =>
          match readAll fr2.env args >>= Xv.enter (optProgram q) g with
          | some fr => .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty, stack := fr :: rest2 } true
          | none => .stuck
      | .fail r => .fail r
      | .trap => .trap := by
    unfold Xv.step
    simp only [hfn, hlab, hf', hb', hlt2, ↓reduceDIte]
    cases blk.term <;> dsimp only <;> try rfl
    cases readAll fr2.env _ <;> try rfl
    cases hrest <;> rfl
  cases ht : blk.term with
  | jmp e =>
      rw [ht] at hstep hstep2_eq; dsimp only at hstep hstep2_eq
      obtain ⟨s2', hte2, hrel'⟩ := takeEdge_congr hfn hlab hdest henv hrest hstep
      rw [hte2] at hstep2_eq
      cases tick
      · exact ⟨s2', Sem.Star.free hstep2_eq (.refl _), hrel'⟩
      · exact ⟨s2', Sem.Star.charge hstep2_eq (.refl _), hrel'⟩
  | jcc p pargs defs c t fl =>
      rw [ht] at hstep hstep2_eq; dsimp only at hstep hstep2_eq
      cases hj : execJcc p pargs defs c fr1.env mem1 ctx1 with
      | none => simp [hj] at hstep
      | some res =>
          obtain ⟨ρ1, m1', taken⟩ := res
          simp only [hj] at hstep
          obtain ⟨σ1, hj2, hrel1⟩ := execJcc_congr henv hj
          rw [hj2] at hstep2_eq; dsimp only at hstep2_eq
          obtain ⟨s2', hte2, hrel'⟩ := takeEdge_congr hfn hlab hdest hrel1 hrest hstep
          rw [hte2] at hstep2_eq
          cases tick
          · exact ⟨s2', Sem.Star.free hstep2_eq (.refl _), hrel'⟩
          · exact ⟨s2', Sem.Star.charge hstep2_eq (.refl _), hrel'⟩
  | ret vs =>
      rw [ht] at hstep hstep2_eq; dsimp only at hstep hstep2_eq
      cases hvals : readAll fr1.env vs with
      | none => simp [hvals] at hstep
      | some vals =>
          have hvals2 : readAll fr2.env vs = some vals := by
            rw [← readAll_congr henv]; exact hvals
          simp only [hvals] at hstep
          simp only [hvals2] at hstep2_eq
          cases rest1 with
          | nil => simp at hstep
          | cons c1 r1 =>
              cases hrest with
              | cons hcr hrest' =>
                  rename_i c2 r2
                  cases hbp : Lir.bindParams c1.env c1.dsts vals with
                  | none => simp [hbp] at hstep
                  | some env1 =>
                      simp only [hbp, Sem.Step.next.injEq] at hstep
                      obtain ⟨rfl, rfl⟩ := hstep
                      obtain ⟨hcfn, hclab, hcpos, hcdest, hcenv, hcbound⟩ := hcr
                      obtain ⟨env2, hbp2, henv'⟩ := bindParams_congr hcenv hbp
                      simp only [hcdest, hbp2] at hstep2_eq
                      refine ⟨_, Sem.Star.free hstep2_eq (.refl _), ⟨rfl, ?_, hrest'⟩⟩
                      refine ⟨hcfn, hclab, rfl, .inl ⟨hcpos, henv', rfl, rfl, ?_⟩⟩
                      intro f0 blk0 hf0 hb0
                      exact .inr (hcbound f0 blk0 hf0 hb0)
  | tail g args =>
      rw [ht] at hstep hstep2_eq; dsimp only at hstep hstep2_eq
      cases hvals : readAll fr1.env args with
      | none => simp [hvals] at hstep
      | some vals =>
          have hvals2 : readAll fr2.env args = some vals := by
            rw [← readAll_congr henv]; exact hvals
          simp only [hvals, bind, Option.bind_some] at hstep
          cases hent : Xv.enter q g vals with
          | none => simp [hent] at hstep
          | some callee =>
              simp only [hent, Sem.Step.next.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              obtain ⟨hent2, hcalleePos⟩ := enter_optProgram hent
              simp only [hvals2, bind, Option.bind_some, hent2] at hstep2_eq
              refine ⟨_, Sem.Star.charge hstep2_eq (.refl _), ⟨rfl, ?_, hrest⟩⟩
              refine ⟨rfl, rfl, rfl, .inl ⟨rfl, .refl _, rfl, rfl, ?_⟩⟩
              intro _ _ _ _; exact .inr ⟨0, Nat.zero_le _, by simp [hcalleePos]⟩
  | fail _ => rw [ht] at hstep; cases hstep
  | trap => rw [ht] at hstep; cases hstep

private theorem step_mid_chunk {q : VProgram} {mem1 mem2 : Memory} {ctx1 : Word}
    {xm1 xm2 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk : Block VReg} {ci off : Nat} {c : List (Inst VReg)} {ρ0 : Env}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hci : (bodyChunks blk.body.toList)[ci]? = some c)
    (hcs : c.all isSchedInst = true)
    (hoffLt : off < c.length)
    (hpos2 : fr2.pos = ((bodyChunks blk.body.toList).take ci).flatten.length)
    (hpos1 : fr1.pos = fr2.pos + off)
    (hρ0 : EnvRel ρ0 fr2.env)
    (hrun : execXmmSeq ρ0 xm2 mem2 ctx1 (c.take off) = some (fr1.env, xm1, mem1))
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optProgram q)) { mem := mem2, ctx := ctx1, xmms := xm2, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  have hsplit1 : blk.body.toList = ((bodyChunks blk.body.toList).take ci).flatten ++ c ++ ((bodyChunks blk.body.toList).drop (ci + 1)).flatten := by
    have hsp := list_split_at_chunk (bodyChunks blk.body.toList) ci c hci
    rw [bodyChunks_flatten blk.body.toList] at hsp
    exact hsp
  have hsplit2 : scheduleBody blk.body.toList =
      (((bodyChunks blk.body.toList).take ci).map schedChunk).flatten ++ schedChunk c ++ (((bodyChunks blk.body.toList).drop (ci + 1)).map schedChunk).flatten := by
    have hmapGet : ((bodyChunks blk.body.toList).map schedChunk)[ci]? = some (schedChunk c) := by simp [hci]
    have hsp := list_split_at_chunk ((bodyChunks blk.body.toList).map schedChunk) ci (schedChunk c) hmapGet
    rw [bodyChunks_sched blk.body.toList] at hsp
    simpa [List.map_take, List.map_drop] using hsp
  have hlt : fr1.pos < blk.body.size := by
    have hlen := congrArg List.length hsplit1
    simp only [Array.length_toList, List.length_append] at hlen
    omega
  have hget : blk.body[fr1.pos]'hlt = c[off]'hoffLt := by
    have h1' : blk.body.toList[fr1.pos]? = some (c[off]'hoffLt) := by
      rw [hsplit1, hpos1, hpos2, List.append_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left hoffLt, List.getElem?_eq_getElem hoffLt]
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
    exact Option.some.inj h1'
  have hnc : ∀ g vs rs, blk.body[fr1.pos]'hlt ≠ .call g vs rs := by
    rw [hget]; intro g vs rs hc
    have hmem : Inst.call g vs rs ∈ c := hc ▸ List.getElem_mem hoffLt
    simp only [List.all_eq_true] at hcs
    have := hcs _ hmem; simp [isSchedInst] at this
  have hneOff : ∀ id a r, (c[off]'hoffLt) ≠ .externCall id a r := fun id a r heq => by
    have hmem : Inst.externCall id a r ∈ c := heq ▸ List.getElem_mem hoffLt
    simp only [List.all_eq_true] at hcs; have := hcs _ hmem; simp [isSchedInst] at this
  rw [step_noncall_eq hf hb hlt hnc, hget, execXmm_ext_irrel (ext₂ := ExternSpec.ExternEnv.empty) hneOff] at hstep
  cases hex : (c[off]'hoffLt).execXmm fr1.env xm1 mem1 ctx1 with
  | none => simp [hex] at hstep
  | some res =>
      obtain ⟨ρ1, xm1', m1'⟩ := res
      simp only [hex, Sem.Step.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hrunNext : execXmmSeq ρ0 xm2 mem2 ctx1 (c.take (off + 1)) = some (ρ1, xm1', m1') := by
        rw [List.take_succ_eq_append_getElem hoffLt, execXmmSeq_append hrun]
        simp [execXmmSeq, hex]
      by_cases hdone : off + 1 < c.length
      · refine ⟨_, .refl _, ⟨rfl, ?_, hrest⟩⟩
        refine ⟨hfn, hlab, hdest, .inr ⟨f, blk, ci, c, off + 1, ρ0, hf, hb, hci, hcs,
          by omega, hdone, hpos2, by simp [hpos1]; omega, hρ0, hrunNext⟩⟩
      · have hoffEq : off + 1 = c.length := by omega
        have hrunFull : execXmmSeq ρ0 xm2 mem2 ctx1 c = some (ρ1, xm1', m1') := by
          rw [← List.take_length (l := c), ← hoffEq]; exact hrunNext
        obtain ⟨σ1, hseq2, hrel1⟩ := execXmmSeq_congr hρ0 hrunFull
        obtain ⟨σ2, hseq2', hrel2⟩ := schedChunk_execXmm hseq2
        have hf' := getFunc_optProgram hf
        have hb' := getBlock_optFunc hb
        have hstar := execXmmSeq_star (rest := rest2) (fr := fr2)
          (by rw [hfn]; exact hf') (by rw [hlab]; exact hb')
          (schedChunk c) (((bodyChunks blk.body.toList).take ci).map schedChunk).flatten (((bodyChunks blk.body.toList).drop (ci + 1)).map schedChunk).flatten
          fr2 xm2 xm1' mem2 m1' σ2 rfl rfl
          (by simpa using hsplit2) (schedChunk_noCall hcs)
          (schedChunk_noExt hcs)
          (by rw [hpos2, take_flatten_length]) hseq2'
        have hciLt : ci < (bodyChunks blk.body.toList).length := by
          cases hlt' : decide (ci < (bodyChunks blk.body.toList).length) with
          | true => exact of_decide_eq_true hlt'
          | false => rw [List.getElem?_eq_none (by have := of_decide_eq_false hlt'; omega)] at hci; cases hci
        have hnextPos : (((bodyChunks blk.body.toList).take ci).map schedChunk).flatten.length + (schedChunk c).length =
            (((bodyChunks blk.body.toList).take (ci + 1)).flatten).length := by
          rw [take_flatten_length, schedChunk_length, list_take_succ_eq hci]; simp
        have hpos1Eq : fr1.pos + 1 = (((bodyChunks blk.body.toList).take (ci + 1)).flatten).length := by
          rw [hpos1, hpos2, list_take_succ_eq hci]; simp; omega
        refine ⟨_, hstar, ⟨rfl, ?_, hrest⟩⟩
        refine ⟨hfn, hlab, hdest, .inl ⟨by rw [hnextPos, hpos1Eq], hrel1.trans hrel2, rfl, rfl, ?_⟩⟩
        intro f0 blk0 hf0 hb0
        rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
        exact .inr ⟨ci + 1, by omega, hpos1Eq⟩

private theorem optProgram_lockstep_next (q : VProgram) :
    ∀ {s1 s2 s1' : Xv.State} {tick : Bool},
      StateRel q s1 s2 →
      Xv.step q s1 = .next s1' tick →
      ∃ s2', Sem.Star (Xv.step (optProgram q)) s2 tick.toNat s2' ∧ StateRel q s1' s2' := by
  intro s1 s2 s1' tick hrel hstep
  rcases s1 with ⟨mem1, ctx1, xm1, stk1⟩
  rcases s2 with ⟨mem2, ctx2, xm2, stk2⟩
  rcases hrel with ⟨hctx, hstk⟩
  simp only at hctx; cases hctx
  cases stk1 with
  | nil => unfold Xv.step at hstep; cases hstep
  | cons fr1 rest1 =>
      cases stk2 with
      | nil => exact False.elim hstk
      | cons fr2 rest2 =>
          obtain ⟨htop, hrest⟩ := hstk
          obtain ⟨hfn, hlab, hdest, hcase⟩ := htop
          rcases hcase with ⟨hpos, henv, hmemEq, hxmEq, hboundPos⟩ | ⟨f, blk, ci, c, off, ρ0, hf, hb, hci, hcs, _, hoffLt, hpos2, hpos1, hρ0, hrun⟩
          · cases hmemEq; cases hxmEq
            cases hf : q.funcs[fr1.fn]? with
            | none => unfold Xv.step at hstep; simp [hf] at hstep
            | some f =>
                cases hb : f.blocks[fr1.label]? with
                | none => unfold Xv.step at hstep; simp [hf, hb] at hstep
                | some blk =>
                    by_cases hlt : fr1.pos < blk.body.size
                    · have hciEx : ∃ ci, ci ≤ (bodyChunks blk.body.toList).length ∧
                          fr1.pos = ((bodyChunks blk.body.toList).take ci).flatten.length := by
                        rcases hboundPos f blk hf hb with hge | hci'
                        · omega
                        · exact hci'
                      obtain ⟨ci, hciLe, hciPos⟩ := hciEx
                      have hciLt : ci < (bodyChunks blk.body.toList).length := by
                        rcases Nat.lt_or_ge ci (bodyChunks blk.body.toList).length with h | hge
                        · exact h
                        · exfalso
                          have hEq : ci = (bodyChunks blk.body.toList).length := by omega
                          subst hEq
                          rw [List.take_length, bodyChunks_flatten] at hciPos
                          simp only [Array.length_toList] at hciPos
                          omega
                      let chunks := bodyChunks blk.body.toList
                      let c := chunks[ci]'hciLt
                      have hcGet : chunks[ci]? = some c := List.getElem?_eq_getElem hciLt
                      have hsplit1 : blk.body.toList = (chunks.take ci).flatten ++ c ++ (chunks.drop (ci + 1)).flatten := by
                        have hsp := list_split_at_chunk chunks ci c hcGet
                        rw [show chunks.flatten = blk.body.toList from bodyChunks_flatten blk.body.toList] at hsp
                        exact hsp
                      have hsplit2 : scheduleBody blk.body.toList =
                          ((chunks.take ci).map schedChunk).flatten ++ schedChunk c ++ ((chunks.drop (ci + 1)).map schedChunk).flatten := by
                        have hmapGet : (chunks.map schedChunk)[ci]? = some (schedChunk c) := by simp [hcGet]
                        have hsp := list_split_at_chunk (chunks.map schedChunk) ci (schedChunk c) hmapGet
                        rw [show (chunks.map schedChunk).flatten = scheduleBody blk.body.toList from bodyChunks_sched blk.body.toList] at hsp
                        simpa [List.map_take, List.map_drop] using hsp
                      obtain ⟨hne, hschedOrBar⟩ := bodyChunks_valid blk.body.toList c (List.getElem_mem hciLt)
                      have hcLenPos : 0 < c.length := by
                        cases hc0 : c with
                        | nil => exact absurd hc0 hne
                        | cons _ _ => exact Nat.zero_lt_succ _
                      have hinstEq : blk.body[fr1.pos]'hlt = c[0]'hcLenPos := by
                        have h1' : blk.body.toList[fr1.pos]? = some (c[0]'hcLenPos) := by
                          rw [hsplit1, hciPos, List.append_assoc,
                            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                            List.getElem?_append_left hcLenPos, List.getElem?_eq_getElem hcLenPos]
                        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
                        exact Option.some.inj h1'
                      rcases hschedOrBar with hcAll | ⟨bar, hcEq, hbarFalse⟩
                      · exact step_boundary_body_sched hfn hlab hdest hpos henv hrest hf hb hlt hciLt hciPos hcGet hcLenPos hcAll hinstEq hsplit2 hstep
                      · exact step_boundary_body_bar hfn hlab hdest hpos henv hrest hf hb hlt hciLt hciPos hcGet hcEq hbarFalse hsplit1 hsplit2 hstep
                    · exact step_boundary_term hfn hlab hdest hpos henv hrest hf hb hlt hstep
          · exact step_mid_chunk hfn hlab hdest hrest hf hb hci hcs hoffLt hpos2 hpos1 hρ0 hrun hstep

private theorem step_lt_not_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    {r : Sem.Result (List Word × Memory)}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size)
    (hfin : Sem.Final (Xv.step q { mem, ctx, xmms, stack := fr :: rest }) r)
    (hns : r ≠ .stuck) : False := by
  by_cases hcall : ∃ g args rets, blk.body[fr.pos]'hlt = .call g args rets
  · obtain ⟨g, args, rets, hi⟩ := hcall
    unfold Xv.step at hfin; simp only [hf, hb, hlt, ↓reduceDIte, hi] at hfin
    cases ho : (readAll fr.env args >>= Xv.enter q g) with
    | none => rw [ho] at hfin; cases hfin; exact hns rfl
    | some callee => rw [ho] at hfin; cases hfin
  · have hnc : ∀ g args rets, blk.body[fr.pos]'hlt ≠ .call g args rets := fun g a r heq => hcall ⟨g, a, r, heq⟩
    rw [step_noncall_eq hf hb hlt hnc] at hfin
    cases hex : (blk.body[fr.pos]'hlt).execXmm fr.env xmms mem ctx (ExternSpec.defaultEnv q.externs) with
    | none => rw [hex] at hfin; cases hfin; exact hns rfl
    | some res => rw [hex] at hfin; cases hfin

private theorem optProgram_lockstep_final (q : VProgram) :
    ∀ {s1 s2 : Xv.State} {r : Sem.Result (List Word × Memory)},
      StateRel q s1 s2 →
      Sem.Final (Xv.step q s1) r →
      r ≠ .stuck →
      ∃ s2', Sem.Star (Xv.step (optProgram q)) s2 0 s2' ∧ Sem.Final (Xv.step (optProgram q) s2') r := by
  intro s1 s2 r hrel hfin hns
  rcases s1 with ⟨mem1, ctx1, xm1, stk1⟩
  rcases s2 with ⟨mem2, ctx2, xm2, stk2⟩
  rcases hrel with ⟨hctx, hstk⟩
  simp only at hctx; cases hctx
  have hnotStuck : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := stk1 } ≠ .stuck := by
    intro hst; rw [hst] at hfin; cases hfin; exact hns rfl
  have hnotNext : ∀ s' b, Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := stk1 } ≠ .next s' b := by
    intro s' b hn; rw [hn] at hfin; cases hfin
  cases stk1 with
  | nil => exact absurd rfl hnotStuck
  | cons fr1 rest1 =>
      cases stk2 with
      | nil => exact False.elim hstk
      | cons fr2 rest2 =>
          obtain ⟨htop, hrest⟩ := hstk
          obtain ⟨hfn, hlab, hdest, hcase⟩ := htop
          rcases hcase with ⟨hpos, henv, hmemEq, hxmEq, _⟩ | ⟨f, blk, ci, c, off, ρ0, hf, hb, hci, _, _, hoffLt, hpos2, hpos1, _, _⟩
          · cases hmemEq; cases hxmEq
            cases hf : q.funcs[fr1.fn]? with
            | none => exact absurd (by unfold Xv.step; simp [hf]) hnotStuck
            | some f =>
                cases hb : f.blocks[fr1.label]? with
                | none => exact absurd (by unfold Xv.step; simp [hf, hb]) hnotStuck
                | some blk =>
                    by_cases hlt : fr1.pos < blk.body.size
                    · exact False.elim (step_lt_not_final hf hb hlt hfin hns)
                    · have hf' := getFunc_optProgram hf
                      have hb' := getBlock_optFunc hb
                      have hlenEq : (scheduleBody blk.body.toList).length = blk.body.size := by
                        simpa using scheduleBody_length blk.body.toList
                      have hlt2 : ¬ fr2.pos < (scheduleBody blk.body.toList).toArray.size := by
                        simp [hpos, hlenEq, hlt]
                      have hstepEq : Xv.step (optProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
                          Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } := by
                        unfold Xv.step
                        simp only [hfn, hlab, hf, hb, hf', hb', hlt, hlt2, ↓reduceDIte]
                        cases ht : blk.term with
                        | jmp e =>
                            exfalso
                            have hst : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } =
                                Xv.takeEdge f { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } fr1 rest1 fr1.env e := by
                              unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, ht]
                            unfold Xv.takeEdge at hst
                            cases hrv : readAll fr1.env e.args with
                            | none => simp [hrv] at hst; exact hnotStuck hst
                            | some vals =>
                                simp only [hrv] at hst
                                cases hbt : f.blocks[e.target]? with
                                | none => simp [hbt] at hst; exact hnotStuck hst
                                | some tgt =>
                                    simp only [hbt] at hst
                                    cases hbp : Lir.bindParams fr1.env tgt.params vals with
                                    | none => simp [hbp] at hst; exact hnotStuck hst
                                    | some env' => simp only [hbp] at hst; exact hnotNext _ _ hst
                        | jcc p pargs defs c t fl =>
                            exfalso
                            have hst : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } =
                                match execJcc p pargs defs c fr1.env mem1 ctx1 with
                                | some (ρ, mem, taken) => Xv.takeEdge f { mem, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } fr1 rest1 ρ (if taken then t else fl)
                                | none => .stuck := by
                              unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, ht]; rfl
                            cases hj : execJcc p pargs defs c fr1.env mem1 ctx1 with
                            | none => simp [hj] at hst; exact hnotStuck hst
                            | some res =>
                                obtain ⟨ρ', m', taken⟩ := res
                                simp only [hj] at hst
                                unfold Xv.takeEdge at hst
                                cases hrv : readAll ρ' (if taken then t else fl).args with
                                | none => simp [hrv] at hst; exact hnotStuck hst
                                | some vals =>
                                    simp only [hrv] at hst
                                    cases hbt : f.blocks[(if taken then t else fl).target]? with
                                    | none => simp [hbt] at hst; exact hnotStuck hst
                                    | some tgt =>
                                        simp only [hbt] at hst
                                        cases hbp : Lir.bindParams ρ' tgt.params vals with
                                        | none => simp [hbp] at hst; exact hnotStuck hst
                                        | some env' => simp only [hbp] at hst; exact hnotNext _ _ hst
                        | ret vs =>
                            cases hrv : readAll fr1.env vs with
                            | none =>
                                exfalso; exact hnotStuck (by unfold Xv.step; simp [hf, hb, hlt, ht, hrv])
                            | some vals =>
                                have hrv2 : readAll fr2.env vs = some vals := by rw [← readAll_congr henv]; exact hrv
                                simp only [hrv, hrv2]
                                cases rest1 with
                                | nil => cases hrest; rfl
                                | cons c1 r1 =>
                                    exfalso
                                    have hst : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: c1 :: r1 } =
                                        match Lir.bindParams c1.env c1.dsts vals with
                                        | some ρ => .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty, stack := { c1 with env := ρ, dsts := [] } :: r1 } false
                                        | none => .stuck := by
                                      unfold Xv.step; simp [hf, hb, hlt, ht, hrv]; rfl
                                    cases hbp : Lir.bindParams c1.env c1.dsts vals with
                                    | none => simp [hbp] at hst; exact hnotStuck hst
                                    | some ρ' => simp only [hbp] at hst; exact hnotNext _ _ hst
                        | tail g args =>
                            exfalso
                            have hst : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } =
                                match readAll fr1.env args >>= Xv.enter q g with
                                | some fr => .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty, stack := fr :: rest1 } true
                                | none => .stuck := by
                              unfold Xv.step; simp [hf, hb, hlt, ht]; rfl
                            cases ho : (readAll fr1.env args >>= Xv.enter q g) with
                            | none => simp [ho] at hst; exact hnotStuck hst
                            | some callee => simp only [ho] at hst; exact hnotNext _ _ hst
                        | fail _ => rfl
                        | trap => rfl
                      exact ⟨_, .refl _, hstepEq.symm ▸ hfin⟩
          · have hsplit1 : blk.body.toList = ((bodyChunks blk.body.toList).take ci).flatten ++ c ++ ((bodyChunks blk.body.toList).drop (ci + 1)).flatten := by
              have hsp := list_split_at_chunk (bodyChunks blk.body.toList) ci c hci
              rw [bodyChunks_flatten blk.body.toList] at hsp
              exact hsp
            have hlt : fr1.pos < blk.body.size := by
              have hlen := congrArg List.length hsplit1
              simp only [Array.length_toList, List.length_append] at hlen
              omega
            exact False.elim (step_lt_not_final hf hb hlt hfin hns)

private theorem optProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := optProgram_lockstep_next q
  final := optProgram_lockstep_final q

/-! ## 7. Public capstone theorems -/

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := ⟨rfl, rfl, rfl⟩

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hpos⟩ := enter_optProgram he
      have hi' : Xv.State.initial (optProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, ⟨rfl, rfl, rfl, .inl ⟨rfl, .refl _, rfl, rfl, fun _ _ _ _ => .inr ⟨0, Nat.zero_le _, by simp [hpos]⟩⟩⟩, .nil⟩
      exact (optProgram_lockstep q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hpos⟩ := enter_optProgram he
      have hi' : Xv.State.initial (optProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, ⟨rfl, rfl, rfl, .inl ⟨rfl, .refl _, rfl, rfl, fun _ _ _ _ => .inr ⟨0, Nat.zero_le _, by simp [hpos]⟩⟩⟩, .nil⟩
      exact (optProgram_lockstep q).sim hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi')

end IxCC.Xv.Select.Proof.Schedule
