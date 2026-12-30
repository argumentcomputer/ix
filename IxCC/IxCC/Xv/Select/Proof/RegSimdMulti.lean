import IxCC.Xv.Select.Proof.RegSimdMultiVal
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Soundness of `Xv.Select.RegSimdMulti`

Proves `optFunc_spec`, `optProgram_eval_eq`, and `optProgram_sim` (`Sem.Sim Eq id`)
for multi-base, indexed, and guarded 128-bit SSE2 SLP vectorization (`RegSimdMulti`).
-/

namespace IxCC.Xv.Select.Proof.RegSimdMulti

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.Proof.RegSimd
open IxCC.Xv.Select.RegSimd hiding hasCandidate optFunc optProgram
open IxCC.Xv.Select.RegSimdMulti

/-! ## 1. Generalized `execBound` / `Inst.exec` / `execJcc` congruence & slow-path `execSeq` -/

private theorem readBack_agree {core : X86.Core} :
    ∀ {reads : List (VReg × X86.GPR)} {ρ₁ ρ₂ : Env} {u : VReg},
      (u ∈ reads.map Prod.fst ∨ ρ₁[u]? = ρ₂[u]?) →
      (readBack core ρ₁ reads)[u]? = (readBack core ρ₂ reads)[u]?
  | [], _, _, _, h => by simp at h; exact h
  | (x, r) :: rest, ρ₁, ρ₂, u, h => by
      change (readBack core (ρ₁.insert x (core.readReg r)) rest)[u]? =
        (readBack core (ρ₂.insert x (core.readReg r)) rest)[u]?
      apply readBack_agree
      by_cases hmem : u ∈ rest.map Prod.fst
      · exact .inl hmem
      · right
        by_cases hxu : x = u
        · subst hxu; simp
        · rw [env_insert_ne hxu, env_insert_ne hxu]
          rcases h with hm | heq
          · simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact absurd rfl hxu
            · exact absurd hm' hmem
          · exact heq

private theorem readBack_congr {D : List VReg} (core : X86.Core) {ρ σ : Env}
    (heq : EnvEq D ρ σ) (reads : List (VReg × X86.GPR)) :
    EnvEq D (readBack core ρ reads) (readBack core σ reads) := by
  induction reads generalizing ρ σ with
  | nil => exact heq
  | cons r rs ih => exact ih (heq.insert r.1 (core.readReg r.2))

private theorem execBound_congr_uses {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {fl : X86.ByteEval.Flags} {parts : List (X86.Op × List (Bound VReg))}
    (heq : EnvEq D ρ σ)
    (huses : ∀ p ∈ parts, ∀ b ∈ p.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?)
    (hx : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧
      EnvEq D ρ' σ' ∧
      (∀ (u : VReg), ρ[u]? = σ[u]? → ρ'[u]? = σ'[u]?) ∧
      (∀ (d : VReg), (∃ p ∈ parts, ∃ b ∈ p.2, d ∈ b.defs) → ρ'[d]? = σ'[d]?) := by
  unfold execBound at hx ⊢
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hx
  have htake : ∀ {q0 : Placer} {r : X86.GPR} {q1 : Placer},
      q0.take = some (r, q1) → q1.loads = q0.loads ∧ q1.reads = q0.reads := by
    intro q0 r q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; exact ⟨rfl, rfl⟩
  have huse : ∀ {q0 : Placer} {x : VReg} {r : X86.GPR} {q1 : Placer},
      q0.use x = some (r, q1) → q1.loads = (r, x) :: q0.loads ∧ q1.reads = q0.reads := by
    intro q0 x r q1 hu
    simp only [Placer.use, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨r', q'⟩, ht, rfl, rfl⟩ := hu
    exact ⟨by simp [(htake (q1 := q') ht).1], (htake (q1 := q') ht).2⟩
  have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer},
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ u ∈ am.regs, ρ[u]? = σ[u]?) →
      q0.amode am = some (m, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧ q1.reads = q0.reads := by
    intro q0 am m q1 hq ha h
    rcases am with ⟨base, index, disp⟩
    cases base with
    | none =>
        cases index with
        | none =>
            simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact ⟨hq, rfl⟩
        | some iv =>
            rcases iv with ⟨ix, sc⟩
            simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, hr⟩
            rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact ha ix (by simp [Amode.regs])
            · exact hq p hp
    | some bv =>
        cases bv with
        | ctx =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h; exact ⟨hq, rfl⟩
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha ix (by simp [Amode.regs])
                · exact hq p hp
        | r br =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu1, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu1
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha br (by simp [Amode.regs])
                · exact hq p hp
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu1, ⟨_, _⟩, hu2, _, _, _, rfl⟩ := h
                obtain ⟨hl1, hr1⟩ := huse hu1
                obtain ⟨hl2, hr2⟩ := huse hu2
                refine ⟨fun p hp => ?_, hr2.trans hr1⟩
                rw [hl2] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha ix (by simp [Amode.regs])
                · rw [hl1] at hp; rcases List.mem_cons.1 hp with rfl | hp
                  · exact ha br (by simp [Amode.regs])
                  · exact hq p hp
  have hbnd : ∀ {q0 : Placer} {b : Bound VReg} {a : Option X86.Arg} {q1 : Placer},
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      q0.bound b = some (a, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d ∈ b.defs, d ∈ q1.reads.map Prod.fst) := by
    intro q0 b a q1 hq hbu h
    cases b with
    | input _ x =>
        cases x with
        | r v =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
            rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact hbu v (by simp [Bound.uses, XArg.regs])
            · exact hq p hp
        | m am =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := ham hq (fun u hu => hbu u (by simpa [Bound.uses, XArg.regs] using hu)) ha
            exact ⟨hl, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
        | i _ =>
            simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
            exact ⟨hq, fun _ => id, fun _ hd => by simp [Bound.defs] at hd⟩
    | output _ y =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, ht, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := htake ht
        refine ⟨fun p hp => hq p (hl ▸ hp), fun d hd => List.mem_cons_of_mem _ (hr ▸ hd), fun d hd => ?_⟩
        simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | tied _ x y =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := huse hu
        refine ⟨fun p hp => ?_, fun d hd => List.mem_cons_of_mem _ (hr ▸ hd), fun d hd => ?_⟩
        · rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
          · exact hbu x (by simp [Bound.uses])
          · exact hq p hp
        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | memory _ am =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := ham hq (fun u hu => hbu u (by simpa [Bound.uses] using hu)) ha
        exact ⟨hl, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
    | fixedUse _ x =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨fun p hp => ?_, fun _ => id, fun _ hd => by simp [Bound.defs] at hd⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hbu x (by simp [Bound.uses])
        · exact hq p hp
    | fixedDef _ y =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨hq, fun d hd => List.mem_cons_of_mem _ hd, fun d hd => ?_⟩
        simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | fixedTied _ x y =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨fun p hp => ?_, fun d hd => List.mem_cons_of_mem _ hd, fun d hd => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact hbu x (by simp [Bound.uses])
          · exact hq p hp
        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
  have hbnds : ∀ (bs : List (Bound VReg)) (q0 q1 : Placer) (as1 : List X86.Arg),
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ b ∈ bs, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      q0.bounds bs = some (as1, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d, (∃ b ∈ bs, d ∈ b.defs) → d ∈ q1.reads.map Prod.fst) := by
    intro bs; induction bs with
    | nil =>
        intro q0 q1 _ hq _ h; simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; exact ⟨hq, fun _ => id, fun _ ⟨_, hb, _⟩ => by cases hb⟩
    | cons b bs ih =>
        intro q0 q1 _ hq hbu h
        simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, qm⟩, hpb, ⟨_, q2⟩, hpbs, _, rfl⟩ := h
        obtain ⟨hl1, hr1, hd1⟩ := hbnd hq (hbu b List.mem_cons_self) hpb
        obtain ⟨hl2, hr2, hd2⟩ := ih qm q2 _ hl1 (fun b' hb' => hbu b' (List.mem_cons_of_mem _ hb')) hpbs
        refine ⟨hl2, fun d h => hr2 d (hr1 d h), fun d ⟨b', hb', hdef⟩ => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hr2 d (hd1 d hdef)
        · exact hd2 d ⟨b', hb', hdef⟩
  have hpart : ∀ (ps : List (X86.Op × List (Bound VReg))) (ms ms' : List (X86.Op × List X86.Arg)) (q0 q1 : Placer),
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ p ∈ ps, ∀ b ∈ p.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      ps.foldlM placePart (ms, q0) = some (ms', q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d, (∃ p ∈ ps, ∃ b ∈ p.2, d ∈ b.defs) → d ∈ q1.reads.map Prod.fst) := by
    intro ps; induction ps with
    | nil =>
        intro _ _ q0 q1 hq _ hf
        simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨_, rfl⟩ := hf; exact ⟨hq, fun _ => id, fun _ ⟨_, hp, _⟩ => by cases hp⟩
    | cons pt pts ih =>
        intro ms ms' q0 q1 hq hu hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨⟨ms1, qm⟩, hp1, hfr⟩ := hf
        simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
        obtain ⟨⟨as1, qm'⟩, hbf, _, rfl⟩ := hp1
        obtain ⟨hl1, hr1, hd1⟩ := hbnds pt.2 q0 qm' as1 hq (hu pt List.mem_cons_self) hbf
        obtain ⟨hl2, hr2, hd2⟩ := ih _ ms' qm' q1 hl1 (fun p hp => hu p (List.mem_cons_of_mem _ hp)) hfr
        refine ⟨hl2, fun d h => hr2 d (hr1 d h), fun d ⟨p, hp, b, hb, hdef⟩ => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hr2 d (hd1 d ⟨b, hb, hdef⟩)
        · exact hd2 d ⟨p, hp, b, hb, hdef⟩
  obtain ⟨hloads, _, hreads⟩ := hpart parts [] margs _ pl (fun _ h => by cases h) huses hfold
  have hvalsEq : pl.loads.mapM (loadValue σ) = some vals := by
    rw [← hvals]
    have hcongr : ∀ ls : List (X86.GPR × VReg), (∀ p ∈ ls, ρ[p.2]? = σ[p.2]?) →
        ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons p ps ih =>
          intro hp
          simp only [List.mapM_cons, loadValue, (hp p List.mem_cons_self).symm,
            ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    exact hcongr pl.loads hloads
  refine ⟨readBack core σ pl.reads.reverse,
    ⟨(margs, pl), hfold, vals, hvalsEq, u, hguard, (core, fl'), hrun, rfl, rfl, rfl⟩,
    readBack_congr core heq pl.reads.reverse,
    fun v hv => readBack_agree (.inr hv),
    fun d hd => readBack_agree (.inl (by simpa [List.map_reverse, List.mem_reverse] using hreads d hd))⟩

private theorem bindRow_uses_sub' {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ b ∈ bs, ∀ u ∈ b.uses, u ∈ args.flatMap XArg.regs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      (∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs) ∧
      (∀ u ∈ as'.flatMap XArg.regs, u ∈ as.flatMap XArg.regs) := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, _, rfl⟩ := h
        exact ⟨(fun _ hb' => by cases hb'), fun _ hu => hu⟩
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact List.mem_append_left _ hu
              · exact List.mem_append_right _ (h1 b hb' u hu)
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, h2⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.uses] at hu
                  · exact h1 b hb' u hu
          | cons a as1 =>
              cases a with
              | m am =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                    refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                    rcases List.mem_cons.1 hb' with rfl | hb'
                    · exact List.mem_append_left _ (by simpa [Bound.uses, XArg.regs] using hu)
                    · exact List.mem_append_right _ (h1 b hb' u hu)
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                        refine ⟨fun b hb' u hu => ?_, h2⟩
                        rcases List.mem_cons.1 hb' with rfl | hb'
                        · simp [Bound.uses] at hu
                        · exact h1 b hb' u hu
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, h2⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp [Bound.uses] at hu
                      · exact h1 b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.uses, List.mem_singleton] at hu; subst hu
                        exact List.mem_append_left _ (by simp [XArg.regs])
                      · exact List.mem_append_right _ (h1 b hb' u hu)
              | m am =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · exact List.mem_append_left _ (by simpa [Bound.uses, XArg.regs] using hu)
                  · exact List.mem_append_right _ (h1 b hb' u hu)
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact List.mem_append_left _ hu
              · exact List.mem_append_right _ (h1 b hb' u hu)
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        subst h; intro _ hb'; cases hb'
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons _ ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
              · simp [Bound.uses] at hu
              · exact ih _ _ _ h1 b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp only [Bound.uses, List.mem_singleton] at hu; subst hu; simp [XArg.regs]
                  · exact List.mem_append_right _ (ih _ _ _ h1 b hb' u hu)
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  cases ds with
                  | nil => cases h
                  | cons _ ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.uses, List.mem_singleton] at hu; subst hu; simp [XArg.regs]
                      · exact List.mem_append_right _ (ih _ _ _ h1 b hb' u hu)
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := hslots _ _ _ _ _ _ hs
  have h3 := himp _ _ _ _ hi
  intro b hb' u hu
  rcases List.mem_append.1 hb' with hb1 | hb2
  · exact h1 b hb1 u hu
  · exact h2 u (h3 b hb2 u hu)

private theorem bindRow_defs_mem {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ d ∈ defs, ∃ b ∈ bs, d ∈ b.defs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      ∀ d ∈ ds, (∃ b ∈ out, d ∈ b.defs) ∨ d ∈ ds' := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, rfl, _⟩ := h
        exact fun _ hd => .inr hd
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
              · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              · exact .inr hd'
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d0 ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                  · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                  · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                    · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                    · exact .inr hd'
          | cons a as1 =>
              cases a with
              | m _ =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                    · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                    · exact .inr hd'
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d0 ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                        · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                        · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                          · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                          · exact .inr hd'
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                        · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                        · exact .inr hd'
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                        · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                        · exact .inr hd'
              | m _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                  · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                  · exact .inr hd'
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
              · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              · exact .inr hd'
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ d ∈ ds, ∃ b ∈ out, d ∈ b.defs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        intro _ hd; cases hd
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons d0 ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro d hd; rcases List.mem_cons.1 hd with rfl | hd
              · exact ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
              · obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd; exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro d hd; obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd
                  exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd; exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  intro d hd
  rcases hslots _ _ _ _ _ _ hs d hd with ⟨b, hb1, hbd⟩ | hd'
  · exact ⟨b, List.mem_append_left _ hb1, hbd⟩
  · obtain ⟨b, hb2, hbd⟩ := himp _ _ _ _ hi d hd'
    exact ⟨b, List.mem_append_right _ hb2, hbd⟩

private theorem evalAmode_congr' {ρ σ : Env} {ctx : Word} {am : Amode VReg}
    (h : ∀ u ∈ am.regs, ρ[u]? = σ[u]?) :
    evalAmode ρ ctx am = evalAmode σ ctx am := by
  rw [evalAmode_eq_evalPrefix, evalAmode_eq_evalPrefix]
  congr 1
  apply evalPrefix_congr
  intro r hr
  apply h r
  simp only [Amode.regs, AddrPrefix.uses, List.mem_append] at hr ⊢
  rcases hr with hr | hr
  · left; cases hbase : am.base <;> simp [hbase] at hr ⊢
    rename_i b; cases b <;> simp at hr ⊢; exact hr
  · right; cases hidx : am.index <;> simp [hidx] at hr ⊢; exact hr

private theorem inst_exec_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} (heq : EnvEq D ρ σ) (hav : ∀ u ∈ i.uses, u ∉ D)
    {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    ∃ σ', i.exec σ mem ctx ext = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  have huEq : ∀ u ∈ i.uses, ρ[u]? = σ[u]? := fun u hu => heq u (hav u hu)
  cases i with
  | op o defs args =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun p hp b hb' u hu => by
          simp at hp; subst hp
          exact huEq u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub' hb b hb' u hu)) hex
      exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨pb, hpb, cb, hcb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun q hq b hb' u hu => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact huEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inl (bindRow_uses_sub' hpb b hb' u hu))
          · simp at hq; subst hq
            exact huEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inr (bindRow_uses_sub' hcb b hb' u hu))) hex
      exact ⟨σ', ⟨pb, hpb, cb, hcb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | chain parts =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bss, hbp, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      have hbpSub : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg))) (bs : List (X86.Op × List (Bound VReg))),
          bindParts ps = some bs →
          ∀ q ∈ bs, ∀ b ∈ q.2, ∀ u ∈ b.uses, u ∈ ps.flatMap fun p => xargsRegs p.2.2 := by
        intro ps; induction ps with
        | nil => intro bs h; simp [bindParts] at h; subst h; intro _ hq; cases hq
        | cons pt pts ih =>
            intro bs h
            simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure, Option.some.injEq] at h
            obtain ⟨⟨_, b0⟩, ⟨b0', hb0, hpair⟩, bs', hbs', rfl⟩ := h; cases hpair
            intro q hq b hb' u hu
            rcases List.mem_cons.1 hq with rfl | hq
            · exact List.mem_append_left _ (by simpa [xargsRegs] using bindRow_uses_sub' hb0 b hb' u hu)
            · exact List.mem_append_right _ (ih bs' hbs' q hq b hb' u hu)
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun q hq b hb' u hu => huEq u (by simpa [Inst.uses] using hbpSub parts bss hbp q hq b hb' u hu)) hex
      exact ⟨σ', ⟨bss, hbp, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | move dst src =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hx
      exact ⟨σ.insert dst v, ⟨v, (huEq src (by simp [Inst.uses])).symm.trans hv, rfl, rfl⟩, heq.insert dst v⟩
  | zero x =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨core, fl⟩, hr, rfl, rfl⟩ := hx
      exact ⟨σ.insert x (core.readReg .rax), ⟨(core, fl), hr, rfl, rfl⟩, heq.insert x (core.readReg .rax)⟩
  | vec16 vop dst src1 src2 =>
      have hd : evalAmode σ ctx dst = evalAmode ρ ctx dst :=
        (evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, hu])).symm
      have hs1 : src1.mapM (evalAmode σ ctx) = src1.mapM (evalAmode ρ ctx) := by
        cases h1 : src1 with
        | none => rfl
        | some a =>
            show (evalAmode σ ctx a).map some = (evalAmode ρ ctx a).map some
            rw [(evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, h1, hu])).symm]
      have hs2 : src2.mapM (evalAmode σ ctx) = src2.mapM (evalAmode ρ ctx) := by
        cases h2 : src2 with
        | none => rfl
        | some a =>
            show (evalAmode σ ctx a).map some = (evalAmode ρ ctx a).map some
            rw [(evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, h2, hu])).symm]
      simp only [Inst.exec, hd, hs1, hs2, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨d, hd', s1, hs1', s2, hs2', m', hm', rfl, rfl⟩ := hx
      exact ⟨σ, ⟨d, hd', s1, hs1', s2, hs2', m', hm', rfl, rfl⟩, heq⟩
  | vec _ => simp [Inst.exec] at hx
  | call _ _ _ => simp [Inst.exec] at hx
  | externCall k args rets =>
      have hread : ∀ (xs : List VReg), (∀ u ∈ xs, u ∉ D) → xs.mapM (fun x => σ[x]?) = xs.mapM (fun x => ρ[x]?) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hxs
            have hx0 : σ[x]? = ρ[x]? := (heq x (hxs x List.mem_cons_self)).symm
            have htl := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
            simp only [List.mapM_cons, hx0, bind] at htl ⊢
            cases ρ[x]? <;> simp [htl]
      have hbpCon : ∀ ps vs (r1 r2 r1' : Env), EnvEq D r1 r2 → Lir.bindParams r1 ps vs = some r1' →
          ∃ r2', Lir.bindParams r2 ps vs = some r2' ∧ EnvEq D r1' r2' := by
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
      have hrEq := hread args (fun u hu => hav u (by simpa [Inst.uses] using hu))
      simp only [Inst.exec, hrEq, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨op, hop, u, hguard, argVals, hargs, ⟨retVals, m'⟩, hk, ρ1, hbp, rfl, rfl⟩ := hx
      obtain ⟨σ1, hbp2, heq'⟩ := hbpCon rets retVals ρ σ ρ1 heq hbp
      exact ⟨σ1, ⟨op, hop, u, hguard, argVals, hargs, (retVals, m'), hk, σ1, hbp2, rfl, rfl⟩, heq'⟩

private theorem execJcc_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {c : X86.Condition} {taken : Bool}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ (Term.jcc p pargs defs c ⟨0, []⟩ ⟨0, []⟩).uses, u ∉ D)
    (hx : execJcc p pargs defs c ρ mem ctx = some (ρ', mem', taken)) :
    ∃ σ', execJcc p pargs defs c σ mem ctx = some (σ', mem', taken) ∧ EnvEq D ρ' σ' := by
  unfold execJcc at hx ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, t, ht, rfl, rfl, rfl⟩ := hx
  obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
    (fun q hq b hb' u hu => by
      simp at hq; subst hq
      exact heq u (hav u (by simpa [Term.uses, xargsRegs] using bindRow_uses_sub' hb b hb' u hu))) hex
  exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', t, ht, rfl, rfl, rfl⟩, heq'⟩

private theorem symStepScalarMulti_uses_defs {L : MultiLayout} {st st' : SymScalarMulti} {i : Inst VReg}
    (h : symStepScalarMulti L st i = some st') :
    (∀ u ∈ i.uses, (st.regs.get? u).isSome ∨ u ∈ L.dst.uses ∨ (L.srcCount ≠ 0 ∧ u ∈ L.src.uses)) ∧
    (∀ u, (st'.regs.get? u).isSome → (st.regs.get? u).isSome ∨ u ∈ i.defs) := by
  have hregsIn : ∀ (am : Amode VReg) (p : AddrPrefix), am.base = p.base → am.index = p.index →
      ∀ u ∈ am.regs, u ∈ p.uses := by
    intro am p hb hi u hu
    simp only [Amode.regs, AddrPrefix.uses, hb, hi, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · left; cases hpb : p.base <;> simp [hpb] at hu ⊢
      rename_i b; cases b <;> simp at hu ⊢; exact hu
    · right; cases hpi : p.index <;> simp [hpi] at hu ⊢; exact hu
  have hsrU : ∀ am nid st1, symReadMem32 L st am = some (nid, st1) →
      st1.regs = st.regs ∧ ∀ u ∈ am.regs, u ∈ L.dst.uses ∨ (L.srcCount ≠ 0 ∧ u ∈ L.src.uses) := by
    intro am nid st1 hsr
    unfold symReadMem32 at hsr
    cases hdl : L.lookupDstLane am with
    | some _ =>
        simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
        obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        obtain ⟨hb, hi, _, _⟩ := lookupDstLane_spec hdl
        exact ⟨rfl, fun u hu => .inl (hregsIn am L.dst hb hi u hu)⟩
    | none =>
        simp only [hdl] at hsr
        cases hsl : L.lookupSrcWord am with
        | none => simp [hsl] at hsr
        | some _ =>
            simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
            obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
            obtain ⟨hnz, hb, hi, _, _⟩ := lookupSrcWord_spec hsl
            exact ⟨rfl, fun u hu => .inr ⟨hnz, hregsIn am L.src hb hi u hu⟩⟩
  have hregsSet : ∀ (dst : VReg) (nid : Nat) (u : VReg),
      ((st.regs.set dst nid).get? u).isSome → (st.regs.get? u).isSome ∨ u = dst := by
    intro dst nid u hu; rw [symRegs_get_set] at hu
    by_cases hdu : dst = u
    · exact .inr hdu.symm
    · simp only [hdu, ↓reduceIte] at hu; exact .inl hu
  cases i with
  | zero dst =>
      simp only [symStepScalarMulti, Option.some.injEq] at h; subst h
      exact ⟨fun _ hu => by simp [Inst.uses] at hu, fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
  | move dst src =>
      simp only [symStepScalarMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨nid, hget, rfl⟩ := h
      exact ⟨fun u hu => by simp [Inst.uses] at hu; subst hu; exact .inl (by simp [hget]),
             fun u hu => by simpa [Inst.defs] using hregsSet dst nid u hu⟩
  | op o defs args =>
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest =>
              cases rest with
              | cons a2 rest2 =>
                  cases rest2 with
                  | nil =>
                      cases a1 with
                      | m am =>
                          cases a2 with
                          | r src =>
                              simp only [symStepScalarMulti] at h; split at h
                              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                obtain ⟨_, hdl, nid, hget, rfl⟩ := h
                                obtain ⟨hb, hi, _, _⟩ := lookupDstLane_spec hdl
                                refine ⟨fun u hu => ?_, fun _ hu => .inl hu⟩
                                simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                  List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
                                rcases hu with hu | rfl
                                · exact .inr (.inl (hregsIn am L.dst hb hi u hu))
                                · exact .inl (by simp [hget])
                              · cases h
                          | i _ =>
                              simp only [symStepScalarMulti] at h; split at h
                              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                obtain ⟨_, hdl, hEq⟩ := h; subst hEq
                                obtain ⟨hb, hi, _, _⟩ := lookupDstLane_spec hdl
                                refine ⟨fun u hu => ?_, fun _ hu => .inl hu⟩
                                simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                  List.append_nil, XArg.regs] at hu
                                exact .inr (.inl (hregsIn am L.dst hb hi u hu))
                              · cases h
                          | m _ => simp [symStepScalarMulti] at h
                      | _ => simp [symStepScalarMulti] at h
                  | cons _ _ => simp [symStepScalarMulti] at h
              | nil => simp [symStepScalarMulti] at h
          | nil => simp [symStepScalarMulti] at h
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalarMulti] at h
          | nil =>
              cases args with
              | nil => simp [symStepScalarMulti] at h
              | cons a1 rest =>
                  cases rest with
                  | nil =>
                      cases a1 with
                      | r src =>
                          simp only [symStepScalarMulti] at h; split at h
                          · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                            obtain ⟨nid, hget, rfl⟩ := h
                            exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hget]),
                                   fun u hu => by simpa [Inst.defs] using hregsSet dst nid u hu⟩
                          · cases h
                      | i _ =>
                          simp only [symStepScalarMulti] at h; split at h
                          · simp only [Option.some.injEq] at h; subst h
                            exact ⟨fun _ hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu,
                                   fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
                          · cases h
                      | m am =>
                          simp only [symStepScalarMulti] at h; split at h
                          · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                            obtain ⟨⟨nid, st1⟩, hsr, rfl⟩ := h
                            obtain ⟨hr1, hsu⟩ := hsrU am nid st1 hsr
                            refine ⟨fun u hu => ?_, fun u hu => by rw [hr1] at hu; simpa [Inst.defs] using hregsSet dst nid u hu⟩
                            simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, XArg.regs] at hu
                            exact .inr (hsu u hu)
                          · cases h
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalarMulti] at h
                      | nil =>
                          cases a1 with
                          | r a =>
                              cases a2 with
                              | r b =>
                                  simp only [symStepScalarMulti] at h; split at h
                                  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                    obtain ⟨_, _, _, hia, _, hib, hEq⟩ := h; subst hEq
                                    refine ⟨fun u hu => ?_, fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
                                    simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                      List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
                                    rcases hu with rfl | rfl
                                    · exact .inl (by simp [hia])
                                    · exact .inl (by simp [hib])
                                  · cases h
                              | m am =>
                                  simp only [symStepScalarMulti] at h; split at h
                                  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                    obtain ⟨_, _, _, hia, ⟨ib, st1⟩, hsr, hEq⟩ := h; subst hEq
                                    obtain ⟨hr1, hsu⟩ := hsrU am ib st1 hsr
                                    refine ⟨fun u hu => ?_, fun u hu => by rw [hr1] at hu; simpa [Inst.defs] using hregsSet dst _ u hu⟩
                                    simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                      List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
                                    rcases hu with rfl | hu
                                    · exact .inl (by simp [hia])
                                    · exact .inr (hsu u hu)
                                  · cases h
                              | i _ =>
                                  simp only [symStepScalarMulti] at h; split at h
                                  · split at h
                                    · cases hbop : U32BinOp.ofMnemonic? o.mn with
                                      | some _ =>
                                          simp only [hbop, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                          obtain ⟨_, hia, hEq⟩ := h; subst hEq
                                          exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hia]),
                                                 fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
                                      | none =>
                                          simp only [hbop] at h; split at h
                                          · split at h <;> try cases h
                                            all_goals
                                              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                              obtain ⟨_, hia, hEq⟩ := h; subst hEq
                                              exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hia]),
                                                     fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
                                          · cases h
                                    · cases h
                                  · cases h
                          | _ => simp [symStepScalarMulti] at h
  | _ => simp [symStepScalarMulti] at h

/-- Slow-path congruence: when `validateMultiSlice` succeeded and `slice` succeeded on
`(ρ₀, mem₀)`, executing `slice` on `(σ₀, mem₀)` with `EnvEq D ρ₀ σ₀` (and `D` avoiding
`L.dst.uses` and `L.src.uses`) produces exact same `mem'` and `EnvEq D ρ' σ'`. -/
private theorem execSeq_slow_congr {L : MultiLayout} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead D : List VReg} {needsGuard : Bool}
    (hval : validateMultiSlice L slice vec dead = some needsGuard)
    (hdstAv : ∀ r ∈ L.dst.uses, r ∉ D)
    (hsrcAv : L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word}
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ σ', execSeq σ₀ mem₀ ctx slice = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  have hsym : ∃ sc, symExecScalarMulti L slice = some sc := by
    unfold validateMultiSlice at hval
    simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
    exact ⟨sc, hsc⟩
  obtain ⟨sc, hsym⟩ := hsym
  have hstep : ∀ (i : Inst VReg) (st st' : SymScalarMulti) (ρ σ ρ1 : Env) (mem mem1 : Memory),
      (∀ u, (st.regs.get? u).isSome → ρ[u]? = σ[u]?) →
      EnvEq D ρ σ →
      symStepScalarMulti L st i = some st' →
      Inst.exec ρ mem ctx i = some (ρ1, mem1) →
      ∃ σ1, Inst.exec σ mem ctx i = some (σ1, mem1) ∧
        (∀ u, (st'.regs.get? u).isSome → ρ1[u]? = σ1[u]?) ∧
        EnvEq D ρ1 σ1 := by
    intro i st st' ρ σ ρ1 mem mem1 hregs henv hst hex1
    obtain ⟨huses, hdefs⟩ := symStepScalarMulti_uses_defs hst
    have huseEq : ∀ u ∈ i.uses, ρ[u]? = σ[u]? := fun u hu => by
      rcases huses u hu with h1 | h2 | ⟨hnz, h3⟩
      · exact hregs u h1
      · exact henv u (hdstAv u h2)
      · exact henv u (hsrcAv hnz u h3)
    cases i with
    | zero dst =>
        rw [exec_zero] at hex1; cases hex1
        refine ⟨σ.insert dst 0, exec_zero σ mem ctx dst, fun u hu => ?_, henv.insert dst 0⟩
        rcases hdefs u hu with h1 | h2
        · by_cases he : dst = u
          · subst he; simp
          · rw [env_insert_ne he, env_insert_ne he]; exact hregs u h1
        · simp only [Inst.defs, List.mem_singleton] at h2; subst h2; simp
    | move dst src =>
        have hsrc : ρ[src]? = σ[src]? := huseEq src (by simp [Inst.uses])
        cases hw : ρ[src]? with
        | none => simp [Inst.exec, hw] at hex1
        | some w =>
            rw [exec_move hw] at hex1; cases hex1
            refine ⟨σ.insert dst w, exec_move (hsrc.symm.trans hw), fun u hu => ?_, henv.insert dst w⟩
            rcases hdefs u hu with h1 | h2
            · by_cases he : dst = u
              · subst he; simp
              · rw [env_insert_ne he, env_insert_ne he]; exact hregs u h1
            · simp only [Inst.defs, List.mem_singleton] at h2; subst h2; simp
    | op o defs args =>
        simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex1
        obtain ⟨bs, hbs, ⟨_, _, fl⟩, hexB, rfl, rfl⟩ := hex1
        obtain ⟨σ1, hexB', henv', hpres, hdefEq⟩ := execBound_congr_uses henv
          (fun p hp b hb u hu => by
            simp only [List.mem_singleton] at hp; subst hp
            exact huseEq u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub' hbs b hb u hu)) hexB
        refine ⟨σ1, by simp [Inst.exec, hbs, hexB'], fun u hu => ?_, henv'⟩
        rcases hdefs u hu with h1 | h2
        · exact hpres u (hregs u h1)
        · exact hdefEq u ⟨(o, bs), List.mem_cons_self, bindRow_defs_mem hbs u (by simpa [Inst.defs] using h2)⟩
    | _ => simp [symStepScalarMulti] at hst
  have hfold : ∀ (is : List (Inst VReg)) (st st' : SymScalarMulti) (ρ σ ρ'' : Env) (mem mem'' : Memory),
      (∀ u, (st.regs.get? u).isSome → ρ[u]? = σ[u]?) →
      EnvEq D ρ σ →
      is.foldlM (symStepScalarMulti L) st = some st' →
      execSeq ρ mem ctx is = some (ρ'', mem'') →
      ∃ σ'', execSeq σ mem ctx is = some (σ'', mem'') ∧ EnvEq D ρ'' σ'' := by
    intro is; induction is with
    | nil =>
        intro _ _ ρ σ ρ'' mem mem'' _ henv _ he
        simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact ⟨σ, rfl, henv⟩
    | cons x xs ih =>
        intro st st' ρ σ ρ'' mem mem'' hregs henv hs he
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨stm, hm, hrest⟩ := hs
        simp only [execSeq, bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ρ1, m1⟩, hex1, hexRest⟩ := he
        obtain ⟨σ1, hexσ1, hregs1, henv1⟩ := hstep x st stm ρ σ ρ1 mem m1 hregs henv hm hex1
        obtain ⟨σ'', hexσRest, henv''⟩ := ih stm st' ρ1 σ1 ρ'' m1 mem'' hregs1 henv1 hrest hexRest
        exact ⟨σ'', by simp [execSeq, hexσ1, hexσRest], henv''⟩
  unfold symExecScalarMulti at hsym
  exact hfold slice _ sc ρ₀ σ₀ ρ' mem₀ mem' (fun _ h => by cases h) heq hsym hex

/-! ## 2. `shiftLabel`, `mapTerm`, and `FuncOptMulti` structural invariants -/

private theorem shiftLabel_zero (l0 : Label) : shiftLabel l0 0 = 0 := by
  simp [shiftLabel]

private theorem shiftLabel_le_iff (l0 t k : Label) :
    decide (shiftLabel l0 t ≤ shiftLabel l0 k) = decide (t ≤ k) := by
  unfold shiftLabel
  by_cases ht : t ≤ l0 <;> by_cases hk : k ≤ l0
  · simp only [ht, hk, ↓reduceIte]
  · simp only [ht, hk, ↓reduceIte]
    have hlt : t < k := Nat.lt_of_le_of_lt ht (Nat.lt_of_not_le hk)
    have h1 : t ≤ k + 3 := Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right k 3)
    have h2 : t ≤ k := Nat.le_of_lt hlt
    simp [h1, h2]
  · simp only [ht, hk, ↓reduceIte]
    have hlt : k < t := Nat.lt_of_le_of_lt hk (Nat.lt_of_not_le ht)
    have h1 : ¬ t + 3 ≤ k := Nat.not_le_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right t 3))
    have h2 : ¬ t ≤ k := Nat.not_le_of_gt hlt
    simp [h1, h2]
  · simp only [ht, hk, ↓reduceIte]
    by_cases htk : t ≤ k
    · have h1 : t + 3 ≤ k + 3 := Nat.add_le_add_right htk 3
      simp [htk, h1]
    · have h1 : ¬ t + 3 ≤ k + 3 := fun h => htk (Nat.le_of_add_le_add_right h)
      simp [htk, h1]

private theorem shiftLabel_le_join_iff (l0 t : Label) :
    decide (shiftLabel l0 t ≤ l0 + 3) = decide (t ≤ l0) := by
  unfold shiftLabel
  by_cases ht : t ≤ l0
  · simp only [ht, ↓reduceIte]
    have h1 : t ≤ l0 + 3 := Nat.le_trans ht (Nat.le_add_right l0 3)
    simp [h1]
  · simp only [ht, ↓reduceIte]
    have h1 : ¬ t + 3 ≤ l0 + 3 := fun h => ht (Nat.le_of_add_le_add_right h)
    simp [h1]

private theorem mapTerm_id (t : Term VReg) : mapTerm id t = t := by
  cases t <;> rfl

private theorem validateMultiSlice_srcPos {L : MultiLayout} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead : List VReg}
    (h : validateMultiSlice L slice vec dead = some true) :
    L.ok = true ∧ L.srcCount ≠ 0 := by
  unfold validateMultiSlice at h
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, hok, _, _, _, _, _, _, _, _, sc, _, vc, _, _, _, _, _, _, _, _, _, hng⟩ := h
  refine ⟨by cases hk : L.ok <;> simp [hk] at hok ⊢, ?_⟩
  intro h0; simp [h0] at hng

private theorem findBlockPlanMulti_spec {b : Block VReg} {sp : MultiPlan}
    (h : findBlockPlanMulti b = some sp) :
    b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
    8 ≤ sp.slice.length ∧
    validateMultiSlice sp.layout sp.slice sp.vec sp.dead = some sp.needsGuard := by
  unfold findBlockPlanMulti at h
  obtain ⟨_, ⟨rawStart, rawRun⟩, _, _, hsome, _⟩ := List.findSome?_eq_some_iff.1 h
  simp only [bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at hsome
  obtain ⟨_, hlen, L, _, vec, _, needsGuard, hval, _, _, _, hbeq, rfl⟩ := hsome
  exact ⟨by simpa [beq_iff_eq] using hbeq, by simpa using hlen, hval⟩

private theorem flatMap_split_at {α : Type} (n l0 : Nat) (hl0 : l0 < n)
    (g : Nat → List α) (a b c d : α)
    (hAt : g l0 = [a, b, c, d])
    (hOther : ∀ i < n, i ≠ l0 → ∃ x, g i = [x]) :
    let out := (List.range n).flatMap g
    out[l0]? = some a ∧
    out[l0 + 1]? = some b ∧
    out[l0 + 2]? = some c ∧
    out[l0 + 3]? = some d ∧
    (∀ i < l0, ∀ x, g i = [x] → out[i]? = some x) ∧
    (∀ i, l0 < i → i < n → ∀ x, g i = [x] → out[i + 3]? = some x) := by
  intro out
  have hrange : List.range n = List.range l0 ++ [l0] ++ (List.range (n - l0 - 1)).map (· + (l0 + 1)) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [List.getElem?_range hi, List.append_assoc]
      by_cases hi1 : i < l0
      · rw [List.getElem?_append_left (by simp [hi1]), List.getElem?_range hi1]
      · rw [List.getElem?_append_right (by simp; omega), List.length_range]
        by_cases hi2 : i = l0
        · subst hi2; simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
        · have hpos : i - l0 = (i - l0 - 1) + 1 := by omega
          rw [hpos]
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_range (show i - l0 - 1 < n - l0 - 1 by omega), Option.map_some, Option.some.injEq]
          omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hsingleLen : ∀ (xs : List Nat), (∀ i ∈ xs, i < n ∧ i ≠ l0) →
      (xs.flatMap g).length = xs.length := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro h
        obtain ⟨hy1, hy2⟩ := h y List.mem_cons_self
        obtain ⟨x, hx⟩ := hOther y hy1 hy2
        simp [List.flatMap_cons, hx, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
  have hsingleGet : ∀ (xs : List Nat), (∀ i ∈ xs, i < n ∧ i ≠ l0) →
      ∀ (k : Nat) (hk : k < xs.length) (x : α), g (xs[k]'hk) = [x] →
      (xs.flatMap g)[k]? = some x := by
    intro xs; induction xs with
    | nil => intro _ k hk; cases hk
    | cons y ys ih =>
        intro h k hk x hx
        obtain ⟨hy1, hy2⟩ := h y List.mem_cons_self
        obtain ⟨x0, hx0⟩ := hOther y hy1 hy2
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero] at hx
            rw [hx] at hx0; cases hx0
            simp [List.flatMap_cons, hx]
        | succ k' =>
            simp only [List.getElem_cons_succ] at hx
            simp only [List.flatMap_cons, hx0, List.singleton_append, List.getElem?_cons_succ]
            exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) k' (by simpa using hk) x hx
  have hpreLen : ((List.range l0).flatMap g).length = l0 := by
    rw [hsingleLen (List.range l0) (fun i hi => by simp only [List.mem_range] at hi; exact ⟨by omega, by omega⟩),
        List.length_range]
  have houtEq : out = (List.range l0).flatMap g ++ [a, b, c, d] ++
      ((List.range (n - l0 - 1)).map (· + (l0 + 1))).flatMap g := by
    show (List.range n).flatMap g = _
    rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hAt]
  rw [houtEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, Nat.sub_self]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 1 - l0 = 1 by omega]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 2 - l0 = 2 by omega]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 3 - l0 = 3 by omega]; rfl
  · intro i hi x hx
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    exact hsingleGet (List.range l0)
      (fun j hj => by simp only [List.mem_range] at hj; exact ⟨by omega, by omega⟩)
      i (by simpa using hi) x (by simpa using hx)
  · intro i hgt hlt x hx
    have hlen4 : ((List.range l0).flatMap g ++ [a, b, c, d]).length = l0 + 4 := by
      simp [hpreLen]
    rw [List.getElem?_append_right (by omega), hlen4]
    have hidx : i + 3 - (l0 + 4) = i - (l0 + 1) := by omega
    rw [hidx]
    have hmem : ∀ j ∈ (List.range (n - l0 - 1)).map (· + (l0 + 1)), j < n ∧ j ≠ l0 := by
      intro j hj; simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨k, hk, rfl⟩ := hj; exact ⟨by omega, by omega⟩
    have hlt' : i - (l0 + 1) < ((List.range (n - l0 - 1)).map (· + (l0 + 1))).length := by
      simp; omega
    exact hsingleGet _ hmem (i - (l0 + 1)) hlt' x (by
      have heq : ((List.range (n - l0 - 1)).map (· + (l0 + 1)))[i - (l0 + 1)]'hlt' = i := by
        simp; omega
      rwa [heq])

/-- Per-block proof witness for `RegSimdMulti.optFunc`. -/
private inductive BlockOptMulti (dead : List VReg) (remap : Label → Label)
    (f' : Func VReg) (l : Label) (b : Block VReg) : Prop where
  | same (b' : Block VReg)
      (hb' : f'.blocks[remap l]? = some b')
      (hpar : b'.params = b.params)
      (hbody : b'.body = b.body)
      (hterm : b'.term = mapTerm remap b.term)
      (havB : ∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
  | noGuard (b' : Block VReg) (sp : MultiPlan)
      (hb' : f'.blocks[remap l]? = some b')
      (hpar : b'.params = b.params)
      (hterm : b'.term = mapTerm remap b.term)
      (hbody1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx)
      (hbody2 : b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx)
      (hlen : 8 ≤ sp.slice.length)
      (hval : validateMultiSlice sp.layout sp.slice sp.vec sp.dead = some false)
      (hdeadSub : ∀ d ∈ sp.dead, d ∈ dead)
      (havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead)
      (havD : ∀ r ∈ sp.layout.dst.uses, r ∉ dead)
      (havSr : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead)
      (havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
  | guarded (sp : MultiPlan) (t1 t2 t3 : VReg) (bGuard bFast bSlow bJoin : Block VReg)
      (hremapSelf : remap l = l)
      (hremapJoin : ∀ t, decide (remap t ≤ l + 3) = decide (t ≤ l))
      (hbG : f'.blocks[l]? = some bGuard)
      (hbF : f'.blocks[l + 1]? = some bFast)
      (hbS : f'.blocks[l + 2]? = some bSlow)
      (hbJ : f'.blocks[l + 3]? = some bJoin)
      (hparG : bGuard.params = b.params)
      (hparF : bFast.params = [])
      (hparS : bSlow.params = [])
      (hparJ : bJoin.params = [])
      (hbody1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx)
      (hbodyG : bGuard.body.toList = sp.pfx ++ guardInsts sp.layout t1 t2 t3)
      (hbodyF : bFast.body.toList = sp.vec.map Inst.vec)
      (hbodyS : bSlow.body.toList = sp.slice)
      (hbodyJ : bJoin.body.toList = sp.sfx)
      (htermG : bGuard.term = guardTerm sp.layout t3 (l + 1) (l + 2))
      (htermF : bFast.term = .jmp { target := l + 3 })
      (htermS : bSlow.term = .jmp { target := l + 3 })
      (htermJ : bJoin.term = mapTerm remap b.term)
      (hlen : 8 ≤ sp.slice.length)
      (hval : validateMultiSlice sp.layout sp.slice sp.vec sp.dead = some true)
      (hdeadSub : ∀ d ∈ sp.dead, d ∈ dead)
      (ht1 : t1 ∈ dead) (ht2 : t2 ∈ dead) (ht3 : t3 ∈ dead)
      (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
      (havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead)
      (havD : ∀ r ∈ sp.layout.dst.uses, r ∉ dead)
      (havSr : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead)
      (havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)

private inductive FuncOptMulti (f f' : Func VReg) : Prop where
  | same (h : f' = f)
  | opt (hpar : f'.params = f.params) (hres : f'.results = f.results) (hconv : f'.conv = f.conv)
        (hnoVec : funcHasVec f = false) (hnonEmpty : 0 < f.blocks.size)
        (dead : List VReg) (remap : Label → Label)
        (hzero : remap 0 = 0)
        (hmono : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k))
        (hblocks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → BlockOptMulti dead remap f' l b)

private theorem funcOptMulti_of_optFunc (f : Func VReg) : FuncOptMulti f (optFunc f) := by
  unfold optFunc
  by_cases hpre : funcHasVec f || !hasCandidate f
  · simp only [hpre, ↓reduceIte]; exact .same rfl
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
    have hnoVec : funcHasVec f = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      cases hv : funcHasVec f <;> simp_all
    have hnonEmpty : 0 < f.blocks.size := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      have hc : hasCandidate f = true := by cases h : hasCandidate f <;> simp_all
      unfold hasCandidate at hc
      obtain ⟨b, hb, _⟩ := List.any_eq_true.1 hc
      have hne : f.blocks.toList ≠ [] := fun h => by rw [h] at hb; cases hb
      have : 0 < f.blocks.toList.length := by
        cases hbl : f.blocks.toList with
        | nil => exact absurd hbl hne
        | cons _ _ => simp
      simpa using this
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanMulti b)
    by_cases hallNone : plans.all (fun p => p.2.isNone)
    · change FuncOptMulti f (if plans.all (fun p => p.2.isNone) then _ else _)
      simp only [hallNone, ↓reduceIte]; exact .same rfl
    · change FuncOptMulti f (if plans.all (fun p => p.2.isNone) then _ else _)
      simp only [hallNone, Bool.false_eq_true, ↓reduceIte]
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.needsGuard | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => (({ params := [], body := #[], term := .trap } : Block VReg), none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.needsGuard then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let maxV := maxVRegFunc f
      let t1 : VReg := maxV + 1
      let t2 : VReg := maxV + 2
      let t3 : VReg := maxV + 3
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with | some _ => t1 :: t2 :: t3 :: deadBase | none => deadBase
      change FuncOptMulti f (if !effPlans.all (planAvoidsMulti dead) then f else
        match guardIdx? with
        | none => { f with blocks := (effPlans.map (applyNoGuard id)).toArray }
        | some l0 =>
            let remap := shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.needsGuard then
                      [ { params := b.params, body := (sp.pfx ++ guardInsts sp.layout t1 t2 t3).toArray,
                          term := guardTerm sp.layout t3 (l0 + 1) (l0 + 2), cold := b.cold },
                        { params := [], body := (sp.vec.map Inst.vec).toArray,
                          term := .jmp { target := l0 + 3 }, cold := b.cold },
                        { params := [], body := sp.slice.toArray,
                          term := .jmp { target := l0 + 3 }, cold := true },
                        { params := [], body := sp.sfx.toArray,
                          term := mapTerm remap b.term, cold := b.cold } ]
                    else [applyNoGuard remap (b, some sp)]
                | some (b, none) => [applyNoGuard remap (b, none)]
            { f with blocks := newBlocks.toArray })
      by_cases hav : effPlans.all (planAvoidsMulti dead)
      · simp only [hav, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hplansLen : plans.length = f.blocks.size := by simp [plans]
        have heffLen : effPlans.length = f.blocks.size := by simp [effPlans, hplansLen]
        have heffGet : ∀ (i : Nat) (b : Block VReg), f.blocks[i]? = some b →
            effPlans[i]? = some (b, match findBlockPlanMulti b with
              | none => none
              | some sp => if sp.needsGuard then (if guardIdx? == some i then some sp else none) else some sp) := by
          intro i b hb
          have hbl : f.blocks.toList[i]? = some b := by simpa using hb
          have hilt : i < plans.length := by rw [hplansLen]; exact (Array.getElem?_eq_some_iff.1 hb).1
          have hpi : plans[i]? = some (b, findBlockPlanMulti b) := by simp [plans, List.getElem?_map, hbl]
          simp only [effPlans, List.getElem?_map, List.getElem?_range hilt, hpi, Option.map_some, Option.some.injEq]
          cases findBlockPlanMulti b with
          | none => rfl
          | some sp => by_cases hng : sp.needsGuard <;> by_cases hg : (guardIdx? == some i) <;> simp [hng, hg]
        have hpaOf : ∀ (i : Nat) (b : Block VReg) (sp? : Option MultiPlan),
            effPlans[i]? = some (b, sp?) → planAvoidsMulti dead (b, sp?) = true := by
          intro i b sp? hget
          exact List.all_eq_true.1 hav (b, sp?) (List.mem_of_getElem? hget)
        have hdeadMem : ∀ (i : Nat) (b : Block VReg) (sp : MultiPlan),
            effPlans[i]? = some (b, some sp) → ∀ d ∈ sp.dead, d ∈ dead := by
          intro i b sp hget d hd
          have hdb : d ∈ deadBase := List.mem_flatMap.2 ⟨(b, some sp), List.mem_of_getElem? hget, hd⟩
          dsimp only [dead]
          cases guardIdx? with
          | none => exact hdb
          | some _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdb))
        cases hgi : guardIdx? with
        | none =>
            refine .opt rfl rfl rfl hnoVec hnonEmpty dead id rfl (fun _ _ => rfl) fun l b hb => ?_
            have heff := heffGet l b hb
            have hpa := hpaOf l b _ heff
            cases hfp : findBlockPlanMulti b with
            | none =>
                simp only [hfp] at heff hpa
                have hb' : ({ f with blocks := (effPlans.map (applyNoGuard id)).toArray }.blocks)[l]? =
                    some (applyNoGuard id (b, none)) := by simp [List.getElem?_map, heff]
                simp only [planAvoidsMulti, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                  List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                exact .same _ hb' rfl rfl rfl
                  (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                  (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                  (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
            | some sp =>
                simp only [hfp, hgi] at heff hpa
                by_cases hng : sp.needsGuard
                · simp only [hng, ↓reduceIte, beq_iff_eq, reduceCtorEq] at heff hpa
                  have hb' : ({ f with blocks := (effPlans.map (applyNoGuard id)).toArray }.blocks)[l]? =
                      some (applyNoGuard id (b, none)) := by simp [List.getElem?_map, heff]
                  simp only [planAvoidsMulti, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                    List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                  exact .same _ hb' rfl rfl rfl
                    (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                · have hngF : sp.needsGuard = false := Bool.eq_false_iff.2 hng
                  simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heff hpa
                  have hb' : ({ f with blocks := (effPlans.map (applyNoGuard id)).toArray }.blocks)[l]? =
                      some (applyNoGuard id (b, some sp)) := by simp [List.getElem?_map, heff]
                  obtain ⟨hbody1, hlen, hval⟩ := findBlockPlanMulti_spec hfp
                  rw [hngF] at hval
                  simp only [planAvoidsMulti, instsAvoid, termAvoids, Bool.and_eq_true, Bool.or_eq_true,
                    beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                  exact .noGuard _ sp hb' (by simp [applyNoGuard, hngF]) (by simp [applyNoGuard, hngF])
                    hbody1 (by simp [applyNoGuard, hngF]) hlen hval
                    (hdeadMem l b sp heff)
                    (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.1.1.1.1 i hi u hu)
                    (fun r hr => by simpa [List.contains_iff_mem] using hpa.1.1.1.2 r hr)
                    (fun hnz r hr => by
                      rcases hpa.1.1.2 with h0 | hsr
                      · exact absurd h0 hnz
                      · simpa [List.contains_iff_mem] using hsr r hr)
                    (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.2 i hi u hu)
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
        | some l0 =>
            let remap := shiftLabel l0
            let mkBlocks : Nat → List (Block VReg) := fun i =>
              match effPlans[i]? with
              | none => []
              | some (b, some sp) =>
                  if i == l0 && sp.needsGuard then
                    [ { params := b.params, body := (sp.pfx ++ guardInsts sp.layout t1 t2 t3).toArray,
                        term := guardTerm sp.layout t3 (l0 + 1) (l0 + 2), cold := b.cold },
                      { params := [], body := (sp.vec.map Inst.vec).toArray,
                        term := .jmp { target := l0 + 3 }, cold := b.cold },
                      { params := [], body := sp.slice.toArray,
                        term := .jmp { target := l0 + 3 }, cold := true },
                      { params := [], body := sp.sfx.toArray,
                        term := mapTerm remap b.term, cold := b.cold } ]
                  else [applyNoGuard remap (b, some sp)]
              | some (b, none) => [applyNoGuard remap (b, none)]
            change FuncOptMulti f { f with blocks := ((List.range effPlans.length).flatMap mkBlocks).toArray }
            have hfind := List.findIdx?_eq_some_iff_getElem.1 hgi
            obtain ⟨hl0Lt, hl0Pred, _⟩ := hfind
            have hl0Fb : l0 < f.blocks.size := hplansLen ▸ hl0Lt
            have hb0Eq : f.blocks[l0]? = some (f.blocks[l0]'hl0Fb) := Array.getElem?_eq_getElem hl0Fb
            have hp0Eq : plans[l0]'hl0Lt = (f.blocks[l0]'hl0Fb, findBlockPlanMulti (f.blocks[l0]'hl0Fb)) := by
              simp [plans]
            rw [hp0Eq] at hl0Pred
            cases hfp0 : findBlockPlanMulti (f.blocks[l0]'hl0Fb) with
            | none => simp [hfp0] at hl0Pred
            | some sp0 =>
                simp only [hfp0] at hl0Pred
                have heff0 : effPlans[l0]? = some (f.blocks[l0]'hl0Fb, some sp0) := by
                  have h := heffGet l0 (f.blocks[l0]'hl0Fb) hb0Eq
                  simpa [hfp0, hl0Pred, hgi] using h
                have hAt : mkBlocks l0 =
                    [ { params := (f.blocks[l0]'hl0Fb).params,
                        body := (sp0.pfx ++ guardInsts sp0.layout t1 t2 t3).toArray,
                        term := guardTerm sp0.layout t3 (l0 + 1) (l0 + 2),
                        cold := (f.blocks[l0]'hl0Fb).cold },
                      { params := [], body := (sp0.vec.map Inst.vec).toArray,
                        term := .jmp { target := l0 + 3 }, cold := (f.blocks[l0]'hl0Fb).cold },
                      { params := [], body := sp0.slice.toArray,
                        term := .jmp { target := l0 + 3 }, cold := true },
                      { params := [], body := sp0.sfx.toArray,
                        term := mapTerm remap (f.blocks[l0]'hl0Fb).term,
                        cold := (f.blocks[l0]'hl0Fb).cold } ] := by
                  simp [mkBlocks, heff0, hl0Pred]
                have hOther : ∀ i < effPlans.length, i ≠ l0 →
                    ∃ x, mkBlocks i = [x] := by
                  intro i hi hne
                  have hi' : i < f.blocks.size := heffLen ▸ hi
                  have hbi : f.blocks[i]? = some (f.blocks[i]'hi') := Array.getElem?_eq_getElem hi'
                  have heffi := heffGet i (f.blocks[i]'hi') hbi
                  have hbe : (i == l0) = false := beq_false_of_ne hne
                  cases hfp : findBlockPlanMulti (f.blocks[i]'hi') with
                  | none =>
                      simp only [hfp] at heffi
                      exact ⟨applyNoGuard remap (f.blocks[i]'hi', none), by simp [mkBlocks, heffi]⟩
                  | some sp =>
                      simp only [hfp] at heffi
                      by_cases hng : sp.needsGuard
                      · have hgiNe : (guardIdx? == some i) = false := by rw [hgi]; simp [Ne.symm hne]
                        simp only [hng, ↓reduceIte, hgiNe, Bool.false_eq_true] at heffi
                        exact ⟨applyNoGuard remap (f.blocks[i]'hi', none), by simp [mkBlocks, heffi]⟩
                      · have hngF : sp.needsGuard = false := Bool.eq_false_iff.2 hng
                        simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heffi
                        exact ⟨applyNoGuard remap (f.blocks[i]'hi', some sp), by simp [mkBlocks, heffi, hngF]⟩
                obtain ⟨hG, hF, hS, hJ, hBefore, hAfter⟩ :=
                  flatMap_split_at effPlans.length l0 (heffLen.symm ▸ hl0Fb) mkBlocks _ _ _ _ hAt hOther
                refine .opt rfl rfl rfl hnoVec hnonEmpty dead remap (shiftLabel_zero l0) (shiftLabel_le_iff l0) fun l b hb => ?_
                have heff := heffGet l b hb
                have hpa := hpaOf l b _ heff
                by_cases hll0 : l = l0
                · subst hll0
                  rw [hb0Eq] at hb; cases hb
                  simp only [hfp0, hl0Pred, ↓reduceIte, hgi, beq_self_eq_true] at heff hpa
                  obtain ⟨hbody1, hlen, hval⟩ := findBlockPlanMulti_spec hfp0
                  rw [hl0Pred] at hval
                  simp only [planAvoidsMulti, instsAvoid, termAvoids, Bool.and_eq_true, Bool.or_eq_true,
                    beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                  exact .guarded sp0 t1 t2 t3
                    { params := (f.blocks[l]'hl0Fb).params,
                      body := (sp0.pfx ++ guardInsts sp0.layout t1 t2 t3).toArray,
                      term := guardTerm sp0.layout t3 (l + 1) (l + 2),
                      cold := (f.blocks[l]'hl0Fb).cold }
                    { params := [], body := (sp0.vec.map Inst.vec).toArray,
                      term := .jmp { target := l + 3 }, cold := (f.blocks[l]'hl0Fb).cold }
                    { params := [], body := sp0.slice.toArray,
                      term := .jmp { target := l + 3 }, cold := true }
                    { params := [], body := sp0.sfx.toArray,
                      term := mapTerm remap (f.blocks[l]'hl0Fb).term,
                      cold := (f.blocks[l]'hl0Fb).cold }
                    (by simp [remap, shiftLabel]) (shiftLabel_le_join_iff l)
                    (by rw [← Array.getElem?_toList]; exact hG)
                    (by rw [← Array.getElem?_toList]; exact hF)
                    (by rw [← Array.getElem?_toList]; exact hS)
                    (by rw [← Array.getElem?_toList]; exact hJ)
                    rfl rfl rfl rfl hbody1 rfl rfl rfl rfl
                    rfl rfl rfl rfl hlen hval (hdeadMem l _ sp0 heff)
                    (by simp [dead, hgi]) (by simp [dead, hgi]) (by simp [dead, hgi])
                    (show maxV + 1 ≠ maxV + 2 by omega) (show maxV + 1 ≠ maxV + 3 by omega) (show maxV + 2 ≠ maxV + 3 by omega)
                    (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.1.1.1.1 i hi u hu)
                    (fun r hr => by simpa [List.contains_iff_mem] using hpa.1.1.1.2 r hr)
                    (fun hnz r hr => by
                      rcases hpa.1.1.2 with h0 | hsr
                      · exact absurd h0 hnz
                      · simpa [List.contains_iff_mem] using hsr r hr)
                    (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.2 i hi u hu)
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                · have hblt : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
                  have hmk : ∀ x, mkBlocks l = [x] →
                      ({ f with blocks := ((List.range effPlans.length).flatMap mkBlocks).toArray }.blocks)[remap l]? = some x := by
                    intro x hx
                    rw [← Array.getElem?_toList]
                    change ((List.range effPlans.length).flatMap mkBlocks)[shiftLabel l0 l]? = some x
                    unfold shiftLabel
                    by_cases hle : l ≤ l0
                    · simp only [hle, ↓reduceIte]
                      exact hBefore l (Nat.lt_of_le_of_ne hle hll0) x hx
                    · simp only [hle, ↓reduceIte]
                      exact hAfter l (Nat.lt_of_not_le hle) (heffLen.symm ▸ hblt) x hx
                  cases hfp : findBlockPlanMulti b with
                  | none =>
                      simp only [hfp] at heff hpa
                      have hb' := hmk (applyNoGuard remap (b, none)) (by simp [mkBlocks, heff])
                      simp only [planAvoidsMulti, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                        List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                      exact .same _ hb' rfl rfl rfl
                        (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                        (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                        (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                  | some sp =>
                      simp only [hfp] at heff hpa
                      by_cases hng : sp.needsGuard
                      · have hgiNe : (guardIdx? == some l) = false := by rw [hgi]; simp [Ne.symm hll0]
                        simp only [hng, ↓reduceIte, hgiNe, Bool.false_eq_true] at heff hpa
                        have hb' := hmk (applyNoGuard remap (b, none)) (by simp [mkBlocks, heff])
                        simp only [planAvoidsMulti, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                          List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                        exact .same _ hb' rfl rfl rfl
                          (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                          (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                          (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                      · have hngF : sp.needsGuard = false := Bool.eq_false_iff.2 hng
                        simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heff hpa
                        have hb' := hmk (applyNoGuard remap (b, some sp)) (by simp [mkBlocks, heff, hngF])
                        obtain ⟨hbody1, hlen, hval⟩ := findBlockPlanMulti_spec hfp
                        rw [hngF] at hval
                        simp only [planAvoidsMulti, instsAvoid, termAvoids, Bool.and_eq_true, Bool.or_eq_true,
                          beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                        exact .noGuard _ sp hb' (by simp [applyNoGuard, hngF]) (by simp [applyNoGuard, hngF])
                          hbody1 (by simp [applyNoGuard, hngF]) hlen hval
                          (hdeadMem l b sp heff)
                          (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.1.1.1.1 i hi u hu)
                          (fun r hr => by simpa [List.contains_iff_mem] using hpa.1.1.1.2 r hr)
                          (fun hnz r hr => by
                            rcases hpa.1.1.2 with h0 | hsr
                            · exact absurd h0 hnz
                            · simpa [List.contains_iff_mem] using hsr r hr)
                          (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.2 i hi u hu)
                          (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                          (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
      · simp only [hav, Bool.not_false, ↓reduceIte]
        exact .same rfl

/-! ## 3. Lockstep simulation relation & step helpers -/

private def xmmAfter (i : Inst VReg) (xmms : X86.Xmms) : X86.Xmms :=
  match i with
  | .vec16 _ _ _ _ => (xmms.clear .xmm0).clear .xmm1
  | .externCall _ _ _ => X86.Xmms.empty
  | _ => xmms

private theorem xmmAfter_size (i : Inst VReg) {xmms : X86.Xmms} (h : xmms.size = 16) :
    (xmmAfter i xmms).size = 16 := by
  cases i <;> simp [xmmAfter, X86.Xmms.size_clear, X86.Xmms.size_empty, h]

private theorem execXmm_of_exec' {ρ ρ' : Env} {xmms : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    i.execXmm ρ xmms mem ctx ext = some (ρ', xmmAfter i xmms, mem') := by
  cases i <;> simpa [xmmAfter] using Inst.execXmm_of_exec (xmms := xmms) hx

private theorem funcHasVec_of_vec {f : Func VReg} {l : Label} {b : Block VReg} {pos : Nat} {vi : VecInst VReg}
    (hb : f.blocks[l]? = some b) (hlt : pos < b.body.size) (heq : b.body[pos]'hlt = .vec vi) :
    funcHasVec f = true := by
  unfold funcHasVec
  have hl : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
  have hbEq : f.blocks[l]'hl = b := (Array.getElem?_eq_some_iff.1 hb).2
  rw [List.any_eq_true]
  refine ⟨b, ?_, ?_⟩
  · rw [← hbEq]; exact Array.mem_toList_iff.2 (Array.getElem_mem hl)
  · rw [List.any_eq_true]
    exact ⟨b.body[pos]'hlt, Array.mem_toList_iff.2 (Array.getElem_mem hlt), by simp [heq]⟩

private theorem execXmm_to_exec {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hnv : ∀ vi, i ≠ .vec vi)
    (hx : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') ∧ xmms' = xmmAfter i xmms := by
  cases h : i.exec ρ mem ctx ext with
  | some rm =>
      have h1 := execXmm_of_exec' (xmms := xmms) h
      rw [h1] at hx; cases hx; exact ⟨rfl, rfl⟩
  | none =>
      have h1 := Inst.execXmm_none_of_exec_none (xmms := xmms) hnv h
      rw [h1] at hx; cases hx

private theorem exec_of_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (h : i.exec ρ mem ctx = some (ρ', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => simp [Inst.exec, ExternSpec.ExternEnv.empty] at h
  | _ => exact h

private theorem exec_to_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hne : ∀ id a r, i ≠ .externCall id a r)
    (h : i.exec ρ mem ctx ext = some (ρ', mem')) : i.exec ρ mem ctx = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => exact absurd rfl (hne _ _ _)
  | _ => exact h

private theorem execXmm_preserves_size {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hsz : xmms.size = 16)
    (hx : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) : xmms'.size = 16 := by
  cases i with
  | vec vi =>
      cases vi <;>
        simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx
      · obtain ⟨a, _, h1⟩ := hx
        cases h1' : mem.read128? a with
        | ok v => simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl, _⟩ := h1; rw [X86.Xmms.size_set]; exact hsz
        | error _ => simp [h1'] at h1
      · obtain ⟨a, _, v, _, h1⟩ := hx
        cases h1' : mem.write128? a v with
        | ok m => simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl, _⟩ := h1; exact hsz
        | error _ => simp [h1'] at h1
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
  | call _ _ _ => simp [Inst.execXmm] at hx
  | _ =>
      obtain ⟨_, hxm'⟩ := execXmm_to_exec (fun vi h => by cases h) hx
      rw [hxm']; exact xmmAfter_size _ hsz

private theorem optProgramWith_externs (isa : IsaTarget) (q : VProgram) : (optProgramWith isa q).externs = q.externs := rfl
private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem step_noncall_eq {p : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hlt : fr.pos < b.body.size)
    (hnc : ∀ g args dsts, b.body[fr.pos]'hlt ≠ .call g args dsts) :
    Xv.step p { mem, ctx, xmms, stack := fr :: rest } =
      match (b.body[fr.pos]'hlt).execXmm fr.env xmms mem ctx (ExternSpec.defaultEnv p.externs) with
      | some (ρ', xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ' } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases hi : b.body[fr.pos]'hlt with
  | call g args dsts => exact absurd hi (hnc g args dsts)
  | _ => rfl

/-- Star execution of `vec.map Inst.vec` starting at `pos` inside `b` (`0` clock ticks). -/
private theorem star_vecSeq {p : VProgram} {f : Func VReg} {b : Block VReg} {fr : Frame} {rest : List Frame}
    {ctx : Word} {vis : List (VecInst VReg)}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (k : Nat) (pre : List (Inst VReg)) (ρ ρ' : Env) (xmms xmms' : X86.Xmms) (mem mem' : Memory),
      b.body.toList = pre ++ vis.map Inst.vec ++ (b.body.toList.drop (pre.length + vis.length)) →
      k = pre.length →
      execVecSeq ρ xmms mem ctx vis = some (ρ', xmms', mem') →
      Sem.Star (Xv.step p) { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr with pos := k + vis.length, env := ρ' } :: rest } := by
  induction vis with
  | nil =>
      intro k _ ρ ρ' xmms xmms' mem mem' _ _ hex
      simp only [execVecSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl, rfl⟩ := hex
      simpa using Sem.Star.refl _
  | cons v vs ih =>
      intro k pre ρ ρ' xmms xmms' mem mem' hbody hk hex
      simp only [execVecSeq, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, xmms1, mem1⟩, hv, hrest⟩ := hex
      have hlt : k < b.body.size := by
        have := congrArg List.length hbody; simp at this; omega
      have hget : b.body[k]'hlt = .vec v := by
        have h1 : b.body.toList[k]? = some (.vec v) := by
          rw [hbody, List.append_assoc, List.getElem?_append_right (by omega),
              hk, Nat.sub_self, List.getElem?_append_left (by simp)]
          simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        exact h1
      have hstep : Xv.step p { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } =
          .next { mem := mem1, ctx, xmms := xmms1, stack := { fr with pos := k + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (fr := { fr with pos := k, env := ρ }) hf hb hlt (fun _ _ _ h => by rw [hget] at h; cases h), hget]
        simp [Inst.execXmm, hv]
      have hbody' : b.body.toList = (pre ++ [Inst.vec v]) ++ vs.map Inst.vec ++
          b.body.toList.drop ((pre ++ [Inst.vec v]).length + vs.length) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody
      have htail := ih (k + 1) (pre ++ [Inst.vec v]) ρ1 ρ' xmms1 xmms' mem1 mem' hbody' (by simp [hk]) hrest
      have hfin : k + 1 + vs.length = k + (v :: vs).length := by simp; omega
      rw [hfin] at htail
      exact Sem.Star.free hstep htail

/-- Star execution of a scalar `List (Inst VReg)` with no `.call` or `.vec` instructions (`0` clock ticks). -/
private theorem star_execSeq {p : VProgram} {f : Func VReg} {b : Block VReg} {fr : Frame} {rest : List Frame}
    {ctx : Word} {is : List (Inst VReg)}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (k : Nat) (pre : List (Inst VReg)) (ρ ρ' : Env) (xmms : X86.Xmms) (mem mem' : Memory),
      xmms.size = 16 →
      b.body.toList = pre ++ is ++ (b.body.toList.drop (pre.length + is.length)) →
      k = pre.length →
      (∀ i ∈ is, (∀ g args dsts, i ≠ .call g args dsts)) →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ∃ xmms', xmms'.size = 16 ∧
        Sem.Star (Xv.step p) { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } 0
          { mem := mem', ctx, xmms := xmms', stack := { fr with pos := k + is.length, env := ρ' } :: rest } := by
  induction is with
  | nil =>
      intro k _ ρ ρ' xmms mem mem' hsz _ _ _ hex
      simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact ⟨xmms, hsz, by simpa using Sem.Star.refl _⟩
  | cons x xs ih =>
      intro k pre ρ ρ' xmms mem mem' hsz hbody hk hnc hex
      simp only [execSeq, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, mem1⟩, hx1, hrest⟩ := hex
      have hlt : k < b.body.size := by
        have := congrArg List.length hbody; simp at this; omega
      have hget : b.body[k]'hlt = x := by
        have h1 : b.body.toList[k]? = some x := by
          rw [hbody, List.append_assoc, List.getElem?_append_right (by omega),
              hk, Nat.sub_self, List.getElem?_append_left (by simp)]
          simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        exact h1
      have hxmm1 := execXmm_of_exec' (xmms := xmms) (exec_of_empty (ext := ExternSpec.defaultEnv p.externs) hx1)
      have hstep : Xv.step p { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } =
          .next { mem := mem1, ctx, xmms := xmmAfter x xmms, stack := { fr with pos := k + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (fr := { fr with pos := k, env := ρ }) hf hb hlt
              (fun g a d h => hnc x List.mem_cons_self g a d (hget.symm.trans h)),
            hget, hxmm1]
      have hbody' : b.body.toList = (pre ++ [x]) ++ xs ++
          b.body.toList.drop ((pre ++ [x]).length + xs.length) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody
      obtain ⟨xmms', hsz', htail⟩ := ih (k + 1) (pre ++ [x]) ρ1 ρ' (xmmAfter x xmms) mem1 mem'
        (xmmAfter_size x hsz) hbody' (by simp [hk]) (fun i hi => hnc i (List.mem_cons_of_mem _ hi)) hrest
      have hfin : k + 1 + xs.length = k + (x :: xs).length := by simp; omega
      rw [hfin] at htail
      exact ⟨xmms', hsz', Sem.Star.free hstep htail⟩

private theorem execSeq_take_succ {ρ ρ1 ρ2 : Env} {mem mem1 mem2 : Memory} {ctx : Word}
    {xs : List (Inst VReg)} {k : Nat} (hlt : k < xs.length)
    (h1 : execSeq ρ mem ctx (xs.take k) = some (ρ1, mem1))
    (h2 : Inst.exec ρ1 mem1 ctx (xs[k]'hlt) = some (ρ2, mem2)) :
    execSeq ρ mem ctx (xs.take (k + 1)) = some (ρ2, mem2) := by
  have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'hlt] := by
    rw [List.take_succ_eq_append_getElem hlt]
  have happ : ∀ (as bs : List (Inst VReg)) (r0 : Env) (m0 : Memory),
      execSeq r0 m0 ctx (as ++ bs) = (execSeq r0 m0 ctx as).bind (fun p => execSeq p.1 p.2 ctx bs) := by
    intro as bs; induction as with
    | nil => intro _ _; simp [execSeq]
    | cons a as ih =>
        intro r0 m0; simp only [List.cons_append, execSeq, bind]
        cases h : Inst.exec r0 m0 ctx a with
        | none => rfl
        | some p => exact ih p.1 p.2
  rw [htake, happ, h1]; simp [execSeq, h2]

private theorem no_call_in_validated_slice {L : MultiLayout} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead : List VReg} {needsGuard : Bool}
    (hval : validateMultiSlice L slice vec dead = some needsGuard) :
    ∀ i ∈ slice, ∀ g args dsts, i ≠ .call g args dsts := by
  unfold validateMultiSlice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
  unfold symExecScalarMulti at hsc
  suffices ∀ (is : List (Inst VReg)) (st st' : SymScalarMulti),
      is.foldlM (symStepScalarMulti L) st = some st' →
      ∀ i ∈ is, ∀ g args dsts, i ≠ .call g args dsts from this slice _ sc hsc
  intro is; induction is with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih =>
      intro st st' hf i hi g args dsts heq
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepScalarMulti] at hm
      · exact ih stm st' hrest i hi g args dsts heq

private theorem no_extern_in_validated_slice {L : MultiLayout} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead : List VReg} {needsGuard : Bool}
    (hval : validateMultiSlice L slice vec dead = some needsGuard) :
    ∀ i ∈ slice, ∀ id args dsts, i ≠ .externCall id args dsts := by
  unfold validateMultiSlice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
  unfold symExecScalarMulti at hsc
  suffices ∀ (is : List (Inst VReg)) (st st' : SymScalarMulti),
      is.foldlM (symStepScalarMulti L) st = some st' →
      ∀ i ∈ is, ∀ id args dsts, i ≠ .externCall id args dsts from this slice _ sc hsc
  intro is; induction is with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih =>
      intro st st' hf i hi id args dsts heq
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepScalarMulti] at hm
      · exact ih stm st' hrest i hi id args dsts heq

/-! ## 4. `FrameRel`, `StackRel`, `StateRel`, and `LockStep` simulation -/

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (f : ∀ a b, R a b → S a b) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ _ hab) ih

private def XmmSync (q : VProgram) (fn : FunId) (xmms₁ xmms₂ : X86.Xmms) : Prop :=
  (q.funcs[fn]?.map funcHasVec == some true) = true → xmms₁ = xmms₂

private structure GuardedBlk (dead : List VReg) (remap : Label → Label) (f' : Func VReg) (l : Label)
    (b : Block VReg) (sp : MultiPlan) (t1 t2 t3 : VReg) (bGuard bFast bSlow bJoin : Block VReg) : Prop where
  hr0 : remap l = l
  hrJ : ∀ t, decide (remap t ≤ l + 3) = decide (t ≤ l)
  hG : f'.blocks[l]? = some bGuard
  hF : f'.blocks[l + 1]? = some bFast
  hS : f'.blocks[l + 2]? = some bSlow
  hJ : f'.blocks[l + 3]? = some bJoin
  hpG : bGuard.params = b.params
  hpF : bFast.params = []
  hpS : bSlow.params = []
  hpJ : bJoin.params = []
  h1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx
  h2G : bGuard.body.toList = sp.pfx ++ guardInsts sp.layout t1 t2 t3
  h2F : bFast.body.toList = sp.vec.map Inst.vec
  h2S : bSlow.body.toList = sp.slice
  h2J : bJoin.body.toList = sp.sfx
  htG : bGuard.term = guardTerm sp.layout t3 (l + 1) (l + 2)
  htF : bFast.term = .jmp { target := l + 3 }
  htS : bSlow.term = .jmp { target := l + 3 }
  htJ : bJoin.term = mapTerm remap b.term
  hlen : 8 ≤ sp.slice.length
  hval : validateMultiSlice sp.layout sp.slice sp.vec sp.dead = some true
  hds : ∀ d ∈ sp.dead, d ∈ dead
  ht1 : t1 ∈ dead
  ht2 : t2 ∈ dead
  ht3 : t3 ∈ dead
  h12 : t1 ≠ t2
  h13 : t1 ≠ t3
  h23 : t2 ≠ t3
  havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead
  havD : ∀ r ∈ sp.layout.dst.uses, r ∉ dead
  havSr : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead
  havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead
  havT : ∀ u ∈ b.term.uses, u ∉ dead
  havE : ∀ u ∈ b.term.edgeUses, u ∉ dead

private def FrameRel (q : VProgram) (isTop : Bool) (mem₁ mem₂ : Memory) (ctx : Word)
    (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.dsts = fr.dsts ∧
  ∃ (f f' : Func VReg), q.funcs[fr.fn]? = some f ∧ (optProgram q).funcs[fr'.fn]? = some f' ∧
    ((f' = f ∧ fr' = fr ∧ (isTop = true → mem₁ = mem₂)) ∨
     (∃ (_ : funcHasVec f = false) (dead : List VReg) (remap : Label → Label)
        (_ : remap 0 = 0) (_ : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k))
        (_ : ∀ l b, f.blocks[l]? = some b → BlockOptMulti dead remap f' l b)
        (b : Block VReg),
        f.blocks[fr.label]? = some b ∧
        ((∃ (b' : Block VReg), f'.blocks[remap fr.label]? = some b' ∧ fr'.label = remap fr.label ∧
            b'.params = b.params ∧ b'.body = b.body ∧ b'.term = mapTerm remap b.term ∧
            (∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧ (∀ u ∈ b.term.edgeUses, u ∉ dead) ∧
            fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
         (∃ (b' : Block VReg) (sp : MultiPlan), f'.blocks[remap fr.label]? = some b' ∧ fr'.label = remap fr.label ∧
            b'.params = b.params ∧ b'.term = mapTerm remap b.term ∧
            b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
            b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx ∧
            8 ≤ sp.slice.length ∧
            validateMultiSlice sp.layout sp.slice sp.vec sp.dead = some false ∧
            (∀ d ∈ sp.dead, d ∈ dead) ∧
            (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ r ∈ sp.layout.dst.uses, r ∉ dead) ∧
            (sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead) ∧
            (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧ (∀ u ∈ b.term.edgeUses, u ∉ dead) ∧
            (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
              fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
             (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
              fr'.pos = sp.pfx.length ∧
              ∃ (ρ₀ : Env), EnvEq dead ρ₀ fr'.env ∧
                execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
             (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
              fr'.pos = fr.pos - sp.slice.length + sp.vec.length ∧
              EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))) ∨
         (∃ (sp : MultiPlan) (t1 t2 t3 : VReg) (bGuard bFast bSlow bJoin : Block VReg),
            GuardedBlk dead remap f' fr.label b sp t1 t2 t3 bGuard bFast bSlow bJoin ∧
            (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
              fr'.label = fr.label ∧ fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
             (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
              fr'.label = fr.label ∧ fr'.pos = sp.pfx.length ∧
              ∃ (ρ₀ : Env), EnvEq dead ρ₀ fr'.env ∧
                execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
             (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
              fr'.label = fr.label + 3 ∧ fr'.pos = fr.pos - (sp.pfx.length + sp.slice.length) ∧
              EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))))))

private def StackRel (q : VProgram) (mem₁ mem₂ : Memory) (ctx : Word) : List Frame → List Frame → Prop
  | [], [] => True
  | fr :: rest, fr' :: rest' =>
      FrameRel q true mem₁ mem₂ ctx fr fr' ∧ ListRel (FrameRel q false mem₁ mem₂ ctx) rest rest'
  | _, _ => False

private def StateRel (q : VProgram) (s₁ s₂ : Xv.State) : Prop :=
  s₂.ctx = s₁.ctx ∧ s₂.xmms.size = 16 ∧
  (match s₁.stack with
   | [] => s₂.stack = [] ∧ s₁.mem = s₂.mem
   | fr :: _ => XmmSync q fr.fn s₁.xmms s₂.xmms) ∧
  StackRel q s₁.mem s₂.mem s₁.ctx s₁.stack s₂.stack

private theorem frameRel_false_mem_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {fr fr' : Frame} (h : FrameRel q false m1 m2 ctx fr fr') :
    FrameRel q false m1' m2' ctx fr fr' := by
  obtain ⟨hfn, hd, f, f', hfq, hfq', hcases⟩ := h
  refine ⟨hfn, hd, f, f', hfq, hfq', ?_⟩
  rcases hcases with ⟨heq, hfr, _⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
  · exact .inl ⟨heq, hfr, fun hc => by cases hc⟩
  · refine .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, ?_⟩
    rcases hbcase with ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, _⟩ |
      ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE, hpos⟩ |
      ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, hpos⟩
    · exact .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, fun hc => by cases hc⟩
    · refine .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE, ?_⟩)
      rcases hpos with ⟨_, hle, h2', h3', _⟩ | ⟨hc, _⟩ | ⟨h1', h2', h3', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, h2', h3', (fun hc => nomatch hc)⟩
      · cases hc
      · exact .inr (.inr ⟨h1', h2', h3', (fun hc => nomatch hc)⟩)
    · refine .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, ?_⟩)
      rcases hpos with ⟨_, hle, hl', hp', he', _⟩ | ⟨hc, _⟩ | ⟨h1', hl', hp', he', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, hl', hp', he', (fun hc => nomatch hc)⟩
      · cases hc
      · exact .inr (.inr ⟨h1', hl', hp', he', (fun hc => nomatch hc)⟩)

private theorem stackRel_false_mem_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {rest rest' : List Frame} (h : ListRel (FrameRel q false m1 m2 ctx) rest rest') :
    ListRel (FrameRel q false m1' m2' ctx) rest rest' :=
  h.imp fun _ _ hfr => frameRel_false_mem_irrel hfr

private theorem enter_block_frameRel {q : VProgram} {mem : Memory} {ctx : Word}
    {f f' : Func VReg} {fn : FunId} {l : Label} {b : Block VReg} {ρ σ : Env} {dsts : List VReg}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptMulti dead remap f' l b}
    (hfq : q.funcs[fn]? = some f) (hfq' : (optProgram q).funcs[fn]? = some f')
    (hb : f.blocks[l]? = some b) (henv : EnvEq dead ρ σ) :
    FrameRel q true mem mem ctx { fn, label := l, pos := 0, env := ρ, dsts }
      { fn, label := remap l, pos := 0, env := σ, dsts } := by
  refine ⟨rfl, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, ?_⟩⟩
  cases hblks l b hb with
  | same b' hb' hpar hbody hterm havB havT havE =>
      exact .inl ⟨b', hb', rfl, hpar, hbody, hterm, havB, havT, havE, rfl, henv, fun _ => rfl⟩
  | noGuard b' sp hb' hpar hterm h1 h2 hlen hval hds havP havD havSr havS havT havE =>
      refine .inr (.inl ⟨b', sp, hb', rfl, hpar, hterm, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE, ?_⟩)
      by_cases hp0 : 0 < sp.pfx.length
      · exact .inl ⟨fun _ => hp0, Nat.zero_le _, rfl, henv, fun _ => rfl⟩
      · have hpz : sp.pfx.length = 0 := by omega
        exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ρ, henv, by simp⟩)
  | guarded sp t1 t2 t3 bG bF bS bJ hr0 hrJ hG hF hS hJ hpG hpF hpS hpJ h1 h2G h2F h2S h2J
      htG htF htS htJ hlen hval hds ht1 ht2 ht3 h12 h13 h23 havP havD havSr havS havT havE =>
      refine .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ,
        ⟨hr0, hrJ, hG, hF, hS, hJ, hpG, hpF, hpS, hpJ,
         h1, h2G, h2F, h2S, h2J, htG, htF, htS, htJ, hlen, hval, hds, ht1, ht2, ht3, h12, h13, h23,
         havP, havD, havSr, havS, havT, havE⟩, ?_⟩)
      by_cases hp0 : 0 < sp.pfx.length
      · exact .inl ⟨fun _ => hp0, Nat.zero_le _, hr0, rfl, henv, fun _ => rfl⟩
      · have hpz : sp.pfx.length = 0 := by omega
        exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, hr0, by dsimp only; omega, ρ, henv, by simp⟩)

private theorem enter_rel {q : VProgram} (mem : Memory) (ctx : Word) {g : FunId} {vals : List Word} {fr : Frame}
    (he : Xv.enter q g vals = some fr) :
    Xv.enter (optProgram q) g vals = some fr ∧ FrameRel q true mem mem ctx fr fr := by
  simp only [Xv.enter, bind, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨f, hfq, ρ, hbp, rfl⟩ := he
  have hfq' : (optProgram q).funcs[g]? = some (optFunc f) := by
    simp only [optProgram] at *
    have hl : g < q.funcs.size := (Array.getElem?_eq_some_iff.1 hfq).1
    have hfEq : q.funcs[g]'hl = f := (Array.getElem?_eq_some_iff.1 hfq).2
    have hlt : g < (q.funcs.toList.map optFunc).toArray.size := by simpa using hl
    rw [Array.getElem?_eq_getElem hlt]; simp [hfEq]
  cases hfopt : funcOptMulti_of_optFunc f with
  | same hsame =>
      have hpar : (optFunc f).params = f.params := by rw [hsame]
      refine ⟨by simp [Xv.enter, hfq', hpar, hbp],
        ⟨rfl, rfl, f, optFunc f, hfq, hfq', .inl ⟨hsame, rfl, fun _ => rfl⟩⟩⟩
  | opt hpar _ _ hnv hne dead remap hz hmo hblks =>
      refine ⟨by simp [Xv.enter, hfq', hpar, hbp], ?_⟩
      have hb0 : f.blocks[0]? = some (f.blocks[0]'hne) := Array.getElem?_eq_getElem hne
      have hfr := enter_block_frameRel (q := q) (mem := mem) (ctx := ctx)
        (fn := g) (l := 0) (b := f.blocks[0]'hne) (ρ := ρ) (σ := ρ) (dsts := [])
        (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo) (hblks := hblks)
        hfq hfq' hb0 (EnvEq.refl dead ρ)
      simpa [hz] using hfr

private theorem readAll_congr {D : List VReg} {ρ σ : Env} (heq : EnvEq D ρ σ) {vs : List VReg}
    (hav : ∀ u ∈ vs, u ∉ D) : readAll ρ vs = readAll σ vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [readAll, List.mapM_cons, heq v (hav v List.mem_cons_self)]
      cases σ[v]? with
      | none => rfl
      | some w =>
          change (readAll ρ vs).bind (fun rest => some (w :: rest)) =
                 (readAll σ vs).bind (fun rest => some (w :: rest))
          rw [ih fun u hu => hav u (List.mem_cons_of_mem _ hu)]

private theorem bindParams_congr {D : List VReg} {ρ σ ρ' : Env} {ps : List VReg} {vals : List Word}
    (heq : EnvEq D ρ σ) (hb : Lir.bindParams ρ ps vals = some ρ') :
    ∃ σ', Lir.bindParams σ ps vals = some σ' ∧ EnvEq D ρ' σ' := by
  induction ps generalizing ρ σ vals with
  | nil =>
      cases vals with
      | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨σ, rfl, heq⟩
      | cons _ _ => simp [Lir.bindParams] at hb
  | cons p ps ih =>
      cases vals with
      | nil => simp [Lir.bindParams] at hb
      | cons v vs => exact ih (heq.insert p v) hb

private theorem resume_caller_rel {q : VProgram} {m0 m0' mem : Memory} {ctx : Word}
    {c c' : Frame} {vals : List Word} {ρ : Env}
    (hc : FrameRel q false m0 m0' ctx c c')
    (hbp : Lir.bindParams c.env c.dsts vals = some ρ) :
    ∃ σ, Lir.bindParams c'.env c'.dsts vals = some σ ∧
      FrameRel q true mem mem ctx { c with env := ρ, dsts := [] } { c' with env := σ, dsts := [] } := by
  obtain ⟨hfn, hd, f, f', hfq, hfq', hcases⟩ := hc
  rcases hcases with ⟨hfeq, rfl, _⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
  · exact ⟨ρ, hbp, rfl, rfl, f, f', hfq, hfq', .inl ⟨hfeq, rfl, fun _ => rfl⟩⟩
  · rcases hbcase with ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, _⟩ |
      ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE, hpos⟩ |
      ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, hpos⟩
    · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
      exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
        .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
          .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv', fun _ => rfl⟩⟩⟩
    · rcases hpos with ⟨_, hle, hposEq, henv, _⟩ | ⟨hc, _⟩ | ⟨hge, hposEq, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        refine ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE, ?_⟩)⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hposEq, henv', fun _ => rfl⟩
        · have heqP : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ρ, henv', by simp [heqP]⟩)
      · cases hc
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
              .inr (.inr ⟨hge, hposEq, henv', fun _ => rfl⟩)⟩)⟩⟩
    · have hlen := hgb.hlen
      rcases hpos with ⟨_, hle, hl', hposEq, henv, _⟩ | ⟨hc, _⟩ | ⟨hge, hl', hposEq, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        refine ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, ?_⟩)⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hl', hposEq, henv', fun _ => rfl⟩
        · have heqP : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, hl', by dsimp only; omega, ρ, henv', by simp [heqP]⟩)
      · cases hc
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
              .inr (.inr ⟨hge, hl', hposEq, henv', fun _ => rfl⟩)⟩)⟩⟩

private theorem takeEdge_same {q : VProgram} {f f' : Func VReg} {s₁ s₂ s₁' : Xv.State}
    {fr : Frame} {rest rest' : List Frame} {ρ : Env} {e : Edge VReg} {c : Bool}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr.fn]? = some f') (hfeq : f' = f)
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₂.mem = s₁.mem) (hxmSz : s₂.xmms.size = 16)
    (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (hrest : ListRel (FrameRel q false s₁.mem s₂.mem s₁.ctx) rest rest')
    (hte : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' c) :
    ∃ s₂', Xv.takeEdge f' s₂ fr rest' ρ e = .next s₂' c ∧ StateRel q s₁' s₂' := by
  subst f'
  unfold Xv.takeEdge at hte ⊢
  cases hr : readAll ρ e.args with
  | none => simp [hr] at hte
  | some vals =>
      cases htb : f.blocks[e.target]? with
      | none => simp [hr, htb] at hte
      | some tb =>
          simp only [hr, htb] at hte ⊢
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hte
          | some ρ' =>
              simp only [hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              exact ⟨_, rfl, hctx, hxmSz, hxm,
                ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => hmem.symm⟩⟩, hrest⟩

private theorem takeEdge_opt {q : VProgram} {f f' : Func VReg} {mem : Memory} {ctx : Word}
    {xmms₁ xmms₂ : X86.Xmms} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env}
    {e : Edge VReg} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptMulti dead remap f' l b}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts) (hxmSz : xmms₂.size = 16)
    (henv : EnvEq dead ρ σ) (havE : ∀ u ∈ e.args, u ∉ dead)
    (hclk : decide (remap e.target ≤ fr'.label) = decide (e.target ≤ fr.label))
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hte : Xv.takeEdge f { mem, ctx, xmms := xmms₁, stack := fr :: rest } fr rest ρ e = .next s₁' c) :
    ∃ s₂', Xv.takeEdge f' { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } fr' rest' σ (mapEdge remap e) = .next s₂' c ∧
      StateRel q s₁' s₂' := by
  unfold Xv.takeEdge at hte ⊢
  cases hr : readAll ρ e.args with
  | none => simp [hr] at hte
  | some vals =>
      have hr' : readAll σ e.args = some vals :=
        (readAll_congr henv havE).symm.trans hr
      cases htb : f.blocks[e.target]? with
      | none => simp [hr, htb] at hte
      | some tb =>
          simp only [hr, htb] at hte
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hte
          | some ρ' =>
              simp only [hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              have htb' : ∃ tb', f'.blocks[remap e.target]? = some tb' ∧ tb'.params = tb.params := by
                cases hblks e.target tb htb with
                | same b' hb' hpar _ _ _ _ _ => exact ⟨b', hb', hpar⟩
                | noGuard b' _ hb' hpar _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨b', hb', hpar⟩
                | guarded _ _ _ _ bG _ _ _ hr0 _ hG _ _ _ hpG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                    exact ⟨bG, hr0.symm ▸ hG, hpG⟩
              obtain ⟨tb', htb'', hparEq⟩ := htb'
              obtain ⟨σ', hbp', henv'⟩ := bindParams_congr henv hbp
              have hte' : Xv.takeEdge f' { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } fr' rest' σ (mapEdge remap e) =
                  .next { mem, ctx, xmms := xmms₂, stack := { fr' with label := remap e.target, pos := 0, env := σ' } :: rest' }
                    (decide (e.target ≤ fr.label)) := by
                unfold Xv.takeEdge
                dsimp only [mapEdge]
                rw [hr', htb'']; dsimp only; rw [hparEq, hbp']; dsimp only
                congr 1
              have hfr' : FrameRel q true mem mem ctx
                  { fr with label := e.target, pos := 0, env := ρ' }
                  { fr' with label := remap e.target, pos := 0, env := σ' } := by
                rcases fr with ⟨fn1, l1, p1, e1, d1⟩
                rcases fr' with ⟨fn2, l2, p2, e2, d2⟩
                simp only at hfn hd hfq hfq' ⊢
                subst fn2; subst d2
                exact enter_block_frameRel (q := q) (mem := mem) (ctx := ctx)
                  (fn := fn1) (l := e.target) (b := tb) (ρ := ρ') (σ := σ') (dsts := d1)
                  (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo) (hblks := hblks)
                  hfq hfq' htb henv'
              refine ⟨_, hte', rfl, hxmSz, ?_, hfr', hrest⟩
              intro hhv; simp [hfq, hnv] at hhv

private theorem takeEdge_ne_final (f : Func VReg) (s : Xv.State) (fr : Frame) (rest : List Frame) (ρ : Env) (e : Edge VReg) :
    (∀ v, Xv.takeEdge f s fr rest ρ e ≠ .done v) ∧
    (∀ c, Xv.takeEdge f s fr rest ρ e ≠ .fail c) ∧
    Xv.takeEdge f s fr rest ρ e ≠ .trap := by
  unfold Xv.takeEdge
  cases readAll ρ e.args with
  | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  | some vals =>
      cases f.blocks[e.target]? with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | some tb =>
          dsimp only
          cases Lir.bindParams ρ tb.params vals with
          | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
          | some _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩

private theorem step_notLt_final_term {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hnotLt : ¬ fr.pos < b.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .done v →
      ∃ vs vals, b.term = .ret vs ∧ readAll fr.env vs = some vals ∧ rest = [] ∧ v = (vals, mem)) ∧
    (∀ code, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .fail code → b.term = .fail code) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .trap → b.term = .trap) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).1 v)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).1 v)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp only [Sem.Step.done.injEq] at hs; exact ⟨vs, vals, rfl, hr, rfl, hs.symm⟩
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => simp [ht] at hs
  · intro code hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).2.1 code)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).2.1 code)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp at hs
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail c => simp only [ht, Sem.Step.fail.injEq] at hs; exact congrArg Term.fail hs
    | trap => simp [ht] at hs
  · intro hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).2.2)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).2.2)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp at hs
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => rfl

private theorem step_lt_ne_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hlt : fr.pos < b.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .done v) ∧
    (∀ code, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .fail code) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .trap) := by
  have hopt : ∀ (x : Option (Env × X86.Xmms × Memory)),
      (∀ (v : List Word × Memory), (match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .done v) ∧
      (∀ (c : Sem.Resource), (match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .fail c) ∧
      ((match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .trap) := by
    intro x; cases x with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    | some r => rcases r with ⟨_, _, _⟩; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  by_cases hcall : ∃ g args dsts, b.body[fr.pos]'hlt = .call g args dsts
  · obtain ⟨g, args, dsts, hi⟩ := hcall
    unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi]
    cases hr : readAll fr.env args with
    | none =>
        simp only [bind, Option.bind_none]
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    | some vals =>
        simp only [bind, Option.bind_some]
        cases Xv.enter q g vals <;>
          exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  · have hnc : ∀ g args dsts, b.body[fr.pos]'hlt ≠ .call g args dsts := fun g args dsts h => hcall ⟨g, args, dsts, h⟩
    rw [step_noncall_eq hf hb hlt hnc]
    exact hopt _

/-- Helper: execute a terminator in a transformed function (`mapTerm remap b.term`),
covering unchanged, `noGuard`, and `guarded` (`bJoin`) blocks uniformly. -/
private theorem term_step_opt {q : VProgram} {f f' : Func VReg} {b b' : Block VReg}
    {mem : Memory} {ctx : Word} {xmms₁ xmms₂ : X86.Xmms}
    {fr fr' : Frame} {rest rest' : List Frame} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptMulti dead remap f' l b}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts) (hxmSz : xmms₂.size = 16)
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
    (hterm : b'.term = mapTerm remap b.term)
    (havT : ∀ u ∈ b.term.uses, u ∉ dead) (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
    (henv : EnvEq dead fr.env fr'.env)
    (hclk : ∀ t, decide (remap t ≤ fr'.label) = decide (t ≤ fr.label))
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hs : Xv.step q { mem, ctx, xmms := xmms₁, stack := fr :: rest } = .next s₁' c) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } c.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  unfold Xv.step at hs; simp only [hfq, hb, hnotLt, ↓reduceDIte] at hs
  cases ht : b.term with
  | jmp e =>
      simp only [ht] at hs
      have havEdge : ∀ u ∈ e.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
      obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
        hfq hfq' hfn hd hxmSz henv havEdge (hclk e.target) hrest hs
      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
      unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm]; exact hte'
  | jcc p pargs defs cond t e =>
      simp only [ht] at hs
      cases hj : execJcc p pargs defs cond fr.env mem ctx with
      | none => simp [hj] at hs
      | some res =>
          rcases res with ⟨ρ₁, mem₁', taken⟩
          simp only [hj] at hs
          have havP : ∀ u ∈ (Term.jcc p pargs defs cond ⟨0, []⟩ ⟨0, []⟩).uses, u ∉ dead := fun u hu =>
            havT u (by simpa [ht, Term.uses] using hu)
          obtain ⟨σ₁, hj', henv'⟩ := execJcc_congr henv havP hj
          cases taken with
          | true =>
              simp only [↓reduceIte] at hs
              have havEdge : ∀ u ∈ t.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
              obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
                hfq hfq' hfn hd hxmSz henv' havEdge (hclk t.target)
                (stackRel_false_mem_irrel hrest) hs
              refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
              unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm, hj', ↓reduceIte]; exact hte'
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have havEdge : ∀ u ∈ e.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
              obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
                hfq hfq' hfn hd hxmSz henv' havEdge (hclk e.target)
                (stackRel_false_mem_irrel hrest) hs
              refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
              unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm, hj', Bool.false_eq_true, ↓reduceIte]; exact hte'
  | ret vs =>
      simp only [ht] at hs
      cases hr : readAll fr.env vs with
      | none => simp [hr] at hs
      | some vals =>
          have hr' : readAll fr'.env vs = some vals :=
            (readAll_congr henv fun u hu => havT u (by simp [ht, Term.uses, hu])).symm.trans hr
          simp only [hr] at hs
          cases rest with
          | nil => simp at hs
          | cons cl rs =>
              cases rest' with
              | nil => cases hrest
              | cons cl' rs' =>
                  cases hrest with
                  | cons hcl hrs =>
                      cases hbp : Lir.bindParams cl.env cl.dsts vals with
                      | none => simp [hbp] at hs
                      | some ρc =>
                          simp only [hbp, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨σc, hbp', hcl'⟩ := resume_caller_rel (mem := mem) hcl hbp
                          refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := { cl' with env := σc, dsts := [] } :: rs' },
                            Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcl', hrs⟩
                          unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr', hbp']
  | tail g args =>
      simp only [ht] at hs
      cases hr : readAll fr.env args with
      | none => simp [hr] at hs
      | some vals =>
          have hr' : readAll fr'.env args = some vals :=
            (readAll_congr henv fun u hu => havT u (by simp [ht, Term.uses, hu])).symm.trans hr
          simp only [hr, bind, Option.bind_some] at hs
          cases he : Xv.enter q g vals with
          | none => simp [he] at hs
          | some callee =>
              simp only [he, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨he', hcal⟩ := enter_rel mem ctx he
              refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := callee :: rest' },
                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
              unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr', he']
  | fail _ => simp [ht] at hs
  | trap => simp [ht] at hs

/-- Helper: execute a single non-slice instruction in lockstep inside a transformed function. -/
private theorem inst_step_opt {q : VProgram} {f f' : Func VReg} {b b' : Block VReg}
    {mem : Memory} {ctx : Word} {xmms₁ xmms₂ : X86.Xmms}
    {fr fr' : Frame} {rest rest' : List Frame} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hlt : fr.pos < b.body.size) (hlt' : fr'.pos < b'.body.size)
    (hiEq : b'.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt)
    (havI : ∀ u ∈ (b.body[fr.pos]'hlt).uses, u ∉ dead)
    (hxmSz : xmms₂.size = 16) (henv : EnvEq dead fr.env fr'.env)
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hpostCall : ∀ g args dsts, b.body[fr.pos]'hlt = .call g args dsts →
      FrameRel q false mem mem ctx { fr with pos := fr.pos + 1, dsts } { fr' with pos := fr'.pos + 1, dsts })
    (hpostInst : ∀ ρ₁ σ₁ mem₁', EnvEq dead ρ₁ σ₁ →
      FrameRel q true mem₁' mem₁' ctx { fr with pos := fr.pos + 1, env := ρ₁ } { fr' with pos := fr'.pos + 1, env := σ₁ })
    (hs : Xv.step q { mem, ctx, xmms := xmms₁, stack := fr :: rest } = .next s₁' c) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } c.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  by_cases hcall : ∃ g args dsts, b.body[fr.pos]'hlt = .call g args dsts
  · obtain ⟨g, args, dsts, hi⟩ := hcall
    unfold Xv.step at hs; simp only [hfq, hb, hlt, ↓reduceDIte, hi] at hs
    cases hr : readAll fr.env args with
    | none => simp [hr] at hs
    | some vals =>
        have hr' : readAll fr'.env args = some vals :=
          (readAll_congr henv fun u hu => havI u (by simp [hi, Inst.uses, hu])).symm.trans hr
        simp only [hr, bind, Option.bind_some] at hs
        cases he : Xv.enter q g vals with
        | none => simp [he] at hs
        | some callee =>
            simp only [he, Sem.Step.next.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨he', hcal⟩ := enter_rel mem ctx he
            refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := callee :: { fr' with pos := fr'.pos + 1, dsts } :: rest' },
              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
              ListRel.cons (hpostCall g args dsts hi) hrest⟩
            unfold Xv.step; simp [hfq', hb', hlt', hiEq, hi, hr', he']
  · have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
    have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
      have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
    rw [step_noncall_eq hfq hb hlt hnc] at hs
    cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem ctx (ExternSpec.defaultEnv q.externs) with
    | none => simp [hx] at hs
    | some res =>
        rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
        simp only [hx, Sem.Step.next.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨hex, _⟩ := execXmm_to_exec hnvI hx
        obtain ⟨σ₁, hex', henv'⟩ := inst_exec_congr henv havI hex
        have hx2 := execXmm_of_exec' (xmms := xmms₂) hex'
        refine ⟨{ mem := mem₁', ctx, xmms := xmmAfter (b.body[fr.pos]'hlt) xmms₂,
                  stack := { fr' with pos := fr'.pos + 1, env := σ₁ } :: rest' },
          Sem.Star.single ?_, rfl, xmmAfter_size _ hxmSz,
          (fun hhv => by simp [hfq, hnv] at hhv), hpostInst ρ₁ σ₁ mem₁' henv',
          stackRel_false_mem_irrel hrest⟩
        rw [step_noncall_eq hfq' hb' hlt' (fun g a d h => hnc g a d (hiEq.symm.trans h)), hiEq, optProgram_externs, hx2]

private theorem optProgram_lockstep_next (q : VProgram) :
    ∀ {s₁ s₂ s₁' c}, StateRel q s₁ s₂ → Xv.step q s₁ = .next s₁' c →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ c.toNat s₂' ∧ StateRel q s₁' s₂' := by
  intro s₁ s₂ s₁' c hrel hs
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
  simp only at hctx hxmSz hxm hstk; subst ctx₂
  cases stack₁ with
  | nil => simp [Xv.step] at hs
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hd, f, f', hfq, hfq', hcase⟩ := hfr
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
          · -- Unchanged function
            have hmeq := hmeq rfl; subst hmeq
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · by_cases hcall : ∃ g args dsts, blk.body[fr.pos]'hlt = .call g args dsts
                  · obtain ⟨g, args, dsts, hi⟩ := hcall
                    unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte, hi] at hs
                    cases hr : readAll fr.env args with
                    | none => simp [hr] at hs
                    | some vals =>
                        simp only [hr, bind, Option.bind_some] at hs
                        cases he : Xv.enter q g vals with
                        | none => simp [he] at hs
                        | some callee =>
                            simp only [he, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨he', hcal⟩ := enter_rel mem₁ ctx₁ he
                            refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                      stack := callee :: { fr with pos := fr.pos + 1, dsts } :: rest' },
                              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                              ListRel.cons ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun hc => nomatch hc⟩⟩ hrest⟩
                            unfold Xv.step; simp [hfq', hbl, hlt, hi, hr, he']
                  · have hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                    rw [step_noncall_eq hfq hbl hlt hnc] at hs
                    by_cases hvec : ∃ vi, blk.body[fr.pos]'hlt = .vec vi
                    · obtain ⟨vi, hi⟩ := hvec
                      have hxmeq : xmms₁ = xmms₂ := hxm (by simp [hfq, funcHasVec_of_vec hbl hlt hi])
                      subst hxmeq
                      rw [hi] at hs; simp only [Inst.execXmm] at hs
                      cases hvx : vi.exec fr.env xmms₁ mem₁ ctx₁ with
                      | none => simp [hvx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hvx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          have hsz' : xmms₁'.size = 16 := execXmm_preserves_size (ext := ExternSpec.ExternEnv.empty) hxmSz (i := .vec vi) hvx
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁',
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, hsz', fun _ => rfl,
                            ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl hlt hnc, hi]; simp [Inst.execXmm, hvx]
                    · have hnvI : ∀ vi, blk.body[fr.pos]'hlt ≠ .vec vi := fun vi h => hvec ⟨vi, h⟩
                      cases hx : (blk.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                      | none => simp [hx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨hex, rfl⟩ := execXmm_to_exec hnvI hx
                          have hx2 := execXmm_of_exec' (xmms := xmms₂) hex
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (blk.body[fr.pos]'hlt) xmms₂,
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, xmmAfter_size _ hxmSz, (fun h => by rw [hxm h]),
                            ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl hlt hnc, optProgram_externs, hx2]
                · unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte] at hs
                  cases ht : blk.term with
                  | jmp e =>
                      simp only [ht] at hs
                      obtain ⟨s₂', hte', hrel'⟩ :=
                        takeEdge_same (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                          (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                          hfq hfq' rfl rfl rfl hxmSz hxm hrest hs
                      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                      unfold Xv.step; simp [hfq', hbl, hlt, ht]; exact hte'
                  | jcc p pargs defs cond t e =>
                      simp only [ht] at hs
                      cases hj : execJcc p pargs defs cond fr.env mem₁ ctx₁ with
                      | none => simp [hj] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, mem₁', taken⟩
                          simp only [hj] at hs
                          obtain ⟨s₂', hte', hrel'⟩ :=
                            takeEdge_same (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                              (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                              hfq hfq' rfl rfl rfl hxmSz hxm (stackRel_false_mem_irrel hrest) hs
                          refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                          unfold Xv.step; simp [hfq', hbl, hlt, ht, hj]; exact hte'
                  | ret vs =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr] at hs
                          cases rest with
                          | nil => simp at hs
                          | cons cl rs =>
                              cases rest' with
                              | nil => cases hrest
                              | cons cl' rs' =>
                                  cases hrest with
                                  | cons hcl hrs =>
                                      cases hbp : Lir.bindParams cl.env cl.dsts vals with
                                      | none => simp [hbp] at hs
                                      | some ρc =>
                                          simp only [hbp, Sem.Step.next.injEq] at hs
                                          obtain ⟨rfl, rfl⟩ := hs
                                          obtain ⟨σc, hbp', hcl'⟩ := resume_caller_rel (mem := mem₁) hcl hbp
                                          refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                                    stack := { cl' with env := σc, dsts := [] } :: rs' },
                                            Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcl', hrs⟩
                                          unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, hbp']
                  | tail g args =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env args with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel mem₁ ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
                              unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, he']
                  | fail _ => simp [ht] at hs
                  | trap => simp [ht] at hs
          · -- Transformed function (`funcHasVec f = false`)
            rcases hbcase with
              ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, hmeq⟩ |
              ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE, hposCase⟩ |
              ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, hposCase⟩
            · -- Case 1: unchanged body, remapped terminator
              have hmeq := hmeq rfl; subst hmeq
              have hb'' : f'.blocks[fr'.label]? = some b' := hl'.symm ▸ hb'
              by_cases hlt : fr.pos < b.body.size
              · have hlt' : fr'.pos < b'.body.size := by rw [hpos, hbd]; exact hlt
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                  (by simp [hbd, hpos]) (havB _ (Array.mem_toList_iff.2 (Array.getElem_mem hlt)))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, (by dsimp only; omega), henv, fun hc => nomatch hc⟩⟩⟩)
                  (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, (by dsimp only; omega), henv', fun _ => rfl⟩⟩⟩) hs
              · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                  (hblks := hblks) hfq hfq' hfn hd hxmSz hb hb'' hlt (by rw [hpos, hbd]; exact hlt)
                  ht havT havE henv (fun t => hl'.symm ▸ hmo t fr.label) hrest hs
            · -- Case 2: unguarded in-place vectorization
              have hb'' : f'.blocks[fr'.label]? = some b' := hl'.symm ▸ hb'
              have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                have := congrArg List.length h2; simpa [List.length_append, List.length_map, Nat.add_assoc] using this
              rcases hposCase with ⟨hltP, _, hpos, henv, hmeq⟩ | ⟨_, hgeP, hltS, hpos, ρ₀, henv₀, hexTake⟩ | ⟨hgeE, hpos, henv, hmeq⟩
              · -- 2a: prefix
                have hltP' := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                have hlt : fr.pos < b.body.size := by omega
                have hlt' : fr'.pos < b'.body.size := by omega
                have hi1 : b.body[fr.pos]'hlt = sp.pfx[fr.pos]'hltP' := by
                  have : b.body.toList[fr.pos]'(by simpa using hlt) = sp.pfx[fr.pos]'hltP' := by
                    simp [h1, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                have hi2 : b'.body[fr'.pos]'hlt' = sp.pfx[fr.pos]'hltP' := by
                  have : b'.body.toList[fr'.pos]'(by simpa using hlt') = sp.pfx[fr.pos]'hltP' := by
                    simp [h2, hpos, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                  (hi2.trans hi1.symm) (by rw [hi1]; exact havP _ (List.getElem_mem hltP'))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
                      .inl ⟨(fun hc => nomatch hc), (by dsimp only; omega), (by dsimp only; omega), henv, fun hc => nomatch hc⟩⟩)⟩⟩)
                  (fun ρ₁ σ₁ mem₁' henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
                      if hltNext : fr.pos + 1 < sp.pfx.length then
                        .inl ⟨fun _ => hltNext, (by dsimp only; omega), (by dsimp only; omega), henv', fun _ => rfl⟩
                      else
                        .inr (.inl ⟨rfl, (by dsimp only; omega), (by dsimp only; omega), (by dsimp only; omega), ρ₁, henv',
                          (by dsimp only; have h0 : fr.pos + 1 - sp.pfx.length = 0 := (by omega); simp [h0])⟩)⟩)⟩⟩) hs
              · -- 2b: inside slice (stutter until final step, then fire `sp.vec`)
                have hlt : fr.pos < b.body.size := by omega
                have hkLt : fr.pos - sp.pfx.length < sp.slice.length := by omega
                have hiS : b.body[fr.pos]'hlt = sp.slice[fr.pos - sp.pfx.length]'hkLt := by
                  have h1' : b.body.toList[fr.pos]? = some (sp.slice[fr.pos - sp.pfx.length]'hkLt) := by
                    rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                        List.getElem?_eq_getElem hkLt]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h =>
                  no_call_in_validated_slice hval _ (List.getElem_mem hkLt) g vs rs (hiS.symm.trans h)
                have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
                  have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
                rw [step_noncall_eq hfq hb hlt hnc] at hs
                cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hex1, _⟩ := execXmm_to_exec hnvI hx
                    rw [hiS] at hex1
                    have hex1' := exec_to_empty (no_extern_in_validated_slice hval _ (List.getElem_mem hkLt)) hex1
                    have hexNext := execSeq_take_succ hkLt hexTake hex1'
                    by_cases hlast : fr.pos + 1 < sp.pfx.length + sp.slice.length
                    · -- Non-final slice step: target stutters (0 steps)
                      have hsub : fr.pos + 1 - sp.pfx.length = (fr.pos - sp.pfx.length) + 1 := by omega
                      refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                        Sem.Star.refl _, rfl, hxmSz, (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
                            .inr (.inl ⟨rfl, (by dsimp only; omega), hlast, hpos, ρ₀, henv₀, hsub.symm ▸ hexNext⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
                    · -- Final slice step: target executes entire `sp.vec` in 0 clock ticks!
                      have hfull : sp.slice.take (fr.pos - sp.pfx.length + 1) = sp.slice :=
                        List.take_of_length_le (by omega)
                      rw [hfull] at hexNext
                      obtain ⟨dstP, srcP, _, _, _, hvecFn⟩ :=
                        validateMultiSlice_sound hval hds havD havSr hxmSz henv₀ hexNext
                      obtain ⟨xmms₂', hvecEx, hxmSz', henvEnd⟩ := hvecFn (.inl rfl)
                      have hbodyDrop : b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++
                          b'.body.toList.drop (sp.pfx.length + sp.vec.length) := by
                        rw [h2]; congr 1
                        rw [List.drop_append_of_le_length (by simp)]
                        have hlenEq : (sp.pfx ++ sp.vec.map Inst.vec).length = sp.pfx.length + sp.vec.length := by simp
                        rw [← hlenEq]; simp
                      have hstar := star_vecSeq (rest := rest') hfq' hb'' sp.pfx.length sp.pfx fr'.env fr'.env xmms₂ xmms₂' mem₂ mem₁'
                        hbodyDrop rfl hvecEx
                      have hfrEq : { fr' with pos := sp.pfx.length, env := fr'.env } = fr' := by
                        cases fr'; simp only at hpos; subst hpos; rfl
                      rw [hfrEq] at hstar
                      refine ⟨_, hstar, rfl, hxmSz', (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
                            .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
              · -- 2c: suffix & terminator
                have hmeq := hmeq rfl; subst hmeq
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < b'.body.size := by omega
                  have hsIdx : fr.pos - (sp.pfx.length + sp.slice.length) < sp.sfx.length := by omega
                  have hi1 : b.body[fr.pos]'hlt = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h1' : b.body.toList[fr.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h1, List.getElem?_append_right (by simp; omega), List.length_append, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                  have hi2 : b'.body[fr'.pos]'hlt' = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h2' : b'.body.toList[fr'.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h2, List.getElem?_append_right (by simp; omega)]
                      have : fr'.pos - (sp.pfx ++ sp.vec.map Inst.vec).length = fr.pos - (sp.pfx.length + sp.slice.length) := by
                        simp; omega
                      rw [this, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt', Option.some.injEq] at h2'; exact h2'
                  exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                    (hi2.trans hi1.symm) (by rw [hi1]; exact havS _ (List.getElem_mem hsIdx))
                    hxmSz henv hrest
                    (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
                        .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henv, fun hc => nomatch hc⟩)⟩)⟩⟩)
                    (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havS, havT, havE,
                        .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henv', fun _ => rfl⟩)⟩)⟩⟩) hs
                · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                    (hblks := hblks) hfq hfq' hfn hd hxmSz hb hb'' hlt (by omega)
                    ht havT havE henv (fun t => hl'.symm ▸ hmo t fr.label) hrest hs
            · -- Case 3: guarded 4-block split (`bGuard -> {bFast, bSlow} -> bJoin`)
              have ⟨hr0, hrJ, hG, hF, hS, hJ, hpG, hpF, hpS, hpJ,
                h1, h2G, h2F, h2S, h2J, htG, htF, htS, htJ, hlen, hval, hds, ht1, ht2, ht3, h12, h13, h23,
                havP, havD, havSr, havS, havT, havE⟩ := hgb
              have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hszG : bG.body.size = sp.pfx.length + 3 := by
                have := congrArg List.length h2G; simpa [List.length_append, guardInsts] using this
              have hszF : bF.body.size = sp.vec.length := by
                have := congrArg List.length h2F; simpa [List.length_map] using this
              have hszS : bS.body.size = sp.slice.length := by
                have := congrArg List.length h2S; simpa using this
              have hszJ : bJ.body.size = sp.sfx.length := by
                have := congrArg List.length h2J; simpa using this
              rcases hposCase with ⟨hltP, _, hl', hpos, henv, hmeq⟩ |
                ⟨_, hgeP, hltS, hl', hpos, ρ₀, henv₀, hexTake⟩ |
                ⟨hgeE, hl', hpos, henv, hmeq⟩
              · -- 3a: prefix inside `bGuard`
                have hltP' := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                have hbG' : f'.blocks[fr'.label]? = some bG := hl'.symm ▸ hG
                have hlt : fr.pos < b.body.size := by omega
                have hlt' : fr'.pos < bG.body.size := by omega
                have hi1 : b.body[fr.pos]'hlt = sp.pfx[fr.pos]'hltP' := by
                  have : b.body.toList[fr.pos]'(by simpa using hlt) = sp.pfx[fr.pos]'hltP' := by
                    simp [h1, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                have hi2 : bG.body[fr'.pos]'hlt' = sp.pfx[fr.pos]'hltP' := by
                  have : bG.body.toList[fr'.pos]'(by simpa using hlt') = sp.pfx[fr.pos]'hltP' := by
                    simp [h2G, hpos, List.getElem_append_left hltP']
                  simpa using this
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hbG' hlt hlt'
                  (hi2.trans hi1.symm) (by rw [hi1]; exact havP _ (List.getElem_mem hltP'))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                      .inl ⟨(fun hc => nomatch hc), (by dsimp only; omega), hl', (by dsimp only; omega), henv, (fun hc => nomatch hc)⟩⟩)⟩⟩)
                  (fun ρ₁ σ₁ mem₁' henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                      if hltNext : fr.pos + 1 < sp.pfx.length then
                        .inl ⟨fun _ => hltNext, (by dsimp only; omega), hl', (by dsimp only; omega), henv', fun _ => rfl⟩
                      else
                        .inr (.inl ⟨rfl, (by dsimp only; omega), (by dsimp only; omega), hl', (by dsimp only; omega), ρ₁, henv',
                          (by dsimp only; have h0 : fr.pos + 1 - sp.pfx.length = 0 := (by omega); simp [h0])⟩)⟩)⟩⟩) hs
              · -- 3b: inside slice (stutter, then fire guard + fast/slow + join in 0 clock ticks!)
                have hlt : fr.pos < b.body.size := by omega
                have hkLt : fr.pos - sp.pfx.length < sp.slice.length := by omega
                have hiS : b.body[fr.pos]'hlt = sp.slice[fr.pos - sp.pfx.length]'hkLt := by
                  have h1' : b.body.toList[fr.pos]? = some (sp.slice[fr.pos - sp.pfx.length]'hkLt) := by
                    rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                        List.getElem?_eq_getElem hkLt]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h =>
                  no_call_in_validated_slice hval _ (List.getElem_mem hkLt) g vs rs (hiS.symm.trans h)
                have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
                  have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
                rw [step_noncall_eq hfq hb hlt hnc] at hs
                cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hex1, _⟩ := execXmm_to_exec hnvI hx
                    rw [hiS] at hex1
                    have hex1' := exec_to_empty (no_extern_in_validated_slice hval _ (List.getElem_mem hkLt)) hex1
                    have hexNext := execSeq_take_succ hkLt hexTake hex1'
                    by_cases hlast : fr.pos + 1 < sp.pfx.length + sp.slice.length
                    · have hsub : fr.pos + 1 - sp.pfx.length = (fr.pos - sp.pfx.length) + 1 := by omega
                      refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                        Sem.Star.refl _, rfl, hxmSz, (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                            .inr (.inl ⟨rfl, (by dsimp only; omega), hlast, hl', hpos, ρ₀, henv₀, hsub.symm ▸ hexNext⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
                    · -- Final slice step: execute `guardInsts`, `guardTerm`, `bFast`/`bSlow`, `.jmp bJoin`!
                      have hfull : sp.slice.take (fr.pos - sp.pfx.length + 1) = sp.slice :=
                        List.take_of_length_le (by omega)
                      rw [hfull] at hexNext
                      obtain ⟨hokL, hsrcPos⟩ := validateMultiSlice_srcPos hval
                      obtain ⟨dstP, srcP, hdstρ, hdstσ, hsrcBoth, hvecFn⟩ :=
                        validateMultiSlice_sound hval hds havD havSr hxmSz henv₀ hexNext
                      obtain ⟨_, hsrcσ⟩ := hsrcBoth hsrcPos
                      -- Step 1: Execute `guardInsts` (3 steps in `bGuard`, 0 clock ticks)
                      let dstEnd := dstP + X86.signExtend32 sp.layout.guardDstEndAmode.disp.toUInt32
                      let srcStart := srcP + X86.signExtend32 sp.layout.guardSrcStartAmode.disp.toUInt32
                      let ρg := ((fr'.env.insert t1 dstEnd).insert t2 srcStart).insert t3 (dstEnd - srcStart)
                      have hguardEx : execSeq fr'.env mem₂ ctx₁ (guardInsts sp.layout t1 t2 t3) = some (ρg, mem₂) :=
                        guardInsts_exec hdstσ hsrcσ (fun h => havSr hsrcPos t1 h ht1) h12
                      have hbG' : f'.blocks[fr'.label]? = some bG := hl'.symm ▸ hG
                      have hGdrop : bG.body.toList = sp.pfx ++ guardInsts sp.layout t1 t2 t3 ++
                          bG.body.toList.drop (sp.pfx.length + (guardInsts sp.layout t1 t2 t3).length) := by
                        rw [h2G]; simp [guardInsts]
                      have hGnc : ∀ i ∈ guardInsts sp.layout t1 t2 t3, ∀ g a d, i ≠ .call g a d := by
                        intro i hi; simp only [guardInsts, List.mem_cons, List.not_mem_nil, or_false] at hi
                        rcases hi with rfl | rfl | rfl <;> (intro _ _ _ h; cases h)
                      obtain ⟨xmmsG, hxmSzG, hstarG⟩ :=
                        star_execSeq (rest := rest') hfq' hbG' sp.pfx.length sp.pfx fr'.env ρg xmms₂ mem₂ mem₂
                          hxmSz hGdrop rfl hGnc hguardEx
                      have hfrEq : { fr' with pos := sp.pfx.length, env := fr'.env } = fr' := by
                        cases fr'; simp only at hpos; subst hpos; rfl
                      rw [hfrEq] at hstarG
                      have henvG : EnvEq dead ρ₀ ρg := by
                        intro u hu
                        have hu1 : t1 ≠ u := fun h => hu (h ▸ ht1)
                        have hu2 : t2 ≠ u := fun h => hu (h ▸ ht2)
                        have hu3 : t3 ≠ u := fun h => hu (h ▸ ht3)
                        rw [env_insert_ne hu3, env_insert_ne hu2, env_insert_ne hu1]
                        exact henv₀ u hu
                      -- Step 2: Execute `guardTerm` (1 step, 0 clock ticks since `l+1 > l` and `l+2 > l`)
                      have hjcc := guardTerm_exec (L := sp.layout) (t3 := t3) (ρ := ρg) (mem := mem₂) (ctx := ctx₁)
                        (diff := dstEnd - srcStart) hokL hsrcPos (by simp [ρg])
                      have hnotLtG : ¬ (sp.pfx.length + (guardInsts sp.layout t1 t2 t3).length < bG.body.size) := by
                        simp [guardInsts, hszG]
                      by_cases hguardPass : sp.layout.dstSpan + sp.layout.srcSpan - 1 ≤ (dstEnd - srcStart).toNat
                      · -- Fast path: jump to `bFast` (`l + 1`), execute `sp.vec`, jump to `bJoin` (`l + 3`)
                        have hstepJcc : Xv.step (optProgram q)
                            { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                              stack := { fr' with pos := sp.pfx.length + (guardInsts sp.layout t1 t2 t3).length, env := ρg } :: rest' } =
                            .next { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                    stack := { fr' with label := fr.label + 1, pos := 0, env := ρg } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hl', hG, hnotLtG, ↓reduceDIte, htG, guardTerm, hjcc, hguardPass,
                            decide_true, ↓reduceIte, Xv.takeEdge, readAll, List.mapM_nil, pure, hF, hpF,
                            Lir.bindParams]
                          have hclkF : decide (fr.label + 1 ≤ fr.label) = false := by simp
                          rw [hclkF]
                        have hdisj : DstSrcDisjoint sp.layout dstP srcP :=
                          dstSrcDisjoint_of_guard hokL hsrcPos hguardPass
                        obtain ⟨dstP', srcP', hdstρ', _, hsrcBoth', hvecFnG⟩ :=
                          validateMultiSlice_sound hval hds havD havSr hxmSzG henvG hexNext
                        have hdpEq : dstP' = dstP := by rw [hdstρ] at hdstρ'; cases hdstρ'; rfl
                        have hspEq : srcP' = srcP := by
                          have h1 := (hsrcBoth hsrcPos).1; have h2 := (hsrcBoth' hsrcPos).1
                          rw [h1] at h2; cases h2; rfl
                        subst hdpEq; subst hspEq
                        obtain ⟨xmmsF, hvecEx, hxmSzF, henvEnd⟩ := hvecFnG (.inr hdisj)
                        have hFdrop : bF.body.toList = [] ++ sp.vec.map Inst.vec ++
                            bF.body.toList.drop (([] : List (Inst VReg)).length + sp.vec.length) := by
                          rw [h2F]; simp
                        have hstarF := star_vecSeq (fr := { fr' with label := fr.label + 1, pos := 0, env := ρg }) (rest := rest')
                          hfq' hF 0 [] ρg ρg xmmsG xmmsF mem₂ mem₁' hFdrop rfl hvecEx
                        have hnotLtF : ¬ (0 + sp.vec.length < bF.body.size) := by omega
                        have hstepJmpF : Xv.step (optProgram q)
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                              stack := { fr' with label := fr.label + 1, pos := 0 + sp.vec.length, env := ρg } :: rest' } =
                            .next { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                                    stack := { fr' with label := fr.label + 3, pos := 0, env := ρg } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hF, hnotLtF, ↓reduceDIte, htF, Xv.takeEdge, readAll,
                            List.mapM_nil, pure, hJ, hpJ, Lir.bindParams]
                          have hclkJ : decide (fr.label + 3 ≤ fr.label + 1) = false := by simp
                          rw [hclkJ]
                        have hstarAll : Sem.Star (Xv.step (optProgram q))
                            { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                              stack := { fr' with label := fr.label + 3, pos := 0, env := ρg } :: rest' } :=
                          hstarG.trans (Sem.Star.free hstepJcc (hstarF.trans (Sem.Star.single hstepJmpF)))
                        refine ⟨_, hstarAll, rfl, hxmSzF, (fun hhv => by simp [hfq, hnv] at hhv),
                          ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                              .inr (.inr ⟨(by dsimp only; omega), rfl, (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
                      · -- Slow path: jump to `bSlow` (`l + 2`), execute `sp.slice`, jump to `bJoin` (`l + 3`)
                        have hstepJcc : Xv.step (optProgram q)
                            { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                              stack := { fr' with pos := sp.pfx.length + (guardInsts sp.layout t1 t2 t3).length, env := ρg } :: rest' } =
                            .next { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                    stack := { fr' with label := fr.label + 2, pos := 0, env := ρg } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hl', hG, hnotLtG, ↓reduceDIte, htG, guardTerm, hjcc, hguardPass,
                            decide_false, Bool.false_eq_true, ↓reduceIte, Xv.takeEdge, readAll, List.mapM_nil,
                            pure, hS, hpS, Lir.bindParams]
                          have hclkS : decide (fr.label + 2 ≤ fr.label) = false := by simp
                          rw [hclkS]
                        obtain ⟨σEnd, hslowEx, henvEnd⟩ :=
                          execSeq_slow_congr hval havD havSr henvG hexNext
                        have hSdrop : bS.body.toList = [] ++ sp.slice ++
                            bS.body.toList.drop (([] : List (Inst VReg)).length + sp.slice.length) := by
                          rw [h2S]; simp
                        obtain ⟨xmmsS, hxmSzS, hstarS⟩ :=
                          star_execSeq (fr := { fr' with label := fr.label + 2, pos := 0, env := ρg }) (rest := rest')
                            hfq' hS 0 [] ρg σEnd xmmsG mem₂ mem₁' hxmSzG hSdrop rfl
                            (no_call_in_validated_slice hval) hslowEx
                        have hnotLtS : ¬ (0 + sp.slice.length < bS.body.size) := by omega
                        have hstepJmpS : Xv.step (optProgram q)
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                              stack := { fr' with label := fr.label + 2, pos := 0 + sp.slice.length, env := σEnd } :: rest' } =
                            .next { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                                    stack := { fr' with label := fr.label + 3, pos := 0, env := σEnd } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hS, hnotLtS, ↓reduceDIte, htS, Xv.takeEdge, readAll,
                            List.mapM_nil, pure, hJ, hpJ, Lir.bindParams]
                          have hclkJ : decide (fr.label + 3 ≤ fr.label + 2) = false := by simp
                          rw [hclkJ]
                        have hstarAll : Sem.Star (Xv.step (optProgram q))
                            { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                              stack := { fr' with label := fr.label + 3, pos := 0, env := σEnd } :: rest' } :=
                          hstarG.trans (Sem.Star.free hstepJcc (hstarS.trans (Sem.Star.single hstepJmpS)))
                        refine ⟨_, hstarAll, rfl, hxmSzS, (fun hhv => by simp [hfq, hnv] at hhv),
                          ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                              .inr (.inr ⟨(by dsimp only; omega), rfl, (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
              · -- 3c: suffix & terminator inside `bJoin` (`l + 3`)
                have hmeq := hmeq rfl; subst hmeq
                have hbJ' : f'.blocks[fr'.label]? = some bJ := hl'.symm ▸ hJ
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < bJ.body.size := by omega
                  have hsIdx : fr.pos - (sp.pfx.length + sp.slice.length) < sp.sfx.length := by omega
                  have hi1 : b.body[fr.pos]'hlt = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h1' : b.body.toList[fr.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h1, List.getElem?_append_right (by simp; omega), List.length_append, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                  have hi2 : bJ.body[fr'.pos]'hlt' = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have : bJ.body.toList[fr'.pos]'(by simpa using hlt') = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                      simp [h2J, hpos]
                    simpa using this
                  exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hbJ' hlt hlt'
                    (hi2.trans hi1.symm) (by rw [hi1]; exact havS _ (List.getElem_mem hsIdx))
                    hxmSz henv hrest
                    (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                        .inr (.inr ⟨(by dsimp only; omega), hl', (by dsimp only; omega), henv, fun hc => nomatch hc⟩)⟩)⟩⟩)
                    (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                        .inr (.inr ⟨(by dsimp only; omega), hl', (by dsimp only; omega), henv', fun _ => rfl⟩)⟩)⟩⟩) hs
                · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                    (hblks := hblks) hfq hfq' hfn hd hxmSz hb hbJ' hlt (by omega)
                    htJ havT havE henv (fun t => hl'.symm ▸ hrJ t) hrest hs

private theorem optProgram_lockstep_final (q : VProgram) :
    ∀ {s₁ s₂ r}, StateRel q s₁ s₂ → Sem.Final (Xv.step q s₁) r → r ≠ .stuck →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ 0 s₂' ∧ Sem.Final (Xv.step (optProgram q) s₂') r := by
  intro s₁ s₂ r hrel hf hr
  generalize hs : Xv.step q s₁ = st at hf
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
  simp only at hctx hxmSz hxm hstk; subst ctx₂
  have hnotStuck : st ≠ .stuck := by cases hf with | stuck => exact absurd rfl hr | done => simp | fail => simp | trap => simp
  cases stack₁ with
  | nil => simp [Xv.step] at hs; exact absurd hs.symm hnotStuck
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hd, f, f', hfq, hfq', hcase⟩ := hfr
          have hblockDone : ∀ (b b' : Block VReg) (remap : Label → Label)
              (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
              (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
              (hterm : b'.term = mapTerm remap b.term)
              (hretEq : ∀ vs vals, b.term = .ret vs → readAll fr.env vs = some vals → readAll fr'.env vs = some vals)
              (hmeq : mem₁ = mem₂),
              ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0 s₂' ∧
                Sem.Final (Xv.step (optProgram q) s₂') r := by
            intro b b' remap hb hb' hnotLt hnotLt' hterm hretEq hmeq
            subst hmeq
            have hft := step_notLt_final_term (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hnotLt
            cases hf with
            | stuck => exact absurd rfl hr
            | done =>
                rename_i v
                obtain ⟨vs, vals, ht, hr0, hrestNil, rfl⟩ := hft.1 v hs
                subst hrestNil; cases hrest
                have hr' := hretEq vs vals ht hr0
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr']
                exact ⟨_, .refl _, hst2 ▸ .done⟩
            | fail =>
                rename_i code
                have ht := hft.2.1 code hs
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .fail code := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm]
                exact ⟨_, .refl _, hst2 ▸ .fail⟩
            | trap =>
                have ht := hft.2.2 hs
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .trap := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm]
                exact ⟨_, .refl _, hst2 ▸ .trap⟩
          have hltImpossible : ∀ (b : Block VReg), f.blocks[fr.label]? = some b → fr.pos < b.body.size → False := by
            intro b hb hlt
            have hne := step_lt_ne_final (rest := rest) (ctx := ctx₁) (xmms := xmms₁) (mem := mem₁) hfq hb hlt
            cases hf with
            | stuck => exact absurd rfl hr
            | done => exact hne.1 _ hs
            | fail => exact hne.2.1 _ hs
            | trap => exact hne.2.2 hs
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
          · have hmeq := hmeq rfl
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs; exact absurd hs.symm hnotStuck
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · exact False.elim (hltImpossible blk hbl hlt)
                · exact hblockDone blk blk id hbl hbl hlt hlt (mapTerm_id _).symm (fun _ _ _ h => h) hmeq
          · rcases hbcase with
              ⟨b', hb', hl', _, hbd, ht, _, havT, _, hpos, henv, hmeq⟩ |
              ⟨b', sp, hb', hl', _, ht, h1, h2, _, _, _, _, _, _, _, havT, _, hposCase⟩ |
              ⟨sp, _, _, _, _, _, _, bJ, hgb, hposCase⟩
            · by_cases hlt : fr.pos < b.body.size
              · exact False.elim (hltImpossible b hb hlt)
              · exact hblockDone b b' remap hb (hl'.symm ▸ hb') hlt (by rw [hpos, hbd]; exact hlt) ht
                  (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                  (hmeq rfl)
            · have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                have := congrArg List.length h2; simpa [List.length_append, List.length_map, Nat.add_assoc] using this
              rcases hposCase with ⟨hltP, _, _, _, _⟩ | ⟨_, _, hltS, _, _, _, _⟩ | ⟨hgeE, hpos, henv, hmeq⟩
              · exact False.elim (hltImpossible b hb (by have := hltP rfl; omega))
              · exact False.elim (hltImpossible b hb (by omega))
              · by_cases hlt : fr.pos < b.body.size
                · exact False.elim (hltImpossible b hb hlt)
                · exact hblockDone b b' remap hb (hl'.symm ▸ hb') hlt (by omega) ht
                    (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)
            · have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length hgb.h1; simpa [List.length_append, Nat.add_assoc] using this
              have hszJ : bJ.body.size = sp.sfx.length := by
                have := congrArg List.length hgb.h2J; simpa using this
              rcases hposCase with ⟨hltP, _, _, _, _, _⟩ | ⟨_, _, hltS, _, _, _, _, _⟩ | ⟨hgeE, hl', hpos, henv, hmeq⟩
              · exact False.elim (hltImpossible b hb (by have := hltP rfl; omega))
              · exact False.elim (hltImpossible b hb (by omega))
              · by_cases hlt : fr.pos < b.body.size
                · exact False.elim (hltImpossible b hb hlt)
                · exact hblockDone b bJ remap hb (hl'.symm ▸ hgb.hJ) hlt (by omega) hgb.htJ
                    (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => hgb.havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)

private theorem optProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := optProgram_lockstep_next q
  final := optProgram_lockstep_final q

/-! ## 5. Public capstone theorems -/

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  cases funcOptMulti_of_optFunc f with
  | same h => rw [h]; exact ⟨rfl, rfl, rfl⟩
  | opt h1 h2 h3 _ _ _ _ _ _ _ => exact ⟨h1, h2, h3⟩

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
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
      obtain ⟨he', hrel⟩ := enter_rel mem ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep q).sim hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi')

end IxCC.Xv.Select.Proof.RegSimdMulti
