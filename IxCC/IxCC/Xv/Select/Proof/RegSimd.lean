import IxCC.Xv.Select.Proof.RegSimdVal
import IxCC.Xv.Select.Proof.XvSteps
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.XvRow
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Whole-Program Lock-Step Simulation for Register-Resident 128-bit SSE2 SLP

Proves `optFunc_spec`, `optProgram_eval_eq`, and `optProgram_sim` (`Sem.Sim Eq id`)
on top of `validateVecSlice_sound` (`RegSimdVal`).
-/

namespace IxCC.Xv.Select.Proof.RegSimd

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecByte vecLane32 pack4U32 vecAdd32 vecSub32 vecShl32 vecShr32 vecShuf32)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.RegSimd

/-! ## 8. Environment congruence & whole-program lock-step simulation -/

private theorem execVecSeq_star {q : VProgram} {xf : Func VReg} {xb : Block VReg}
    {fr : Frame} {rest : List Frame} {ctx : Word}
    (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb) :
    ∀ (vis : List (VecInst VReg)) (A B : List (Inst VReg)) (fr₀ : Frame) (xmms₀ xmms' : X86.Xmms)
      (mem₀ mem' : Memory) (σ' : Env),
      fr₀.fn = fr.fn → fr₀.label = fr.label → xb.body.toList = A ++ vis.map Inst.vec ++ B → fr₀.pos = A.length →
      execVecSeq fr₀.env xmms₀ mem₀ ctx vis = some (σ', xmms', mem') →
      Sem.Star (Xv.step q) { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr₀ with pos := A.length + vis.length, env := σ' } :: rest }
  | [], A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', _, _, _, hpos, hx => by
      simp only [execVecSeq, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨fn₀, l₀, p₀, e₀, d₀⟩ := fr₀
      simp only at hpos ⊢; subst hpos
      exact .refl _
  | vi :: vis, A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', hfn, hl, hbody, hpos, hx => by
      simp only [execVecSeq, bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨ρ₁, xmms₁, mem₁⟩, h1, hrest⟩ := hx
      have hlt : fr₀.pos < xb.body.size := by
        have := congrArg List.length hbody
        simp only [Array.length_toList, List.length_append, List.length_map, List.length_cons] at this
        omega
      have hget : xb.body[fr₀.pos]'hlt = .vec vi := by
        have h1' : xb.body.toList[fr₀.pos]? = some (.vec vi) := by
          rw [hbody, hpos]; simp
        simpa [Array.getElem?_eq_getElem hlt] using h1'
      have hstep : Xv.step q { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } =
          .next { mem := mem₁, ctx, xmms := xmms₁, stack := { fr₀ with pos := fr₀.pos + 1, env := ρ₁ } :: rest } false := by
        unfold Xv.step
        simp only [hfn, hl, hf, hb, hlt, ↓reduceDIte, hget, Inst.execXmm, h1]
      have htail := execVecSeq_star (rest := rest) hf hb vis (A ++ [.vec vi]) B
        { fr₀ with pos := fr₀.pos + 1, env := ρ₁ } xmms₁ xmms' mem₁ mem' σ' hfn hl
        (by rw [hbody]; simp) (by simp [hpos]) hrest
      have hfrEq : ({ { fr₀ with pos := fr₀.pos + 1, env := ρ₁ } with pos := (A ++ [Inst.vec vi]).length + vis.length, env := σ' } : Frame) =
          { fr₀ with pos := A.length + (vi :: vis).length, env := σ' } := by
        simp; omega
      rw [hfrEq] at htail
      exact Sem.Star.free hstep htail

private theorem readAll_congr {D : List VReg} {ρ σ : Env} {vs : List VReg}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ vs, u ∉ D) :
    readAll ρ vs = readAll σ vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [readAll, List.mapM_cons]
      rw [heq v (hav v (.head _))]
      have htail := ih (fun u hu => hav u (.tail _ hu))
      unfold readAll at htail
      rw [htail]

private theorem bindParams_congr {D : List VReg} {ρ σ ρ' : Env} {ps : List VReg} {vals : List Word}
    (heq : EnvEq D ρ σ) (h : Lir.bindParams ρ ps vals = some ρ') :
    ∃ σ', Lir.bindParams σ ps vals = some σ' ∧ EnvEq D ρ' σ' := by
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

private theorem evalAmode_congr {D : List VReg} {ρ σ : Env} {ctx : Word} {a : Amode VReg}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ a.regs, u ∉ D) :
    evalAmode ρ ctx a = evalAmode σ ctx a := by
  rcases a with ⟨base, index, disp⟩
  cases base with
  | none =>
      cases index with
      | none => rfl
      | some iv =>
          rcases iv with ⟨ix, sc⟩
          have h := heq ix (hav ix (by simp [Amode.regs]))
          simp [evalAmode, h]
  | some bv =>
      cases bv with
      | ctx =>
          cases index with
          | none => rfl
          | some iv =>
              rcases iv with ⟨ix, sc⟩
              have h := heq ix (hav ix (by simp [Amode.regs]))
              simp [evalAmode, h]
      | r br =>
          have hb := heq br (hav br (by cases index <;> simp [Amode.regs]))
          cases index with
          | none => simp [evalAmode, hb]
          | some iv =>
              rcases iv with ⟨ix, sc⟩
              have hi := heq ix (hav ix (by simp [Amode.regs]))
              simp [evalAmode, hb, hi]

private theorem loadValue_congr {D : List VReg} {ρ σ : Env} {p : X86.GPR × VReg}
    (heq : EnvEq D ρ σ) (hp : p.2 ∉ D) :
    loadValue ρ p = loadValue σ p := by
  simp [loadValue, heq p.2 hp]

private theorem readBack_congr {D : List VReg} (core : X86.Core) {ρ σ : Env}
    (heq : EnvEq D ρ σ) (reads : List (VReg × X86.GPR)) :
    EnvEq D (readBack core ρ reads) (readBack core σ reads) := by
  induction reads generalizing ρ σ with
  | nil => exact heq
  | cons r rs ih => exact ih (heq.insert r.1 (core.readReg r.2))

private theorem execBound_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {fl : X86.ByteEval.Flags} {parts : List (X86.Op × List (Bound VReg))}
    (heq : EnvEq D ρ σ)
    (hav : ∀ p ∈ parts, ∀ b ∈ p.2, ∀ u ∈ b.uses, u ∉ D)
    (hx : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧ EnvEq D ρ' σ' := by
  unfold execBound at hx ⊢
  simp only [bind, Option.bind_eq_some_iff] at hx ⊢
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, hrest_hx⟩ := hx
  have hloadsSub : ∀ (pl0 : Placer) (ps : List (X86.Op × List (Bound VReg)))
      (ms ms' : List (X86.Op × List X86.Arg)) (pl' : Placer),
      (∀ p ∈ pl0.loads, p.2 ∉ D) →
      (∀ p ∈ ps, ∀ b ∈ p.2, ∀ u ∈ b.uses, u ∉ D) →
      ps.foldlM placePart (ms, pl0) = some (ms', pl') →
      ∀ p ∈ pl'.loads, p.2 ∉ D := by
    have htake : ∀ {q0 : Placer} {r : X86.GPR} {q1 : Placer}, q0.take = some (r, q1) → q1.loads = q0.loads := by
      intro q0 r q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; rfl
    have huse : ∀ {q0 : Placer} {x : VReg} {r : X86.GPR} {q1 : Placer}, q0.use x = some (r, q1) →
        q1.loads = (r, x) :: q0.loads := by
      intro q0 x r q1 hu
      simp only [Placer.use, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hu
      obtain ⟨⟨r', q'⟩, ht, he⟩ := hu; cases he; simp [htake ht]
    have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer},
        (∀ p ∈ q0.loads, p.2 ∉ D) → (∀ u ∈ am.regs, u ∉ D) →
        q0.amode am = some (m, q1) → ∀ p ∈ q1.loads, p.2 ∉ D := by
      intro q0 am m q1 hq ha h
      rcases am with ⟨base, index, disp⟩
      cases base with
      | none =>
          cases index with
          | none =>
              simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h; exact hq
          | some iv =>
              rcases iv with ⟨ix, sc⟩
              simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨r, q2⟩, hu, ri, _, _, rfl⟩ := h
              intro p hp; rw [huse hu] at hp
              rcases List.mem_cons.1 hp with rfl | hp
              · exact ha ix (by simp [Amode.regs])
              · exact hq p hp
      | some bv =>
          cases bv with
          | ctx =>
              cases index with
              | none =>
                  simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h; exact hq
              | some iv =>
                  rcases iv with ⟨ix, sc⟩
                  simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨r, q2⟩, hu, ri, _, _, rfl⟩ := h
                  intro p hp; rw [huse hu] at hp
                  rcases List.mem_cons.1 hp with rfl | hp
                  · exact ha ix (by simp [Amode.regs])
                  · exact hq p hp
          | r br =>
              cases index with
              | none =>
                  simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨r1, q1'⟩, hu1, _, rfl⟩ := h
                  intro p hp; rw [huse hu1] at hp
                  rcases List.mem_cons.1 hp with rfl | hp
                  · exact ha br (by simp [Amode.regs])
                  · exact hq p hp
              | some iv =>
                  rcases iv with ⟨ix, sc⟩
                  simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨r1, q1'⟩, hu1, ⟨r2, q2'⟩, hu2, ri, _, _, rfl⟩ := h
                  intro p hp; rw [huse hu2] at hp
                  rcases List.mem_cons.1 hp with rfl | hp
                  · exact ha ix (by simp [Amode.regs])
                  · rw [huse hu1] at hp
                    rcases List.mem_cons.1 hp with rfl | hp
                    · exact ha br (by simp [Amode.regs])
                    · exact hq p hp
    have hbnd : ∀ {q0 : Placer} {b : Bound VReg} {a : Option X86.Arg} {q1 : Placer},
        (∀ p ∈ q0.loads, p.2 ∉ D) → (∀ u ∈ b.uses, u ∉ D) →
        q0.bound b = some (a, q1) → ∀ p ∈ q1.loads, p.2 ∉ D := by
      intro q0 b a q1 hq hu h
      cases b with
      | input s arg =>
          cases arg with
          | r x =>
              simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
              obtain ⟨⟨r, q⟩, hu', h'⟩ := h; cases h'; rw [huse hu']
              intro p hp; rcases List.mem_cons.1 hp with rfl | hp
              · exact hu x (by simp [Bound.uses, XArg.regs])
              · exact hq p hp
          | m am =>
              simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
              obtain ⟨⟨m, q⟩, ha', h'⟩ := h; cases h'
              exact ham hq (fun u h' => hu u (by simpa [Bound.uses, XArg.regs] using h')) ha'
          | i w => simp only [Placer.bound, pure, Option.some.injEq] at h; cases h; exact hq
      | memory s am =>
          simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨⟨m, q⟩, ha', h'⟩ := h; cases h'
          exact ham hq (fun u h' => hu u (by simpa [Bound.uses] using h')) ha'
      | output s x =>
          simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨⟨r, q⟩, ht', h'⟩ := h; cases h'; simpa [htake ht'] using hq
      | tied s a x =>
          simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨⟨r, q⟩, hu', h'⟩ := h; cases h'
          intro p hp; rw [huse hu'] at hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hu a (by simp [Bound.uses])
          · exact hq p hp
      | fixedUse i a =>
          simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
          intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · exact hu a (by simp [Bound.uses])
          · exact hq p hp
      | fixedDef i x => simp only [Placer.bound, pure, Option.some.injEq] at h; cases h; exact hq
      | fixedTied i a x =>
          simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
          intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · exact hu a (by simp [Bound.uses])
          · exact hq p hp
    have hbnds : ∀ (bs : List (Bound VReg)) (q0 : Placer) (as : List X86.Arg) (q1 : Placer),
        (∀ p ∈ q0.loads, p.2 ∉ D) → (∀ b ∈ bs, ∀ u ∈ b.uses, u ∉ D) →
        q0.bounds bs = some (as, q1) → ∀ p ∈ q1.loads, p.2 ∉ D := by
      intro bs; induction bs with
      | nil => intro q0 _ q1 hq _ h; simp [Placer.bounds] at h; obtain ⟨_, rfl⟩ := h; exact hq
      | cons b bs ih =>
          intro q0 as q1 hq hu h
          simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨a, qm⟩, h1, ⟨as', q2⟩, h2, _, rfl⟩ := h
          exact ih qm as' q2 (hbnd hq (hu b (.head _)) h1) (fun b' hb' => hu b' (.tail _ hb')) h2
    intro pl0 ps; induction ps generalizing pl0 with
    | nil => intro ms ms' pl' hq _ hf; simp at hf; obtain ⟨_, rfl⟩ := hf; exact hq
    | cons p ps ih =>
        intro ms ms' pl' hq hu hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨⟨ms1, pl1⟩, hp1, hrest⟩ := hf
        simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
        obtain ⟨⟨as, pl1'⟩, hbs, rfl, rfl⟩ := hp1
        exact ih pl1' (ms ++ [(p.1, as)]) ms' pl' (hbnds p.2 pl0 as pl1' hq (hu p (.head _)) hbs) (fun q hq' => hu q (.tail _ hq')) hrest
  have hpl := hloadsSub _ parts [] margs pl (fun _ hp => by simp at hp) hav hfold
  have hvals' : pl.loads.mapM (loadValue σ) = some vals := by
    have hmap : ∀ (ls : List (X86.GPR × VReg)), (∀ p ∈ ls, p.2 ∉ D) →
        ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro h; simp only [List.mapM_cons]
          rw [(loadValue_congr heq (h x (.head _))).symm, ih (fun p hp => h p (.tail _ hp))]
    rw [hmap pl.loads hpl]; exact hvals
  obtain ⟨u, hguard, ⟨core, fl'⟩, hrun, hret⟩ := hrest_hx
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl, rfl⟩ := hret
  exact ⟨readBack core σ pl.reads.reverse,
    ⟨(margs, pl), hfold, vals, hvals', u, hguard, (core, fl'), hrun, rfl⟩,
    readBack_congr core heq pl.reads.reverse⟩

private theorem bindRow_uses_sub {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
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
        exact ⟨fun _ hb' => (by cases hb'), fun _ hu => hu⟩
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
                    · simp [Bound.uses] at hu; exact List.mem_append_left _ hu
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
              | r r0 =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp [Bound.uses] at hu; subst hu; simp [XArg.regs]
                      · exact List.mem_append_right _ (h1 b hb' u hu)
              | m am =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.uses] at hu; exact List.mem_append_left _ hu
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
      bindImplicits is ds as = some out →
      ∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        subst h; intro _ hb'; cases hb'
    | cons i is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : i.role.reads <;> cases hw : i.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons d ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, hrest, rfl⟩ := h
              intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
              · simp [Bound.uses] at hu
              · exact ih _ _ _ hrest b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r x =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, hrest, rfl⟩ := h
                  intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.uses] at hu; subst hu; simp [XArg.regs]
                  · exact List.mem_append_right _ (ih _ _ _ hrest b hb' u hu)
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r x =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, hrest, rfl⟩ := h
                      intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp [Bound.uses] at hu; subst hu; simp [XArg.regs]
                      · exact List.mem_append_right _ (ih _ _ _ hrest b hb' u hu)
              | _ => cases h
  unfold bindRow at hb
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨out1, ds1, as1⟩, hs1, out2, hi1, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := hslots _ _ _ _ _ _ hs1
  intro b hb' u hu
  rcases List.mem_append.1 hb' with hb' | hb'
  · exact h1 b hb' u hu
  · exact h2 u (himp _ _ _ _ hi1 b hb' u hu)

private theorem inst_exec_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} (heq : EnvEq D ρ σ) (hav : ∀ u ∈ i.uses, u ∉ D)
    {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    ∃ σ', i.exec σ mem ctx ext = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  cases i with
  | op o defs args =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      have havB : ∀ p ∈ [(o, bs)], ∀ b ∈ p.2, ∀ u ∈ b.uses, u ∉ D := by
        intro p hp b hb' u hu; simp at hp; subst hp
        exact hav u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub hb b hb' u hu)
      obtain ⟨σ', hex', heq'⟩ := execBound_congr heq havB hex
      exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨pb, hpb, cb, hcb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      have havB : ∀ q ∈ [(p, pb), (c, cb)], ∀ b ∈ q.2, ∀ u ∈ b.uses, u ∉ D := by
        intro q hq b hb' u hu
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hav u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inl (bindRow_uses_sub hpb b hb' u hu))
        · simp at hq; subst hq
          exact hav u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inr (bindRow_uses_sub hcb b hb' u hu))
      obtain ⟨σ', hex', heq'⟩ := execBound_congr heq havB hex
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
            obtain ⟨⟨_, b0⟩, ⟨b0', hb0, hpair⟩, bs', hbs', rfl⟩ := h
            cases hpair
            intro q hq b hb' u hu
            rcases List.mem_cons.1 hq with rfl | hq
            · exact List.mem_append_left _ (by simpa [xargsRegs] using bindRow_uses_sub hb0 b hb' u hu)
            · exact List.mem_append_right _ (ih bs' hbs' q hq b hb' u hu)
      have havB : ∀ q ∈ bss, ∀ b ∈ q.2, ∀ u ∈ b.uses, u ∉ D :=
        fun q hq b hb' u hu => hav u (by simpa [Inst.uses] using hbpSub parts bss hbp q hq b hb' u hu)
      obtain ⟨σ', hex', heq'⟩ := execBound_congr heq havB hex
      exact ⟨σ', ⟨bss, hbp, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | move dst src =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hx
      have hv' : σ[src]? = some v := (heq src (hav src (by simp [Inst.uses]))).symm.trans hv
      exact ⟨σ.insert dst v, ⟨v, hv', rfl, rfl⟩, heq.insert dst v⟩
  | zero x =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨core, fl⟩, hr, rfl, rfl⟩ := hx
      exact ⟨σ.insert x (core.readReg .rax), ⟨(core, fl), hr, rfl, rfl⟩, heq.insert x (core.readReg .rax)⟩
  | vec16 vop dst src1 src2 =>
      have havD : ∀ u ∈ dst.regs, u ∉ D := fun u hu => hav u (by simp [Inst.uses, hu])
      have hav1 : ∀ a, src1 = some a → ∀ u ∈ a.regs, u ∉ D := fun a ha u hu => hav u (by simp [Inst.uses, ha, hu])
      have hav2 : ∀ a, src2 = some a → ∀ u ∈ a.regs, u ∉ D := fun a ha u hu => hav u (by simp [Inst.uses, ha, hu])
      have hd : evalAmode σ ctx dst = evalAmode ρ ctx dst := (evalAmode_congr heq havD).symm
      have hs1 : src1.mapM (evalAmode σ ctx) = src1.mapM (evalAmode ρ ctx) := by
        cases h1 : src1 with
        | none => rfl
        | some a => simp [Option.mapM, (evalAmode_congr heq (hav1 a h1)).symm]
      have hs2 : src2.mapM (evalAmode σ ctx) = src2.mapM (evalAmode ρ ctx) := by
        cases h2 : src2 with
        | none => rfl
        | some a => simp [Option.mapM, (evalAmode_congr heq (hav2 a h2)).symm]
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
  have havB : ∀ q ∈ [(p, bs)], ∀ b ∈ q.2, ∀ u ∈ b.uses, u ∉ D := by
    intro q hq b hb' u hu; simp at hq; subst hq
    exact hav u (by simpa [Term.uses, xargsRegs] using bindRow_uses_sub hb b hb' u hu)
  obtain ⟨σ', hex', heq'⟩ := execBound_congr heq havB hex
  exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', t, ht, rfl, rfl, rfl⟩, heq'⟩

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

/-- Per-block proof witness for `RegSimd.optFunc`. -/
private structure BlockOpt (dead : List VReg) (b b' : Block VReg) : Prop where
  params : b'.params = b.params
  term : b'.term = b.term
  termAv : ∀ u ∈ b.term.uses, u ∉ dead
  edgeAv : ∀ u ∈ b.term.edgeUses, u ∉ dead
  cases :
    (b' = b ∧ ∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead) ∨
    (∃ sp : SlicePlan,
      b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
      b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx ∧
      8 ≤ sp.slice.length ∧
      validateVecSlice sp.base sp.rowOffs sp.slice sp.vec sp.dead = true ∧
      (∀ d ∈ sp.dead, d ∈ dead) ∧
      (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
      (∀ vi ∈ sp.vec, ∀ u ∈ (Inst.vec vi).uses, u ∉ dead) ∧
      (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead))

/-- Pairwise list relation (avoids Mathlib's `ListRel`). -/
private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (f : ∀ a b, R a b → S a b) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ _ hab) ih

/-- Per-function proof witness for `RegSimd.optFunc`. -/
private inductive FuncOpt (f f' : Func VReg) : Prop where
  | same (h : f' = f)
  | opt (hpar : f'.params = f.params) (hres : f'.results = f.results) (hconv : f'.conv = f.conv)
        (hsz : f'.blocks.size = f.blocks.size) (_hnoVec : funcHasVec f = false)
        (dead : List VReg)
        (_hblocks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → ∃ b', f'.blocks[l]? = some b' ∧ BlockOpt dead b b')

private theorem FuncOpt.params {f f' : Func VReg} (hf : FuncOpt f f') : f'.params = f.params := by
  cases hf with | same h => rw [h] | opt h _ _ _ _ _ _ => exact h

private theorem findBlockPlanWith_spec {isa : IsaTarget} {b : Block VReg} {sp : SlicePlan} (h : findBlockPlanWith isa b = some sp) :
    b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
    8 ≤ sp.slice.length ∧
    validateVecSlice sp.base sp.rowOffs sp.slice sp.vec sp.dead = true := by
  unfold findBlockPlanWith at h
  obtain ⟨_, ⟨rawStart, rawRun⟩, _, _, hsome, _⟩ := List.findSome?_eq_some_iff.1 h
  simp only [bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at hsome
  obtain ⟨_, hlen, ⟨base, rowOffs⟩, _, vec, _, _, _, _, hval, _, hbeq, rfl⟩ := hsome
  exact ⟨by simpa [beq_iff_eq] using hbeq, by simpa using hlen, by simpa using hval⟩

private theorem funcOpt_of_optFuncWith (isa : IsaTarget) (f : Func VReg) : FuncOpt f (optFuncWith isa f) := by
  unfold optFuncWith
  by_cases hpre : funcHasVec f || !hasCandidate f
  · simp only [hpre, ↓reduceIte]; exact .same rfl
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
    have hnoVec : funcHasVec f = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      cases hv : funcHasVec f <;> simp_all
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanWith isa b)
    by_cases hallNone : plans.all (fun p => p.2.isNone)
    · change FuncOpt f (if plans.all (fun p => p.2.isNone) then _ else _)
      simp only [hallNone, ↓reduceIte]; exact .same rfl
    · change FuncOpt f (if plans.all (fun p => p.2.isNone) then _ else _)
      simp only [hallNone]
      let dead := plans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      by_cases hav : plans.all (planAvoids dead)
      · change FuncOpt f (if plans.all (planAvoids dead) then _ else _)
        simp only [hav, ↓reduceIte]
        refine .opt rfl rfl rfl (by simp) hnoVec dead fun l b hb => ?_
        have hbl : f.blocks.toList[l]? = some b := by simpa using hb
        have hplanMem : (b, findBlockPlanWith isa b) ∈ plans :=
          List.mem_map.2 ⟨b, List.mem_of_getElem? hbl, rfl⟩
        have hpa : planAvoids dead (b, findBlockPlanWith isa b) = true :=
          List.all_eq_true.1 hav (b, findBlockPlanWith isa b) hplanMem
        refine ⟨applyPlan (b, findBlockPlanWith isa b), by simp [List.getElem?_map, hbl], ?_⟩
        cases hfp : findBlockPlanWith isa b with
        | none =>
            simp only [hfp, applyPlan, planAvoids, blockAvoids, instsAvoid, termAvoids,
              Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa ⊢
            refine ⟨rfl, rfl,
              fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu),
              fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu),
              .inl ⟨rfl, fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu⟩⟩
        | some sp =>
            obtain ⟨hbody, hlen, hval⟩ := findBlockPlanWith_spec hfp
            simp only [hfp, applyPlan, planAvoids, instsAvoid, termAvoids,
              Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa ⊢
            have hdeadSub : ∀ d ∈ sp.dead, d ∈ dead := fun d hd =>
              List.mem_flatMap.2 ⟨(b, some sp), hfp ▸ hplanMem, hd⟩
            refine ⟨rfl, rfl,
              fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu),
              fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu),
              .inr ⟨sp, hbody, by simp, hlen, hval, hdeadSub,
                fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.1.1 i hi u hu,
                fun vi hvi u hu => by
                  simpa [List.contains_iff_mem] using hpa.1.1.2 (.vec vi) (List.mem_map.2 ⟨vi, hvi, rfl⟩) u hu,
                fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.2 i hi u hu⟩⟩
      · change FuncOpt f (if plans.all (planAvoids dead) then _ else _)
        simp only [hav]; exact .same rfl

private def XmmSync (q : VProgram) (fn : FunId) (xmms₁ xmms₂ : X86.Xmms) : Prop :=
  (q.funcs[fn]?.map funcHasVec == some true) → xmms₁ = xmms₂

/-- Position/state relation for a single frame (top frame may stutter inside a
validated `SlicePlan`; caller frames are always outside slices because slices
contain no calls, possibly right at `sp.pfx.length` after a call ending `pfx`). -/
private def FrameRel (isa : IsaTarget) (q : VProgram) (isTop : Bool) (mem₁ mem₂ : Memory) (ctx : Word)
    (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramWith isa q).funcs[fr'.fn]? = some f' ∧
    ((f' = f ∧ fr' = fr ∧ (isTop = true → mem₁ = mem₂)) ∨
     (∃ (_hnoVec : funcHasVec f = false) (dead : List VReg)
        (_hblocks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → ∃ b', f'.blocks[l]? = some b' ∧ BlockOpt dead b b')
        (b b' : Block VReg),
        f.blocks[fr.label]? = some b ∧ f'.blocks[fr'.label]? = some b' ∧
        BlockOpt dead b b' ∧
        ((b' = b ∧ (∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead) ∧
          fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
         (∃ sp : SlicePlan,
           b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
           b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx ∧
           8 ≤ sp.slice.length ∧
           validateVecSlice sp.base sp.rowOffs sp.slice sp.vec sp.dead = true ∧
           (∀ d ∈ sp.dead, d ∈ dead) ∧
           (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
           (∀ vi ∈ sp.vec, ∀ u ∈ (Inst.vec vi).uses, u ∉ dead) ∧
           (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead) ∧
           (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
             fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
            (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
             fr'.pos = sp.pfx.length ∧
             ∃ ρ₀, EnvEq dead ρ₀ fr'.env ∧
               execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
            (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
             fr'.pos = fr.pos - sp.slice.length + sp.vec.length ∧
             EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))))))

private def StackRel (isa : IsaTarget) (q : VProgram) (mem₁ mem₂ : Memory) (ctx : Word) : List Frame → List Frame → Prop
  | [], [] => True
  | fr :: rest, fr' :: rest' =>
      FrameRel isa q true mem₁ mem₂ ctx fr fr' ∧
      ListRel (FrameRel isa q false mem₁ mem₂ ctx) rest rest'
  | _, _ => False

private def StateRel (isa : IsaTarget) (q : VProgram) (s₁ s₂ : Xv.State) : Prop :=
  s₂.ctx = s₁.ctx ∧ s₂.xmms.size = 16 ∧
  (match s₁.stack with
   | [] => s₂.stack = [] ∧ s₁.mem = s₂.mem
   | fr :: _ => XmmSync q fr.fn s₁.xmms s₂.xmms) ∧
  StackRel isa q s₁.mem s₂.mem s₁.ctx s₁.stack s₂.stack

private theorem frameRel_false_mem_irrel {isa : IsaTarget} {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {fr fr' : Frame} (h : FrameRel isa q false m1 m2 ctx fr fr') :
    FrameRel isa q false m1' m2' ctx fr fr' := by
  obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcases⟩ := h
  refine ⟨hfn, hl, hd, f, f', hfq, hfq', ?_⟩
  rcases hcases with ⟨heq, hfr, _⟩ | ⟨hnv, dead, hblks, b, b', hb, hb', hbo, hbcase⟩
  · exact .inl ⟨heq, hfr, fun hc => by cases hc⟩
  · refine .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo, ?_⟩
    rcases hbcase with ⟨hbb, havB, hp, henv, _⟩ | ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, hpos⟩
    · exact .inl ⟨hbb, havB, hp, henv, fun hc => by cases hc⟩
    · refine .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, ?_⟩
      rcases hpos with ⟨_, hle, h2', h3', _⟩ | ⟨ht, _⟩ | ⟨h1', h2', h3', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, h2', h3', (fun hc => nomatch hc)⟩
      · cases ht
      · exact .inr (.inr ⟨h1', h2', h3', (fun hc => nomatch hc)⟩)

private theorem stackRel_false_mem_irrel {isa : IsaTarget} {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {rest rest' : List Frame} (h : ListRel (FrameRel isa q false m1 m2 ctx) rest rest') :
    ListRel (FrameRel isa q false m1' m2' ctx) rest rest' :=
  h.imp fun _ _ hfr => frameRel_false_mem_irrel hfr

private theorem resume_caller_rel {isa : IsaTarget} {q : VProgram} {m0 m0' mem : Memory} {ctx : Word}
    {c c' : Frame} {vals : List Word} {ρ : Env}
    (hc : FrameRel isa q false m0 m0' ctx c c')
    (hbp : Lir.bindParams c.env c.dsts vals = some ρ) :
    ∃ σ, Lir.bindParams c'.env c'.dsts vals = some σ ∧
      FrameRel isa q true mem mem ctx { c with env := ρ, dsts := [] } { c' with env := σ, dsts := [] } := by
  obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcases⟩ := hc
  rcases hcases with ⟨hfeq, rfl, _⟩ | ⟨hnv, dead, hblks, b, b', hb, hb', hbo, hbcase⟩
  · exact ⟨ρ, hbp, rfl, rfl, rfl, f, f', hfq, hfq', .inl ⟨hfeq, rfl, fun _ => rfl⟩⟩
  · rcases hbcase with ⟨hbb, havB, hpos, henv, _⟩ | ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, hpos⟩
    · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv hbp
      rw [← hd] at hbp'
      exact ⟨σ, hbp', hfn, hl, rfl, f, f', hfq, hfq',
        .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo, .inl ⟨hbb, havB, hpos, henv', fun _ => rfl⟩⟩⟩
    · rcases hpos with ⟨_, hle, hpos, henv, _⟩ | ⟨ht, _⟩ | ⟨hge, hpos, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv hbp
        rw [← hd] at hbp'
        refine ⟨σ, hbp', hfn, hl, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo, .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, ?_⟩⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hpos, henv', fun _ => rfl⟩
        · have heq : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; rw [hpos, heq], ρ, henv',
            by simp [heq]⟩)
      · cases ht
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv hbp
        rw [← hd] at hbp'
        exact ⟨σ, hbp', hfn, hl, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo, .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7,
            .inr (.inr ⟨hge, hpos, henv', fun _ => rfl⟩)⟩⟩⟩

private theorem enter_block_opt_rel {isa : IsaTarget} {q : VProgram} {f f' : Func VReg}
    {hnv : funcHasVec f = false} {dead : List VReg}
    (hblks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → ∃ b', f'.blocks[l]? = some b' ∧ BlockOpt dead b b')
    {mem : Memory} {ctx : Word} {fn : FunId} {l : Label} {b : Block VReg} {ρ σ : Env} {dsts : List VReg}
    (hfq : q.funcs[fn]? = some f) (hfq' : (optProgramWith isa q).funcs[fn]? = some f')
    (hb : f.blocks[l]? = some b) (heq : EnvEq dead ρ σ) :
    FrameRel isa q true mem mem ctx ⟨fn, l, 0, ρ, dsts⟩ ⟨fn, l, 0, σ, dsts⟩ := by
  obtain ⟨b', hb', hbo⟩ := hblks l b hb
  refine ⟨rfl, rfl, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo, ?_⟩⟩
  rcases hbo.cases with ⟨rfl, havB⟩ | ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7⟩
  · exact .inl ⟨rfl, havB, rfl, heq, fun _ => rfl⟩
  · refine .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, ?_⟩
    by_cases hp0 : 0 < sp.pfx.length
    · exact .inl ⟨fun _ => hp0, Nat.zero_le _, rfl, heq, fun _ => rfl⟩
    · have hpz : sp.pfx.length = 0 := by omega
      exact .inr (.inl ⟨rfl, by dsimp; omega, by dsimp; omega, hpz.symm, ρ, heq, by simp⟩)

private theorem enter_rel {isa : IsaTarget} {q : VProgram} {g : FunId} {vals : List Word} {callee : Frame}
    (mem : Memory) (ctx : Word) (he : Xv.enter q g vals = some callee) :
    Xv.enter (optProgramWith isa q) g vals = some callee ∧ FrameRel isa q true mem mem ctx callee callee := by
  unfold Xv.enter at he ⊢
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨f, hfg, ρ, hbp, rfl⟩ := he
  have hfg' : (optProgramWith isa q).funcs[g]? = some (optFuncWith isa f) := by
    simp [optProgramWith, Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.1 hfg).1,
      show f = q.funcs[g]'(Array.getElem?_eq_some_iff.1 hfg).1 from by
        have := Array.getElem?_eq_some_iff.1 hfg; exact this.2.symm]
  have hf := funcOpt_of_optFuncWith isa f
  have h1 : Xv.enter (optProgramWith isa q) g vals = some { fn := g, label := 0, pos := 0, env := ρ, dsts := [] } := by
    simp [Xv.enter, hfg', hf.params, hbp]
  refine ⟨h1, ?_⟩
  cases hf with
  | same hfeq =>
      exact ⟨rfl, rfl, rfl, f, optFuncWith isa f, hfg, hfg', .inl ⟨hfeq, rfl, fun _ => rfl⟩⟩
  | opt _ _ _ _ hnv dead hblks =>
      cases hb0 : f.blocks[0]? with
      | none =>
          have hsz0 : f.blocks.size = 0 := by
            cases hsz : f.blocks.size with
            | zero => rfl
            | succ n => rw [Array.getElem?_eq_getElem (by omega)] at hb0; cases hb0
          have hfeq : optFuncWith isa f = f := by
            unfold optFuncWith
            have hnc : hasCandidate f = false := by
              unfold hasCandidate
              have hnil : f.blocks.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
              simp [hnil]
            simp [hnc]
          exact ⟨rfl, rfl, rfl, f, optFuncWith isa f, hfg, hfg', .inl ⟨hfeq, rfl, fun _ => rfl⟩⟩
      | some b0 =>
          exact enter_block_opt_rel (hnv := hnv) hblks hfg hfg' hb0 (EnvEq.refl _ _)

private theorem takeEdge_same {isa : IsaTarget} {q : VProgram} {f : Func VReg}
    {s₁ s₂ : Xv.State} {fr : Frame} {rest rest' : List Frame} {ρ : Env} {e : Edge VReg}
    {s₁' : Xv.State} {b : Bool}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramWith isa q).funcs[fr.fn]? = some f)
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem) (hxmSz : s₂.xmms.size = 16)
    (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (hrest : ListRel (FrameRel isa q false s₁.mem s₂.mem s₁.ctx) rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' b) :
    ∃ s₂', Xv.takeEdge f s₂ fr rest' ρ e = .next s₂' b ∧ StateRel isa q s₁' s₂' := by
  unfold Xv.takeEdge at hs ⊢
  cases hra : readAll ρ e.args with
  | none => simp [hra] at hs
  | some vals =>
      rw [hra] at hs
      cases htb : f.blocks[e.target]? with
      | none => simp [htb] at hs
      | some tb =>
          rw [htb] at hs
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hs
          | some ρ₁ =>
              simp only [hbp, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              refine ⟨{ s₂ with stack := { fr with label := e.target, pos := 0, env := ρ₁ } :: rest' },
                by simp [hbp], hctx, hxmSz, hxm,
                ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => hmem⟩⟩,
                stackRel_false_mem_irrel hrest⟩

private theorem takeEdge_opt {isa : IsaTarget} {q : VProgram} {f f' : Func VReg}
    {hnv : funcHasVec f = false} {dead : List VReg}
    (hblks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → ∃ b', f'.blocks[l]? = some b' ∧ BlockOpt dead b b')
    {s₁ s₂ : Xv.State} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env} {e : Edge VReg}
    {s₁' : Xv.State} {b : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramWith isa q).funcs[fr'.fn]? = some f')
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem) (hxmSz : s₂.xmms.size = 16)
    (heq : EnvEq dead ρ σ) (he : ∀ u ∈ e.args, u ∉ dead)
    (hrest : ListRel (FrameRel isa q false s₁.mem s₂.mem s₁.ctx) rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' b) :
    ∃ s₂', Xv.takeEdge f' s₂ fr' rest' σ e = .next s₂' b ∧ StateRel isa q s₁' s₂' := by
  unfold Xv.takeEdge at hs ⊢
  cases hra : readAll ρ e.args with
  | none => simp [hra] at hs
  | some vals =>
      rw [hra] at hs
      have hra' : readAll σ e.args = some vals := (readAll_congr heq he).symm.trans hra
      rw [hra']
      cases htb : f.blocks[e.target]? with
      | none => simp [htb] at hs
      | some tb =>
          rw [htb] at hs
          obtain ⟨tb', htb', hbo⟩ := hblks e.target tb htb
          rw [htb']; simp only [hbo.params]
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hs
          | some ρ₁ =>
              simp only [hbp, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨σ₁, hbp', heq₁⟩ := bindParams_congr heq hbp
              rw [hbp']
              have hxm' : XmmSync q fr.fn s₁.xmms s₂.xmms := fun hq => by
                simp only [hfq, Option.map_some, beq_iff_eq, hnv] at hq; cases hq
              refine ⟨{ s₂ with stack := { fr' with label := e.target, pos := 0, env := σ₁ } :: rest' },
                by simp [hl], hctx, hxmSz, hxm', ?_, stackRel_false_mem_irrel hrest⟩
              rw [← hmem]
              have hfr1 : ({ fr with label := e.target, pos := 0, env := ρ₁ } : Frame) =
                  ⟨fr.fn, e.target, 0, ρ₁, fr.dsts⟩ := rfl
              have hfr2 : ({ fr' with label := e.target, pos := 0, env := σ₁ } : Frame) =
                  ⟨fr.fn, e.target, 0, σ₁, fr.dsts⟩ := by rw [← hfn, ← hd]
              rw [hfr1, hfr2]
              exact enter_block_opt_rel (hnv := hnv) hblks hfq (by rw [← hfn]; exact hfq') htb heq₁

private theorem slice_no_call_no_vec {base : Option (Base VReg)} {rowOffs : Array Int32}
    {slice : List (Inst VReg)} {vec : List (VecInst VReg)} {dead : List VReg}
    (hval : validateVecSlice base rowOffs slice vec dead = true) :
    ∀ i ∈ slice, (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ vi, i ≠ .vec vi) := by
  unfold validateVecSlice at hval
  split at hval
  · cases hval
  · cases hsc : symExecScalar base rowOffs slice with
    | none => simp [hsc] at hval
    | some sc =>
        have hfold : ∀ (is : List (Inst VReg)) (st1 st2 : SymScalarState),
            is.foldlM (symStepScalar base rowOffs) st1 = some st2 →
            ∀ i ∈ is, (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ vi, i ≠ .vec vi) := by
          intro is; induction is with
          | nil => intro _ _ _ _ hi; cases hi
          | cons x xs ih =>
              intro st1 st2 hf i hi
              simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
              obtain ⟨stm, hm, hrest⟩ := hf
              rcases List.mem_cons.1 hi with rfl | hi
              · exact ⟨fun g vs rs h => by subst h; simp [symStepScalar] at hm,
                       fun vi h => by subst h; simp [symStepScalar] at hm⟩
              · exact ih stm st2 hrest i hi
        exact hfold slice _ sc hsc

private theorem slice_no_extern {base : Option (Base VReg)} {rowOffs : Array Int32}
    {slice : List (Inst VReg)} {vec : List (VecInst VReg)} {dead : List VReg}
    (hval : validateVecSlice base rowOffs slice vec dead = true) :
    ∀ i ∈ slice, ∀ id a r, i ≠ .externCall id a r := by
  unfold validateVecSlice at hval
  split at hval
  · cases hval
  · cases hsc : symExecScalar base rowOffs slice with
    | none => simp [hsc] at hval
    | some sc =>
        have hfold : ∀ (is : List (Inst VReg)) (st1 st2 : SymScalarState),
            is.foldlM (symStepScalar base rowOffs) st1 = some st2 →
            ∀ i ∈ is, ∀ id a r, i ≠ .externCall id a r := by
          intro is; induction is with
          | nil => intro _ _ _ _ hi; cases hi
          | cons x xs ih =>
              intro st1 st2 hf i hi
              simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
              obtain ⟨stm, hm, hrest⟩ := hf
              rcases List.mem_cons.1 hi with rfl | hi
              · exact fun id a r h => by subst h; simp [symStepScalar] at hm
              · exact ih stm st2 hrest i hi
        exact hfold slice _ sc hsc

private theorem step_term_opt {isa : IsaTarget} {q : VProgram} {f f' : Func VReg}
    {hnv : funcHasVec f = false} {dead : List VReg}
    (hblks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → ∃ b', f'.blocks[l]? = some b' ∧ BlockOpt dead b b')
    {b b' : Block VReg} {fr fr' : Frame} {rest rest' : List Frame}
    {ctx₁ : Word} {xmms₁ xmms₂ : X86.Xmms} {mem : Memory} {s₁' : Xv.State} {tk : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramWith isa q).funcs[fr'.fn]? = some f')
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hbo : BlockOpt dead b b')
    (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
    (hxmSz : xmms₂.size = 16) (heq : EnvEq dead fr.env fr'.env)
    (hrest : ListRel (FrameRel isa q false mem mem ctx₁) rest rest')
    (hs : Xv.step q { mem, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s₁' tk) :
    ∃ s₂', Sem.Star (Xv.step (optProgramWith isa q)) { mem, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } tk.toNat s₂' ∧
      StateRel isa q s₁' s₂' := by
  unfold Xv.step at hs
  simp only [hfq, hb, hnotLt, ↓reduceDIte] at hs
  cases ht : b.term with
  | jmp e =>
      simp only [ht] at hs
      have he : ∀ u ∈ e.args, u ∉ dead := fun u hu => hbo.edgeAv u (by simp [ht, Term.edgeUses, Term.edges, hu])
      obtain ⟨s₂', hte', hrel'⟩ :=
        takeEdge_opt (hnv := hnv) hblks
          (s₁ := { mem, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
          (s₂ := { mem, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' })
          hfn hl hd hfq hfq' rfl rfl hxmSz heq he hrest hs
      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
      unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht]; exact hte'
  | jcc p pargs defs c t e =>
      simp only [ht] at hs
      cases hj : execJcc p pargs defs c fr.env mem ctx₁ with
      | none => simp [hj] at hs
      | some res =>
          rcases res with ⟨ρ₁, mem₁', taken⟩
          simp only [hj] at hs
          obtain ⟨σ₁, hj', heq₁⟩ := execJcc_congr heq (fun u hu => hbo.termAv u (by simp [ht, Term.uses] at hu ⊢; exact hu)) hj
          have he : ∀ u ∈ (if taken then t else e).args, u ∉ dead := fun u hu =>
            hbo.edgeAv u (by simp only [ht, Term.edgeUses, Term.edges]; cases taken <;> simp_all)
          obtain ⟨s₂', hte', hrel'⟩ :=
            takeEdge_opt (hnv := hnv) hblks
              (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
              (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' })
              hfn hl hd hfq hfq' rfl rfl hxmSz heq₁ he (stackRel_false_mem_irrel hrest) hs
          refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
          unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hj']; exact hte'
  | ret vs =>
      simp only [ht] at hs
      cases hr : readAll fr.env vs with
      | none => simp [hr] at hs
      | some vals =>
          simp only [hr] at hs
          have hr' : readAll fr'.env vs = some vals :=
            (readAll_congr heq (fun u hu => hbo.termAv u (by simp [ht, Term.uses, hu]))).symm.trans hr
          cases rest with
          | nil => simp at hs
          | cons caller rest1 =>
              cases hrest with
              | cons hc hrest1 =>
                  rename_i caller' rest1'
                  cases hbp : Lir.bindParams caller.env caller.dsts vals with
                  | none => simp [hbp] at hs
                  | some ρc =>
                      simp only [hbp, Sem.Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      obtain ⟨σc, hbp', hrelC⟩ := resume_caller_rel (mem := mem) hc hbp
                      refine ⟨{ mem, ctx := ctx₁, xmms := X86.Xmms.empty,
                                stack := { caller' with env := σc, dsts := [] } :: rest1' },
                        Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hrelC, hrest1⟩
                      unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hr', hbp']
  | tail g args =>
      simp only [ht] at hs
      cases hr : readAll fr.env args with
      | none => simp [hr] at hs
      | some vals =>
          simp only [hr] at hs
          have hr' : readAll fr'.env args = some vals :=
            (readAll_congr heq (fun u hu => hbo.termAv u (by simp [ht, Term.uses, hu]))).symm.trans hr
          cases he : Xv.enter q g vals with
          | none => simp [he] at hs
          | some callee =>
              simp only [he, bind, Option.bind_some, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨he', hcal⟩ := enter_rel (isa := isa) mem ctx₁ he
              refine ⟨{ mem, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
              unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hr', he']
  | fail _ => simp [ht] at hs
  | trap => simp [ht] at hs

private theorem optProgramWith_externs (isa : IsaTarget) (q : VProgram) : (optProgramWith isa q).externs = q.externs := rfl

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

private theorem optProgram_lockstep_next (isa : IsaTarget) (q : VProgram) :
    ∀ {s₁ s₁' s₂ tk}, StateRel isa q s₁ s₂ → Xv.step q s₁ = .next s₁' tk →
      ∃ s₂', Sem.Star (Xv.step (optProgramWith isa q)) s₂ tk.toNat s₂' ∧ StateRel isa q s₁' s₂' := by
    intro s₁ s₁' s₂ tk hrel hs
    obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
    obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
    obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
    simp only at hctx hxmSz hxm hstk
    subst ctx₂
    cases stack₁ with
    | nil => simp [Xv.step] at hs
    | cons fr rest =>
        cases stack₂ with
        | nil => cases hstk
        | cons fr' rest' =>
            obtain ⟨hfr, hrest⟩ := hstk
            obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcase⟩ := hfr
            -- Case A: unchanged function (`f' = f`, `fr' = fr`, `mem₁ = mem₂`)
            rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, hblks, b, b', hb, hb', hbo, hbcase⟩
            · have hmeq := hmeq rfl
              rcases hmeq with rfl; rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
              cases hbl : f.blocks[fr.label]? with
              | none => unfold Xv.step at hs; simp [hfq, hbl] at hs
              | some blk =>
                  by_cases hlt : fr.pos < blk.body.size
                  · by_cases hcall : ∃ g vs rs, blk.body[fr.pos]'hlt = .call g vs rs
                    · obtain ⟨g, vs, rs, hi⟩ := hcall
                      unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte, hi] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel (isa := isa) mem₁ ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                        stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest' },
                                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                                ListRel.cons ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, (fun hc => nomatch hc)⟩⟩ hrest⟩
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
                              ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                              stackRel_false_mem_irrel hrest⟩
                            rw [step_noncall_eq hfq' hbl hlt hnc, hi]; simp [Inst.execXmm, hvx]
                      · have hnvI : ∀ vi, blk.body[fr.pos]'hlt ≠ .vec vi := fun vi h => hvec ⟨vi, h⟩
                        cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                        | none => simp [hx] at hs
                        | some res =>
                            rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                            simp only [hx, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨hex, rfl⟩ := execXmm_to_exec hnvI hx
                            have hx2 := execXmm_of_exec' (xmms := xmms₂) hex
                            have hsz' := xmmAfter_size (blk.body[fr.pos]'hlt) hxmSz
                            refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (blk.body[fr.pos]'hlt) xmms₂,
                                      stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                              Sem.Star.single ?_, rfl, hsz', fun h => by rw [hxm h],
                              ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                              stackRel_false_mem_irrel hrest⟩
                            rw [step_noncall_eq hfq' hbl hlt hnc, optProgramWith_externs, hx2]
                  · unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte] at hs
                    cases ht : blk.term with
                    | jmp e =>
                        simp only [ht] at hs
                        obtain ⟨s₂', hte', hrel'⟩ :=
                          takeEdge_same
                            (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                            (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                            hfq hfq' rfl rfl hxmSz hxm hrest hs
                        refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                        unfold Xv.step; simp [hfq', hbl, hlt, ht]; exact hte'
                    | jcc p pargs defs c t e =>
                        simp only [ht] at hs
                        cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
                        | none => simp [hj] at hs
                        | some res =>
                            rcases res with ⟨ρ₁, mem₁', taken⟩
                            simp only [hj] at hs
                            obtain ⟨s₂', hte', hrel'⟩ :=
                              takeEdge_same (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                                (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                                hfq hfq' rfl rfl hxmSz hxm (stackRel_false_mem_irrel hrest) hs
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
                            | cons caller rest1 =>
                                cases hrest with
                                | cons hc hrest1 =>
                                    rename_i caller' rest1'
                                    cases hbp : Lir.bindParams caller.env caller.dsts vals with
                                    | none => simp [hbp] at hs
                                    | some ρc =>
                                        simp only [hbp, Sem.Step.next.injEq] at hs
                                        obtain ⟨rfl, rfl⟩ := hs
                                        obtain ⟨σc, hbp', hrelC⟩ := resume_caller_rel (mem := mem₁) hc hbp
                                        refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                                  stack := { caller' with env := σc, dsts := [] } :: rest1' },
                                          Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hrelC, hrest1⟩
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
                                obtain ⟨he', hcal⟩ := enter_rel (isa := isa) mem₁ ctx₁ he
                                refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                                  Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
                                unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, he']
                    | fail _ => simp [ht] at hs
                    | trap => simp [ht] at hs
            -- Case B: transformed function (`funcHasVec f = false`, `BlockOpt dead b b'`)
            · have hxmVac : ∀ (xm1 xm2 : X86.Xmms), XmmSync q fr.fn xm1 xm2 := fun xm1 xm2 hq => by
                simp only [hfq, Option.map_some, beq_iff_eq, hnv] at hq; cases hq
              have hinstNoVec : ∀ (p : Nat) (hlt : p < b.body.size) (vi : VecInst VReg), b.body[p]'hlt ≠ .vec vi :=
                fun p hlt vi heq => by have := funcHasVec_of_vec hb hlt heq; rw [hnv] at this; cases this
              rcases hbcase with ⟨hbb, havB, hpos, henv, hmeq⟩ | ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, hposCase⟩
              · -- Subcase B1: block `b' = b` unchanged
                have hmeq := hmeq rfl; rcases hmeq with rfl; rcases hbb.symm with rfl
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < b.body.size := by omega
                  have hgetEq : b.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt := by simp [hpos]
                  have havI : ∀ u ∈ (b.body[fr.pos]'hlt).uses, u ∉ dead :=
                    havB _ (Array.getElem_mem_toList hlt)
                  by_cases hcall : ∃ g vs rs, b.body[fr.pos]'hlt = .call g vs rs
                  · obtain ⟨g, vs, rs, hi⟩ := hcall
                    unfold Xv.step at hs; simp only [hfq, hb, hlt, ↓reduceDIte, hi] at hs
                    cases hr : readAll fr.env vs with
                    | none => simp [hr] at hs
                    | some vals =>
                        simp only [hr, bind, Option.bind_some] at hs
                        have hr' : readAll fr'.env vs = some vals :=
                          (readAll_congr henv (fun u hu => havI u (by simp [hi, Inst.uses, hu]))).symm.trans hr
                        cases he : Xv.enter q g vals with
                        | none => simp [he] at hs
                        | some callee =>
                            simp only [he, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨he', hcal⟩ := enter_rel (isa := isa) mem₁ ctx₁ he
                            refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                      stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rs } :: rest' },
                              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                              ListRel.cons ⟨hfn, hl, rfl, f, f', hfq, hfq',
                                .inr ⟨hnv, dead, hblks, b, b, hb, hb', hbo,
                                  .inl ⟨rfl, havB, by simp [hpos], henv, (fun hc => nomatch hc)⟩⟩⟩ hrest⟩
                            unfold Xv.step; simp [hfq', hb', hlt', hgetEq, hi, hr', he']
                  · have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                    have hnc' : ∀ g vs rs, b.body[fr'.pos]'hlt' ≠ .call g vs rs := by rw [hgetEq]; exact hnc
                    rw [step_noncall_eq hfq hb hlt hnc] at hs
                    cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (b.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                    | none => simp [hx] at hs
                    | some res =>
                        rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                        simp only [hx, Sem.Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨hex, rfl⟩ := execXmm_to_exec (hinstNoVec fr.pos hlt) hx
                        obtain ⟨σ₁, hex', henv'⟩ := inst_exec_congr henv havI hex
                        have hx2 := execXmm_of_exec' (xmms := xmms₂) hex'
                        have hsz' := xmmAfter_size (b.body[fr.pos]'hlt) hxmSz
                        refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (b.body[fr.pos]'hlt) xmms₂,
                                  stack := { fr' with pos := fr'.pos + 1, env := σ₁ } :: rest' },
                          Sem.Star.single ?_, rfl, hsz', hxmVac _ _,
                          ⟨hfn, hl, hd, f, f', hfq, hfq',
                            .inr ⟨hnv, dead, hblks, b, b, hb, hb', hbo,
                              .inl ⟨rfl, havB, by simp [hpos], henv', fun _ => rfl⟩⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
                        rw [step_noncall_eq hfq' hb' hlt' hnc', optProgramWith_externs, hgetEq, hx2]
                · exact step_term_opt (hnv := hnv) hblks hfn hl hd hfq hfq' hb hb' hbo hlt (by omega) hxmSz henv hrest hs
              · -- Subcase B2: block has `SlicePlan sp`
                have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                  have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
                have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                  have := congrArg List.length h2; simpa [List.length_append, List.length_map, Nat.add_assoc] using this
                rcases hposCase with ⟨hltP, _, hpos, henv, hmeq⟩ | ⟨_, hgeP, hltS, hpos, ρ₀, henv₀, hseq⟩ | ⟨hgeE, hpos, henv, hmeq⟩
                · -- Region 1: inside `sp.pfx` (`fr.pos < sp.pfx.length`)
                  have hltP := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                  have hlt : fr.pos < b.body.size := by omega
                  have hlt' : fr'.pos < b'.body.size := by omega
                  have hgetEq : b'.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt := by
                    have h1' : b.body.toList[fr.pos]? = sp.pfx[fr.pos]? := by
                      rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hltP]
                    have h2' : b'.body.toList[fr'.pos]? = sp.pfx[fr.pos]? := by
                      rw [h2, hpos, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hltP]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt'] at h2'
                    exact Option.some.inj (h2'.trans h1'.symm)
                  have havI : ∀ u ∈ (b.body[fr.pos]'hlt).uses, u ∉ dead := by
                    have hmem : b.body[fr.pos]'hlt ∈ sp.pfx := by
                      have h1' : b.body.toList[fr.pos]? = sp.pfx[fr.pos]? := by
                        rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hltP]
                      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
                      exact List.mem_of_getElem? h1'.symm
                    exact h6 _ hmem
                  by_cases hcall : ∃ g vs rs, b.body[fr.pos]'hlt = .call g vs rs
                  · obtain ⟨g, vs, rs, hi⟩ := hcall
                    unfold Xv.step at hs; simp only [hfq, hb, hlt, ↓reduceDIte, hi] at hs
                    cases hr : readAll fr.env vs with
                    | none => simp [hr] at hs
                    | some vals =>
                        simp only [hr, bind, Option.bind_some] at hs
                        have hr' : readAll fr'.env vs = some vals :=
                          (readAll_congr henv (fun u hu => havI u (by simp [hi, Inst.uses, hu]))).symm.trans hr
                        cases he : Xv.enter q g vals with
                        | none => simp [he] at hs
                        | some callee =>
                            simp only [he, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨he', hcal⟩ := enter_rel (isa := isa) mem₁ ctx₁ he
                            refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                      stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rs } :: rest' },
                              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                              ListRel.cons ⟨hfn, hl, rfl, f, f', hfq, hfq',
                                .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo,
                                  .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7,
                                    .inl ⟨(fun hc => nomatch hc), by simp; omega, by simp [hpos], henv, (fun hc => nomatch hc)⟩⟩⟩⟩ hrest⟩
                            unfold Xv.step; simp [hfq', hb', hlt', hgetEq, hi, hr', he']
                  · have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                    have hnc' : ∀ g vs rs, b'.body[fr'.pos]'hlt' ≠ .call g vs rs := by rw [hgetEq]; exact hnc
                    rw [step_noncall_eq hfq hb hlt hnc] at hs
                    cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (b.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                    | none => simp [hx] at hs
                    | some res =>
                        rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                        simp only [hx, Sem.Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨hex, rfl⟩ := execXmm_to_exec (hinstNoVec fr.pos hlt) hx
                        obtain ⟨σ₁, hex', henv'⟩ := inst_exec_congr henv havI hex
                        have hx2 := execXmm_of_exec' (xmms := xmms₂) hex'
                        have hsz' := xmmAfter_size (b.body[fr.pos]'hlt) hxmSz
                        refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (b.body[fr.pos]'hlt) xmms₂,
                                  stack := { fr' with pos := fr'.pos + 1, env := σ₁ } :: rest' },
                          Sem.Star.single ?_, rfl, hsz', hxmVac _ _,
                          ⟨hfn, hl, hd, f, f', hfq, hfq',
                            .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo,
                              .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7, ?_⟩⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
                        · rw [step_noncall_eq hfq' hb' hlt' hnc', optProgramWith_externs, hgetEq, hx2]
                        · by_cases hnext : fr.pos + 1 < sp.pfx.length
                          · exact .inl ⟨fun _ => hnext, by simp; omega, by simp [hpos], henv', fun _ => rfl⟩
                          · have heqP : fr.pos + 1 = sp.pfx.length := by omega
                            exact .inr (.inl ⟨rfl, by simp; omega, by simp; omega, by simp [hpos, heqP],
                              ρ₁, henv', by simp [heqP]⟩)
                · -- Region 2: inside `sp.slice` (`sp.pfx.length ≤ fr.pos < sp.pfx.length + sp.slice.length`)
                  have hlt : fr.pos < b.body.size := by omega
                  let k := fr.pos - sp.pfx.length
                  have hkLt : k < sp.slice.length := by omega
                  have hgetS : b.body[fr.pos]'hlt = sp.slice[k]'hkLt := by
                    have h1' : b.body.toList[fr.pos]? = sp.slice[k]? := by
                      rw [h1, List.getElem?_append_left (by simp; omega),
                          List.getElem?_append_right hgeP]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hkLt] at h1'
                    exact Option.some.inj h1'
                  have hnoCV := slice_no_call_no_vec h4 (sp.slice[k]'hkLt) (List.getElem_mem hkLt)
                  have hiNoCall : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := by rw [hgetS]; exact hnoCV.1
                  have hiNoVec : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := by rw [hgetS]; exact hnoCV.2
                  rw [step_noncall_eq hfq hb hlt hiNoCall] at hs
                  cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (b.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                  | none => simp [hx] at hs
                  | some res =>
                      rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                      simp only [hx, Sem.Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      obtain ⟨hex, rfl⟩ := execXmm_to_exec hiNoVec hx
                      have hex0 := exec_to_empty (by rw [hgetS]; exact slice_no_extern h4 _ (List.getElem_mem hkLt)) hex
                      have htake : sp.slice.take (k + 1) = sp.slice.take k ++ [b.body[fr.pos]'hlt] := by
                        rw [hgetS, List.take_add_one, List.getElem?_eq_getElem hkLt]; simp
                      have hseq1 : execSeq ρ₀ mem₂ ctx₁ (sp.slice.take (k + 1)) = some (ρ₁, mem₁') := by
                        rw [htake, execSeq_append hseq, execSeq_singleton, hex0]
                      by_cases hlast : k + 1 < sp.slice.length
                      · -- Stutter: 0 target steps
                        refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                          Sem.Star.refl _, rfl, hxmSz, hxmVac _ _,
                          ⟨hfn, hl, hd, f, f', hfq, hfq',
                            .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo,
                              .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7,
                                .inr (.inl ⟨rfl, by simp; omega, by simp; omega, hpos, ρ₀, henv₀,
                                  by simpa [show fr.pos + 1 - sp.pfx.length = k + 1 by omega] using hseq1⟩)⟩⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
                      · -- Final step of `sp.slice`: execute ALL `sp.vec` instructions in 0 clock ticks!
                        have hfull : sp.slice.take (k + 1) = sp.slice := List.take_of_length_le (by omega)
                        rw [hfull] at hseq1
                        obtain ⟨xmms₂', hvecExec, hsz2', henvOut⟩ :=
                          validateVecSlice_sound h4 h5 hv6 hxmSz henv₀ hseq1
                        have hstar := execVecSeq_star (q := optProgramWith isa q) (rest := rest') (ctx := ctx₁)
                          hfq' hb' sp.vec sp.pfx sp.sfx fr' xmms₂ xmms₂' mem₂ mem₁' fr'.env rfl rfl h2 hpos hvecExec
                        refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₂',
                                  stack := { fr' with pos := sp.pfx.length + sp.vec.length } :: rest' },
                          by simpa using hstar, rfl, hsz2', hxmVac _ _,
                          ⟨hfn, hl, hd, f, f', hfq, hfq',
                            .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo,
                              .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7,
                                .inr (.inr ⟨by simp; omega, by simp; omega, henvOut, fun _ => rfl⟩)⟩⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
                · -- Region 3: inside `sp.sfx` or at terminator (`sp.pfx.length + sp.slice.length ≤ fr.pos`)
                  have hmeq := hmeq rfl; subst hmeq
                  by_cases hlt : fr.pos < b.body.size
                  · have hlt' : fr'.pos < b'.body.size := by omega
                    let idx := fr.pos - (sp.pfx.length + sp.slice.length)
                    have hidxLt : idx < sp.sfx.length := by omega
                    have hget1 : b.body[fr.pos]'hlt = sp.sfx[idx]'hidxLt := by
                      have h1' : b.body.toList[fr.pos]? = sp.sfx[idx]? := by
                        rw [h1, List.getElem?_append_right (by simp; omega)]
                        simp [idx]
                      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hidxLt] at h1'
                      exact Option.some.inj h1'
                    have hget2 : b'.body[fr'.pos]'hlt' = sp.sfx[idx]'hidxLt := by
                      have h2' : b'.body.toList[fr'.pos]? = sp.sfx[idx]? := by
                        rw [h2, List.getElem?_append_right (by simp; omega)]
                        simp [hpos, idx]; congr 1; omega
                      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hidxLt] at h2'
                      exact Option.some.inj h2'
                    have hgetEq : b'.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt := hget2.trans hget1.symm
                    have havI : ∀ u ∈ (b.body[fr.pos]'hlt).uses, u ∉ dead := by
                      rw [hget1]; exact h7 _ (List.getElem_mem hidxLt)
                    by_cases hcall : ∃ g vs rs, b.body[fr.pos]'hlt = .call g vs rs
                    · obtain ⟨g, vs, rs, hi⟩ := hcall
                      unfold Xv.step at hs; simp only [hfq, hb, hlt, ↓reduceDIte, hi] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          have hr' : readAll fr'.env vs = some vals :=
                            (readAll_congr henv (fun u hu => havI u (by simp [hi, Inst.uses, hu]))).symm.trans hr
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel (isa := isa) mem₁ ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                        stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rs } :: rest' },
                                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                                ListRel.cons ⟨hfn, hl, rfl, f, f', hfq, hfq',
                                  .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo,
                                    .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7,
                                      .inr (.inr ⟨by simp; omega, by simp [hpos]; omega, henv, (fun hc => nomatch hc)⟩)⟩⟩⟩ hrest⟩
                              unfold Xv.step; simp [hfq', hb', hlt', hgetEq, hi, hr', he']
                    · have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                      have hnc' : ∀ g vs rs, b'.body[fr'.pos]'hlt' ≠ .call g vs rs := by rw [hgetEq]; exact hnc
                      rw [step_noncall_eq hfq hb hlt hnc] at hs
                      cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (b.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                      | none => simp [hx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨hex, rfl⟩ := execXmm_to_exec (hinstNoVec fr.pos hlt) hx
                          obtain ⟨σ₁, hex', henv'⟩ := inst_exec_congr henv havI hex
                          have hx2 := execXmm_of_exec' (xmms := xmms₂) hex'
                          have hsz' := xmmAfter_size (b.body[fr.pos]'hlt) hxmSz
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (b.body[fr.pos]'hlt) xmms₂,
                                    stack := { fr' with pos := fr'.pos + 1, env := σ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, hsz', hxmVac _ _,
                            ⟨hfn, hl, hd, f, f', hfq, hfq',
                              .inr ⟨hnv, dead, hblks, b, b', hb, hb', hbo,
                                .inr ⟨sp, h1, h2, h3, h4, h5, h6, hv6, h7,
                                  .inr (.inr ⟨by simp; omega, by simp [hpos]; omega, henv', fun _ => rfl⟩)⟩⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hb' hlt' hnc', optProgramWith_externs, hgetEq, hx2]
                  · exact step_term_opt (hnv := hnv) hblks hfn hl hd hfq hfq' hb hb' hbo hlt (by omega) hxmSz henv hrest hs
private theorem step_lt_ne_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .done v) ∧
    (∀ r, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .fail r) ∧
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .trap := by
  unfold Xv.step
  simp only [hf, hb, hlt, ↓reduceDIte]
  split
  · split <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩
  · split <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩

private theorem takeEdge_ne_final {f : Func VReg} {s : Xv.State} {fr : Frame} {rest : List Frame} {ρ : Env} {e : Edge VReg} :
    (∀ v, Xv.takeEdge f s fr rest ρ e ≠ .done v) ∧
    (∀ r, Xv.takeEdge f s fr rest ρ e ≠ .fail r) ∧
    Xv.takeEdge f s fr rest ρ e ≠ .trap := by
  unfold Xv.takeEdge
  split
  · split <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩

private theorem step_notLt_final_term {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hnotLt : ¬ fr.pos < blk.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .done v →
      ∃ vs vals, blk.term = .ret vs ∧ readAll fr.env vs = some vals ∧ rest = [] ∧ v = (vals, mem)) ∧
    (∀ r, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .fail r → blk.term = .fail r) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .trap → blk.term = .trap) := by
  have hbase : ∀ (hs' : _), Xv.step q { mem, ctx, xmms, stack := fr :: rest } = hs' → True := fun _ _ => trivial
  refine ⟨fun v hs => ?_, fun r hs => ?_, fun hs => ?_⟩
  · unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : blk.term with
    | jmp e => simp only [ht] at hs; exact absurd hs (takeEdge_ne_final.1 v)
    | jcc p pargs defs c t e =>
        simp only [ht] at hs
        cases hjj : execJcc p pargs defs c fr.env mem ctx with
        | none => simp [hjj] at hs
        | some res => simp only [hjj] at hs; exact absurd hs (takeEdge_ne_final.1 v)
    | ret vs =>
        simp only [ht] at hs
        cases hr0 : readAll fr.env vs with
        | none => simp [hr0] at hs
        | some vals =>
            simp only [hr0] at hs
            cases rest with
            | nil => simp only [Sem.Step.done.injEq] at hs; exact ⟨vs, vals, rfl, hr0, rfl, hs.symm⟩
            | cons caller rest1 =>
                simp only at hs
                cases hbp : Lir.bindParams caller.env caller.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => simp [ht] at hs
  · unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : blk.term with
    | jmp e => simp only [ht] at hs; exact absurd hs (takeEdge_ne_final.2.1 r)
    | jcc p pargs defs c t e =>
        simp only [ht] at hs
        cases hjj : execJcc p pargs defs c fr.env mem ctx with
        | none => simp [hjj] at hs
        | some res => simp only [hjj] at hs; exact absurd hs (takeEdge_ne_final.2.1 r)
    | ret vs =>
        simp only [ht] at hs
        cases hr0 : readAll fr.env vs with
        | none => simp [hr0] at hs
        | some vals =>
            simp only [hr0] at hs
            cases rest with
            | nil => simp at hs
            | cons caller rest1 =>
                simp only at hs
                cases hbp : Lir.bindParams caller.env caller.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail r' => simp only [ht, Sem.Step.fail.injEq] at hs; subst hs; rfl
    | trap => simp [ht] at hs
  · unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : blk.term with
    | jmp e => simp only [ht] at hs; exact absurd hs takeEdge_ne_final.2.2
    | jcc p pargs defs c t e =>
        simp only [ht] at hs
        cases hjj : execJcc p pargs defs c fr.env mem ctx with
        | none => simp [hjj] at hs
        | some res => simp only [hjj] at hs; exact absurd hs takeEdge_ne_final.2.2
    | ret vs =>
        simp only [ht] at hs
        cases hr0 : readAll fr.env vs with
        | none => simp [hr0] at hs
        | some vals =>
            simp only [hr0] at hs
            cases rest with
            | nil => simp at hs
            | cons caller rest1 =>
                simp only at hs
                cases hbp : Lir.bindParams caller.env caller.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => rfl

private theorem optProgram_lockstep_final (isa : IsaTarget) (q : VProgram) :
    ∀ {s₁ s₂ r}, StateRel isa q s₁ s₂ → Sem.Final (Xv.step q s₁) r → r ≠ .stuck →
      ∃ s₂', Sem.Star (Xv.step (optProgramWith isa q)) s₂ 0 s₂' ∧ Sem.Final (Xv.step (optProgramWith isa q) s₂') r := by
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
          obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcase⟩ := hfr
          have hblockDone : ∀ (b b' : Block VReg) (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
              (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
              (hterm : b'.term = b.term)
              (hretEq : ∀ vs vals, b.term = .ret vs → readAll fr.env vs = some vals → readAll fr'.env vs = some vals)
              (hmeq : mem₁ = mem₂),
              ∃ s₂', Sem.Star (Xv.step (optProgramWith isa q)) { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0 s₂' ∧
                Sem.Final (Xv.step (optProgramWith isa q) s₂') r := by
            intro b b' hb hb' hnotLt hnotLt' hterm hretEq hmeq
            subst hmeq
            have hft := step_notLt_final_term (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hnotLt
            cases hf with
            | stuck => exact absurd rfl hr
            | done =>
                rename_i v
                obtain ⟨vs, vals, ht, hr0, hrestNil, rfl⟩ := hft.1 v hs
                subst hrestNil; cases hrest
                have hr' := hretEq vs vals ht hr0
                have hst2 : Xv.step (optProgramWith isa q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, hr']
                exact ⟨_, .refl _, hst2 ▸ .done⟩
            | fail =>
                rename_i code
                have ht := hft.2.1 code hs
                have hst2 : Xv.step (optProgramWith isa q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .fail code := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht]
                exact ⟨_, .refl _, hst2 ▸ .fail⟩
            | trap =>
                have ht := hft.2.2 hs
                have hst2 : Xv.step (optProgramWith isa q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .trap := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht]
                exact ⟨_, .refl _, hst2 ▸ .trap⟩
          have hltImpossible : ∀ (b : Block VReg), f.blocks[fr.label]? = some b → fr.pos < b.body.size → False := by
            intro b hb hlt
            have hne := step_lt_ne_final (rest := rest) (ctx := ctx₁) (xmms := xmms₁) (mem := mem₁) hfq hb hlt
            cases hf with
            | stuck => exact absurd rfl hr
            | done => exact hne.1 _ hs
            | fail => exact hne.2.1 _ hs
            | trap => exact hne.2.2 hs
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, hblks, b, b', hb, hb', hbo, hbcase⟩
          · have hmeq := hmeq rfl
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs; exact absurd hs.symm hnotStuck
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · exact False.elim (hltImpossible blk hbl hlt)
                · exact hblockDone blk blk hbl hbl hlt hlt rfl (fun _ _ _ h => h) hmeq
          · rcases hbcase with ⟨hbb, _, hpos, henv, hmeq⟩ | ⟨sp, h1, h2, _, _, _, _, _, _, hposCase⟩
            · rcases hbb.symm with rfl
              by_cases hlt : fr.pos < b.body.size
              · exact False.elim (hltImpossible b hb hlt)
              · exact hblockDone b b hb hb' hlt (by omega) hbo.term
                  (fun vs vals ht hr0 => (readAll_congr henv (fun u hu => hbo.termAv u (by simp [ht, Term.uses, hu]))).symm.trans hr0)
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
                · exact hblockDone b b' hb hb' hlt (by omega) hbo.term
                    (fun vs vals ht hr0 => (readAll_congr henv (fun u hu => hbo.termAv u (by simp [ht, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)

private theorem optProgram_lockstep (isa : IsaTarget) (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgramWith isa q)) (StateRel isa q) where
  next := optProgram_lockstep_next isa q
  final := optProgram_lockstep_final isa q

/-! ## 9. Public capstone theorems -/

private theorem optFunc_eq_optFuncWith_base (f : Func VReg) :
    optFunc f = optFuncWith .base f := by
  have hsyn : ∀ base rowOffs slice,
      slpSynthesize base rowOffs slice = slpSynthesizeWith .base base rowOffs slice := fun _ _ _ => rfl
  have hbp : ∀ b, findBlockPlan b = findBlockPlanWith .base b := by
    intro b; unfold findBlockPlan findBlockPlanWith
    simp only [hsyn]
  unfold optFunc optFuncWith
  simp only [hbp]

private theorem optProgram_eq_optProgramWith_base (q : VProgram) :
    optProgram q = optProgramWith .base q := by
  unfold optProgram optProgramWith
  have h : q.funcs.toList.map optFunc = q.funcs.toList.map (optFuncWith .base) :=
    List.map_congr_left fun f _ => optFunc_eq_optFuncWith_base f
  rw [h]

theorem optFuncWith_spec (isa : IsaTarget) (f : Func VReg) :
    (optFuncWith isa f).params = f.params ∧
    (optFuncWith isa f).results = f.results ∧
    (optFuncWith isa f).conv = f.conv := by
  cases funcOpt_of_optFuncWith isa f with
  | same h => rw [h]; exact ⟨rfl, rfl, rfl⟩
  | opt h1 h2 h3 _ _ _ _ => exact ⟨h1, h2, h3⟩

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  rw [optFunc_eq_optFuncWith_base]; exact optFuncWith_spec .base f

theorem optProgramWith_eval_eq (isa : IsaTarget) (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgramWith isa q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel (isa := isa) mem ctx he
      have hi' : Xv.State.initial (optProgramWith isa q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgramWith isa q).main = q.main from rfl, he']; rfl
      have hstate : StateRel isa q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep isa q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  rw [optProgram_eq_optProgramWith_base]; exact optProgramWith_eval_eq .base q hk

theorem optProgramWith_sim (isa : IsaTarget) (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgramWith isa q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel (isa := isa) mem ctx he
      have hi' : Xv.State.initial (optProgramWith isa q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgramWith isa q).main = q.main from rfl, he']; rfl
      have hstate : StateRel isa q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep isa q).sim hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi')

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) := by
  rw [optProgram_eq_optProgramWith_base]; exact optProgramWith_sim .base q args mem ctx

end IxCC.Xv.Select.Proof.RegSimd

