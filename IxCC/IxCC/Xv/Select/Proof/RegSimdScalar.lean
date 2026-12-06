import IxCC.Xv.Select.Proof.RegSimdBits

/-!
# Translation Validation Soundness for Register-Resident 128-bit SSE2 SLP

Proves `symExecScalar_sound`, `symExecVec_sound`, and `validateVecSlice_sound`:
whenever `validateVecSlice base rowOffs run vec dead = true` and the scalar
slice `run` executes cleanly on `(ρ₀, mem₀, ctx)` to `(ρ', mem')`, executing
the candidate `VecInst` sequence `vec` on `(σ₀, xmms₀, mem₀, ctx)` (with
`EnvEq D ρ₀ σ₀`, `dead ⊆ D`, `xmms₀.size = 16`) produces the exact same final
memory `mem'` and `EnvEq D ρ' σ₀`.
-/

namespace IxCC.Xv.Select.Proof.RegSimd

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecByte vecLane32 pack4U32 vecAdd32 vecSub32 vecShl32 vecShr32 vecShuf32)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.RegSimd

/-! ## 5. Scalar instruction inversions & `symExecScalar_sound` -/

theorem execBound_uses_defined {parts : List (X86.Op × List (Bound VReg))}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (h : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∀ u, (∃ p ∈ parts, ∃ b ∈ p.2, u ∈ b.uses) → ∃ v, ρ[u]? = some v := by
  -- Reuse the fact that every use in `parts` is loaded into `p.loads` and `loadValue` succeeded.
  unfold execBound at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, _⟩ := h
  intro u ⟨part, hpart, b, hb, hu⟩
  have hload_in : ∀ (pl0 : Placer) (ps : List (X86.Op × List (Bound VReg))) (ms : List (X86.Op × List X86.Arg))
      (ms' : List (X86.Op × List X86.Arg)) (pl' : Placer),
      ps.foldlM placePart (ms, pl0) = some (ms', pl') →
      (∀ x, (∃ r, (r, x) ∈ pl0.loads) → ∃ r, (r, x) ∈ pl'.loads) ∧
      (∀ p ∈ ps, ∀ b ∈ p.2, ∀ x ∈ b.uses, ∃ r, (r, x) ∈ pl'.loads) := by
    have hbound : ∀ (p0 : Placer) (b : Bound VReg) (a : Option X86.Arg) (p1 : Placer),
        p0.bound b = some (a, p1) →
        (∀ x, (∃ r, (r, x) ∈ p0.loads) → ∃ r, (r, x) ∈ p1.loads) ∧
        (∀ x ∈ b.uses, ∃ r, (r, x) ∈ p1.loads) := by
      intro p0 b a p1 h
      have htake : ∀ {q0 : Placer} {r : X86.GPR} {q1 : Placer}, q0.take = some (r, q1) → q1.loads = q0.loads := by
        intro q0 r q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; rfl
      have huse : ∀ {q0 : Placer} {x : VReg} {r : X86.GPR} {q1 : Placer}, q0.use x = some (r, q1) →
          q1.loads = (r, x) :: q0.loads := by
        intro q0 x r q1 hu
        simp only [Placer.use, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hu
        obtain ⟨⟨r', q'⟩, ht, he⟩ := hu; cases he; simp [htake ht]
      have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer}, q0.amode am = some (m, q1) →
          (∀ x, (∃ r, (r, x) ∈ q0.loads) → ∃ r, (r, x) ∈ q1.loads) ∧
          (∀ x ∈ am.regs, ∃ r, (r, x) ∈ q1.loads) := by
        intro q0 am m q1 ha
        rcases am with ⟨base, index, disp⟩
        cases base with
        | none =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨_, rfl⟩ := ha
                exact ⟨fun _ h => h, fun _ hx => by simp [Amode.regs] at hx⟩
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨⟨r, q2⟩, hu, ri, _, _, rfl⟩ := ha
                have hq2 := huse hu
                exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, hq2 ▸ List.mem_cons_of_mem _ hr0⟩,
                       fun y hy => by simp [Amode.regs] at hy; subst hy; exact ⟨r, hq2 ▸ List.mem_cons_self⟩⟩
        | some bv =>
            cases bv with
            | ctx =>
                cases index with
                | none =>
                    simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at ha
                    obtain ⟨_, rfl⟩ := ha
                    exact ⟨fun _ h => h, fun _ hx => by simp [Amode.regs] at hx⟩
                | some iv =>
                    rcases iv with ⟨ix, sc⟩
                    simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                    obtain ⟨⟨r, q2⟩, hu, ri, _, _, rfl⟩ := ha
                    have hq2 := huse hu
                    exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, hq2 ▸ List.mem_cons_of_mem _ hr0⟩,
                           fun y hy => by simp [Amode.regs] at hy; subst hy; exact ⟨r, hq2 ▸ List.mem_cons_self⟩⟩
            | r br =>
                cases index with
                | none =>
                    simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                    obtain ⟨⟨r1, q1'⟩, hu1, _, rfl⟩ := ha
                    have hq1 := huse hu1
                    exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, hq1 ▸ List.mem_cons_of_mem _ hr0⟩,
                           fun y hy => by simp [Amode.regs] at hy; subst hy; exact ⟨r1, hq1 ▸ List.mem_cons_self⟩⟩
                | some iv =>
                    rcases iv with ⟨ix, sc⟩
                    simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                    obtain ⟨⟨r1, q1'⟩, hu1, ⟨r2, q2'⟩, hu2, ri, _, _, rfl⟩ := ha
                    have hq1 := huse hu1; have hq2 := huse hu2
                    refine ⟨fun y ⟨r0, hr0⟩ => ⟨r0, hq2 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_of_mem _ hr0)⟩, fun y hy => ?_⟩
                    simp [Amode.regs] at hy
                    rcases hy with rfl | rfl
                    · exact ⟨r1, hq2 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_self)⟩
                    · exact ⟨r2, hq2 ▸ List.mem_cons_self⟩
      cases b with
      | input s arg =>
          cases arg with
          | r x =>
              simp only [Placer.bound, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
              obtain ⟨⟨r, q⟩, hu, h'⟩ := h; cases h'
              rw [huse hu]; exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, .tail _ hr0⟩, fun y hy => by simp [Bound.uses, XArg.regs] at hy; subst hy; exact ⟨r, .head _⟩⟩
          | m am =>
              simp only [Placer.bound, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
              obtain ⟨⟨m, q⟩, ha, h'⟩ := h; cases h'
              have ⟨h1, h2⟩ := ham ha; exact ⟨h1, fun y hy => h2 y (by simpa [Bound.uses, XArg.regs] using hy)⟩
          | i w =>
              simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
              exact ⟨fun _ h => h, fun _ hy => by simp [Bound.uses, XArg.regs] at hy⟩
      | memory s am =>
          simp only [Placer.bound, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨⟨m, q⟩, ha, h'⟩ := h; cases h'
          have ⟨h1, h2⟩ := ham ha; exact ⟨h1, fun y hy => h2 y (by simpa [Bound.uses] using hy)⟩
      | output s x =>
          simp only [Placer.bound, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨⟨r, q⟩, ht, h'⟩ := h; cases h'
          exact ⟨fun y hy => by simpa [htake ht] using hy, fun _ hy => by simp [Bound.uses] at hy⟩
      | tied s a x =>
          simp only [Placer.bound, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨⟨r, q⟩, hu, h'⟩ := h; cases h'
          have hql := huse hu
          exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, hql ▸ List.mem_cons_of_mem (r, a) hr0⟩,
                 fun y hy => by simp [Bound.uses] at hy; subst hy; exact ⟨r, hql ▸ List.mem_cons_self⟩⟩
      | fixedUse i a =>
          simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
          exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, .tail _ hr0⟩, fun y hy => by simp [Bound.uses] at hy; subst hy; exact ⟨i.reg, .head _⟩⟩
      | fixedDef i x =>
          simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
          exact ⟨fun _ h => h, fun _ hy => by simp [Bound.uses] at hy⟩
      | fixedTied i a x =>
          simp only [Placer.bound, pure, Option.some.injEq] at h; cases h
          exact ⟨fun y ⟨r0, hr0⟩ => ⟨r0, .tail _ hr0⟩, fun y hy => by simp [Bound.uses] at hy; subst hy; exact ⟨i.reg, .head _⟩⟩
    have hbounds : ∀ (bs : List (Bound VReg)) (p0 : Placer) (args : List X86.Arg) (p1 : Placer),
        p0.bounds bs = some (args, p1) →
        (∀ x, (∃ r, (r, x) ∈ p0.loads) → ∃ r, (r, x) ∈ p1.loads) ∧
        (∀ b ∈ bs, ∀ x ∈ b.uses, ∃ r, (r, x) ∈ p1.loads) := by
      intro bs
      induction bs with
      | nil => intro p0 args p1 h; simp [Placer.bounds] at h; obtain ⟨_, rfl⟩ := h; exact ⟨fun _ h => h, fun _ hb => by cases hb⟩
      | cons b bs ih =>
          intro p0 args p1 h
          simp only [Placer.bounds, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨a, pm⟩, hb1, ⟨as, pm'⟩, hbs, _, rfl⟩ := h
          obtain ⟨hm1, hb2⟩ := hbound p0 b a pm hb1
          obtain ⟨hm2, hbs2⟩ := ih pm as pm' hbs
          refine ⟨fun x hx => hm2 x (hm1 x hx), fun b' hb' x hx => ?_⟩
          rcases List.mem_cons.1 hb' with rfl | hb'
          · exact hm2 x (hb2 x hx)
          · exact hbs2 b' hb' x hx
    intro pl0 ps
    induction ps generalizing pl0 with
    | nil => intro ms ms' pl' hf; simp at hf; obtain ⟨_, rfl⟩ := hf; exact ⟨fun _ h => h, fun _ hp => by cases hp⟩
    | cons p ps ih =>
        intro ms ms' pl' hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
        obtain ⟨⟨ms1, pl1⟩, hp1, hrest⟩ := hf
        simp only [placePart, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
        obtain ⟨⟨args, pl1'⟩, hbs, rfl, rfl⟩ := hp1
        obtain ⟨hm1, hu1⟩ := hbounds p.2 pl0 args pl1' hbs
        obtain ⟨hm2, hu2⟩ := ih pl1' (ms ++ [(p.1, args)]) ms' pl' hrest
        refine ⟨fun x hx => hm2 x (hm1 x hx), fun q hq b hb x hx => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hm2 x (hu1 b hb x hx)
        · exact hu2 q hq b hb x hx
  obtain ⟨_, hu_all⟩ := hload_in _ parts [] margs pl hfold
  obtain ⟨r, hr⟩ := hu_all part hpart b hb u hu
  have hmap : ∀ (ls : List (X86.GPR × VReg)) (vs : List (X86.GPR × Word)),
      ls.mapM (loadValue ρ) = some vs → ∀ p ∈ ls, ∃ w, loadValue ρ p = some w := by
    intro ls
    induction ls with
    | nil => intro _ _ _ hm; cases hm
    | cons x xs ih =>
        intro vs h; simp only [List.mapM_cons, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨w, hw, ws, hws, _⟩ := h
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨w, hw⟩
        · exact ih ws hws p hp
  obtain ⟨w, hw⟩ := hmap pl.loads vals hvals (r, u) hr
  simp only [loadValue, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hw
  obtain ⟨v, hv, _⟩ := hw
  exact ⟨v, hv⟩

theorem evalAmode_of_defined {ρ : Env} {ctx : Word} {am : Amode VReg}
    (h : ∀ u ∈ am.regs, ∃ v, ρ[u]? = some v) : ∃ addr, am.evalV ρ ctx = some addr := by
  rcases am with ⟨base, index, disp⟩
  cases base with
  | none =>
      cases index with
      | none => exact ⟨0 + 0 + X86.signExtend32 disp.toUInt32, rfl⟩
      | some iv =>
          rcases iv with ⟨ix, sc⟩
          obtain ⟨v, hv⟩ := h ix (by simp [Amode.regs])
          exact ⟨0 + v * sc.word + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hv]⟩
  | some bv =>
      cases bv with
      | ctx =>
          cases index with
          | none => exact ⟨ctx + 0 + X86.signExtend32 disp.toUInt32, rfl⟩
          | some iv =>
              rcases iv with ⟨ix, sc⟩
              obtain ⟨v, hv⟩ := h ix (by simp [Amode.regs])
              exact ⟨ctx + v * sc.word + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hv]⟩
      | r br =>
          obtain ⟨vb, hvb⟩ := h br (by cases index <;> simp [Amode.regs])
          cases index with
          | none => exact ⟨vb + 0 + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hvb]⟩
          | some iv =>
              rcases iv with ⟨ix, sc⟩
              obtain ⟨vi, hvi⟩ := h ix (by simp [Amode.regs])
              exact ⟨vb + vi * sc.word + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hvb, hvi]⟩

theorem evalV_eq_evalAmode (ρ : Env) (ctx : Word) (am : Amode VReg) :
    am.evalV ρ ctx = evalAmode ρ ctx am := rfl

theorem ofMnemonic_eq {mn : X86.Mnemonic} {bop : U32BinOp}
    (h : U32BinOp.ofMnemonic? mn = some bop) : mn = (toAluOp bop).mnemonic := by
  cases mn <;> cases h <;> rfl

theorem exec_mov32RM_load_inv {x : VReg} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .RM, src := .w32 } [x] [.m am]) = some (ρ', mem')) :
    ∃ addr v, evalAmode ρ ctx am = some addr ∧ mem.read? .w32 addr = .ok v ∧
      ρ' = ρ.insert x (Width.w32.truncate v) ∧ mem' = mem := by
  have hb : bindRow { mn := .mov, w := .w32, form := .RM, src := .w32 } [x] [.m am] =
      some [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w32 .read) (.m am)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [Bound.uses, XArg.regs] using hu⟩)
  cases hr : mem.read? .w32 addr with
  | ok v =>
      have hrun := exec_movLoad (w := .w32) (x := x) (.inl rfl) ha hr
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, v, ha, hr, rfl, rfl⟩
  | error e =>
      obtain ⟨rx, m, core, hmem, hev, hrun⟩ := out_in_mem (o := { mn := .mov, w := .w32, form := .RM }) (ctx := ctx)
        (x := x) (s₁ := X86.Table.regSlot .w32 .write) (s₂ := X86.Table.rmSlot .w32 .read) rfl ha
      have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .RM, src := .w32 } [x] [.m am]) = none := by
        rw [hrun]; row_simp [hmem, hev, hr]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_mov32MR_store_inv {am : Amode VReg} {y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .MR, src := .w32 } [] [.m am, .r y]) = some (ρ', mem')) :
    ∃ addr vy, evalAmode ρ ctx am = some addr ∧ ρ[y]? = some vy ∧ mem.write? .w32 addr vy = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow { mn := .mov, w := .w32, form := .MR, src := .w32 } [] [.m am, .r y] =
      some [.memory (X86.Table.rmSlot .w32 .write) am, .input (X86.Table.regSlot .w32 .read) (.r y)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simpa [Bound.uses] using hu⟩)
  obtain ⟨vy, hy⟩ := hdef y ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  cases hw : mem.write? .w32 addr vy with
  | ok m' =>
      have hrun := exec_storeR .w32 ha hy hw
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, vy, ha, hy, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, hr, -, hrun⟩ :=
        mem_store (o := { mn := .mov, w := .w32, form := .MR, src := .w32 }) (ctx := ctx) (am := am) (b := .r y)
          (s₁ := X86.Table.rmSlot .w32 .write) (s₂ := X86.Table.regSlot .w32 .read)
          rfl ha (by simp) (by simp [XArg.regs, hy])
      obtain ⟨ry, rfl, hry⟩ := hr y vy rfl hy
      have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .MR, src := .w32 } [] [.m am, .r y]) = none := by
        rw [hrun]; row_simp [hmem, hev, hry, hw]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_mov32MI_store_inv {am : Amode VReg} {c : Word} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .MI, src := .w32 } [] [.m am, .i c]) = some (ρ', mem')) :
    ∃ addr, evalAmode ρ ctx am = some addr ∧ mem.write? .w32 addr c = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow { mn := .mov, w := .w32, form := .MI, src := .w32 } [] [.m am, .i c] =
      some [.memory (X86.Table.rmSlot .w32 .write) am, .input (X86.Table.immSlot .imm32 .w32) (.i c)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simpa [Bound.uses] using hu⟩)
  cases hw : mem.write? .w32 addr c with
  | ok m' =>
      have hrun := exec_storeI .w32 c ha hw
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, ha, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, -, hi, hrun⟩ :=
        mem_store (o := { mn := .mov, w := .w32, form := .MI, src := .w32 }) (ctx := ctx) (am := am) (b := .i c)
          (s₁ := X86.Table.rmSlot .w32 .write) (s₂ := X86.Table.immSlot .imm32 .w32)
          rfl ha (by simp) (by simp [XArg.regs])
      have harg : arg = .imm c := hi c rfl
      subst harg
      have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .MI, src := .w32 } [] [.m am, .i c]) = none := by
        rw [hrun]; row_simp [hmem, hev, hw]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_alu32RM_inv {mn : X86.Mnemonic} {bop : U32BinOp}
    (hmn : U32BinOp.ofMnemonic? mn = some bop)
    {dst a : VReg} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn, w := .w32, form := .RM, src := .w32 } [dst] [.r a, .m am]) = some (ρ', mem')) :
    ∃ addr va vm, ρ[a]? = some va ∧ evalAmode ρ ctx am = some addr ∧ mem.read? .w32 addr = .ok vm ∧
      ∃ res : Word, res.toUInt32 = bop.eval va.toUInt32 vm.toUInt32 ∧ ρ' = ρ.insert dst res ∧ mem' = mem := by
  have hmnEq : mn = (toAluOp bop).mnemonic := ofMnemonic_eq hmn
  subst hmnEq
  have hb : bindRow { mn := (toAluOp bop).mnemonic, w := .w32, form := .RM, src := .w32 } [dst] [.r a, .m am] =
      some [.tied (X86.Table.regSlot .w32 .readWrite) a dst, .input (X86.Table.rmSlot .w32 .read) (.m am)] := by
    cases bop <;> rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨va, hva⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [Bound.uses, XArg.regs] using hu⟩)
  cases hr : mem.read? .w32 addr with
  | ok vm =>
      have hrun := exec_aluM (toAluOp bop) (w := .w32) (.inl rfl) (x := dst) hva ha hr
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, va, vm, hva, ha, hr, Width.w32.truncate ((toAluOp bop).eval va vm), aluOp_w32_toUInt32 bop va vm, rfl, rfl⟩
  | error e =>
      obtain ⟨ra, m, core, hmem, hra, hev, hrun⟩ :=
        tied_in_mem (o := { mn := (toAluOp bop).mnemonic, w := .w32, form := .RM, src := .w32 }) (ctx := ctx)
          (x := dst) (a := a) (am := am)
          (s₁ := X86.Table.regSlot .w32 .readWrite) (s₂ := X86.Table.rmSlot .w32 .read)
          (by cases bop <;> rfl) hva ha
      have hnone : Inst.exec ρ mem ctx (.op { mn := (toAluOp bop).mnemonic, w := .w32, form := .RM, src := .w32 } [dst] [.r a, .m am]) = none := by
        rw [hrun]
        cases bop <;> row_simp [toAluOp, hmem, hra, hev, hr]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

/-- Symbolic-to-concrete scalar invariant during `symExecScalar`. -/
structure ScalarInv (base : Option (Base VReg)) (rowOffs : Array Int32)
    (dead : List VReg) (ρ₀ : Env) (mem₀ : Memory) (ctx : Word)
    (init : Nat → Fin 4 → UInt32) (baseAddr : Word)
    (ρ : Env) (mem : Memory) (st : SymScalarState) : Prop where
  wf : DagWF st.dag
  memSize : st.mem.size = rowOffs.size
  rmSize : st.readMask.size = rowOffs.size
  wmSize : st.writeMask.size = rowOffs.size
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  basePres : evalBase ρ ctx base = some baseAddr
  outside : ∀ p : Word,
    (∀ r < rowOffs.size, ∀ b < 16, p ≠ baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  rows : ∀ r < rowOffs.size, ∀ l : Fin 4,
    let id := (st.mem[r]!).get l
    id < st.dag.size ∧
    (mem.read .w32 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32 =
      (LaneDag.eval st.dag init).getD id 0
  regs : ∀ v id, st.regs.get? v = some id →
    id < st.dag.size ∧ ∃ w, ρ[v]? = some w ∧ w.toUInt32 = (LaneDag.eval st.dag init).getD id 0
  rmOk : ∀ r < rowOffs.size, ∀ l : Fin 4,
    (st.readMask[r]!).get l = true →
    Memory.rangeAllowed mem₀.readable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val)) 4 = true
  wmOk : ∀ r < rowOffs.size, ∀ l : Fin 4,
    (st.writeMask[r]!).get l = true →
    Memory.rangeAllowed mem₀.writable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val)) 4 = true
  envDead : ∀ u, u ∉ dead → ρ[u]? = ρ₀[u]?

theorem env_insert_ne {ρ : Env} {x y : VReg} {w : Word} (hne : x ≠ y) :
    (ρ.insert x w)[y]? = ρ[y]? := by
  simp [Std.HashMap.getElem?_insert, beq_false_of_ne hne]

theorem symRegs_get_set (rs : SymRegs) (v u : VReg) (id : Nat) :
    (rs.set v id).get? u = if v = u then some id else rs.get? u := by
  show (if (v == u) = true then some id else rs.get? u) = _
  by_cases h : v = u
  · subst h; simp
  · simp [beq_false_of_ne h, h]

theorem row4_get_set {α : Type} (r : Row4 α) (l1 l2 : Fin 4) (v : α) :
    (r.set l1 v).get l2 = if l2 = l1 then v else r.get l2 := by
  rcases l1 with ⟨a, ha⟩; rcases l2 with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => simp [Row4.set, Row4.get]
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => simp [Row4.set, Row4.get]

theorem evalBase_insert_ne {ρ : Env} {ctx : Word} {base : Option (Base VReg)}
    {x : VReg} {w : Word} (hne : ∀ br, base = some (.r br) → x ≠ br) :
    evalBase (ρ.insert x w) ctx base = evalBase ρ ctx base := by
  cases base with
  | none => rfl
  | some b =>
      cases b with
      | ctx => rfl
      | r br =>
          simp only [evalBase]
          exact env_insert_ne (hne br rfl)

theorem envDead_insert {dead : List VReg} {ρ ρ₀ : Env} {x : VReg} {w : Word}
    (hd : ∀ u, u ∉ dead → ρ[u]? = ρ₀[u]?) (hx : x ∈ dead) :
    ∀ u, u ∉ dead → (ρ.insert x w)[u]? = ρ₀[u]? := by
  intro u hu
  have hne : x ≠ u := fun h => hu (h ▸ hx)
  rw [env_insert_ne hne]; exact hd u hu

theorem symStepScalar_sound {base : Option (Base VReg)} {rowOffs : Array Int32}
    {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {init : Nat → Fin 4 → UInt32} {baseAddr : Word}
    (hok : rowOffsOk rowOffs = true)
    {i : Inst VReg} (hbSafe : ∀ br, base = some (.r br) → br ∉ i.defs)
    (hdIn : ∀ d ∈ i.defs, d ∈ dead)
    {ρ ρ' : Env} {mem mem' : Memory} {st st' : SymScalarState}
    (hinv : ScalarInv base rowOffs dead ρ₀ mem₀ ctx init baseAddr ρ mem st)
    (hsym : symStepScalar base rowOffs st i = some st')
    (hex : Inst.exec ρ mem ctx i = some (ρ', mem')) :
    ScalarInv base rowOffs dead ρ₀ mem₀ ctx init baseAddr ρ' mem' st' ∧ DagExtends st.dag st'.dag := by
  -- Helper: update only `dag` and `regs` with a single new definition `dst := val`
  have mkRegStep : ∀ {dst : VReg} {id : Nat} {dag' : LaneDag} {w : Word},
      dst ∈ i.defs →
      id < dag'.size → DagWF dag' → DagExtends st.dag dag' →
      w.toUInt32 = (LaneDag.eval dag' init).getD id 0 →
      ρ' = ρ.insert dst w → mem' = mem →
      st' = { st with dag := dag', regs := st.regs.set dst id } →
      ScalarInv base rowOffs dead ρ₀ mem₀ ctx init baseAddr ρ' mem' st' ∧ DagExtends st.dag st'.dag := by
    intro dst id dag' w hdst hid hwf' hext hw hρ' hm' hst'
    subst hρ' hm' hst'
    refine ⟨?_, hext⟩
    exact {
      wf := hwf'
      memSize := hinv.memSize
      rmSize := hinv.rmSize
      wmSize := hinv.wmSize
      perms := hinv.perms
      basePres := by rw [evalBase_insert_ne (fun br hb he => hbSafe br hb (he ▸ hdst))]; exact hinv.basePres
      outside := hinv.outside
      rows := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hinv.rows r hr l
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      regs := fun v id' hv => by
        rw [symRegs_get_set] at hv
        by_cases hveq : dst = v
        · subst hveq; simp only [↓reduceIte, Option.some.injEq] at hv; subst hv
          exact ⟨hid, w, by simp, hw⟩
        · simp only [hveq, ↓reduceIte] at hv
          obtain ⟨hlt, w0, hw0, hw0v⟩ := hinv.regs v id' hv
          exact ⟨Nat.lt_of_lt_of_le hlt hext.1, w0, by rw [env_insert_ne hveq]; exact hw0,
            by rw [eval_getD_extends hext init hlt]; exact hw0v⟩
      rmOk := hinv.rmOk
      wmOk := hinv.wmOk
      envDead := envDead_insert hinv.envDead (hdIn dst hdst)
    }
  cases i with
  | zero dst =>
      simp only [symStepScalar, Option.some.injEq] at hsym
      rw [exec_zero] at hex; cases hex
      obtain ⟨hid, hwf', hext, hev⟩ := mkConst_spec hinv.wf 0 init
      exact mkRegStep (by simp [Inst.defs]) hid hwf' hext (by simp [hev]) rfl rfl hsym.symm
  | move dst src =>
      simp only [symStepScalar, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨id, hget, rfl⟩ := hsym
      obtain ⟨hid, w, hw, hwu⟩ := hinv.regs src id hget
      rw [exec_move hw] at hex; cases hex
      exact mkRegStep (by simp [Inst.defs]) hid hinv.wf (DagExtends.refl _) hwu rfl rfl rfl
  | op o defs args =>
      -- Match each of the recognized `op` shapes in `symStepScalar`
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest1 =>
              cases rest1 with
              | cons a2 rest2 =>
                  cases rest2 with
                  | nil =>
                      cases a1 with
                      | m am =>
                          cases a2 with
                          | r src =>
                              simp only [symStepScalar] at hsym
                              split at hsym
                              · rename_i ho
                                have ho' : o = { mn := .mov, w := .w32, form := .MR, src := .w32 } := beq_iff_eq.1 ho
                                subst ho'
                                simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                obtain ⟨⟨r, lane⟩, hlu, id, hreg, rfl⟩ := hsym
                                obtain ⟨hba, hidx, hr, hdisp⟩ := lookupLane_spec hlu
                                obtain ⟨hid, w, hw, hwu⟩ := hinv.regs src id hreg
                                obtain ⟨addr, vy, haddr, hvy, hwr, hρ'⟩ := exec_mov32MR_store_inv hex
                                rw [hw] at hvy; cases hvy
                                have hamEq : am = { base, index := none, disp := am.disp } := by
                                  cases am; simp only at hba hidx; subst hba hidx; rfl
                                rw [hamEq, evalAmode_of_base, hinv.basePres] at haddr
                                simp only [Option.map_some, Option.some.injEq] at haddr
                                have haddrEq : addr = baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val) := by
                                  have hltL := lane.isLt
                                  rw [← haddr, signExtend32_add_nat (d := am.disp) (oi := rowOffs[r]!) (k := 4 * lane.val) (by omega) (by omega), UInt64.add_assoc]
                                simp only [Memory.write?] at hwr
                                split at hwr
                                · rename_i hperm
                                  cases hwr; subst hρ'
                                  have hrmSz : st.writeMask.size = rowOffs.size := hinv.wmSize
                                  have hmemSz : st.mem.size = rowOffs.size := hinv.memSize
                                  refine ⟨{
                                    wf := hinv.wf
                                    memSize := by simp [setRowMem, Array.getElem?_eq_getElem (by omega : r < st.mem.size), hmemSz]
                                    rmSize := hinv.rmSize
                                    wmSize := by simp [markMask, Array.getElem?_eq_getElem (by omega : r < st.writeMask.size), hrmSz]
                                    perms := ⟨by simp only [Memory.write]; rw [(writeLittle_perms _ _ _ _).1, hinv.perms.1],
                                              by simp only [Memory.write]; rw [(writeLittle_perms _ _ _ _).2, hinv.perms.2]⟩
                                    basePres := hinv.basePres
                                    outside := fun p hp => by
                                      rw [Memory.write, Width.bytes, writeLittle_bytes_other]
                                      · exact hinv.outside p hp
                                      · intro j hj
                                        have hltL := lane.isLt
                                        rw [haddrEq, UInt64.add_assoc, ← UInt64.ofNat_add]
                                        exact hp r hr (4 * lane.val + j) (by omega)
                                    rows := fun r' hr' l' => by
                                      by_cases hrr : r' = r
                                      · subst hrr
                                        have hgetM : (setRowMem st.mem r' lane id)[r']! = (st.mem[r']!).set lane id := by
                                          simp [setRowMem, Array.getElem?_eq_getElem (by omega : r' < st.mem.size),
                                            Array.getElem!_eq_getD, Array.getD, hmemSz, hr']
                                        rw [hgetM, row4_get_set]
                                        by_cases hll : l' = lane
                                        · subst hll
                                          simp only [↓reduceIte]
                                          refine ⟨hid, ?_⟩
                                          rw [← haddrEq, read32_write32_self, hwu]
                                        · simp only [hll, ↓reduceIte]
                                          obtain ⟨hlt0, hev0⟩ := hinv.rows r' hr' l'
                                          refine ⟨hlt0, ?_⟩
                                          rw [haddrEq, read32_write32_disjoint]
                                          · exact hev0
                                          · intro j1 hj1 j2 hj2
                                            exact lane_disjoint_same_row _ hll hj2 hj1
                                      · have hgetM : (setRowMem st.mem r lane id)[r']! = st.mem[r']! := by
                                          have hlt1 : r < st.mem.size := by omega
                                          have hlt2 : r' < st.mem.size := by omega
                                          simp [setRowMem, Array.getElem?_eq_getElem hlt1,
                                            Array.getElem!_eq_getD, Array.getD, hlt2, Array.set!_eq_setIfInBounds,
                                            Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
                                        rw [hgetM]
                                        obtain ⟨hlt0, hev0⟩ := hinv.rows r' hr' l'
                                        refine ⟨hlt0, ?_⟩
                                        rw [haddrEq, read32_write32_disjoint]
                                        · exact hev0
                                        · intro j1 hj1 j2 hj2
                                          have hlt1 := lane.isLt; have hlt2 := l'.isLt
                                          have ha1 : baseAddr + X86.signExtend32 (rowOffs[r']!).toUInt32 + UInt64.ofNat (4 * l'.val) + UInt64.ofNat j2 =
                                              baseAddr + X86.signExtend32 (rowOffs[r']!).toUInt32 + UInt64.ofNat (4 * l'.val + j2) := by
                                            rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                                          have ha2 : baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val) + UInt64.ofNat j1 =
                                              baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val + j1) := by
                                            rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                                          rw [ha1, ha2]
                                          exact rowOffsOk_disjoint hok baseAddr hr' hr hrr (by omega) (by omega)
                                    regs := hinv.regs
                                    rmOk := hinv.rmOk
                                    wmOk := fun r' hr' l' hmk => by
                                      by_cases hrr : r' = r
                                      · subst hrr
                                        have hgetW : (markMask st.writeMask r' lane)[r']! = (st.writeMask[r']!).set lane true := by
                                          simp [markMask, Array.getElem?_eq_getElem (by omega : r' < st.writeMask.size),
                                            Array.getElem!_eq_getD, Array.getD, hrmSz, hr']
                                        rw [hgetW, row4_get_set] at hmk
                                        by_cases hll : l' = lane
                                        · subst hll; rw [← haddrEq, ← hinv.perms.2]; exact hperm
                                        · simp only [hll, ↓reduceIte] at hmk; exact hinv.wmOk r' hr' l' hmk
                                      · have hgetW : (markMask st.writeMask r lane)[r']! = st.writeMask[r']! := by
                                          have hlt1 : r < st.writeMask.size := by omega
                                          have hlt2 : r' < st.writeMask.size := by omega
                                          simp [markMask, Array.getElem?_eq_getElem hlt1,
                                            Array.getElem!_eq_getD, Array.getD, hlt2, Array.set!_eq_setIfInBounds,
                                            Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
                                        rw [hgetW] at hmk; exact hinv.wmOk r' hr' l' hmk
                                    envDead := hinv.envDead
                                  }, DagExtends.refl _⟩
                                · simp at hwr
                              · cases hsym
                          | i c =>
                              simp only [symStepScalar] at hsym
                              split at hsym
                              · rename_i ho
                                have ho' : o = { mn := .mov, w := .w32, form := .MI, src := .w32 } := beq_iff_eq.1 ho
                                subst ho'
                                simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                obtain ⟨⟨r, lane⟩, hlu, rfl⟩ := hsym
                                obtain ⟨hba, hidx, hr, hdisp⟩ := lookupLane_spec hlu
                                obtain ⟨addr, haddr, hwr, hρ'⟩ := exec_mov32MI_store_inv hex
                                obtain ⟨hid, hwf', hext, hcev⟩ := mkConst_spec hinv.wf c.toUInt32 init
                                have hamEq : am = { base, index := none, disp := am.disp } := by
                                  cases am; simp only at hba hidx; subst hba hidx; rfl
                                rw [hamEq, evalAmode_of_base, hinv.basePres] at haddr
                                simp only [Option.map_some, Option.some.injEq] at haddr
                                have haddrEq : addr = baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val) := by
                                  have hltL := lane.isLt
                                  rw [← haddr, signExtend32_add_nat (d := am.disp) (oi := rowOffs[r]!) (k := 4 * lane.val) (by omega) (by omega), UInt64.add_assoc]
                                simp only [Memory.write?] at hwr
                                split at hwr
                                · rename_i hperm
                                  cases hwr; subst hρ'
                                  have hrmSz : st.writeMask.size = rowOffs.size := hinv.wmSize
                                  have hmemSz : st.mem.size = rowOffs.size := hinv.memSize
                                  let p := LaneDag.mkConst st.dag c.toUInt32
                                  refine ⟨{
                                    wf := hwf'
                                    memSize := by simp [setRowMem, Array.getElem?_eq_getElem (by omega : r < st.mem.size), hmemSz]
                                    rmSize := hinv.rmSize
                                    wmSize := by simp [markMask, Array.getElem?_eq_getElem (by omega : r < st.writeMask.size), hrmSz]
                                    perms := ⟨by simp only [Memory.write]; rw [(writeLittle_perms _ _ _ _).1, hinv.perms.1],
                                              by simp only [Memory.write]; rw [(writeLittle_perms _ _ _ _).2, hinv.perms.2]⟩
                                    basePres := hinv.basePres
                                    outside := fun q hq => by
                                      rw [Memory.write, Width.bytes, writeLittle_bytes_other]
                                      · exact hinv.outside q hq
                                      · intro j hj
                                        have hltL := lane.isLt
                                        rw [haddrEq, UInt64.add_assoc, ← UInt64.ofNat_add]
                                        exact hq r hr (4 * lane.val + j) (by omega)
                                    rows := fun r' hr' l' => by
                                      by_cases hrr : r' = r
                                      · subst hrr
                                        have hgetM : (setRowMem st.mem r' lane p.1)[r']! = (st.mem[r']!).set lane p.1 := by
                                          simp [setRowMem, Array.getElem?_eq_getElem (by omega : r' < st.mem.size),
                                            Array.getElem!_eq_getD, Array.getD, hmemSz, hr']
                                        rw [hgetM, row4_get_set]
                                        by_cases hll : l' = lane
                                        · subst hll; simp only [↓reduceIte]
                                          exact ⟨hid, by rw [← haddrEq, read32_write32_self, hcev]⟩
                                        · simp only [hll, ↓reduceIte]
                                          obtain ⟨hlt0, hev0⟩ := hinv.rows r' hr' l'
                                          refine ⟨Nat.lt_of_lt_of_le hlt0 hext.1, ?_⟩
                                          rw [eval_getD_extends hext init hlt0, haddrEq, read32_write32_disjoint]
                                          · exact hev0
                                          · intro j1 hj1 j2 hj2; exact lane_disjoint_same_row _ hll hj2 hj1
                                      · have hgetM : (setRowMem st.mem r lane p.1)[r']! = st.mem[r']! := by
                                          have hlt1 : r < st.mem.size := by omega
                                          have hlt2 : r' < st.mem.size := by omega
                                          simp [setRowMem, Array.getElem?_eq_getElem hlt1,
                                            Array.getElem!_eq_getD, Array.getD, hlt2, Array.set!_eq_setIfInBounds,
                                            Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
                                        rw [hgetM]
                                        obtain ⟨hlt0, hev0⟩ := hinv.rows r' hr' l'
                                        refine ⟨Nat.lt_of_lt_of_le hlt0 hext.1, ?_⟩
                                        rw [eval_getD_extends hext init hlt0, haddrEq, read32_write32_disjoint]
                                        · exact hev0
                                        · intro j1 hj1 j2 hj2
                                          have hlt1 := lane.isLt; have hlt2 := l'.isLt
                                          have ha1 : baseAddr + X86.signExtend32 (rowOffs[r']!).toUInt32 + UInt64.ofNat (4 * l'.val) + UInt64.ofNat j2 =
                                              baseAddr + X86.signExtend32 (rowOffs[r']!).toUInt32 + UInt64.ofNat (4 * l'.val + j2) := by
                                            rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                                          have ha2 : baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val) + UInt64.ofNat j1 =
                                              baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val + j1) := by
                                            rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                                          rw [ha1, ha2]
                                          exact rowOffsOk_disjoint hok baseAddr hr' hr hrr (by omega) (by omega)
                                    regs := fun v id' hv => by
                                      obtain ⟨hlt0, w0, hw0, hw0v⟩ := hinv.regs v id' hv
                                      exact ⟨Nat.lt_of_lt_of_le hlt0 hext.1, w0, hw0,
                                        by rw [eval_getD_extends hext init hlt0]; exact hw0v⟩
                                    rmOk := hinv.rmOk
                                    wmOk := fun r' hr' l' hmk => by
                                      by_cases hrr : r' = r
                                      · subst hrr
                                        have hgetW : (markMask st.writeMask r' lane)[r']! = (st.writeMask[r']!).set lane true := by
                                          simp [markMask, Array.getElem?_eq_getElem (by omega : r' < st.writeMask.size),
                                            Array.getElem!_eq_getD, Array.getD, hrmSz, hr']
                                        rw [hgetW, row4_get_set] at hmk
                                        by_cases hll : l' = lane
                                        · subst hll; rw [← haddrEq, ← hinv.perms.2]; exact hperm
                                        · simp only [hll, ↓reduceIte] at hmk; exact hinv.wmOk r' hr' l' hmk
                                      · have hgetW : (markMask st.writeMask r lane)[r']! = st.writeMask[r']! := by
                                          have hlt1 : r < st.writeMask.size := by omega
                                          have hlt2 : r' < st.writeMask.size := by omega
                                          simp [markMask, Array.getElem?_eq_getElem hlt1,
                                            Array.getElem!_eq_getD, Array.getD, hlt2, Array.set!_eq_setIfInBounds,
                                            Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
                                        rw [hgetW] at hmk; exact hinv.wmOk r' hr' l' hmk
                                    envDead := hinv.envDead
                                  }, hext⟩
                                · simp at hwr
                              · cases hsym
                          | m _ => simp [symStepScalar] at hsym
                      | _ => simp [symStepScalar] at hsym
                  | cons _ _ => simp [symStepScalar] at hsym
              | nil => simp [symStepScalar] at hsym
          | nil => simp [symStepScalar] at hsym
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalar] at hsym
          | nil =>
              cases args with
              | nil => simp [symStepScalar] at hsym
              | cons a1 rest1 =>
                  cases rest1 with
                  | nil =>
                      cases a1 with
                      | r src =>
                          simp only [symStepScalar] at hsym
                          split at hsym
                          · rename_i ho
                            simp only [Bool.or_eq_true, beq_iff_eq] at ho
                            simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            obtain ⟨id, hget, rfl⟩ := hsym
                            obtain ⟨hid, w, hw, hwu⟩ := hinv.regs src id hget
                            rcases ho with rfl | rfl
                            · have hrun := exec_mov32R (x := dst) (mem := mem) (ctx := ctx) hw
                              rw [hrun] at hex; cases hex
                              exact mkRegStep (by simp [Inst.defs]) hid hinv.wf (DagExtends.refl _)
                                (by rw [truncate_w32_toUInt32, hwu]) rfl rfl rfl
                            · have hrun : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .MR, src := .w32 } [dst] [.r src]) =
                                  some (ρ.insert dst (Width.w32.truncate w), mem) := by
                                obtain ⟨rx, ry, core, hmem, hry, hr⟩ := out_in_reg (o := { mn := .mov, w := .w32, form := .MR, src := .w32 })
                                  (ctx := ctx) (x := dst) (y := src) (s₁ := X86.Table.rmSlot .w32 .write)
                                  (s₂ := X86.Table.regSlot .w32 .read) rfl hw
                                rw [hr]; row_simp [hmem, hry]
                              rw [hrun] at hex; cases hex
                              exact mkRegStep (by simp [Inst.defs]) hid hinv.wf (DagExtends.refl _)
                                (by rw [truncate_w32_toUInt32, hwu]) rfl rfl rfl
                          · cases hsym
                      | i c =>
                          simp only [symStepScalar] at hsym
                          split at hsym
                          · rename_i ho
                            simp only [Bool.or_eq_true, beq_iff_eq] at ho
                            simp only [Option.some.injEq] at hsym
                            have hrun : Inst.exec ρ mem ctx (.op o [dst] [.i c]) =
                                some (ρ.insert dst (Width.w32.truncate c), mem) := by
                              rcases ho with rfl | rfl
                              · exact exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) dst c
                              · have hbMI : bindRow { mn := .mov, w := .w32, form := .MI, src := .w32 } [dst] [.i c] =
                                    some [.output (X86.Table.rmSlot .w32 .write) dst,
                                          .input (X86.Table.immSlot .imm32 .w32) (.i c)] := rfl
                                obtain ⟨bR, margs, core, hmap, hass, hsl, hmem, hctx, htk, htkm, huse, hout, hr⟩ :=
                                  op_run (o := { mn := .mov, w := .w32, form := .MI, src := .w32 }) (defs := [dst]) (args := [.i c])
                                    (ρ := ρ) (mem := mem) (ctx := ctx) hbMI
                                    (by simp [Bound.need, Bound.fixed?, scratch, XArg.regs])
                                    (by simp [Bound.uses, XArg.regs]) List.nodup_nil (by simp [Bound.fixed?])
                                simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output, Bound.map_fst_eq_input_i] at hmap
                                obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmap
                                simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
                                subst hsl
                                rw [hr]; row_simp [hmem, X86.Table.moveImm, X86.Table.fullImm, X86.Table.ImmKind.argKind]
                            rw [hrun] at hex; cases hex
                            obtain ⟨hid, hwf', hext, hcev⟩ := mkConst_spec hinv.wf c.toUInt32 init
                            exact mkRegStep (by simp [Inst.defs]) hid hwf' hext (by rw [truncate_w32_toUInt32, hcev]) rfl rfl hsym.symm
                          · cases hsym
                      | m am =>
                          simp only [symStepScalar] at hsym
                          split at hsym
                          · rename_i ho
                            have ho' : o = { mn := .mov, w := .w32, form := .RM, src := .w32 } := beq_iff_eq.1 ho
                            subst ho'
                            simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            obtain ⟨⟨r, lane⟩, hlu, id, hgm, rfl⟩ := hsym
                            obtain ⟨hba, hidx, hr, hdisp⟩ := lookupLane_spec hlu
                            obtain ⟨addr, v, haddr, hrd, hρ', hm'⟩ := exec_mov32RM_load_inv hex
                            have hamEq : am = { base, index := none, disp := am.disp } := by
                              cases am; simp only at hba hidx; subst hba hidx; rfl
                            rw [hamEq, evalAmode_of_base, hinv.basePres] at haddr
                            simp only [Option.map_some, Option.some.injEq] at haddr
                            have haddrEq : addr = baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val) := by
                              have hltL := lane.isLt
                              rw [← haddr, signExtend32_add_nat (d := am.disp) (oi := rowOffs[r]!) (k := 4 * lane.val) (by omega) (by omega), UInt64.add_assoc]
                            simp only [Memory.read?] at hrd
                            split at hrd
                            · rename_i hperm
                              cases hrd; subst hρ' hm'
                              have hrM : r < st.mem.size := by rw [hinv.memSize]; exact hr
                              have hidEq : id = (st.mem[r]!).get lane := by
                                simp only [getRowMem?, Array.getElem?_eq_getElem hrM, Option.map_some, Option.some.injEq] at hgm
                                simpa [Array.getElem!_eq_getD, Array.getD, hrM] using hgm.symm
                              subst hidEq
                              obtain ⟨hid, hev⟩ := hinv.rows r hr lane
                              have hrmSz : st.readMask.size = rowOffs.size := hinv.rmSize
                              refine ⟨{
                                wf := hinv.wf
                                memSize := hinv.memSize
                                rmSize := by simp [markMask, Array.getElem?_eq_getElem (by omega : r < st.readMask.size), hrmSz]
                                wmSize := hinv.wmSize
                                perms := hinv.perms
                                basePres := by rw [evalBase_insert_ne (fun br hb he => hbSafe br hb (by simp [Inst.defs, he]))]; exact hinv.basePres
                                outside := hinv.outside
                                rows := hinv.rows
                                regs := fun u id' hu => by
                                  rw [symRegs_get_set] at hu
                                  by_cases heq : dst = u
                                  · subst heq; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu
                                    exact ⟨hid, Width.w32.truncate (mem'.read .w32 addr), by simp,
                                      by rw [truncate_w32_toUInt32, haddrEq, hev]⟩
                                  · simp only [heq, ↓reduceIte] at hu
                                    obtain ⟨hlt0, w0, hw0, hw0v⟩ := hinv.regs u id' hu
                                    exact ⟨hlt0, w0, by rw [env_insert_ne heq]; exact hw0, hw0v⟩
                                rmOk := fun r' hr' l' hmk => by
                                  by_cases hrr : r' = r
                                  · subst hrr
                                    have hgetR : (markMask st.readMask r' lane)[r']! = (st.readMask[r']!).set lane true := by
                                      simp [markMask, Array.getElem?_eq_getElem (by omega : r' < st.readMask.size),
                                        Array.getElem!_eq_getD, Array.getD, hrmSz, hr']
                                    rw [hgetR, row4_get_set] at hmk
                                    by_cases hll : l' = lane
                                    · subst hll; rw [← haddrEq, ← hinv.perms.1]; exact hperm
                                    · simp only [hll, ↓reduceIte] at hmk; exact hinv.rmOk r' hr' l' hmk
                                  · have hgetR : (markMask st.readMask r lane)[r']! = st.readMask[r']! := by
                                      have hlt1 : r < st.readMask.size := by omega
                                      have hlt2 : r' < st.readMask.size := by omega
                                      simp [markMask, Array.getElem?_eq_getElem hlt1,
                                        Array.getElem!_eq_getD, Array.getD, hlt2, Array.set!_eq_setIfInBounds,
                                        Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
                                    rw [hgetR] at hmk; exact hinv.rmOk r' hr' l' hmk
                                wmOk := hinv.wmOk
                                envDead := envDead_insert hinv.envDead (hdIn dst (by simp [Inst.defs]))
                              }, DagExtends.refl _⟩
                            · simp at hrd
                          · cases hsym
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalar] at hsym
                      | nil =>
                          cases a1 with
                          | r ra =>
                              cases a2 with
                              | r rb =>
                                  simp only [symStepScalar] at hsym
                                  split at hsym
                                  · rename_i ho
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    obtain ⟨⟨hw, hsrc⟩, hform⟩ := ho
                                    simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    obtain ⟨bop, hbop, ia, hia, ib, hib, rfl⟩ := hsym
                                    obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                    obtain ⟨hiblt, vb, hvb, hvbu⟩ := hinv.regs rb ib hib
                                    have hoEq : o = { mn := (toAluOp bop).mnemonic, w := .w32, form := .MR, src := .w32 } := by
                                      cases o with
                                      | mk mn w form src =>
                                          simp only at hw hsrc hform hbop
                                          subst hw hsrc hform
                                          rw [ofMnemonic_eq hbop]
                                    rw [hoEq] at hex
                                    have hrun := exec_aluR (toAluOp bop) (w := .w32) (.inl rfl) (x := dst) (mem := mem) (ctx := ctx) hva hvb
                                    rw [hrun] at hex; cases hex
                                    obtain ⟨hid, hwf', hext, hev⟩ := mkBin_spec hinv.wf bop hialt hiblt init
                                    have hval : (Width.w32.truncate ((toAluOp bop).eval va vb)).toUInt32 =
                                        (LaneDag.eval (LaneDag.mkBin st.dag bop ia ib).2 init).getD (LaneDag.mkBin st.dag bop ia ib).1 0 := by
                                      rw [hev, ← hvau, ← hvbu]
                                      exact aluOp_w32_toUInt32 bop va vb
                                    exact mkRegStep (by simp [Inst.defs]) hid hwf' hext hval rfl rfl rfl
                                  · cases hsym
                              | m am =>
                                  simp only [symStepScalar] at hsym
                                  split at hsym
                                  · rename_i ho
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    obtain ⟨⟨hw, hsrc⟩, hform⟩ := ho
                                    simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    obtain ⟨bop, hbop, ia, hia, ⟨r, lane⟩, hlu, ib, hib, rfl⟩ := hsym
                                    obtain ⟨hba, hidx, hr, hdisp⟩ := lookupLane_spec hlu
                                    obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                    have hoEq : o = { mn := o.mn, w := .w32, form := .RM, src := .w32 } := by
                                      cases o; simp only at hw hsrc hform; subst hw hsrc hform; rfl
                                    rw [hoEq] at hex
                                    obtain ⟨addr, va', vm, hva', haddr, hrd, res, hres, hρ', hm'⟩ := exec_alu32RM_inv hbop hex
                                    rw [hva] at hva'; cases hva'
                                    have hamEq : am = { base, index := none, disp := am.disp } := by
                                      cases am; simp only at hba hidx; subst hba hidx; rfl
                                    rw [hamEq, evalAmode_of_base, hinv.basePres] at haddr
                                    simp only [Option.map_some, Option.some.injEq] at haddr
                                    have haddrEq : addr = baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * lane.val) := by
                                      have hltL := lane.isLt
                                      rw [← haddr, signExtend32_add_nat (d := am.disp) (oi := rowOffs[r]!) (k := 4 * lane.val) (by omega) (by omega), UInt64.add_assoc]
                                    simp only [Memory.read?] at hrd
                                    split at hrd
                                    · rename_i hperm
                                      cases hrd; subst hρ' hm'
                                      have hrM : r < st.mem.size := by rw [hinv.memSize]; exact hr
                                      have hibEq : ib = (st.mem[r]!).get lane := by
                                        simp only [getRowMem?, Array.getElem?_eq_getElem hrM, Option.map_some, Option.some.injEq] at hib
                                        simpa [Array.getElem!_eq_getD, Array.getD, hrM] using hib.symm
                                      subst hibEq
                                      obtain ⟨hiblt, hmEv⟩ := hinv.rows r hr lane
                                      obtain ⟨hid, hwf', hext, hbev⟩ := mkBin_spec hinv.wf bop hialt hiblt init
                                      have hrmSz : st.readMask.size = rowOffs.size := hinv.rmSize
                                      let p := LaneDag.mkBin st.dag bop ia ((st.mem[r]!).get lane)
                                      refine ⟨{
                                        wf := hwf'
                                        memSize := hinv.memSize
                                        rmSize := by simp [markMask, Array.getElem?_eq_getElem (by omega : r < st.readMask.size), hrmSz]
                                        wmSize := hinv.wmSize
                                        perms := hinv.perms
                                        basePres := by rw [evalBase_insert_ne (fun br hb he => hbSafe br hb (by simp [Inst.defs, he]))]; exact hinv.basePres
                                        outside := hinv.outside
                                        rows := fun r' hr' l' => by
                                          obtain ⟨hlt0, hev0⟩ := hinv.rows r' hr' l'
                                          exact ⟨Nat.lt_of_lt_of_le hlt0 hext.1, by rw [eval_getD_extends hext init hlt0]; exact hev0⟩
                                        regs := fun u id' hu => by
                                          rw [symRegs_get_set] at hu
                                          by_cases heq : dst = u
                                          · subst heq; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu
                                            exact ⟨hid, res, by simp, by rw [hres, hbev, ← hvau, ← hmEv, ← haddrEq]⟩
                                          · simp only [heq, ↓reduceIte] at hu
                                            obtain ⟨hlt0, w0, hw0, hw0v⟩ := hinv.regs u id' hu
                                            exact ⟨Nat.lt_of_lt_of_le hlt0 hext.1, w0, by rw [env_insert_ne heq]; exact hw0,
                                              by rw [eval_getD_extends hext init hlt0]; exact hw0v⟩
                                        rmOk := fun r' hr' l' hmk => by
                                          by_cases hrr : r' = r
                                          · subst hrr
                                            have hgetR : (markMask st.readMask r' lane)[r']! = (st.readMask[r']!).set lane true := by
                                              simp [markMask, Array.getElem?_eq_getElem (by omega : r' < st.readMask.size),
                                                Array.getElem!_eq_getD, Array.getD, hrmSz, hr']
                                            rw [hgetR, row4_get_set] at hmk
                                            by_cases hll : l' = lane
                                            · subst hll; rw [← haddrEq, ← hinv.perms.1]; exact hperm
                                            · simp only [hll, ↓reduceIte] at hmk; exact hinv.rmOk r' hr' l' hmk
                                          · have hgetR : (markMask st.readMask r lane)[r']! = st.readMask[r']! := by
                                              have hlt1 : r < st.readMask.size := by omega
                                              have hlt2 : r' < st.readMask.size := by omega
                                              simp [markMask, Array.getElem?_eq_getElem hlt1,
                                                Array.getElem!_eq_getD, Array.getD, hlt2, Array.set!_eq_setIfInBounds,
                                                Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
                                            rw [hgetR] at hmk; exact hinv.rmOk r' hr' l' hmk
                                        wmOk := hinv.wmOk
                                        envDead := envDead_insert hinv.envDead (hdIn dst (by simp [Inst.defs]))
                                      }, hext⟩
                                    · simp at hrd
                                  · cases hsym
                              | i c =>
                                  simp only [symStepScalar] at hsym
                                  split at hsym
                                  · rename_i hws
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hws
                                    obtain ⟨hw, hsrc⟩ := hws
                                    split at hsym
                                    · rename_i hfm
                                      simp only [Bool.or_eq_true, beq_iff_eq] at hfm
                                      cases hbop : U32BinOp.ofMnemonic? o.mn with
                                      | some bop =>
                                          simp only [hbop, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                          obtain ⟨ia, hia, rfl⟩ := hsym
                                          obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                          have hoEq : o = { mn := (toAluOp bop).mnemonic, w := .w32, form := o.form, src := .w32 } := by
                                            cases o with
                                            | mk mn w form src =>
                                                simp only at hw hsrc hbop
                                                subst hw hsrc
                                                rw [ofMnemonic_eq hbop]
                                          rw [hoEq] at hex
                                          have hrun := exec_aluI (toAluOp bop) (w := .w32) (.inl rfl) (form := o.form) hfm (x := dst) c (mem := mem) (ctx := ctx) hva
                                          rw [hrun] at hex; cases hex
                                          obtain ⟨hic, hwf1, hext1, hcev⟩ := mkConst_spec hinv.wf c.toUInt32 init
                                          let p1 := LaneDag.mkConst st.dag c.toUInt32
                                          obtain ⟨hid, hwf2, hext2, hbev⟩ := mkBin_spec hwf1 bop (Nat.lt_of_lt_of_le hialt hext1.1) hic init
                                          have hval : (Width.w32.truncate ((toAluOp bop).eval va c)).toUInt32 =
                                              (LaneDag.eval (LaneDag.mkBin p1.2 bop ia p1.1).2 init).getD (LaneDag.mkBin p1.2 bop ia p1.1).1 0 := by
                                            rw [hbev, eval_getD_extends hext1 init hialt, hcev, ← hvau]
                                            exact aluOp_w32_toUInt32 bop va c
                                          exact mkRegStep (by simp [Inst.defs]) hid hwf2 (hext1.trans hext2) hval rfl rfl rfl
                                      | none =>
                                          simp only [hbop] at hsym
                                          split at hsym
                                          · rename_i hfmi
                                            have hfmi' : o.form = .MI := beq_iff_eq.1 hfmi
                                            cases hmn : o.mn with
                                            | shl =>
                                                simp only [hmn, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                                obtain ⟨ia, hia, rfl⟩ := hsym
                                                obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                                have hoEq : o = { mn := X86.ShiftOp.shl.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                  cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                rw [hoEq] at hex
                                                have hrun := exec_shiftI .shl .w32 (x := dst) c (mem := mem) (ctx := ctx) hva
                                                rw [hrun] at hex; cases hex
                                                obtain ⟨hid, hwf', hext, hev⟩ := mkShl_spec hinv.wf hialt (c.toNat % 32) init
                                                have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_mod _ _
                                                exact mkRegStep (by simp [Inst.defs]) hid hwf' hext
                                                  (by rw [hev, hmod, ← hvau]; exact shiftResult_shl_w32 va c) rfl rfl rfl
                                            | shr =>
                                                simp only [hmn, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                                obtain ⟨ia, hia, rfl⟩ := hsym
                                                obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                                have hoEq : o = { mn := X86.ShiftOp.shr.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                  cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                rw [hoEq] at hex
                                                have hrun := exec_shiftI .shr .w32 (x := dst) c (mem := mem) (ctx := ctx) hva
                                                rw [hrun] at hex; cases hex
                                                obtain ⟨hid, hwf', hext, hev⟩ := mkShr_spec hinv.wf hialt (c.toNat % 32) init
                                                have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_mod _ _
                                                exact mkRegStep (by simp [Inst.defs]) hid hwf' hext
                                                  (by rw [hev, hmod, ← hvau]; exact shiftResult_shr_w32 va c) rfl rfl rfl
                                            | ror =>
                                                simp only [hmn, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                                obtain ⟨ia, hia, rfl⟩ := hsym
                                                obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                                have hoEq : o = { mn := X86.RotateOp.ror.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                  cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                rw [hoEq] at hex
                                                have hrun := exec_rotateI .ror .w32 (x := dst) c (mem := mem) (ctx := ctx) hva
                                                rw [hrun] at hex; cases hex
                                                obtain ⟨hid, hwf', hext, hev⟩ := mkRor_spec hinv.wf hialt (c.toNat % 32) init
                                                have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_mod _ _
                                                exact mkRegStep (by simp [Inst.defs]) hid hwf' hext
                                                  (by rw [hev, hmod, ← hvau]; exact rotateResult_ror_w32 va c) rfl rfl rfl
                                            | rol =>
                                                simp only [hmn, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                                obtain ⟨ia, hia, rfl⟩ := hsym
                                                obtain ⟨hialt, va, hva, hvau⟩ := hinv.regs ra ia hia
                                                have hoEq : o = { mn := X86.RotateOp.rol.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                  cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                rw [hoEq] at hex
                                                have hrun := exec_rotateI .rol .w32 (x := dst) c (mem := mem) (ctx := ctx) hva
                                                rw [hrun] at hex; cases hex
                                                by_cases hz : c.toNat % 32 = 0
                                                · have hif : (c.toNat % 32 == 0) = true := beq_iff_eq.2 hz
                                                  have hstEq : (let p := if (c.toNat % 32 == 0) = true then (ia, st.dag) else LaneDag.mkRor st.dag ia (32 - c.toNat % 32)
                                                      ({ st with dag := p.2, regs := st.regs.set dst p.1 } : SymScalarState)) =
                                                      { st with dag := st.dag, regs := st.regs.set dst ia } := by simp [hif]
                                                  exact mkRegStep (by simp [Inst.defs]) hialt hinv.wf (DagExtends.refl _)
                                                    (by rw [rotateResult_rol_w32, hif]; simpa using hvau) rfl rfl hstEq
                                                · have hif : (c.toNat % 32 == 0) = false := beq_false_of_ne hz
                                                  obtain ⟨hid, hwf', hext, hev⟩ := mkRor_spec hinv.wf hialt (32 - c.toNat % 32) init
                                                  have hlt32 : 32 - c.toNat % 32 < 32 := by omega
                                                  have hmod : (32 - c.toNat % 32) % 32 = 32 - c.toNat % 32 := Nat.mod_eq_of_lt hlt32
                                                  have hstEq : (let p := if (c.toNat % 32 == 0) = true then (ia, st.dag) else LaneDag.mkRor st.dag ia (32 - c.toNat % 32)
                                                      ({ st with dag := p.2, regs := st.regs.set dst p.1 } : SymScalarState)) =
                                                      { st with dag := (LaneDag.mkRor st.dag ia (32 - c.toNat % 32)).2,
                                                                regs := st.regs.set dst (LaneDag.mkRor st.dag ia (32 - c.toNat % 32)).1 } := by simp [hif]
                                                  exact mkRegStep (by simp [Inst.defs]) hid hwf' hext
                                                    (by rw [rotateResult_rol_w32, hif]; simpa [hev, hmod, hvau]) rfl rfl hstEq
                                            | _ => simp [hmn] at hsym
                                          · cases hsym
                                    · cases hsym
                                  · cases hsym
                          | _ => simp [symStepScalar] at hsym
  | _ => simp [symStepScalar] at hsym


end IxCC.Xv.Select.Proof.RegSimd
