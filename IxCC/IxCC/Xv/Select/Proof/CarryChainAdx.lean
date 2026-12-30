import IxCC.Xv.Select.CarryChain
import IxCC.Xv.Select.Proof.CarryChain
import IxCC.Xv.Select.Proof.ChainExec
import IxCC.Xv.Select.Proof.Pending
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Certified ADX Dual-Carry Chain Fusion (`Proof.CarryChainAdx`)

Proves semantic preservation (`optAdxProgram_eval_eq`, `optAdxProgram_sim`,
`optProgramWith_eval_eq`, `optProgramWith_sim`) for `CarryChain.optAdxProgram`
and `CarryChain.optProgramWith (isa : IsaTarget)`.
-/

namespace IxCC.Xv.Select.Proof.CarryChainAdx

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (GPR Memory)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.CarryChain
open IxCC.Xv.Select.Proof

/-! ## 1. Pure carry-chain specification & `EnvRel` -/

private def EnvRel (ρ σ : Env) : Prop :=
  ∀ x : VReg, ρ[x]? = σ[x]?

private theorem EnvRel.refl (ρ : Env) : EnvRel ρ ρ := fun _ => rfl

private theorem EnvRel.trans {ρ σ τ : Env} (h1 : EnvRel ρ σ) (h2 : EnvRel σ τ) : EnvRel ρ τ :=
  fun x => (h1 x).trans (h2 x)

private theorem EnvRel.insert {ρ σ : Env} (h : EnvRel ρ σ) (x : VReg) (v : Word) :
    EnvRel (ρ.insert x v) (σ.insert x v) := by
  intro r
  by_cases hxr : x = r
  · subst hxr; simp
  · simp [Std.HashMap.getElem?_insert, hxr, h r]

private def carryBit (l r : Word) (c : Bool) : Bool :=
  decide (2 ^ 64 ≤ l.toNat + r.toNat + (if c then 1 else 0))

private def sumWord (l r : Word) (c : Bool) : Word :=
  l + r + (if c then 1 else 0)

private def insertList (ρ : Env) : List (VReg × Word) → Env
  | [] => ρ
  | (x, w) :: rest => insertList (ρ.insert x w) rest

private theorem insertList_append (ρ : Env) (xs ys : List (VReg × Word)) :
    insertList ρ (xs ++ ys) = insertList (insertList ρ xs) ys := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons p xs ih => exact ih (ρ.insert p.1 p.2)

private theorem insertList_lookup_not_mem {ρ : Env} {xs : List (VReg × Word)} {x : VReg}
    (hx : x ∉ xs.map Prod.fst) : (insertList ρ xs)[x]? = ρ[x]? := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons p xs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [insertList, ih hx.2]
      have hne : p.1 ≠ x := fun h => hx.1 h.symm
      simp [Std.HashMap.getElem?_insert, hne]

private theorem insertList_lookup_mem_nodup {ρ : Env} {xs : List (VReg × Word)} {x : VReg} {w : Word}
    (hnd : (xs.map Prod.fst).Nodup) (hmem : (x, w) ∈ xs) :
    (insertList ρ xs)[x]? = some w := by
  induction xs generalizing ρ with
  | nil => cases hmem
  | cons p xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hmem with rfl | htl
      · rw [insertList, insertList_lookup_not_mem hnd.1]; simp
      · exact ih hnd.2 htl

private theorem readBack_eq_insertList (core : X86.Core) (ρ : Env) (rs : List (VReg × GPR)) :
    readBack core ρ rs = insertList ρ (rs.map fun p => (p.1, core.readReg p.2)) := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons p rs ih => exact ih (ρ.insert p.1 (core.readReg p.2))

private theorem readBack_congr (core : X86.Core) {ρ σ : Env} (h : EnvRel ρ σ) (rs : List (VReg × GPR)) :
    EnvRel (readBack core ρ rs) (readBack core σ rs) := by
  induction rs generalizing ρ σ with
  | nil => exact h
  | cons p rs ih => exact ih (h.insert p.1 (core.readReg p.2))

private theorem insertList_envRel {ρ σ : Env} (h : EnvRel ρ σ) (xs : List (VReg × Word)) :
    EnvRel (insertList ρ xs) (insertList σ xs) := by
  induction xs generalizing ρ σ with
  | nil => exact h
  | cons p xs ih => exact ih (h.insert p.1 p.2)

private theorem insertList_perm_eq {ρ : Env} {xs ys : List (VReg × Word)}
    (hndX : (xs.map Prod.fst).Nodup) (hndY : (ys.map Prod.fst).Nodup)
    (hsub1 : ∀ p ∈ xs, p ∈ ys) (hsub2 : ∀ p ∈ ys, p ∈ xs) :
    EnvRel (insertList ρ xs) (insertList ρ ys) := by
  intro k
  by_cases hk : k ∈ xs.map Prod.fst
  · obtain ⟨⟨k', w⟩, hmem, hkEq⟩ := List.mem_map.1 hk
    simp only at hkEq; subst hkEq
    rw [insertList_lookup_mem_nodup hndX hmem,
        insertList_lookup_mem_nodup hndY (hsub1 _ hmem)]
  · have hkY : k ∉ ys.map Prod.fst := by
      intro hmemY
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmemY
      exact hk (List.mem_map.2 ⟨p, hsub2 p hp, hpe⟩)
    rw [insertList_lookup_not_mem hk, insertList_lookup_not_mem hkY]

private theorem mem_interleaveParts_iff {α : Type} (xs ys : List α) (x : α) :
    x ∈ interleaveParts xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [interleaveParts]
  | cons a as ih =>
      cases ys with
      | nil => simp [interleaveParts]
      | cons b bs =>
          simp only [interleaveParts, List.mem_cons]
          rw [ih bs]
          constructor
          · intro h; rcases h with rfl | rfl | h1 | h2
            · exact .inl (.inl rfl)
            · exact .inr (.inl rfl)
            · exact .inl (.inr h1)
            · exact .inr (.inr h2)
          · intro h; rcases h with (rfl | h1) | (rfl | h2)
            · exact .inl rfl
            · exact .inr (.inr (.inl h1))
            · exact .inr (.inl rfl)
            · exact .inr (.inr (.inr h2))

private theorem map_interleaveParts {α β : Type} (f : α → β) (xs ys : List α) :
    (interleaveParts xs ys).map f = interleaveParts (xs.map f) (ys.map f) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
      cases ys with
      | nil => rfl
      | cons b bs => simp [interleaveParts, ih bs]

private theorem interleaveParts_nil_right {α : Type} (xs : List α) : interleaveParts xs [] = xs := by
  cases xs <;> rfl

private theorem readReg_setReg_eq (c : X86.Core) (r : GPR) (v : Word) :
    (c.setReg r v).readReg r = v := by
  simp [X86.Core.readReg, X86.Core.setReg, X86.Registers.set]

private theorem readReg_setReg_ne (c : X86.Core) {r₁ r₂ : GPR} (h : r₁ ≠ r₂) (v : Word) :
    (c.setReg r₂ v).readReg r₁ = c.readReg r₁ := by
  simp [X86.Core.readReg, X86.Core.setReg, X86.Registers.set, h]

private theorem flatMap_map_fst (aps : List (APart VReg)) :
    (aps.map fun q => (q.1, q.2.map (Bound.map Prod.fst))).flatMap (·.2) =
      (aps.flatMap (·.2)).map (Bound.map Prod.fst) := by
  induction aps with
  | nil => rfl
  | cons a as ih => simp [List.map_append, ih]

private theorem bindParts_cons_inv {p : X86.Op × List VReg × List (XArg VReg)}
    {ps : List (X86.Op × List VReg × List (XArg VReg))} {bp : List (X86.Op × List (Bound VReg))}
    (h : bindParts (p :: ps) = some bp) :
    ∃ b0 bs, bindRow p.1 p.2.1 p.2.2 = some b0 ∧ bindParts ps = some bs ∧ bp = (p.1, b0) :: bs := by
  simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨o0, b0⟩, ⟨b0', hb0, hEq⟩, bs, hbs, rfl⟩ := h
  cases hEq
  exact ⟨b0, bs, hb0, hbs, rfl⟩

private theorem nodup_interleaveParts {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ x ∈ xs, x ∉ ys) :
    (interleaveParts xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simpa [interleaveParts] using hy
  | cons a as ih =>
      cases ys with
      | nil => simpa [interleaveParts] using hx
      | cons b bs =>
          simp only [List.nodup_cons] at hx hy
          simp only [interleaveParts, List.nodup_cons, List.mem_cons, mem_interleaveParts_iff, not_or]
          have hab : a ≠ b := fun h => hd a (.head _) (h ▸ .head _)
          have habs : a ∉ bs := fun h => hd a (.head _) (.tail _ h)
          have hbas : b ∉ as := fun h => hd b (.tail _ h) (.head _)
          refine ⟨⟨hab, hx.1, habs⟩, ⟨hbas, hy.1⟩,
            ih hx.2 hy.2 (fun z hz hzb => hd z (.tail _ hz) (.tail _ hzb))⟩

/-! ## 2. Row-level `execRow` lemmas -/

private theorem flags_merge_unchanged (fl : X86.ByteEval.Flags) :
    X86.ByteEval.Flags.merge (fun _ => .unchanged) fl {} = fl := by
  cases fl; rfl

private theorem execRow_testMI64 (r : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags) :
    ∃ fl', execRow testMI64 [.reg r, .imm 0] core fl = some (core, fl') ∧
      fl'.carry = some false ∧ fl'.overflow = some false := by
  refine ⟨X86.ByteEval.Flags.merge X86.Table.allSet fl
      (X86.ByteEval.aluFlags .and .w64 (core.readReg r) 0), ?_, ?_, ?_⟩
  · row_simp [testMI64, X86.Table.testDesc, X86.Table.testSem, X86.Width.truncate, X86.Width.mask,
      X86.Encode.truncate64, X86.signExtend32]
  · simp [X86.Table.allSet, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, X86.ByteEval.aluFlags, X86.ByteEval.resultFlags]
  · simp [X86.Table.allSet, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, X86.ByteEval.aluFlags, X86.ByteEval.resultFlags]

private theorem execRow_add64 {o : X86.Op} (ho : o = addMR64 ∨ o = addRM64)
    (r1 r2 : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags) :
    ∃ fl', execRow o [.reg r1, .reg r2] core fl =
      some (core.setReg r1 (sumWord (core.readReg r1) (core.readReg r2) false), fl') ∧
      fl'.carry = some (carryBit (core.readReg r1) (core.readReg r2) false) := by
  refine ⟨X86.ByteEval.Flags.merge X86.Table.allSet fl
      (X86.ByteEval.aluFlags .add .w64 (core.readReg r1) (core.readReg r2)), ?_, ?_⟩
  · rcases ho with rfl | rfl
    · row_simp [addMR64, X86.Table.arithDesc, X86.Table.addArith, X86.Table.aluSem, X86.AluOp.eval,
        X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, sumWord, UInt64.add_zero]
    · row_simp [addRM64, X86.Table.arithDesc, X86.Table.addArith, X86.Table.aluSem, X86.AluOp.eval,
        X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, sumWord, UInt64.add_zero]
  · simp only [X86.Table.allSet, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, carryBit]
    simpa using addFlags_carry64 (core.readReg r1) (core.readReg r2)

private theorem execRow_adc64 {o : X86.Op} (ho : o = adcMR64 ∨ o = adcRM64)
    (r1 r2 : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags) {cf : Bool} (hcf : fl.carry = some cf) :
    ∃ fl', execRow o [.reg r1, .reg r2] core fl =
      some (core.setReg r1 (sumWord (core.readReg r1) (core.readReg r2) cf), fl') ∧
      fl'.carry = some (carryBit (core.readReg r1) (core.readReg r2) cf) := by
  have hrest : (fl.restrict [.cf]).carry = some cf := by
    simpa [X86.ByteEval.Flags.restrict] using hcf
  refine ⟨X86.ByteEval.Flags.merge X86.Table.allSet fl
      (X86.ByteEval.adcFlags .w64 (core.readReg r1) (core.readReg r2) cf), ?_, ?_⟩
  · rcases ho with rfl | rfl
    · row_simp [adcMR64, X86.Table.adcDesc, X86.Table.carryArithDesc, X86.Table.adcSem, hrest,
        X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, sumWord]
    · row_simp [adcRM64, X86.Table.adcDesc, X86.Table.carryArithDesc, X86.Table.adcSem, hrest,
        X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, sumWord]
  · simp only [X86.Table.allSet, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, carryBit]
    exact adcFlags_carry64 (core.readReg r1) (core.readReg r2) cf

private theorem execRow_adcMI8_0 (r1 : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags)
    {cf : Bool} (hcf : fl.carry = some cf) :
    ∃ fl', execRow adcMI8_64 [.reg r1, .imm 0] core fl =
      some (core.setReg r1 (sumWord (core.readReg r1) 0 cf), fl') ∧
      fl'.carry = some (carryBit (core.readReg r1) 0 cf) := by
  have hrest : (fl.restrict [.cf]).carry = some cf := by
    simpa [X86.ByteEval.Flags.restrict] using hcf
  refine ⟨X86.ByteEval.Flags.merge X86.Table.allSet fl
      (X86.ByteEval.adcFlags .w64 (core.readReg r1) 0 cf), ?_, ?_⟩
  · row_simp [adcMI8_64, X86.Table.adcDesc, X86.Table.carryArithDesc, X86.Table.adcSem, hrest,
      X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, X86.Encode.truncate64, sumWord]
  · simp only [X86.Table.allSet, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, carryBit]
    exact adcFlags_carry64 (core.readReg r1) 0 cf

private theorem execRow_adcx64 (r1 r2 : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags)
    {cf of_ : Bool} (hcf : fl.carry = some cf) (hof : fl.overflow = some of_) :
    ∃ fl', execRow adcxRM64 [.reg r1, .reg r2] core fl =
      some (core.setReg r1 (sumWord (core.readReg r1) (core.readReg r2) cf), fl') ∧
      fl'.carry = some (carryBit (core.readReg r1) (core.readReg r2) cf) ∧
      fl'.overflow = some of_ := by
  have hrest : (fl.restrict [.cf]).carry = some cf := by
    simpa [X86.ByteEval.Flags.restrict] using hcf
  refine ⟨X86.ByteEval.Flags.merge X86.Table.cfOnlyEffect fl
      { carry := (X86.ByteEval.adcFlags .w64 (core.readReg r1) (core.readReg r2) cf).carry }, ?_, ?_, ?_⟩
  · row_simp [adcxRM64, X86.Op.adcxRM, X86.Table.adcxDesc, X86.Table.adcxSem, hrest,
      X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, sumWord]
  · simp only [X86.Table.cfOnlyEffect, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, carryBit]
    exact adcFlags_carry64 (core.readReg r1) (core.readReg r2) cf
  · simp [X86.Table.cfOnlyEffect, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, hof]

private theorem execRow_adox64 (r1 r2 : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags)
    {cf of_ : Bool} (hcf : fl.carry = some cf) (hof : fl.overflow = some of_) :
    ∃ fl', execRow adoxRM64 [.reg r1, .reg r2] core fl =
      some (core.setReg r1 (sumWord (core.readReg r1) (core.readReg r2) of_), fl') ∧
      fl'.carry = some cf ∧
      fl'.overflow = some (carryBit (core.readReg r1) (core.readReg r2) of_) := by
  have hrest : (fl.restrict [.of]).overflow = some of_ := by
    simpa [X86.ByteEval.Flags.restrict] using hof
  refine ⟨X86.ByteEval.Flags.merge X86.Table.ofOnlyEffect fl
      { overflow := (X86.ByteEval.adcFlags .w64 (core.readReg r1) (core.readReg r2) of_).carry }, ?_, ?_, ?_⟩
  · row_simp [adoxRM64, X86.Op.adoxRM, X86.Table.adoxDesc, X86.Table.adoxSem, hrest,
      X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, sumWord]
  · simp [X86.Table.ofOnlyEffect, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, hcf]
  · simp only [X86.Table.ofOnlyEffect, X86.FlagEffect.pick, X86.ByteEval.Flags.merge, carryBit]
    exact adcFlags_carry64 (core.readReg r1) (core.readReg r2) of_

private theorem execRow_setb (r : GPR) (core : X86.Core) (fl : X86.ByteEval.Flags)
    {cf : Bool} (hcf : fl.carry = some cf) (hzero : core.readReg r = 0) :
    execRow (X86.Op.setccM .unsignedLt) [.reg r] core fl =
      some (core.setReg r (if cf then 1 else 0), fl) := by
  have ht : (fl.restrict X86.Condition.unsignedLt.reads).test .unsignedLt = some cf := by
    rw [test_restrict]; simpa [X86.ByteEval.Flags.test] using hcf
  row_simp [X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem, ht, hzero,
    X86.Core.writeReg, X86.Width.truncate, X86.Width.mask, ite_and_255, flags_merge_unchanged]

/-! ## 3. Pure `evalCore` & `evalDual` specifications -/

private def evalCore (ρ : Env) : Bool → List (X86.Op × List VReg × List (XArg VReg)) →
    Option (List (VReg × Word) × Bool)
  | cf, [] => some ([], cf)
  | cf, (_, [dst], [.r a, .r b]) :: rest => do
      let va ← ρ[a]?
      let vb ← ρ[b]?
      let (outs, cf') ← evalCore ρ (carryBit va vb cf) rest
      some ((dst, sumWord va vb cf) :: outs, cf')
  | _, _ => none

private def evalDual (ρ : Env) : Bool → Bool → List (X86.Op × List VReg × List (XArg VReg)) →
    Option (List (VReg × Word) × Bool × Bool)
  | cf, of_, [] => some ([], cf, of_)
  | cf, of_, (o, [dst], [.r a, .r b]) :: rest =>
      if o == adcxRM64 then do
        let va ← ρ[a]?
        let vb ← ρ[b]?
        let (outs, cf', of_') ← evalDual ρ (carryBit va vb cf) of_ rest
        some ((dst, sumWord va vb cf) :: outs, cf', of_')
      else if o == adoxRM64 then do
        let va ← ρ[a]?
        let vb ← ρ[b]?
        let (outs, cf', of_') ← evalDual ρ cf (carryBit va vb of_) rest
        some ((dst, sumWord va vb of_) :: outs, cf', of_')
      else none
  | _, _, _ => none

private def trailOut (trail : Option (X86.Op × List VReg × List (XArg VReg))) (cf : Bool) :
    List (VReg × Word) :=
  match trail with
  | some (_, [c], []) => [(c, if cf then 1 else 0)]
  | _ => []

private theorem evalCore_cons_inv {ρ : Env} {cf cf' : Bool}
    {p : X86.Op × List VReg × List (XArg VReg)} {rest : List (X86.Op × List VReg × List (XArg VReg))}
    {outs : List (VReg × Word)} (h : evalCore ρ cf (p :: rest) = some (outs, cf')) :
    ∃ o dst a b va vb outs',
      p = (o, [dst], [.r a, .r b]) ∧
      ρ[a]? = some va ∧ ρ[b]? = some vb ∧
      evalCore ρ (carryBit va vb cf) rest = some (outs', cf') ∧
      outs = (dst, sumWord va vb cf) :: outs' := by
  rcases p with ⟨o, ds, as⟩
  cases ds with
  | nil => simp [evalCore] at h
  | cons dst ds' =>
      cases ds' with
      | cons _ _ => simp [evalCore] at h
      | nil =>
          cases as with
          | nil => simp [evalCore] at h
          | cons a1 as1 =>
              cases a1 with
              | m _ | i _ => simp [evalCore] at h
              | r a =>
                  cases as1 with
                  | nil => simp [evalCore] at h
                  | cons a2 as2 =>
                      cases a2 with
                      | m _ | i _ => simp [evalCore] at h
                      | r b =>
                          cases as2 with
                          | cons _ _ => simp [evalCore] at h
                          | nil =>
                              simp only [evalCore, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨va, hva, vb, hvb, ⟨outs', cf''⟩, hrest, rfl, rfl⟩ := h
                              exact ⟨o, dst, a, b, va, vb, outs', rfl, hva, hvb, hrest, rfl⟩

private theorem evalDual_cons_inv {ρ : Env} {cf of_ cf' of_' : Bool}
    {p : X86.Op × List VReg × List (XArg VReg)} {rest : List (X86.Op × List VReg × List (XArg VReg))}
    {outs : List (VReg × Word)} (h : evalDual ρ cf of_ (p :: rest) = some (outs, cf', of_')) :
    ∃ dst a b va vb outs',
      ρ[a]? = some va ∧ ρ[b]? = some vb ∧
      ((p = (adcxRM64, [dst], [.r a, .r b]) ∧
        evalDual ρ (carryBit va vb cf) of_ rest = some (outs', cf', of_') ∧
        outs = (dst, sumWord va vb cf) :: outs') ∨
       (p = (adoxRM64, [dst], [.r a, .r b]) ∧
        evalDual ρ cf (carryBit va vb of_) rest = some (outs', cf', of_') ∧
        outs = (dst, sumWord va vb of_) :: outs')) := by
  rcases p with ⟨o, ds, as⟩
  cases ds with
  | nil => simp [evalDual] at h
  | cons dst ds' =>
      cases ds' with
      | cons _ _ => simp [evalDual] at h
      | nil =>
          cases as with
          | nil => simp [evalDual] at h
          | cons a1 as1 =>
              cases a1 with
              | m _ | i _ => simp [evalDual] at h
              | r a =>
                  cases as1 with
                  | nil => simp [evalDual] at h
                  | cons a2 as2 =>
                      cases a2 with
                      | m _ | i _ => simp [evalDual] at h
                      | r b =>
                          cases as2 with
                          | cons _ _ => simp [evalDual] at h
                          | nil =>
                              simp only [evalDual] at h
                              split at h
                              · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
                                obtain ⟨va, hva, vb, hvb, ⟨outs', c', o'⟩, hrest, rfl, rfl, rfl⟩ := h
                                exact ⟨dst, a, b, va, vb, outs', hva, hvb, .inl ⟨rfl, hrest, rfl⟩⟩
                              · split at h
                                · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                                  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
                                  obtain ⟨va, hva, vb, hvb, ⟨outs', c', o'⟩, hrest, rfl, rfl, rfl⟩ := h
                                  exact ⟨dst, a, b, va, vb, outs', hva, hvb, .inr ⟨rfl, hrest, rfl⟩⟩
                                · cases h

private theorem evalCore_defs {ρ : Env} :
    ∀ {cf : Bool} {rows : List (X86.Op × List VReg × List (XArg VReg))}
      {outs : List (VReg × Word)} {cf' : Bool},
      evalCore ρ cf rows = some (outs, cf') →
      outs.map Prod.fst = rows.flatMap (·.2.1)
  | _, [], outs, _, h => by simp [evalCore] at h; obtain ⟨rfl, _⟩ := h; rfl
  | cf, p :: rest, outs, cf', h => by
      obtain ⟨o, dst, a, b, va, vb, outs', rfl, _, _, hrest, rfl⟩ := evalCore_cons_inv h
      simp [evalCore_defs hrest]

private theorem evalCore_env_agree {ρ σ : Env} :
    ∀ {cf : Bool} {rows : List (X86.Op × List VReg × List (XArg VReg))},
      (∀ u ∈ rows.flatMap (fun p => xargsRegs p.2.2), ρ[u]? = σ[u]?) →
      evalCore ρ cf rows = evalCore σ cf rows
  | _, [], _ => rfl
  | cf, (o, ds, as) :: rest, hag => by
      cases ds with
      | nil => rfl
      | cons dst ds' =>
          cases ds' with
          | cons _ _ => rfl
          | nil =>
              cases as with
              | nil => rfl
              | cons a1 as1 =>
                  cases a1 with
                  | m _ | i _ => rfl
                  | r a =>
                      cases as1 with
                      | nil => rfl
                      | cons a2 as2 =>
                          cases a2 with
                          | m _ | i _ => rfl
                          | r b =>
                              cases as2 with
                              | cons _ _ => rfl
                              | nil =>
                                  have ha : ρ[a]? = σ[a]? := hag a (by simp [xargsRegs, XArg.regs])
                                  have hb : ρ[b]? = σ[b]? := hag b (by simp [xargsRegs, XArg.regs])
                                  have hrest : ∀ u ∈ rest.flatMap (fun p => xargsRegs p.2.2), ρ[u]? = σ[u]? :=
                                    fun u hu => hag u (List.mem_append_right _ hu)
                                  simp only [evalCore, ha, hb]
                                  cases σ[a]? <;> cases σ[b]? <;> simp [evalCore_env_agree hrest]

private theorem evalDual_interleaveParts {ρ : Env} :
    ∀ (a1 a2 : List (X86.Op × List VReg × List (XArg VReg)))
      {cf of_ cf' of_' : Bool} {outs1 outs2 : List (VReg × Word)},
      (∀ p ∈ a1, p.1 = adcxRM64) →
      (∀ p ∈ a2, p.1 = adoxRM64) →
      evalCore ρ cf a1 = some (outs1, cf') →
      evalCore ρ of_ a2 = some (outs2, of_') →
      evalDual ρ cf of_ (interleaveParts a1 a2) = some (interleaveParts outs1 outs2, cf', of_')
  | [], [], cf, of_, cf', of_', outs1, outs2, _, _, h1, h2 => by
      simp [evalCore] at h1 h2; obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; rfl
  | [], p :: b2, cf, of_, cf', of_', outs1, outs2, _, ho2, h1, h2 => by
      simp [evalCore] at h1; obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨o, dst, a, b, va, vb, o2', rfl, hva, hvb, hrest, rfl⟩ := evalCore_cons_inv h2
      have ho : o = adoxRM64 := ho2 _ (.head _); subst ho
      have hih := evalDual_interleaveParts [] b2 (cf := cf) (fun _ h => nomatch h)
        (fun q hq => ho2 q (.tail _ hq)) rfl hrest
      have hne : (adoxRM64 == adcxRM64) = false := by decide
      simp only [interleaveParts] at hih ⊢
      simp [evalDual, hne, hva, hvb, hih]
  | p :: b1, [], cf, of_, cf', of_', outs1, outs2, ho1, _, h1, h2 => by
      simp [evalCore] at h2; obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨o, dst, a, b, va, vb, o1', rfl, hva, hvb, hrest, rfl⟩ := evalCore_cons_inv h1
      have ho : o = adcxRM64 := ho1 _ (.head _); subst ho
      have hih := evalDual_interleaveParts b1 [] (of_ := of_) (fun q hq => ho1 q (.tail _ hq))
        (fun _ h => nomatch h) hrest rfl
      rw [interleaveParts_nil_right, interleaveParts_nil_right] at hih
      simp only [interleaveParts]
      simp [evalDual, hva, hvb, hih]
  | p1 :: b1, p2 :: b2, cf, of_, cf', of_', outs1, outs2, ho1, ho2, h1, h2 => by
      obtain ⟨o1, dst1, a1r, b1r, va1, vb1, o1', rfl, hva1, hvb1, hr1, rfl⟩ := evalCore_cons_inv h1
      obtain ⟨o2, dst2, a2r, b2r, va2, vb2, o2', rfl, hva2, hvb2, hr2, rfl⟩ := evalCore_cons_inv h2
      have ho1' : o1 = adcxRM64 := ho1 _ (.head _); subst ho1'
      have ho2' : o2 = adoxRM64 := ho2 _ (.head _); subst ho2'
      have hih := evalDual_interleaveParts b1 b2
        (fun q hq => ho1 q (.tail _ hq)) (fun q hq => ho2 q (.tail _ hq)) hr1 hr2
      have hne : (adoxRM64 == adcxRM64) = false := by decide
      simp [interleaveParts, evalDual, hne, hva1, hvb1, hva2, hvb2, hih]

/-! ## 4. `chainSpliceOk` & `execBound_run` bridge -/

private theorem boundNeed_eq (b : Bound VReg) : boundNeed b = b.need := by
  cases b with
  | input s a => cases a <;> rfl
  | _ => rfl

private theorem fixedUse_nodup_of_fixed_nil {bs : List (Bound VReg)}
    (hfx : bs.filterMap Bound.fixed? = []) : (bs.filterMap Bound.fixedUse?).Nodup := by
  have : bs.filterMap Bound.fixedUse? = [] := by
    rw [List.filterMap_eq_nil_iff] at hfx ⊢
    intro b hb
    have h0 := hfx b hb
    cases b <;> simp_all [Bound.fixed?, Bound.fixedUse?]
  rw [this]; exact List.nodup_nil

private theorem splitTrailingSetb_spec {parts init : List (X86.Op × List VReg × List (XArg VReg))} {c : VReg}
    (h : splitTrailingSetb parts = some (init, c)) :
    parts = init ++ [(X86.Op.setccM .unsignedLt, [c], [])] := by
  induction parts generalizing init with
  | nil => simp [splitTrailingSetb] at h
  | cons p rest ih =>
      cases rest with
      | nil =>
          rcases p with ⟨o, ds, as⟩
          cases ds with
          | nil => simp [splitTrailingSetb] at h
          | cons d ds' =>
              cases ds' with
              | cons _ _ => simp [splitTrailingSetb] at h
              | nil =>
                  cases as with
                  | cons _ _ => simp [splitTrailingSetb] at h
                  | nil =>
                      simp only [splitTrailingSetb] at h
                      split at h
                      · rename_i ho; simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h; simp [beq_iff_eq] at ho; rw [ho]; rfl
                      · cases h
      | cons q qs =>
          simp only [splitTrailingSetb] at h
          cases hs : splitTrailingSetb (q :: qs) with
          | none => simp [hs] at h
          | some res =>
              obtain ⟨init', c'⟩ := res
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; simp [ih hs]

private theorem bindRow_uses_sub {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ x ∈ bs.flatMap Bound.uses, x ∈ xargsRegs args := by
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
  intro x hx
  obtain ⟨b, hb', hxb⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 hb' with hb' | hb'
  · exact h1 b hb' x hxb
  · exact h2 x (himp _ _ _ _ hi1 b hb' x hxb)

private theorem execBound_uses_defined {parts : List (X86.Op × List (Bound VReg))}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (h : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∀ x ∈ (parts.flatMap (·.2)).flatMap Bound.uses, ∃ w, ρ[x]? = some w := by
  unfold execBound at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, p⟩, hpl, vals, hvals, _⟩ := h
  have hpl' := hpl
  rw [← parts_map_id (parts := parts)] at hpl'
  obtain ⟨aps, hmap, -, -, -, hloads, -⟩ := placeParts_spec (f := id) hpl'
  simp only [id] at hloads
  intro x hx
  have hbs : parts.flatMap (·.2) = (aps.flatMap (·.2)).map (Bound.map Prod.fst) := by
    rw [← hmap, flatMap_map_fst]
  rw [hbs] at hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨b', ⟨b, hb, rfl⟩, hxb⟩ := hx
  rw [Bound.uses_map, List.mem_map] at hxb
  obtain ⟨q, hq, rfl⟩ := hxb
  have hql : (q.2, q.1) ∈ p.loads := by
    rw [hloads]; simp only [List.mem_append, List.mem_reverse, List.mem_map]
    exact .inl ⟨q, List.mem_flatMap.2 ⟨b, List.mem_flatMap.2 hb, hq⟩, rfl⟩
  have hmemLoad : ∀ {xs : List (GPR × VReg)} {ys : List (GPR × Word)},
      xs.mapM (loadValue ρ) = some ys → ∀ p ∈ xs, ∃ v, loadValue ρ p = some v := by
    intro xs ys hm; induction xs generalizing ys with
    | nil => intro _ hp; cases hp
    | cons a as ih =>
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨y, hy, ys', hys', rfl⟩ := hm
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp'
        · exact ⟨y, hy⟩
        · exact ih hys' p hp'
  obtain ⟨v, hv⟩ := hmemLoad hvals _ hql
  simp only [loadValue, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hv
  obtain ⟨w, hw, _⟩ := hv; exact ⟨w, hw⟩

private theorem chainSpliceOk_run {parts : List (X86.Op × List VReg × List (XArg VReg))}
    {ρ : Env} {mem : Memory} {ctx : Word}
    (hok : chainSpliceOk parts = true)
    (hdef : ∀ x ∈ parts.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[x]? = some w) :
    ∃ (bp : List (X86.Op × List (Bound VReg))) (aps : List (APart VReg))
      (margs : List (X86.Op × List X86.Arg)) (core : X86.Core),
      bindParts parts = some bp ∧
      aps.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp ∧
      (∀ q ∈ aps, ∀ b ∈ q.2, b.Assigned) ∧
      (∀ q ∈ aps, ∀ b ∈ q.2, b.fixed? = none) ∧
      aps.mapM APart.args = some margs ∧
      core.memory = mem ∧ core.readReg .r15 = ctx ∧
      ((aps.flatMap (·.2)).flatMap Bound.taken).Nodup ∧
      (∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2)) ∧
      (∀ b ∈ aps.flatMap (·.2), ∀ q ∈ b.outputs, core.readReg q.2 = 0) ∧
      Inst.exec ρ mem ctx (.chain parts) =
        (execRows margs core).map fun r =>
          (readBack r.1 ρ (((aps.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, q.2)), r.1.memory) := by
  cases hbp : bindParts parts with
  | none => simp [chainSpliceOk, hbp] at hok
  | some bp =>
      simp only [chainSpliceOk, hbp, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
        Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false] at hok
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hfx⟩, hneed⟩, _⟩, _⟩ := hok
      have hneed' : ((bp.flatMap (·.2)).map Bound.need).sum ≤
          (scratch.filter (!(fixedRegs bp).contains ·)).length := by
        have hfx0 : fixedRegs bp = [] := by
          unfold fixedRegs
          have hfm : ∀ (xs : List (X86.Op × List (Bound VReg))),
              xs.flatMap (fun part => part.2.filterMap Bound.fixed?) =
                (xs.flatMap (·.2)).filterMap Bound.fixed? := by
            intro xs; induction xs with
            | nil => rfl
            | cons x xs ih => simp [List.filterMap_append, ih]
          rw [hfm]; exact hfx
        rw [hfx0]
        have hbn : (bp.flatMap (·.2)).map Bound.need = (bp.flatMap (·.2)).map boundNeed := by
          congr 1; funext b; exact (boundNeed_eq b).symm
        rw [hbn]
        have h14 : ((bp.flatMap (·.2)).map boundNeed).sum ≤ 14 := Nat.le_trans hneed (by decide)
        simpa [scratch] using h14
      have husesSub : ∀ x ∈ (bp.flatMap (·.2)).flatMap Bound.uses,
          x ∈ parts.flatMap (fun p => xargsRegs p.2.2) := by
        have hbindSub : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg)))
            (bs : List (X86.Op × List (Bound VReg))),
            bindParts ps = some bs →
            ∀ x ∈ (bs.flatMap (·.2)).flatMap Bound.uses, x ∈ ps.flatMap (fun p => xargsRegs p.2.2) := by
          intro ps bs h; induction ps generalizing bs with
          | nil => simp [bindParts] at h; subst h; intro x hx; cases hx
          | cons p ps ih =>
              obtain ⟨b0, bs', hb0, hbs', rfl⟩ := bindParts_cons_inv h
              intro x hx; simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hx ⊢
              rcases hx with hx1 | hx2
              · exact .inl (bindRow_uses_sub hb0 x hx1)
              · exact .inr (ih bs' hbs' x hx2)
        exact hbindSub parts bp hbp
      obtain ⟨aps, margs, core, hmap, hass, hargs, hmem, hctx, htk, htkm, huse, hout, hrun⟩ :=
        execBound_run (parts := bp) (ρ := ρ) (mem := mem) (ctx := ctx) hneed'
          (fun x hx => hdef x (husesSub x hx)) (fixedUse_nodup_of_fixed_nil hfx)
      have hfxAll : ∀ q ∈ aps, ∀ b ∈ q.2, b.fixed? = none := by
        intro q hq b hb
        have hbm : b.map Prod.fst ∈ bp.flatMap (·.2) := by
          rw [← hmap, flatMap_map_fst]; exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨q, hq, hb⟩)
        rw [List.filterMap_eq_nil_iff] at hfx
        have h0 := hfx (b.map Prod.fst) hbm
        rw [Bound.fixed?_map] at h0; exact h0
      refine ⟨bp, aps, margs, core, rfl, hmap, hass, hfxAll, hargs, hmem, hctx, htk, ?_, hout, ?_⟩
      · intro q hq
        refine huse q hq ?_
        obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
        by_cases hfu : q ∈ b.freeUses
        · have hqt : q.2 ∈ b.taken := by
            rw [Bound.taken_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hfu)
          exact fun e => r15_not_mem_scratch (e ▸ (htkm b hb q.2 hqt).1)
        · obtain ⟨ap, hap, hbap⟩ := List.mem_flatMap.1 hb
          obtain ⟨i, hi, -⟩ := Bound.uses_fixed (hass ap hap b hbap) hqb hfu
          rw [hfxAll ap hap b hbap] at hi; cases hi
      · simp only [Inst.exec, bind, hbp, Option.bind_some, hrun]
        cases execRows margs core <;> rfl

/-! ## 5. Machine-row folding for original chains & fused ADX dual-carry chains -/

private theorem bound_use_in_taken {b : Bound (VReg × GPR)} (hnf : b.fixed? = none)
    {q : VReg × GPR} (hq : q ∈ b.uses) : q.2 ∈ b.taken := by
  cases b with
  | input _ a =>
      cases a with
      | r _ => simp [Bound.uses, XArg.regs] at hq; subst hq; simp [Bound.taken, XArg.regs]
      | m _ => simp only [Bound.uses, XArg.regs] at hq; simp only [Bound.taken, XArg.regs]; exact List.mem_map.2 ⟨q, hq, rfl⟩
      | i _ => simp [Bound.uses, XArg.regs] at hq
  | output _ _ => simp [Bound.uses] at hq
  | tied _ _ _ => simp [Bound.uses] at hq; subst hq; simp [Bound.taken]
  | memory _ _ => simp only [Bound.uses] at hq; simp only [Bound.taken]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ => simp [Bound.fixed?] at hnf

private theorem bound_def_in_taken {b : Bound (VReg × GPR)} (ha : b.Assigned) (hnf : b.fixed? = none)
    {q : VReg × GPR} (hq : q ∈ b.defs) : q.2 ∈ b.taken := by
  cases b with
  | input _ _ | memory _ _ => simp [Bound.defs] at hq
  | output _ _ => simp [Bound.defs] at hq; subst hq; simp [Bound.taken]
  | tied _ _ _ => simp [Bound.defs] at hq; subst hq; simp [Bound.Assigned] at ha; simp [Bound.taken, ha]
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ => simp [Bound.fixed?] at hnf

private theorem convertAdxRow_bindRow {isFirst : Bool} {targetOp : X86.Op} {zeroReg? : Option VReg}
    {p conv : X86.Op × List VReg × List (XArg VReg)}
    (hc : convertAdxRow isFirst targetOp zeroReg? p = some conv) :
    (∃ o dst a b,
      p = (o, [dst], [.r a, .r b]) ∧
      conv = (targetOp, [dst], [.r a, .r b]) ∧
      (if isFirst then (o = addMR64 ∨ o = addRM64) else (o = adcMR64 ∨ o = adcRM64))) ∨
    (∃ dst a z,
      isFirst = false ∧ zeroReg? = some z ∧
      p = (adcMI8_64, [dst], [.r a, .i 0]) ∧
      conv = (targetOp, [dst], [.r a, .r z])) := by
  unfold convertAdxRow at hc
  split at hc
  · rename_i o dst a b
    dsimp only at hc
    by_cases hok : (if isFirst then (o == addMR64 || o == addRM64) else (o == adcMR64 || o == adcRM64)) = true
    · simp only [hok, ↓reduceIte] at hc; cases hc
      left; refine ⟨o, dst, a, b, rfl, rfl, ?_⟩
      cases isFirst
      · simp [Bool.or_eq_true, beq_iff_eq] at hok; exact hok
      · simp [Bool.or_eq_true, beq_iff_eq] at hok; exact hok
    · simp only [hok] at hc; cases hc
  · rename_i o dst a
    by_cases hok : (!isFirst && o == adcMI8_64) = true
    · simp only [hok, ↓reduceIte] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      cases hz : zeroReg? with
      | none => simp [hz] at hc
      | some z =>
          simp only [hz, Option.map_some, Option.some.injEq] at hc
          right; exact ⟨dst, a, z, hok.1, rfl, by rw [hok.2], hc.symm⟩
    · simp only [hok] at hc; cases hc
  · cases hc

private theorem bindRow_addMR64 (dst a b : VReg) :
    bindRow addMR64 [dst] [.r a, .r b] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) a dst, .input (X86.Table.regSlot .w64 .read) (.r b)] := rfl

private theorem bindRow_addRM64 (dst a b : VReg) :
    bindRow addRM64 [dst] [.r a, .r b] =
      some [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.r b)] := rfl

private theorem bindRow_adcMR64 (dst a b : VReg) :
    bindRow adcMR64 [dst] [.r a, .r b] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) a dst, .input (X86.Table.regSlot .w64 .read) (.r b)] := rfl

private theorem bindRow_adcRM64 (dst a b : VReg) :
    bindRow adcRM64 [dst] [.r a, .r b] =
      some [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.r b)] := rfl

private theorem bindRow_adcMI8_0 (dst a : VReg) :
    bindRow adcMI8_64 [dst] [.r a, .i 0] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) a dst, .input (X86.Table.immSlot .imm8 .w64) (.i 0)] := rfl

private theorem bindRow_adcxRM64 (dst a b : VReg) :
    bindRow adcxRM64 [dst] [.r a, .r b] =
      some [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.r b)] := rfl

private theorem bindRow_adoxRM64 (dst a b : VReg) :
    bindRow adoxRM64 [dst] [.r a, .r b] =
      some [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.r b)] := rfl

private theorem bindRow_testMI64 (r : VReg) :
    bindRow testMI64 [] [.r r, .i 0] =
      some [.input (X86.Table.rmSlot .w64 .read) (.r r), .input (X86.Table.immSlot .imm32 .w64) (.i 0)] := rfl

private theorem step_orig_row {targetOp : X86.Op} {zeroReg? : Option VReg} {ρ : Env}
    (hz : ∀ z, zeroReg? = some z → ρ[z]? = some 0)
    {isFirst : Bool} {p conv : X86.Op × List VReg × List (XArg VReg)}
    {b0 : List (Bound VReg)} {ap : APart VReg} {marg : X86.Op × List X86.Arg}
    {core : X86.Core} {fl : X86.ByteEval.Flags} {cf : Bool}
    (hcf : isFirst = false → fl.carry = some cf)
    (hcf0 : isFirst = true → cf = false)
    (hc : convertAdxRow isFirst targetOp zeroReg? p = some conv)
    (hb : bindRow p.1 p.2.1 p.2.2 = some b0)
    (hmap : (ap.1, ap.2.map (Bound.map Prod.fst)) = (p.1, b0))
    (hass : ∀ b ∈ ap.2, b.Assigned)
    (harg : ap.args = some marg)
    (huse : ∀ q ∈ ap.2.flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2)) :
    ∃ dst a b va vb r1 fl',
      conv = (targetOp, [dst], [.r a, .r b]) ∧
      ρ[a]? = some va ∧ ρ[b]? = some vb ∧
      r1 ∈ ap.2.flatMap Bound.taken ∧
      ap.2.flatMap Bound.defs = [(dst, r1)] ∧
      execRow marg.1 marg.2 core fl = some (core.setReg r1 (sumWord va vb cf), fl') ∧
      fl'.carry = some (carryBit va vb cf) := by
  rcases ap with ⟨apOp, apBs⟩
  simp only [Prod.mk.injEq] at hmap; obtain ⟨rfl, hmapBs⟩ := hmap
  rcases convertAdxRow_bindRow hc with ⟨o, dst, a, b, rfl, rfl, hok⟩ | ⟨dst, a, z, hnf, hzEq, rfl, rfl⟩
  · have hbr : ∃ s1 s2, b0 = [.tied s1 a dst, .input s2 (.r b)] := by
      cases isFirst with
      | true =>
          rcases hok with rfl | rfl
          · rw [bindRow_addMR64] at hb; cases hb; exact ⟨_, _, rfl⟩
          · rw [bindRow_addRM64] at hb; cases hb; exact ⟨_, _, rfl⟩
      | false =>
          rcases hok with rfl | rfl
          · rw [bindRow_adcMR64] at hb; cases hb; exact ⟨_, _, rfl⟩
          · rw [bindRow_adcRM64] at hb; cases hb; exact ⟨_, _, rfl⟩
    obtain ⟨s1, s2, rfl⟩ := hbr
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_r] at hmapBs
    obtain ⟨_, _, rfl, ⟨r1, r1', rfl⟩, _, _, rfl, ⟨r2, rfl⟩, rfl⟩ := hmapBs
    have hrEq : r1 = r1' := hass (.tied s1 (a, r1) (dst, r1')) (by simp); subst hrEq
    simp [APart.args, slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at harg
    subst harg
    have hua := huse (a, r1) (by simp [Bound.uses])
    have hub := huse (b, r2) (by simp [Bound.uses, XArg.regs])
    cases isFirst with
    | true =>
        have hcfFalse := hcf0 rfl; subst hcfFalse
        obtain ⟨fl', hex, hcf'⟩ := execRow_add64 hok r1 r2 core fl
        exact ⟨dst, a, b, core.readReg r1, core.readReg r2, r1, fl', rfl, hua, hub,
          by simp [Bound.taken], by simp [Bound.defs], hex, hcf'⟩
    | false =>
        obtain ⟨fl', hex, hcf'⟩ := execRow_adc64 hok r1 r2 core fl (hcf rfl)
        exact ⟨dst, a, b, core.readReg r1, core.readReg r2, r1, fl', rfl, hua, hub,
          by simp [Bound.taken], by simp [Bound.defs], hex, hcf'⟩
  · subst hnf
    rw [bindRow_adcMI8_0] at hb; cases hb
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_i] at hmapBs
    obtain ⟨_, _, rfl, ⟨r1, r1', rfl⟩, _, _, rfl, rfl, rfl⟩ := hmapBs
    have hrEq : r1 = r1' := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (a, r1) (dst, r1')) (by simp); subst hrEq
    simp [APart.args, slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at harg
    subst harg
    have hua := huse (a, r1) (by simp [Bound.uses])
    have huz := hz z hzEq
    obtain ⟨fl', hex, hcf'⟩ := execRow_adcMI8_0 r1 core fl (hcf rfl)
    exact ⟨dst, a, z, core.readReg r1, 0, r1, fl', rfl, hua, huz,
      by simp [Bound.taken], by simp [Bound.defs], hex, hcf'⟩

private theorem fold_orig_rest {targetOp : X86.Op} {zeroReg? : Option VReg} {ρ : Env}
    (hz : ∀ z, zeroReg? = some z → ρ[z]? = some 0) :
    ∀ (orig conv : List (X86.Op × List VReg × List (XArg VReg)))
      (bp : List (X86.Op × List (Bound VReg)))
      (aps : List (APart VReg))
      (margs : List (X86.Op × List X86.Arg))
      (core : X86.Core) (fl : X86.ByteEval.Flags) (cf : Bool),
      fl.carry = some cf →
      orig.mapM (convertAdxRow false targetOp zeroReg?) = some conv →
      bindParts orig = some bp →
      aps.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp →
      (∀ q ∈ aps, ∀ b ∈ q.2, b.Assigned) →
      (∀ q ∈ aps, ∀ b ∈ q.2, b.fixed? = none) →
      aps.mapM APart.args = some margs →
      ((aps.flatMap (·.2)).flatMap Bound.taken).Nodup →
      (∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2)) →
      ∀ (core' : X86.Core) (fl' : X86.ByteEval.Flags),
        margs.foldlM (fun s p => execRow p.1 p.2 s.1 s.2) (core, fl) = some (core', fl') →
        ∃ outs cf',
          evalCore ρ cf conv = some (outs, cf') ∧
          core'.memory = core.memory ∧
          fl'.carry = some cf' ∧
          (((aps.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, core'.readReg q.2)) = outs ∧
          (∀ r, r ∉ (aps.flatMap (·.2)).flatMap Bound.taken → core'.readReg r = core.readReg r)
  | [], conv, bp, aps, margs, core, fl, cf, hcf, hconv, hbp, hmap, _, _, hargs, _, _, core', fl', hfold => by
      simp [List.mapM_nil, pure] at hconv; subst hconv
      simp [bindParts] at hbp; subst hbp
      cases aps with
      | cons _ _ => simp at hmap
      | nil =>
          simp at hargs; subst hargs
          simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hfold
          obtain ⟨rfl, rfl⟩ := hfold
          exact ⟨[], cf, rfl, rfl, hcf, rfl, fun _ _ => rfl⟩
  | p :: ps, conv, bp, aps, margs, core, fl, cf, hcf, hconv, hbp, hmap, hass, hfx, hargs, hnd, huse, core', fl', hfold => by
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hconv
      obtain ⟨c0, hc0, cs, hcs, rfl⟩ := hconv
      obtain ⟨b0, bs, hb0, hbs, rfl⟩ := bindParts_cons_inv hbp
      cases aps with
      | nil => simp at hmap
      | cons ap aps' =>
          simp only [List.map_cons, List.cons.injEq] at hmap; obtain ⟨hmap0, hmap'⟩ := hmap
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs
          obtain ⟨marg0, harg0, margs', hmargs', rfl⟩ := hargs
          simp only [List.flatMap_cons, List.flatMap_append] at hnd huse
          obtain ⟨_, hnd', hdisj⟩ := List.nodup_append.1 hnd
          obtain ⟨dst, a, b, va, vb, r1, fl1, hc0Eq, hva, hvb, hr1Tk, hdefs0, hex0, hcf1⟩ :=
            step_orig_row (isFirst := false) hz (fun _ => hcf) (fun h => by cases h) hc0 hb0 hmap0
              (hass ap (.head _)) harg0 (fun q hq => huse q (List.mem_append_left _ hq))
          simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff, hex0, Option.some.injEq] at hfold
          obtain ⟨⟨c1, f1⟩, h1, hfold'⟩ := hfold; obtain ⟨rfl, rfl⟩ := h1
          have huse' : ∀ q ∈ (aps'.flatMap (·.2)).flatMap Bound.uses,
              ρ[q.1]? = some ((core.setReg r1 (sumWord va vb cf)).readReg q.2) := by
            intro q hq
            obtain ⟨b', hb', hqb⟩ := List.mem_flatMap.1 hq
            obtain ⟨ap', hap', hbap'⟩ := List.mem_flatMap.1 hb'
            have hqTk : q.2 ∈ (aps'.flatMap (·.2)).flatMap Bound.taken :=
              List.mem_flatMap.2 ⟨b', hb', bound_use_in_taken (hfx ap' (.tail _ hap') b' hbap') hqb⟩
            rw [readReg_setReg_ne _ (fun h => hdisj r1 hr1Tk q.2 hqTk h.symm)]
            exact huse q (List.mem_append_right _ hq)
          obtain ⟨outs', cf', hev', hmem', hcf', hdefs', hpres'⟩ :=
            fold_orig_rest hz ps cs bs aps' margs' (core.setReg r1 (sumWord va vb cf)) fl1
              (carryBit va vb cf) hcf1 hcs hbs hmap' (fun q hq => hass q (.tail _ hq))
              (fun q hq => hfx q (.tail _ hq)) hmargs' hnd' huse' core' fl' hfold'
          have hr1Final : core'.readReg r1 = sumWord va vb cf := by
            rw [hpres' r1 (fun h => hdisj r1 hr1Tk r1 h rfl), readReg_setReg_eq]
          refine ⟨(dst, sumWord va vb cf) :: outs', cf', ?_, by rw [hmem']; rfl, hcf', ?_, ?_⟩
          · rw [hc0Eq]; simp [evalCore, hva, hvb, hev']
          · simp only [List.flatMap_cons, List.flatMap_append, hdefs0, hdefs',
              List.map_cons, List.cons_append, List.nil_append, hr1Final]
          · intro r hr
            simp only [List.flatMap_cons, List.flatMap_append, List.mem_append, not_or] at hr
            have hne : r ≠ r1 := fun h => hr.1 (h ▸ hr1Tk)
            rw [hpres' r hr.2, readReg_setReg_ne _ hne]

private theorem bindParts_split_append {p1 p2 : List (X86.Op × List VReg × List (XArg VReg))}
    {bp : List (X86.Op × List (Bound VReg))} (h : bindParts (p1 ++ p2) = some bp) :
    ∃ bp1 bp2, bindParts p1 = some bp1 ∧ bindParts p2 = some bp2 ∧ bp = bp1 ++ bp2 := by
  induction p1 generalizing bp with
  | nil => exact ⟨[], bp, rfl, h, rfl⟩
  | cons p ps ih =>
      obtain ⟨b0, bs, hb0, hbs, rfl⟩ := bindParts_cons_inv h
      obtain ⟨bp1, bp2, h1, h2, rfl⟩ := ih hbs
      refine ⟨(p.1, b0) :: bp1, bp2, ?_, h2, rfl⟩
      simp only [bindParts, List.mapM_cons, bind, hb0, Option.map_some, Option.bind_some]
      simp only [bindParts] at h1; rw [h1]; rfl

private theorem list_map_split_append {α β : Type} {f : α → β} {xs : List α} {ys1 ys2 : List β}
    (h : xs.map f = ys1 ++ ys2) :
    ∃ xs1 xs2, xs = xs1 ++ xs2 ∧ xs1.map f = ys1 ∧ xs2.map f = ys2 := by
  induction xs generalizing ys1 with
  | nil => cases ys1 with | nil => simp at h; exact ⟨[], [], rfl, rfl, h.symm⟩ | cons _ _ => simp at h
  | cons x xs ih =>
      cases ys1 with
      | nil => simp at h; exact ⟨[], x :: xs, rfl, rfl, by simpa using h⟩
      | cons y ys1' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨hxy, htl⟩ := h
          obtain ⟨xs1, xs2, rfl, h1, h2⟩ := ih htl
          exact ⟨x :: xs1, xs2, rfl, by simp [hxy, h1], h2⟩

private theorem list_mapM_split_append {α β : Type} {f : α → Option β} {xs1 xs2 : List α} {ys : List β}
    (h : (xs1 ++ xs2).mapM f = some ys) :
    ∃ ys1 ys2, xs1.mapM f = some ys1 ∧ xs2.mapM f = some ys2 ∧ ys = ys1 ++ ys2 := by
  induction xs1 generalizing ys with
  | nil => exact ⟨[], ys, rfl, h, rfl⟩
  | cons x xs ih =>
      simp only [List.cons_append, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨y, hy, ys', hys', rfl⟩ := h
      obtain ⟨ys1, ys2, h1, h2, rfl⟩ := ih hys'
      exact ⟨y :: ys1, ys2, by simp [List.mapM_cons, hy, h1], h2, rfl⟩

private theorem list_foldlM_append {α β : Type} (f : β → α → Option β) (xs ys : List α)
    (b0 b2 : β) (h : (xs ++ ys).foldlM f b0 = some b2) :
    ∃ b1, xs.foldlM f b0 = some b1 ∧ ys.foldlM f b1 = some b2 := by
  induction xs generalizing b0 with
  | nil => exact ⟨b0, rfl, h⟩
  | cons x xs ih =>
      simp only [List.cons_append, List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨b', hb', hrest⟩ := h
      obtain ⟨b1, h1, h2⟩ := ih b' hrest
      exact ⟨b1, by simp [List.foldlM_cons, hb', h1], h2⟩

private theorem list_foldlM_append_some {α β : Type} (f : β → α → Option β) (xs ys : List α)
    {b0 b1 b2 : β} (h1 : xs.foldlM f b0 = some b1) (h2 : ys.foldlM f b1 = some b2) :
    (xs ++ ys).foldlM f b0 = some b2 := by
  induction xs generalizing b0 with
  | nil => simp at h1; subst h1; exact h2
  | cons x xs ih =>
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h1
      obtain ⟨b', hb', hrest⟩ := h1
      simp only [List.cons_append, List.foldlM_cons, bind, hb', Option.bind_some]
      exact ih hrest

private theorem convertAdxRow_uses_sub {isFirst : Bool} {targetOp : X86.Op} {zeroReg? : Option VReg}
    {p conv : X86.Op × List VReg × List (XArg VReg)}
    (hc : convertAdxRow isFirst targetOp zeroReg? p = some conv) :
    ∀ u ∈ xargsRegs conv.2.2, u ∈ xargsRegs p.2.2 ∨ zeroReg? = some u := by
  rcases convertAdxRow_bindRow hc with ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, hzEq, rfl, rfl⟩
  · intro u hu; exact .inl hu
  · intro u hu
    simp only [xargsRegs, List.flatMap_cons, List.flatMap_nil, XArg.regs, List.append_nil,
      List.mem_append, List.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact .inl rfl
    · exact .inr hzEq

private theorem convertAdxChain_spec {targetOp : X86.Op} {allowTrail : Bool} {zeroReg? : Option VReg}
    {orig conv : List (X86.Op × List VReg × List (XArg VReg))}
    {trail : Option (X86.Op × List VReg × List (XArg VReg))}
    (hc : convertAdxChain targetOp allowTrail zeroReg? orig = some (conv, trail)) :
    (∀ p ∈ conv, p.1 = targetOp) ∧
    (∃ first rest r0 rs,
      conv = r0 :: rs ∧
      convertAdxRow true targetOp zeroReg? first = some r0 ∧
      rest.mapM (convertAdxRow false targetOp zeroReg?) = some rs ∧
      ((trail = none ∧ orig = first :: rest) ∨
       (∃ c, trail = some (X86.Op.setccM .unsignedLt, [c], []) ∧
         orig = (first :: rest) ++ [(X86.Op.setccM .unsignedLt, [c], [])]))) := by
  have hall : ∀ (xs ys : List (X86.Op × List VReg × List (XArg VReg))),
      xs.mapM (convertAdxRow false targetOp zeroReg?) = some ys →
      ∀ q ∈ ys, q.1 = targetOp := by
    intro xs; induction xs with
    | nil => intro ys hm; simp [List.mapM_nil, pure] at hm; subst hm; intro _ h; cases h
    | cons x xs ih =>
        intro ys hm
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨y, hy, ys', hys', rfl⟩ := hm
        intro q hq; rcases List.mem_cons.1 hq with rfl | hq'
        · rcases convertAdxRow_bindRow hy with ⟨_, _, _, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> simp [hEq]
        · exact ih ys' hys' q hq'
  have hfirstOp : ∀ (x y : X86.Op × List VReg × List (XArg VReg)),
      convertAdxRow true targetOp zeroReg? x = some y → y.1 = targetOp := by
    intro x y h
    rcases convertAdxRow_bindRow h with ⟨_, _, _, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq⟩ <;> simp [hEq]
  unfold convertAdxChain at hc
  cases hs : splitTrailingSetb orig with
  | none =>
      simp only [hs] at hc
      split at hc
      · cases hc
      · cases orig with
        | nil => simp at hc
        | cons first rest =>
            simp only at hc
            split at hc
            · cases hc
            · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨r0, hr0, rs, hrs, rfl, rfl⟩ := hc
              refine ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | hp'; exact hfirstOp _ _ hr0; exact hall _ _ hrs _ hp',
                first, rest, r0, rs, rfl, hr0, hrs, .inl ⟨rfl, rfl⟩⟩
  | some res =>
      obtain ⟨init, c⟩ := res
      have hsp := splitTrailingSetb_spec hs
      simp only [hs] at hc
      split at hc
      · cases hc
      · cases init with
        | nil => simp at hc
        | cons first rest =>
            simp only at hc
            split at hc
            · cases hc
            · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨r0, hr0, rs, hrs, rfl, rfl⟩ := hc
              refine ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | hp'; exact hfirstOp _ _ hr0; exact hall _ _ hrs _ hp',
                first, rest, r0, rs, rfl, hr0, hrs, .inr ⟨c, rfl, hsp⟩⟩

private theorem fold_orig_core {targetOp : X86.Op} {zeroReg? : Option VReg} {ρ : Env}
    (hz : ∀ z, zeroReg? = some z → ρ[z]? = some 0)
    {first r0 : X86.Op × List VReg × List (XArg VReg)}
    {rest rs : List (X86.Op × List VReg × List (XArg VReg))}
    {bp : List (X86.Op × List (Bound VReg))} {aps : List (APart VReg)}
    {margs : List (X86.Op × List X86.Arg)} {core core' : X86.Core} {fl' : X86.ByteEval.Flags}
    (hr0 : convertAdxRow true targetOp zeroReg? first = some r0)
    (hrs : rest.mapM (convertAdxRow false targetOp zeroReg?) = some rs)
    (hbp : bindParts (first :: rest) = some bp)
    (hmap : aps.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp)
    (hass : ∀ q ∈ aps, ∀ b ∈ q.2, b.Assigned)
    (hfx : ∀ q ∈ aps, ∀ b ∈ q.2, b.fixed? = none)
    (hargs : aps.mapM APart.args = some margs)
    (htk : ((aps.flatMap (·.2)).flatMap Bound.taken).Nodup)
    (huse : ∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2))
    (hrows : margs.foldlM (fun s p => execRow p.1 p.2 s.1 s.2) (core, {}) = some (core', fl')) :
    ∃ outs cf',
      evalCore ρ false (r0 :: rs) = some (outs, cf') ∧
      core'.memory = core.memory ∧
      fl'.carry = some cf' ∧
      (((aps.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, core'.readReg q.2)) = outs ∧
      (∀ r, r ∉ (aps.flatMap (·.2)).flatMap Bound.taken → core'.readReg r = core.readReg r) := by
  obtain ⟨b0, bs, hb0, hbs, rfl⟩ := bindParts_cons_inv hbp
  cases aps with
  | nil => simp at hmap
  | cons ap0 aps' =>
      simp only [List.map_cons, List.cons.injEq] at hmap; obtain ⟨hmap0, hmap'⟩ := hmap
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs
      obtain ⟨marg0, harg0, margs', hmargs', rfl⟩ := hargs
      simp only [List.flatMap_cons, List.flatMap_append] at htk huse
      obtain ⟨_, htk', hdisj⟩ := List.nodup_append.1 htk
      obtain ⟨dst, a, b, va, vb, r1, fl1, hr0Eq, hva, hvb, hr1Tk, hdefs0, hex0, hcf1⟩ :=
        step_orig_row (isFirst := true) (fl := {}) hz (fun h => by cases h) (fun _ => rfl) hr0 hb0 hmap0
          (hass ap0 (.head _)) harg0 (fun q hq => huse q (List.mem_append_left _ hq))
      rw [List.foldlM_cons] at hrows
      simp only [bind, hex0, Option.bind_some] at hrows
      have huse' : ∀ q ∈ (aps'.flatMap (·.2)).flatMap Bound.uses,
          ρ[q.1]? = some ((core.setReg r1 (sumWord va vb false)).readReg q.2) := by
        intro q hq
        obtain ⟨b', hb', hqb⟩ := List.mem_flatMap.1 hq
        obtain ⟨ap', hap', hbap'⟩ := List.mem_flatMap.1 hb'
        have hqTk : q.2 ∈ (aps'.flatMap (·.2)).flatMap Bound.taken :=
          List.mem_flatMap.2 ⟨b', hb', bound_use_in_taken (hfx ap' (.tail _ hap') b' hbap') hqb⟩
        rw [readReg_setReg_ne _ (fun h => hdisj r1 hr1Tk q.2 hqTk h.symm)]
        exact huse q (List.mem_append_right _ hq)
      obtain ⟨outs', cf', hev', hmem', hcf', hdefs', hpres'⟩ :=
        fold_orig_rest hz rest rs bs aps' margs' (core.setReg r1 (sumWord va vb false)) fl1
          (carryBit va vb false) hcf1 hrs hbs hmap' (fun q hq => hass q (.tail _ hq))
          (fun q hq => hfx q (.tail _ hq)) hmargs' htk' huse' core' fl' hrows
      have hr1Final : core'.readReg r1 = sumWord va vb false := by
        rw [hpres' r1 (fun h => hdisj r1 hr1Tk r1 h rfl), readReg_setReg_eq]
      refine ⟨(dst, sumWord va vb false) :: outs', cf', ?_, by rw [hmem']; rfl, hcf', ?_, ?_⟩
      · rw [hr0Eq]; simp [evalCore, hva, hvb, hev']
      · simp only [List.flatMap_cons, List.flatMap_append, hdefs0, hdefs',
          List.map_cons, List.cons_append, List.nil_append, hr1Final]
      · intro r hr
        simp only [List.flatMap_cons, List.flatMap_append, List.mem_append, not_or] at hr
        have hne : r ≠ r1 := fun h => hr.1 (h ▸ hr1Tk)
        rw [hpres' r hr.2, readReg_setReg_ne _ hne]

private theorem orig_uses_in_bound {targetOp : X86.Op} {zeroReg? : Option VReg}
    {first r0 : X86.Op × List VReg × List (XArg VReg)}
    {rest rs : List (X86.Op × List VReg × List (XArg VReg))}
    {bp : List (X86.Op × List (Bound VReg))}
    (hr0 : convertAdxRow true targetOp zeroReg? first = some r0)
    (hrs : rest.mapM (convertAdxRow false targetOp zeroReg?) = some rs)
    (hbp : bindParts (first :: rest) = some bp) :
    ∀ u ∈ (first :: rest).flatMap (fun p => xargsRegs p.2.2),
      u ∈ (bp.flatMap (·.2)).flatMap Bound.uses := by
  have hrow : ∀ isF (p q : X86.Op × List VReg × List (XArg VReg)) (bs : List (Bound VReg)),
      convertAdxRow isF targetOp zeroReg? p = some q →
      bindRow p.1 p.2.1 p.2.2 = some bs → ∀ u ∈ xargsRegs p.2.2, u ∈ bs.flatMap Bound.uses := by
    intro isF p q bs hcr hbr u hu
    rcases convertAdxRow_bindRow hcr with ⟨o, dst, a, b, rfl, rfl, hokR⟩ | ⟨dst, a, z, _, _, rfl, rfl⟩
    · have hbs : ∃ s1 s2, bs = [.tied s1 a dst, .input s2 (.r b)] := by
        cases isFirst : isF with
        | true =>
            subst isFirst
            rcases hokR with rfl | rfl
            · rw [bindRow_addMR64] at hbr; cases hbr; exact ⟨_, _, rfl⟩
            · rw [bindRow_addRM64] at hbr; cases hbr; exact ⟨_, _, rfl⟩
        | false =>
            subst isFirst
            rcases hokR with rfl | rfl
            · rw [bindRow_adcMR64] at hbr; cases hbr; exact ⟨_, _, rfl⟩
            · rw [bindRow_adcRM64] at hbr; cases hbr; exact ⟨_, _, rfl⟩
      obtain ⟨s1, s2, rfl⟩ := hbs
      simp [xargsRegs, XArg.regs] at hu; rcases hu with rfl | rfl <;> simp [Bound.uses, XArg.regs]
    · rw [bindRow_adcMI8_0] at hbr; cases hbr
      simp [xargsRegs, XArg.regs] at hu; subst hu; simp [Bound.uses]
  have hlist : ∀ (xs ys : List (X86.Op × List VReg × List (XArg VReg)))
      (bs : List (X86.Op × List (Bound VReg))),
      xs.mapM (convertAdxRow false targetOp zeroReg?) = some ys →
      bindParts xs = some bs → ∀ u ∈ xs.flatMap (fun p => xargsRegs p.2.2), u ∈ (bs.flatMap (·.2)).flatMap Bound.uses := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ h; cases h
    | cons x xs ih =>
        intro ys bs hm hb u hu
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨y, hy, ys', hys', rfl⟩ := hm
        obtain ⟨b0, bs', hb0, hbs', rfl⟩ := bindParts_cons_inv hb
        simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hu ⊢
        rcases hu with h1 | h2
        · exact .inl (hrow false x y b0 hy hb0 u h1)
        · exact .inr (ih ys' bs' hys' hbs' u h2)
  obtain ⟨b0, bs', hb0, hbs', rfl⟩ := bindParts_cons_inv hbp
  intro u hu; simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hu ⊢
  rcases hu with h1 | h2
  · exact .inl (hrow true first r0 b0 hr0 hb0 u h1)
  · exact .inr (hlist rest rs bs' hrs hbs' u h2)

private theorem exec_origChain_eq_evalCore {targetOp : X86.Op} {allowTrail : Bool} {zeroReg? : Option VReg}
    {orig conv : List (X86.Op × List VReg × List (XArg VReg))}
    {trail : Option (X86.Op × List VReg × List (XArg VReg))}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hz : ∀ z, zeroReg? = some z → ρ[z]? = some 0)
    (hc : convertAdxChain targetOp allowTrail zeroReg? orig = some (conv, trail))
    (hok : chainSpliceOk orig = true)
    (hex : Inst.exec ρ mem ctx (.chain orig) = some (ρ', mem')) :
    mem' = mem ∧
    ∃ outs cf,
      evalCore ρ false conv = some (outs, cf) ∧
      EnvRel ρ' (insertList ρ (outs ++ trailOut trail cf)) ∧
      (∀ u ∈ orig.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w) := by
  obtain ⟨_, first, rest, r0, rs, rfl, hr0, hrs, hshape⟩ := convertAdxChain_spec hc
  have hdefOrig : ∀ u ∈ orig.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w := by
    cases hbp0 : bindParts orig with
    | none => simp [chainSpliceOk, hbp0] at hok
    | some bp0 =>
        simp only [Inst.exec, hbp0, bind, Option.bind_some, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ0, m0, fl0⟩, hbd, _⟩ := hex
        have hd0 := execBound_uses_defined hbd
        intro u hu; apply hd0 u
        rcases hshape with ⟨_, hEq⟩ | ⟨c, _, hEq⟩
        · subst hEq; exact orig_uses_in_bound hr0 hrs hbp0 u hu
        · subst hEq
          obtain ⟨bp1, _, hbp1, _, rfl⟩ := bindParts_split_append hbp0
          simp only [List.flatMap_append, List.mem_append] at hu ⊢
          rcases hu with h1 | h2
          · exact .inl (orig_uses_in_bound hr0 hrs hbp1 u h1)
          · simp [xargsRegs] at h2
  obtain ⟨bp, aps, margs, core, hbp, hmap, hass, hfxAll, hargs, hmem, _, htk, huse, hout, hrun⟩ :=
    chainSpliceOk_run hok hdefOrig
  rw [hrun] at hex
  cases hrows : execRows margs core with
  | none => simp [hrows] at hex
  | some res =>
      obtain ⟨coreF, flF⟩ := res
      simp only [hrows, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      rcases hshape with ⟨rfl, hOrigEq⟩ | ⟨c, rfl, hOrigEq⟩
      · subst hOrigEq
        obtain ⟨outs, cf', hev, hmem', _, hdefs, _⟩ :=
          fold_orig_core hz hr0 hrs hbp hmap hass hfxAll hargs htk huse hrows
        refine ⟨by rw [hmem', hmem], outs, cf', hev, ?_, hdefOrig⟩
        rw [readBack_eq_insertList]
        have hmap2 : (((aps.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, q.2)).map
            (fun p => (p.1, coreF.readReg p.2)) = outs := by simpa [List.map_map] using hdefs
        rw [hmap2]; simp [trailOut]; exact .refl _
      · subst hOrigEq
        obtain ⟨bp1, bp2, hbp1, hbp2, rfl⟩ := bindParts_split_append hbp
        obtain ⟨aps1, aps2, rfl, hmap1, hmap2⟩ := list_map_split_append hmap
        obtain ⟨margs1, margs2, hmargs1, hmargs2, rfl⟩ := list_mapM_split_append hargs
        unfold execRows at hrows
        obtain ⟨⟨core1, fl1⟩, hrows1, hrows2⟩ := list_foldlM_append _ margs1 margs2 (core, {}) (coreF, flF) hrows
        simp only [List.flatMap_append] at htk huse
        obtain ⟨htk1, _, hdisj12⟩ := List.nodup_append.1 htk
        obtain ⟨outs, cf', hev, hmem1, hcf1, hdefs1, hpres1⟩ :=
          fold_orig_core hz hr0 hrs hbp1 hmap1
            (fun q hq => hass q (List.mem_append_left _ hq))
            (fun q hq => hfxAll q (List.mem_append_left _ hq))
            hmargs1 htk1 (fun q hq => huse q (List.mem_append_left _ hq)) hrows1
        have hsetbB : bindRow (X86.Op.setccM .unsignedLt) [c] [] = some [.output (X86.Table.rmSlot .w8 .write) c] := rfl
        obtain ⟨bC, bsC0, hbC, hbsC0, rfl⟩ := bindParts_cons_inv hbp2
        rw [hsetbB] at hbC; cases hbC
        simp [bindParts] at hbsC0; subst hbsC0
        cases aps2 with
        | nil => simp at hmap2
        | cons apC aps2' =>
            cases aps2' with
            | cons _ _ => simp at hmap2
            | nil =>
                rcases apC with ⟨opC, bsC⟩
                simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hmap2
                obtain ⟨rfl, hbsC⟩ := hmap2
                simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hbsC
                obtain ⟨_, _, rfl, ⟨rc, rfl⟩, rfl⟩ := hbsC
                simp [APart.args, slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hmargs2
                subst hmargs2
                have hrcNot1 : rc ∉ (aps1.flatMap (·.2)).flatMap Bound.taken :=
                  fun hm => hdisj12 rc hm rc (by simp [Bound.taken]) rfl
                have hrcZero1 : core1.readReg rc = 0 := by
                  rw [hpres1 rc hrcNot1]
                  exact hout (.output (X86.Table.rmSlot .w8 .write) (c, rc))
                    (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (.head _), .head _⟩) (c, rc) (by simp [Bound.outputs])
                have hexSetb := execRow_setb rc core1 fl1 hcf1 hrcZero1
                simp only [List.foldlM_cons, List.foldlM_nil, bind, hexSetb, Option.bind_some, pure,
                  Option.some.injEq, Prod.mk.injEq] at hrows2
                obtain ⟨rfl, rfl⟩ := hrows2
                have hdefs1Final : ((aps1.flatMap (·.2)).flatMap Bound.defs).map
                    (fun q => (q.1, (core1.setReg rc (if cf' then 1 else 0)).readReg q.2)) = outs := by
                  rw [← hdefs1]; apply List.map_congr_left; intro q hq
                  obtain ⟨b', hb', hqb⟩ := List.mem_flatMap.1 hq
                  obtain ⟨ap', hap', hbap'⟩ := List.mem_flatMap.1 hb'
                  have hqTk : q.2 ∈ (aps1.flatMap (·.2)).flatMap Bound.taken :=
                    List.mem_flatMap.2 ⟨b', hb', bound_def_in_taken (hass ap' (List.mem_append_left _ hap') b' hbap')
                      (hfxAll ap' (List.mem_append_left _ hap') b' hbap') hqb⟩
                  have hne : q.2 ≠ rc := fun h => hrcNot1 (h ▸ hqTk)
                  simp [readReg_setReg_ne _ hne]
                refine ⟨by rw [← hmem, ← hmem1]; rfl, outs, cf', hev, ?_, hdefOrig⟩
                rw [readBack_eq_insertList]
                have hmapEq : (((aps1 ++ [(X86.Op.setccM .unsignedLt,
                    [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)])]).flatMap (·.2)).flatMap Bound.defs).map
                    (fun q => (q.1, (core1.setReg rc (if cf' then 1 else 0)).readReg q.2)) =
                    outs ++ [(c, if cf' then 1 else 0)] := by
                  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.map_append, hdefs1Final, List.map_cons, List.map_nil, Bound.defs, readReg_setReg_eq]
                have hmap2 : ((((aps1 ++ [(X86.Op.setccM .unsignedLt,
                    [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)])]).flatMap (·.2)).flatMap Bound.defs).map
                    fun q => (q.1, q.2)).map (fun p => (p.1, (core1.setReg rc (if cf' then 1 else 0)).readReg p.2)) =
                    outs ++ [(c, if cf' then 1 else 0)] := by simpa [List.map_map] using hmapEq
                rw [hmap2]; simp [trailOut]; exact .refl _

private theorem step_dual_row {ρ : Env} {dst a b : VReg} {va vb : Word} {o : X86.Op}
    {b0 : List (Bound VReg)} {ap : APart VReg} {marg : X86.Op × List X86.Arg}
    {core : X86.Core} {fl : X86.ByteEval.Flags} {cf of_ : Bool}
    (ho : o = adcxRM64 ∨ o = adoxRM64)
    (hcf : fl.carry = some cf) (hof : fl.overflow = some of_)
    (hva : ρ[a]? = some va) (hvb : ρ[b]? = some vb)
    (hb : bindRow o [dst] [.r a, .r b] = some b0)
    (hmap : (ap.1, ap.2.map (Bound.map Prod.fst)) = (o, b0))
    (hass : ∀ b ∈ ap.2, b.Assigned)
    (harg : ap.args = some marg)
    (huse : ∀ q ∈ ap.2.flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2)) :
    ∃ r1 fl',
      r1 ∈ ap.2.flatMap Bound.taken ∧
      ap.2.flatMap Bound.defs = [(dst, r1)] ∧
      execRow marg.1 marg.2 core fl =
        some (core.setReg r1 (sumWord va vb (if o == adcxRM64 then cf else of_)), fl') ∧
      fl'.carry = some (if o == adcxRM64 then carryBit va vb cf else cf) ∧
      fl'.overflow = some (if o == adcxRM64 then of_ else carryBit va vb of_) := by
  rcases ap with ⟨apOp, apBs⟩
  simp only [Prod.mk.injEq] at hmap; obtain ⟨rfl, hmapBs⟩ := hmap
  have hbr : b0 = [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.r b)] := by
    rcases ho with rfl | rfl
    · rw [bindRow_adcxRM64] at hb; cases hb; rfl
    · rw [bindRow_adoxRM64] at hb; cases hb; rfl
  subst hbr
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_r] at hmapBs
  obtain ⟨_, _, rfl, ⟨r1, r1', rfl⟩, _, _, rfl, ⟨r2, rfl⟩, rfl⟩ := hmapBs
  have hrEq : r1 = r1' := hass (.tied (X86.Table.regSlot .w64 .readWrite) (a, r1) (dst, r1')) (by simp); subst hrEq
  simp [APart.args, slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at harg
  subst harg
  have hua := huse (a, r1) (by simp [Bound.uses]); rw [hva] at hua
  have hub := huse (b, r2) (by simp [Bound.uses, XArg.regs]); rw [hvb] at hub
  have hra : core.readReg r1 = va := (Option.some.inj hua).symm
  have hrb : core.readReg r2 = vb := (Option.some.inj hub).symm
  rcases ho with rfl | rfl
  · obtain ⟨fl', hex, hcf', hof'⟩ := execRow_adcx64 r1 r2 core fl hcf hof
    rw [hra, hrb] at hex hcf'
    exact ⟨r1, fl', by simp [Bound.taken], by simp [Bound.defs], by simpa using hex, by simpa using hcf', by simpa using hof'⟩
  · have hne : (adoxRM64 == adcxRM64) = false := by decide
    obtain ⟨fl', hex, hcf', hof'⟩ := execRow_adox64 r1 r2 core fl hcf hof
    rw [hra, hrb] at hex hof'
    exact ⟨r1, fl', by simp [Bound.taken], by simp [Bound.defs], by simpa [hne] using hex, by simpa [hne] using hcf', by simpa [hne] using hof'⟩

/-- Execute a dual `adcx`/`adox` core sequence on `(core, fl)` matching `evalDual`. -/
private theorem fold_dual_core {ρ : Env} :
    ∀ (xs : List (X86.Op × List VReg × List (XArg VReg)))
      (bp : List (X86.Op × List (Bound VReg)))
      (aps : List (APart VReg))
      (margs : List (X86.Op × List X86.Arg))
      (core : X86.Core) (fl : X86.ByteEval.Flags)
      {cf of_ cf' of_' : Bool} {outs : List (VReg × Word)},
      fl.carry = some cf → fl.overflow = some of_ →
      evalDual ρ cf of_ xs = some (outs, cf', of_') →
      bindParts xs = some bp →
      aps.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp →
      (∀ q ∈ aps, ∀ b ∈ q.2, b.Assigned) →
      (∀ q ∈ aps, ∀ b ∈ q.2, b.fixed? = none) →
      aps.mapM APart.args = some margs →
      ((aps.flatMap (·.2)).flatMap Bound.taken).Nodup →
      (∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2)) →
      ∃ core' fl',
        margs.foldlM (fun s p => execRow p.1 p.2 s.1 s.2) (core, fl) = some (core', fl') ∧
        core'.memory = core.memory ∧
        fl'.carry = some cf' ∧ fl'.overflow = some of_' ∧
        (((aps.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, core'.readReg q.2)) = outs ∧
        (∀ r, r ∉ (aps.flatMap (·.2)).flatMap Bound.taken → core'.readReg r = core.readReg r)
  | [], bp, aps, margs, core, fl, cf, of_, cf', of_', outs, hcf, hof, hev, hbp, hmap, _, _, hargs, _, _ => by
      simp [evalDual] at hev; obtain ⟨rfl, rfl, rfl⟩ := hev
      simp [bindParts] at hbp; subst hbp
      cases aps with | cons _ _ => simp at hmap | nil => simp at hargs; subst hargs; exact ⟨core, fl, rfl, rfl, hcf, hof, rfl, fun _ _ => rfl⟩
  | p :: rest, bp, aps, margs, core, fl, cf, of_, cf', of_', outs, hcf, hof, hev, hbp, hmap, hass, hfx, hargs, hnd, huse => by
      obtain ⟨dst, a, b, va, vb, outs', hva, hvb, hcase⟩ := evalDual_cons_inv hev
      obtain ⟨b0, bs, hb0, hbs, rfl⟩ := bindParts_cons_inv hbp
      cases aps with
      | nil => simp at hmap
      | cons ap0 aps' =>
          simp only [List.map_cons, List.cons.injEq] at hmap; obtain ⟨hmap0, hmap'⟩ := hmap
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs
          obtain ⟨marg0, harg0, margs', hmargs', rfl⟩ := hargs
          simp only [List.flatMap_cons, List.flatMap_append] at hnd huse
          obtain ⟨_, hnd', hdisj⟩ := List.nodup_append.1 hnd
          have hstep : ∃ r1 fl1 cf1 of1 w1,
              r1 ∈ ap0.2.flatMap Bound.taken ∧ ap0.2.flatMap Bound.defs = [(dst, r1)] ∧
              execRow marg0.1 marg0.2 core fl = some (core.setReg r1 w1, fl1) ∧
              fl1.carry = some cf1 ∧ fl1.overflow = some of1 ∧
              evalDual ρ cf1 of1 rest = some (outs', cf', of_') ∧ outs = (dst, w1) :: outs' := by
            rcases hcase with ⟨rfl, hr, rfl⟩ | ⟨rfl, hr, rfl⟩
            · obtain ⟨r1, fl1, h1, h2, h3, h4, h5⟩ := step_dual_row (.inl rfl) hcf hof hva hvb hb0 hmap0 (hass ap0 (.head _)) harg0 (fun q hq => huse q (List.mem_append_left _ hq))
              exact ⟨r1, fl1, carryBit va vb cf, of_, sumWord va vb cf, h1, h2, by simpa using h3, by simpa using h4, by simpa using h5, hr, rfl⟩
            · have hne : (adoxRM64 == adcxRM64) = false := by decide
              obtain ⟨r1, fl1, h1, h2, h3, h4, h5⟩ := step_dual_row (.inr rfl) hcf hof hva hvb hb0 hmap0 (hass ap0 (.head _)) harg0 (fun q hq => huse q (List.mem_append_left _ hq))
              exact ⟨r1, fl1, cf, carryBit va vb of_, sumWord va vb of_, h1, h2, by simpa [hne] using h3, by simpa [hne] using h4, by simpa [hne] using h5, hr, rfl⟩
          obtain ⟨r1, fl1, cf1, of1, w1, hr1Tk, hdefs0, hex0, hcf1, hof1, hev', rfl⟩ := hstep
          have huse' : ∀ q ∈ (aps'.flatMap (·.2)).flatMap Bound.uses,
              ρ[q.1]? = some ((core.setReg r1 w1).readReg q.2) := by
            intro q hq
            obtain ⟨b', hb', hqb⟩ := List.mem_flatMap.1 hq
            obtain ⟨ap', hap', hbap'⟩ := List.mem_flatMap.1 hb'
            have hqTk : q.2 ∈ (aps'.flatMap (·.2)).flatMap Bound.taken :=
              List.mem_flatMap.2 ⟨b', hb', bound_use_in_taken (hfx ap' (.tail _ hap') b' hbap') hqb⟩
            rw [readReg_setReg_ne _ (fun h => hdisj r1 hr1Tk q.2 hqTk h.symm)]
            exact huse q (List.mem_append_right _ hq)
          obtain ⟨core', fl', hfold', hmem', hcf', hof', hdefs', hpres'⟩ :=
            fold_dual_core rest bs aps' margs' (core.setReg r1 w1) fl1 hcf1 hof1 hev' hbs hmap'
              (fun q hq => hass q (.tail _ hq)) (fun q hq => hfx q (.tail _ hq)) hmargs' hnd' huse'
          have hr1Final : core'.readReg r1 = w1 := by
            rw [hpres' r1 (fun h => hdisj r1 hr1Tk r1 h rfl), readReg_setReg_eq]
          refine ⟨core', fl', by simp [List.foldlM_cons, hex0, hfold'], by rw [hmem']; rfl, hcf', hof', ?_, ?_⟩
          · simp only [List.flatMap_cons, List.flatMap_append, hdefs0, hdefs',
              List.map_cons, List.cons_append, List.nil_append, hr1Final]
          · intro r hr
            simp only [List.flatMap_cons, List.flatMap_append, List.mem_append, not_or] at hr
            have hne : r ≠ r1 := fun h => hr.1 (h ▸ hr1Tk)
            rw [hpres' r hr.2, readReg_setReg_ne _ hne]

private theorem exec_fusedDual_eq_evalDual {ρ : Env} {mem : Memory} {ctx : Word}
    {seedReg : VReg} {a1 a2 : List (X86.Op × List VReg × List (XArg VReg))}
    {trail : Option (X86.Op × List VReg × List (XArg VReg))}
    {outs1 outs2 : List (VReg × Word)} {cf1 of2 : Bool}
    (h1Ops : ∀ p ∈ a1, p.1 = adcxRM64) (h2Ops : ∀ p ∈ a2, p.1 = adoxRM64)
    (htShape : trail = none ∨ ∃ c, trail = some (X86.Op.setccM .unsignedLt, [c], []))
    (h1Ev : evalCore ρ false a1 = some (outs1, cf1))
    (h2Ev : evalCore ρ false a2 = some (outs2, of2))
    (hdef : ∀ u ∈ ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ trail.toList).flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w)
    (hok : chainSpliceOk ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ trail.toList) = true) :
    ∃ ρF, Inst.exec ρ mem ctx (.chain ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ trail.toList)) = some (ρF, mem) ∧
      EnvRel ρF (insertList ρ (interleaveParts outs1 outs2 ++ trailOut trail cf1)) := by
  obtain ⟨bp, aps, margs, core, hbp, hmap, hass, hfxAll, hargs, hmem, _, htk, huse, hout, hrun⟩ :=
    chainSpliceOk_run hok hdef
  obtain ⟨bT, bpRest, hbT, hbpRest, rfl⟩ := bindParts_cons_inv hbp
  cases aps with
  | nil => simp at hmap
  | cons apT apsRest =>
      rcases apT with ⟨opT, bsT⟩
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
      obtain ⟨⟨rfl, hmapT⟩, hmapRest⟩ := hmap
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs
      obtain ⟨margT, hargT, margsRest, hmargsRest, rfl⟩ := hargs
      rw [bindRow_testMI64] at hbT; cases hbT
      simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_input_r, Bound.map_fst_eq_input_i] at hmapT
      obtain ⟨_, _, rfl, ⟨rSeed, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmapT
      simp [APart.args, slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hargT
      subst hargT
      obtain ⟨flT, hexT, hcfT, hofT⟩ := execRow_testMI64 rSeed core {}
      simp only [List.flatMap_cons, List.flatMap_append] at htk huse
      obtain ⟨_, htkRest, _⟩ := List.nodup_append.1 htk
      have huseRest : ∀ q ∈ (apsRest.flatMap (·.2)).flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2) :=
        fun q hq => huse q (List.mem_append_right _ hq)
      obtain ⟨bpDual, bpTrail, hbpDual, hbpTrail, rfl⟩ := bindParts_split_append hbpRest
      obtain ⟨apsDual, apsTrail, rfl, hmapDual, hmapTrail⟩ := list_map_split_append hmapRest
      obtain ⟨margsDual, margsTrail, hmargsDual, hmargsTrail, rfl⟩ := list_mapM_split_append hmargsRest
      simp only [List.flatMap_append] at htkRest huseRest
      obtain ⟨htkDual, _, hdisjDT⟩ := List.nodup_append.1 htkRest
      have hdualEv := evalDual_interleaveParts a1 a2 h1Ops h2Ops h1Ev h2Ev
      obtain ⟨coreD, flD, hfoldD, hmemD, hcfD, _, hdefsD, hpresD⟩ :=
        fold_dual_core (interleaveParts a1 a2) bpDual apsDual margsDual core flT
          hcfT hofT hdualEv hbpDual hmapDual
          (fun q hq => hass q (.tail _ (List.mem_append_left _ hq)))
          (fun q hq => hfxAll q (.tail _ (List.mem_append_left _ hq)))
          hmargsDual htkDual (fun q hq => huseRest q (List.mem_append_left _ hq))
      rcases htShape with rfl | ⟨c, rfl⟩
      · simp [bindParts] at hbpTrail; subst hbpTrail
        cases apsTrail with
        | cons _ _ => simp at hmapTrail
        | nil =>
            simp at hmargsTrail; subst hmargsTrail
            have hrowsEq : execRows ((testMI64, [.reg rSeed, .imm 0]) :: (margsDual ++ [])) core = some (coreD, flD) := by
              simp [execRows, List.foldlM_cons, hexT, hfoldD]
            rw [hrowsEq] at hrun
            refine ⟨_, by rw [hrun, Option.map_some, hmemD, hmem], ?_⟩
            rw [readBack_eq_insertList]
            have hdefsEq : ((((testMI64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (seedReg, rSeed)),
                Bound.input (X86.Table.immSlot .imm32 .w64) (.i 0)]) :: (apsDual ++ [])).flatMap (·.2)).flatMap Bound.defs).map
                (fun q => (q.1, coreD.readReg q.2)) = interleaveParts outs1 outs2 := by
              simp only [List.append_nil, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, Bound.defs, List.nil_append, hdefsD]
            have hdefsEq2 : ((((((testMI64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (seedReg, rSeed)),
                Bound.input (X86.Table.immSlot .imm32 .w64) (.i 0)]) :: (apsDual ++ [])).flatMap (·.2)).flatMap Bound.defs).map
                fun q => (q.1, q.2)).map fun p => (p.1, coreD.readReg p.2)) = interleaveParts outs1 outs2 := by
              simpa [List.map_map] using hdefsEq
            rw [hdefsEq2]; simp [trailOut]; exact .refl _
      · have hsetbB : bindRow (X86.Op.setccM .unsignedLt) [c] [] = some [.output (X86.Table.rmSlot .w8 .write) c] := rfl
        obtain ⟨bC, bsC0, hbC, hbsC0, rfl⟩ := bindParts_cons_inv hbpTrail
        rw [hsetbB] at hbC; cases hbC
        simp [bindParts] at hbsC0; subst hbsC0
        cases apsTrail with
        | nil => simp at hmapTrail
        | cons apC apsTrail' =>
            cases apsTrail' with
            | cons _ _ => simp at hmapTrail
            | nil =>
                rcases apC with ⟨opC, bsC⟩
                simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hmapTrail
                obtain ⟨rfl, hbsC⟩ := hmapTrail
                simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hbsC
                obtain ⟨_, _, rfl, ⟨rc, rfl⟩, rfl⟩ := hbsC
                simp [APart.args, slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hmargsTrail
                subst hmargsTrail
                have hrcNotD : rc ∉ (apsDual.flatMap (·.2)).flatMap Bound.taken :=
                  fun h => hdisjDT rc h rc (by simp [Bound.taken]) rfl
                have hrcZeroD : coreD.readReg rc = 0 := by
                  rw [hpresD rc hrcNotD]
                  exact hout (.output (X86.Table.rmSlot .w8 .write) (c, rc))
                    (List.mem_flatMap.2 ⟨_, .tail _ (List.mem_append_right _ (.head _)), .head _⟩) (c, rc) (by simp [Bound.outputs])
                have hexSetb := execRow_setb rc coreD flD hcfD hrcZeroD
                have hrowsEq : execRows ((testMI64, [.reg rSeed, .imm 0]) :: (margsDual ++ [(X86.Op.setccM .unsignedLt, [.reg rc])])) core =
                    some (coreD.setReg rc (if cf1 then 1 else 0), flD) := by
                  simp only [execRows, List.foldlM_cons, bind, hexT, Option.bind_some]
                  exact list_foldlM_append_some _ margsDual _ hfoldD (by simp [List.foldlM_cons, List.foldlM_nil, hexSetb])
                rw [hrowsEq] at hrun
                have hdefsDFinal : ((apsDual.flatMap (·.2)).flatMap Bound.defs).map
                    (fun q => (q.1, (coreD.setReg rc (if cf1 then 1 else 0)).readReg q.2)) = interleaveParts outs1 outs2 := by
                  rw [← hdefsD]; apply List.map_congr_left; intro q hq
                  obtain ⟨b', hb', hqb⟩ := List.mem_flatMap.1 hq
                  obtain ⟨ap', hap', hbap'⟩ := List.mem_flatMap.1 hb'
                  have hqTk : q.2 ∈ (apsDual.flatMap (·.2)).flatMap Bound.taken :=
                    List.mem_flatMap.2 ⟨b', hb', bound_def_in_taken (hass ap' (.tail _ (List.mem_append_left _ hap')) b' hbap')
                      (hfxAll ap' (.tail _ (List.mem_append_left _ hap')) b' hbap') hqb⟩
                  have hne : q.2 ≠ rc := fun h => hrcNotD (h ▸ hqTk)
                  simp [readReg_setReg_ne _ hne]
                refine ⟨_, by rw [hrun, Option.map_some]; congr 2; rw [← hmem, ← hmemD]; rfl, ?_⟩
                rw [readBack_eq_insertList]
                have hdefsEq : ((((testMI64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (seedReg, rSeed)),
                    Bound.input (X86.Table.immSlot .imm32 .w64) (.i 0)]) :: (apsDual ++ [(X86.Op.setccM .unsignedLt,
                    [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)])])).flatMap (·.2)).flatMap Bound.defs).map
                    (fun q => (q.1, (coreD.setReg rc (if cf1 then 1 else 0)).readReg q.2)) =
                    interleaveParts outs1 outs2 ++ [(c, if cf1 then 1 else 0)] := by
                  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
                    Bound.defs, List.nil_append, List.map_append, hdefsDFinal, List.map_cons, List.map_nil,
                    readReg_setReg_eq]
                have hdefsEq2 : ((((((testMI64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (seedReg, rSeed)),
                    Bound.input (X86.Table.immSlot .imm32 .w64) (.i 0)]) :: (apsDual ++ [(X86.Op.setccM .unsignedLt,
                    [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)])])).flatMap (·.2)).flatMap Bound.defs).map
                    fun q => (q.1, q.2)).map fun p => (p.1, (coreD.setReg rc (if cf1 then 1 else 0)).readReg p.2)) =
                    interleaveParts outs1 outs2 ++ [(c, if cf1 then 1 else 0)] := by
                  simpa [List.map_map] using hdefsEq
                rw [hdefsEq2]; simp [trailOut]; exact .refl _

/-! ## 6. `tryDualAdx` soundness -/

private theorem distinct_nodup : ∀ {xs : List VReg}, distinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
      simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.2 ⟨?_, distinct_nodup h.2⟩
      intro hm; exact Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.2 hm))

private theorem chainSpliceOk_defs_nodup {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) : (parts.flatMap (·.2.1)).Nodup := by
  cases hbp : bindParts parts with
  | none => simp [chainSpliceOk, hbp] at hok
  | some bp => simp only [chainSpliceOk, hbp, Bool.and_eq_true] at hok; exact distinct_nodup hok.1.2

private theorem regsDisjoint_spec {xs ys : List VReg} (h : regsDisjoint xs ys = true) :
    ∀ x ∈ xs, x ∉ ys := by
  simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true'] at h
  intro x hx hmem; exact Bool.false_ne_true ((h x hx).symm.trans (List.contains_iff_mem.2 hmem))

private theorem convertAdxChain_defs_eq {targetOp : X86.Op} {allowTrail : Bool} {zeroReg? : Option VReg}
    {orig conv : List (X86.Op × List VReg × List (XArg VReg))}
    {trail : Option (X86.Op × List VReg × List (XArg VReg))}
    (hc : convertAdxChain targetOp allowTrail zeroReg? orig = some (conv, trail)) :
    conv.flatMap (·.2.1) ++ trail.toList.flatMap (·.2.1) = orig.flatMap (·.2.1) := by
  obtain ⟨_, first, rest, r0, rs, rfl, hr0, hrs, hshape⟩ := convertAdxChain_spec hc
  have hrow : ∀ isF (p q : X86.Op × List VReg × List (XArg VReg)),
      convertAdxRow isF targetOp zeroReg? p = some q → q.2.1 = p.2.1 := by
    intro isF p q h
    rcases convertAdxRow_bindRow h with ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ <;> rfl
  have hlist : ∀ (xs ys : List (X86.Op × List VReg × List (XArg VReg))),
      xs.mapM (convertAdxRow false targetOp zeroReg?) = some ys →
      ys.flatMap (·.2.1) = xs.flatMap (·.2.1) := by
    intro xs; induction xs with
    | nil => intro ys h; simp [List.mapM_nil, pure] at h; subst h; rfl
    | cons x xs ih =>
        intro ys h; simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨y, hy, ys', hys', rfl⟩ := h; simp [hrow false x y hy, ih ys' hys']
  rcases hshape with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ <;> simp [hrow true first r0 hr0, hlist rest rs hrs]

private theorem convertAdxChain_uses_sub {targetOp : X86.Op} {allowTrail : Bool} {zeroReg? : Option VReg}
    {orig conv : List (X86.Op × List VReg × List (XArg VReg))}
    {trail : Option (X86.Op × List VReg × List (XArg VReg))}
    (hc : convertAdxChain targetOp allowTrail zeroReg? orig = some (conv, trail)) :
    ∀ u ∈ conv.flatMap (fun p => xargsRegs p.2.2),
      u ∈ orig.flatMap (fun p => xargsRegs p.2.2) ∨ zeroReg? = some u := by
  obtain ⟨_, first, rest, r0, rs, rfl, hr0, hrs, hshape⟩ := convertAdxChain_spec hc
  have hlist : ∀ (xs ys : List (X86.Op × List VReg × List (XArg VReg))),
      xs.mapM (convertAdxRow false targetOp zeroReg?) = some ys →
      ∀ u ∈ ys.flatMap (fun p => xargsRegs p.2.2),
        u ∈ xs.flatMap (fun p => xargsRegs p.2.2) ∨ zeroReg? = some u := by
    intro xs; induction xs with
    | nil => intro ys h; simp [List.mapM_nil, pure] at h; subst h; intro _ hm; cases hm
    | cons x xs ih =>
        intro ys h; simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨y, hy, ys', hys', rfl⟩ := h
        intro u hu; simp only [List.flatMap_cons, List.mem_append] at hu
        rcases hu with h1 | h2
        · rcases convertAdxRow_uses_sub hy u h1 with ha | hb; exact .inl (List.mem_append_left _ ha); exact .inr hb
        · rcases ih ys' hys' u h2 with ha | hb; exact .inl (List.mem_append_right _ ha); exact .inr hb
  intro u hu; simp only [List.flatMap_cons, List.mem_append] at hu
  rcases hshape with ⟨_, rfl⟩ | ⟨c, _, rfl⟩
  · rcases hu with h1 | h2
    · rcases convertAdxRow_uses_sub hr0 u h1 with ha | hb; exact .inl (List.mem_append_left _ ha); exact .inr hb
    · rcases hlist rest rs hrs u h2 with ha | hb; exact .inl (List.mem_append_right _ ha); exact .inr hb
  · rcases hu with h1 | h2
    · rcases convertAdxRow_uses_sub hr0 u h1 with ha | hb; exact .inl (by simp [ha]); exact .inr hb
    · rcases hlist rest rs hrs u h2 with ha | hb; exact .inl (by simp [ha]); exact .inr hb

private theorem seedReg_mem_uses {a1 : List (X86.Op × List VReg × List (XArg VReg))} {seedReg : VReg}
    (h : (match a1 with | (_, [_], [.r r, .r _]) :: _ => some r | _ => none) = some seedReg) :
    seedReg ∈ a1.flatMap (fun p => xargsRegs p.2.2) := by
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [xargsRegs, XArg.regs]
  · cases h

private theorem tryDualAdx_finish {ρ ρ2 : Env} {mem : Memory} {ctx : Word}
    {seedReg : VReg} {a1 a2 : List (X86.Op × List VReg × List (XArg VReg))}
    {t1 : Option (X86.Op × List VReg × List (XArg VReg))}
    {outs1 outs2 : List (VReg × Word)} {cf1 of2 : Bool}
    (h1o : ∀ p ∈ a1, p.1 = adcxRM64) (h2o : ∀ p ∈ a2, p.1 = adoxRM64)
    (ht1Shape : t1 = none ∨ ∃ c, t1 = some (X86.Op.setccM .unsignedLt, [c], []))
    (hseedMem : seedReg ∈ a1.flatMap (fun p => xargsRegs p.2.2))
    (hev1 : evalCore ρ false a1 = some (outs1, cf1))
    (hev2 : evalCore ρ false a2 = some (outs2, of2))
    (hdefA1 : ∀ u ∈ a1.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w)
    (hdefA2 : ∀ u ∈ a2.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w)
    (hokF : chainSpliceOk ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList) = true)
    (hρ2 : EnvRel ρ2 (insertList (insertList ρ (outs1 ++ trailOut t1 cf1)) outs2))
    (hndA1 : (outs1.map Prod.fst ++ (trailOut t1 cf1).map Prod.fst).Nodup)
    (hndA2 : (outs2.map Prod.fst).Nodup)
    (hdisjA : ∀ x ∈ outs1.map Prod.fst ++ (trailOut t1 cf1).map Prod.fst, x ∉ outs2.map Prod.fst) :
    ∃ ρF, Inst.exec ρ mem ctx (.chain ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList)) = some (ρF, mem) ∧
      EnvRel ρ2 ρF := by
  have hdefFused : ∀ u ∈ ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList).flatMap (fun p => xargsRegs p.2.2),
      ∃ w, ρ[u]? = some w := by
    intro u hu
    simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hu
    rcases hu with (hS | hI) | hT
    · simp [xargsRegs, XArg.regs] at hS; rw [hS]; exact hdefA1 seedReg hseedMem
    · obtain ⟨p, hp, hup⟩ := List.mem_flatMap.1 hI
      rcases (mem_interleaveParts_iff a1 a2 p).1 hp with hp1 | hp2
      · exact hdefA1 u (List.mem_flatMap.2 ⟨p, hp1, hup⟩)
      · exact hdefA2 u (List.mem_flatMap.2 ⟨p, hp2, hup⟩)
    · rcases ht1Shape with rfl | ⟨c, rfl⟩ <;> simp [xargsRegs] at hT
  obtain ⟨ρF, hF, hrelF⟩ := exec_fusedDual_eq_evalDual h1o h2o ht1Shape hev1 hev2 hdefFused hokF
  refine ⟨ρF, hF, hρ2.trans (EnvRel.trans ?_ (fun x => (hrelF x).symm))⟩
  rw [← insertList_append]
  have hndLeft : (((outs1 ++ trailOut t1 cf1) ++ outs2).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_append]
    exact List.nodup_append.2 ⟨hndA1, hndA2, fun x hx y hy hxy => hdisjA x hx (hxy ▸ hy)⟩
  have hndRight : ((interleaveParts outs1 outs2 ++ trailOut t1 cf1).map Prod.fst).Nodup := by
    rw [List.map_append, map_interleaveParts]
    obtain ⟨hndO1, hndT1, hdisjO1T1⟩ := List.nodup_append.1 hndA1
    refine List.nodup_append.2 ⟨nodup_interleaveParts hndO1 hndA2 (fun x hx => hdisjA x (List.mem_append_left _ hx)), hndT1, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases (mem_interleaveParts_iff _ _ x).1 hx with hx1 | hx2
    · exact hdisjO1T1 x hx1 x hy rfl
    · exact hdisjA x (List.mem_append_right _ hy) hx2
  refine insertList_perm_eq hndLeft hndRight ?_ ?_
  · intro p hp; simp only [List.mem_append, mem_interleaveParts_iff] at hp ⊢
    rcases hp with (h | h) | h; exact .inl (.inl h); exact .inr h; exact .inl (.inr h)
  · intro p hp; simp only [List.mem_append, mem_interleaveParts_iff] at hp ⊢
    rcases hp with (h | h) | h; exact .inl (.inl h); exact .inr h; exact .inl (.inr h)

private theorem tryDualAdx_exec {zeroReg? : Option VReg}
    {p1 p2 fused : List (X86.Op × List VReg × List (XArg VReg))}
    {ρ ρ1 ρ2 : Env} {mem mem1 mem2 : Memory} {ctx : Word}
    (hz : ∀ z, zeroReg? = some z → ρ[z]? = some 0)
    (htry : tryDualAdx zeroReg? p1 p2 = some fused)
    (h1 : Inst.exec ρ mem ctx (.chain p1) = some (ρ1, mem1))
    (h2 : Inst.exec ρ1 mem1 ctx (.chain p2) = some (ρ2, mem2)) :
    mem2 = mem ∧ ∃ ρF, Inst.exec ρ mem ctx (.chain fused) = some (ρF, mem) ∧ EnvRel ρ2 ρF := by
  unfold tryDualAdx at htry
  dsimp only at htry
  by_cases hboth : ((splitTrailingSetb p1).isSome && (splitTrailingSetb p2).isSome) = true
  · simp only [hboth, ↓reduceIte] at htry; cases htry
  · simp only [hboth] at htry
    have hfst : (if (splitTrailingSetb p2).isSome = true then (p2, p1) else (p1, p2)).1 =
        (if (splitTrailingSetb p2).isSome = true then p2 else p1) := by split <;> rfl
    have hsnd : (if (splitTrailingSetb p2).isSome = true then (p2, p1) else (p1, p2)).2 =
        (if (splitTrailingSetb p2).isSome = true then p1 else p2) := by split <;> rfl
    rw [hfst, hsnd] at htry
    cases hc1 : convertAdxChain adcxRM64 true zeroReg? (if (splitTrailingSetb p2).isSome then p2 else p1)
    · simp [hc1] at htry
    rename_i at1; rcases at1 with ⟨a1, t1⟩
    simp only [hc1] at htry
    cases hc2 : convertAdxChain adoxRM64 false zeroReg? (if (splitTrailingSetb p2).isSome then p1 else p2)
    · simp [hc2] at htry
    rename_i at2; rcases at2 with ⟨a2, t2⟩
    simp only [hc2] at htry
    have hseedEx : ∃ seedReg, seedReg ∈ a1.flatMap (fun p => xargsRegs p.2.2) ∧
        (if ((match zeroReg? with
              | none => true
              | some z => !(p1.flatMap (·.2.1)).contains z && !(p2.flatMap (·.2.1)).contains z) &&
             regsDisjoint (p1.flatMap (·.2.1)) (p2.flatMap fun p => xargsRegs p.2.2) &&
             regsDisjoint (p2.flatMap (·.2.1)) (p1.flatMap fun p => xargsRegs p.2.2) &&
             regsDisjoint (p1.flatMap (·.2.1)) (p2.flatMap (·.2.1)) &&
             chainSpliceOk p1 && chainSpliceOk p2 &&
             chainSpliceOk ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList) &&
             tiedNoLaterUse ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList)) = true
         then some ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList)
         else none) = some fused := by
      cases hseed : a1 with
      | nil => simp [hseed] at htry
      | cons hd tl =>
          rcases hd with ⟨oS, dsS, asS⟩
          cases dsS with
          | nil => simp [hseed] at htry
          | cons dS dsT =>
              cases dsT with
              | cons _ _ => simp [hseed] at htry
              | nil =>
                  cases asS with
                  | nil => simp [hseed] at htry
                  | cons aS as1 =>
                      cases aS with
                      | m _ | i _ => simp [hseed] at htry
                      | r seedReg =>
                          cases as1 with
                          | nil => simp [hseed] at htry
                          | cons bS as2 =>
                              cases bS with
                              | m _ | i _ => simp [hseed] at htry
                              | r _ =>
                                  cases as2 with
                                  | cons _ _ => simp [hseed] at htry
                                  | nil =>
                                      simp only [hseed, bind, Option.bind_some] at htry
                                      exact ⟨seedReg, by simp [xargsRegs, XArg.regs], htry⟩
    obtain ⟨seedReg, hseedMem, hguard⟩ := hseedEx
    by_cases hcond : ((match zeroReg? with
              | none => true
              | some z => !(p1.flatMap (·.2.1)).contains z && !(p2.flatMap (·.2.1)).contains z) &&
             regsDisjoint (p1.flatMap (·.2.1)) (p2.flatMap fun p => xargsRegs p.2.2) &&
             regsDisjoint (p2.flatMap (·.2.1)) (p1.flatMap fun p => xargsRegs p.2.2) &&
             regsDisjoint (p1.flatMap (·.2.1)) (p2.flatMap (·.2.1)) &&
             chainSpliceOk p1 && chainSpliceOk p2 &&
             chainSpliceOk ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList) &&
             tiedNoLaterUse ((testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hguard; subst hguard
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨hzeroOk, hdisj12u⟩, _⟩, hdisj12d⟩, hok1⟩, hok2⟩, hokF⟩, _⟩ := hcond
      have hd1u2 := regsDisjoint_spec hdisj12u
      have hd1d2 := regsDisjoint_spec hdisj12d
      have hnd1 := chainSpliceOk_defs_nodup hok1
      have hnd2 := chainSpliceOk_defs_nodup hok2
      have ht2None : t2 = none := by
        unfold convertAdxChain at hc2
        cases hs : splitTrailingSetb (if (splitTrailingSetb p2).isSome then p1 else p2) with
        | some _ => simp [hs] at hc2
        | none =>
            simp only [hs] at hc2
            cases hsrc : (if (splitTrailingSetb p2).isSome then p1 else p2) with
            | nil => rw [hsrc] at hc2; simp at hc2
            | cons hd tl =>
                rw [hsrc] at hc2
                by_cases he : tl.isEmpty = true
                · simp [he] at hc2
                · cases h1 : convertAdxRow true adoxRM64 zeroReg? hd with
                  | none => simp [he, h1] at hc2
                  | some r0 =>
                      cases h2 : tl.mapM (convertAdxRow false adoxRM64 zeroReg?) with
                      | none => simp [he, h1, h2] at hc2
                      | some rs => simp [he, h1, h2] at hc2; exact hc2.2.symm
      obtain ⟨ha1Ops, _, _, _, _, _, _, _, ht1ShapeRaw⟩ := convertAdxChain_spec hc1
      obtain ⟨ha2Ops, _⟩ := convertAdxChain_spec hc2
      have ht1Shape : t1 = none ∨ ∃ c, t1 = some (X86.Op.setccM .unsignedLt, [c], []) := by
        rcases ht1ShapeRaw with ⟨h, _⟩ | ⟨c, h, _⟩; exact .inl h; exact .inr ⟨c, h⟩
      have htrailMap : ∀ cf, (trailOut t1 cf).map Prod.fst = t1.toList.flatMap (·.2.1) := by
        intro cf; rcases ht1Shape with rfl | ⟨c, rfl⟩ <;> rfl
      by_cases ht2 : (splitTrailingSetb p2).isSome = true
      · simp only [ht2, ↓reduceIte] at hc1 hc2
        obtain ⟨rfl, outs2, of2, hev2, hrel1, hdef1⟩ := exec_origChain_eq_evalCore hz hc2 hok1 h1
        have houts2Defs : outs2.map Prod.fst = p1.flatMap (·.2.1) := by
          rw [evalCore_defs hev2]; have := convertAdxChain_defs_eq hc2; rw [ht2None] at this; simpa using this
        have hzero1 : ∀ z, zeroReg? = some z → ρ1[z]? = some 0 := by
          intro z hzEq
          have hzNotD1 : z ∉ p1.flatMap (·.2.1) := by
            simp only [hzEq, Bool.and_eq_true, Bool.not_eq_true'] at hzeroOk
            intro hm; exact Bool.false_ne_true (hzeroOk.1.symm.trans (List.contains_iff_mem.2 hm))
          rw [hrel1 z, ht2None]; simp only [trailOut, List.append_nil]
          rw [insertList_lookup_not_mem (by rw [houts2Defs]; exact hzNotD1)]; exact hz z hzEq
        obtain ⟨hmem2, outs1, cf1, hev1', hrel2, hdef2'⟩ := exec_origChain_eq_evalCore hzero1 hc1 hok2 h2
        have hρ1AgreeP2 : ∀ u ∈ p2.flatMap (fun p => xargsRegs p.2.2), ρ1[u]? = ρ[u]? := by
          intro u hu; rw [hrel1 u, ht2None]; simp only [trailOut, List.append_nil]
          exact insertList_lookup_not_mem (by rw [houts2Defs]; intro hm; exact hd1u2 u hm hu)
        have hρ1AgreeA1 : ∀ u ∈ a1.flatMap (fun p => xargsRegs p.2.2), ρ1[u]? = ρ[u]? := by
          intro u hu; rcases convertAdxChain_uses_sub hc1 u hu with hInP2 | hZeroU
          · exact hρ1AgreeP2 u hInP2
          · rw [hzero1 u hZeroU, hz u hZeroU]
        have hev1 : evalCore ρ false a1 = some (outs1, cf1) := by rw [← evalCore_env_agree hρ1AgreeA1]; exact hev1'
        have hdefA1 : ∀ u ∈ a1.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w := by
          intro u hu; rcases convertAdxChain_uses_sub hc1 u hu with hInP2 | hZeroU
          · obtain ⟨w, hw⟩ := hdef2' u hInP2; rw [hρ1AgreeP2 u hInP2] at hw; exact ⟨w, hw⟩
          · exact ⟨0, hz u hZeroU⟩
        have hdefA2 : ∀ u ∈ a2.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w := by
          intro u hu; rcases convertAdxChain_uses_sub hc2 u hu with hInP1 | hZeroU
          · exact hdef1 u hInP1
          · exact ⟨0, hz u hZeroU⟩
        have houts1Defs : outs1.map Prod.fst ++ (trailOut t1 cf1).map Prod.fst = p2.flatMap (·.2.1) := by
          rw [evalCore_defs hev1, htrailMap]; exact convertAdxChain_defs_eq hc1
        have hρ2Eq : EnvRel ρ2 (insertList (insertList ρ (outs1 ++ trailOut t1 cf1)) outs2) := by
          have hstep1 : EnvRel ρ2 (insertList (insertList ρ outs2) (outs1 ++ trailOut t1 cf1)) :=
            hrel2.trans (insertList_envRel (by simpa [ht2None, trailOut] using hrel1) _)
          refine hstep1.trans ?_
          rw [← insertList_append, ← insertList_append]
          have hndA : ((outs2 ++ (outs1 ++ trailOut t1 cf1)).map Prod.fst).Nodup := by
            rw [List.map_append, List.map_append, houts2Defs, houts1Defs]
            exact List.nodup_append.2 ⟨hnd1, hnd2, fun x hx y hy hxy => hd1d2 x hx (hxy ▸ hy)⟩
          have hndB : (((outs1 ++ trailOut t1 cf1) ++ outs2).map Prod.fst).Nodup := by
            rw [List.map_append, List.map_append, houts2Defs, houts1Defs]
            exact List.nodup_append.2 ⟨hnd2, hnd1, fun x hx y hy hxy => hd1d2 y hy (hxy ▸ hx)⟩
          exact insertList_perm_eq hndA hndB
            (fun p hp => by simp only [List.mem_append] at hp ⊢; rcases hp with h | h | h; exact .inr h; exact .inl (.inl h); exact .inl (.inr h))
            (fun p hp => by simp only [List.mem_append] at hp ⊢; rcases hp with (h | h) | h; exact .inr (.inl h); exact .inr (.inr h); exact .inl h)
        exact ⟨hmem2, tryDualAdx_finish ha1Ops ha2Ops ht1Shape hseedMem hev1 hev2 hdefA1 hdefA2 hokF hρ2Eq
          (by rw [houts1Defs]; exact hnd2) (by rw [houts2Defs]; exact hnd1)
          (by rw [houts1Defs, houts2Defs]; intro x hx hm; exact hd1d2 x hm hx)⟩
      · have ht2F : (splitTrailingSetb p2).isSome = false := by
          cases h : (splitTrailingSetb p2).isSome with | false => rfl | true => exact absurd h ht2
        simp only [ht2F, Bool.false_eq_true, ↓reduceIte] at hc1 hc2
        obtain ⟨rfl, outs1, cf1, hev1, hrel1, hdef1⟩ := exec_origChain_eq_evalCore hz hc1 hok1 h1
        have houts1Defs : outs1.map Prod.fst ++ (trailOut t1 cf1).map Prod.fst = p1.flatMap (·.2.1) := by
          rw [evalCore_defs hev1, htrailMap]; exact convertAdxChain_defs_eq hc1
        have hzero1 : ∀ z, zeroReg? = some z → ρ1[z]? = some 0 := by
          intro z hzEq
          have hzNotD1 : z ∉ p1.flatMap (·.2.1) := by
            simp only [hzEq, Bool.and_eq_true, Bool.not_eq_true'] at hzeroOk
            intro hm; exact Bool.false_ne_true (hzeroOk.1.symm.trans (List.contains_iff_mem.2 hm))
          rw [hrel1 z, insertList_lookup_not_mem (by rw [List.map_append, houts1Defs]; exact hzNotD1)]; exact hz z hzEq
        obtain ⟨hmem2, outs2, of2, hev2', hrel2, hdef2'⟩ := exec_origChain_eq_evalCore hzero1 hc2 hok2 h2
        have houts2Defs : outs2.map Prod.fst = p2.flatMap (·.2.1) := by
          rw [evalCore_defs hev2']; have := convertAdxChain_defs_eq hc2; rw [ht2None] at this; simpa using this
        have hρ1AgreeP2 : ∀ u ∈ p2.flatMap (fun p => xargsRegs p.2.2), ρ1[u]? = ρ[u]? := by
          intro u hu; rw [hrel1 u, insertList_lookup_not_mem (by rw [List.map_append, houts1Defs]; intro hm; exact hd1u2 u hm hu)]
        have hρ1AgreeA2 : ∀ u ∈ a2.flatMap (fun p => xargsRegs p.2.2), ρ1[u]? = ρ[u]? := by
          intro u hu; rcases convertAdxChain_uses_sub hc2 u hu with hInP2 | hZeroU
          · exact hρ1AgreeP2 u hInP2
          · rw [hzero1 u hZeroU, hz u hZeroU]
        have hev2 : evalCore ρ false a2 = some (outs2, of2) := by rw [← evalCore_env_agree hρ1AgreeA2]; exact hev2'
        have hdefA1 : ∀ u ∈ a1.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w := by
          intro u hu; rcases convertAdxChain_uses_sub hc1 u hu with hInP1 | hZeroU
          · exact hdef1 u hInP1
          · exact ⟨0, hz u hZeroU⟩
        have hdefA2 : ∀ u ∈ a2.flatMap (fun p => xargsRegs p.2.2), ∃ w, ρ[u]? = some w := by
          intro u hu; rcases convertAdxChain_uses_sub hc2 u hu with hInP2 | hZeroU
          · obtain ⟨w, hw⟩ := hdef2' u hInP2; rw [hρ1AgreeP2 u hInP2] at hw; exact ⟨w, hw⟩
          · exact ⟨0, hz u hZeroU⟩
        have hρ2Eq : EnvRel ρ2 (insertList (insertList ρ (outs1 ++ trailOut t1 cf1)) outs2) :=
          hrel2.trans (by simpa [ht2None, trailOut] using insertList_envRel hrel1 outs2)
        exact ⟨hmem2, tryDualAdx_finish ha1Ops ha2Ops ht1Shape hseedMem hev1 hev2 hdefA1 hdefA2 hokF hρ2Eq
          (by rw [houts1Defs]; exact hnd1) (by rw [houts2Defs]; exact hnd2)
          (by rw [houts1Defs, houts2Defs]; exact hd1d2)⟩
    · simp only [hcond] at hguard; cases hguard

/-! ## 7. Chunk decomposition & whole-program lock-step simulation -/

private def execXmmSeq (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word) :
    List (Inst VReg) → (ext : ExternSpec.ExternEnv := .empty) → Option (Env × X86.Xmms × Memory)
  | [], _ => some (ρ, xmms, mem)
  | i :: is, ext => do
      let (ρ', xmms', mem') ← i.execXmm ρ xmms mem ctx ext
      execXmmSeq ρ' xmms' mem' ctx is ext

private theorem execXmm_ext_eq {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word}
    {i : Inst VReg} {ext₁ ext₂ : ExternSpec.ExternEnv}
    (hne : ∀ id a r, i ≠ .externCall id a r) :
    i.execXmm ρ xmms mem ctx ext₁ = i.execXmm ρ xmms mem ctx ext₂ := by
  cases i <;> first | rfl | exact absurd rfl (hne _ _ _)

private theorem execXmmSeq_ext_eq {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word}
    {ext₁ ext₂ : ExternSpec.ExternEnv} :
    ∀ {is : List (Inst VReg)},
      (∀ i ∈ is, ∀ id a r, i ≠ .externCall id a r) →
      execXmmSeq ρ xmms mem ctx is ext₁ = execXmmSeq ρ xmms mem ctx is ext₂
  | [], _ => rfl
  | i :: is, h => by
      simp only [execXmmSeq, bind]
      rw [execXmm_ext_eq (ext₂ := ext₂) (h i (.head _))]
      cases i.execXmm ρ xmms mem ctx ext₂ with
      | none => rfl
      | some r => rcases r with ⟨ρ1, xm1, m1⟩; exact execXmmSeq_ext_eq (fun j hj => h j (.tail _ hj))

private theorem execXmmSeq_append {ρ ρ1 : Env} {xm xm1 : X86.Xmms}
    {m m1 : Memory} {ctx : Word} {xs ys : List (Inst VReg)} {ext : ExternSpec.ExternEnv}
    (h1 : execXmmSeq ρ xm m ctx xs ext = some (ρ1, xm1, m1)) :
    execXmmSeq ρ xm m ctx (xs ++ ys) ext = execXmmSeq ρ1 xm1 m1 ctx ys ext := by
  induction xs generalizing ρ xm m with
  | nil => simp [execXmmSeq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; rfl
  | cons x xs ih =>
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨ρ', xm', m'⟩, hx, hrest⟩ := h1
      simp only [List.cons_append, execXmmSeq, bind, hx, Option.bind_some]
      exact ih hrest

private theorem evalAmode_congr {ρ σ : Env} {ctx : Word} {a : Amode VReg} (heq : EnvRel ρ σ) :
    evalAmode ρ ctx a = evalAmode σ ctx a := by
  rcases a with ⟨base, index, disp⟩
  cases base with
  | none => cases index with | none => rfl | some iv => simp [evalAmode, heq iv.1]
  | some bv =>
      cases bv with
      | ctx => cases index with | none => rfl | some iv => simp [evalAmode, heq iv.1]
      | r br => cases index with | none => simp [evalAmode, heq br] | some iv => simp [evalAmode, heq br, heq iv.1]

private theorem execBound_congr {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {fl : X86.ByteEval.Flags} {parts : List (X86.Op × List (Bound VReg))}
    (heq : EnvRel ρ σ) (hx : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧ EnvRel ρ' σ' := by
  unfold execBound at hx ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hx
  have hmap : ∀ (ls : List (GPR × VReg)), ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
    intro ls; induction ls with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, loadValue, heq x.2, ih]
  refine ⟨readBack core σ pl.reads.reverse,
    ⟨(margs, pl), hfold, vals, by rw [hmap]; exact hvals, u, hguard, (core, fl'), hrun, rfl, rfl, rfl⟩,
    readBack_congr core heq pl.reads.reverse⟩

private theorem execXmm_chain (ρ : Env) (xm : X86.Xmms) (mem : Memory) (ctx : Word)
    (parts : List (X86.Op × List VReg × List (XArg VReg))) :
    (Inst.chain parts).execXmm ρ xm mem ctx =
      (Inst.exec ρ mem ctx (.chain parts)).map fun p => (p.1, xm, p.2) := by
  simp only [Inst.execXmm, Inst.exec]
  cases bindParts parts with
  | none => rfl
  | some bp =>
      simp only [bind, Option.bind_some]
      cases execBound bp ρ mem ctx <;> rfl

private theorem execXmm_zero (ρ : Env) (xm : X86.Xmms) (mem : Memory) (ctx : Word) (z : VReg) :
    (Inst.zero z).execXmm ρ xm mem ctx = some (ρ.insert z 0, xm, mem) := by
  have hz := Xv.exec_zero ρ mem ctx z
  simp only [Inst.exec] at hz
  simp only [Inst.execXmm]
  cases hr : execRows [(zeroRow, [.reg .rax, .reg .rax])] { registers := fun _ => 0, memory := mem } with
  | none => simp [hr] at hz
  | some res =>
      obtain ⟨core, fl⟩ := res
      simp only [hr, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at hz ⊢
      exact ⟨hz.1, trivial, hz.2⟩

private theorem execXmm_congr {ρ σ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (heq : EnvRel ρ σ)
    (h : i.execXmm ρ xm mem ctx ext = some (ρ', xm', mem')) :
    ∃ σ', i.execXmm σ xm mem ctx ext = some (σ', xm', mem') ∧ EnvRel ρ' σ' := by
  have hevalAmode : ∀ am, evalAmode σ ctx am = evalAmode ρ ctx am := fun am => (evalAmode_congr heq).symm
  cases i with
  | op o defs args =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      obtain ⟨σ', hex', hr⟩ := execBound_congr heq hex
      exact ⟨σ', by simp [Inst.execXmm, hbs, hex'], hr⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨pb, hpb, cb, hcb, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      obtain ⟨σ', hex', hr⟩ := execBound_congr heq hex
      exact ⟨σ', by simp [Inst.execXmm, hpb, hcb, hex'], hr⟩
  | chain parts =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρ1, m1, fl1⟩, hex, rfl, rfl, rfl⟩ := h
      obtain ⟨σ', hex', hr⟩ := execBound_congr heq hex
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
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h; exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
      | vzero d => simp only [Inst.execXmm, VecInst.exec] at h; cases h; exact ⟨σ, rfl, heq⟩
      | vbin op d s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩ := h; exact ⟨σ, ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩, heq⟩
      | vshift op d imm =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h; exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
      | vpshufd d s imm =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h; exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
      | vmovdFromGpr d src =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨w, hw, rfl, rfl, rfl⟩ := h; exact ⟨σ, ⟨w, by rw [← heq src]; exact hw, rfl, rfl, rfl⟩, heq⟩
      | vmovdToGpr dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h; exact ⟨σ.insert dst _, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
      | vmovqFromGpr d src =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨w, hw, rfl, rfl, rfl⟩ := h; exact ⟨σ, ⟨w, by rw [← heq src]; exact hw, rfl, rfl, rfl⟩, heq⟩
      | vmovqToGpr dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h; exact ⟨σ.insert dst _, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
      | vpmovmskb dst s =>
          simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨v, hv, rfl, rfl, rfl⟩ := h; exact ⟨σ.insert dst _, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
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

private theorem execXmmSeq_congr {ρ σ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {is : List (Inst VReg)} {ext : ExternSpec.ExternEnv} (heq : EnvRel ρ σ) (hx : execXmmSeq ρ xm mem ctx is ext = some (ρ', xm', mem')) :
    ∃ σ', execXmmSeq σ xm mem ctx is ext = some (σ', xm', mem') ∧ EnvRel ρ' σ' := by
  induction is generalizing ρ σ xm mem with
  | nil => simp [execXmmSeq] at hx; obtain ⟨rfl, rfl, rfl⟩ := hx; exact ⟨σ, rfl, heq⟩
  | cons i is ih =>
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨ρ1, xm1, m1⟩, hi, hrest⟩ := hx
      obtain ⟨σ1, hi2, hrel1⟩ := execXmm_congr heq hi
      obtain ⟨σ2, hrest2, hrel2⟩ := ih hrel1 hrest
      exact ⟨σ2, by simp [execXmmSeq, hi2, hrest2], hrel2⟩

private theorem execXmmSeq_append_inv {ρ ρ' : Env} {xm xm' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} :
    ∀ {is js : List (Inst VReg)},
      execXmmSeq ρ xm mem ctx (is ++ js) = some (ρ', xm', mem') →
      ∃ ρ1 xm1 m1, execXmmSeq ρ xm mem ctx is = some (ρ1, xm1, m1) ∧
        execXmmSeq ρ1 xm1 m1 ctx js = some (ρ', xm', mem')
  | [], _, h => ⟨ρ, xm, mem, rfl, h⟩
  | i :: is, js, h => by
      simp only [List.cons_append, execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := h
      obtain ⟨ρ2, xm2, m2, his, hjs⟩ := execXmmSeq_append_inv hrest
      exact ⟨ρ2, xm2, m2, by simp [execXmmSeq, bind, h1, his], hjs⟩

private theorem execXmmSeq_preserves_not_def {z : VReg} :
    ∀ {is : List (Inst VReg)} {ρ ρ' : Env} {xm xm' : X86.Xmms}
      {mem mem' : Memory} {ctx : Word},
      z ∉ is.flatMap Inst.defs →
      execXmmSeq ρ xm mem ctx is = some (ρ', xm', mem') →
      ρ'[z]? = ρ[z]?
  | [], _, _, _, _, _, _, _, _, h => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | i :: is, ρ, ρ', xm, xm', mem, mem', ctx, hnot, h => by
      simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, hi, hrest⟩ := h
      obtain ⟨_, _, _, hfr⟩ :=
        Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρ) (fun _ _ => rfl) hi
      exact (execXmmSeq_preserves_not_def hnot.2 hrest).trans (hfr z hnot.1).1

private theorem commute_chain_one {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) {i : Inst VReg}
    (hcan : canHoistBefore (Inst.uses (.chain parts)) (Inst.defs (.chain parts)) i = true)
    {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xm mem ctx [.chain parts, i] = some (ρ', xm', mem')) :
    ∃ ρ'', execXmmSeq ρ xm mem ctx [i, .chain parts] = some (ρ'', xm', mem') ∧
      EnvRel ρ' ρ'' := by
  simp only [canHoistBefore, Bool.and_eq_true] at hcan
  obtain ⟨⟨⟨hsimp, _⟩, hdisjU⟩, hdisjD⟩ := hcan
  have hU := regsDisjoint_spec hdisjU
  have hD := regsDisjoint_spec hdisjD
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hc1, ⟨ρ2, xm2, m2⟩, hi1, rfl, rfl, rfl⟩ := h
  rw [execXmm_chain, Option.map_eq_some_iff] at hc1
  obtain ⟨⟨ρ1', m1'⟩, hc1', heq1⟩ := hc1
  simp only [Prod.mk.injEq] at heq1
  obtain ⟨rfl, rfl, rfl⟩ := heq1
  obtain ⟨hmem1, hcmem⟩ := Proof.CarryChain.chain_exec_mem_indep hok hc1'
  rw [hmem1] at hc1' hi1
  have hfrC : ∀ u, u ∉ (Inst.chain parts).defs → ρ1'[u]? = ρ[u]? := by
    obtain ⟨_, _, _, hfr⟩ := Proof.CarryChain.inst_exec_agree_frame (i := .chain parts)
      (ρ₁ := ρ) (ρ₂ := ρ) (xmms := xm) (mem := mem) (ctx := ctx) (fun _ _ => rfl)
      (by rw [execXmm_chain, hc1']; rfl)
    intro u hu; exact (hfr u hu).1
  obtain ⟨ρi, hi2, hidef, hifr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρ)
    (fun u hu => hfrC u (hU u hu)) hi1
  have hnvI : ∀ v, i ≠ .vec v := fun v e => by subst e; simp [isSimpleInst] at hsimp
  have hn16I : ∀ vop d s1 s2, i ≠ .vec16 vop d s1 s2 :=
    fun _ _ _ _ e => by subst e; simp [isSimpleInst] at hsimp
  have hnkI : ∀ k a r, i ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isSimpleInst] at hsimp
  have hxm : xm2 = xm := by
    rw [Proof.CarryChain.execXmm_nonvec hnvI hn16I hnkI, Option.map_eq_some_iff] at hi1
    obtain ⟨⟨_, _⟩, _, he⟩ := hi1; simp only [Prod.mk.injEq] at he; exact he.2.1.symm
  rw [hxm] at hi1 hi2 ⊢
  have hc1_m2 : Inst.execXmm ρ xm m2 ctx (.chain parts) = some (ρ1', xm, m2) := by
    rw [execXmm_chain, hcmem m2]; rfl
  obtain ⟨ρ'', hc2, hcdef, hcfr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρi)
    (fun u hu => ((hifr u (fun hm => hD u hm (List.mem_append_left _ hu))).2).symm) hc1_m2
  refine ⟨ρ'', ?_, fun u => ?_⟩
  · simp [execXmmSeq, bind, hi2, hc2]
  · by_cases hcd : u ∈ (Inst.chain parts).defs
    · have hni : u ∉ i.defs := fun hm => hD u hm (List.mem_append_right _ hcd)
      have h1u : ρ2[u]? = ρ1'[u]? := (hifr u hni).1
      rcases hcdef u with he | ⟨hca, hcb⟩
      · rw [h1u, he]
      · rw [h1u, hca, hcb]; exact (hifr u hni).2.symm
    · have h2u : ρ''[u]? = ρi[u]? := (hcfr u hcd).2
      rw [h2u]
      rcases hidef u with he | ⟨hia, hib⟩
      · exact he
      · rw [hia, hib, hfrC u hcd]

private theorem commute_chain_hoist {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) :
    ∀ {hoist : List (Inst VReg)} {ρ ρ' : Env} {xm xm' : X86.Xmms}
      {mem mem' : Memory} {ctx : Word},
      (∀ i ∈ hoist, canHoistBefore (Inst.uses (.chain parts)) (Inst.defs (.chain parts)) i = true) →
      execXmmSeq ρ xm mem ctx (.chain parts :: hoist) = some (ρ', xm', mem') →
      ∃ ρ'', execXmmSeq ρ xm mem ctx (hoist ++ [.chain parts]) = some (ρ'', xm', mem') ∧
        EnvRel ρ' ρ''
  | [], _, ρ', _, _, _, _, _, _, h => ⟨ρ', h, .refl _⟩
  | i :: rest, ρ, ρ', xm, xm', mem, mem', ctx, hcan, h => by
      have hsplit : (.chain parts :: i :: rest : List (Inst VReg)) =
          [.chain parts, i] ++ rest := rfl
      rw [hsplit] at h
      obtain ⟨ρ1, xm1, m1, h12, hrest⟩ := execXmmSeq_append_inv h
      obtain ⟨ρ1', h12', heq1⟩ := commute_chain_one hok (hcan i (.head _)) h12
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at h12'
      obtain ⟨⟨ρi, xmi, mi⟩, hi, ⟨ρc, xmc, mc⟩, hc, rfl, rfl, rfl⟩ := h12'
      obtain ⟨ρ2, hrest', heq2⟩ := execXmmSeq_congr heq1 hrest
      have htail : execXmmSeq ρi xmi mi ctx (.chain parts :: rest) = some (ρ2, xm', mem') := by
        simp [execXmmSeq, bind, hc, hrest']
      obtain ⟨ρ'', hrec, heq3⟩ := commute_chain_hoist hok (fun j hj => hcan j (.tail _ hj)) htail
      exact ⟨ρ'', by simp [List.cons_append, execXmmSeq, bind, hi, hrec], heq2.trans heq3⟩

private theorem commute_store_chain {parts2 : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts2 = true) {s : Inst VReg}
    (hs : isPureStore s = true) (hdisj : regsDisjoint s.uses (parts2.flatMap (·.2.1)) = true)
    {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xm mem ctx [s, .chain parts2] = some (ρ', xm', mem')) :
    ∃ ρ'', execXmmSeq ρ xm mem ctx [.chain parts2, s] = some (ρ'', xm', mem') ∧
      EnvRel ρ' ρ'' := by
  have hU := regsDisjoint_spec hdisj
  have hsDefs : s.defs = [] := by
    cases s with
    | op o ds as => cases ds <;> simp [isPureStore, Inst.defs] at hs ⊢
    | _ => simp [isPureStore] at hs
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hs1, ⟨ρ2, xm2, m2⟩, hc2, rfl, rfl, rfl⟩ := h
  have hρ1 : ∀ (u : VReg), ρ1[u]? = ρ[u]? := by
    have ⟨_, _, _, hfr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρ) (fun _ _ => rfl) hs1
    intro u; exact (hfr u (by simp [hsDefs])).1
  have hnvS : ∀ v, s ≠ .vec v := fun v e => by subst e; simp [isPureStore] at hs
  have hn16S : ∀ vop d s1 s2, s ≠ .vec16 vop d s1 s2 :=
    fun _ _ _ _ e => by subst e; simp [isPureStore] at hs
  have hnkS : ∀ k a r, s ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isPureStore] at hs
  have hxm1 : xm1 = xm := by
    rw [Proof.CarryChain.execXmm_nonvec hnvS hn16S hnkS, Option.map_eq_some_iff] at hs1
    obtain ⟨⟨_, _⟩, _, he⟩ := hs1; simp only [Prod.mk.injEq] at he; exact he.2.1.symm
  rw [hxm1] at hs1 hc2
  rw [execXmm_chain, Option.map_eq_some_iff] at hc2
  obtain ⟨⟨ρ2', m2'⟩, hc2', heq2⟩ := hc2
  simp only [Prod.mk.injEq] at heq2
  obtain ⟨rfl, rfl, rfl⟩ := heq2
  obtain ⟨hmem2, hcmem⟩ := Proof.CarryChain.chain_exec_mem_indep hok hc2'
  rw [hmem2] at hc2' ⊢
  have hc2_mem : Inst.execXmm ρ1 xm mem ctx (.chain parts2) = some (ρ2', xm, mem) := by
    rw [execXmm_chain, hcmem mem]; rfl
  obtain ⟨ρc, hc2_run, hcdef, hcfr⟩ :=
    Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρ) (fun u _ => hρ1 u) hc2_mem
  have hagreeS : ∀ u ∈ s.uses, ρ[u]? = ρc[u]? := fun u hu => (hcfr u (hU u hu)).2.symm
  obtain ⟨ρs, hs2, _, hsfr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρc) hagreeS hs1
  refine ⟨ρs, ?_, fun u => ?_⟩
  · simp [execXmmSeq, bind, hc2_run, hs2]
  · rw [(hsfr u (by simp [hsDefs])).2]
    rcases hcdef u with he | ⟨hca, hcb⟩
    · exact he
    · rw [hca, hcb]; exact hρ1 u

private theorem commute_sink_chain {parts2 : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts2 = true) :
    ∀ {sink : List (Inst VReg)} {ρ ρ' : Env} {xm xm' : X86.Xmms}
      {mem mem' : Memory} {ctx : Word},
      (∀ s ∈ sink, isPureStore s = true) →
      regsDisjoint (sink.flatMap Inst.uses) (parts2.flatMap (·.2.1)) = true →
      execXmmSeq ρ xm mem ctx (sink ++ [.chain parts2]) = some (ρ', xm', mem') →
      ∃ ρ'', execXmmSeq ρ xm mem ctx (.chain parts2 :: sink) = some (ρ'', xm', mem') ∧
        EnvRel ρ' ρ''
  | [], _, ρ', _, _, _, _, _, _, _, h => ⟨ρ', h, .refl _⟩
  | s :: rest, ρ, ρ', xm, xm', mem, mem', ctx, hst, hdisj, h => by
      simp only [List.cons_append, execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, hs1, hrest⟩ := h
      have hdisjS : regsDisjoint s.uses (parts2.flatMap (·.2.1)) = true := by
        simp only [regsDisjoint, List.all_eq_true, List.flatMap_cons, List.mem_append] at hdisj ⊢
        exact fun x hx => hdisj x (.inl hx)
      have hdisjR : regsDisjoint (rest.flatMap Inst.uses) (parts2.flatMap (·.2.1)) = true := by
        simp only [regsDisjoint, List.all_eq_true, List.flatMap_cons, List.mem_append] at hdisj ⊢
        exact fun x hx => hdisj x (.inr hx)
      obtain ⟨ρ2, hrec, heq2⟩ :=
        commute_sink_chain hok (fun x hx => hst x (.tail _ hx)) hdisjR hrest
      have h2split : (.chain parts2 :: rest : List (Inst VReg)) = [.chain parts2] ++ rest := rfl
      rw [h2split] at hrec
      obtain ⟨ρm, xmm, mm, hc2, hrest2⟩ := execXmmSeq_append_inv hrec
      have hsc : execXmmSeq ρ xm mem ctx [s, .chain parts2] = some (ρm, xmm, mm) := by
        simp only [execXmmSeq, bind, hs1, Option.bind_some]
        exact hc2
      obtain ⟨ρm', hcs, heqm⟩ := commute_store_chain hok (hst s (.head _)) hdisjS hsc
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨ρc, xmc, mc⟩, hcr, ⟨ρs, xms, ms⟩, hsr, rfl, rfl, rfl⟩ := hcs
      obtain ⟨ρ'', hrest3, heq3⟩ := execXmmSeq_congr heqm hrest2
      refine ⟨ρ'', ?_, heq2.trans heq3⟩
      simp [execXmmSeq, bind, hcr, hsr, hrest3]

private theorem tryDualAdx_chainSpliceOk {zr : Option VReg}
    {p1 p2 fused : List (X86.Op × List VReg × List (XArg VReg))}
    (htry : tryDualAdx zr p1 p2 = some fused) :
    chainSpliceOk p1 = true ∧ chainSpliceOk p2 = true := by
  unfold tryDualAdx at htry
  dsimp only at htry
  split at htry
  · cases htry
  · simp only [bind, Option.bind_eq_some_iff] at htry
    obtain ⟨⟨_, _⟩, _, ⟨_, _⟩, _, htry⟩ := htry
    split at htry
    · simp only [Option.bind_some] at htry
      cases zr <;> dsimp only at htry <;>
      · split at htry
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact ⟨hcond.1.1.1.2, hcond.1.1.2⟩
        · cases htry
    · simp only [Option.bind_none] at htry
      cases htry

private theorem commute_store_regOnly_adx {s i : Inst VReg}
    (hs : isPureStore s = true) (hro : isRegOnlyHoist i = true)
    (hdisj : regsDisjoint i.defs s.uses = true)
    {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xm mem ctx [s, i] = some (ρ', xm', mem')) :
    ∃ ρ'', execXmmSeq ρ xm mem ctx [i, s] = some (ρ'', xm', mem') ∧ EnvRel ρ' ρ'' := by
  have hD := regsDisjoint_spec hdisj
  have hsDefs : s.defs = [] := by
    cases s with
    | op o ds as => cases ds <;> simp [isPureStore, Inst.defs] at hs ⊢
    | _ => simp [isPureStore] at hs
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hs1, ⟨ρ2, xm2, m2⟩, hi1, rfl, rfl, rfl⟩ := h
  have hρ1 : ∀ (u : VReg), ρ1[u]? = ρ[u]? := by
    obtain ⟨_, _, _, hfr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρ) (fun _ _ => rfl) hs1
    intro u; exact (hfr u (by simp [hsDefs])).1
  obtain ⟨hmem1, himem⟩ := Proof.CarryChain.regOnly_exec_mem_indep hro hi1
  rw [hmem1] at hi1 ⊢
  have hi_mem : Inst.execXmm ρ1 xm1 mem ctx i = some (ρ2, xm2, mem) := himem mem
  obtain ⟨ρi, hi2, hidef, hifr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρ) (fun u _ => hρ1 u) hi_mem
  have hxm1 : xm1 = xm := by
    have hnvS : ∀ v, s ≠ .vec v := fun v e => by subst e; simp [isPureStore] at hs
    have hn16S : ∀ vop d s1 s2, s ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by subst e; simp [isPureStore] at hs
    have hnkS : ∀ k a r, s ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isPureStore] at hs
    rw [Proof.CarryChain.execXmm_nonvec hnvS hn16S hnkS, Option.map_eq_some_iff] at hs1
    obtain ⟨⟨_, _⟩, _, he⟩ := hs1; simp only [Prod.mk.injEq] at he; exact he.2.1.symm
  have hxm2 : xm2 = xm := by
    have hnvI : ∀ v, i ≠ .vec v := fun v e => by subst e; simp [isRegOnlyHoist] at hro
    have hn16I : ∀ vop d s1 s2, i ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by subst e; simp [isRegOnlyHoist] at hro
    have hnkI : ∀ k a r, i ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isRegOnlyHoist] at hro
    rw [Proof.CarryChain.execXmm_nonvec hnvI hn16I hnkI, Option.map_eq_some_iff] at hi2
    obtain ⟨⟨_, _⟩, _, he⟩ := hi2; simp only [Prod.mk.injEq] at he; exact he.2.1.symm.trans hxm1
  rw [hxm1] at hs1 hi2
  rw [hxm2] at hi2 ⊢
  have hagreeS : ∀ u ∈ s.uses, ρ[u]? = ρi[u]? := fun u hu => by
    have hni : u ∉ i.defs := fun hm => hD u hm hu
    exact (hifr u hni).2.symm
  obtain ⟨ρs, hs2, _, hsfr⟩ := Proof.CarryChain.inst_exec_agree_frame (ρ₂ := ρi) hagreeS hs1
  refine ⟨ρs, ?_, fun u => ?_⟩
  · simp [execXmmSeq, bind, hi2, hs2]
  · rw [(hsfr u (by simp [hsDefs])).2]
    rcases hidef u with he | ⟨hia, hib⟩
    · exact he
    · rw [hia, hib]; exact hρ1 u

private theorem commute_sink_regOnly_adx {i : Inst VReg} (hro : isRegOnlyHoist i = true) :
    ∀ {sink : List (Inst VReg)} {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
      (∀ s ∈ sink, isPureStore s = true) →
      regsDisjoint i.defs (sink.flatMap Inst.uses) = true →
      execXmmSeq ρ xm mem ctx (sink ++ [i]) = some (ρ', xm', mem') →
      ∃ ρ'', execXmmSeq ρ xm mem ctx (i :: sink) = some (ρ'', xm', mem') ∧ EnvRel ρ' ρ''
  | [], _, ρ', _, _, _, _, _, _, _, h => ⟨ρ', h, .refl _⟩
  | s :: rest, ρ, ρ', xm, xm', mem, mem', ctx, hst, hdisj, h => by
      simp only [List.cons_append, execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, hs1, hrest⟩ := h
      have hD := regsDisjoint_spec hdisj
      have hdisjS : regsDisjoint i.defs s.uses = true := by
        simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
        intro d hd
        cases hc : s.uses.contains d with
        | false => rfl
        | true => exact absurd (by simp [List.contains_iff_mem.1 hc]) (hD d hd)
      have hdisjR : regsDisjoint i.defs (rest.flatMap Inst.uses) = true := by
        simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
        intro d hd
        cases hc : (rest.flatMap Inst.uses).contains d with
        | false => rfl
        | true => exact absurd (by simp [List.contains_iff_mem.1 hc]) (hD d hd)
      obtain ⟨ρ2, hrec, heq2⟩ := commute_sink_regOnly_adx hro (fun x hx => hst x (.tail _ hx)) hdisjR hrest
      have hsplit : (i :: rest : List (Inst VReg)) = [i] ++ rest := rfl
      rw [hsplit] at hrec
      obtain ⟨ρm, xmm, mm, hi, hrest2⟩ := execXmmSeq_append_inv hrec
      have hsi : execXmmSeq ρ xm mem ctx [s, i] = some (ρm, xmm, mm) := by
        simp only [execXmmSeq, bind, hs1, Option.bind_some]; exact hi
      obtain ⟨ρm', his, heqm⟩ := commute_store_regOnly_adx (hst s (.head _)) hro hdisjS hsi
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at his
      obtain ⟨⟨ρi, xmi, mi⟩, hi', ⟨ρs, xms, ms⟩, hs', rfl, rfl, rfl⟩ := his
      obtain ⟨ρ'', hrest3, heq3⟩ := execXmmSeq_congr heqm hrest2
      exact ⟨ρ'', by simp [execXmmSeq, bind, hi', hs', hrest3], heq2.trans heq3⟩

private theorem ne_call_of_simple {i : Inst VReg} (h : isSimpleInst i = true) :
    ∀ (g : FunId) (vs rs : List VReg), i ≠ Inst.call g vs rs := by
  intro g vs rs he; subst he; simp [isSimpleInst] at h

private theorem ne_call_of_store {i : Inst VReg} (h : isPureStore i = true) :
    ∀ (g : FunId) (vs rs : List VReg), i ≠ Inst.call g vs rs := by
  intro g vs rs he; subst he; simp [isPureStore] at h

private theorem ne_extern_of_simple {i : Inst VReg} (h : isSimpleInst i = true) :
    ∀ id vs rs, i ≠ Inst.externCall id vs rs := by
  intro id vs rs he; subst he; simp [isSimpleInst] at h

private theorem ne_extern_of_store {i : Inst VReg} (h : isPureStore i = true) :
    ∀ id vs rs, i ≠ Inst.externCall id vs rs := by
  intro id vs rs he; subst he; simp [isPureStore] at h

private theorem scanAdxZeroPrefix_spec {z : VReg} :
    ∀ {limit : Nat} {preRev rest : List (Inst VReg)}
      {pre : List (Inst VReg)} {p1 : List (X86.Op × List VReg × List (XArg VReg))} {after : List (Inst VReg)},
      (∀ i ∈ preRev, (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ id vs rs, i ≠ .externCall id vs rs)) →
      (∀ i ∈ preRev, z ∉ i.defs) →
      scanAdxZeroPrefix z limit preRev rest = some (pre, p1, after) →
      preRev.reverse ++ rest = pre ++ (.chain p1 :: after) ∧
      (∀ i ∈ pre, (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ id vs rs, i ≠ .externCall id vs rs)) ∧
      z ∉ pre.flatMap Inst.defs
  | 0, _, _, _, _, _, _, _, h => by simp [scanAdxZeroPrefix] at h
  | _ + 1, _, [], _, _, _, _, _, h => by simp [scanAdxZeroPrefix] at h
  | limit + 1, preRev, i :: rest, pre, p1, after, hnc, hnz, h => by
      cases i with
      | chain p =>
          simp only [scanAdxZeroPrefix, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, fun x hx => hnc x (List.mem_reverse.1 hx), fun hm => by
            obtain ⟨x, hx, hd⟩ := List.mem_flatMap.1 hm
            exact hnz x (List.mem_reverse.1 hx) hd⟩
      | op _ _ _ | move _ _ | zero _ | fused _ _ _ _ _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ =>
          simp only [scanAdxZeroPrefix] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            obtain ⟨⟨hsimp, _⟩, hnotz⟩ := hcond
            have hncI : (∀ g vs rs, _ ≠ Inst.call g vs rs) ∧ (∀ id vs rs, _ ≠ Inst.externCall id vs rs) :=
              ⟨ne_call_of_simple hsimp, ne_extern_of_simple hsimp⟩
            have hnzI : z ∉ Inst.defs _ := fun hm =>
              Bool.false_ne_true (hnotz.symm.trans (List.contains_iff_mem.2 hm))
            have ih := scanAdxZeroPrefix_spec
              (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hncI; exact hnc x hx')
              (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hnzI; exact hnz x hx') h
            simpa [List.reverse_cons, List.append_assoc] using ih
          · cases h

private theorem scanAdxWindow_spec {zr : Option VReg}
    {p1 : List (X86.Op × List VReg × List (XArg VReg))} {c1Uses c1Defs : List VReg} :
    ∀ {limit : Nat} {inSink : Bool} {midRev hoistRev sinkRev rest : List (Inst VReg)} {m : AdxMatch},
      (∀ i ∈ midRev, (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ id vs rs, i ≠ .externCall id vs rs)) →
      (∀ i ∈ hoistRev, canHoistBefore c1Uses c1Defs i = true) →
      (∀ s ∈ sinkRev, isPureStore s = true) →
      (inSink = false → sinkRev = []) →
      scanAdxWindow zr p1 c1Uses c1Defs limit inSink midRev hoistRev sinkRev rest = some m →
      (∃ sfx,
        midRev.reverse ++ sfx = m.mid ∧
        rest = sfx ++ (.chain m.parts2 :: m.after) ∧
        (∀ {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
          execXmmSeq ρ xm mem ctx (hoistRev.reverse ++ sinkRev.reverse ++ (sfx ++ [.chain m.parts2])) =
            some (ρ', xm', mem') →
          ∃ σ', execXmmSeq ρ xm mem ctx (m.hoist ++ m.sink ++ [.chain m.parts2]) =
            some (σ', xm', mem') ∧ EnvRel ρ' σ')) ∧
      (∀ i ∈ m.mid, (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ id vs rs, i ≠ .externCall id vs rs)) ∧
      tryDualAdx zr p1 m.parts2 = some m.fused ∧
      (∀ i ∈ m.hoist, canHoistBefore c1Uses c1Defs i = true) ∧
      (∀ s ∈ m.sink, isPureStore s = true) ∧
      regsDisjoint (m.sink.flatMap Inst.uses) (m.parts2.flatMap (·.2.1)) = true ∧
      (∀ z, zr = some z → z ∉ m.hoist.flatMap Inst.defs)
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [scanAdxWindow] at h
  | _ + 1, _, _, _, _, [], _, _, _, _, _, h => by simp [scanAdxWindow] at h
  | limit + 1, inSink, midRev, hoistRev, sinkRev, i :: rest, m, hM, hH, hS, hSinkNil, h => by
      cases i with
      | chain p2 =>
          simp only [scanAdxWindow] at h
          cases htry : tryDualAdx zr p1 p2 with
          | none => simp [htry] at h
          | some fused =>
              simp only [htry] at h
              cases zr with
              | none =>
                  simp only [Bool.true_and] at h
                  split at h
                  · rename_i hsd
                    simp only [Option.some.injEq] at h
                    subst h
                    exact ⟨⟨[], by simp, rfl, fun hx => ⟨_, hx, .refl _⟩⟩,
                      fun x hx => hM x (List.mem_reverse.1 hx),
                      htry,
                      fun x hx => hH x (List.mem_reverse.1 hx),
                      fun x hx => hS x (List.mem_reverse.1 hx),
                      hsd, fun _ hz => by cases hz⟩
                  · cases h
              | some z0 =>
                  dsimp only at h
                  split at h
                  · rename_i hcond
                    simp only [Option.some.injEq] at h
                    subst h
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    refine ⟨⟨[], by simp, rfl, fun hx => ⟨_, hx, .refl _⟩⟩,
                      fun x hx => hM x (List.mem_reverse.1 hx),
                      htry,
                      fun x hx => hH x (List.mem_reverse.1 hx),
                      fun x hx => hS x (List.mem_reverse.1 hx),
                      hcond.2, ?_⟩
                    intro z hz; cases hz; intro hm
                    exact Bool.false_ne_true (hcond.1.symm.trans (List.contains_iff_mem.2 hm))
                  · cases h
      | op _ _ _ | move _ _ | zero _ | fused _ _ _ _ _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ =>
          simp only [scanAdxWindow] at h
          split at h
          · rename_i hcan
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan
            have hsNil : sinkRev = [] := hSinkNil hcan.1
            have hsimpI := (by simp [canHoistBefore] at hcan; exact hcan.2.1.1.1 : isSimpleInst _ = true)
            have hncI : (∀ g vs rs, _ ≠ Inst.call g vs rs) ∧ (∀ id vs rs, _ ≠ Inst.externCall id vs rs) :=
              ⟨ne_call_of_simple hsimpI, ne_extern_of_simple hsimpI⟩
            obtain ⟨⟨sfx, hmid, hrest, hex⟩, hM', htry, hH', hS', hSD, hZ⟩ := scanAdxWindow_spec
              (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hncI; exact hM x hx')
              (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hcan.2; exact hH x hx')
              hS (fun _ => hsNil) h
            refine ⟨⟨_ :: sfx, by simpa [List.reverse_cons, List.append_assoc] using hmid,
              by simpa [List.cons_append] using hrest, ?_⟩, hM', htry, hH', hS', hSD, hZ⟩
            intro ρ ρ' xm xm' mem mem' ctx hx
            rw [hsNil, List.reverse_nil, List.append_nil] at hx
            exact hex (by simpa [hsNil, List.reverse_cons, List.append_assoc] using hx)
          · split at h
            · rename_i hroCond
              simp only [Bool.and_eq_true] at hroCond
              obtain ⟨⟨⟨_, hro⟩, hcan⟩, hdisjRev⟩ := hroCond
              have hsimpI := (by simp [canHoistBefore] at hcan; exact hcan.1.1.1 : isSimpleInst _ = true)
              have hncI : (∀ g vs rs, _ ≠ Inst.call g vs rs) ∧ (∀ id vs rs, _ ≠ Inst.externCall id vs rs) :=
                ⟨ne_call_of_simple hsimpI, ne_extern_of_simple hsimpI⟩
              have hdisjOf : ∀ {cur : Inst VReg},
                  regsDisjoint cur.defs (sinkRev.flatMap Inst.uses) = true →
                  regsDisjoint cur.defs (sinkRev.reverse.flatMap Inst.uses) = true := by
                intro cur hcur
                have h0 := regsDisjoint_spec hcur
                simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
                intro d hd
                cases hc : (sinkRev.reverse.flatMap Inst.uses).contains d with
                | false => rfl
                | true =>
                  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 (List.contains_iff_mem.1 hc)
                  exact absurd (List.mem_flatMap.2 ⟨s, List.mem_reverse.1 hs, hu⟩) (h0 d hd)
              have hdisj := hdisjOf hdisjRev
              have hroStep : ∀ {cur : Inst VReg} {sfx : List (Inst VReg)},
                  isRegOnlyHoist cur = true →
                  regsDisjoint cur.defs (sinkRev.reverse.flatMap Inst.uses) = true →
                  (∀ {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
                    execXmmSeq ρ xm mem ctx ((cur :: hoistRev).reverse ++ sinkRev.reverse ++ (sfx ++ [.chain m.parts2])) =
                      some (ρ', xm', mem') →
                    ∃ σ', execXmmSeq ρ xm mem ctx (m.hoist ++ m.sink ++ [.chain m.parts2]) =
                      some (σ', xm', mem') ∧ EnvRel ρ' σ') →
                  ∀ {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
                    execXmmSeq ρ xm mem ctx (hoistRev.reverse ++ sinkRev.reverse ++ ((cur :: sfx) ++ [.chain m.parts2])) =
                      some (ρ', xm', mem') →
                    ∃ σ', execXmmSeq ρ xm mem ctx (m.hoist ++ m.sink ++ [.chain m.parts2]) =
                      some (σ', xm', mem') ∧ EnvRel ρ' σ' := by
                intro cur sfx hroC hdisjC hexC ρ ρ' xm xm' mem mem' ctx hx
                have hsplit1 : hoistRev.reverse ++ sinkRev.reverse ++ ((cur :: sfx) ++ [.chain m.parts2]) =
                    hoistRev.reverse ++ ((sinkRev.reverse ++ [cur]) ++ (sfx ++ [.chain m.parts2])) := by
                  simp [List.append_assoc]
                rw [hsplit1] at hx
                obtain ⟨ρ1, xm1, m1, hHoist, hRest1⟩ := execXmmSeq_append_inv hx
                obtain ⟨ρ2, xm2, m2, hSI, hTail⟩ := execXmmSeq_append_inv hRest1
                obtain ⟨ρ2', hIS, hrel1⟩ :=
                  commute_sink_regOnly_adx hroC (fun s hs => hS s (List.mem_reverse.1 hs)) hdisjC hSI
                obtain ⟨ρ3, hTail', heq2⟩ := execXmmSeq_congr hrel1 hTail
                have hnew : execXmmSeq ρ xm mem ctx
                    ((cur :: hoistRev).reverse ++ sinkRev.reverse ++ (sfx ++ [.chain m.parts2])) =
                    some (ρ3, xm', mem') := by
                  have hsp : (cur :: hoistRev).reverse ++ sinkRev.reverse ++ (sfx ++ [.chain m.parts2]) =
                      hoistRev.reverse ++ ((cur :: sinkRev.reverse) ++ (sfx ++ [.chain m.parts2])) := by
                    simp [List.reverse_cons, List.append_assoc]
                  rw [hsp, execXmmSeq_append hHoist, execXmmSeq_append hIS]
                  exact hTail'
                obtain ⟨σ', hfin, heq3⟩ := hexC hnew
                exact ⟨σ', hfin, heq2.trans heq3⟩
              obtain ⟨⟨sfx, hmid, hrest, hex⟩, hM', htry, hH', hS', hSD, hZ⟩ := scanAdxWindow_spec
                (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hncI; exact hM x hx')
                (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hcan; exact hH x hx')
                hS (fun hc => by cases hc) h
              exact ⟨⟨_ :: sfx, by simpa [List.reverse_cons, List.append_assoc] using hmid,
                by simpa [List.cons_append] using hrest, hroStep hro hdisj hex⟩,
                hM', htry, hH', hS', hSD, hZ⟩
            · split at h
              · rename_i hst
                have hncI : (∀ g vs rs, _ ≠ Inst.call g vs rs) ∧ (∀ id vs rs, _ ≠ Inst.externCall id vs rs) :=
                  ⟨ne_call_of_store hst, ne_extern_of_store hst⟩
                obtain ⟨⟨sfx, hmid, hrest, hex⟩, hM', htry, hH', hS', hSD, hZ⟩ := scanAdxWindow_spec
                  (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hncI; exact hM x hx')
                  hH
                  (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx'; exact hst; exact hS x hx')
                  (fun hc => by cases hc) h
                exact ⟨⟨_ :: sfx, by simpa [List.reverse_cons, List.append_assoc] using hmid,
                  by simpa [List.cons_append] using hrest,
                  fun hx => hex (by simpa [List.reverse_cons, List.append_assoc] using hx)⟩,
                  hM', htry, hH', hS', hSD, hZ⟩
              · cases h

private theorem execXmmSeq_window_adx {zr : Option VReg}
    {p1 p2 fused : List (X86.Op × List VReg × List (XArg VReg))}
    {hoist sink : List (Inst VReg)}
    {ρ ρ' : Env} {xm xm' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (htry : tryDualAdx zr p1 p2 = some fused)
    (hH : ∀ i ∈ hoist, canHoistBefore (Inst.uses (.chain p1)) (Inst.defs (.chain p1)) i = true)
    (hS : ∀ s ∈ sink, isPureStore s = true)
    (hSD : regsDisjoint (sink.flatMap Inst.uses) (p2.flatMap (·.2.1)) = true)
    (hZ : ∀ z, zr = some z → ρ[z]? = some 0 ∧ z ∉ hoist.flatMap Inst.defs)
    (hex : execXmmSeq ρ xm mem ctx (.chain p1 :: hoist ++ sink ++ [.chain p2]) =
      some (ρ', xm', mem')) :
    ∃ σ', execXmmSeq ρ xm mem ctx (hoist ++ (.chain fused :: sink)) = some (σ', xm', mem') ∧
      EnvRel ρ' σ' := by
  obtain ⟨hok1, hok2⟩ := tryDualAdx_chainSpliceOk htry
  have hsplit1 : (.chain p1 :: hoist ++ sink ++ [.chain p2] : List (Inst VReg)) =
      (.chain p1 :: hoist) ++ (sink ++ [.chain p2]) := by simp [List.append_assoc]
  rw [hsplit1] at hex
  obtain ⟨ρ1, xm1, m1, h1H, hS2⟩ := execXmmSeq_append_inv hex
  obtain ⟨ρ1', hH1, heq1⟩ := commute_chain_hoist hok1 hH h1H
  obtain ⟨ρH, xmH, mH, hHoist, hC1⟩ := execXmmSeq_append_inv hH1
  obtain ⟨ρ2, hS2', heq2⟩ := execXmmSeq_congr heq1 hS2
  obtain ⟨ρ2', h2S, heq3⟩ := commute_sink_chain hok2 hS hSD hS2'
  have h2split : (.chain p2 :: sink : List (Inst VReg)) = [.chain p2] ++ sink := rfl
  rw [h2split] at h2S
  obtain ⟨ρC2, xmC2, mC2, hC2, hSink⟩ := execXmmSeq_append_inv h2S
  simp only [execXmmSeq, execXmm_chain, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at hC1 hC2
  obtain ⟨⟨ρa, xma, ma⟩, ⟨⟨ρa', ma'⟩, hc1e, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hC1
  obtain ⟨⟨ρb, xmb, mb⟩, ⟨⟨ρb', mb'⟩, hc2e, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hC2
  have hZH : ∀ z, zr = some z → ρH[z]? = some 0 := by
    intro z hz
    obtain ⟨h0, hnot⟩ := hZ z hz
    exact (execXmmSeq_preserves_not_def hnot hHoist).trans h0
  obtain ⟨hm2, ρF, hF, hrelF⟩ := tryDualAdx_exec hZH htry hc1e hc2e
  subst hm2
  obtain ⟨σ', hSink', heqS⟩ := execXmmSeq_congr hrelF hSink
  refine ⟨σ', ?_, (heq2.trans heq3).trans heqS⟩
  rw [execXmmSeq_append hHoist]
  simp only [execXmmSeq, execXmm_chain, bind, hF, Option.map_some, Option.bind_some]
  exact hSink'

private def ChunkValid (src tgt : List (Inst VReg)) : Prop :=
  (∃ i, src = [i] ∧ tgt = [i]) ∨
  (0 < src.length ∧
   (∀ i ∈ src, ∀ g vs rs, i ≠ .call g vs rs) ∧
   (∀ i ∈ tgt, ∀ g vs rs, i ≠ .call g vs rs) ∧
   (∀ {ext : ExternSpec.ExternEnv} ρ xm mem ctx ρ' xm' mem',
     execXmmSeq ρ xm mem ctx src ext = some (ρ', xm', mem') →
     ∃ σ', execXmmSeq ρ xm mem ctx tgt ext = some (σ', xm', mem') ∧ EnvRel ρ' σ'))

/-- Decompose a block body into `(src, tgt)` chunk pairs matching `optAdxBody`,
using fuel on length and `optAdxStep`. -/
private def adxChunksGo : Nat → List (Inst VReg) → List (List (Inst VReg) × List (Inst VReg))
  | 0, _ => []
  | n + 1, xs =>
      match optAdxStep xs with
      | none => []
      | some (src, tgt, rest) => (src, tgt) :: adxChunksGo n rest

private def adxChunks (xs : List (Inst VReg)) : List (List (Inst VReg) × List (Inst VReg)) :=
  adxChunksGo xs.length xs

private theorem optAdxStep_spec (xs : List (Inst VReg)) :
    (xs = [] ∧ optAdxStep xs = none) ∨
    (∃ src tgt rest, optAdxStep xs = some (src, tgt, rest) ∧
      xs = src ++ rest ∧ rest.length < xs.length ∧ ChunkValid src tgt) := by
  have hncH : ∀ {c1u c1d : List VReg} {i : Inst VReg},
      canHoistBefore c1u c1d i = true → (∀ g vs rs, i ≠ .call g vs rs) ∧ (∀ id vs rs, i ≠ .externCall id vs rs) := by
    intro _ _ i h; exact ⟨fun g vs rs e => by subst e; simp [canHoistBefore, isSimpleInst] at h,
      fun id vs rs e => by subst e; simp [canHoistBefore, isSimpleInst] at h⟩
  have hncS : ∀ {s : Inst VReg}, isPureStore s = true →
      (∀ g vs rs, s ≠ .call g vs rs) ∧ (∀ id vs rs, s ≠ .externCall id vs rs) := by
    intro s h; exact ⟨fun g vs rs e => by subst e; simp [isPureStore] at h,
      fun id vs rs e => by subst e; simp [isPureStore] at h⟩
  cases xs with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons i1 rest1 =>
      right
      cases i1 with
      | zero z =>
          cases hp : scanAdxZeroPrefix z scanWindowLimit [] rest1 with
          | none =>
              exact ⟨[.zero z], [.zero z], rest1,
                by simp [optAdxStep, hp], rfl, by simp, .inl ⟨.zero z, rfl, rfl⟩⟩
          | some triple =>
              obtain ⟨pre, p1, rest2⟩ := triple
              obtain ⟨hpreEq, hncPre, hnzPre⟩ := scanAdxZeroPrefix_spec (by simp) (by simp) hp
              simp only [List.reverse_nil, List.nil_append] at hpreEq
              cases hw : scanAdxWindow (some z) p1 (Inst.chain p1).uses (Inst.chain p1).defs
                  scanWindowLimit false [] [] [] rest2 with
              | none =>
                  exact ⟨[.zero z], [.zero z], rest1,
                    by simp [optAdxStep, hp, hw], rfl, by simp, .inl ⟨.zero z, rfl, rfl⟩⟩
              | some m =>
                  obtain ⟨⟨sfx, hmidEq, hrestEq, hmidExec⟩, hncM, htry, hH, hS, hSD, hZ⟩ :=
                    scanAdxWindow_spec (fun _ h => by simp at h) (fun _ h => by simp at h)
                      (fun _ h => by simp at h) (fun _ => rfl) hw
                  simp only [List.reverse_nil, List.nil_append] at hmidEq hmidExec
                  subst hmidEq
                  refine ⟨.zero z :: pre ++ (.chain p1 :: m.mid ++ [.chain m.parts2]),
                    .zero z :: pre ++ (m.hoist ++ (.chain m.fused :: m.sink)), m.after,
                    by simp [optAdxStep, hp, hw],
                    by rw [hpreEq, hrestEq]; simp [List.append_assoc],
                    by rw [hpreEq, hrestEq]; simp; omega, .inr ⟨by simp, ?_, ?_, ?_⟩⟩
                  · intro i hi g vs rs
                    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
                    rcases hi with (rfl | h0) | ((rfl | h1) | rfl)
                    · intro he; cases he
                    · exact (hncPre i h0).1 g vs rs
                    · intro he; cases he
                    · exact (hncM i h1).1 g vs rs
                    · intro he; cases he
                  · intro i hi g vs rs
                    simp only [List.mem_cons, List.mem_append] at hi
                    rcases hi with (rfl | h0) | (h1 | (rfl | h2))
                    · intro he; cases he
                    · exact (hncPre i h0).1 g vs rs
                    · exact (hncH (hH i h1)).1 g vs rs
                    · intro he; cases he
                    · exact (hncS (hS i h2)).1 g vs rs
                  · intro ext ρ xm mem ctx ρ' xm' mem' hex
                    have hneSrc : ∀ i ∈ (.zero z :: pre ++ (.chain p1 :: m.mid ++ [.chain m.parts2]) : List (Inst VReg)),
                        ∀ id vs rs, i ≠ .externCall id vs rs := by
                      intro i hi id vs rs
                      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
                      rcases hi with (rfl | h0) | ((rfl | h1) | rfl)
                      · intro he; cases he
                      · exact (hncPre i h0).2 id vs rs
                      · intro he; cases he
                      · exact (hncM i h1).2 id vs rs
                      · intro he; cases he
                    have hneTgt : ∀ i ∈ (.zero z :: pre ++ (m.hoist ++ (.chain m.fused :: m.sink)) : List (Inst VReg)),
                        ∀ id vs rs, i ≠ .externCall id vs rs := by
                      intro i hi id vs rs
                      simp only [List.mem_cons, List.mem_append] at hi
                      rcases hi with (rfl | h0) | (h1 | (rfl | h2))
                      · intro he; cases he
                      · exact (hncPre i h0).2 id vs rs
                      · exact (hncH (hH i h1)).2 id vs rs
                      · intro he; cases he
                      · exact (hncS (hS i h2)).2 id vs rs
                    rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hneSrc] at hex
                    have hsrc0 : (.zero z :: pre ++ (.chain p1 :: m.mid ++ [.chain m.parts2]) :
                        List (Inst VReg)) =
                        ([.zero z] ++ pre) ++ (.chain p1 :: (m.mid ++ [.chain m.parts2])) := by
                      simp
                    have htgt0 : (.zero z :: pre ++ (m.hoist ++ (.chain m.fused :: m.sink)) :
                        List (Inst VReg)) =
                        ([.zero z] ++ pre) ++ (m.hoist ++ (.chain m.fused :: m.sink)) := by
                      simp
                    rw [hsrc0] at hex
                    obtain ⟨ρP, xmP, mP, hPre0, hWin0⟩ := execXmmSeq_append_inv hex
                    have hPre : execXmmSeq (ρ.insert z 0) xm mem ctx pre = some (ρP, xmP, mP) := by
                      simpa [execXmmSeq, execXmm_zero, bind] using hPre0
                    have hρPz : ρP[z]? = some 0 :=
                      (execXmmSeq_preserves_not_def hnzPre hPre).trans (by simp)
                    have hZ' : ∀ z', some z = some z' →
                        ρP[z']? = some 0 ∧ z' ∉ m.hoist.flatMap Inst.defs := by
                      intro z' hz'; cases hz'; exact ⟨hρPz, hZ z rfl⟩
                    simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hWin0
                    obtain ⟨⟨ρ1, xm1, m1⟩, hc1, hrest0⟩ := hWin0
                    obtain ⟨ρR, hrest1, hrelR⟩ := hmidExec hrest0
                    have hWin1 : execXmmSeq ρP xmP mP ctx
                        (.chain p1 :: m.hoist ++ m.sink ++ [.chain m.parts2]) =
                        some (ρR, xm', mem') := by
                      have hsp : (.chain p1 :: m.hoist ++ m.sink ++ [.chain m.parts2] : List (Inst VReg)) =
                          .chain p1 :: (m.hoist ++ m.sink ++ [.chain m.parts2]) := by
                        simp [List.cons_append]
                      rw [hsp]; simp only [execXmmSeq, bind, hc1, Option.bind_some]; exact hrest1
                    obtain ⟨σ', hwin, hrel⟩ := execXmmSeq_window_adx htry hH hS hSD hZ' hWin1
                    rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hneTgt, htgt0]
                    refine ⟨σ', ?_, hrelR.trans hrel⟩
                    rw [execXmmSeq_append hPre0]
                    exact hwin
      | chain p1 =>
          cases hw : scanAdxWindow none p1 (Inst.chain p1).uses (Inst.chain p1).defs
              scanWindowLimit false [] [] [] rest1 with
          | none =>
              exact ⟨[.chain p1], [.chain p1], rest1,
                by simp [optAdxStep, hw], rfl, by simp, .inl ⟨.chain p1, rfl, rfl⟩⟩
          | some m =>
              obtain ⟨⟨sfx, hmidEq, hrestEq, hmidExec⟩, hncM, htry, hH, hS, hSD, _⟩ :=
                scanAdxWindow_spec (fun _ h => by simp at h) (fun _ h => by simp at h)
                  (fun _ h => by simp at h) (fun _ => rfl) hw
              simp only [List.reverse_nil, List.nil_append] at hmidEq hmidExec
              subst hmidEq
              refine ⟨.chain p1 :: m.mid ++ [.chain m.parts2],
                m.hoist ++ (.chain m.fused :: m.sink), m.after,
                by simp [optAdxStep, hw],
                by rw [hrestEq]; simp [List.append_assoc],
                by rw [hrestEq]; simp; omega, .inr ⟨by simp, ?_, ?_, ?_⟩⟩
              · intro i hi g vs rs
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with (rfl | h1) | rfl
                · intro he; cases he
                · exact (hncM i h1).1 g vs rs
                · intro he; cases he
              · intro i hi g vs rs
                simp only [List.mem_append, List.mem_cons] at hi
                rcases hi with h1 | rfl | h2
                · exact (hncH (hH i h1)).1 g vs rs
                · intro he; cases he
                · exact (hncS (hS i h2)).1 g vs rs
              · intro ext ρ xm mem ctx ρ' xm' mem' hex
                have hneSrc : ∀ i ∈ (.chain p1 :: m.mid ++ [.chain m.parts2] : List (Inst VReg)),
                    ∀ id vs rs, i ≠ .externCall id vs rs := by
                  intro i hi id vs rs
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with (rfl | h1) | rfl
                  · intro he; cases he
                  · exact (hncM i h1).2 id vs rs
                  · intro he; cases he
                have hneTgt : ∀ i ∈ (m.hoist ++ (.chain m.fused :: m.sink) : List (Inst VReg)),
                    ∀ id vs rs, i ≠ .externCall id vs rs := by
                  intro i hi id vs rs
                  simp only [List.mem_append, List.mem_cons] at hi
                  rcases hi with h1 | rfl | h2
                  · exact (hncH (hH i h1)).2 id vs rs
                  · intro he; cases he
                  · exact (hncS (hS i h2)).2 id vs rs
                rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hneSrc] at hex
                have hsrc : (.chain p1 :: m.mid ++ [.chain m.parts2] : List (Inst VReg)) =
                    .chain p1 :: (m.mid ++ [.chain m.parts2]) := by simp [List.cons_append]
                rw [hsrc] at hex
                simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hex
                obtain ⟨⟨ρ1, xm1, m1⟩, hc1, hrest0⟩ := hex
                obtain ⟨ρR, hrest1, hrelR⟩ := hmidExec hrest0
                have hWin1 : execXmmSeq ρ xm mem ctx
                    (.chain p1 :: m.hoist ++ m.sink ++ [.chain m.parts2]) =
                    some (ρR, xm', mem') := by
                  have hsp : (.chain p1 :: m.hoist ++ m.sink ++ [.chain m.parts2] : List (Inst VReg)) =
                      .chain p1 :: (m.hoist ++ m.sink ++ [.chain m.parts2]) := by
                    simp [List.cons_append]
                  rw [hsp]; simp only [execXmmSeq, bind, hc1, Option.bind_some]; exact hrest1
                obtain ⟨σ', hwin, hrel⟩ := execXmmSeq_window_adx htry hH hS hSD (fun _ h => by cases h) hWin1
                rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hneTgt]
                exact ⟨σ', hwin, hrelR.trans hrel⟩
      | move _ _ | op _ _ _ | fused _ _ _ _ _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ =>
          exact ⟨[_], [_], rest1, rfl, rfl, by simp, .inl ⟨_, rfl, rfl⟩⟩

private theorem adxChunksGo_spec : ∀ (n : Nat) (xs : List (Inst VReg)),
    xs.length ≤ n →
    ((adxChunksGo n xs).map Prod.fst).flatten = xs ∧
    ((adxChunksGo n xs).map Prod.snd).flatten = optAdxBodyGo n xs ∧
    (∀ p ∈ adxChunksGo n xs, ChunkValid p.1 p.2)
  | 0, xs, hle => by
      cases xs with
      | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
      | cons _ _ => simp at hle
  | n + 1, xs, hle => by
      rcases optAdxStep_spec xs with ⟨rfl, hnone⟩ | ⟨src, tgt, rest, hsome, hsrc, hlt, hval⟩
      · exact ⟨by simp [adxChunksGo, hnone], by simp [adxChunksGo, optAdxBodyGo, hnone],
          fun _ h => by simp [adxChunksGo, hnone] at h⟩
      · have ⟨h1, h2, h3⟩ := adxChunksGo_spec n rest (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [adxChunksGo, hsome]; simp [h1, hsrc]
        · rw [adxChunksGo, optAdxBodyGo, hsome]; simp [h2]
        · intro p hp; simp only [adxChunksGo, hsome, List.mem_cons] at hp
          rcases hp with rfl | hp'; exact hval; exact h3 p hp'

private theorem adxChunks_fst (xs : List (Inst VReg)) : ((adxChunks xs).map Prod.fst).flatten = xs :=
  (adxChunksGo_spec xs.length xs (Nat.le_refl _)).1

private theorem adxChunks_snd (xs : List (Inst VReg)) : ((adxChunks xs).map Prod.snd).flatten = optAdxBody xs :=
  (adxChunksGo_spec xs.length xs (Nat.le_refl _)).2.1

private theorem adxChunks_valid (xs : List (Inst VReg)) : ∀ p ∈ adxChunks xs, ChunkValid p.1 p.2 :=
  (adxChunksGo_spec xs.length xs (Nat.le_refl _)).2.2

private def funcChunks (f : Func VReg) (blk : Block VReg) : List (List (Inst VReg) × List (Inst VReg)) :=
  if hasChainCandidate f then adxChunks blk.body.toList
  else blk.body.toList.map fun i => ([i], [i])

private theorem funcChunks_fst (f : Func VReg) (blk : Block VReg) :
    ((funcChunks f blk).map Prod.fst).flatten = blk.body.toList := by
  unfold funcChunks; split
  · exact adxChunks_fst blk.body.toList
  · induction blk.body.toList with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]

private theorem funcChunks_snd {f : Func VReg} {l : Label} {blk : Block VReg}
    (hb : f.blocks[l]? = some blk) :
    ∃ blk', (optAdxFunc f).blocks[l]? = some blk' ∧
      blk'.params = blk.params ∧ blk'.term = blk.term ∧
      blk'.body.toList = ((funcChunks f blk).map Prod.snd).flatten := by
  unfold optAdxFunc funcChunks
  cases hc : hasChainCandidate f with
  | false =>
      simp only [Bool.not_false, ↓reduceIte, hb]
      refine ⟨blk, rfl, rfl, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      induction blk.body.toList with
      | nil => rfl
      | cons i is ih => rw [List.map_cons, List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.getElem?_map, hb, Option.map_some]
      exact ⟨_, rfl, rfl, rfl, (adxChunks_snd blk.body.toList).symm⟩

private theorem funcChunks_valid (f : Func VReg) (blk : Block VReg) :
    ∀ p ∈ funcChunks f blk, ChunkValid p.1 p.2 := by
  unfold funcChunks; split
  · exact adxChunks_valid blk.body.toList
  · intro p hp; simp only [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp; exact .inl ⟨i, rfl, rfl⟩

private theorem optAdxProgram_externs (q : VProgram) : (optAdxProgram q).externs = q.externs := rfl

private theorem step_noncall_eq {q : VProgram} {f : Func VReg} {blk : Block VReg}
    {mem : Memory} {ctx : Word} {xmms : X86.Xmms} {fr : Frame} {rest : List Frame}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size)
    (hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match (blk.body[fr.pos]'hlt).execXmm fr.env xmms mem ctx (ExternSpec.defaultEnv q.externs) with
      | some (env, xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env } :: rest } false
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
      fr₀.fn = fr.fn → fr₀.label = fr.label → xb.body.toList = A ++ is ++ B →
      (∀ i ∈ is, ∀ g vs rs, i ≠ .call g vs rs) →
      fr₀.pos = A.length →
      execXmmSeq fr₀.env xmms₀ mem₀ ctx is (ExternSpec.defaultEnv q.externs) = some (σ', xmms', mem') →
      Sem.Star (Xv.step q) { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr₀ with pos := A.length + is.length, env := σ' } :: rest }
  | [], A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', _, _, _, _, hpos, hx => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx; obtain ⟨fn₀, l₀, p₀, e₀, d₀⟩ := fr₀
      simp only at hpos ⊢; subst hpos; exact .refl _
  | i :: is, A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', hfn, hl, hbody, hnc, hpos, hx => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨ρ₁, xmms₁, mem₁⟩, h1, hrest⟩ := hx
      have hlt : fr₀.pos < xb.body.size := by
        have := congrArg List.length hbody; simp only [Array.length_toList, List.length_append, List.length_cons] at this; omega
      have hget : xb.body[fr₀.pos]'hlt = i := by
        have h1' : xb.body.toList[fr₀.pos]? = some i := by rw [hbody, hpos]; simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'; exact Option.some.inj h1'
      have hstep : Xv.step q { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } =
          .next { mem := mem₁, ctx, xmms := xmms₁, stack := { fr₀ with pos := fr₀.pos + 1, env := ρ₁ } :: rest } false := by
        rw [step_noncall_eq (by rw [hfn]; exact hf) (by rw [hl]; exact hb) hlt (by rw [hget]; exact hnc i (.head _)), hget, h1]
      have htail := execXmmSeq_star (rest := rest) hf hb is (A ++ [i]) B
        { fr₀ with pos := fr₀.pos + 1, env := ρ₁ } xmms₁ xmms' mem₁ mem' σ' hfn hl
        (by rw [hbody]; simp) (fun j hj => hnc j (.tail _ hj)) (by simp [hpos]) hrest
      have hfrEq : ({ { fr₀ with pos := fr₀.pos + 1, env := ρ₁ } with pos := (A ++ [i]).length + is.length, env := σ' } : Frame) =
          { fr₀ with pos := A.length + (i :: is).length, env := σ' } := by simp; omega
      rw [hfrEq] at htail
      exact Sem.Star.free hstep htail

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private def CallerFrameRel (q : VProgram) (fr1 fr2 : Frame) : Prop :=
  fr2.fn = fr1.fn ∧ fr2.label = fr1.label ∧ fr2.dsts = fr1.dsts ∧ EnvRel fr1.env fr2.env ∧
  ∀ f blk, q.funcs[fr1.fn]? = some f → f.blocks[fr1.label]? = some blk →
    ∃ ci, ci ≤ (funcChunks f blk).length ∧
      fr1.pos = (((funcChunks f blk).take ci).map Prod.fst).flatten.length ∧
      fr2.pos = (((funcChunks f blk).take ci).map Prod.snd).flatten.length

private def TopFrameRel (q : VProgram) (ctx : Word) (mem1 mem2 : Memory)
    (xm1 xm2 : X86.Xmms) (fr1 fr2 : Frame) : Prop :=
  fr2.fn = fr1.fn ∧ fr2.label = fr1.label ∧ fr2.dsts = fr1.dsts ∧
  ( (EnvRel fr1.env fr2.env ∧ mem2 = mem1 ∧ xm2 = xm1 ∧
     ∀ f blk, q.funcs[fr1.fn]? = some f → f.blocks[fr1.label]? = some blk →
       ((fr1.pos ≥ blk.body.size ∧ fr2.pos ≥ ((funcChunks f blk).map Prod.snd).flatten.length) ∨
        ∃ ci, ci ≤ (funcChunks f blk).length ∧
          fr1.pos = (((funcChunks f blk).take ci).map Prod.fst).flatten.length ∧
          fr2.pos = (((funcChunks f blk).take ci).map Prod.snd).flatten.length))
  ∨ (∃ f blk ci src tgt off ρ0,
      q.funcs[fr1.fn]? = some f ∧ f.blocks[fr1.label]? = some blk ∧
      (funcChunks f blk)[ci]? = some (src, tgt) ∧
      0 < off ∧ off < src.length ∧
      fr1.pos = (((funcChunks f blk).take ci).map Prod.fst).flatten.length + off ∧
      fr2.pos = (((funcChunks f blk).take ci).map Prod.snd).flatten.length ∧
      EnvRel ρ0 fr2.env ∧
      execXmmSeq ρ0 xm2 mem2 ctx (src.take off) (ExternSpec.defaultEnv q.externs) = some (fr1.env, xm1, mem1)) )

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
      have htl : vs.mapM (fun r => ρ[r]?) = vs.mapM (fun r => σ[r]?) := ih; rw [htl]

private theorem bindParams_congr {ρ σ ρ' : Env} {ps : List VReg} {vals : List Word}
    (heq : EnvRel ρ σ) (h : Lir.bindParams ρ ps vals = some ρ') :
    ∃ σ', Lir.bindParams σ ps vals = some σ' ∧ EnvRel ρ' σ' := by
  induction ps generalizing ρ σ vals with
  | nil => cases vals <;> simp [Lir.bindParams] at h; subst h; exact ⟨σ, rfl, heq⟩
  | cons p ps ih => cases vals with | nil => simp [Lir.bindParams] at h | cons v vs => exact ih (heq.insert p v) h

private theorem execJcc_congr {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {c : X86.Condition} {taken : Bool}
    (heq : EnvRel ρ σ) (h : execJcc p pargs defs c ρ mem ctx = some (ρ', mem', taken)) :
    ∃ σ', execJcc p pargs defs c σ mem ctx = some (σ', mem', taken) ∧ EnvRel ρ' σ' := by
  simp only [execJcc, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨bs, hbs, ⟨ρ1, m1, fl⟩, hex, t, ht, rfl, rfl, rfl⟩ := h
  obtain ⟨σ1, hex2, hrel1⟩ := execBound_congr heq hex
  exact ⟨σ1, ⟨bs, hbs, (σ1, m1, fl), hex2, t, ht, rfl, rfl, rfl⟩, hrel1⟩

private theorem getFunc_optAdxProgram {q : VProgram} {fn : FunId} {f : Func VReg}
    (h : q.funcs[fn]? = some f) : (optAdxProgram q).funcs[fn]? = some (optAdxFunc f) := by
  simp [optAdxProgram, h]

private theorem enter_optAdxProgram {q : VProgram} {g : FunId} {vs : List Word} {fr : Frame}
    (h : Xv.enter q g vs = some fr) :
    Xv.enter (optAdxProgram q) g vs = some fr ∧ fr.pos = 0 := by
  simp only [Xv.enter, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨f, hf, env, hbp, rfl⟩ := h
  have hf' := getFunc_optAdxProgram hf
  have hparams : (optAdxFunc f).params = f.params := by unfold optAdxFunc; split <;> rfl
  exact ⟨by simp [Xv.enter, hf', hparams, hbp], rfl⟩

private theorem takeEdge_congr {q : VProgram} {f : Func VReg}
    {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {ρ1 ρ2 : Env} {e : Edge VReg} {s1' : Xv.State} {tick : Bool}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (heq : EnvRel ρ1 ρ2) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (h : Xv.takeEdge f { mem, ctx, xmms, stack := fr1 :: rest1 } fr1 rest1 ρ1 e = .next s1' tick) :
    ∃ s2', Xv.takeEdge (optAdxFunc f) { mem, ctx, xmms, stack := fr2 :: rest2 } fr2 rest2 ρ2 e = .next s2' tick ∧
      StateRel q s1' s2' := by
  unfold Xv.takeEdge at h ⊢
  cases hvals : readAll ρ1 e.args with
  | none => simp [hvals] at h
  | some vals =>
      have hvals' : readAll ρ2 e.args = some vals := by rw [← readAll_congr heq]; exact hvals
      simp only [hvals] at h; simp only [hvals']
      cases hblk : f.blocks[e.target]? with
      | none => simp [hblk] at h
      | some target =>
          obtain ⟨target', hblk', hp', _, _⟩ := funcChunks_snd hblk
          simp only [hblk] at h; simp only [hblk', hp']
          cases hbp : Lir.bindParams ρ1 target.params vals with
          | none => simp [hbp] at h
          | some env1 =>
              obtain ⟨env2, hbp2, heq'⟩ := bindParams_congr heq hbp
              rw [hbp] at h; simp only [Sem.Step.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              rw [hbp2]
              refine ⟨{ mem, ctx, xmms, stack := { fr2 with label := e.target, pos := 0, env := env2 } :: rest2 },
                by rw [hlab], ⟨rfl, ?_, hrest⟩⟩
              refine ⟨hfn, rfl, hdest, .inl ⟨heq', rfl, rfl, fun _ _ _ _ => .inr ⟨0, Nat.zero_le _, rfl, rfl⟩⟩⟩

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
  simpa [List.append_assoc] using congrArg List.flatten hsp

private theorem step_boundary_single {q : VProgram} {mem1 : Memory} {ctx1 : Word}
    {xm1 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk blk' : Block VReg} {ci : Nat} {i : Inst VReg}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (henv : EnvRel fr1.env fr2.env) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hb' : (optAdxFunc f).blocks[fr1.label]? = some blk')
    (hbody' : blk'.body.toList = ((funcChunks f blk).map Prod.snd).flatten)
    (hlt : fr1.pos < blk.body.size) (hciLt : ci < (funcChunks f blk).length)
    (hpos1 : fr1.pos = (((funcChunks f blk).take ci).map Prod.fst).flatten.length)
    (hpos2 : fr2.pos = (((funcChunks f blk).take ci).map Prod.snd).flatten.length)
    (hgetC : (funcChunks f blk)[ci]? = some ([i], [i]))
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optAdxProgram q)) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  have hf' := getFunc_optAdxProgram hf
  have hsp1 : blk.body.toList = (((funcChunks f blk).take ci).map Prod.fst).flatten ++ [i] ++
      (((funcChunks f blk).drop (ci + 1)).map Prod.fst).flatten := by
    have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.fst) ci [i] (by simp [hgetC])
    rw [funcChunks_fst f blk] at hsp; simpa [List.map_take, List.map_drop] using hsp
  have hsp2 : blk'.body.toList = (((funcChunks f blk).take ci).map Prod.snd).flatten ++ [i] ++
      (((funcChunks f blk).drop (ci + 1)).map Prod.snd).flatten := by
    have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.snd) ci [i] (by simp [hgetC])
    rw [← hbody'] at hsp; simpa [List.map_take, List.map_drop] using hsp
  have hi1 : blk.body[fr1.pos]'hlt = i := by
    have h1' : blk.body.toList[fr1.pos]? = some i := by
      rw [hsp1, hpos1, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'; exact Option.some.inj h1'
  have hlt2 : fr2.pos < blk'.body.size := by
    have hlen := congrArg List.length hsp2; simp only [Array.length_toList, List.length_append, List.length_cons] at hlen; omega
  have hi2 : blk'.body[fr2.pos]'hlt2 = i := by
    have h2' : blk'.body.toList[fr2.pos]? = some i := by
      rw [hsp2, hpos2, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt2] at h2'; exact Option.some.inj h2'
  have hp1Next : fr1.pos + 1 = (((funcChunks f blk).take (ci + 1)).map Prod.fst).flatten.length := by
    rw [hpos1, list_take_succ_eq hgetC]; simp
  have hp2Next : fr2.pos + 1 = (((funcChunks f blk).take (ci + 1)).map Prod.snd).flatten.length := by
    rw [hpos2, list_take_succ_eq hgetC]; simp
  by_cases hcall : ∃ g args rets, i = .call g args rets
  · obtain ⟨g, args, rets, rfl⟩ := hcall
    unfold Xv.step at hstep; simp only [hf, hb, hlt, ↓reduceDIte, hi1] at hstep
    cases hvals : readAll fr1.env args with
    | none => simp [hvals] at hstep
    | some vals =>
        simp only [hvals, bind, Option.bind_some] at hstep
        cases hent : Xv.enter q g vals with
        | none => simp [hent] at hstep
        | some callee =>
            simp only [hent, Sem.Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
            have hvals2 : readAll fr2.env args = some vals := by rw [← readAll_congr henv]; exact hvals
            obtain ⟨hent2, hcalleePos⟩ := enter_optAdxProgram hent
            have hstep2 : Xv.step (optAdxProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
                .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty,
                        stack := callee :: { fr2 with pos := fr2.pos + 1, dsts := rets } :: rest2 } true := by
              unfold Xv.step
              simp only [hfn, hlab, hf', hb', hlt2, ↓reduceDIte, hi2, hvals2, bind, Option.bind_some, hent2]
            refine ⟨_, Sem.Star.charge hstep2 (.refl _), ⟨rfl, ?_, .cons ?_ hrest⟩⟩
            · refine ⟨rfl, rfl, rfl, .inl ⟨.refl _, rfl, rfl, fun _ _ _ _ => .inr ⟨0, Nat.zero_le _, by simp [hcalleePos], by simp [hcalleePos]⟩⟩⟩
            · refine ⟨hfn, hlab, rfl, henv, fun f0 blk0 hf0 hb0 => ?_⟩
              rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
              exact ⟨ci + 1, by omega, hp1Next, hp2Next⟩
  · have hncI : ∀ g vs rs, i ≠ .call g vs rs := fun g vs rs he => hcall ⟨g, vs, rs, he⟩
    rw [step_noncall_eq hf hb hlt (by rw [hi1]; exact hncI), hi1] at hstep
    cases hex : i.execXmm fr1.env xm1 mem1 ctx1 (ExternSpec.defaultEnv q.externs) with
    | none => simp [hex] at hstep
    | some res =>
        obtain ⟨ρ1, xm1', m1'⟩ := res
        simp only [hex, Sem.Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨σ1, hex2, hrel1⟩ := execXmm_congr henv hex
        have hstep2 : Xv.step (optAdxProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
            .next { mem := m1', ctx := ctx1, xmms := xm1', stack := { fr2 with pos := fr2.pos + 1, env := σ1 } :: rest2 } false := by
          rw [step_noncall_eq (by rw [hfn]; exact hf') (by rw [hlab]; exact hb') hlt2 (by rw [hi2]; exact hncI), optAdxProgram_externs, hi2, hex2]
        refine ⟨_, Sem.Star.free hstep2 (.refl _), ⟨rfl, ?_, hrest⟩⟩
        refine ⟨hfn, hlab, hdest, .inl ⟨hrel1, rfl, rfl, fun f0 blk0 hf0 hb0 => ?_⟩⟩
        rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
        exact .inr ⟨ci + 1, by omega, hp1Next, hp2Next⟩

private theorem step_boundary_fused {q : VProgram} {mem1 : Memory} {ctx1 : Word}
    {xm1 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk blk' : Block VReg} {ci : Nat} {src tgt : List (Inst VReg)}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (henv : EnvRel fr1.env fr2.env) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hb' : (optAdxFunc f).blocks[fr1.label]? = some blk')
    (hbody' : blk'.body.toList = ((funcChunks f blk).map Prod.snd).flatten)
    (hlt : fr1.pos < blk.body.size) (hciLt : ci < (funcChunks f blk).length)
    (hpos1 : fr1.pos = (((funcChunks f blk).take ci).map Prod.fst).flatten.length)
    (hpos2 : fr2.pos = (((funcChunks f blk).take ci).map Prod.snd).flatten.length)
    (hgetC : (funcChunks f blk)[ci]? = some (src, tgt))
    (hsrcPos : 0 < src.length)
    (hncSrc : ∀ i ∈ src, ∀ g vs rs, i ≠ .call g vs rs)
    (hncTgt : ∀ i ∈ tgt, ∀ g vs rs, i ≠ .call g vs rs)
    (hsim : ∀ {ext : ExternSpec.ExternEnv} ρ xm mem ctx ρ' xm' mem',
      execXmmSeq ρ xm mem ctx src ext = some (ρ', xm', mem') →
      ∃ σ', execXmmSeq ρ xm mem ctx tgt ext = some (σ', xm', mem') ∧ EnvRel ρ' σ')
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optAdxProgram q)) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  have hf' := getFunc_optAdxProgram hf
  have hsp1 : blk.body.toList = (((funcChunks f blk).take ci).map Prod.fst).flatten ++ src ++
      (((funcChunks f blk).drop (ci + 1)).map Prod.fst).flatten := by
    have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.fst) ci src (by simp [hgetC])
    rw [funcChunks_fst f blk] at hsp; simpa [List.map_take, List.map_drop] using hsp
  have hsp2 : blk'.body.toList = (((funcChunks f blk).take ci).map Prod.snd).flatten ++ tgt ++
      (((funcChunks f blk).drop (ci + 1)).map Prod.snd).flatten := by
    have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.snd) ci tgt (by simp [hgetC])
    rw [← hbody'] at hsp; simpa [List.map_take, List.map_drop] using hsp
  have hi0 : blk.body[fr1.pos]'hlt = src[0]'hsrcPos := by
    have h1' : blk.body.toList[fr1.pos]? = some (src[0]'hsrcPos) := by
      rw [hsp1, hpos1, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_append_left hsrcPos, List.getElem?_eq_getElem hsrcPos]
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'; exact Option.some.inj h1'
  rw [step_noncall_eq hf hb hlt (by rw [hi0]; exact hncSrc _ (List.getElem_mem hsrcPos)), hi0] at hstep
  cases hex : (src[0]'hsrcPos).execXmm fr1.env xm1 mem1 ctx1 (ExternSpec.defaultEnv q.externs) with
  | none => simp [hex] at hstep
  | some res =>
      obtain ⟨ρ1, xm1', m1'⟩ := res
      simp only [hex, Sem.Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
      by_cases hlen1 : src.length = 1
      · have hsing : src = [src[0]'hsrcPos] := by
          have haux : ∀ (l : List (Inst VReg)) (h1 : l.length = 1) (hp : 0 < l.length), l = [l[0]'hp] := by
            intro l h1 hp; cases l with | nil => cases h1 | cons a tl => cases tl with | nil => rfl | cons _ _ => cases h1
          exact haux src hlen1 hsrcPos
        have hseq1 : execXmmSeq fr1.env xm1 mem1 ctx1 src (ExternSpec.defaultEnv q.externs) = some (ρ1, xm1', m1') := by
          have h0 : execXmmSeq fr1.env xm1 mem1 ctx1 [src[0]'hsrcPos] (ExternSpec.defaultEnv q.externs) = some (ρ1, xm1', m1') := by simp [execXmmSeq, hex]
          exact hsing.symm ▸ h0
        obtain ⟨σ1, hseq2, hrel1⟩ := execXmmSeq_congr henv hseq1
        obtain ⟨σ2, hseq2', hrel2⟩ := hsim _ _ _ _ _ _ _ hseq2
        have hstar := execXmmSeq_star (rest := rest2) (fr := fr2)
          (by rw [hfn]; exact hf') (by rw [hlab]; exact hb') tgt
          (((funcChunks f blk).take ci).map Prod.snd).flatten
          (((funcChunks f blk).drop (ci + 1)).map Prod.snd).flatten
          fr2 xm1 xm1' mem1 m1' σ2 rfl rfl hsp2 hncTgt hpos2 (by rw [optAdxProgram_externs]; exact hseq2')
        have hp1Next : fr1.pos + 1 = (((funcChunks f blk).take (ci + 1)).map Prod.fst).flatten.length := by
          rw [hpos1, list_take_succ_eq hgetC]; simp [hlen1]
        have hp2Next : (((funcChunks f blk).take ci).map Prod.snd).flatten.length + tgt.length =
            (((funcChunks f blk).take (ci + 1)).map Prod.snd).flatten.length := by
          rw [list_take_succ_eq hgetC]; simp
        refine ⟨_, hstar, ⟨rfl, ?_, hrest⟩⟩
        refine ⟨hfn, hlab, hdest, .inl ⟨hrel1.trans hrel2, rfl, rfl, fun f0 blk0 hf0 hb0 => ?_⟩⟩
        rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
        exact .inr ⟨ci + 1, by omega, hp1Next, hp2Next⟩
      · have htake1 : src.take 1 = [src[0]'hsrcPos] := by
          have haux : ∀ (l : List (Inst VReg)) (hp : 0 < l.length), l.take 1 = [l[0]'hp] := by
            intro l hp; cases l with | nil => cases hp | cons _ _ => rfl
          exact haux src hsrcPos
        refine ⟨_, .refl _, ⟨rfl, ?_, hrest⟩⟩
        refine ⟨hfn, hlab, hdest, .inr ⟨f, blk, ci, src, tgt, 1, fr1.env, hf, hb, hgetC,
          Nat.zero_lt_one, by omega, by simp [hpos1], hpos2, henv, by rw [htake1]; simp [execXmmSeq, hex]⟩⟩

private theorem step_boundary_term {q : VProgram} {mem1 : Memory} {ctx1 : Word}
    {xm1 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk blk' : Block VReg}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (henv : EnvRel fr1.env fr2.env) (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hb' : (optAdxFunc f).blocks[fr1.label]? = some blk')
    (hterm' : blk'.term = blk.term)
    (hlt1 : ¬ fr1.pos < blk.body.size) (hlt2 : ¬ fr2.pos < blk'.body.size)
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optAdxProgram q)) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  have hf' := getFunc_optAdxProgram hf
  unfold Xv.step at hstep; simp only [hf, hb, hlt1, ↓reduceDIte] at hstep
  have hstep2_eq : Xv.step (optAdxProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
      match blk.term with
      | .jmp e => Xv.takeEdge (optAdxFunc f) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } fr2 rest2 fr2.env e
      | .jcc p pargs defs c t fl =>
          match execJcc p pargs defs c fr2.env mem1 ctx1 with
          | some (ρ, mem', taken) =>
              Xv.takeEdge (optAdxFunc f) { mem := mem', ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } fr2 rest2 ρ (if taken then t else fl)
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
          match readAll fr2.env args >>= Xv.enter (optAdxProgram q) g with
          | some fr => .next { mem := mem1, ctx := ctx1, xmms := X86.Xmms.empty, stack := fr :: rest2 } true
          | none => .stuck
      | .fail r => .fail r
      | .trap => .trap := by
    unfold Xv.step; simp only [hfn, hlab, hf', hb', hlt2, ↓reduceDIte, hterm']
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
          obtain ⟨ρ1, m1', taken⟩ := res; simp only [hj] at hstep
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
          have hvals2 : readAll fr2.env vs = some vals := by rw [← readAll_congr henv]; exact hvals
          simp only [hvals] at hstep; simp only [hvals2] at hstep2_eq
          cases rest1 with
          | nil => simp at hstep
          | cons c1 r1 =>
              cases hrest with
              | cons hcr hrest' =>
                  rename_i c2 r2
                  cases hbp : Lir.bindParams c1.env c1.dsts vals with
                  | none => simp [hbp] at hstep
                  | some env1 =>
                      simp only [hbp, Sem.Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
                      obtain ⟨hcfn, hclab, hcdest, hcenv, hcbound⟩ := hcr
                      obtain ⟨env2, hbp2, henv'⟩ := bindParams_congr hcenv hbp
                      simp only [hcdest, hbp2] at hstep2_eq
                      refine ⟨_, Sem.Star.free hstep2_eq (.refl _), ⟨rfl, ?_, hrest'⟩⟩
                      refine ⟨hcfn, hclab, rfl, .inl ⟨henv', rfl, rfl, fun f0 blk0 hf0 hb0 => .inr (hcbound f0 blk0 hf0 hb0)⟩⟩
  | tail g args =>
      rw [ht] at hstep hstep2_eq; dsimp only at hstep hstep2_eq
      cases hvals : readAll fr1.env args with
      | none => simp [hvals] at hstep
      | some vals =>
          have hvals2 : readAll fr2.env args = some vals := by rw [← readAll_congr henv]; exact hvals
          simp only [hvals, bind, Option.bind_some] at hstep
          cases hent : Xv.enter q g vals with
          | none => simp [hent] at hstep
          | some callee =>
              simp only [hent, Sem.Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
              obtain ⟨hent2, hcalleePos⟩ := enter_optAdxProgram hent
              simp only [hvals2, bind, Option.bind_some, hent2] at hstep2_eq
              refine ⟨_, Sem.Star.charge hstep2_eq (.refl _), ⟨rfl, ?_, hrest⟩⟩
              refine ⟨rfl, rfl, rfl, .inl ⟨.refl _, rfl, rfl, fun _ _ _ _ => .inr ⟨0, Nat.zero_le _, by simp [hcalleePos], by simp [hcalleePos]⟩⟩⟩
  | fail _ => rw [ht] at hstep; cases hstep
  | trap => rw [ht] at hstep; cases hstep

private theorem step_mid_chunk {q : VProgram} {mem1 mem2 : Memory} {ctx1 : Word}
    {xm1 xm2 : X86.Xmms} {fr1 fr2 : Frame} {rest1 rest2 : List Frame} {s1' : Xv.State} {tick : Bool}
    {f : Func VReg} {blk : Block VReg} {ci off : Nat} {src tgt : List (Inst VReg)} {ρ0 : Env}
    (hfn : fr2.fn = fr1.fn) (hlab : fr2.label = fr1.label) (hdest : fr2.dsts = fr1.dsts)
    (hrest : ListRel (CallerFrameRel q) rest1 rest2)
    (hf : q.funcs[fr1.fn]? = some f) (hb : f.blocks[fr1.label]? = some blk)
    (hci : (funcChunks f blk)[ci]? = some (src, tgt))
    (hoff0 : 0 < off) (hoffLt : off < src.length)
    (hpos1 : fr1.pos = (((funcChunks f blk).take ci).map Prod.fst).flatten.length + off)
    (hpos2 : fr2.pos = (((funcChunks f blk).take ci).map Prod.snd).flatten.length)
    (hρ0 : EnvRel ρ0 fr2.env)
    (hrun : execXmmSeq ρ0 xm2 mem2 ctx1 (src.take off) (ExternSpec.defaultEnv q.externs) = some (fr1.env, xm1, mem1))
    (hstep : Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } = .next s1' tick) :
    ∃ s2', Sem.Star (Xv.step (optAdxProgram q)) { mem := mem2, ctx := ctx1, xmms := xm2, stack := fr2 :: rest2 } tick.toNat s2' ∧
      StateRel q s1' s2' := by
  have hciLt : ci < (funcChunks f blk).length := by
    cases hlt' : decide (ci < (funcChunks f blk).length) with
    | true => exact of_decide_eq_true hlt'
    | false => rw [List.getElem?_eq_none (by have := of_decide_eq_false hlt'; omega)] at hci; cases hci
  have hmemC : (src, tgt) ∈ funcChunks f blk := by
    have heq : (funcChunks f blk)[ci]'hciLt = (src, tgt) := by
      rw [List.getElem?_eq_getElem hciLt, Option.some.injEq] at hci; exact hci
    exact heq ▸ List.getElem_mem hciLt
  rcases funcChunks_valid f blk (src, tgt) hmemC with ⟨i, rfl, rfl⟩ | ⟨_, hncSrc, hncTgt, hsim⟩
  · simp at hoffLt; omega
  · obtain ⟨blk', hb', _, _, hbody'⟩ := funcChunks_snd hb
    have hf' := getFunc_optAdxProgram hf
    have hsp1 : blk.body.toList = (((funcChunks f blk).take ci).map Prod.fst).flatten ++ src ++
        (((funcChunks f blk).drop (ci + 1)).map Prod.fst).flatten := by
      have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.fst) ci src (by simp [hci])
      rw [funcChunks_fst f blk] at hsp; simpa [List.map_take, List.map_drop] using hsp
    have hsp2 : blk'.body.toList = (((funcChunks f blk).take ci).map Prod.snd).flatten ++ tgt ++
        (((funcChunks f blk).drop (ci + 1)).map Prod.snd).flatten := by
      have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.snd) ci tgt (by simp [hci])
      rw [← hbody'] at hsp; simpa [List.map_take, List.map_drop] using hsp
    have hlt : fr1.pos < blk.body.size := by
      have hlen := congrArg List.length hsp1; simp only [Array.length_toList, List.length_append] at hlen; omega
    have hget : blk.body[fr1.pos]'hlt = src[off]'hoffLt := by
      have h1' : blk.body.toList[fr1.pos]? = some (src[off]'hoffLt) := by
        rw [hsp1, hpos1, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hoffLt, List.getElem?_eq_getElem hoffLt]
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'; exact Option.some.inj h1'
    rw [step_noncall_eq hf hb hlt (by rw [hget]; exact hncSrc _ (List.getElem_mem hoffLt)), hget] at hstep
    cases hex : (src[off]'hoffLt).execXmm fr1.env xm1 mem1 ctx1 (ExternSpec.defaultEnv q.externs) with
    | none => simp [hex] at hstep
    | some res =>
        obtain ⟨ρ1, xm1', m1'⟩ := res
        simp only [hex, Sem.Step.next.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
        have hrunNext : execXmmSeq ρ0 xm2 mem2 ctx1 (src.take (off + 1)) (ExternSpec.defaultEnv q.externs) = some (ρ1, xm1', m1') := by
          rw [List.take_succ_eq_append_getElem hoffLt, execXmmSeq_append hrun]; simp [execXmmSeq, hex]
        by_cases hdone : off + 1 < src.length
        · refine ⟨_, .refl _, ⟨rfl, ?_, hrest⟩⟩
          refine ⟨hfn, hlab, hdest, .inr ⟨f, blk, ci, src, tgt, off + 1, ρ0, hf, hb, hci,
            by omega, hdone, by simp [hpos1]; omega, hpos2, hρ0, hrunNext⟩⟩
        · have hoffEq : off + 1 = src.length := by omega
          have hrunFull : execXmmSeq ρ0 xm2 mem2 ctx1 src (ExternSpec.defaultEnv q.externs) = some (ρ1, xm1', m1') := by
            rw [← List.take_length (l := src), ← hoffEq]; exact hrunNext
          obtain ⟨σ1, hseq2, hrel1⟩ := execXmmSeq_congr hρ0 hrunFull
          obtain ⟨σ2, hseq2', hrel2⟩ := hsim _ _ _ _ _ _ _ hseq2
          have hstar := execXmmSeq_star (rest := rest2) (fr := fr2)
            (by rw [hfn]; exact hf') (by rw [hlab]; exact hb') tgt
            (((funcChunks f blk).take ci).map Prod.snd).flatten
            (((funcChunks f blk).drop (ci + 1)).map Prod.snd).flatten
            fr2 xm2 xm1' mem2 m1' σ2 rfl rfl hsp2 hncTgt hpos2 (by rw [optAdxProgram_externs]; exact hseq2')
          have hp1Next : fr1.pos + 1 = (((funcChunks f blk).take (ci + 1)).map Prod.fst).flatten.length := by
            rw [hpos1, list_take_succ_eq hci]; simp; omega
          have hp2Next : (((funcChunks f blk).take ci).map Prod.snd).flatten.length + tgt.length =
              (((funcChunks f blk).take (ci + 1)).map Prod.snd).flatten.length := by
            rw [list_take_succ_eq hci]; simp
          refine ⟨_, hstar, ⟨rfl, ?_, hrest⟩⟩
          refine ⟨hfn, hlab, hdest, .inl ⟨hrel1.trans hrel2, rfl, rfl, fun f0 blk0 hf0 hb0 => ?_⟩⟩
          rw [hf] at hf0; cases hf0; rw [hb] at hb0; cases hb0
          exact .inr ⟨ci + 1, by omega, hp1Next, hp2Next⟩

private theorem optAdxProgram_lockstep_next (q : VProgram) :
    ∀ {s1 s2 s1' : Xv.State} {tick : Bool},
      StateRel q s1 s2 →
      Xv.step q s1 = .next s1' tick →
      ∃ s2', Sem.Star (Xv.step (optAdxProgram q)) s2 tick.toNat s2' ∧ StateRel q s1' s2' := by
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
          rcases hcase with ⟨henv, hmemEq, hxmEq, hboundPos⟩ | ⟨f, blk, ci, src, tgt, off, ρ0, hf, hb, hci, hoff0, hoffLt, hpos1, hpos2, hρ0, hrun⟩
          · cases hmemEq; cases hxmEq
            cases hf : q.funcs[fr1.fn]? with
            | none => unfold Xv.step at hstep; simp [hf] at hstep
            | some f =>
                cases hb : f.blocks[fr1.label]? with
                | none => unfold Xv.step at hstep; simp [hf, hb] at hstep
                | some blk =>
                    obtain ⟨blk', hb', _, hterm', hbody'⟩ := funcChunks_snd hb
                    by_cases hlt : fr1.pos < blk.body.size
                    · rcases hboundPos f blk hf hb with ⟨hge, _⟩ | ⟨ci, hciLe, hpos1, hpos2⟩
                      · omega
                      · have hciLt : ci < (funcChunks f blk).length := by
                          rcases Nat.lt_or_ge ci (funcChunks f blk).length with h | hge
                          · exact h
                          · exfalso; have hEq : ci = (funcChunks f blk).length := by omega
                            subst hEq; rw [List.take_length, funcChunks_fst] at hpos1
                            simp only [Array.length_toList] at hpos1; omega
                        let pair := (funcChunks f blk)[ci]'hciLt
                        have hgetC : (funcChunks f blk)[ci]? = some pair := List.getElem?_eq_getElem hciLt
                        rcases funcChunks_valid f blk pair (List.getElem_mem hciLt) with ⟨i, h1, h2⟩ | ⟨hpos, hncS, hncT, hsim⟩
                        · have hpair : pair = ([i], [i]) := Prod.ext h1 h2
                          rw [hpair] at hgetC
                          exact step_boundary_single hfn hlab hdest henv hrest hf hb hb' hbody' hlt hciLt hpos1 hpos2 hgetC hstep
                        · exact step_boundary_fused hfn hlab hdest henv hrest hf hb hb' hbody' hlt hciLt hpos1 hpos2 hgetC hpos hncS hncT hsim hstep
                    · have hlt2 : ¬ fr2.pos < blk'.body.size := by
                        rcases hboundPos f blk hf hb with ⟨_, hge2⟩ | ⟨ci, hciLe, hpos1, hpos2⟩
                        · rw [← Array.length_toList, hbody']; omega
                        · have hciEq : ci = (funcChunks f blk).length := by
                            rcases Nat.lt_or_ge ci (funcChunks f blk).length with hltC | hgeC
                            · exfalso
                              let pair := (funcChunks f blk)[ci]'hltC
                              have hgetC : (funcChunks f blk)[ci]? = some pair := List.getElem?_eq_getElem hltC
                              have hposS : 0 < pair.1.length := by
                                rcases funcChunks_valid f blk pair (List.getElem_mem hltC) with ⟨i, h1, _⟩ | ⟨hp, _⟩
                                · rw [h1]; exact Nat.zero_lt_one
                                · exact hp
                              have hsp1 := list_split_at_chunk ((funcChunks f blk).map Prod.fst) ci pair.1 (by simp [hgetC])
                              rw [funcChunks_fst f blk] at hsp1
                              have hlen := congrArg List.length hsp1
                              rw [← List.map_take] at hlen
                              simp only [Array.length_toList, List.length_append] at hlen; omega
                            · omega
                          subst hciEq; rw [List.take_length, ← hbody', Array.length_toList] at hpos2; omega
                      exact step_boundary_term hfn hlab hdest henv hrest hf hb hb' hterm' hlt hlt2 hstep
          · exact step_mid_chunk hfn hlab hdest hrest hf hb hci hoff0 hoffLt hpos1 hpos2 hρ0 hrun hstep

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

private theorem optAdxProgram_lockstep_final (q : VProgram) :
    ∀ {s1 s2 : Xv.State} {r : Sem.Result (List Word × Memory)},
      StateRel q s1 s2 →
      Sem.Final (Xv.step q s1) r →
      r ≠ .stuck →
      ∃ s2', Sem.Star (Xv.step (optAdxProgram q)) s2 0 s2' ∧ Sem.Final (Xv.step (optAdxProgram q) s2') r := by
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
          rcases hcase with ⟨henv, hmemEq, hxmEq, hboundPos⟩ | ⟨f, blk, ci, src, tgt, off, ρ0, hf, hb, hci, _, hoffLt, hpos1, _, _, _⟩
          · cases hmemEq; cases hxmEq
            cases hf : q.funcs[fr1.fn]? with
            | none => exact absurd (by unfold Xv.step; simp [hf]) hnotStuck
            | some f =>
                cases hb : f.blocks[fr1.label]? with
                | none => exact absurd (by unfold Xv.step; simp [hf, hb]) hnotStuck
                | some blk =>
                    by_cases hlt : fr1.pos < blk.body.size
                    · exact False.elim (step_lt_not_final hf hb hlt hfin hns)
                    · obtain ⟨blk', hb', _, hterm', hbody'⟩ := funcChunks_snd hb
                      have hf' := getFunc_optAdxProgram hf
                      have hlt2 : ¬ fr2.pos < blk'.body.size := by
                        rcases hboundPos f blk hf hb with ⟨_, hge2⟩ | ⟨ci, hciLe, hpos1, hpos2⟩
                        · rw [← Array.length_toList, hbody']; omega
                        · have hciEq : ci = (funcChunks f blk).length := by
                            rcases Nat.lt_or_ge ci (funcChunks f blk).length with hltC | hgeC
                            · exfalso
                              let pair := (funcChunks f blk)[ci]'hltC
                              have hgetC : (funcChunks f blk)[ci]? = some pair := List.getElem?_eq_getElem hltC
                              have hposS : 0 < pair.1.length := by
                                rcases funcChunks_valid f blk pair (List.getElem_mem hltC) with ⟨i, h1, _⟩ | ⟨hp, _⟩
                                · rw [h1]; exact Nat.zero_lt_one
                                · exact hp
                              have hsp1 := list_split_at_chunk ((funcChunks f blk).map Prod.fst) ci pair.1 (by simp [hgetC])
                              rw [funcChunks_fst f blk] at hsp1
                              have hlen := congrArg List.length hsp1
                              rw [← List.map_take] at hlen
                              simp only [Array.length_toList, List.length_append] at hlen; omega
                            · omega
                          subst hciEq; rw [List.take_length, ← hbody', Array.length_toList] at hpos2; omega
                      have hstepEq : Xv.step (optAdxProgram q) { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr2 :: rest2 } =
                          Xv.step q { mem := mem1, ctx := ctx1, xmms := xm1, stack := fr1 :: rest1 } := by
                        unfold Xv.step
                        simp only [hfn, hlab, hf, hb, hf', hb', hlt, hlt2, ↓reduceDIte, hterm']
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
                                obtain ⟨ρ', m', taken⟩ := res; simp only [hj] at hst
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
                            | none => exfalso; exact hnotStuck (by unfold Xv.step; simp [hf, hb, hlt, ht, hrv])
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
          · have hsp1 : blk.body.toList = (((funcChunks f blk).take ci).map Prod.fst).flatten ++ src ++
                (((funcChunks f blk).drop (ci + 1)).map Prod.fst).flatten := by
              have hsp := list_split_at_chunk ((funcChunks f blk).map Prod.fst) ci src (by simp [hci])
              rw [funcChunks_fst f blk] at hsp; simpa [List.map_take, List.map_drop] using hsp
            have hlt : fr1.pos < blk.body.size := by
              have hlen := congrArg List.length hsp1; simp only [Array.length_toList, List.length_append] at hlen; omega
            exact False.elim (step_lt_not_final hf hb hlt hfin hns)

private theorem optAdxProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optAdxProgram q)) (StateRel q) where
  next := optAdxProgram_lockstep_next q
  final := optAdxProgram_lockstep_final q

/-! ## 8. Public capstone theorems -/

theorem optAdxFunc_spec (f : Func VReg) :
    (optAdxFunc f).params = f.params ∧
    (optAdxFunc f).results = f.results ∧
    (optAdxFunc f).conv = f.conv := by
  unfold optAdxFunc; split <;> exact ⟨rfl, rfl, rfl⟩

theorem optAdxProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optAdxProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hpos⟩ := enter_optAdxProgram he
      have hi' : Xv.State.initial (optAdxProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optAdxProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, ⟨rfl, rfl, rfl, .inl ⟨.refl _, rfl, rfl, fun _ _ _ _ => .inr ⟨0, Nat.zero_le _, by simp [hpos], by simp [hpos]⟩⟩⟩, .nil⟩
      exact (optAdxProgram_lockstep q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optAdxProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optAdxProgram q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optAdxProgram_eval_eq q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk := .inl ((optAdxProgram_eval_eq q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

theorem optProgramWith_eval_eq (isa : IsaTarget) (q : VProgram) {k : Nat}
    {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgramWith isa q) k args mem ctx = Xv.eval q k args mem ctx := by
  unfold optProgramWith
  split
  · have h1 := CarryChain.optProgram_eval_eq q hk
    have hk1 : Xv.eval (CarryChain.optProgram q) k args mem ctx ≠ .stuck := by rw [h1]; exact hk
    exact (optAdxProgram_eval_eq (CarryChain.optProgram q) hk1).trans h1
  · exact CarryChain.optProgram_eval_eq q hk

theorem optProgramWith_sim (isa : IsaTarget) (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgramWith isa q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optProgramWith_eval_eq isa q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk := .inl ((optProgramWith_eval_eq isa q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

end IxCC.Xv.Select.Proof.CarryChainAdx
