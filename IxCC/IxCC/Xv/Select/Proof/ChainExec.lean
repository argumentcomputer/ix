import IxCC.Xv.Select.Proof.Exec
import IxCC.Xv.Validate.Proof.Map

/-!
# Running a flag chain

What a selected chain computes, as an equation on `Xv.Inst.exec`: its rows
run on the values of its operands, each in its own register
(`execBound_run`), the flags threaded from row to row (`parts3_run`).
`exec_chainCarry`: `cmp u, v` (CF := `u < v`), then `adc`/`sbb x ← src, rhs`,
then `setb y`, which reads the `adc`/`sbb` carry out.
-/

namespace IxCC.Xv

open IxCC.Lir (VReg Word Env)
open X86 (GPR)

/-- A three-part Xv row run (a chain): `bound_run` for the three parts at
once. -/
theorem parts3_run {ρ : Env} {mem : X86.Memory} {ctx : Word} {p q r : X86.Op} {pb qb rb : List (Bound VReg)}
    (hneed : ((pb ++ qb ++ rb).map Bound.need).sum ≤ 13) (hfx : (pb ++ qb ++ rb).filterMap Bound.fixed? = [])
    (hdef : ∀ x ∈ (pb ++ qb ++ rb).flatMap Bound.uses, ∃ w, ρ[x]? = some w) :
    ∃ (pR qR rR : List (Bound (VReg × GPR))) (pargs qargs rargs : List X86.Arg) (core : X86.Core),
      pR.map (Bound.map Prod.fst) = pb ∧ qR.map (Bound.map Prod.fst) = qb ∧ rR.map (Bound.map Prod.fst) = rb ∧
      (∀ b ∈ pR ++ qR ++ rR, b.Assigned) ∧
      slotArgs some some (pR.map (Bound.map Prod.snd)) = some pargs ∧
      slotArgs some some (qR.map (Bound.map Prod.snd)) = some qargs ∧
      slotArgs some some (rR.map (Bound.map Prod.snd)) = some rargs ∧
      core.memory = mem ∧ core.readReg .r15 = ctx ∧ ((pR ++ qR ++ rR).flatMap Bound.taken).Nodup ∧
      (∀ q ∈ (pR ++ qR ++ rR).flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2)) ∧
      (∀ b ∈ pR ++ qR ++ rR, ∀ q ∈ b.outputs, core.readReg q.2 = 0) ∧
      execBound [(p, pb), (q, qb), (r, rb)] ρ mem ctx =
        (((execRow p pargs core {}).bind fun s => execRow q qargs s.1 s.2).bind fun s =>
          execRow r rargs s.1 s.2).map
          fun s => (readBack s.1 ρ (((pR ++ qR ++ rR).flatMap Bound.defs).map fun q => (q.1, q.2)), s.1.memory,
            s.2) := by
  obtain ⟨aps, margs, core, hmap, hass, hargs, hmem, hctx, htk, htkm, huse, hout, hrun⟩ :=
    execBound_run (parts := [(p, pb), (q, qb), (r, rb)]) (ρ := ρ) (mem := mem) (ctx := ctx)
      (by
        have : fixedRegs [(p, pb), (q, qb), (r, rb)] = [] := by
          simpa [fixedRegs, List.filterMap_append] using hfx
        rw [this]
        have h14 : ((pb ++ qb ++ rb).map Bound.need).sum ≤ 14 := Nat.le_trans hneed (by decide)
        simpa [scratch] using h14)
      (by simpa using hdef)
      (by
        have : ((pb ++ qb ++ rb).filterMap Bound.fixedUse?) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro b hb
          have : b.fixed? = none := by
            rw [List.filterMap_eq_nil_iff] at hfx
            exact hfx b hb
          cases b <;> simp_all [Bound.fixed?, Bound.fixedUse?]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc]
        rw [this]
        exact List.nodup_nil)
  obtain ⟨⟨p', pR⟩, ⟨q', qR⟩, ⟨r', rR⟩, rfl⟩ : ∃ a₁ a₂ a₃, aps = [a₁, a₂, a₃] := by
    rcases aps with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, rest⟩⟩⟩⟩ <;> simp at hmap
    exact ⟨a₁, a₂, a₃, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hmap
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := hmap
  have hm : ∃ pargs qargs rargs, slotArgs some some (pR.map (Bound.map Prod.snd)) = some pargs ∧
      slotArgs some some (qR.map (Bound.map Prod.snd)) = some qargs ∧
      slotArgs some some (rR.map (Bound.map Prod.snd)) = some rargs ∧
      margs = [(p', pargs), (q', qargs), (r', rargs)] := by
    simp only [List.mapM_cons, List.mapM_nil, APart.args, Option.map_eq_map] at hargs
    cases hp : slotArgs some some (pR.map (Bound.map Prod.snd)) <;>
      cases hq : slotArgs some some (qR.map (Bound.map Prod.snd)) <;>
      cases hr : slotArgs some some (rR.map (Bound.map Prod.snd)) <;>
      simp [hp, hq, hr] at hargs
    refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    first | exact hargs.symm | exact hargs
  obtain ⟨pargs, qargs, rargs, hpsl, hqsl, hrsl, rfl⟩ := hm
  have hassAll : ∀ b ∈ pR ++ qR ++ rR, b.Assigned := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact hass (p', pR) (by simp) b hb
    · exact hass (q', qR) (by simp) b hb
    · exact hass (r', rR) (by simp) b hb
  refine ⟨pR, qR, rR, pargs, qargs, rargs, core, rfl, rfl, rfl, hassAll, hpsl, hqsl, hrsl, hmem, hctx,
    by simpa using htk, ?_, ?_, ?_⟩
  · intro u hu
    refine huse u (by simpa using hu) ?_
    obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 hu
    have hbm : b ∈ [(p', pR), (q', qR), (r', rR)].flatMap (·.2) := by simpa using hb
    by_cases hfu : u ∈ b.freeUses
    · have hut : u.2 ∈ b.taken := by
        rw [Bound.taken_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hfu)
      exact fun e => r15_not_mem_scratch (e ▸ (htkm b hbm u.2 hut).1)
    · obtain ⟨i, hi, -⟩ := Bound.uses_fixed (hassAll b hb) hub hfu
      exfalso
      have : (b.map Prod.fst).fixed? = some i := by rw [Bound.fixed?_map, hi]
      rw [List.filterMap_eq_nil_iff] at hfx
      have hbm' : b.map Prod.fst ∈ pR.map (Bound.map Prod.fst) ++ qR.map (Bound.map Prod.fst) ++
          rR.map (Bound.map Prod.fst) := by
        rw [← List.map_append, ← List.map_append]; exact List.mem_map_of_mem hb
      have := hfx (b.map Prod.fst) hbm'
      simp_all
  · intro b hb u hu
    exact hout b (by simpa using hb) u hu
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hrun
    rw [hrun]
    simp only [execRows, List.foldlM_cons, List.foldlM_nil]
    cases execRow p' pargs core {} with
    | none => rfl
    | some s₁ =>
      cases execRow q' qargs s₁.1 s₁.2 with
      | none => simp
      | some s₂ => cases execRow r' rargs s₂.1 s₂.2 <;> simp [pure, List.append_assoc]

/-! ## Carry out -/

theorem adcFlags_carry64 (l r : Word) (cf : Bool) :
    (X86.ByteEval.adcFlags .w64 l r cf).carry = some (decide (2 ^ 64 ≤ l.toNat + r.toNat + (if cf then 1 else 0))) := by
  simp [X86.ByteEval.adcFlags, X86.ByteEval.resultFlags, X86.Width.bits]

theorem sbbFlags_carry64 (l r : Word) (cf : Bool) :
    (X86.ByteEval.sbbFlags .w64 l r cf).carry = some (decide (l.toNat < r.toNat + (if cf then 1 else 0))) := by
  simp [X86.ByteEval.sbbFlags, X86.ByteEval.resultFlags, X86.Width.bits]

theorem ite_and_255 (c : Prop) [Decidable c] : ((if c then (1 : Word) else 0) &&& 255) = if c then 1 else 0 := by
  split <;> rfl

/-- A carry chain: `cmp u, v` sets CF to `u < v`; `adc`/`sbb x ← src, rhs`
(64-bit `.MR`, `x` tied to `src`) adds or subtracts it with `rhs`; `setb y`
writes its carry out. -/
theorem exec_chainCarry (isSub : Bool) {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {u v x y src rhs : VReg} {vu vv vs vr : Word}
    (hu : ρ[u]? = some vu) (hv : ρ[v]? = some vv) (hs : ρ[src]? = some vs) (hr : ρ[rhs]? = some vr) :
    Inst.exec ρ mem ctx
      (.chain [({ mn := .cmp, w := .w64, form := .MR }, [], [.r u, .r v]),
        ({ mn := if isSub then .sbb else .adc, w := .w64, form := .MR }, [x], [.r src, .r rhs]),
        (X86.Op.setccM .unsignedLt, [y], [])]) =
      some ((ρ.insert x (if isSub then vs - vr - (if vu < vv then 1 else 0) else vs + vr + (if vu < vv then 1 else 0))).insert y
        (if (if isSub then vs.toNat < vr.toNat + (if vu < vv then 1 else 0)
          else 2 ^ 64 ≤ vs.toNat + vr.toNat + (if vu < vv then 1 else 0)) then 1 else 0), mem) := by
  have hpb : bindRow { mn := .cmp, w := .w64, form := .MR } [] [.r u, .r v] =
      some [.input (X86.Table.rmSlot .w64 .read) (.r u), .input (X86.Table.regSlot .w64 .read) (.r v)] := rfl
  have hcb : bindRow { mn := if isSub then .sbb else .adc, w := .w64, form := .MR } [x] [.r src, .r rhs] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.regSlot .w64 .read) (.r rhs)] := by
    cases isSub <;> rfl
  have hsb : bindRow (X86.Op.setccM .unsignedLt) [y] [] = some [.output (X86.Table.rmSlot .w8 .write) y] := rfl
  obtain ⟨pR, cR, sR, pargs, cargs, sargs, core, hpm, hcm, hsm, hass, hpsl, hcsl, hssl, hmem, hctx, htk, huse,
    hout, hrun⟩ :=
    parts3_run (ρ := ρ) (mem := mem) (ctx := ctx)
      (p := { mn := .cmp, w := .w64, form := .MR })
      (q := { mn := if isSub then .sbb else .adc, w := .w64, form := .MR })
      (r := X86.Op.setccM .unsignedLt)
      (pb := [.input (X86.Table.rmSlot .w64 .read) (.r u), .input (X86.Table.regSlot .w64 .read) (.r v)])
      (qb := [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.regSlot .w64 .read) (.r rhs)])
      (rb := [.output (X86.Table.rmSlot .w8 .write) y])
      (by simp [Bound.need, XArg.regs]) (by simp [Bound.fixed?])
      (by
        intro z hz
        simp only [Bound.uses, XArg.regs, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨vu, hu⟩
        · exact ⟨vv, hv⟩
        · exact ⟨vs, hs⟩
        · exact ⟨vr, hr⟩)
  have hpu : ∀ q ∈ pR.flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2) :=
    fun q hq => huse q (by simp only [List.flatMap_append, List.mem_append]; exact .inl (.inl hq))
  obtain ⟨hpx, hpd⟩ := fused_prod .cmp (w := .w64) (s₁ := X86.Table.rmSlot .w64 .read)
    (s₂ := X86.Table.regSlot .w64 .read) (.inl rfl) rfl rfl hpm hpsl hmem hctx hpu
    (by simpa [XArg.valIn] using hu) (by simpa [XArg.valIn] using hv)
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_r] at hcm
  obtain ⟨_, _, rfl, ⟨rs, rx, rfl⟩, _, _, rfl, ⟨rr, rfl⟩, rfl⟩ := hcm
  have hrx : rs = rx := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (src, rs) (x, rx)) (by simp)
  subst hrx
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hcsl
  subst hcsl
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hsm
  obtain ⟨_, _, rfl, ⟨ry, rfl⟩, rfl⟩ := hsm
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hssl
  subst hssl
  have hrs := huse (src, rs) (by simp [Bound.uses])
  have hrr := huse (rhs, rr) (by simp [Bound.uses, XArg.regs])
  rw [hs] at hrs
  rw [hr] at hrr
  have hz := hout (.output (X86.Table.rmSlot .w8 .write) (y, ry)) (by simp) (y, ry) (by simp [Bound.outputs])
  -- the setb destination is another scratch register than the adc destination
  have hne : rs ≠ ry := by
    intro e
    rw [List.flatMap_append] at htk
    exact (List.nodup_append.1 htk).2.2 rs (by simp [Bound.taken]) ry (by simp [Bound.taken]) e
  have hcf : ((Prod.cmp.flags .w64 vu vv).restrict [.cf]).carry = some (decide (vu < vv)) := by
    have htest : (Prod.cmp.flags .w64 vu vv).test .unsignedLt = some (decide (vu < vv)) := by
      simpa [Prod.flags, Lir.Ovf.eval] using Select.sub_borrow vu vv
    simpa [X86.ByteEval.Flags.restrict, X86.ByteEval.Flags.test] using htest
  have hbA : ∀ cf : Bool, ((X86.ByteEval.adcFlags .w64 vs vr cf).restrict X86.Condition.unsignedLt.reads).test
      .unsignedLt = some (decide (2 ^ 64 ≤ vs.toNat + vr.toNat + (if cf then 1 else 0))) := fun cf => by
    rw [test_restrict]; exact adcFlags_carry64 vs vr cf
  have hbS : ∀ cf : Bool, ((X86.ByteEval.sbbFlags .w64 vs vr cf).restrict X86.Condition.unsignedLt.reads).test
      .unsignedLt = some (decide (vs.toNat < vr.toNat + (if cf then 1 else 0))) := fun cf => by
    rw [test_restrict]; exact sbbFlags_carry64 vs vr cf
  dsimp only [Prod.mnemonic] at hpx
  rw [Inst.exec, bindParts_cons, bindParts_cons, bindParts_cons, bindParts_nil, hpb, hcb, hsb]
  simp only [Option.bind_eq_bind, Option.bind_some, hrun, hpx]
  simp only [List.flatMap_append, hpd, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
    Bound.defs]
  cases isSub
  · row_simp [hmem, (Option.some.inj hrs).symm, (Option.some.inj hrr).symm, X86.Table.adcDesc,
      X86.Table.carryArithDesc, X86.Table.adcSem, hcf, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem,
      hbA, hz, hne, Ne.symm hne, ite_and_255, X86.Width.truncate, X86.Width.mask]
    all_goals first | rfl | (split <;> rfl)
  · row_simp [hmem, (Option.some.inj hrs).symm, (Option.some.inj hrr).symm, X86.Table.sbbDesc,
      X86.Table.carryArithDesc, X86.Table.sbbSem, hcf, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem,
      hbS, hz, hne, Ne.symm hne, ite_and_255, X86.Width.truncate, X86.Width.mask]
    all_goals first | rfl | (split <;> rfl)

theorem addFlags_carry64 (l r : Word) :
    (X86.ByteEval.aluFlags .add .w64 l r).carry = some (decide (2 ^ 64 ≤ l.toNat + r.toNat)) := by
  simp [X86.ByteEval.aluFlags, X86.ByteEval.addFlags, X86.ByteEval.resultFlags, X86.Width.bits,
    BitVec.uaddOverflow]

theorem subFlags_carry64 (l r : Word) :
    (X86.ByteEval.aluFlags .sub .w64 l r).carry = some (decide (l.toNat < r.toNat)) := by
  simp [X86.ByteEval.aluFlags, X86.ByteEval.subFlags, X86.ByteEval.resultFlags, X86.Width.bits,
    BitVec.usubOverflow]

/-- Two-row `add` + `adc 0` chain: computes `(vs + vr, vh + carry(vs + vr))`
with zero `cmp` instruction. -/
theorem exec_chainAddAdc {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {x y src rhs hi : VReg} {vs vr vh : Word}
    (hs : ρ[src]? = some vs) (hr : ρ[rhs]? = some vr) (hh : ρ[hi]? = some vh) :
    Inst.exec ρ mem ctx
      (.chain [({ mn := .add, w := .w64, form := .MR }, [x], [.r src, .r rhs]),
        ({ mn := .adc, w := .w64, form := .MI8 }, [y], [.r hi, .i 0])]) =
      some ((ρ.insert x (vs + vr)).insert y
        (vh + (if 2 ^ 64 ≤ vs.toNat + vr.toNat then 1 else 0)), mem) := by
  have hpb : bindRow { mn := .add, w := .w64, form := .MR } [x] [.r src, .r rhs] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.regSlot .w64 .read) (.r rhs)] := rfl
  have hqb : bindRow { mn := .adc, w := .w64, form := .MI8 } [y] [.r hi, .i 0] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) hi y, .input (X86.Table.immSlot .imm8 .w64) (.i 0)] := rfl
  obtain ⟨pR, qR, pargs, qargs, core, hpm, hqm, hass, hpsl, hqsl, hmem, _, htk, huse, _, hrun⟩ :=
    parts2_run (ρ := ρ) (mem := mem) (ctx := ctx)
      (p := { mn := .add, w := .w64, form := .MR })
      (c := { mn := .adc, w := .w64, form := .MI8 })
      (pb := [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.regSlot .w64 .read) (.r rhs)])
      (cb := [.tied (X86.Table.rmSlot .w64 .readWrite) hi y, .input (X86.Table.immSlot .imm8 .w64) (.i 0)])
      (by simp [Bound.need, XArg.regs]) (by simp [Bound.fixed?])
      (by
        intro z hz
        simp only [Bound.uses, XArg.regs, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨vs, hs⟩
        · exact ⟨vr, hr⟩
        · exact ⟨vh, hh⟩)
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_r] at hpm
  obtain ⟨_, _, rfl, ⟨rs, rx, rfl⟩, _, _, rfl, ⟨rr, rfl⟩, rfl⟩ := hpm
  have hrx : rs = rx := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (src, rs) (x, rx)) (by simp)
  subst hrx
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hpsl
  subst hpsl
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_i] at hqm
  obtain ⟨_, _, rfl, ⟨rh, ry, rfl⟩, _, _, rfl, rfl, rfl⟩ := hqm
  have hry : rh = ry := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (hi, rh) (y, ry)) (by simp)
  subst hry
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hqsl
  subst hqsl
  have hrs := huse (src, rs) (by simp [Bound.uses])
  have hrr := huse (rhs, rr) (by simp [Bound.uses, XArg.regs])
  have hrh := huse (hi, rh) (by simp [Bound.uses])
  rw [hs] at hrs; rw [hr] at hrr; rw [hh] at hrh
  have hne : rs ≠ rh := by
    intro e
    rw [List.flatMap_append] at htk
    exact (List.nodup_append.1 htk).2.2 rs (by simp [Bound.taken]) rh (by simp [Bound.taken]) e
  have hcf : ((X86.ByteEval.aluFlags .add .w64 vs vr).restrict [.cf]).carry =
      some (decide (2 ^ 64 ≤ vs.toNat + vr.toNat)) := by
    simpa [X86.ByteEval.Flags.restrict] using addFlags_carry64 vs vr
  rw [Inst.exec, bindParts_cons, bindParts_cons, bindParts_nil, hpb, hqb]
  simp only [Option.bind_eq_bind, Option.bind_some, hrun]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_nil, List.append_nil, Bound.defs]
  row_simp [hmem, (Option.some.inj hrs).symm, (Option.some.inj hrr).symm, (Option.some.inj hrh).symm,
    X86.Table.arithDesc, X86.Table.addArith, X86.Table.aluSem, X86.AluOp.eval,
    X86.Table.adcDesc, X86.Table.carryArithDesc, X86.Table.adcSem, hcf, hne, Ne.symm hne,
    X86.Encode.truncate64, X86.Width.truncate, X86.Width.mask, UInt64.add_zero]
  all_goals first | rfl | (split <;> rfl)

/-- Two-row `add`/`sub` + `setb` chain: computes `(vs ± vr, carry/borrow)`
with zero `cmp` instruction. -/
theorem exec_chainAluSetb (isSub : Bool) {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {x y src rhs : VReg} {vs vr : Word}
    (hs : ρ[src]? = some vs) (hr : ρ[rhs]? = some vr) :
    Inst.exec ρ mem ctx
      (.chain [({ mn := if isSub then .sub else .add, w := .w64, form := .MR }, [x], [.r src, .r rhs]),
        (X86.Op.setccM .unsignedLt, [y], [])]) =
      some ((ρ.insert x (if isSub then vs - vr else vs + vr)).insert y
        (if (if isSub then vs.toNat < vr.toNat else 2 ^ 64 ≤ vs.toNat + vr.toNat) then 1 else 0), mem) := by
  have hpb : bindRow { mn := if isSub then .sub else .add, w := .w64, form := .MR } [x] [.r src, .r rhs] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.regSlot .w64 .read) (.r rhs)] := by
    cases isSub <;> rfl
  have hqb : bindRow (X86.Op.setccM .unsignedLt) [y] [] = some [.output (X86.Table.rmSlot .w8 .write) y] := rfl
  obtain ⟨pR, qR, pargs, qargs, core, hpm, hqm, hass, hpsl, hqsl, hmem, _, htk, huse, hout, hrun⟩ :=
    parts2_run (ρ := ρ) (mem := mem) (ctx := ctx)
      (p := { mn := if isSub then .sub else .add, w := .w64, form := .MR })
      (c := X86.Op.setccM .unsignedLt)
      (pb := [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.regSlot .w64 .read) (.r rhs)])
      (cb := [.output (X86.Table.rmSlot .w8 .write) y])
      (by simp [Bound.need, XArg.regs]) (by simp [Bound.fixed?])
      (by
        intro z hz
        simp only [Bound.uses, XArg.regs, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨vs, hs⟩
        · exact ⟨vr, hr⟩)
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_r] at hpm
  obtain ⟨_, _, rfl, ⟨rs, rx, rfl⟩, _, _, rfl, ⟨rr, rfl⟩, rfl⟩ := hpm
  have hrx : rs = rx := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (src, rs) (x, rx)) (by simp)
  subst hrx
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hpsl
  subst hpsl
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hqm
  obtain ⟨_, _, rfl, ⟨ry, rfl⟩, rfl⟩ := hqm
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hqsl
  subst hqsl
  have hrs := huse (src, rs) (by simp [Bound.uses])
  have hrr := huse (rhs, rr) (by simp [Bound.uses, XArg.regs])
  rw [hs] at hrs; rw [hr] at hrr
  have hz := hout (.output (X86.Table.rmSlot .w8 .write) (y, ry)) (by simp) (y, ry) (by simp [Bound.outputs])
  have hne : rs ≠ ry := by
    intro e
    rw [List.flatMap_append] at htk
    exact (List.nodup_append.1 htk).2.2 rs (by simp [Bound.taken]) ry (by simp [Bound.taken]) e
  have hbA : ((X86.ByteEval.aluFlags .add .w64 vs vr).restrict X86.Condition.unsignedLt.reads).test
      .unsignedLt = some (decide (2 ^ 64 ≤ vs.toNat + vr.toNat)) := by
    rw [test_restrict]; exact addFlags_carry64 vs vr
  have hbS : ((X86.ByteEval.aluFlags .sub .w64 vs vr).restrict X86.Condition.unsignedLt.reads).test
      .unsignedLt = some (decide (vs.toNat < vr.toNat)) := by
    rw [test_restrict]; exact subFlags_carry64 vs vr
  rw [Inst.exec, bindParts_cons, bindParts_cons, bindParts_nil, hpb, hqb]
  simp only [Option.bind_eq_bind, Option.bind_some, hrun]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_nil, List.append_nil, Bound.defs]
  cases isSub
  · row_simp [hmem, (Option.some.inj hrs).symm, (Option.some.inj hrr).symm,
      X86.Table.arithDesc, X86.Table.addArith, X86.Table.aluSem, X86.AluOp.eval,
      X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem, hbA, hz, hne, Ne.symm hne,
      ite_and_255, X86.Encode.truncate64, X86.Width.truncate, X86.Width.mask]
    all_goals first | rfl | (split <;> rfl)
  · row_simp [hmem, (Option.some.inj hrs).symm, (Option.some.inj hrr).symm,
      X86.Table.arithDesc, X86.Table.subArith, X86.Table.aluSem, X86.AluOp.eval,
      X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem, hbS, hz, hne, Ne.symm hne,
      ite_and_255, X86.Encode.truncate64, X86.Width.truncate, X86.Width.mask]
    all_goals first | rfl | (split <;> rfl)

/-- Two-row `add r, imm` (`.MI8` or `.MI`) + `setb` chain. -/
theorem exec_chainAddImmSetb {ρ : Env} {mem : X86.Memory} {ctx : Word} {form : X86.OpEn}
    (hf : form = .MI8 ∨ form = .MI) {x y src : VReg} {vs k : Word}
    (hs : ρ[src]? = some vs) :
    Inst.exec ρ mem ctx
      (.chain [({ mn := .add, w := .w64, form }, [x], [.r src, .i k]),
        (X86.Op.setccM .unsignedLt, [y], [])]) =
      some ((ρ.insert x (vs + k)).insert y (if 2 ^ 64 ≤ vs.toNat + k.toNat then 1 else 0), mem) := by
  rcases hf with rfl | rfl
  · have hpb : bindRow { mn := .add, w := .w64, form := .MI8 } [x] [.r src, .i k] =
        some [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.immSlot .imm8 .w64) (.i k)] := rfl
    have hqb : bindRow (X86.Op.setccM .unsignedLt) [y] [] = some [.output (X86.Table.rmSlot .w8 .write) y] := rfl
    obtain ⟨pR, qR, pargs, qargs, core, hpm, hqm, hass, hpsl, hqsl, hmem, _, htk, huse, hout, hrun⟩ :=
      parts2_run (ρ := ρ) (mem := mem) (ctx := ctx)
        (p := { mn := .add, w := .w64, form := .MI8 }) (c := X86.Op.setccM .unsignedLt)
        (pb := [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.immSlot .imm8 .w64) (.i k)])
        (cb := [.output (X86.Table.rmSlot .w8 .write) y])
        (by simp [Bound.need, XArg.regs]) (by simp [Bound.fixed?])
        (by intro z hz; simp [Bound.uses, XArg.regs] at hz; subst hz; exact ⟨vs, hs⟩)
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_i] at hpm
    obtain ⟨_, _, rfl, ⟨rs, rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hpm
    have hrx : rs = rx := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (src, rs) (x, rx)) (by simp)
    subst hrx
    simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hpsl
    subst hpsl
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hqm
    obtain ⟨_, _, rfl, ⟨ry, rfl⟩, rfl⟩ := hqm
    simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hqsl
    subst hqsl
    have hrs := huse (src, rs) (by simp [Bound.uses])
    rw [hs] at hrs
    have hz := hout (.output (X86.Table.rmSlot .w8 .write) (y, ry)) (by simp) (y, ry) (by simp [Bound.outputs])
    have hne : rs ≠ ry := by
      intro e; rw [List.flatMap_append] at htk
      exact (List.nodup_append.1 htk).2.2 rs (by simp [Bound.taken]) ry (by simp [Bound.taken]) e
    have hbA : ((X86.ByteEval.aluFlags .add .w64 vs k).restrict X86.Condition.unsignedLt.reads).test
        .unsignedLt = some (decide (2 ^ 64 ≤ vs.toNat + k.toNat)) := by
      rw [test_restrict]; exact addFlags_carry64 vs k
    rw [Inst.exec, bindParts_cons, bindParts_cons, bindParts_nil, hpb, hqb]
    simp only [Option.bind_eq_bind, Option.bind_some, hrun]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_nil, List.append_nil, Bound.defs]
    row_simp [hmem, (Option.some.inj hrs).symm, X86.Table.arithDesc, X86.Table.addArith, X86.Table.aluSem,
      X86.AluOp.eval, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem, hbA, hz, hne, Ne.symm hne,
      ite_and_255, X86.Encode.truncate64, X86.Width.truncate, X86.Width.mask]
    all_goals first | rfl | (split <;> rfl)
  · have hpb : bindRow { mn := .add, w := .w64, form := .MI } [x] [.r src, .i k] =
        some [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.immSlot .imm32 .w64) (.i k)] := rfl
    have hqb : bindRow (X86.Op.setccM .unsignedLt) [y] [] = some [.output (X86.Table.rmSlot .w8 .write) y] := rfl
    obtain ⟨pR, qR, pargs, qargs, core, hpm, hqm, hass, hpsl, hqsl, hmem, _, htk, huse, hout, hrun⟩ :=
      parts2_run (ρ := ρ) (mem := mem) (ctx := ctx)
        (p := { mn := .add, w := .w64, form := .MI }) (c := X86.Op.setccM .unsignedLt)
        (pb := [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.immSlot .imm32 .w64) (.i k)])
        (cb := [.output (X86.Table.rmSlot .w8 .write) y])
        (by simp [Bound.need, XArg.regs]) (by simp [Bound.fixed?])
        (by intro z hz; simp [Bound.uses, XArg.regs] at hz; subst hz; exact ⟨vs, hs⟩)
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_i] at hpm
    obtain ⟨_, _, rfl, ⟨rs, rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hpm
    have hrx : rs = rx := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (src, rs) (x, rx)) (by simp)
    subst hrx
    simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hpsl
    subst hpsl
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hqm
    obtain ⟨_, _, rfl, ⟨ry, rfl⟩, rfl⟩ := hqm
    simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hqsl
    subst hqsl
    have hrs := huse (src, rs) (by simp [Bound.uses])
    rw [hs] at hrs
    have hz := hout (.output (X86.Table.rmSlot .w8 .write) (y, ry)) (by simp) (y, ry) (by simp [Bound.outputs])
    have hne : rs ≠ ry := by
      intro e; rw [List.flatMap_append] at htk
      exact (List.nodup_append.1 htk).2.2 rs (by simp [Bound.taken]) ry (by simp [Bound.taken]) e
    have hbA : ((X86.ByteEval.aluFlags .add .w64 vs k).restrict X86.Condition.unsignedLt.reads).test
        .unsignedLt = some (decide (2 ^ 64 ≤ vs.toNat + k.toNat)) := by
      rw [test_restrict]; exact addFlags_carry64 vs k
    rw [Inst.exec, bindParts_cons, bindParts_cons, bindParts_nil, hpb, hqb]
    simp only [Option.bind_eq_bind, Option.bind_some, hrun]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_nil, List.append_nil, Bound.defs]
    row_simp [hmem, (Option.some.inj hrs).symm, X86.Table.arithDesc, X86.Table.addArith, X86.Table.aluSem,
      X86.AluOp.eval, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem, hbA, hz, hne, Ne.symm hne,
      ite_and_255, X86.Encode.truncate64, X86.Width.truncate, X86.Width.mask]
    all_goals first | rfl | (split <;> rfl)

/-- Three-row carry-propagate chain (`b = 0`): `cmp u, v`, then `adc`/`sbb x ← src, 0`,
then `setb y`. -/
theorem exec_chainCarryZero (isSub : Bool) {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {u v x y src : VReg} {vu vv vs : Word}
    (hu : ρ[u]? = some vu) (hv : ρ[v]? = some vv) (hs : ρ[src]? = some vs) :
    Inst.exec ρ mem ctx
      (.chain [({ mn := .cmp, w := .w64, form := .MR }, [], [.r u, .r v]),
        ({ mn := if isSub then .sbb else .adc, w := .w64, form := .MI8 }, [x], [.r src, .i 0]),
        (X86.Op.setccM .unsignedLt, [y], [])]) =
      some ((ρ.insert x (if isSub then vs - (if vu < vv then 1 else 0) else vs + (if vu < vv then 1 else 0))).insert y
        (if (if isSub then vs.toNat < (if vu < vv then 1 else 0)
          else 2 ^ 64 ≤ vs.toNat + (if vu < vv then 1 else 0)) then 1 else 0), mem) := by
  have hpb : bindRow { mn := .cmp, w := .w64, form := .MR } [] [.r u, .r v] =
      some [.input (X86.Table.rmSlot .w64 .read) (.r u), .input (X86.Table.regSlot .w64 .read) (.r v)] := rfl
  have hcb : bindRow { mn := if isSub then .sbb else .adc, w := .w64, form := .MI8 } [x] [.r src, .i 0] =
      some [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.immSlot .imm8 .w64) (.i 0)] := by
    cases isSub <;> rfl
  have hsb : bindRow (X86.Op.setccM .unsignedLt) [y] [] = some [.output (X86.Table.rmSlot .w8 .write) y] := rfl
  obtain ⟨pR, cR, sR, pargs, cargs, sargs, core, hpm, hcm, hsm, hass, hpsl, hcsl, hssl, hmem, hctx, htk, huse,
    hout, hrun⟩ :=
    parts3_run (ρ := ρ) (mem := mem) (ctx := ctx)
      (p := { mn := .cmp, w := .w64, form := .MR })
      (q := { mn := if isSub then .sbb else .adc, w := .w64, form := .MI8 })
      (r := X86.Op.setccM .unsignedLt)
      (pb := [.input (X86.Table.rmSlot .w64 .read) (.r u), .input (X86.Table.regSlot .w64 .read) (.r v)])
      (qb := [.tied (X86.Table.rmSlot .w64 .readWrite) src x, .input (X86.Table.immSlot .imm8 .w64) (.i 0)])
      (rb := [.output (X86.Table.rmSlot .w8 .write) y])
      (by simp [Bound.need, XArg.regs]) (by simp [Bound.fixed?])
      (by
        intro z hz
        simp only [Bound.uses, XArg.regs, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨vu, hu⟩
        · exact ⟨vv, hv⟩
        · exact ⟨vs, hs⟩)
  have hpu : ∀ q ∈ pR.flatMap Bound.uses, ρ[q.1]? = some (core.readReg q.2) :=
    fun q hq => huse q (by simp only [List.flatMap_append, List.mem_append]; exact .inl (.inl hq))
  obtain ⟨hpx, hpd⟩ := fused_prod .cmp (w := .w64) (s₁ := X86.Table.rmSlot .w64 .read)
    (s₂ := X86.Table.regSlot .w64 .read) (.inl rfl) rfl rfl hpm hpsl hmem hctx hpu
    (by simpa [XArg.valIn] using hu) (by simpa [XArg.valIn] using hv)
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_tied, Bound.map_fst_eq_input_i] at hcm
  obtain ⟨_, _, rfl, ⟨rs, rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hcm
  have hrx : rs = rx := hass (.tied (X86.Table.rmSlot .w64 .readWrite) (src, rs) (x, rx)) (by simp)
  subst hrx
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hcsl
  subst hcsl
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output] at hsm
  obtain ⟨_, _, rfl, ⟨ry, rfl⟩, rfl⟩ := hsm
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, List.filter_cons, List.mapM_cons] at hssl
  subst hssl
  have hrs := huse (src, rs) (by simp [Bound.uses])
  rw [hs] at hrs
  have hz := hout (.output (X86.Table.rmSlot .w8 .write) (y, ry)) (by simp) (y, ry) (by simp [Bound.outputs])
  have hne : rs ≠ ry := by
    intro e; rw [List.flatMap_append] at htk
    exact (List.nodup_append.1 htk).2.2 rs (by simp [Bound.taken]) ry (by simp [Bound.taken]) e
  have hcf : ((Prod.cmp.flags .w64 vu vv).restrict [.cf]).carry = some (decide (vu < vv)) := by
    have htest : (Prod.cmp.flags .w64 vu vv).test .unsignedLt = some (decide (vu < vv)) := by
      simpa [Prod.flags, Lir.Ovf.eval] using Select.sub_borrow vu vv
    simpa [X86.ByteEval.Flags.restrict, X86.ByteEval.Flags.test] using htest
  have hbA : ∀ cf : Bool, ((X86.ByteEval.adcFlags .w64 vs 0 cf).restrict X86.Condition.unsignedLt.reads).test
      .unsignedLt = some (decide (2 ^ 64 ≤ vs.toNat + (if cf then 1 else 0))) := fun cf => by
    rw [test_restrict]; change (X86.ByteEval.adcFlags .w64 vs 0 cf).carry = _
    simpa using adcFlags_carry64 vs 0 cf
  have hbS : ∀ cf : Bool, ((X86.ByteEval.sbbFlags .w64 vs 0 cf).restrict X86.Condition.unsignedLt.reads).test
      .unsignedLt = some (decide (vs.toNat < (if cf then 1 else 0))) := fun cf => by
    rw [test_restrict]; change (X86.ByteEval.sbbFlags .w64 vs 0 cf).carry = _
    simpa using sbbFlags_carry64 vs 0 cf
  dsimp only [Prod.mnemonic] at hpx
  rw [Inst.exec, bindParts_cons, bindParts_cons, bindParts_cons, bindParts_nil, hpb, hcb, hsb]
  simp only [Option.bind_eq_bind, Option.bind_some, hrun, hpx]
  simp only [List.flatMap_append, hpd, List.flatMap_cons, List.flatMap_nil, List.flatMap_nil, List.nil_append, List.append_nil,
    Bound.defs]
  cases isSub
  · row_simp [hmem, (Option.some.inj hrs).symm, X86.Table.adcDesc,
      X86.Table.carryArithDesc, X86.Table.adcSem, hcf, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem,
      hbA, hz, hne, Ne.symm hne, ite_and_255, X86.Width.truncate, X86.Width.mask, UInt64.add_zero]
    all_goals first | rfl | (split <;> rfl)
  · row_simp [hmem, (Option.some.inj hrs).symm, X86.Table.sbbDesc,
      X86.Table.carryArithDesc, X86.Table.sbbSem, hcf, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem,
      hbS, hz, hne, Ne.symm hne, ite_and_255, X86.Width.truncate, X86.Width.mask, UInt64.sub_zero]
    all_goals first | rfl | (split <;> rfl)

end IxCC.Xv
