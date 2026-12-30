import IxCC.Xv.Select.IsaTarget
import IxCC.Xv.Select.Rules
import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.Proof.Exec
import IxCC.Xv.Select.Proof.Stmt
import IxCC.Xv.Select.Proof.Correct
import IxCC.Sem.Forward

/-!
# Soundness and portable x86-64-v1 admission for `IsaTarget`-gated selection (`Xv.Select.Proof.Rules`)

Proves:
1. **`exec_mulWideOp`**: `isa.mulWideOp` (`mulxVRM .w64` on `.v3`, portable `mulM .w64` on `.base`)
   computes the exact same 128-bit unsigned product `(lo, hi) = widen(a * factor)`.
2. **`demoteMulxInst_exec` / `demoteMulxInst_execXmm` / `demoteMulxProgram_sim`**:
   replacing BMI2 `mulxVRM .w64` with portable x86-64-v1 `mulM .w64` preserves every non-stuck
   execution step identically (`Sem.Sim Eq id`).
3. **`selectMulWideWith_base_onlyBase` / `selectLimbWith_base_onlyBase`**: targeting
   `IsaTarget.base` emits strictly portable x86-64-v1 rows (`Op.isBase = true`, zero BMI2/ADX)
   so `Ring0` x86-64-v1 admission succeeds cleanly on `mulWide64`/`mulAddCarry64` programs.
4. **`selectStmtWith_ok`**: `selectStmtWith isa` satisfies `StmtOkK` for every `isa : IsaTarget`.
5. **`selectWith` & `selectWith_sim`**: ISA-targeted program selection (`selectWith .v3 = Select.select`,
   `selectWith .base` demoting BMI2 `mulxVRM` to x86-64-v1 `mulM`) simulates `Lir.eval` with exact
   identity clock (`Sem.Sim Eq id`).
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof

open IxCC.Lir (VReg Word Env)
open IxCC.Xv IxCC.Xv.Select

/-! ## 1. Uniform execution of `IsaTarget.mulWideOp` -/

/-- Both `.base` (`mul r/m64`) and `.modern`/`.avx512` (`mulx r64, r64, r/m64`) compute the exact
same widening 64×64→128 unsigned product. -/
theorem exec_mulWideOp (isa : IsaTarget) {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {lo hi a : VReg} {factor : XArg VReg} {va vf : Word}
    (hf : factor.valIn ρ mem ctx .w64 = some vf) (hfi : ∀ k, factor ≠ .i k)
    (ha : ρ[a]? = some va) :
    Inst.exec ρ mem ctx (.op isa.mulWideOp [lo, hi] [factor, .r a]) =
      some ((ρ.insert lo (va * vf)).insert hi (UInt64.ofNat ((va.toNat * vf.toNat) / 2 ^ 64)), mem) := by
  cases isa with
  | base => exact exec_umul hf hfi ha
  | modern | avx512 => exact exec_mulx hf hfi ha

/-! ## 1b. BMI2 `rorx` and `shlx`/`shrx`/`sarx` execution & upgrade lemmas -/

/-- Right-rotating by `w.bits - r` equals left-rotating by `r` for `0 < r < w.bits`. -/
theorem ror_sub_eq_rol {w : X86.Width} (hw : w = .w32 ∨ w = .w64) (va : Word) {r : Nat}
    (hr0 : 0 < r) (hrw : r < w.bits) :
    X86.RotateOp.ror.apply w va (w.bits - r) = X86.RotateOp.rol.apply w va r := by
  have h1 : (w.bits - r) % w.bits = w.bits - r := Nat.mod_eq_of_lt (by omega)
  have h2 : r % w.bits = r := Nat.mod_eq_of_lt hrw
  have hne1 : ((w.bits - r) == 0) = false := beq_false_of_ne (by omega)
  have hne2 : (r == 0) = false := beq_false_of_ne (by omega)
  have hsub : w.bits - (w.bits - r) = r := by omega
  unfold X86.RotateOp.apply
  simp only [h1, h2, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hsub]
  rcases hw with rfl | rfl <;> exact BitVec.or_comm _ _

private theorem ui64_ofNat_bv {n : Nat} (bv : BitVec n) :
    UInt64.ofNat bv.toNat = ⟨bv.setWidth 64⟩ := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

/-- `shiftCount w (UInt64.ofNat n) = n` when `n < w.bits` and `w ∈ {.w32, .w64}`. -/
private theorem shiftCount_ofNat_lt {w : X86.Width} (hw : w = .w32 ∨ w = .w64) {n : Nat}
    (hn : n < w.bits) : X86.shiftCount w (UInt64.ofNat n) = n := by
  rcases hw with rfl | rfl
  · simp only [X86.Width.bits] at hn
    simp only [X86.shiftCount, UInt64.toNat_and]
    change (UInt64.ofNat n).toNat &&& (31 : UInt64).toNat = n
    have hof : (UInt64.ofNat n).toNat = n := by simp [UInt64.ofNat, UInt64.toNat]; omega
    have h31 : (31 : UInt64).toNat = 2 ^ 5 - 1 := rfl
    rw [hof, h31, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [X86.Width.bits] at hn
    simp only [X86.shiftCount, UInt64.toNat_and]
    change (UInt64.ofNat n).toNat &&& (63 : UInt64).toNat = n
    have hof : (UInt64.ofNat n).toNat = n := by simp [UInt64.ofNat, UInt64.toNat]; omega
    have h63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := rfl
    rw [hof, h63, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- BMI2 `rorx r, r, imm8` (`w ∈ {.w32, .w64}`): non-destructive flag-free right rotate. -/
theorem exec_rorx {w : X86.Width} (hw : w = .w32 ∨ w = .w64) {ρ : Env} {mem : X86.Memory}
    {ctx : Word} {x a : VReg} {va : Word} (s : Word) (ha : ρ[a]? = some va) :
    Inst.exec ρ mem ctx (.op (X86.Op.rorxRMI8 w) [x] [.r a, .i s]) =
      some (ρ.insert x (rotateResult .ror w va s), mem) := by
  have hb : bindRow (X86.Op.rorxRMI8 w) [x] [.r a, .i s] =
      some [.output (X86.Table.regSlot w .write) x,
            .input (X86.Table.rmSlot w .read) (.r a),
            .input (X86.Table.immSlot .imm8 .w8) (.i s)] := by
    rcases hw with rfl | rfl <;> rfl
  obtain ⟨bR, margs, core, hmap, -, hsl, hmem, -, -, -, huse, -, hrun⟩ :=
    op_run (ρ := ρ) (mem := mem) (ctx := ctx) hb
      (by simp [Bound.need, Bound.fixed?, XArg.regs, scratch])
      (by simp [Bound.uses, XArg.regs, ha])
      List.nodup_nil (by simp [Bound.fixed?])
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output,
    Bound.map_fst_eq_input_r, Bound.map_fst_eq_input_i] at hmap
  obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, ⟨ra, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmap
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
  subst hsl
  have hra := huse (a, ra) (by simp [Bound.uses, XArg.regs])
  rw [ha] at hra; simp only [Option.some.injEq] at hra
  rw [hrun]
  rcases hw with rfl | rfl <;>
    row_simp [hmem, ← hra, rotateResult, ui64_ofNat_bv,
      X86.Op.rorxRMI8, X86.Table.rorxDesc, X86.Table.rorxSem]

/-- BMI2 `shlx`/`shrx`/`sarx r, r, r` (`w ∈ {.w32, .w64}`): non-destructive flag-free variable shift. -/
theorem exec_vexShift (op : X86.ShiftOp) {w : X86.Width} (hw : w = .w32 ∨ w = .w64)
    {ρ : Env} {mem : X86.Memory} {ctx : Word} {x a c : VReg} {va vc : Word}
    (ha : ρ[a]? = some va) (hc : ρ[c]? = some vc) :
    let o : X86.Op := match op with
      | .shl => X86.Op.shlxRMV w
      | .shr => X86.Op.shrxRMV w
      | .sar => X86.Op.sarxRMV w
    Inst.exec ρ mem ctx (.op o [x] [.r a, .r c]) =
      some (ρ.insert x (shiftResult op w va vc), mem) := by
  intro o
  have hb : bindRow o [x] [.r a, .r c] =
      some [.output (X86.Table.regSlot w .write) x,
            .input (X86.Table.rmSlot w .read) (.r a),
            .input (X86.Table.regSlot w .read) (.r c)] := by
    cases op <;> rcases hw with rfl | rfl <;> rfl
  obtain ⟨bR, margs, core, hmap, -, hsl, hmem, -, -, -, huse, -, hrun⟩ :=
    op_run (ρ := ρ) (mem := mem) (ctx := ctx) hb
      (by simp [Bound.need, Bound.fixed?, XArg.regs, scratch])
      (by simp [Bound.uses, XArg.regs, ha, hc])
      List.nodup_nil (by simp [Bound.fixed?])
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output,
    Bound.map_fst_eq_input_r] at hmap
  obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, ⟨ra, rfl⟩, _, _, rfl, ⟨rc, rfl⟩, rfl⟩ := hmap
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
  subst hsl
  have hra := huse (a, ra) (by simp [Bound.uses, XArg.regs])
  have hrc := huse (c, rc) (by simp [Bound.uses, XArg.regs])
  rw [ha] at hra; rw [hc] at hrc
  simp only [Option.some.injEq] at hra hrc
  rw [hrun]
  cases op <;> rcases hw with rfl | rfl <;>
    row_simp [o, hmem, ← hra, ← hrc, shiftResult, ui64_ofNat_bv,
      X86.Op.shlxRMV, X86.Op.shrxRMV, X86.Op.sarxRMV,
      X86.Table.vexShiftDesc, X86.Table.vexShiftSem]

/-! ## 2. Exact execution preservation of `demoteMulxInst` -/

private theorem loadValue_mapM_mem {ρ : Env} {ls : List (X86.GPR × VReg)} {vs : List (X86.GPR × Word)}
    (h : ls.mapM (loadValue ρ) = some vs) {r : X86.GPR} {x : VReg} (hm : (r, x) ∈ ls) :
    ∃ v, ρ[x]? = some v ∧ (r, v) ∈ vs := by
  induction ls generalizing vs with
  | nil => cases hm
  | cons hd tl ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨w, hw, ws, hws, rfl⟩ := h
      rcases List.mem_cons.1 hm with rfl | htl
      · simp only [loadValue, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact ⟨v, hv, List.mem_cons_self⟩
      · obtain ⟨v, hv, hmem⟩ := ih hws htl
        exact ⟨v, hv, List.mem_cons_of_mem _ hmem⟩

private theorem placer_take_ne_r15 {pl pl' : Placer} {r : X86.GPR}
    (ht : pl.take = some (r, pl')) (hall : ∀ q ∈ pl.free, q ≠ .r15) :
    r ≠ .r15 ∧ ∀ q ∈ pl'.free, q ≠ .r15 := by
  cases hf : pl.free with
  | nil => simp [Placer.take, hf] at ht
  | cons q qs =>
      simp [Placer.take, hf] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨hall q (hf ▸ List.mem_cons_self),
        fun z hz => hall z (hf ▸ List.mem_cons_of_mem _ hz)⟩

private theorem execBound_mulx_operands {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {lo hi a : VReg} {factor : XArg VReg} {ρ' : Env} {mem' : X86.Memory}
    {fl : X86.ByteEval.Flags}
    (hfi : ∀ k, factor ≠ .i k)
    (h : execBound [(X86.Op.mulxVRM .w64,
      [.output (X86.Table.regSlot .w64 .write) lo,
       .output (X86.Table.regSlot .w64 .write) hi,
       .input (X86.Table.rmSlot .w64 .read) factor,
       .fixedUse ⟨.rdx, .w64, .read⟩ a])] ρ mem ctx = some (ρ', mem', fl)) :
    ∃ va vf, ρ[a]? = some va ∧ factor.valIn ρ mem ctx .w64 = some vf := by
  unfold execBound at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons,
    List.filterMap_nil, Bound.fixed?, List.foldlM_cons, List.foldlM_nil] at h
  obtain ⟨⟨margs, p⟩, hplace, vals, hvals, _, hguard, ⟨core, fl'⟩, hrows, _, _, _⟩ := h
  -- Unpack `placePart` step by step via `Option.bind_eq_some_iff`
  unfold placePart at hplace
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    List.nil_append] at hplace
  obtain ⟨⟨_, _⟩, ⟨⟨args0, p0⟩, hb0, rfl, rfl⟩, rfl, rfl⟩ := hplace
  simp only [Placer.bounds, Placer.bound, Option.bind_eq_bind, pure] at hb0
  rw [Option.bind_eq_some_iff] at hb0
  obtain ⟨⟨oa0, pl1⟩, hst0, hb0⟩ := hb0
  rw [Option.bind_eq_some_iff] at hst0
  obtain ⟨⟨rlo, pl0'⟩, htk0, hst0⟩ := hst0
  simp only [Option.some.injEq, Prod.mk.injEq] at hst0
  obtain ⟨rfl, rfl⟩ := hst0
  rw [Option.bind_eq_some_iff] at hb0
  obtain ⟨⟨args1, pl1'⟩, hb1, hb0⟩ := hb0
  simp only [Option.some.injEq, Prod.mk.injEq] at hb0
  obtain ⟨rfl, rfl⟩ := hb0
  rw [Option.bind_eq_some_iff] at hb1
  obtain ⟨⟨oa1, pl2⟩, hst1, hb1⟩ := hb1
  rw [Option.bind_eq_some_iff] at hst1
  obtain ⟨⟨rhi, pl1''⟩, htk1, hst1⟩ := hst1
  simp only [Option.some.injEq, Prod.mk.injEq] at hst1
  obtain ⟨rfl, rfl⟩ := hst1
  rw [Option.bind_eq_some_iff] at hb1
  obtain ⟨⟨args2, pl2'⟩, hb2, hb1⟩ := hb1
  simp only [Option.some.injEq, Prod.mk.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  cases factor with
  | i k => exact absurd rfl (hfi k)
  | r y =>
      rw [Option.bind_eq_some_iff] at hb2
      obtain ⟨⟨oa2, pl3⟩, hst2, hb2⟩ := hb2
      rw [Option.bind_eq_some_iff] at hst2
      obtain ⟨⟨ry, pl2''⟩, hu, hst2⟩ := hst2
      simp only [Option.some.injEq, Prod.mk.injEq] at hst2
      obtain ⟨rfl, rfl⟩ := hst2
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      obtain ⟨va, hva, _⟩ := loadValue_mapM_mem hvals (r := .rdx) (x := a) (by simp)
      have hyMem : (ry, y) ∈ pl2''.loads := by
        simp only [Placer.use, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨⟨ry', pl2'''⟩, _, rfl, rfl⟩ := hu
        exact List.mem_cons_self
      obtain ⟨vf, hvf, _⟩ := loadValue_mapM_mem hvals (r := ry) (x := y) (List.mem_cons_of_mem _ hyMem)
      exact ⟨va, vf, hva, by simp [XArg.valIn, hvf]⟩
  | m am =>
      rw [Option.bind_eq_some_iff] at hb2
      obtain ⟨⟨oa2, pl3⟩, hst2, hb2⟩ := hb2
      rw [Option.bind_eq_some_iff] at hst2
      obtain ⟨⟨m, pl2''⟩, ham, hst2⟩ := hst2
      simp only [Option.some.injEq, Prod.mk.injEq] at hst2
      obtain ⟨rfl, rfl⟩ := hst2
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      obtain ⟨va, hva, _⟩ := loadValue_mapM_mem hvals (r := .rdx) (x := a) (by simp)
      simp only [execRows, List.foldlM_cons, List.foldlM_nil, execRow, X86.Op.exec, X86.Op.run,
        X86.Op.inputs, X86.desc, X86.Op.mulxVRM, X86.Table.mulxDesc,
        X86.Table.regSlot, X86.Table.rmSlot, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at hrows
      obtain ⟨⟨core1, fl1⟩, hrow1, rfl, rfl⟩ := hrows
      have hargMem : ∃ vf, X86.Arg.load { registers := loadRegisters ctx vals, memory := mem } .w64 (.mem m) = .ok vf := by
        cases hld : X86.Arg.load { registers := loadRegisters ctx vals, memory := mem } .w64 (.mem m) with
        | ok vf => exact ⟨vf, rfl⟩
        | error e =>
            simp [X86.readSlots, hld, Except.mapError, bind, Except.bind] at hrow1
      obtain ⟨vf, hld⟩ := hargMem
      have hfree0 : ∀ r' ∈ ({ free := scratch.filter fun x => !([X86.GPR.rdx]).contains x } : Placer).free, r' ≠ .r15 := by decide
      have ⟨_, hf1⟩ := placer_take_ne_r15 htk0 (by simpa using hfree0)
      have ⟨_, hf2⟩ := placer_take_ne_r15 htk1 hf1
      have hguard' : (vals.all fun v => vals.all fun v' => v.1 != v'.1 || v.2 == v'.2) = true := by
        simp only [guard, Alternative.failure] at hguard
        split at hguard
        · assumption
        · cases hguard
      have hvalOf : ∀ (r : X86.GPR) (x : VReg) (v : Word),
          r ≠ .r15 → (r, x) ∈ pl2''.loads → ρ[x]? = some v → loadRegisters ctx vals r = v := by
        intro r x v hr15 hm hx
        have hmemP : (r, x) ∈ (X86.GPR.rdx, a) :: pl2''.loads := List.mem_cons_of_mem _ hm
        obtain ⟨v', hv', hfind⟩ := loadValue_mapM_mem hvals hmemP
        rw [hx] at hv'; cases hv'
        have huniq : ∀ w ∈ vals, w.1 = r → w.2 = v := by
          intro w hw hwr
          simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hguard'
          rcases hguard' w hw (r, v) hfind with hne | heq
          · exact absurd hwr hne
          · exact heq
        have hfindSome : (vals.find? (·.1 == r)).map (·.2) = some v := by
          cases hfd : vals.find? (·.1 == r) with
          | none =>
              have := List.find?_eq_none.1 hfd (r, v) hfind
              simp at this
          | some w =>
              have hmemW := List.mem_of_find?_eq_some hfd
              have hpred := List.find?_some hfd
              simp only [beq_iff_eq] at hpred
              simp [huniq w hmemW hpred]
        simp [loadRegisters, beq_false_of_ne hr15, hfindSome]
      have hirGpr : ∀ (r : X86.GPR) (ir : X86.IndexReg), indexReg r = some ir → ir.gpr = r := by
        intro r ir hir; cases r <;> simp [indexReg] at hir <;> subst hir <;> rfl
      have huse : ∀ {p p' : Placer} {x : VReg} {r : X86.GPR},
          p.use x = some (r, p') → (∀ q ∈ p.free, q ≠ .r15) →
          r ≠ .r15 ∧ (∀ q ∈ p'.free, q ≠ .r15) ∧ p'.loads = (r, x) :: p.loads := by
        intro p p' x r hu hfree
        unfold Placer.use at hu
        cases ht : p.take with
        | none => simp [ht, bind] at hu
        | some rp =>
            obtain ⟨r', p1⟩ := rp
            simp only [ht, bind, pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            have ⟨hr, hf⟩ := placer_take_ne_r15 ht hfree
            have hldp : p1.loads = p.loads := by
              cases p; unfold Placer.take at ht; cases ‹List X86.GPR› <;> simp at ht
              obtain ⟨_, rfl⟩ := ht; rfl
            exact ⟨hr, hf, by simp [hldp]⟩
      dsimp only at ham
      let p0 : Placer := { free := pl1''.free, loads := pl1''.loads, reads := (hi, rhi) :: pl1''.reads }
      change p0.amode am = some (m, pl2'') at ham
      rcases am with ⟨base, idx, disp⟩
      unfold Placer.amode at ham
      dsimp only at ham
      have hEval : ∃ addr, evalAmode ρ ctx ⟨base, idx, disp⟩ = some addr ∧
          m.eval { registers := loadRegisters ctx vals, memory := mem } = addr := by
        have hstepB : ∃ ob pB bv,
            (∀ q ∈ pB.free, q ≠ .r15) ∧
            (match base with | none => some 0 | some .ctx => some ctx | some (.r b) => ρ[b]?) = some bv ∧
            (∀ (_ : ∀ l ∈ pB.loads, l ∈ pl2''.loads),
              (match ob with | none => (0 : Word) | some r => loadRegisters ctx vals r) = bv) ∧
            (match idx with
             | none => some ({ base := ob, index := none, scale := X86.Scale.one, displacement := disp.toUInt32 }, pB)
             | some (x, s) => do
                 let (r, p1) ← pB.use x
                 let ir ← indexReg r
                 pure ({ base := ob, index := some ir, scale := s, displacement := disp.toUInt32 }, p1)) = some (m, pl2'') := by
          cases base with
          | none =>
              refine ⟨none, p0, 0, hf2, rfl, fun _ => rfl, ?_⟩
              cases idx <;> simpa [bind, pure] using ham
          | some b0 =>
              cases b0 with
              | ctx =>
                  refine ⟨some .r15, p0, ctx, hf2, rfl, fun _ => by simp [loadRegisters], ?_⟩
                  cases idx <;> simpa [bind, pure] using ham
              | r bx =>
                  cases hu : p0.use bx with
                  | none => simp [hu, bind] at ham
                  | some rp =>
                      obtain ⟨rb, pB⟩ := rp
                      simp only [hu, bind, pure, Option.bind_some] at ham
                      obtain ⟨hrb, hfreeB, hloadsB⟩ := huse hu hf2
                      have hmemRB : (rb, bx) ∈ pB.loads := by rw [hloadsB]; simp
                      have hrest : (match idx with
                          | none => some ({ base := some rb, index := none, scale := X86.Scale.one, displacement := disp.toUInt32 }, pB)
                          | some (x, s) => do
                              let (r, p1) ← pB.use x
                              let ir ← indexReg r
                              pure ({ base := some rb, index := some ir, scale := s, displacement := disp.toUInt32 }, p1)) = some (m, pl2'') := by
                        cases idx with
                        | none => simpa [bind, pure] using ham
                        | some xs =>
                            obtain ⟨x, s'⟩ := xs
                            cases hu2 : pB.use x with
                            | none => simp [hu2] at ham
                            | some rp2 =>
                                obtain ⟨r2, p2⟩ := rp2
                                simp only [hu2, Option.bind_some] at ham
                                cases hir : indexReg r2 with
                                | none => simp [hir] at ham
                                | some ir =>
                                    simp only [hir, Option.bind_some] at ham
                                    simpa [bind, pure, hu2, hir] using ham
                      have hsub : ∀ l ∈ pB.loads, l ∈ pl2''.loads := by
                        cases idx with
                        | none =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
                            obtain ⟨_, rfl⟩ := hrest
                            exact fun _ hl => hl
                        | some xs =>
                            obtain ⟨x, s'⟩ := xs
                            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                            obtain ⟨⟨r2, p2⟩, hu2, ir, _, _, rfl⟩ := hrest
                            obtain ⟨_, _, hloads2⟩ := huse hu2 hfreeB
                            rw [hloads2]
                            intro l hl; exact List.mem_cons_of_mem _ hl
                      have hmemB2 : (rb, bx) ∈ pl2''.loads := hsub _ hmemRB
                      obtain ⟨bv, hbv, _⟩ := loadValue_mapM_mem hvals (List.mem_cons_of_mem _ hmemB2)
                      exact ⟨some rb, pB, bv, hfreeB, hbv, fun _ => hvalOf rb bx bv hrb hmemB2 hbv, by cases idx <;> simpa using hrest⟩
        obtain ⟨ob, pB, bv, hfreeB, hbv1, hbv2, hrest⟩ := hstepB
        cases idx with
        | none =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            have hbv := hbv2 (fun _ hl => hl)
            refine ⟨bv + 0 + X86.signExtend32 disp.toUInt32, ?_, ?_⟩
            · cases base with
              | none => simp [evalAmode] at hbv1 ⊢; subst hbv1; rfl
              | some b0 => cases b0 <;> simp [evalAmode] at hbv1 ⊢ <;> simp [hbv1]
            · cases ob <;> simp [X86.MemAddr.eval, X86.Core.readReg] at hbv ⊢ <;> rw [hbv]
        | some xs =>
            obtain ⟨ixv, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨⟨ri, p2⟩, hu2, ir, hir, rfl, rfl⟩ := hrest
            obtain ⟨hri, _, hloads2⟩ := huse hu2 hfreeB
            have hsub : ∀ l ∈ pB.loads, l ∈ p2.loads := by rw [hloads2]; intro l hl; exact List.mem_cons_of_mem _ hl
            have hbv := hbv2 hsub
            have hmemI : (ri, ixv) ∈ p2.loads := by rw [hloads2]; simp
            obtain ⟨xv, hxv, _⟩ := loadValue_mapM_mem hvals (List.mem_cons_of_mem _ hmemI)
            have hvalI : loadRegisters ctx vals ir.gpr = xv := by
              rw [hirGpr ri ir hir]
              exact hvalOf ri ixv xv hri hmemI hxv
            refine ⟨bv + xv * s.word + X86.signExtend32 disp.toUInt32, ?_, ?_⟩
            · cases base with
              | none => simp [evalAmode, hxv] at hbv1 ⊢; subst hbv1; rfl
              | some b0 => cases b0 <;> simp [evalAmode, hxv] at hbv1 ⊢ <;> simp [hbv1]
            · cases ob <;> simp [X86.MemAddr.eval, X86.Core.readReg, hvalI] at hbv ⊢ <;> rw [hbv]
      obtain ⟨addr, haddr, hmeval⟩ := hEval
      have hread : mem.read? .w64 addr = .ok vf := by
        simp only [X86.Arg.load, hmeval] at hld
        exact hld
      have hvalIn : (XArg.m ⟨base, idx, disp⟩).valIn ρ mem ctx .w64 = some vf := by
        unfold XArg.valIn
        change (evalAmode ρ ctx ⟨base, idx, disp⟩).bind (fun a => (mem.read? .w64 a).toOption) = some vf
        rw [haddr]; simp [hread, Except.toOption]
      exact ⟨va, vf, hva, hvalIn⟩

/-- Structural characterization of `demoteMulxInst`: either `i` is unchanged, or `i` is a
well-formed `mulxVRM .w64` rewritten to `mulM .w64` with the same operands. -/
private theorem demoteMulxInst_cases (i : Inst VReg) :
    demoteMulxInst i = i ∨
    ∃ lo hi factor a, (∀ k, factor ≠ .i k) ∧
      i = .op (X86.Op.mulxVRM .w64) [lo, hi] [factor, .r a] ∧
      demoteMulxInst i = .op (X86.Op.mulM .w64) [lo, hi] [factor, .r a] := by
  cases i with
  | op o defs args =>
      rcases defs with _ | ⟨lo, _ | ⟨hi, _ | _⟩⟩
      · exact .inl rfl
      · exact .inl rfl
      · rcases args with _ | ⟨factor, _ | ⟨arg2, _ | _⟩⟩
        · exact .inl rfl
        · exact .inl rfl
        · cases arg2 with
          | r a =>
              by_cases ho : o = X86.Op.mulxVRM .w64
              · subst ho
                cases factor with
                | i k => exact .inl rfl
                | r y => exact .inr ⟨lo, hi, .r y, a, by simp, rfl, rfl⟩
                | m am => exact .inr ⟨lo, hi, .m am, a, by simp, rfl, rfl⟩
              · exact .inl (by simp [demoteMulxInst, beq_false_of_ne ho])
          | m _ => exact .inl rfl
          | i _ => exact .inl rfl
        · cases arg2 <;> exact .inl rfl
      · exact .inl rfl
  | fused _ _ _ _ _ => exact .inl rfl
  | chain _ => exact .inl rfl
  | move _ _ => exact .inl rfl
  | zero _ => exact .inl rfl
  | vec16 _ _ _ _ => exact .inl rfl
  | vec _ => exact .inl rfl
  | call _ _ _ => exact .inl rfl
  | externCall _ _ _ => exact .inl rfl

/-- Replacing BMI2 `mulxVRM .w64` with x86-64-v1 `mulM .w64` preserves `Inst.exec` on every
non-stuck execution. -/
theorem demoteMulxInst_exec {ρ : Env} {mem : X86.Memory} {ctx : Word}
    {i : Inst VReg} {ρ' : Env} {mem' : X86.Memory}
    (h : i.exec ρ mem ctx = some (ρ', mem')) :
    (demoteMulxInst i).exec ρ mem ctx = some (ρ', mem') := by
  rcases demoteMulxInst_cases i with heq | ⟨lo, hi, factor, a, hfi, rfl, hdm⟩
  · rw [heq]; exact h
  · rw [hdm]
    have hb : bindRow (X86.Op.mulxVRM .w64) [lo, hi] [factor, .r a] =
        some [.output (X86.Table.regSlot .w64 .write) lo,
          .output (X86.Table.regSlot .w64 .write) hi,
          .input (X86.Table.rmSlot .w64 .read) factor,
          .fixedUse ⟨.rdx, .w64, .read⟩ a] := by
      cases factor <;> rfl
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ρ1, mem1, fl⟩, hbd, rfl, rfl⟩ := h
    obtain ⟨va, vf, ha, hf⟩ := execBound_mulx_operands hfi hbd
    have hmulx := exec_mulx (lo := lo) (hi := hi) hf hfi ha
    have humul := exec_umul (lo := lo) (hi := hi) hf hfi ha
    have heq : some (ρ1, mem1) =
        some ((ρ.insert lo (va * vf)).insert hi (UInt64.ofNat ((va.toNat * vf.toNat) / 2 ^ 64)), mem) := by
      rw [← hmulx]; simp [Inst.exec, hb, hbd]
    rw [humul, heq]

/-- `demoteMulxInst` preserves `Inst.execXmm` on every non-stuck execution. -/
theorem demoteMulxInst_execXmm {ρ : Env} {xmms : X86.Xmms} {mem : X86.Memory} {ctx : Word}
    {i : Inst VReg} {ρ' : Env} {xmms' : X86.Xmms} {mem' : X86.Memory}
    (h : i.execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    (demoteMulxInst i).execXmm ρ xmms mem ctx = some (ρ', xmms', mem') := by
  rcases demoteMulxInst_cases i with heq | ⟨lo, hi, factor, a, _, rfl, hdm⟩
  · rw [heq]; exact h
  · have hex : (Inst.op (X86.Op.mulxVRM .w64) [lo, hi] [factor, .r a]).exec ρ mem ctx =
        some (ρ', mem') ∧ xmms' = xmms := by
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρ1, mem1, fl⟩, hbd, rfl, rfl, rfl⟩ := h
      exact ⟨by simp [Inst.exec, hbs, hbd], rfl⟩
    obtain ⟨hex, hxm⟩ := hex
    rw [hxm]
    have h1 := demoteMulxInst_exec hex
    rw [hdm] at h1 ⊢
    exact Inst.execXmm_of_exec (xmms := xmms) h1

theorem demoteMulxInst_uses (i : Inst VReg) : (demoteMulxInst i).uses = i.uses := by
  rcases demoteMulxInst_cases i with heq | ⟨lo, hi, factor, a, _, rfl, hdm⟩
  · rw [heq]
  · rw [hdm]; rfl

theorem demoteMulxInst_defs (i : Inst VReg) : (demoteMulxInst i).defs = i.defs := by
  rcases demoteMulxInst_cases i with heq | ⟨lo, hi, factor, a, _, rfl, hdm⟩
  · rw [heq]
  · rw [hdm]; rfl

theorem readsOf_demoteMulx (is : List (Inst VReg)) :
    readsOf (is.map demoteMulxInst) = readsOf is := by
  simp [readsOf, List.flatMap_map, demoteMulxInst_uses]

theorem execSeq_demoteMulx {σ σ' : Env} {mem mem' : X86.Memory} {ctx : Word}
    {is : List (Inst VReg)} (h : execSeq σ mem ctx is = some (σ', mem')) :
    execSeq σ mem ctx (is.map demoteMulxInst) = some (σ', mem') := by
  induction is generalizing σ mem with
  | nil => exact h
  | cons i rest ih =>
      simp only [List.map_cons, execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨⟨σ1, mem1⟩, h1, h2⟩ := h
      exact ⟨(σ1, mem1), demoteMulxInst_exec h1, ih h2⟩

theorem demoteMulxInst_of_onlyBase {i : Inst VReg} (h : instAllowsIsa .base i = true) :
    demoteMulxInst i = i := by
  rcases demoteMulxInst_cases i with heq | ⟨lo, hi, factor, a, _, rfl, _⟩
  · exact heq
  · simp [instAllowsIsa, IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier,
      X86.Op.mulxVRM] at h

private theorem map_demoteMulx_of_onlyBase {is : List (Inst VReg)}
    (h : is.all (instAllowsIsa .base) = true) : is.map demoteMulxInst = is := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [demoteMulxInst_of_onlyBase h.1, ih h.2]

/-! ## 3. Portable x86-64-v1 (`Op.isBase`) admission theorems -/

private theorem movImm_onlyBase {x : VReg} {k : Word} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (h : movImm x k c st = .ok (is, st')) :
    is.all (instAllowsIsa .base) = true := by
  unfold movImm at h
  split at h
  · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl
  · split at h
    · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl
    · split at h
      · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl
      · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl

private theorem argReg_onlyBase {a : Lir.Arg} {c : Ctx} {st st' : St}
    {r : VReg} {pre : List (Inst VReg)} (h : argReg a c st = .ok ((r, pre), st')) :
    pre.all (instAllowsIsa .base) = true := by
  cases a with
  | v y =>
      simp only [argReg, pure, ReaderT.pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨_, rfl⟩, _⟩ := h; rfl
  | imm k =>
      simp only [argReg, materialize] at h
      rw [fresh_bind, bind_ok] at h
      obtain ⟨mis, st1, hm, h⟩ := h
      sel_simp [Option.some.injEq] at h
      obtain ⟨⟨_, rfl⟩, _⟩ := h
      exact movImm_onlyBase hm

/-- Every instruction emitted by `selectMulWideWith .base` uses strictly portable x86-64-v1 rows
(`Op.isBase = true`, zero BMI2 `mulx`). -/
theorem selectMulWideWith_base_onlyBase {i : Nat} {lo hi : VReg} {a b : Lir.Arg}
    {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : selectMulWideWith .base i lo hi a b c st = .ok (is, st')) :
    is.all (instAllowsIsa .base) = true := by
  have hfb : ∀ (st₀ : St),
      (do let (a', preA) ← argReg a; let (b', preB) ← argReg b; fire "limb.mulWide";
          return preA ++ preB ++ [Inst.op (X86.Op.mulM .w64) [lo, hi] [.r b', .r a']] : SelM _) c st₀ =
        .ok (is, st') →
      is.all (instAllowsIsa .base) = true := by
    intro st₀ hf
    rw [bind_ok] at hf; obtain ⟨⟨a', preA⟩, st1, h1, hf⟩ := hf
    rw [bind_ok] at hf; obtain ⟨⟨b', preB⟩, st2, h2, hf⟩ := hf
    sel_simp [Option.some.injEq] at hf; obtain ⟨rfl, _⟩ := hf
    simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
      IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, X86.Op.mulM]
  unfold selectMulWideWith at h
  simp only [IsaTarget.mulWideOp_base] at h
  cases a with
  | imm _ => sel_simp [Option.some.injEq] at h; exact hfb st h
  | v a' =>
      cases b with
      | imm _ => sel_simp [Option.some.injEq] at h; exact hfb st h
      | v b' =>
          sel_simp [Option.some.injEq] at h
          rw [bind_ok] at h; obtain ⟨m1?, st1, _, h⟩ := h
          cases m1? with
          | some m => sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl
          | none =>
              rw [bind_ok] at h; obtain ⟨m2?, st2, _, h⟩ := h
              cases m2? with
              | some m => sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl
              | none => exact hfb st2 h

/-- Every instruction emitted by `selectLimbWith .base` uses strictly portable x86-64-v1 rows
(`Op.isBase = true`, zero BMI2/ADX). -/
theorem selectLimbWith_base_onlyBase {i : Nat} {r1 r2 : VReg} {op : Lir.LimbOp}
    {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : selectLimbWith .base i r1 r2 op c st = .ok (is, st')) :
    is.all (instAllowsIsa .base) = true := by
  cases op with
  | mulWide64 a b => exact selectMulWideWith_base_onlyBase h
  | divWide64 hi lo d =>
      simp only [selectLimbWith, selectLimb] at h
      rw [bind_ok] at h; obtain ⟨⟨hi', preHi⟩, st1, h1, h⟩ := h
      rw [bind_ok] at h; obtain ⟨⟨lo', preLo⟩, st2, h2, h⟩ := h
      cases d with
      | v y =>
          sel_simp [Option.some.injEq] at h
          rw [bind_ok] at h; obtain ⟨m?, _, _, h⟩ := h
          cases m?
          · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, X86.Op.divM]
          · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, X86.Op.divM]
      | imm k =>
          sel_simp [Option.some.injEq] at h
          rw [bind_ok] at h; obtain ⟨⟨_, mis⟩, _, hm, h⟩ := h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
          simp only [materialize] at hm
          rw [fresh_bind, bind_ok] at hm; obtain ⟨mis', _, hm', hm⟩ := hm
          sel_simp [Option.some.injEq] at hm; obtain ⟨⟨_, rfl⟩, _⟩ := hm
          simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, movImm_onlyBase hm',
            instAllowsIsa, IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, X86.Op.divM]
  | addCarry64 a b cin =>
      simp only [selectLimbWith, selectLimb] at h
      cases cin with
      | imm k =>
          rw [bind_ok] at h; obtain ⟨⟨a', preA⟩, st1, h1, h⟩ := h
          by_cases hk : (k == 0) = true
          · simp only [hk, ↓reduceIte] at h
            cases hci : addCarryImm? b with
            | some pr =>
                simp only [hci] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
                simp [List.all_append, argReg_onlyBase h1, instAllowsIsa,
                  IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
            | none =>
                simp only [hci] at h
                rw [bind_ok] at h; obtain ⟨⟨b', preB⟩, st2, h2, h⟩ := h
                sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
                simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
                  IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
            rw [bind_ok] at h; obtain ⟨⟨b', preB⟩, st2, h2, h⟩ := h
            by_cases hne : (a' != r1) = true
            · simp only [hne, ↓reduceIte] at h
              sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
              simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
                IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, leaRow, row, X86.Op.setccM]
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
              rw [fresh_bind, fresh_bind] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
              simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
                IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, leaRow, row, X86.Op.setccM]
      | v c' =>
          by_cases hb0 : (b == .imm 0) = true
          · simp only [hb0, ↓reduceIte] at h
            rw [bind_ok] at h; obtain ⟨⟨a', preA⟩, st1, h1, h⟩ := h
            rw [fresh_bind] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
          · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
            rw [bind_ok] at h; obtain ⟨⟨a', preA⟩, st1, h1, h⟩ := h
            rw [bind_ok] at h; obtain ⟨⟨b', preB⟩, st2, h2, h⟩ := h
            rw [fresh_bind] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
  | subBorrow64 a b cin =>
      unfold selectLimbWith selectLimb at h
      cases cin with
      | imm k =>
          rw [bind_ok] at h; obtain ⟨⟨a', preA⟩, st1, h1, h⟩ := h
          rw [bind_ok] at h; obtain ⟨⟨b', preB⟩, st2, h2, h⟩ := h
          by_cases hk : (k == 0) = true
          · simp only [hk, ↓reduceIte] at h
            sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
            rw [fresh_bind] at h
            by_cases hne : (a' != r2 && b' != r2 && r1 != r2) = true
            · simp only [hne, ↓reduceIte] at h
              sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
              simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
                IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
              rw [fresh_bind, fresh_bind] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
              simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
                IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
      | v c' =>
          by_cases hb0 : (b == .imm 0) = true
          · simp only [hb0, ↓reduceIte] at h
            rw [bind_ok] at h; obtain ⟨⟨a', preA⟩, st1, h1, h⟩ := h
            rw [fresh_bind] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
          · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
            rw [bind_ok] at h; obtain ⟨⟨a', preA⟩, st1, h1, h⟩ := h
            rw [bind_ok] at h; obtain ⟨⟨b', preB⟩, st2, h2, h⟩ := h
            rw [fresh_bind] at h; sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
            simp [List.all_append, argReg_onlyBase h1, argReg_onlyBase h2, instAllowsIsa,
              IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row, X86.Op.setccM]
  | mulAddCarry64 a b acc carry =>
      unfold selectLimbWith at h
      by_cases h0 : (acc == .imm 0 && carry == .imm 0) = true
      · simp only [h0, ↓reduceIte] at h
        rw [fire_bind] at h; exact selectMulWideWith_base_onlyBase h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : (acc == .imm 0 || carry == .imm 0) = true
        · simp only [h1, ↓reduceIte] at h
          rw [bind_ok] at h; obtain ⟨⟨x', preX⟩, st1, hx, h⟩ := h
          rw [fresh_bind, fresh_bind, bind_ok] at h; obtain ⟨mulIs, st4, hm, h⟩ := h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
          simp [List.all_append, argReg_onlyBase hx, selectMulWideWith_base_onlyBase hm,
            instAllowsIsa, IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          rw [bind_ok] at h; obtain ⟨⟨acc', preAcc⟩, st1, hacc, h⟩ := h
          rw [bind_ok] at h; obtain ⟨⟨c', preC⟩, st2, hc, h⟩ := h
          rw [fresh_bind, fresh_bind, fresh_bind, fresh_bind, bind_ok] at h
          obtain ⟨mulIs, st7, hm, h⟩ := h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
          simp [List.all_append, argReg_onlyBase hacc, argReg_onlyBase hc,
            selectMulWideWith_base_onlyBase hm, instAllowsIsa, IsaTarget.allowsOp,
            IsaTarget.allowsTier, X86.Op.isaTier, row]

/-! ## 4. Direct statement-level correctness of `selectMulWideWith` / `selectLimbWith` / `selectStmtWith` -/

theorem selectMulWideWith_modern (i : Nat) (lo hi : VReg) (a b : Lir.Arg) :
    selectMulWideWith .modern i lo hi a b = selectMulWide i lo hi a b := rfl

theorem selectMulWideWith_avx512 (i : Nat) (lo hi : VReg) (a b : Lir.Arg) :
    selectMulWideWith .avx512 i lo hi a b = selectMulWide i lo hi a b := rfl

theorem selectLimbWith_modern (i : Nat) (r1 r2 : VReg) (op : Lir.LimbOp) :
    selectLimbWith .modern i r1 r2 op = selectLimb i r1 r2 op := by
  cases op <;> rfl

theorem selectLimbWith_avx512 (i : Nat) (r1 r2 : VReg) (op : Lir.LimbOp) :
    selectLimbWith .avx512 i r1 r2 op = selectLimb i r1 r2 op := by
  cases op <;> rfl

theorem selectShiftWith_base (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    selectShiftWith .base x o w a b = selectShift x o w a b := rfl

theorem selectRotateWith_base (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    selectRotateWith .base x o w a b = selectRotate x o w a b := rfl

theorem selectBinWith_base (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    selectBinWith .base i x o w a b = selectBin i x o w a b := by
  cases o <;> rfl

theorem selectBsr64With_base (x : VReg) (a : Lir.Arg) :
    selectBsr64With .base x a = selectBsr64 x a := rfl

theorem selectBsr64With_base_onlyBase {x : VReg} {a : Lir.Arg} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (h : selectBsr64With .base x a c st = .ok (is, st')) :
    ∀ inst ∈ is, instAllowsIsa .base inst = true := by
  rw [selectBsr64With_base] at h
  unfold selectBsr64 at h
  rw [bind_ok] at h
  obtain ⟨⟨a', pre⟩, st₁, h₁, h⟩ := h
  sel_simp [Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  intro inst hi
  rcases List.mem_append.1 hi with hpre | htail
  · exact List.all_eq_true.1 (argReg_onlyBase h₁) inst hpre
  · simp only [List.mem_singleton] at htail; subst htail
    simp [instAllowsIsa, IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row]

theorem selectLzcnt64With_base_onlyBase {x : VReg} {a : Lir.Arg} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (h : selectLzcnt64With .base x a c st = .ok (is, st')) :
    ∀ inst ∈ is, instAllowsIsa .base inst = true := by
  unfold selectLzcnt64With at h
  simp only [IsaTarget.allowsTier, Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_ok] at h
  obtain ⟨⟨a', pre⟩, st₁, h₁, h⟩ := h
  rw [fresh_bind] at h
  sel_simp [Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  intro inst hi
  rcases List.mem_append.1 hi with hpre | htail
  · exact List.all_eq_true.1 (argReg_onlyBase h₁) inst hpre
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;>
      simp [instAllowsIsa, IsaTarget.allowsOp, IsaTarget.allowsTier, X86.Op.isaTier, row]

theorem selectAssignWith_base (i : Nat) (x : VReg) (r : Lir.Rhs) :
    selectAssignWith .base i x r = selectAssign i x r := by
  cases r with
  | bin o w a b => exact selectBinWith_base i x o w a b
  | bsr64 a => exact selectBsr64With_base x a
  | _ => rfl

/-! ### Exact execution preservation of `upgradeBmi2Inst` -/

private theorem execBound_shiftMC_operands {op : X86.ShiftOp} {w : X86.Width}
    {ρ : Env} {mem : X86.Memory} {ctx : Word} {dst a c : VReg}
    {ρ' : Env} {mem' : X86.Memory} {fl : X86.ByteEval.Flags}
    (h : execBound [({ mn := op.mnemonic, w, form := .MC },
      [.tied (X86.Table.rmSlot w .readWrite) a dst,
       .fixedUse ⟨.rcx, .w8, .read⟩ c])] ρ mem ctx = some (ρ', mem', fl)) :
    ∃ va vc, ρ[a]? = some va ∧ ρ[c]? = some vc := by
  unfold execBound at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons,
    List.filterMap_nil, Bound.fixed?, List.foldlM_cons, List.foldlM_nil] at h
  obtain ⟨⟨margs, p⟩, hplace, vals, hvals, _⟩ := h
  unfold placePart at hplace
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    List.nil_append] at hplace
  obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, hb0, rfl, rfl⟩, rfl, rfl⟩ := hplace
  simp only [Placer.bounds, Placer.bound, Option.bind_eq_bind, pure] at hb0
  rw [Option.bind_eq_some_iff] at hb0
  obtain ⟨⟨_, pl1⟩, hst0, hb0⟩ := hb0
  rw [Option.bind_eq_some_iff] at hst0
  obtain ⟨⟨ra, pl0'⟩, hu, hst0⟩ := hst0
  simp only [Option.some.injEq, Prod.mk.injEq] at hst0
  obtain ⟨rfl, rfl⟩ := hst0
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hb0
  obtain ⟨rfl, rfl⟩ := hb0
  have haMem : (ra, a) ∈ pl0'.loads := by
    simp only [Placer.use, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨_, _⟩, _, rfl, rfl⟩ := hu
    exact List.mem_cons_self
  obtain ⟨vc, hvc, _⟩ := loadValue_mapM_mem hvals (r := .rcx) (x := c) (by simp)
  obtain ⟨va, hva, _⟩ := loadValue_mapM_mem hvals (r := ra) (x := a) (List.mem_cons_of_mem _ haMem)
  exact ⟨va, vc, hva, hvc⟩

private theorem execBound_rotateMI_operands {op : X86.RotateOp} {w : X86.Width}
    {ρ : Env} {mem : X86.Memory} {ctx : Word} {dst a : VReg} {s : Word}
    {ρ' : Env} {mem' : X86.Memory} {fl : X86.ByteEval.Flags}
    (h : execBound [({ mn := op.mnemonic, w, form := .MI },
      [.tied (X86.Table.rmSlot w .readWrite) a dst,
       .input (X86.Table.immSlot .imm8 w) (.i s)])] ρ mem ctx = some (ρ', mem', fl)) :
    ∃ va, ρ[a]? = some va := by
  unfold execBound at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons,
    List.filterMap_nil, Bound.fixed?, List.foldlM_cons, List.foldlM_nil] at h
  obtain ⟨⟨margs, p⟩, hplace, vals, hvals, _⟩ := h
  unfold placePart at hplace
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    List.nil_append] at hplace
  obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, hb0, rfl, rfl⟩, rfl, rfl⟩ := hplace
  simp only [Placer.bounds, Placer.bound, Option.bind_eq_bind, pure] at hb0
  rw [Option.bind_eq_some_iff] at hb0
  obtain ⟨⟨_, pl1⟩, hst0, hb0⟩ := hb0
  rw [Option.bind_eq_some_iff] at hst0
  obtain ⟨⟨ra, pl0'⟩, hu, hst0⟩ := hst0
  simp only [Option.some.injEq, Prod.mk.injEq] at hst0
  obtain ⟨rfl, rfl⟩ := hst0
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hb0
  obtain ⟨rfl, rfl⟩ := hb0
  have haMem : (ra, a) ∈ pl0'.loads := by
    simp only [Placer.use, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨_, _⟩, _, rfl, rfl⟩ := hu
    exact List.mem_cons_self
  obtain ⟨va, hva, _⟩ := loadValue_mapM_mem hvals (r := ra) (x := a) haMem
  exact ⟨va, hva⟩

/-- `upgradeBmi2Inst` preserves every non-stuck `Inst.exec` step identically. -/
theorem upgradeBmi2Inst_exec {ρ ρ' : Env} {mem mem' : X86.Memory} {ctx : Word} {inst : Inst VReg}
    (h : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    Inst.exec ρ mem ctx (upgradeBmi2Inst inst) = some (ρ', mem') := by
  have hMC : ∀ (sop : X86.ShiftOp) (w : X86.Width) (hw' : w = .w32 ∨ w = .w64) (dst a c : VReg),
      Inst.exec ρ mem ctx (.op { mn := sop.mnemonic, w, form := .MC } [dst] [.r a, .r c]) = some (ρ', mem') →
      Inst.exec ρ mem ctx (.op (match sop with | .shl => X86.Op.shlxRMV w | .shr => X86.Op.shrxRMV w | .sar => X86.Op.sarxRMV w) [dst] [.r a, .r c]) = some (ρ', mem') := by
    intro sop w hw' dst a c h0
    have hb : bindRow { mn := sop.mnemonic, w, form := .MC } [dst] [.r a, .r c] =
        some [.tied (X86.Table.rmSlot w .readWrite) a dst, .fixedUse ⟨.rcx, .w8, .read⟩ c] := by
      cases sop <;> rfl
    have hex : ∃ fl, execBound [({ mn := sop.mnemonic, w, form := .MC },
        [.tied (X86.Table.rmSlot w .readWrite) a dst, .fixedUse ⟨.rcx, .w8, .read⟩ c])] ρ mem ctx = some (ρ', mem', fl) := by
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨⟨ρ1, m1, fl⟩, he, rfl, rfl⟩ := h0
      exact ⟨fl, he⟩
    obtain ⟨_, hex⟩ := hex
    obtain ⟨va, vc, ha, hc⟩ := execBound_shiftMC_operands hex
    have h1 := exec_shiftC sop w (mem := mem) (ctx := ctx) (x := dst) ha hc
    rw [h0] at h1; injection h1 with h1
    rw [h1]
    exact exec_vexShift sop hw' ha hc
  have hMI : ∀ (rop : X86.RotateOp) (w : X86.Width) (hw' : w = .w32 ∨ w = .w64) (dst a : VReg) (s : Word)
      (hr0 : 0 < X86.shiftCount w s) (hrw : X86.shiftCount w s < w.bits),
      Inst.exec ρ mem ctx (.op { mn := rop.mnemonic, w, form := .MI } [dst] [.r a, .i s]) = some (ρ', mem') →
      Inst.exec ρ mem ctx (.op (X86.Op.rorxRMI8 w) [dst] [.r a, .i (UInt64.ofNat (match rop with | .ror => X86.shiftCount w s | .rol => w.bits - X86.shiftCount w s))]) = some (ρ', mem') := by
    intro rop w hw' dst a s hr0 hrw h0
    have hb : bindRow { mn := rop.mnemonic, w, form := .MI } [dst] [.r a, .i s] =
        some [.tied (X86.Table.rmSlot w .readWrite) a dst, .input (X86.Table.immSlot .imm8 w) (.i s)] := by
      cases rop <;> rfl
    have hex : ∃ fl, execBound [({ mn := rop.mnemonic, w, form := .MI },
        [.tied (X86.Table.rmSlot w .readWrite) a dst, .input (X86.Table.immSlot .imm8 w) (.i s)])] ρ mem ctx = some (ρ', mem', fl) := by
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨⟨ρ1, m1, fl⟩, he, rfl, rfl⟩ := h0
      exact ⟨fl, he⟩
    obtain ⟨_, hex⟩ := hex
    obtain ⟨va, ha⟩ := execBound_rotateMI_operands hex
    have h1 := exec_rotateI rop w (mem := mem) (ctx := ctx) (x := dst) s ha
    rw [h0] at h1; injection h1 with h1
    cases rop with
    | ror =>
        rw [h1, exec_rorx hw' (UInt64.ofNat (X86.shiftCount w s)) ha]
        congr 2; congr 1; unfold rotateResult
        rw [shiftCount_ofNat_lt hw' hrw]
    | rol =>
        rw [h1, exec_rorx hw' (UInt64.ofNat (w.bits - X86.shiftCount w s)) ha]
        congr 2; congr 1; unfold rotateResult
        rw [shiftCount_ofNat_lt hw' (by omega), ror_sub_eq_rol hw' va hr0 hrw]
  cases inst with
  | op o defs args =>
      cases defs with
      | nil => exact h
      | cons dst restD =>
          cases restD with
          | cons _ _ => exact h
          | nil =>
              cases args with
              | nil => exact h
              | cons arg0 restA =>
                  cases arg0 with
                  | m _ => exact h
                  | i _ => exact h
                  | r a =>
                      cases restA with
                      | nil => exact h
                      | cons arg1 restA2 =>
                          cases restA2 with
                          | cons _ _ => simpa [upgradeBmi2Inst] using h
                          | nil =>
                              cases arg1 with
                              | m _ => exact h
                              | r c =>
                                  unfold upgradeBmi2Inst
                                  by_cases hw : (o.w == .w32 || o.w == .w64) = true
                                  · simp only [hw, ↓reduceIte]
                                    have hw' : o.w = .w32 ∨ o.w = .w64 := by
                                      simpa [Bool.or_eq_true, beq_iff_eq] using hw
                                    by_cases hshl : (o == row .shl o.w .MC) = true
                                    · simp only [hshl, ↓reduceIte]
                                      have ho : o = { mn := X86.ShiftOp.shl.mnemonic, w := o.w, form := .MC } := by
                                        simpa [row, X86.ShiftOp.mnemonic] using beq_iff_eq.mp hshl
                                      rw [ho] at h; exact hMC .shl o.w hw' dst a c h
                                    · simp only [hshl, Bool.false_eq_true, ↓reduceIte]
                                      by_cases hshr : (o == row .shr o.w .MC) = true
                                      · simp only [hshr, ↓reduceIte]
                                        have ho : o = { mn := X86.ShiftOp.shr.mnemonic, w := o.w, form := .MC } := by
                                          simpa [row, X86.ShiftOp.mnemonic] using beq_iff_eq.mp hshr
                                        rw [ho] at h; exact hMC .shr o.w hw' dst a c h
                                      · simp only [hshr, Bool.false_eq_true, ↓reduceIte]
                                        by_cases hsar : (o == row .sar o.w .MC) = true
                                        · simp only [hsar, ↓reduceIte]
                                          have ho : o = { mn := X86.ShiftOp.sar.mnemonic, w := o.w, form := .MC } := by
                                            simpa [row, X86.ShiftOp.mnemonic] using beq_iff_eq.mp hsar
                                          rw [ho] at h; exact hMC .sar o.w hw' dst a c h
                                        · simp only [hsar, Bool.false_eq_true, ↓reduceIte]; exact h
                                  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact h
                              | i s =>
                                  unfold upgradeBmi2Inst
                                  by_cases hw : (o.w == .w32 || o.w == .w64) = true
                                  · simp only [hw, ↓reduceIte]
                                    have hw' : o.w = .w32 ∨ o.w = .w64 := by
                                      simpa [Bool.or_eq_true, beq_iff_eq] using hw
                                    by_cases hr : (decide (0 < X86.shiftCount o.w s) && decide (X86.shiftCount o.w s < o.w.bits)) = true
                                    · simp only [hr, ↓reduceIte]
                                      have hr0 : 0 < X86.shiftCount o.w s := by simpa using (Bool.and_eq_true _ _ |>.mp hr).1
                                      have hrw : X86.shiftCount o.w s < o.w.bits := by simpa using (Bool.and_eq_true _ _ |>.mp hr).2
                                      by_cases hror : (o == row .ror o.w .MI) = true
                                      · simp only [hror, ↓reduceIte]
                                        have ho : o = { mn := X86.RotateOp.ror.mnemonic, w := o.w, form := .MI } := by
                                          simpa [row, X86.RotateOp.mnemonic] using beq_iff_eq.mp hror
                                        rw [ho] at h; exact hMI .ror o.w hw' dst a s hr0 hrw h
                                      · simp only [hror, Bool.false_eq_true, ↓reduceIte]
                                        by_cases hrol : (o == row .rol o.w .MI) = true
                                        · simp only [hrol, ↓reduceIte]
                                          have ho : o = { mn := X86.RotateOp.rol.mnemonic, w := o.w, form := .MI } := by
                                            simpa [row, X86.RotateOp.mnemonic] using beq_iff_eq.mp hrol
                                          rw [ho] at h; exact hMI .rol o.w hw' dst a s hr0 hrw h
                                        · simp only [hrol, Bool.false_eq_true, ↓reduceIte]; exact h
                                    · simp only [hr, Bool.false_eq_true, ↓reduceIte]; exact h
                                  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact h
  | fused _ _ _ _ _ => exact h
  | chain _ => exact h
  | move _ _ => exact h
  | zero _ => exact h
  | vec16 _ _ _ _ => exact h
  | vec _ => exact h
  | call _ _ _ => exact h
  | externCall _ _ _ => exact h

private theorem upgradeBmi2Inst_is_op (o : X86.Op) (defs : List VReg) (args : List (XArg VReg)) :
    ∃ o' args', upgradeBmi2Inst (.op o defs args) = .op o' defs args' := by
  cases defs with
  | nil => exact ⟨o, args, rfl⟩
  | cons dst restD =>
      cases restD with
      | cons _ _ => exact ⟨o, args, rfl⟩
      | nil =>
          cases args with
          | nil => exact ⟨o, [], rfl⟩
          | cons a0 restA =>
              cases a0 with
              | m _ => exact ⟨o, _ :: restA, rfl⟩
              | i _ => exact ⟨o, _ :: restA, rfl⟩
              | r a =>
                  cases restA with
                  | nil => exact ⟨o, [.r a], rfl⟩
                  | cons a1 restA2 =>
                      cases restA2 with
                      | cons h2 t2 => exact ⟨o, .r a :: a1 :: h2 :: t2, by simp [upgradeBmi2Inst]⟩
                      | nil =>
                          cases a1 with
                          | m m1 => exact ⟨o, [.r a, .m m1], rfl⟩
                          | r c =>
                              unfold upgradeBmi2Inst
                              by_cases h1 : (o.w == .w32 || o.w == .w64) = true
                              · simp only [h1, ↓reduceIte]
                                by_cases h2 : (o == row .shl o.w .MC) = true
                                · simp only [h2, ↓reduceIte]; exact ⟨_, _, rfl⟩
                                · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                                  by_cases h3 : (o == row .shr o.w .MC) = true
                                  · simp only [h3, ↓reduceIte]; exact ⟨_, _, rfl⟩
                                  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                                    by_cases h4 : (o == row .sar o.w .MC) = true
                                    · simp only [h4, ↓reduceIte]; exact ⟨_, _, rfl⟩
                                    · simp only [h4, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
                              · simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
                          | i s =>
                              unfold upgradeBmi2Inst
                              by_cases h1 : (o.w == .w32 || o.w == .w64) = true
                              · simp only [h1, ↓reduceIte]
                                by_cases h2 : (decide (0 < X86.shiftCount o.w s) && decide (X86.shiftCount o.w s < o.w.bits)) = true
                                · simp only [h2, ↓reduceIte]
                                  by_cases h3 : (o == row .ror o.w .MI) = true
                                  · simp only [h3, ↓reduceIte]; exact ⟨_, _, rfl⟩
                                  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                                    by_cases h4 : (o == row .rol o.w .MI) = true
                                    · simp only [h4, ↓reduceIte]; exact ⟨_, _, rfl⟩
                                    · simp only [h4, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
                                · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
                              · simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩

theorem upgradeBmi2Inst_execXmm {ρ ρ' : Env} {xmms xmms' : X86.Xmms}
    {mem mem' : X86.Memory} {ctx : Word} {inst : Inst VReg}
    (h : inst.execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    (upgradeBmi2Inst inst).execXmm ρ xmms mem ctx = some (ρ', xmms', mem') := by
  cases inst with
  | op o defs args =>
      obtain ⟨o', args', hEq⟩ := upgradeBmi2Inst_is_op o defs args
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨bs, hbs, ⟨ρ1, mem1, fl1⟩, hex, heq⟩ := h
      cases heq
      have he : Inst.exec ρ mem ctx (.op o defs args) = some (ρ1, mem1) := by
        simp [Inst.exec, hbs, hex]
      have he' := upgradeBmi2Inst_exec he
      rw [hEq] at he' ⊢
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at he'
      obtain ⟨bs', hbs', ⟨ρ2, mem2, fl2⟩, hex', heq'⟩ := he'
      cases heq'
      simp [Inst.execXmm, hbs', hex']
  | fused _ _ _ _ _ => exact h
  | chain _ => exact h
  | move _ _ => exact h
  | zero _ => exact h
  | vec16 _ _ _ _ => exact h
  | vec _ => exact h
  | call _ _ _ => exact h
  | externCall _ _ _ => exact h

private theorem execSeq_upgradeBmi2 {ρ ρ' : Env} {mem mem' : X86.Memory} {ctx : Word}
    {is : List (Inst VReg)} (h : execSeq ρ mem ctx is = some (ρ', mem')) :
    execSeq ρ mem ctx (is.map upgradeBmi2Inst) = some (ρ', mem') := by
  induction is generalizing ρ mem with
  | nil => exact h
  | cons hd tl ih =>
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, mem1⟩, h1, h2⟩ := h
      simp only [List.map_cons, execSeq, Option.bind_eq_bind, upgradeBmi2Inst_exec h1]
      exact ih h2

private theorem upgradeBmi2Inst_uses (inst : Inst VReg) :
    (upgradeBmi2Inst inst).uses = inst.uses := by
  cases inst with
  | op o defs args =>
      cases defs with
      | nil => rfl
      | cons dst restD =>
          cases restD with
          | cons _ _ => rfl
          | nil =>
              cases args with
              | nil => rfl
              | cons a0 restA =>
                  cases a0 with
                  | m _ => rfl
                  | i _ => rfl
                  | r a =>
                      cases restA with
                      | nil => rfl
                      | cons a1 restA2 =>
                          cases restA2 with
                          | cons _ _ => simp [upgradeBmi2Inst]
                          | nil =>
                              cases a1 with
                              | m _ => rfl
                              | r c =>
                                  unfold upgradeBmi2Inst
                                  by_cases h1 : (o.w == .w32 || o.w == .w64) = true
                                  · simp only [h1, ↓reduceIte]
                                    by_cases h2 : (o == row .shl o.w .MC) = true
                                    · simp only [h2, ↓reduceIte]; rfl
                                    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                                      by_cases h3 : (o == row .shr o.w .MC) = true
                                      · simp only [h3, ↓reduceIte]; rfl
                                      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                                        by_cases h4 : (o == row .sar o.w .MC) = true
                                        · simp only [h4, ↓reduceIte]; rfl
                                        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                              | i s =>
                                  unfold upgradeBmi2Inst
                                  by_cases h1 : (o.w == .w32 || o.w == .w64) = true
                                  · simp only [h1, ↓reduceIte]
                                    by_cases h2 : (decide (0 < X86.shiftCount o.w s) && decide (X86.shiftCount o.w s < o.w.bits)) = true
                                    · simp only [h2, ↓reduceIte]
                                      by_cases h3 : (o == row .ror o.w .MI) = true
                                      · simp only [h3, ↓reduceIte]; rfl
                                      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                                        by_cases h4 : (o == row .rol o.w .MI) = true
                                        · simp only [h4, ↓reduceIte]; rfl
                                        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                                    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
  | fused _ _ _ _ _ => rfl
  | chain _ => rfl
  | move _ _ => rfl
  | zero _ => rfl
  | vec16 _ _ _ _ => rfl
  | vec _ => rfl
  | call _ _ _ => rfl
  | externCall _ _ _ => rfl

private theorem readsOf_upgradeBmi2 (is : List (Inst VReg)) :
    readsOf (is.map upgradeBmi2Inst) = readsOf is := by
  induction is with
  | nil => rfl
  | cons hd tl ih =>
      simp only [readsOf, List.map_cons, List.flatMap_cons, upgradeBmi2Inst_uses]
      exact congrArg (_ ++ ·) ih

private theorem map_upgradeBmi2_id_of_noShiftRot {is : List (Inst VReg)}
    (h : ∀ i ∈ is, upgradeBmi2Inst i = i) : is.map upgradeBmi2Inst = is := by
  induction is with
  | nil => rfl
  | cons hd tl ih =>
      simp [h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem movImm_noUpgrade {x : VReg} {k : Word} {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : movImm x k c st = .ok (is, st')) : ∀ i ∈ is, upgradeBmi2Inst i = i := by
  unfold movImm at h
  split at h
  · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
    intro i hi; simp at hi; subst hi; rfl
  · split at h
    · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
      intro i hi; simp at hi; subst hi; rfl
    · split at h
      · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
        intro i hi; simp at hi; subst hi; rfl
      · sel_simp [Option.some.injEq] at h; obtain ⟨rfl, _⟩ := h
        intro i hi; simp at hi; subst hi; rfl

private theorem argReg_noUpgrade {a : Lir.Arg} {c : Ctx} {st st' : St} {v : VReg} {is : List (Inst VReg)}
    (h : argReg a c st = .ok ((v, is), st')) : ∀ i ∈ is, upgradeBmi2Inst i = i := by
  cases a with
  | v _ => simp [argReg, pure] at h; obtain ⟨⟨_, rfl⟩, _⟩ := h; simp
  | imm k =>
      simp only [argReg, materialize] at h
      rw [fresh_bind, bind_ok] at h
      obtain ⟨pre, st1, hm, h⟩ := h
      simp [pure] at h; obtain ⟨⟨_, rfl⟩, _⟩ := h
      exact movImm_noUpgrade hm

private theorem ext_same_nc {c : Ctx} {st st0 st' : St}
    (hnext : st0.next = st'.next) (hcons : st0.consumed = st'.consumed)
    (he : Ext c st st0) : Ext c st st' :=
  ⟨hnext ▸ he.next, hcons ▸ he.consumed⟩

private theorem pend_same_nc {c : Ctx} {st st0 st' : St} {ρ : Env} {mem : X86.Memory} {ctx : Word}
    (hcons : st0.consumed = st'.consumed)
    (hp : Pend c st st' ρ mem ctx) : Pend c st st0 ρ mem ctx := by
  simpa [Pend, hcons] using hp

private theorem stmtOk_upgrade {c : Ctx} {st st0 st' : St} {s : Lir.Stmt} {is0 : List (Inst VReg)}
    (hnext : st0.next = st'.next) (hcons : st0.consumed = st'.consumed)
    (hok : StmtOkK c st st0 s is0) : StmtOkK c st st' s (is0.map upgradeBmi2Inst) := by
  refine ⟨ext_same_nc hnext hcons hok.1, fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hk hag => ?_⟩
  rw [readsOf_upgradeBmi2] at hag
  obtain ⟨σ', he, hres⟩ := hok.2 N ρ σ ρ' mem mem' ctx hcl hN hu hd hx (pend_same_nc hcons hp) hk hag
  exact ⟨σ', execSeq_upgradeBmi2 he, hres⟩

theorem selectShiftWith_modern_ok {i : Nat} {x : VReg} {o : Lir.BinOp} {w : X86.Width}
    {a b : Lir.Arg} {c : Ctx} {st st' : St} {is : List (Inst VReg)} (hi : c.pos = i)
    (ho : o = .shl ∨ o = .shr ∨ o = .sar)
    (h : selectShiftWith .modern x o w a b c st = .ok (is, st')) :
    StmtOkK c st st' (.assign x (.bin o w a b)) is := by
  have hbase : ∀ is0 st0, selectShift x o w a b c st = .ok (is0, st0) →
      StmtOkK c st st0 (.assign x (.bin o w a b)) is0 := fun is0 st0 h0 => by
    have hbin : selectStmt i (.assign x (.bin o w a b)) c st = .ok (is0, st0) := by
      rcases ho with rfl | rfl | rfl <;> exact h0
    exact selectStmt_ok hi rfl hbin
  unfold selectShiftWith at h
  by_cases hw : (w == .w32 || w == .w64) = true
  · simp only [IsaTarget.allowsBmi2, Bool.true_and, hw, ↓reduceIte] at h
    cases b with
    | imm k => exact hbase is st' h
    | v cv =>
        rw [bind_ok] at h; obtain ⟨⟨a', pre⟩, st1, ha, h⟩ := h
        sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have hw' : w = .w32 ∨ w = .w64 := by simpa [Bool.or_eq_true, beq_iff_eq] using hw
        have hnn : narrowWidth w = false := by rcases hw' with rfl | rfl <;> rfl
        have h0 : selectShift x o w a (.v cv) c st =
            .ok (pre ++ [.op (row (shiftMnemonic o) w .MC) [x] [.r a', .r cv]], fireSt "shift.cl" st1) := by
          unfold selectShift
          cases a with
          | v y =>
              dsimp only; rw [useCount_bind, pure_bind, read_bind, bind_ok]; refine ⟨(a', pre), st1, ha, ?_⟩
              simp only [extWidth, hnn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, narrowed]
              rw [pure_bind, fire_bind]; rfl
          | imm ka =>
              dsimp only; rw [pure_bind, read_bind, bind_ok]; refine ⟨(a', pre), st1, ha, ?_⟩
              simp only [extWidth, hnn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, narrowed]
              rw [pure_bind, fire_bind]; rfl
        have hmap : pre ++ [Inst.op (bmi2ShiftOp o w) [x] [.r a', .r cv]] =
            (pre ++ [Inst.op (row (shiftMnemonic o) w .MC) [x] [.r a', .r cv]]).map upgradeBmi2Inst := by
          simp only [List.map_append, map_upgradeBmi2_id_of_noShiftRot (argReg_noUpgrade ha), List.map_cons, List.map_nil]
          congr 1; congr 1
          rcases ho with rfl | rfl | rfl <;> rcases hw' with rfl | rfl <;> rfl
        rw [hmap]
        exact stmtOk_upgrade (st0 := fireSt "shift.cl" st1) (by simp) (by simp) (hbase _ _ h0)
  · have hwf : (w == .w32 || w == .w64) = false := Bool.eq_false_iff.mpr hw
    simp only [IsaTarget.allowsBmi2, hwf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    exact hbase is st' h

theorem selectRotateWith_modern_ok {i : Nat} {x : VReg} {o : Lir.BinOp} {w : X86.Width}
    {a b : Lir.Arg} {c : Ctx} {st st' : St} {is : List (Inst VReg)} (hi : c.pos = i)
    (ho : o = .rol ∨ o = .ror)
    (h : selectRotateWith .modern x o w a b c st = .ok (is, st')) :
    StmtOkK c st st' (.assign x (.bin o w a b)) is := by
  have hbase : ∀ is0 st0, selectRotate x o w a b c st = .ok (is0, st0) →
      StmtOkK c st st0 (.assign x (.bin o w a b)) is0 := fun is0 st0 h0 => by
    have hbin : selectStmt i (.assign x (.bin o w a b)) c st = .ok (is0, st0) := by
      rcases ho with rfl | rfl <;> exact h0
    exact selectStmt_ok hi rfl hbin
  unfold selectRotateWith at h
  by_cases hw : (w == .w32 || w == .w64) = true
  · simp only [IsaTarget.allowsBmi2, Bool.true_and, hw, ↓reduceIte] at h
    have hw' : w = .w32 ∨ w = .w64 := by simpa [Bool.or_eq_true, beq_iff_eq] using hw
    have hnn : narrowWidth w = false := by rcases hw' with rfl | rfl <;> rfl
    cases b with
    | v cv => exact hbase is st' h
    | imm k =>
        rw [bind_ok] at h; obtain ⟨⟨a', pre⟩, st1, ha, h⟩ := h
        by_cases hr0 : (((k &&& Lir.shiftMask w).toNat % w.bits) == 0) = true
        · simp only [hr0, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have h0 : selectRotate x o w a (.imm k) c st = .ok (pre ++ truncTo w x a', fireSt "rotate.zero" st1) := by
            unfold selectRotate; rw [bind_ok]; refine ⟨(a', pre), st1, ha, ?_⟩
            simp only [hr0, ↓reduceIte]
            rw [fire_bind]; rfl
          exact hbase _ _ h0
        · have hr0f : (((k &&& Lir.shiftMask w).toNat % w.bits) == 0) = false := Bool.eq_false_iff.mpr hr0
          simp only [hr0f, Bool.false_eq_true, ↓reduceIte] at h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have h0 : selectRotate x o w a (.imm k) c st =
              .ok (pre ++ [.op (row (rotateMnemonic o) w .MI) [x] [.r a', .i (UInt64.ofNat ((k &&& Lir.shiftMask w).toNat % w.bits))]], fireSt "rotate.imm" st1) := by
            unfold selectRotate; rw [bind_ok]; refine ⟨(a', pre), st1, ha, ?_⟩
            simp only [hr0f, Bool.false_eq_true, ↓reduceIte, hnn, narrowed]
            rw [pure_bind, fire_bind]; rfl
          have hrPos : 0 < (k &&& Lir.shiftMask w).toNat % w.bits :=
            Nat.pos_of_ne_zero (fun h0' => by rw [h0'] at hr0f; simp at hr0f)
          have hrLt : (k &&& Lir.shiftMask w).toNat % w.bits < w.bits := Nat.mod_lt _ (by rcases hw' with rfl | rfl <;> decide)
          have hsc : X86.shiftCount w (UInt64.ofNat ((k &&& Lir.shiftMask w).toNat % w.bits)) = (k &&& Lir.shiftMask w).toNat % w.bits :=
            shiftCount_ofNat_lt hw' hrLt
          have hmap : pre ++ [Inst.op (X86.Op.rorxRMI8 w) [x] [.r a', .i (UInt64.ofNat (if o == .rol then w.bits - (k &&& Lir.shiftMask w).toNat % w.bits else (k &&& Lir.shiftMask w).toNat % w.bits))]] =
              (pre ++ [Inst.op (row (rotateMnemonic o) w .MI) [x] [.r a', .i (UInt64.ofNat ((k &&& Lir.shiftMask w).toNat % w.bits))]]).map upgradeBmi2Inst := by
            simp only [List.map_append, map_upgradeBmi2_id_of_noShiftRot (argReg_noUpgrade ha), List.map_cons, List.map_nil]
            congr 1; congr 1
            rcases ho with rfl | rfl <;> rcases hw' with rfl | rfl <;>
              simp only [upgradeBmi2Inst, rotateMnemonic, row, hsc, hrPos, hrLt,
                decide_true, Bool.and_self, beq_self_eq_true, Bool.or_true, Bool.true_or,
                ↓reduceIte]
              <;> rfl
          rw [hmap]
          exact stmtOk_upgrade (st0 := fireSt "rotate.imm" st1) (by simp) (by simp) (hbase _ _ h0)
  · have hwf : (w == .w32 || w == .w64) = false := Bool.eq_false_iff.mpr hw
    simp only [IsaTarget.allowsBmi2, hwf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    exact hbase is st' h

theorem selectMulWideWith_base_eq_demote {i : Nat} {lo hi : VReg} {a b : Lir.Arg}
    {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : selectMulWideWith .base i lo hi a b c st = .ok (is, st')) :
    ∃ isV3, selectMulWide i lo hi a b c st = .ok (isV3, st') ∧
      is = isV3.map demoteMulxInst := by
  have hfb : ∀ (st₀ : St),
      (do let (a', preA) ← argReg a; let (b', preB) ← argReg b; fire "limb.mulWide";
          return preA ++ preB ++ [Inst.op (X86.Op.mulM .w64) [lo, hi] [.r b', .r a']] : SelM _) c st₀ =
        .ok (is, st') →
      ∃ isV3,
        (do let (a', preA) ← argReg a; let (b', preB) ← argReg b; fire "limb.mulWide";
            return preA ++ preB ++ [Inst.op (X86.Op.mulxVRM .w64) [lo, hi] [.r b', .r a']] : SelM _) c st₀ =
          .ok (isV3, st') ∧ is = isV3.map demoteMulxInst := by
    intro st₀ hf
    rw [bind_ok] at hf; obtain ⟨⟨a', preA⟩, st₁, h₁, hf⟩ := hf
    rw [bind_ok] at hf; obtain ⟨⟨b', preB⟩, st₂, h₂, hf⟩ := hf
    sel_simp [Option.some.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    refine ⟨preA ++ preB ++ [.op (X86.Op.mulxVRM .w64) [lo, hi] [.r b', .r a']], ?_, ?_⟩
    · rw [bind_ok]; refine ⟨(a', preA), st₁, h₁, ?_⟩
      dsimp only
      rw [bind_ok]; refine ⟨(b', preB), st₂, h₂, ?_⟩
      dsimp only; rw [fire_bind]; rfl
    · simp [List.map_append, map_demoteMulx_of_onlyBase (argReg_onlyBase h₁),
        map_demoteMulx_of_onlyBase (argReg_onlyBase h₂), demoteMulxInst]
  unfold selectMulWideWith at h
  unfold selectMulWide
  simp only [IsaTarget.mulWideOp_base] at h
  cases a with
  | imm ka => sel_simp [Option.some.injEq] at h; exact hfb st h
  | v a' =>
      cases b with
      | imm kb => sel_simp [Option.some.injEq] at h; exact hfb st h
      | v b' =>
          sel_simp [Option.some.injEq] at h
          rw [bind_ok] at h
          obtain ⟨m1?, st1, h1, h⟩ := h
          cases m1? with
          | some m =>
              sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              refine ⟨[.op (X86.Op.mulxVRM .w64) [lo, hi] [.m m, .r a']], ?_, ?_⟩
              · dsimp only; rw [bind_ok]; exact ⟨some m, st1, h1, by dsimp only; rw [fire_bind]; rfl⟩
              · simp [demoteMulxInst]
          | none =>
              rw [bind_ok] at h
              obtain ⟨m2?, st2, h2, h⟩ := h
              cases m2? with
              | some m =>
                  sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  refine ⟨[.op (X86.Op.mulxVRM .w64) [lo, hi] [.m m, .r b']], ?_, ?_⟩
                  · dsimp only; rw [bind_ok]; exact ⟨none, st1, h1, by dsimp only; rw [bind_ok]; exact ⟨some m, st2, h2, by dsimp only; rw [fire_bind]; rfl⟩⟩
                  · simp [demoteMulxInst]
              | none =>
                  obtain ⟨isV3, hV3, rfl⟩ := hfb st2 h
                  refine ⟨isV3, ?_, rfl⟩
                  dsimp only; rw [bind_ok]; exact ⟨none, st1, h1, by dsimp only; rw [bind_ok]; exact ⟨none, st2, h2, hV3⟩⟩

theorem selectLimbWith_base_eq_demote {i : Nat} {r1 r2 : VReg} {op : Lir.LimbOp}
    {c : Ctx} {st st' : St} {is : List (Inst VReg)}
    (h : selectLimbWith .base i r1 r2 op c st = .ok (is, st')) :
    ∃ isV3, selectLimb i r1 r2 op c st = .ok (isV3, st') ∧
      is = isV3.map demoteMulxInst := by
  cases op with
  | mulWide64 a b => exact selectMulWideWith_base_eq_demote h
  | divWide64 hi lo d =>
      exact ⟨is, h, (map_demoteMulx_of_onlyBase (selectLimbWith_base_onlyBase h)).symm⟩
  | addCarry64 a b cin =>
      exact ⟨is, h, (map_demoteMulx_of_onlyBase (selectLimbWith_base_onlyBase h)).symm⟩
  | subBorrow64 a b cin =>
      exact ⟨is, h, (map_demoteMulx_of_onlyBase (selectLimbWith_base_onlyBase h)).symm⟩
  | mulAddCarry64 a b acc carry =>
      unfold selectLimbWith at h
      unfold selectLimb
      by_cases h0 : (acc == .imm 0 && carry == .imm 0) = true
      · simp only [h0, ↓reduceIte] at h ⊢
        rw [fire_bind] at h ⊢
        exact selectMulWideWith_base_eq_demote h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h1 : (acc == .imm 0 || carry == .imm 0) = true
        · simp only [h1, ↓reduceIte] at h ⊢
          rw [bind_ok] at h; obtain ⟨⟨x', preX⟩, st1, hx, h⟩ := h
          rw [fresh_bind, fresh_bind, bind_ok] at h
          obtain ⟨mulIs, st4, hm, h⟩ := h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨mulV3, hmV3, rfl⟩ := selectMulWideWith_base_eq_demote hm
          let tailInst : Inst VReg :=
            Inst.chain [(row .add .w64 .MR, [r1], [.r st1.next, .r x']),
              (row .adc .w64 .MI8, [r2], [.r (st1.next + 1), .i 0])]
          refine ⟨preX ++ mulV3 ++ [tailInst], ?_, ?_⟩
          · rw [bind_ok]; refine ⟨(x', preX), st1, hx, ?_⟩
            rw [fresh_bind, fresh_bind, bind_ok]
            refine ⟨mulV3, st4, hmV3, ?_⟩
            rw [fire_bind]; rfl
          · simp [tailInst, List.map_append, map_demoteMulx_of_onlyBase (argReg_onlyBase hx), demoteMulxInst]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [bind_ok] at h; obtain ⟨⟨acc', preAcc⟩, st1, hacc, h⟩ := h
          rw [bind_ok] at h; obtain ⟨⟨c', preC⟩, st2, hc, h⟩ := h
          rw [fresh_bind, fresh_bind, fresh_bind, fresh_bind, bind_ok] at h
          obtain ⟨mulIs, st7, hm, h⟩ := h
          sel_simp [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨mulV3, hmV3, rfl⟩ := selectMulWideWith_base_eq_demote hm
          let tail1 : Inst VReg :=
            Inst.chain [(row .add .w64 .MR, [st2.next + 1 + 1], [.r st2.next, .r acc']),
              (row .adc .w64 .MI8, [st2.next + 1 + 1 + 1], [.r (st2.next + 1), .i 0])]
          let tail2 : Inst VReg :=
            Inst.chain [(row .add .w64 .MR, [r1], [.r (st2.next + 1 + 1), .r c']),
              (row .adc .w64 .MI8, [r2], [.r (st2.next + 1 + 1 + 1), .i 0])]
          refine ⟨preAcc ++ preC ++ mulV3 ++ [tail1, tail2], ?_, ?_⟩
          · rw [bind_ok]; refine ⟨(acc', preAcc), st1, hacc, ?_⟩
            rw [bind_ok]; refine ⟨(c', preC), st2, hc, ?_⟩
            rw [fresh_bind, fresh_bind, fresh_bind, fresh_bind, bind_ok]
            refine ⟨mulV3, st7, hmV3, ?_⟩
            rw [fire_bind]; rfl
          · simp [tail1, tail2, List.map_append, map_demoteMulx_of_onlyBase (argReg_onlyBase hacc),
              map_demoteMulx_of_onlyBase (argReg_onlyBase hc), demoteMulxInst]

/-- **ISA-gated statement selection soundness**: for every `isa : IsaTarget`,
every non-call statement selected by `selectStmtWith isa` satisfies `StmtOkK`. -/
theorem selectStmtWith_ok (isa : IsaTarget) {i : Nat} {s : Lir.Stmt} {c : Ctx} {st st' : St}
    {is : List (Inst VReg)} (hi : c.pos = i) (hs : s.isCall = false)
    (h : selectStmtWith isa i s c st = .ok (is, st')) : StmtOkK c st st' s is := by
  have hmodern : ∀ h' : selectStmtWith .modern i s c st = .ok (is, st'), StmtOkK c st st' s is := by
    intro h'
    cases s with
    | limb r1 r2 op =>
        have h'' : selectLimb i r1 r2 op c st = .ok (is, st') := by
          simpa [selectStmtWith, selectLimbWith_modern] using h'
        exact selectStmt_ok (s := .limb r1 r2 op) hi rfl h''
    | assign x r =>
        cases r with
        | bin o w a b =>
            cases o with
            | shl => exact selectShiftWith_modern_ok hi (.inl rfl) h'
            | shr => exact selectShiftWith_modern_ok hi (.inr (.inl rfl)) h'
            | sar => exact selectShiftWith_modern_ok hi (.inr (.inr rfl)) h'
            | rol => exact selectRotateWith_modern_ok hi (.inl rfl) h'
            | ror => exact selectRotateWith_modern_ok hi (.inr rfl) h'
            | add | sub | mul | and | or | xor | udiv | urem =>
                exact selectStmt_ok (s := .assign x (.bin _ w a b)) hi rfl h'
        | bsr64 a =>
            exact (selectBsr64With_ok .modern h').known.stmt
        | _ => exact selectStmt_ok hi hs h'
    | store _ _ _ => exact selectStmt_ok hi hs h'
    | call _ _ _ => simp [Lir.Stmt.isCall] at hs
  cases isa with
  | modern => exact hmodern h
  | avx512 =>
      have heq : selectStmtWith .avx512 i s = selectStmtWith .modern i s := by
        cases s with
        | assign x r =>
            cases r with
            | bin o w a b =>
                cases o <;> rfl
            | _ => rfl
        | limb r1 r2 op =>
            simp only [selectStmtWith, selectLimbWith_avx512, selectLimbWith_modern]
        | store _ _ _ => rfl
        | call _ _ _ => rfl
      rw [heq] at h
      exact hmodern h
  | base =>
      cases s with
      | limb r1 r2 op =>
          obtain ⟨isV3, hV3, rfl⟩ := selectLimbWith_base_eq_demote h
          have hok := selectStmt_ok (s := .limb r1 r2 op) hi rfl hV3
          refine ⟨hok.1, fun N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hk hag => ?_⟩
          rw [readsOf_demoteMulx] at hag
          obtain ⟨σ', he, hres⟩ := hok.2 N ρ σ ρ' mem mem' ctx hcl hN hu hd hx hp hk hag
          exact ⟨σ', execSeq_demoteMulx he, hres⟩
      | assign x r =>
          have h' : selectAssign i x r c st = .ok (is, st') := by
            simpa [selectStmtWith, selectAssignWith_base] using h
          exact selectStmt_ok (s := .assign x r) hi rfl h'
      | store _ _ _ => exact selectStmt_ok hi hs h
      | call _ _ _ => simp [Lir.Stmt.isCall] at hs

/-! ## 5. Program-level `selectWith` and `Sem.Sim Eq id` -/

/-- ISA-targeted program selection:
- `.modern` / `.avx512` enable BMI2 (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`);
- `.base` targets portable `x86_64-base` + SSE2 (`mulM .w64`, portable shifts/rotates). -/
def selectWith (isa : IsaTarget) (p : Lir.Program) : Except Error VProgram :=
  match isa with
  | .modern | .avx512 => (Select.select p).map upgradeBmi2Program
  | .base => (Select.select p).map demoteMulxProgram

private theorem enter_upgradeBmi2 (p : VProgram) :
    Xv.enter (upgradeBmi2Program p) = Xv.enter p := by
  funext g vals
  simp only [Xv.enter, upgradeBmi2Program, Array.getElem?_map, Option.bind_eq_bind]
  cases p.funcs[g]? <;> rfl

private theorem upgradeBmi2Program_step_eq (p : VProgram) {s : State} {r : XStep}
    (h : Xv.step p s = r) (hne : r ≠ .stuck) :
    Xv.step (upgradeBmi2Program p) s = r := by
  unfold Xv.step at h ⊢
  cases hs : s.stack with
  | nil => simp only [hs] at h; exact absurd h.symm hne
  | cons fr rest =>
      simp only [hs] at h ⊢
      cases hf : p.funcs[fr.fn]? with
      | none => simp only [hf] at h; exact absurd h.symm hne
      | some f =>
          simp only [hf] at h
          have hf' : (upgradeBmi2Program p).funcs[fr.fn]? = some (upgradeBmi2Func f) := by
            simp [upgradeBmi2Program, hf]
          simp only [hf']
          cases hb : f.blocks[fr.label]? with
          | none => simp only [hb] at h; exact absurd h.symm hne
          | some b =>
              simp only [hb] at h
              have hb' : (upgradeBmi2Func f).blocks[fr.label]? = some (upgradeBmi2Block b) := by
                simp [upgradeBmi2Func, hb]
              simp only [hb']
              have hsz : (upgradeBmi2Block b).body.size = b.body.size := by
                simp [upgradeBmi2Block]
              by_cases hpos : fr.pos < b.body.size
              · have hpos' : fr.pos < (upgradeBmi2Block b).body.size := hsz ▸ hpos
                simp only [hpos, ↓reduceDIte] at h
                simp only [hpos', ↓reduceDIte]
                have hget : (upgradeBmi2Block b).body[fr.pos] = upgradeBmi2Inst b.body[fr.pos] := by
                  simp [upgradeBmi2Block]
                rw [hget]
                generalize b.body[fr.pos] = inst at h ⊢
                cases inst with
                | call g args rets =>
                    simpa [upgradeBmi2Inst, enter_upgradeBmi2] using h
                | op o defs args =>
                    cases hex : (Inst.op o defs args).execXmm fr.env s.xmms s.mem s.ctx (ExternSpec.defaultEnv p.externs) with
                    | none =>
                        simp [hex] at h; exact absurd h.symm hne
                    | some res =>
                        obtain ⟨ρ', xmms', mem'⟩ := res
                        have hex0 : (Inst.op o defs args).execXmm fr.env s.xmms s.mem s.ctx = some (ρ', xmms', mem') := hex
                        have hex' := upgradeBmi2Inst_execXmm hex0
                        simp only [hex] at h
                        obtain ⟨o', args', hEq⟩ := upgradeBmi2Inst_is_op o defs args
                        rw [hEq] at hex' ⊢
                        have hex'' : (Inst.op o' defs args').execXmm fr.env s.xmms s.mem s.ctx
                            (ExternSpec.defaultEnv (upgradeBmi2Program p).externs) = some (ρ', xmms', mem') := hex'
                        simp [hex'', ← h]
                | fused _ _ _ _ _ => exact h
                | chain _ => exact h
                | move _ _ => exact h
                | zero _ => exact h
                | vec16 _ _ _ _ => exact h
                | vec _ => exact h
                | externCall _ _ _ => exact h
              · have hpos' : ¬ (fr.pos < (upgradeBmi2Block b).body.size) := hsz ▸ hpos
                simp only [hpos, ↓reduceDIte] at h
                simp only [hpos', ↓reduceDIte]
                have hte : ∀ ρ e s0, Xv.takeEdge (upgradeBmi2Func f) s0 fr rest ρ e =
                    Xv.takeEdge f s0 fr rest ρ e := by
                  intro ρ e s0
                  simp only [Xv.takeEdge, upgradeBmi2Func, Array.getElem?_map]
                  cases readAll ρ e.args with
                  | none => rfl
                  | some vals => cases f.blocks[e.target]? <;> rfl
                simp only [upgradeBmi2Block]
                cases ht : b.term <;> simp only [ht] at h <;> simpa [hte, enter_upgradeBmi2] using h

theorem upgradeBmi2Program_sim (p : VProgram) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx)
      (fun k => Xv.eval (upgradeBmi2Program p) k args mem ctx) := by
  have hfwd : Sem.Forward (Xv.step p) (Xv.step (upgradeBmi2Program p)) Eq Eq := by
    refine ⟨?_, ?_⟩
    · intro s₁ s₁' s₂ b hEq hst
      subst hEq
      have hst' := upgradeBmi2Program_step_eq p hst (by simp)
      cases b with
      | false =>
          exact .inl ⟨0, s₁', Sem.Star.free hst' (Sem.Star.refl _), Nat.le_refl _, rfl⟩
      | true =>
          exact .inl ⟨1, s₁', Sem.Star.charge hst' (Sem.Star.refl _), Nat.le_refl _, rfl⟩
    · intro s₁ s₂ r hEq hfin hns
      subst hEq
      have hne : Xv.step p s₁ ≠ .stuck := by
        intro hst; rw [hst] at hfin; cases hfin; exact hns rfl
      have hst' := upgradeBmi2Program_step_eq p rfl hne
      exact .inl ⟨0, s₁, r, Sem.Star.refl _, hst' ▸ hfin, Sem.Result.Refines.refl (fun _ => rfl)⟩
  have hinit : State.initial (upgradeBmi2Program p) args mem ctx = State.initial p args mem ctx := by
    rw [State.initial, State.initial, enter_upgradeBmi2]; rfl
  cases hi : State.initial p args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval p k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      have hi' : State.initial (upgradeBmi2Program p) args mem ctx = some s := hinit.trans hi
      exact hfwd.sim rfl (Xv.runs_eval hi) (Xv.runs_eval hi')

private theorem enter_demoteMulx (p : VProgram) :
    Xv.enter (demoteMulxProgram p) = Xv.enter p := by
  funext g vals
  simp only [Xv.enter, demoteMulxProgram, Array.getElem?_map, Option.bind_eq_bind]
  cases p.funcs[g]? <;> rfl

private theorem demoteMulxProgram_step_eq (p : VProgram) {s : State} {r : XStep}
    (h : Xv.step p s = r) (hne : r ≠ .stuck) :
    Xv.step (demoteMulxProgram p) s = r := by
  unfold Xv.step at h ⊢
  cases hs : s.stack with
  | nil => simp only [hs] at h; exact absurd h.symm hne
  | cons fr rest =>
      simp only [hs] at h ⊢
      cases hf : p.funcs[fr.fn]? with
      | none => simp only [hf] at h; exact absurd h.symm hne
      | some f =>
          simp only [hf] at h
          have hf' : (demoteMulxProgram p).funcs[fr.fn]? = some (demoteMulxFunc f) := by
            simp [demoteMulxProgram, hf]
          simp only [hf']
          cases hb : f.blocks[fr.label]? with
          | none => simp only [hb] at h; exact absurd h.symm hne
          | some b =>
              simp only [hb] at h
              have hb' : (demoteMulxFunc f).blocks[fr.label]? = some (demoteMulxBlock b) := by
                simp [demoteMulxFunc, hb]
              simp only [hb']
              have hsz : (demoteMulxBlock b).body.size = b.body.size := by
                simp [demoteMulxBlock]
              by_cases hpos : fr.pos < b.body.size
              · have hpos' : fr.pos < (demoteMulxBlock b).body.size := hsz ▸ hpos
                simp only [hpos, ↓reduceDIte] at h
                simp only [hpos', ↓reduceDIte]
                have hget : (demoteMulxBlock b).body[fr.pos] = demoteMulxInst b.body[fr.pos] := by
                  simp [demoteMulxBlock]
                rw [hget]
                generalize b.body[fr.pos] = inst at h ⊢
                cases inst with
                | call g args rets =>
                    simpa [demoteMulxInst, enter_demoteMulx] using h
                | op o defs args =>
                    cases hex : (Inst.op o defs args).execXmm fr.env s.xmms s.mem s.ctx (ExternSpec.defaultEnv p.externs) with
                    | none =>
                        simp [hex] at h; exact absurd h.symm hne
                    | some res =>
                        obtain ⟨ρ', xmms', mem'⟩ := res
                        have hex0 : (Inst.op o defs args).execXmm fr.env s.xmms s.mem s.ctx = some (ρ', xmms', mem') := hex
                        have hex' := demoteMulxInst_execXmm hex0
                        simp only [hex] at h
                        rcases demoteMulxInst_cases (.op o defs args) with hsame | ⟨lo, hi, factor, a, _, _, hdm⟩
                        · rw [hsame]
                          have hex'' : (Inst.op o defs args).execXmm fr.env s.xmms s.mem s.ctx
                              (ExternSpec.defaultEnv (demoteMulxProgram p).externs) = some (ρ', xmms', mem') := hex
                          simp [hex'', ← h]
                        · rw [hdm] at hex' ⊢
                          have hex'' : (Inst.op (X86.Op.mulM X86.Width.w64) [lo, hi] [factor, XArg.r a]).execXmm
                              fr.env s.xmms s.mem s.ctx
                              (ExternSpec.defaultEnv (demoteMulxProgram p).externs) = some (ρ', xmms', mem') := hex'
                          simp [hex'', ← h]
                | fused _ _ _ _ _ => exact h
                | chain _ => exact h
                | move _ _ => exact h
                | zero _ => exact h
                | vec16 _ _ _ _ => exact h
                | vec _ => exact h
                | externCall _ _ _ => exact h
              · have hpos' : ¬ (fr.pos < (demoteMulxBlock b).body.size) := hsz ▸ hpos
                simp only [hpos, ↓reduceDIte] at h
                simp only [hpos', ↓reduceDIte]
                have hte : ∀ ρ e s0, Xv.takeEdge (demoteMulxFunc f) s0 fr rest ρ e =
                    Xv.takeEdge f s0 fr rest ρ e := by
                  intro ρ e s0
                  simp only [Xv.takeEdge, demoteMulxFunc, Array.getElem?_map]
                  cases readAll ρ e.args with
                  | none => rfl
                  | some vals => cases f.blocks[e.target]? <;> rfl
                simp only [demoteMulxBlock]
                cases ht : b.term <;> simp only [ht] at h <;> simpa [hte, enter_demoteMulx] using h

theorem demoteMulxProgram_sim (p : VProgram) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx)
      (fun k => Xv.eval (demoteMulxProgram p) k args mem ctx) := by
  have hfwd : Sem.Forward (Xv.step p) (Xv.step (demoteMulxProgram p)) Eq Eq := by
    refine ⟨?_, ?_⟩
    · intro s₁ s₁' s₂ b hEq hst
      subst hEq
      have hst' := demoteMulxProgram_step_eq p hst (by simp)
      cases b with
      | false =>
          exact .inl ⟨0, s₁', Sem.Star.free hst' (Sem.Star.refl _), Nat.le_refl _, rfl⟩
      | true =>
          exact .inl ⟨1, s₁', Sem.Star.charge hst' (Sem.Star.refl _), Nat.le_refl _, rfl⟩
    · intro s₁ s₂ r hEq hfin hns
      subst hEq
      have hne : Xv.step p s₁ ≠ .stuck := by
        intro hst; rw [hst] at hfin; cases hfin; exact hns rfl
      have hst' := demoteMulxProgram_step_eq p rfl hne
      exact .inl ⟨0, s₁, r, Sem.Star.refl _, hst' ▸ hfin, Sem.Result.Refines.refl (fun _ => rfl)⟩
  have hinit : State.initial (demoteMulxProgram p) args mem ctx = State.initial p args mem ctx := by
    rw [State.initial, State.initial, enter_demoteMulx]; rfl
  cases hi : State.initial p args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval p k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      have hi' : State.initial (demoteMulxProgram p) args mem ctx = some s := hinit.trans hi
      exact hfwd.sim rfl (Xv.runs_eval hi) (Xv.runs_eval hi')

/-- **Program-level ISA-gated selection soundness**: for every `IsaTarget` profile
(`.base`, `.modern`, `.avx512`), `selectWith isa` simulates `Lir.eval` with exact identity clock map. -/
theorem selectWith_sim (isa : IsaTarget) {p : Lir.Program} {q : VProgram}
    (h : selectWith isa p = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Lir.eval p k args mem ctx) (fun k => Xv.eval q k args mem ctx) := by
  cases isa with
  | modern | avx512 =>
      simp only [selectWith, Except.map] at h
      cases hs : Select.select p with
      | error e => simp [hs] at h
      | ok vp =>
          simp [hs] at h; subst h
          exact (Sem.Sim.comp (Xv.eval_mono (upgradeBmi2Program vp) args mem ctx)
            (Select.sim hs args mem ctx) (upgradeBmi2Program_sim vp args mem ctx)).mono
            fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  | base =>
      simp only [selectWith, Except.map] at h
      cases hs : Select.select p with
      | error e => simp [hs] at h
      | ok vp =>
          simp [hs] at h; subst h
          exact (Sem.Sim.comp (Xv.eval_mono (demoteMulxProgram vp) args mem ctx)
            (Select.sim hs args mem ctx) (demoteMulxProgram_sim vp args mem ctx)).mono
            fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- `demoteMulxInst` never leaves a well-formed BMI2 `mulxVRM .w64` instruction behind. -/
theorem demoteMulxInst_not_mulx (lo hi a : VReg) (factor : XArg VReg)
    (hfi : ∀ k, factor ≠ .i k) :
    demoteMulxInst (.op (X86.Op.mulxVRM .w64) [lo, hi] [factor, .r a]) =
      .op (X86.Op.mulM .w64) [lo, hi] [factor, .r a] := by
  cases factor with
  | i k => exact absurd rfl (hfi k)
  | r _ => rfl
  | m _ => rfl

end IxCC.Xv.Select.Proof
