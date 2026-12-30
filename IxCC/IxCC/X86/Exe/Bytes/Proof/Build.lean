import IxCC.X86.Exe.Bytes.Proof.Blocks
import IxCC.X86.Exe.Bytes.Proof.Cells

/-! # The cell builder (blocks 23–32) computes `layList`

`byte_build_loop`: from `loopHead` (block 29) with the cells of the last `n − i`
bytes written, the loop writes the rest, reading each byte from the input buffer,
and reaches `done` (block 32) with the memory `writeCells` gives, or faults on a
memory access. The builder's checks and its composition with the loop are
`byte_build` below. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open BBk

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

theorem read8?_value {m : Memory} {a v : Word} (h : m.read? .w8 a = .ok v) : v = m.read .w8 a := by
  unfold Memory.read? at h
  split at h
  · cases h; rfl
  · cases h

/-- Three stores into memories with the same bytes give the same bytes. -/
theorem write3_bytes {m m' : Memory} (h : m.bytes = m'.bytes) (a₁ v₁ a₂ v₂ a₃ v₃ : Word) :
    (((m.write .w64 a₁ v₁).write .w64 a₂ v₂).write .w64 a₃ v₃).bytes =
      (((m'.write .w64 a₁ v₁).write .w64 a₂ v₂).write .w64 a₃ v₃).bytes :=
  write_bytes_congr (write_bytes_congr (write_bytes_congr h _ _ _) _ _ _) _ _ _

/-- The loop's fixed context: the bytes `m₀` the builder started from, the first cell's
address `bump`, the input `bs` in the buffer, the cells clear of the buffer. -/
structure LoopCtx (input : X86.Exe.Input) (m₀ : Word → UInt8) (bump : Word) (bs : List UInt8) : Prop where
  buf : ∀ k < bs.length, m₀ (UInt64.ofNat (inputBase input.layout + k)) = bs[k]!
  clear : bump.toNat + 24 * bs.length ≤ inputBase input.layout
  fit : inputBase input.layout + bs.length < 2 ^ 47

/-- The loop's invariant at `loopHead`, `i` bytes to go. -/
structure LoopAt (input : X86.Exe.Input) (m₀ : Word → UInt8) (bump : Word) (bs : List UInt8)
    (c₀ c : Core) (i : Nat) : Prop where
  rcx : c.readReg .rcx = UInt64.ofNat i
  mem : c.memory.bytes = (writeCells m₀ bump nilWord (bs.reverse.take (bs.length - i))).1
  r8 : c.readReg .r8 = (writeCells m₀ bump nilWord (bs.reverse.take (bs.length - i))).2.1
  rdx : c.readReg .rdx = (writeCells m₀ bump nilWord (bs.reverse.take (bs.length - i))).2.2
  r10 : c.readReg .r10 = consHeader
  r12 : c.readReg .r12 = UInt64.ofNat (inputBase input.layout)
  kept : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → c.readReg r = c₀.readReg r

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-- **The loop.** -/
theorem byte_build_loop {m₀ : Word → UInt8} {bump : Word} {bs : List UInt8} {c₀ : Core}
    (hctx : LoopCtx input m₀ bump bs) :
    ∀ (i : Nat) {c : Core} {fl : ByteEval.Flags}, i ≤ bs.length → LoopAt input m₀ bump bs c₀ c i →
      (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, baddr ce 29 0, fl⟩ = .ok ⟨c', baddr ce 32 0, fl'⟩ ∧
        LoopAt input m₀ bump bs c₀ c' 0) ∨
      ∃ m, FaultsWithin ce.bytes ⟨c, baddr ce 29 0, fl⟩ m
  | 0, c, fl, _, hat => by
    obtain ⟨f1, e1⟩ := brun_cmpI ce (b := 29) (j := 0) (by decide) (by rw [BBk.block_loopHead]; rfl)
      (by rw [BBk.block_loopHead]) c fl (taken := true) (by rw [bholds_eq, hat.rcx]; rfl)
    exact .inl ⟨_, c, f1, e1, hat⟩
  | i + 1, c, fl, hi, hat => by
    have hn := hctx.clear
    have hfit := hctx.fit
    obtain ⟨f1, e1⟩ := brun_cmpI ce (b := 29) (j := 0) (by decide) (by rw [BBk.block_loopHead]; rfl)
      (by rw [BBk.block_loopHead]) c fl (taken := false) (by
        rw [bholds_eq, hat.rcx, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg UInt64.toNat h
        rw [toNat_small (by omega)] at this
        cases this)
    -- loopBody (block 30): rcx -= 1
    obtain ⟨f2, e2⟩ := bstep_alu ce (b := 30) (j := 0) (by decide) (op := .sub) (w := .w64) (r := .rcx)
      (src := .imm (UInt32.ofNat 1)) (by rw [BBk.block_loopBody]; rfl) c f1
    let c1 := c.setReg .rcx (UInt64.ofNat i)
    have hc1 : c.writeReg .w64 .rcx (AluOp.sub.eval (c.readReg .rcx) ((AluSource.imm (UInt32.ofNat 1)).eval c)) = c1 := by
      show c.setReg .rcx (c.readReg .rcx - signExtend32 (UInt32.ofNat 1)) = _
      rw [hat.rcx, show signExtend32 (UInt32.ofNat 1) = 1 by decide]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega)]; show 1 ≤ i + 1; omega),
        toNat_small (by omega), toNat_small (by omega)]
      rfl
    rw [hc1] at e2
    -- the byte, from the buffer
    rcases bstep_load8 ce (b := 30) (j := 1) (by decide) (r := .rax) (a := atIdx .r12 0 .rcx .one)
      (by rw [BBk.block_loopBody]; rfl) c1 f2 with ⟨v, hv, e3⟩ | ⟨_, ef⟩
    · have haddr : (atIdx .r12 0 .rcx .one).eval c1 = UInt64.ofNat (inputBase input.layout + i) := by
        have h12 : c1.readReg .r12 = UInt64.ofNat (inputBase input.layout) := hat.r12
        have hcx : c1.readReg .rcx = UInt64.ofNat i := rfl
        simp only [MemAddr.eval, h12, IndexReg.gpr, hcx, Scale.word]
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.mul_one, UInt64.add_zero,
          ← UInt64.ofNat_add]
      have hj : bs.length - (i + 1) < bs.length := by omega
      let W := writeCells m₀ bump nilWord (bs.reverse.take (bs.length - (i + 1)))
      have hWaddr : W.2.1 = bump + UInt64.ofNat (24 * (bs.length - (i + 1))) := by
        rw [writeCells_addr, List.length_take, List.length_reverse, Nat.min_eq_left (by omega)]
      have hbyte : c1.memory.bytes (UInt64.ofNat (inputBase input.layout + i)) = bs[i]! := by
        show c.memory.bytes _ = _
        rw [hat.mem, writeCells_outside]
        · exact hctx.buf i (by omega)
        · intro j hjl heq
          rw [List.length_take, List.length_reverse, Nat.min_eq_left (by omega)] at hjl
          have h1 := congrArg UInt64.toNat heq
          rw [toNat_small (by omega), UInt64.toNat_add, toNat_small (by omega)] at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1
          omega
      have hvb : (Width.w8.truncate v).toNat = bs[i]!.toNat := by
        rw [read8?_value hv, load8_toNat, haddr, hbyte]
      let c2 := c1.setReg .rax (Width.w8.truncate v)
      have e4 := bstep_lea ce (b := 30) (j := 2) (by decide) (r := .rax) (a := atIdx .rax 1 .rax .one)
        (by rw [BBk.block_loopBody]; rfl) c2 f2
      have hword : (atIdx .rax 1 .rax .one).eval c2 = byteWord bs[i]! := by
        have hax : c2.readReg .rax = Width.w8.truncate v := rfl
        simp only [MemAddr.eval, hax, IndexReg.gpr, Scale.word]
        rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide, UInt64.mul_one]
        apply UInt64.toNat_inj.mp
        have hb := bs[i]!.toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_add, hvb, show (1 : Word).toNat = 1 from rfl]
        unfold byteWord
        rw [toNat_small (by omega)]
        omega
      rw [hword] at e4
      let c3 := c2.setReg .rax (byteWord bs[i]!)
      -- the three stores
      rcases bstep_store64 ce (b := 30) (j := 3) (by decide) (a := SB.at_ .r8) (r := .r10)
        (by rw [BBk.block_loopBody]; rfl) c3 f2 with ⟨mA, hwA, e5⟩ | ⟨_, ef⟩
      · let c4 : Core := { c3 with memory := mA }
        rcases bstep_store64 ce (b := 30) (j := 4) (by decide) (a := SB.at_ .r8 8) (r := .rax)
          (by rw [BBk.block_loopBody]; rfl) c4 f2 with ⟨mB, hwB, e6⟩ | ⟨_, ef⟩
        · let c5 : Core := { c4 with memory := mB }
          rcases bstep_store64 ce (b := 30) (j := 5) (by decide) (a := SB.at_ .r8 16) (r := .rdx)
            (by rw [BBk.block_loopBody]; rfl) c5 f2 with ⟨mC, hwC, e7⟩ | ⟨_, ef⟩
          · let c6 : Core := { c5 with memory := mC }
            have e8 := bstep_jump ce (b := 30) (by decide) (t := UInt32.ofNat 31) (by rw [BBk.block_loopBody])
              (s := ⟨c6, baddr ce 30 6, f2⟩) (by rw [BBk.block_loopBody]; rfl)
            -- loopNext (block 31): rdx := r8; r8 += 24
            have e9 := bstep_movR ce (b := 31) (j := 0) (by decide) (d := .rdx) (s := .r8)
              (by rw [BBk.block_loopNext]; rfl) c6 f2
            let c7 := c6.setReg .rdx (c6.readReg .r8)
            obtain ⟨f3, e10⟩ := bstep_alu ce (b := 31) (j := 1) (by decide) (op := .add) (w := .w64) (r := .r8)
              (src := .imm (UInt32.ofNat 24)) (by rw [BBk.block_loopNext]; rfl) c7 f2
            let c8 := c7.writeReg .w64 .r8 (AluOp.add.eval (c7.readReg .r8) ((AluSource.imm (UInt32.ofNat 24)).eval c7))
            have e11 := bstep_jump ce (b := 31) (by decide) (t := UInt32.ofNat 29) (by rw [BBk.block_loopNext])
              (s := ⟨c8, baddr ce 31 2, f3⟩) (by rw [BBk.block_loopNext]; rfl)
            have hrun := run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3) (run_comp (run_one e4)
              (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7) (run_comp (run_one e8)
              (run_comp (run_one e9) (run_comp (run_one e10) (run_one e11))))))))))
            -- the invariant one byte on
            have hr8 : c3.readReg .r8 = W.2.1 := hat.r8
            have hrdx3 : c3.readReg .rdx = W.2.2 := hat.rdx
            have hr10 : c3.readReg .r10 = consHeader := hat.r10
            have htake : bs.reverse.take (bs.length - i) = bs.reverse.take (bs.length - (i + 1)) ++ [bs[i]!] := by
              rw [show bs.length - i = bs.length - (i + 1) + 1 by omega, List.take_add_one,
                List.getElem?_reverse (by omega), show bs.length - 1 - (bs.length - (i + 1)) = i by omega,
                List.getElem?_eq_getElem (by omega), getElem!_pos bs i (by omega)]
              rfl
            have hsnoc := writeCells_snoc (bs.reverse.take (bs.length - (i + 1))) m₀ bump nilWord bs[i]!
            have hmemC : mC.bytes = cellBytes W.1 W.2.1 W.2.2 bs[i]! := by
              rw [write?_ok hwC]
              change (mB.write .w64 _ _).bytes = _
              rw [write?_ok hwB]
              change ((mA.write .w64 _ _).write .w64 _ _).bytes = _
              rw [write?_ok hwA]
              have hA : (SB.at_ .r8).eval c3 = W.2.1 := by rw [eval_at c3 .r8 (by decide)]; simp [hr8]
              have hB : (SB.at_ .r8 8).eval c4 = W.2.1 + 8 := by
                rw [eval_at c4 .r8 (by decide)]; exact congrArg (· + _) hr8
              have hC : (SB.at_ .r8 16).eval c5 = W.2.1 + 16 := by
                rw [eval_at c5 .r8 (by decide)]; exact congrArg (· + _) hr8
              rw [hA, hB, hC, show c3.readReg .r10 = consHeader from hr10,
                show c4.readReg .rax = byteWord bs[i]! from rfl, show c5.readReg .rdx = W.2.2 from hrdx3]
              unfold cellBytes
              exact write3_bytes (hat.mem) _ _ _ _ _ _
            have hat' : LoopAt input m₀ bump bs c₀ c8 i := by
              refine ⟨rfl, ?_, ?_, ?_, hat.r10, hat.r12, ?_⟩
              · show mC.bytes = _
                rw [htake, hsnoc]; exact hmemC
              · show c7.readReg .r8 + signExtend32 (UInt32.ofNat 24) = _
                rw [htake, hsnoc, show signExtend32 (UInt32.ofNat 24) = 24 by decide]
                exact congrArg (· + 24) hr8
              · show c6.readReg .r8 = _
                rw [htake, hsnoc]; exact hr8
              · intro r h1 h2 h3 h4
                rw [← hat.kept r h1 h2 h3 h4]
                cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
                  exact absurd rfl h4 | rfl
            rcases byte_build_loop hctx i (by omega) (fl := f3) hat' with ⟨m, c', fl', hr', hat''⟩ | ⟨m, hf⟩
            · exact .inl ⟨_, c', fl', run_comp hrun hr', hat''⟩
            · exact .inr ⟨_, FaultsWithin.shift hrun hf⟩
          · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3)
              (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6))))), ef⟩
        · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3)
            (run_comp (run_one e4) (run_one e5)))), ef⟩
      · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_comp (run_one e2) (run_comp (run_one e3)
          (run_one e4))), ef⟩
    · exact .inr ⟨_, _, Nat.lt_succ_self _, _, _, run_comp e1 (run_one e2), ef⟩


private theorem holds_unsignedLt (a b : Word) :
    Condition.holds .unsignedLt .w64 a b = decide (a.toNat < b.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

private theorem and7_toNat (v : Word) : (v &&& 7).toNat = v.toNat % 8 := by
  rw [UInt64.toNat_and, show (UInt64.toNat 7) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **The builder** (blocks 23–32): when `layList` refuses, the shell reaches the `heap`
report's block (40) with the memory as it was; when it gives the bytes `bytes'` and the
word `w`, it reaches `callRoot` (block 10) with those bytes and `w` in `rdx`, every
register but the builder's scratch ones kept; or it faults on a memory access. -/
theorem byte_build {D : Driver} (hDreg : D.region = UInt64.ofNat input.layout.regionStart)
    (hDsize : D.size = UInt64.ofNat (heap input.layout))
    {bs : List UInt8} (hlen : bs.length < inputCap input.layout)
    {c : Core} {fl : ByteEval.Flags}
    (hr12 : c.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : c.readReg .r15 = UInt64.ofNat bs.length)
    (hbuf : ∀ k < bs.length, c.memory.bytes (UInt64.ofNat (inputBase input.layout + k)) = bs[k]!) :
    (layList D c.memory.bytes bs = none →
      (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, baddr ce 23 0, fl⟩ = .ok ⟨c', baddr ce 40 0, fl'⟩ ∧
        c'.memory = c.memory) ∨ ∃ m, FaultsWithin ce.bytes ⟨c, baddr ce 23 0, fl⟩ m) ∧
    (∀ bytes' w, layList D c.memory.bytes bs = some (bytes', w) →
      (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, baddr ce 23 0, fl⟩ = .ok ⟨c', baddr ce 10 0, fl'⟩ ∧
        c'.memory.bytes = bytes' ∧ c'.readReg .rdx = w ∧
        ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → c'.readReg r = c.readReg r) ∨
      ∃ m, FaultsWithin ce.bytes ⟨c, baddr ce 23 0, fl⟩ m) := by
  have hL := byteLayout_numbers ce
  have hn := byteInput_numbers input.layout hL.2.2.2.2.2.2.2.2.1
  have hd : dataBase = 268435456 := rfl
  have mkF : ∀ {k : Nat} {s' : ByteEval.State} {f : MemoryFault},
      ByteEval.run ce.bytes fetchBase k ⟨c, baddr ce 23 0, fl⟩ = .ok s' →
      ByteEval.step ce.bytes fetchBase s' = .error (.memory f) →
      ∃ m, FaultsWithin ce.bytes ⟨c, baddr ce 23 0, fl⟩ m :=
    fun hr he => ⟨_, _, Nat.lt_succ_self _, _, _, hr, he⟩
  have hR : input.layout.regionStart + input.layout.region ≤ 2 ^ 47 := by omega
  have hRn : D.region.toNat = input.layout.regionStart := by rw [hDreg, toNat_small (by omega)]
  have hHn : D.size.toNat = heap input.layout := by rw [hDsize, toNat_small (by omega)]
  -- block 23: the bump pointer and the limit
  rcases bstep_load64 ce (b := 23) (j := 0) (by decide) (r := .r8) (a := SB.at_ .r14 24)
    (by rw [BBk.block_build0]; rfl) c fl with ⟨vB, hvB, e0⟩ | ⟨_, ef⟩
  case inr => exact ⟨fun _ => .inr (mkF (k := 0) rfl ef), fun _ _ _ => .inr (mkF (k := 0) rfl ef)⟩
  have hvB' : vB = c.memory.read64 (D.region + 24) := by
    rw [read64?_value hvB, eval_at c .r14 (by decide), hr14, hDreg]
    rfl
  let c1 := c.setReg .r8 vB
  rcases bstep_load64 ce (b := 23) (j := 1) (by decide) (r := .r9) (a := SB.at_ .r14 32)
    (by rw [BBk.block_build0]; rfl) c1 fl with ⟨vL, hvL, e1⟩ | ⟨_, ef⟩
  case inr => exact ⟨fun _ => .inr (mkF (run_one e0) ef), fun _ _ _ => .inr (mkF (run_one e0) ef)⟩
  have hvL' : vL = c.memory.read64 (D.region + 32) := by
    rw [read64?_value hvL, eval_at c1 .r14 (by decide), show c1.readReg .r14 = c.readReg .r14 from rfl,
      hr14, hDreg]
    rfl
  let c2 := c1.setReg .r9 vL
  have e2 := bstep_movR ce (b := 23) (j := 2) (by decide) (d := .rax) (s := .r8)
    (by rw [BBk.block_build0]; rfl) c2 fl
  let c3 := c2.setReg .rax vB
  obtain ⟨f4, e3⟩ := bstep_alu ce (b := 23) (j := 3) (by decide) (op := .and) (w := .w64) (r := .rax)
    (src := .imm (UInt32.ofNat 7)) (by rw [BBk.block_build0]; rfl) c3 fl
  let c4 := c3.setReg .rax (vB &&& 7)
  have hc4 : c3.writeReg .w64 .rax (AluOp.and.eval (c3.readReg .rax) ((AluSource.imm (UInt32.ofNat 7)).eval c3)) = c4 := by
    show c3.setReg .rax (c2.readReg .r8 &&& signExtend32 (UInt32.ofNat 7)) = _
    rw [show signExtend32 (UInt32.ofNat 7) = 7 by decide]; rfl
  rw [hc4] at e3
  have hrun4 := run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2) (run_one e3)))
  -- the five checks, as `layList` makes them
  let cond := vB.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ vB.toNat ∧
    vL.toNat ≤ input.layout.regionStart + heap input.layout ∧ vB.toNat ≤ vL.toNat ∧
    24 * bs.length ≤ vL.toNat - vB.toNat
  have hmem : ∀ a, (⟨c.memory.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 a = c.memory.read64 a :=
    fun _ => rfl
  have hlayN : ¬ cond → layList D c.memory.bytes bs = none := by
    intro hc
    unfold layList
    simp only [hmem, ← hvB', ← hvL', hRn, hHn]
    rw [ite_eq_right hc]
  have hlayS : cond → layList D c.memory.bytes bs =
      some (((⟨(writeCells c.memory.bytes vB nilWord bs.reverse).1, fun _ => true, fun _ => true⟩ : Memory).write
        .w64 (D.region + 24) (writeCells c.memory.bytes vB nilWord bs.reverse).2.1).bytes,
        (writeCells c.memory.bytes vB nilWord bs.reverse).2.2) := by
    intro hc
    unfold layList
    simp only [hmem, ← hvB', ← hvL', hRn, hHn]
    rw [ite_eq_left hc]
  -- a failed check: the `heap` report's block, the memory as it was
  have toHeap : ∀ {k : Nat} {c' : Core} {fl' : ByteEval.Flags},
      ByteEval.run ce.bytes fetchBase k ⟨c, baddr ce 23 0, fl⟩ = .ok ⟨c', baddr ce 40 0, fl'⟩ →
      c'.memory = c.memory → ¬ cond → _ := fun hr hm hc =>
    (⟨fun _ => .inl ⟨_, _, _, hr, hm⟩, fun _ _ hs => absurd (hs.symm.trans (hlayN hc)) (by simp)⟩ :
      (layList D c.memory.bytes bs = none →
        (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, baddr ce 23 0, fl⟩ = .ok ⟨c', baddr ce 40 0, fl'⟩ ∧
          c'.memory = c.memory) ∨ ∃ m, FaultsWithin ce.bytes ⟨c, baddr ce 23 0, fl⟩ m) ∧
      (∀ bytes' w, layList D c.memory.bytes bs = some (bytes', w) →
        (∃ m c' fl', ByteEval.run ce.bytes fetchBase m ⟨c, baddr ce 23 0, fl⟩ = .ok ⟨c', baddr ce 10 0, fl'⟩ ∧
          c'.memory.bytes = bytes' ∧ c'.readReg .rdx = w ∧
          ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → c'.readReg r = c.readReg r) ∨
        ∃ m, FaultsWithin ce.bytes ⟨c, baddr ce 23 0, fl⟩ m))
  -- check 1: 8-aligned
  by_cases h1 : vB.toNat % 8 = 0
  case neg =>
    obtain ⟨f5, e5⟩ := brun_cmpI ce (b := 23) (j := 4) (by decide) (by rw [BBk.block_build0]; rfl)
      (by rw [BBk.block_build0]) c4 f4 (taken := true) (by
        rw [bholds_ne, show c4.readReg .rax = vB &&& 7 from rfl, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
        simp only [bne_iff_ne, ne_eq]
        intro h; apply h1; rw [← and7_toNat, h]; rfl)
    exact toHeap (run_comp hrun4 e5) rfl (fun hc => h1 hc.1)
  obtain ⟨f5, e5⟩ := brun_cmpI ce (b := 23) (j := 4) (by decide) (by rw [BBk.block_build0]; rfl)
    (by rw [BBk.block_build0]) c4 f4 (taken := false) (by
      rw [bholds_ne, show c4.readReg .rax = vB &&& 7 from rfl, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
      simp only [bne_eq_false_iff_eq]
      apply UInt64.toNat_inj.mp; rw [and7_toNat, h1]; rfl)
  -- check 2 (block 24): past the context block
  have e6 := bstep_lea ce (b := 24) (j := 0) (by decide) (r := .rax) (a := SB.at_ .r14 640)
    (by rw [BBk.block_build1]; rfl) c4 f5
  have h640 : (SB.at_ .r14 640).eval c4 = UInt64.ofNat (input.layout.regionStart + 640) := by
    rw [eval_at c4 .r14 (by decide), show c4.readReg .r14 = c.readReg .r14 from rfl, hr14, ← UInt64.ofNat_add]
  rw [h640] at e6
  let c6 := c4.setReg .rax (UInt64.ofNat (input.layout.regionStart + 640))
  have hrun6 := run_comp hrun4 (run_comp e5 (run_one e6))
  have hc8 : c6.readReg .r8 = vB := rfl
  have hc9 : c6.readReg .r9 = vL := rfl
  by_cases h2 : input.layout.regionStart + 640 ≤ vB.toNat
  case neg =>
    obtain ⟨f7, e7⟩ := brun_cmpR ce (b := 24) (j := 1) (by decide) (by rw [BBk.block_build1]; rfl)
      (by rw [BBk.block_build1]) c6 f5 (taken := true) (by
        rw [holds_unsignedLt, hc8, show c6.readReg .rax = UInt64.ofNat (input.layout.regionStart + 640) from rfl, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun6 e7) rfl (fun hc => h2 hc.2.1)
  obtain ⟨f7, e7⟩ := brun_cmpR ce (b := 24) (j := 1) (by decide) (by rw [BBk.block_build1]; rfl)
    (by rw [BBk.block_build1]) c6 f5 (taken := false) (by
      rw [holds_unsignedLt, hc8, show c6.readReg .rax = UInt64.ofNat (input.layout.regionStart + 640) from rfl, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  -- check 3 (block 25): the limit at most the heap's end
  have e8 := bstep_movI ce (b := 25) (j := 0) (by decide) (r := .rax) (v := heapEnd input.layout)
    (by rw [BBk.block_build2]; rfl) c6 f7
  let c8 := c6.setReg .rax (UInt64.ofNat (heapEnd input.layout))
  have hrun8 := run_comp hrun6 (run_comp e7 (run_one e8))
  have hhe : heapEnd input.layout = input.layout.regionStart + heap input.layout := by
    rw [hn.2.2.2.2.2, hn.2.2.2.2.1]
  by_cases h3 : vL.toNat ≤ input.layout.regionStart + heap input.layout
  case neg =>
    obtain ⟨f9, e9⟩ := brun_cmpR ce (b := 25) (j := 1) (by decide) (by rw [BBk.block_build2]; rfl)
      (by rw [BBk.block_build2]) c8 f7 (taken := true) (by
        rw [bholds_unsignedGt, show c8.readReg .r9 = vL from rfl, show c8.readReg .rax = UInt64.ofNat (heapEnd input.layout) from rfl,
          toNat_small (by omega), hhe]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun8 e9) rfl (fun hc => h3 hc.2.2.1)
  obtain ⟨f9, e9⟩ := brun_cmpR ce (b := 25) (j := 1) (by decide) (by rw [BBk.block_build2]; rfl)
    (by rw [BBk.block_build2]) c8 f7 (taken := false) (by
      rw [bholds_unsignedGt, show c8.readReg .r9 = vL from rfl, show c8.readReg .rax = UInt64.ofNat (heapEnd input.layout) from rfl,
        toNat_small (by omega), hhe]
      exact decide_eq_false (by omega))
  -- check 4 (block 26): the bump pointer at most the limit
  by_cases h4 : vB.toNat ≤ vL.toNat
  case neg =>
    obtain ⟨f10, e10⟩ := brun_cmpR ce (b := 26) (j := 0) (by decide) (by rw [BBk.block_build3]; rfl)
      (by rw [BBk.block_build3]) c8 f9 (taken := true) (by
        rw [bholds_unsignedGt, show c8.readReg .r8 = vB from rfl, show c8.readReg .r9 = vL from rfl]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun8 (run_comp e9 e10)) rfl (fun hc => h4 hc.2.2.2.1)
  obtain ⟨f10, e10⟩ := brun_cmpR ce (b := 26) (j := 0) (by decide) (by rw [BBk.block_build3]; rfl)
    (by rw [BBk.block_build3]) c8 f9 (taken := false) (by
      rw [bholds_unsignedGt, show c8.readReg .r8 = vB from rfl, show c8.readReg .r9 = vL from rfl]
      exact decide_eq_false (by omega))
  -- check 5 (block 27): 24 n bytes fit
  have e11 := bstep_movR ce (b := 27) (j := 0) (by decide) (d := .rax) (s := .r9)
    (by rw [BBk.block_build4]; rfl) c8 f10
  let c11 := c8.setReg .rax vL
  obtain ⟨f12, e12⟩ := bstep_alu ce (b := 27) (j := 1) (by decide) (op := .sub) (w := .w64) (r := .rax)
    (src := .reg .r8) (by rw [BBk.block_build4]; rfl) c11 f10
  let c12 := c11.setReg .rax (vL - vB)
  rw [show c11.writeReg .w64 .rax (AluOp.sub.eval (c11.readReg .rax) ((AluSource.reg .r8).eval c11)) = c12
    from rfl] at e12
  have e13 := bstep_lea ce (b := 27) (j := 2) (by decide) (r := .rcx) (a := atIdx .r15 0 .r15 .two)
    (by rw [BBk.block_build4]; rfl) c12 f12
  have h3n : (atIdx .r15 0 .r15 .two).eval c12 = UInt64.ofNat (3 * bs.length) := by
    have h15 : c12.readReg .r15 = UInt64.ofNat bs.length := hr15
    simp only [MemAddr.eval, h15, IndexReg.gpr, Scale.word]
    rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.add_zero, show (2 : Word) = UInt64.ofNat 2 from rfl,
      ← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    congr 1; omega
  rw [h3n] at e13
  let c13 := c12.setReg .rcx (UInt64.ofNat (3 * bs.length))
  obtain ⟨f14, e14⟩ := bstep_alu ce (b := 27) (j := 3) (by decide) (op := .add) (w := .w64) (r := .rcx)
    (src := .reg .rcx) (by rw [BBk.block_build4]; rfl) c13 f12
  have hdbl : ∀ (k : Nat), k < 2 ^ 63 → UInt64.ofNat k + UInt64.ofNat k = UInt64.ofNat (2 * k) := by
    intro k hk; rw [← UInt64.ofNat_add]; congr 1; omega
  let c14 := c13.setReg .rcx (UInt64.ofNat (6 * bs.length))
  rw [show c13.writeReg .w64 .rcx (AluOp.add.eval (c13.readReg .rcx) ((AluSource.reg .rcx).eval c13)) = c14 by
    show c13.setReg .rcx (UInt64.ofNat (3 * bs.length) + UInt64.ofNat (3 * bs.length)) = _
    rw [hdbl _ (by omega)]; congr 2; omega] at e14
  obtain ⟨f15, e15⟩ := bstep_alu ce (b := 27) (j := 4) (by decide) (op := .add) (w := .w64) (r := .rcx)
    (src := .reg .rcx) (by rw [BBk.block_build4]; rfl) c14 f14
  let c15 := c14.setReg .rcx (UInt64.ofNat (12 * bs.length))
  rw [show c14.writeReg .w64 .rcx (AluOp.add.eval (c14.readReg .rcx) ((AluSource.reg .rcx).eval c14)) = c15 by
    show c14.setReg .rcx (UInt64.ofNat (6 * bs.length) + UInt64.ofNat (6 * bs.length)) = _
    rw [hdbl _ (by omega)]; congr 2; omega] at e15
  obtain ⟨f16, e16⟩ := bstep_alu ce (b := 27) (j := 5) (by decide) (op := .add) (w := .w64) (r := .rcx)
    (src := .reg .rcx) (by rw [BBk.block_build4]; rfl) c15 f15
  let c16 := c15.setReg .rcx (UInt64.ofNat (24 * bs.length))
  rw [show c15.writeReg .w64 .rcx (AluOp.add.eval (c15.readReg .rcx) ((AluSource.reg .rcx).eval c15)) = c16 by
    show c15.setReg .rcx (UInt64.ofNat (12 * bs.length) + UInt64.ofNat (12 * bs.length)) = _
    rw [hdbl _ (by omega)]; congr 2; omega] at e16
  have hrun16 := run_comp hrun8 (run_comp e9 (run_comp e10 (run_comp (run_one e11) (run_comp (run_one e12)
    (run_comp (run_one e13) (run_comp (run_one e14) (run_comp (run_one e15) (run_one e16))))))))
  have hroom : (vL - vB).toNat = vL.toNat - vB.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h4)
  by_cases h5 : 24 * bs.length ≤ vL.toNat - vB.toNat
  case neg =>
    obtain ⟨f17, e17⟩ := brun_cmpR ce (b := 27) (j := 6) (by decide) (by rw [BBk.block_build4]; rfl)
      (by rw [BBk.block_build4]) c16 f16 (taken := true) (by
        rw [bholds_unsignedGt, show c16.readReg .rcx = UInt64.ofNat (24 * bs.length) from rfl,
          show c16.readReg .rax = vL - vB from rfl, hroom, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (run_comp hrun16 e17) rfl (fun hc => h5 hc.2.2.2.2)
  obtain ⟨f17, e17⟩ := brun_cmpR ce (b := 27) (j := 6) (by decide) (by rw [BBk.block_build4]; rfl)
    (by rw [BBk.block_build4]) c16 f16 (taken := false) (by
      rw [bholds_unsignedGt, show c16.readReg .rcx = UInt64.ofNat (24 * bs.length) from rfl,
        show c16.readReg .rax = vL - vB from rfl, hroom, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  have hc : cond := ⟨h1, h2, h3, h4, h5⟩
  refine ⟨fun hN => absurd ((hlayS hc).symm.trans hN) (by simp), fun bytes' w hS => ?_⟩
  rw [hlayS hc] at hS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hS)
  -- build5 (block 28): the tail nil, the index n, the header
  have e18 := bstep_movI ce (b := 28) (j := 0) (by decide) (r := .rdx) (v := 1)
    (by rw [BBk.block_build5]; rfl) c16 f17
  let c18 := c16.setReg .rdx (UInt64.ofNat 1)
  have e19 := bstep_movR ce (b := 28) (j := 1) (by decide) (d := .rcx) (s := .r15)
    (by rw [BBk.block_build5]; rfl) c18 f17
  let c19 := c18.setReg .rcx (c18.readReg .r15)
  have e20 := bstep_ok ce (b := 28) (j := 2) (by decide) (i := Instr.mov .w64 .r10 (.imm consHeader))
    (by rw [BBk.block_build5]; rfl) (by intro t h; cases h) (s := ⟨c19, baddr ce 28 2, f17⟩) rfl
    (exec_mov _ _ _ _)
  let c20 := c19.setReg .r10 consHeader
  have e21 := bstep_jump ce (b := 28) (by decide) (t := UInt32.ofNat 29) (by rw [BBk.block_build5])
    (s := ⟨c20, baddr ce 28 3, f17⟩) (by rw [BBk.block_build5]; rfl)
  have hrun21 := run_comp hrun16 (run_comp e17 (run_comp (run_one e18) (run_comp (run_one e19)
    (run_comp (run_one e20) (run_one e21)))))
  -- the loop
  have hctx : LoopCtx input c.memory.bytes vB bs :=
    ⟨hbuf, by have := hn.2.2.2.2.1; omega, by omega⟩
  have hat0 : LoopAt input c.memory.bytes vB bs c20 c20 bs.length := by
    refine ⟨hr15, ?_, ?_, ?_, rfl, hr12, fun _ _ _ _ _ => rfl⟩ <;> (rw [Nat.sub_self, List.take_zero]; rfl)
  rcases byte_build_loop ce hctx bs.length (Nat.le_refl _) (fl := f17) hat0 with ⟨m, c', fl', hr', hat'⟩ | ⟨m, hf⟩
  case inr => exact .inr ⟨_, FaultsWithin.shift hrun21 hf⟩
  have hfull : bs.reverse.take (bs.length - 0) = bs.reverse :=
    List.take_of_length_le (by rw [List.length_reverse]; omega)
  -- done (block 32): the advanced bump pointer, then callRoot
  rcases bstep_store64 ce (b := 32) (j := 0) (by decide) (a := SB.at_ .r14 24) (r := .r8)
    (by rw [BBk.block_done]; rfl) c' fl' with ⟨mD, hwD, e22⟩ | ⟨_, ef⟩
  case inr => exact .inr (mkF (run_comp hrun21 hr') ef)
  have e23 := bstep_jump ce (b := 32) (by decide) (t := UInt32.ofNat 10) (by rw [BBk.block_done])
    (s := ⟨{ c' with memory := mD }, baddr ce 32 1, fl'⟩) (by rw [BBk.block_done]; rfl)
  refine .inl ⟨_, _, _, run_comp hrun21 (run_comp hr' (run_comp (run_one e22) (run_one e23))), ?_, ?_, ?_⟩
  · show mD.bytes = _
    have h14 : c'.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
      rw [hat'.kept .r14 (by decide) (by decide) (by decide) (by decide)]; exact hr14
    rw [write?_ok hwD, eval_at c' .r14 (by decide), h14, hat'.r8, hfull, ← hDreg,
      show (UInt64.ofNat 24 : Word) = 24 from rfl]
    exact write_bytes_congr (by rw [hat'.mem, hfull]) _ _ _
  · show c'.readReg .rdx = _
    rw [hat'.rdx, hfull]
  · intro r h1 h2 h3 h4 h5 h6
    show c'.readReg r = _
    rw [hat'.kept r h1 h2 h3 h4]
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 |
      exact absurd rfl h5 | exact absurd rfl h6 | rfl

end

end IxCC.X86.Exe.Bytes
