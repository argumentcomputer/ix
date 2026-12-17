import IxCC.X86.Exe.Cells.Proof.RunParse
import IxCC.X86.Exe.Plain.Proof.SpecBig

/-! # The cells shell's argument loop

From block 2 (`args`), the cells shell checks `argc`, then reads each argument with `--exe`'s
routine `parse` and stores its slot (`slotWord`: the tagged word below `2^63`, else `0`, placed
after `cx_init`): a non-numeral is reported (status 3), a numeral of any size is an argument.
`exe_args_run` is stated for any shell holding `--exe`'s blocks (`ExeAt`) and the cells shell's
blocks 6, 7, 48 and 49 (`ArgBlocksAt`); `cells_args_run` is the cells shell's instance. It ends at
block 8 (`callInit`) in `ArgsDone` (`RunSpec.lean`) for `parseArgsListBig args = .ok ns`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (parseArgBytes parseDigitsAux ParseBig parseArgBytesBig ParseArgsBig
  parseArgsListBig ReportsMsg writeSeq_nil)
open SB CB

/-- Rewrites block `b` of an `ExeAt` shell to `--exe`'s block and then to `l`'s literal. -/
local macro "eb " h:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [ExeAt.block $h $b (by decide) (by decide) (by decide) (by decide) (by decide), $l:term]; try rfl))

/-- The cells shell's argument blocks: 6 (`parseErr`), 7 (`storeArg`), 48 (`storeTag`), 49
(`storeZero`). -/
structure ArgBlocksAt (P : ShellAt) : Prop where
  size : 50 ≤ P.prog.blocks.size
  parseErr : blockAt P.prog 6 = ⟨#[], cmpI .rdx 1 .eq 49 39⟩
  storeArg : blockAt P.prog 7 = ⟨#[], cmpI .rax 0 .signedLt 49 48⟩
  storeTag : blockAt P.prog 48 =
    ⟨#[lea .rax (atIdx .rax 1 .rax .one), st (atIdx .rbp 0 .r15 .eight) .rax, addI .r15 1], jmp 4⟩
  storeZero : blockAt P.prog 49 = ⟨#[mI .rax 0, st (atIdx .rbp 0 .r15 .eight) .rax, addI .r15 1], jmp 4⟩

theorem cellsArgBlocks {input : X86.Exe.Input} (ce : Certified input) : ArgBlocksAt (cellsAt ce) := by
  refine ⟨by rw [cellsAt_size]; decide, ?_, ?_, ?_, ?_⟩
  · rw [cellsAt_prog]; exact CBk.block_parseErr _
  · rw [cellsAt_prog]; exact CBk.block_storeArg _
  · rw [cellsAt_prog]; exact CBk.block_storeTag _
  · rw [cellsAt_prog]; exact CBk.block_storeZero _

/-! ## Arithmetic and memory -/

private theorem sx_ofNat {d : Nat} (hd : d < 2 ^ 31) : signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
  have hd32 : (UInt32.ofNat d).toNat = d := UInt32.toNat_ofNat_of_lt' (by show d < 4294967296; omega)
  have hlt32 : UInt32.ofNat d < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, hd32]; show d < 2147483648; omega
  simp only [signExtend32, hlt32, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, hd32, toNat_small (by omega)]

private theorem slot_add (sp : Word) (a b : Nat) :
    sp + UInt64.ofNat a + UInt64.ofNat b = sp + UInt64.ofNat (a + b) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

private theorem holds_signedLt_zero (v : Word) :
    Condition.holds .signedLt .w64 v (signExtend32 (UInt32.ofNat 0)) = decide (2 ^ 63 ≤ v.toNat) := by
  have hv := v.toNat_lt
  have h0 : signExtend32 (UInt32.ofNat 0) = 0 := by decide
  rw [h0]
  show decide (Width.w64.signedValue v < Width.w64.signedValue 0) = _
  have hz : (0 : Word).toNat = 0 := rfl
  rw [signedValue_w64, signedValue_w64, hz, ite_eq_left (show (0 : Nat) < 9223372036854775808 by decide)]
  apply decide_eq_decide.mpr
  by_cases h : v.toNat < 9223372036854775808
  · rw [ite_eq_left h]
    constructor <;> intro h' <;> omega
  · rw [ite_eq_right h]
    constructor <;> intro h' <;> omega

/-- An argument read as a natural of any size, from its word-sized reading. -/
private theorem parseBig_of (a : List Nat) :
    match parseArgBytes a with
    | .ok v => parseArgBytesBig a = .ok v ∧ v < 2 ^ 64
    | .overflow => ∃ n, parseArgBytesBig a = .ok n ∧ 2 ^ 64 ≤ n
    | .bad => parseArgBytesBig a = .bad := by
  cases a with
  | nil => rfl
  | cons b bs =>
    simp only [parseArgBytes, parseArgBytesBig]
    cases parseDigitsAux 0 (b :: bs) with
    | none => rfl
    | some m =>
      by_cases h : m < 2 ^ 64
      · simp only [h, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      · simp only [h, ↓reduceIte]
        exact ⟨m, rfl, by omega⟩

/-- An argument block survives any change of bytes where it does not lie. -/
theorem argBlock_congr {m m' : Memory} {sp0 : Word} {args : List (List Nat)} {apart : Word → Prop}
    (hout : ∀ a, apart a → m'.bytes a = m.bytes a) (hab : ArgBlock m sp0 args apart) :
    ArgBlock m' sp0 args apart := by
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  have hr_eq : ∀ s, (∀ b < 8, apart (s + UInt64.ofNat b)) → m'.read64 s = m.read64 s :=
    fun s hs => read64_congr hout hs
  have hslot : ∀ idx, idx < args.length →
      m'.read64 (sp0 + UInt64.ofNat (8 * (idx + 2))) = m.read64 (sp0 + UInt64.ofNat (8 * (idx + 2))) := by
    intro idx hlt'
    apply hr_eq
    intro b hb
    rw [slot_add]
    rcases h3 with ⟨rfl, rfl⟩ | rfl
    · simp at hlt'
    · exact h6 (idx + 2) (by omega) b hb
  refine ⟨argc, h1, ?_, h3, ?_, ?_, h6, ?_⟩
  · rw [hr_eq _ (fun b hb => by simpa using h6 0 (by omega) b hb)]; exact h2
  · rw [hr_eq _ (fun b hb => by rw [slot_add]; exact h6 (argc + 1) (Nat.le_refl _) b hb)]; exact h4
  · intro idx a ha
    have hs := hslot idx (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨hp, hbs, hnl⟩ := h5 idx a ha
    refine ⟨by rw [hs]; exact hp, fun j hj => ?_, ?_⟩
    · rw [hs, hout _ (h7 idx a ha j (by omega))]; exact hbs j hj
    · rw [hs, hout _ (h7 idx a ha a.length (Nat.le_refl _))]; exact hnl
  · intro idx a ha j hj
    rw [hslot idx (List.getElem?_eq_some_iff.mp ha).1]; exact h7 idx a ha j hj

section
variable {P : ShellAt} {s : Spec}

private theorem exe_inside_stack {a : Word}
    (h1 : dataBase ≤ a.toNat) (h2 : a.toNat < dataBase + s.layout.stackArea) :
    ¬ OutsideSegments s.layout.segments a := by
  intro h
  have := h (dataBase, s.layout.stackArea) List.mem_cons_self
  omega

/-- A word written in the shell's scratch area (`[stackTop, stackTop + 256)`) changes no byte
outside the data segments. -/
theorem exe_write_scratch_outside (hE : ExeAt P s) {m : Memory} {off : Nat} {v : Word} (hoff : off ≤ 248) :
    ∀ a, OutsideSegments s.layout.segments a →
      (m.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat off) v).bytes a = m.bytes a := by
  intro a hout
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  rw [write_bytes_apart]
  intro j hj heq
  apply exe_inside_stack (s := s) (a := a) _ _ hout
  · have h1 := congrArg UInt64.toNat heq
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        toNat_small (by simp [Width.bytes] at hj; omega)] at h1
    omega
  · have h1 := congrArg UInt64.toNat heq
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        toNat_small (by simp [Width.bytes] at hj; omega)] at h1
    simp [Width.bytes] at hj
    omega

/-- A word written in the scratch area keeps the file. -/
theorem exe_write_scratch_file (hE : ExeAt P s) {m : Memory} {off : Nat} {v : Word} (hoff : off ≤ 248)
    (hfile : FileIn P m) : FileIn P (m.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat off) v) := by
  intro i hi
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have hbel := hE.below
  rw [exe_write_scratch_outside hE hoff]
  · exact hfile i hi
  · intro seg hseg
    simp only [Layout.segments, List.mem_cons, List.not_mem_nil, or_false] at hseg
    rw [toNat_small (by omega)]
    rcases hseg with rfl | rfl <;> (left; omega)


/-! ## One argument's slot -/

/-- Blocks 48 and 49 from their store: the slot `r15` gets `rax`, `r15` advances, back to 4. -/
private theorem store_tail (hA : ArgBlocksAt P) {b : Nat} (hb : b = 48 ∨ b = 49) {c : Core}
    {fl : ByteEval.Flags} {i : Nat}
    (hrbp : c.readReg .rbp = UInt64.ofNat s.layout.stackTop) (hr15 : c.readReg .r15 = UInt64.ofNat i) :
    (∃ c' fl', ByteEval.run P.image fetchBase 3 ⟨c, P.addr b 1, fl⟩ = .ok ⟨c', P.addr 4 0, fl'⟩ ∧
      c'.memory = c.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i)) (c.readReg .rax) ∧
      c'.readReg .r15 = UInt64.ofNat (i + 1) ∧ ∀ r, r ≠ .r15 → c'.readReg r = c.readReg r) ∨
    ∃ f, ByteEval.step P.image fetchBase ⟨c, P.addr b 1, fl⟩ = .error (.memory f) := by
  have hbnd : b < P.prog.blocks.size := by rcases hb with rfl | rfl <;> (have := hA.size; omega)
  have hi1 : (blockAt P.prog b).instructions[1]? = some (st (atIdx .rbp 0 .r15 .eight) .rax) := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have hi2 : (blockAt P.prog b).instructions[2]? = some (addI .r15 1) := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have hterm : (blockAt P.prog b).terminator = .jump (UInt32.ofNat 4) := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have hsz : (blockAt P.prog b).instructions.size = 3 := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have heval : (atIdx .rbp 0 .r15 .eight).eval c = UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i) := by
    simp only [MemAddr.eval, hrbp, IndexReg.gpr, Scale.word, hr15]
    rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.add_zero,
      show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul, Nat.mul_comm i 8]
  rcases ShellAt.step_store64 hbnd hi1 c fl with ⟨m, hw, e1⟩ | ⟨f, ef⟩
  · let c1 : Core := { c with memory := m }
    obtain ⟨f2, e2⟩ := ShellAt.step_alu hbnd hi2 c1 fl
    let c2 := c1.writeReg .w64 .r15 (AluOp.add.eval (c1.readReg .r15) (signExtend32 (UInt32.ofNat 1)))
    have e3 := ShellAt.step_jump hbnd (t := UInt32.ofNat 4) hterm (s := ⟨c2, P.addr b 3, f2⟩) (by rw [hsz])
    refine .inl ⟨c2, f2, run_comp (run_one e1) (run_comp (run_one e2) (run_one e3)), ?_, ?_, ?_⟩
    · show m = _
      rw [heval] at hw
      exact write?_ok hw
    · simp only [c2, c1, Core.writeReg, Core.readReg, Core.setReg, Registers.set,
        AluOp.eval, BEq.rfl, ↓reduceIte]
      rw [show c.registers .r15 = UInt64.ofNat i from hr15,
        show signExtend32 (UInt32.ofNat 1) = UInt64.ofNat 1 by decide, ← UInt64.ofNat_add]
    · intro r hr
      cases r <;> first | exact absurd rfl hr | rfl
  · exact .inr ⟨f, ef⟩

/-- From `parse`'s return (block 5, instruction 2): a non-numeral goes to the `numeral` report
(block 39); a numeral `v` of any size has its slot `slotWord v` stored and the loop resumes at
block 4; or a memory fault. -/
private theorem after_parse (hE : ExeAt P s) (hA : ArgBlocksAt P) {a : List Nat} {c : Core}
    {fl : ByteEval.Flags} {i : Nat}
    (hrbp : c.readReg .rbp = UInt64.ofNat s.layout.stackTop) (hr15 : c.readReg .r15 = UInt64.ofNat i)
    (hres : match parseArgBytes a with
      | .ok v => c.readReg .rdx = 0 ∧ c.readReg .rax = UInt64.ofNat v
      | .overflow => c.readReg .rdx = 1
      | .bad => c.readReg .rdx = 2) :
    match parseArgBytesBig a with
    | .bad => ∃ m fl', ByteEval.run P.image fetchBase m ⟨c, P.addr 5 2, fl⟩ = .ok ⟨c, P.addr 39 0, fl'⟩
    | .ok v => (∃ m c' fl', ByteEval.run P.image fetchBase m ⟨c, P.addr 5 2, fl⟩ = .ok ⟨c', P.addr 4 0, fl'⟩ ∧
        c'.memory = c.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i)) (slotWord v) ∧
        c'.readReg .r15 = UInt64.ofNat (i + 1) ∧ (∀ r, r ≠ .r15 → r ≠ .rax → c'.readReg r = c.readReg r)) ∨
      ∃ m, FaultsWithin P.image ⟨c, P.addr 5 2, fl⟩ m := by
  have hbig := parseBig_of a
  have h6 : 6 < P.prog.blocks.size := by have := hA.size; omega
  have h7 : 7 < P.prog.blocks.size := by have := hA.size; omega
  have h49 : 49 < P.prog.blocks.size := by have := hA.size; omega
  have h48 : 48 < P.prog.blocks.size := by have := hA.size; omega
  -- block 49 from its start: `rax := 0`, then the store
  have zero_path : ∀ (c0 : Core) (f0 : ByteEval.Flags) (m0 : Nat),
      ByteEval.run P.image fetchBase m0 ⟨c, P.addr 5 2, fl⟩ = .ok ⟨c0, P.addr 49 0, f0⟩ →
      c0 = c →
      (∃ m c' fl', ByteEval.run P.image fetchBase m ⟨c, P.addr 5 2, fl⟩ = .ok ⟨c', P.addr 4 0, fl'⟩ ∧
        c'.memory = c.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i)) 0 ∧
        c'.readReg .r15 = UInt64.ofNat (i + 1) ∧ (∀ r, r ≠ .r15 → r ≠ .rax → c'.readReg r = c.readReg r)) ∨
      ∃ m, FaultsWithin P.image ⟨c, P.addr 5 2, fl⟩ m := by
    intro c0 f0 m0 hr0 hc0
    subst hc0
    have e0 := ShellAt.step_movI h49 (j := 0) (r := .rax) (v := 0) (by rw [hA.storeZero]; rfl) c0 f0
    rcases store_tail (s := s) hA (b := 49) (.inr rfl) (c := c0.setReg .rax 0) (fl := f0) (i := i) hrbp hr15 with
      ⟨c', fl', e1, hm, h15, hr⟩ | ⟨f, ef⟩
    · refine .inl ⟨_, c', fl', run_comp hr0 (run_comp (run_one e0) e1), hm, h15, fun r h1 h2 => ?_⟩
      rw [hr r h1]
      cases r <;> first | exact absurd rfl h2 | rfl
    · exact .inr ⟨_, _, Nat.lt_succ_self _, _, f, run_comp hr0 (run_one e0), ef⟩
  cases hpa : parseArgBytes a with
  | bad =>
    rw [hpa] at hres hbig
    rw [hbig]; dsimp only
    have hc5 : Condition.holds .ne .w64 (c.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
      rw [hres]; decide
    obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := P) (b := 5) (j := 2) hE.lt (by eb hE 5 Plain.PB.block_parseArg)
      (by eb hE 5 Plain.PB.block_parseArg) c fl hc5
    have hc6 : Condition.holds .eq .w64 (c.readReg .rdx) (signExtend32 (UInt32.ofNat 1)) = false := by
      rw [hres]; decide
    obtain ⟨f5, e5⟩ := ShellAt.run_cmpI h6 (j := 0) (by rw [hA.parseErr]; try rfl)
      (by rw [hA.parseErr]) c f4 hc6
    exact ⟨_, _, run_comp e4 e5⟩
  | overflow =>
    rw [hpa] at hres hbig
    obtain ⟨v, hv, hge⟩ := hbig
    rw [hv]; dsimp only
    have hsw : slotWord v = 0 := by simp only [slotWord, show ¬ v < 2 ^ 63 by omega, ↓reduceIte]
    rw [hsw]
    have hc5 : Condition.holds .ne .w64 (c.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
      rw [hres]; decide
    obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := P) (b := 5) (j := 2) hE.lt (by eb hE 5 Plain.PB.block_parseArg)
      (by eb hE 5 Plain.PB.block_parseArg) c fl hc5
    have hc6 : Condition.holds .eq .w64 (c.readReg .rdx) (signExtend32 (UInt32.ofNat 1)) = true := by
      rw [hres]; decide
    obtain ⟨f5, e5⟩ := ShellAt.run_cmpI h6 (j := 0) (by rw [hA.parseErr]; try rfl)
      (by rw [hA.parseErr]) c f4 hc6
    exact zero_path c f5 _ (run_comp e4 e5) rfl
  | ok v =>
    rw [hpa] at hres hbig
    obtain ⟨hdx0, hax⟩ := hres
    rw [hbig.1]; dsimp only
    have hc5 : Condition.holds .ne .w64 (c.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [hdx0]; decide
    obtain ⟨f4, e4⟩ := ShellAt.run_cmpI (P := P) (b := 5) (j := 2) hE.lt (by eb hE 5 Plain.PB.block_parseArg)
      (by eb hE 5 Plain.PB.block_parseArg) c fl hc5
    have hvlt := hbig.2
    by_cases hbig63 : 2 ^ 63 ≤ v
    · have hsw : slotWord v = 0 := by simp only [slotWord, show ¬ v < 2 ^ 63 by omega, ↓reduceIte]
      rw [hsw]
      have hc7 : Condition.holds .signedLt .w64 (c.readReg .rax) (signExtend32 (UInt32.ofNat 0)) = true := by
        rw [holds_signedLt_zero, hax, toNat_small hvlt]; exact decide_eq_true hbig63
      obtain ⟨f5, e5⟩ := ShellAt.run_cmpI h7 (j := 0) (by rw [hA.storeArg]; try rfl)
        (by rw [hA.storeArg]) c f4 hc7
      exact zero_path c f5 _ (run_comp e4 e5) rfl
    · have hc7 : Condition.holds .signedLt .w64 (c.readReg .rax) (signExtend32 (UInt32.ofNat 0)) = false := by
        rw [holds_signedLt_zero, hax, toNat_small hvlt]; exact decide_eq_false hbig63
      obtain ⟨f5, e5⟩ := ShellAt.run_cmpI h7 (j := 0) (by rw [hA.storeArg]; try rfl)
        (by rw [hA.storeArg]) c f4 hc7
      have e6 := ShellAt.step_lea h48 (j := 0) (by rw [hA.storeTag]; rfl) c f5
      have hlea : (atIdx .rax 1 .rax .one).eval c = slotWord v := by
        simp only [slotWord, show v < 2 ^ 63 by omega, ↓reduceIte]
        simp only [MemAddr.eval, IndexReg.gpr, Scale.word, hax]
        rw [show signExtend32 (UInt32.ofNat 1) = UInt64.ofNat 1 by decide,
          show (1 : Word) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
        congr 1
        omega
      rw [hlea] at e6
      rcases store_tail (s := s) hA (b := 48) (.inl rfl) (c := c.setReg .rax (slotWord v)) (fl := f5) (i := i)
          hrbp hr15 with ⟨c', fl', e7, hm, h15, hr⟩ | ⟨f, ef⟩
      · refine .inl ⟨_, c', fl', run_comp (run_comp e4 e5) (run_comp (run_one e6) e7), hm, h15,
          fun r h1 h2 => ?_⟩
        rw [hr r h1]
        cases r <;> first | exact absurd rfl h2 | rfl
      · exact .inr ⟨_, _, Nat.lt_succ_self _, _, f, run_comp (run_comp e4 e5) (run_one e6), ef⟩

/-! ## The loop (blocks 4, 5, 23–32, 6, 7, 48, 49) -/

private theorem exe_args_loop (hE : ExeAt P s) (hA : ArgBlocksAt P) {args : List (List Nat)} (hargs : ArgsOk args)
    (hlen : args.length = s.arity) {sp0 : Word} :
    ∀ (rem i : Nat) (acc : List Nat) {core : Core} {fl : ByteEval.Flags} {n : Nat} {σ : List Sys},
      i + rem = s.arity →
      acc.length = i →
      ArgBlock core.memory sp0 args (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a) →
      core.readReg .r12 = sp0 + 8 →
      core.readReg .rbp = UInt64.ofNat s.layout.stackTop →
      core.readReg .r13 = UInt64.ofNat s.layout.stackTop →
      core.readReg .r14 = UInt64.ofNat s.layout.regionStart →
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop →
      core.readReg .r15 = UInt64.ofNat i →
      (∀ k < 5, core.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * k)) =
        (acc[k]?.map slotWord).getD 0) →
      FileIn P core.memory →
      TraceN P.image n ⟨core, P.addr 4 0, fl⟩ σ →
      match parseArgsListBig (args.drop i) with
      | .bad => ReportsMsg s.arity .numeral σ
      | .ok rest =>
        σ = [] ∨
        ∃ core' fl' n', TraceN P.image n' ⟨core', P.addr 8 0, fl'⟩ σ ∧ ArgsDone P s sp0 args (acc ++ rest) core' := by
  intro rem
  induction rem with
  | zero =>
    intro i acc core fl n σ hi _ hab hr12 hrbp hr13 hr14 hrsp hr15 hslots hfile ht
    have hieq : i = s.arity := by omega
    subst hieq
    have hdrop : args.drop s.arity = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]
    simp only [parseArgsListBig, List.append_nil]
    have har : s.arity ≤ 5 := hE.arity
    have hge : Condition.holds .unsignedGe .w64 (core.readReg .r15) (signExtend32 (UInt32.ofNat s.arity)) = true := by
      rw [hr15, sx_ofNat (by omega), holds_unsignedGe]; exact decide_eq_true (Nat.le_refl _)
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := P) (b := 4) (j := 0) hE.lt (by eb hE 4 Plain.PB.block_loopHead)
      (by eb hE 4 Plain.PB.block_loopHead) core fl hge
    rcases TraceN.through e1 ht with rfl | ⟨-, ht1⟩
    · exact .inl rfl
    exact .inr ⟨core, f1, _, ht1, ⟨hrbp, hr12, hr13, hr14, hrsp,
      fun k hk => by rw [UInt64.ofNat_add]; exact hslots k hk, hfile, hab⟩⟩
  | succ rem ih =>
    intro i acc core fl n σ hi haccLen hab hr12 hrbp hr13 hr14 hrsp hr15 hslots hfile ht
    have har : s.arity ≤ 5 := hE.arity
    have hL := hE.numbers
    have hd : dataBase = 268435456 := rfl
    have hilt : i < args.length := by omega
    have hdrop : args.drop i = args[i] :: args.drop (i + 1) := List.drop_eq_getElem_cons hilt
    have hgeF : Condition.holds .unsignedGe .w64 (core.readReg .r15) (signExtend32 (UInt32.ofNat s.arity)) = false := by
      rw [hr15, sx_ofNat (by omega), holds_unsignedGe, toNat_small (by omega), toNat_small (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨f1, e1⟩ := ShellAt.run_cmpI (P := P) (b := 4) (j := 0) hE.lt (by eb hE 4 Plain.PB.block_loopHead)
      (by eb hE 4 Plain.PB.block_loopHead) core fl hgeF
    have hnil_goal : match parseArgsListBig (args.drop i) with
        | .bad => ReportsMsg s.arity .numeral []
        | .ok rest => ([] : List Sys) = [] ∨
            ∃ core' fl' n', TraceN P.image n' ⟨core', P.addr 8 0, fl'⟩ [] ∧
              ArgsDone P s sp0 args (acc ++ rest) core' := by
      cases parseArgsListBig (args.drop i)
      · exact .inl rfl
      · exact writeSeq_nil 2 _ _
    rcases TraceN.through e1 ht with rfl | ⟨-, ht1⟩
    · exact hnil_goal
    -- block 5: rsi := argv[i + 1]; call parse
    rcases ShellAt.step_load64 (P := P) (b := 5) (j := 0) hE.lt (by eb hE 5 Plain.PB.block_parseArg) core f1 with
      ⟨ptr, hptr, e2⟩ | ⟨_, efault⟩
    · let c1 := core.setReg .rsi ptr
      rcases TraceN.through (run_one e2) ht1 with rfl | ⟨-, ht2⟩
      · exact hnil_goal
      have ecall := ShellAt.step_call (P := P) (b := 5) (j := 1) hE.lt (t := UInt32.ofNat 23)
        (by eb hE 5 Plain.PB.block_parseArg) (s := ⟨c1, P.addr 5 1, f1⟩) rfl
      cases hw : c1.memory.write64? (c1.readReg .rsp - 8) (P.addr 5 2) with
      | error _ =>
        rw [hw] at ecall
        have := TraceN.nil_of_step_fault ecall ht2; subst this; exact hnil_goal
      | ok mem1 =>
        rw [hw] at ecall
        rcases TraceN.through (run_one ecall) ht2 with rfl | ⟨-, ht3⟩
        · exact hnil_goal
        have heq248 : UInt64.ofNat s.layout.shellTop - 8 = UInt64.ofNat s.layout.stackTop + UInt64.ofNat 248 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega),
              show (8 : Word).toNat = 8 from rfl]; omega),
            toNat_small (by omega), show (8 : Word).toNat = 8 from rfl,
            ← UInt64.ofNat_add, toNat_small (by omega)]
          omega
        have hmem1Eq : mem1 = core.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 248) (P.addr 5 2) := by
          have hc1sp : c1.readReg .rsp = UInt64.ofNat s.layout.shellTop := hrsp
          rw [hc1sp, heq248] at hw; exact write?_ok hw
        have hfile1 : FileIn P mem1 := by
          rw [hmem1Eq]; exact exe_write_scratch_file hE (by decide) hfile
        have hout1 : ∀ a, OutsideSegments s.layout.segments a ∧ CanonicalUser a → mem1.bytes a = core.memory.bytes a := by
          intro a ho; rw [hmem1Eq]; exact exe_write_scratch_outside hE (by decide) a ho.1
        have hab1 := argBlock_congr hout1 hab
        have hptrEq : ptr = core.memory.read64 (sp0 + UInt64.ofNat (8 * (i + 2))) := by
          have heval : (atIdx .r12 8 .r15 .eight).eval core = sp0 + UInt64.ofNat (8 * (i + 2)) := by
            simp only [MemAddr.eval, hr12, IndexReg.gpr, Scale.word, hr15]
            rw [show signExtend32 (UInt32.ofNat 8) = UInt64.ofNat 8 by decide,
              show (8 : Word) = UInt64.ofNat 8 from rfl,
              ← UInt64.ofNat_mul, UInt64.add_assoc, UInt64.add_assoc,
              ← UInt64.ofNat_add, ← UInt64.ofNat_add]
            congr 1; congr 1; omega
          rw [read64?_value hptr, heval]
        have hptrEq1 : ptr = mem1.read64 (sp0 + UInt64.ofNat (8 * (i + 2))) := by
          obtain ⟨argc, _, _, h3, _, _, h6, _⟩ := hab
          rw [hptrEq]
          symm
          apply read64_congr hout1
          intro b hb; rw [slot_add]
          rcases h3 with ⟨rfl, rfl⟩ | rfl
          · simp at hilt
          · exact h6 (i + 2) (by omega) b hb
        have ⟨_, _, _, _, _, hstr1, _, _⟩ := hab1
        obtain ⟨_, hbytes1, hnul1⟩ := hstr1 i args[i] (List.getElem?_eq_getElem hilt)
        rw [← hptrEq1] at hbytes1 hnul1
        have hretW : mem1.read64 (UInt64.ofNat s.layout.shellTop - 8) = P.addr 5 2 := by
          rw [hmem1Eq, ← heq248]; exact write_read64_same _ _ _
        let c2 : Core := { c1.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with memory := mem1 }
        change TraceN P.image _ ⟨{ c1.setReg .rsp (c1.readReg .rsp - 8) with memory := mem1 }, P.addr 23 0, f1⟩ σ at ht3
        rw [show c1.readReg .rsp = UInt64.ofNat s.layout.shellTop from hrsp] at ht3
        change TraceN P.image _ ⟨c2, P.addr 23 0, f1⟩ σ at ht3
        have haOk : ∀ b ∈ args[i], 0 < b ∧ b < 256 := hargs args[i] (List.getElem_mem hilt)
        rcases exe_parse_run hE haOk (ptr := ptr) (sp := UInt64.ofNat s.layout.shellTop - 8)
            (retAddr := P.addr 5 2) (core := c2) (fl := f1) hbytes1 hnul1 rfl rfl hretW with
          ⟨mp, c3, f3, hrunP, hmemP, hspP, hsavedP, hresP⟩ | ⟨mp, hfaultP⟩
        · rcases TraceN.through hrunP ht3 with rfl | ⟨-, ht4⟩
          · exact hnil_goal
          have hrbp3 : c3.readReg .rbp = UInt64.ofNat s.layout.stackTop := by
            rw [hsavedP .rbp (by simp)]; exact hrbp
          have hr15_3 : c3.readReg .r15 = UInt64.ofNat i := by
            rw [hsavedP .r15 (by simp)]; exact hr15
          have hap := after_parse hE hA (a := args[i]) (c := c3) (fl := f3) hrbp3 hr15_3 hresP
          have hbig := parseBig_of args[i]
          cases hpb : parseArgBytesBig args[i] with
          | bad =>
            rw [hpb] at hap
            obtain ⟨m5, f5, e5⟩ := hap
            rw [hdrop]
            simp only [parseArgsListBig, hpb]
            rcases TraceN.through e5 ht4 with rfl | ⟨-, ht5⟩
            · exact writeSeq_nil 2 _ _
            exact exe_report_path hE .numeral (by rw [hmemP]; exact hfile1) ht5
          | ok v =>
            rw [hpb] at hap
            rcases hap with ⟨m5, c5, f5, e5, hm5, hr15_5, hregs5⟩ | ⟨m5, hf5⟩
            · rcases TraceN.through e5 ht4 with rfl | ⟨-, ht5⟩
              · exact hnil_goal
              have hfile5 : FileIn P c5.memory := by
                rw [hm5, hmemP]; exact exe_write_scratch_file hE (by omega) hfile1
              have hab5 : ArgBlock c5.memory sp0 args (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a) := by
                apply argBlock_congr _ hab1
                intro a ho
                rw [hm5, hmemP]
                exact exe_write_scratch_outside hE (by omega) a ho.1
              have hslots5 : ∀ k < 5, c5.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * k)) =
                  (((acc ++ [v])[k]?).map slotWord).getD 0 := by
                intro k hk
                rw [hm5, hmemP]
                change (({ c1.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with memory := mem1 } : Core).memory.write
                  .w64 _ _).read64 _ = _
                by_cases hki : k = i
                · subst hki
                  rw [write_read64_same, List.getElem?_append_right (by omega)]
                  simp [haccLen]
                · rw [write_read64_apart]
                  · show mem1.read64 _ = _
                    rw [hmem1Eq, write_read64_apart]
                    · rw [hslots k hk]
                      by_cases hlt' : k < i
                      · rw [List.getElem?_append_left (by omega)]
                      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [haccLen]; omega)]
                    · intro b1 hb1 b2 hb2 heq
                      have h1 := congrArg UInt64.toNat heq
                      rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                        ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                        toNat_small (by omega), toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
                      simp [Width.bytes] at hb2; omega
                  · intro b1 hb1 b2 hb2 heq
                    have h1 := congrArg UInt64.toNat heq
                    rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                      ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                      toNat_small (by omega), toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
                    simp [Width.bytes] at hb2; omega
              have hrsp5 : c5.readReg .rsp = UInt64.ofNat s.layout.shellTop := by
                rw [hregs5 .rsp (by decide) (by decide), hspP]; exact UInt64.sub_add_cancel _ _
              have hrec := ih (i + 1) (acc ++ [v]) (by omega) (by simp [haccLen]) hab5
                ((hregs5 .r12 (by decide) (by decide)).trans ((hsavedP .r12 (by simp)).trans hr12))
                ((hregs5 .rbp (by decide) (by decide)).trans ((hsavedP .rbp (by simp)).trans hrbp))
                ((hregs5 .r13 (by decide) (by decide)).trans ((hsavedP .r13 (by simp)).trans hr13))
                ((hregs5 .r14 (by decide) (by decide)).trans ((hsavedP .r14 (by simp)).trans hr14))
                hrsp5 hr15_5 hslots5 hfile5 ht5
              rw [hdrop]
              simp only [parseArgsListBig, hpb]
              cases hrest : parseArgsListBig (args.drop (i + 1)) with
              | bad => rw [hrest] at hrec; exact hrec
              | ok rest =>
                rw [hrest] at hrec
                rcases hrec with h | ⟨core', fl', n', ht', hA'⟩
                · exact .inl h
                · rw [List.append_assoc, List.singleton_append] at hA'
                  exact .inr ⟨core', fl', n', ht', hA'⟩
            · have := TraceN.nil_of_faults hf5 ht4; subst this; exact hnil_goal
        · have := TraceN.nil_of_faults hfaultP ht3; subst this; exact hnil_goal
    · have := TraceN.nil_of_step_fault efault ht1; subst this; exact hnil_goal

/-! ## From block 2 -/

/-- Block 2 up to its `cmp`: `rbx` holds `argc`, `r12` the `argv` base, the stack and region
registers are set, the five slots are zero, and only scratch bytes changed. -/
private theorem exe_args_setup (hE : ExeAt P s) {core : Core} {fl : ByteEval.Flags} (hfile : FileIn P core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 2 0, fl⟩ σ) :
    σ = [] ∨ ∃ c fl' n', TraceN P.image n' ⟨c, P.addr 2 12, fl'⟩ σ ∧
      c.readReg .rbx = core.memory.read64 (core.readReg .rsp) ∧
      c.readReg .r12 = core.readReg .rsp + 8 ∧
      c.readReg .rsp = UInt64.ofNat s.layout.shellTop ∧
      c.readReg .rbp = UInt64.ofNat s.layout.stackTop ∧
      c.readReg .r13 = UInt64.ofNat s.layout.stackTop ∧
      c.readReg .r14 = UInt64.ofNat s.layout.regionStart ∧
      (∀ k < 5, c.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * k)) = 0) ∧
      FileIn P c.memory ∧
      (∀ a, OutsideSegments s.layout.segments a → c.memory.bytes a = core.memory.bytes a) := by
  have hb2 : blockAt P.prog 2 = blockAt (X86.Exe.shell s) 2 :=
    hE.block 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : 2 < P.prog.blocks.size := hE.lt
  rcases ShellAt.step_load64 (P := P) (b := 2) (j := 0) h2 (by rw [hb2, Plain.PB.block_args]; rfl) core fl with
    ⟨argcW, hargcW, e0⟩ | ⟨_, efault⟩
  · let a1 := core.setReg .rbx argcW
    have e1 := ShellAt.step_lea (P := P) (b := 2) (j := 1) h2 (by rw [hb2, Plain.PB.block_args]; rfl) a1 fl
    let a2 := a1.setReg .r12 ((SB.at_ .rsp 8).eval a1)
    have e2 := ShellAt.step_movI (P := P) (b := 2) (j := 2) h2 (r := .rsp) (v := s.layout.shellTop)
      (by rw [hb2, Plain.PB.block_args]; rfl) a2 fl
    let a3 := a2.setReg .rsp (UInt64.ofNat s.layout.shellTop)
    have e3 := ShellAt.step_movI (P := P) (b := 2) (j := 3) h2 (r := .rbp) (v := s.layout.stackTop)
      (by rw [hb2, Plain.PB.block_args]; rfl) a3 fl
    let a4 := a3.setReg .rbp (UInt64.ofNat s.layout.stackTop)
    have e4 := ShellAt.step_movI (P := P) (b := 2) (j := 4) h2 (r := .rax) (v := 0)
      (by rw [hb2, Plain.PB.block_args]; rfl) a4 fl
    let a5 := a4.setReg .rax 0
    rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2)
        (run_comp (run_one e3) (run_one e4))))) ht with rfl | ⟨-, ht3⟩
    · exact .inl rfl
    rcases ShellAt.step_store64 (P := P) (b := 2) (j := 5) h2 (by rw [hb2, Plain.PB.block_args]; rfl) a5 fl with
      ⟨m0, hm0, s0⟩ | ⟨_, ef⟩
    · let b0 : Core := { a5 with memory := m0 }
      rcases ShellAt.step_store64 (P := P) (b := 2) (j := 6) h2 (by rw [hb2, Plain.PB.block_args]; rfl) b0 fl with
        ⟨m1, hm1, s1⟩ | ⟨_, ef⟩
      · let b1 : Core := { b0 with memory := m1 }
        rcases ShellAt.step_store64 (P := P) (b := 2) (j := 7) h2 (by rw [hb2, Plain.PB.block_args]; rfl) b1 fl with
          ⟨m2, hm2, s2⟩ | ⟨_, ef⟩
        · let b2 : Core := { b1 with memory := m2 }
          rcases ShellAt.step_store64 (P := P) (b := 2) (j := 8) h2 (by rw [hb2, Plain.PB.block_args]; rfl) b2 fl with
            ⟨m3, hm3, s3⟩ | ⟨_, ef⟩
          · let b3 : Core := { b2 with memory := m3 }
            rcases ShellAt.step_store64 (P := P) (b := 2) (j := 9) h2 (by rw [hb2, Plain.PB.block_args]; rfl) b3 fl with
              ⟨m4, hm4, s4⟩ | ⟨_, ef⟩
            · let b4 : Core := { b3 with memory := m4 }
              have e10 := ShellAt.step_movI (P := P) (b := 2) (j := 10) h2 (r := .r14) (v := s.layout.regionStart)
                (by rw [hb2, Plain.PB.block_args]; rfl) b4 fl
              let b5 := b4.setReg .r14 (UInt64.ofNat s.layout.regionStart)
              have e11 := ShellAt.step_movI (P := P) (b := 2) (j := 11) h2 (r := .r13) (v := s.layout.stackTop)
                (by rw [hb2, Plain.PB.block_args]; rfl) b5 fl
              let b6 := b5.setReg .r13 (UInt64.ofNat s.layout.stackTop)
              rcases TraceN.through (run_comp (run_one s0) (run_comp (run_one s1) (run_comp (run_one s2)
                  (run_comp (run_one s3) (run_comp (run_one s4) (run_comp (run_one e10) (run_one e11))))))) ht3 with
                rfl | ⟨-, ht4⟩
              · exact .inl rfl
              have hL := hE.numbers
              have hd : dataBase = 268435456 := rfl
              have hevalRbp : ∀ (c : Core) (d : Nat), c.readReg .rbp = UInt64.ofNat s.layout.stackTop →
                  d < 2 ^ 31 → (SB.at_ .rbp d).eval c = UInt64.ofNat s.layout.stackTop + UInt64.ofNat d := by
                intro c d hrb hd'; rw [eval_at c .rbp (sx_ofNat hd'), hrb]
              have heqM0 : m0 = core.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 0) 0 := by
                rw [hevalRbp a5 0 rfl (by decide)] at hm0; exact write?_ok hm0
              have heqM1 : m1 = m0.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 8) 0 := by
                rw [hevalRbp b0 8 rfl (by decide)] at hm1; exact write?_ok hm1
              have heqM2 : m2 = m1.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 16) 0 := by
                rw [hevalRbp b1 16 rfl (by decide)] at hm2; exact write?_ok hm2
              have heqM3 : m3 = m2.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 24) 0 := by
                rw [hevalRbp b2 24 rfl (by decide)] at hm3; exact write?_ok hm3
              have heqM4 : m4 = m3.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 32) 0 := by
                rw [hevalRbp b3 32 rfl (by decide)] at hm4; exact write?_ok hm4
              have hout : ∀ a, OutsideSegments s.layout.segments a → m4.bytes a = core.memory.bytes a := by
                intro a ho
                rw [heqM4, exe_write_scratch_outside hE (off := 32) (by decide) a ho,
                    heqM3, exe_write_scratch_outside hE (off := 24) (by decide) a ho,
                    heqM2, exe_write_scratch_outside hE (off := 16) (by decide) a ho,
                    heqM1, exe_write_scratch_outside hE (off := 8) (by decide) a ho,
                    heqM0, exe_write_scratch_outside hE (off := 0) (by decide) a ho]
              have hfileM4 : FileIn P m4 := by
                rw [heqM4]; apply exe_write_scratch_file hE (off := 32) (by decide)
                rw [heqM3]; apply exe_write_scratch_file hE (off := 24) (by decide)
                rw [heqM2]; apply exe_write_scratch_file hE (off := 16) (by decide)
                rw [heqM1]; apply exe_write_scratch_file hE (off := 8) (by decide)
                rw [heqM0]; exact exe_write_scratch_file hE (off := 0) (by decide) hfile
              have hsep : ∀ (a b : Nat), a ≠ b → a < 5 → b < 5 →
                  ∀ i < 8, ∀ j < Width.w64.bytes,
                    UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * a) + UInt64.ofNat i ≠
                    UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * b) + UInt64.ofNat j := by
                intro a b hab' ha' hb' i hi j hj heq
                have h1 := congrArg UInt64.toNat heq
                rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                  ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                  toNat_small (by omega), toNat_small (by simp [Width.bytes] at hj; omega)] at h1
                simp [Width.bytes] at hj; omega
              have hslots : ∀ k < 5, m4.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * k)) = 0 := by
                intro k hk
                match k with
                | 0 =>
                  rw [heqM4, write_read64_apart (hsep 0 4 (by decide) (by decide) (by decide)),
                      heqM3, write_read64_apart (hsep 0 3 (by decide) (by decide) (by decide)),
                      heqM2, write_read64_apart (hsep 0 2 (by decide) (by decide) (by decide)),
                      heqM1, write_read64_apart (hsep 0 1 (by decide) (by decide) (by decide)),
                      heqM0, write_read64_same]
                | 1 =>
                  rw [heqM4, write_read64_apart (hsep 1 4 (by decide) (by decide) (by decide)),
                      heqM3, write_read64_apart (hsep 1 3 (by decide) (by decide) (by decide)),
                      heqM2, write_read64_apart (hsep 1 2 (by decide) (by decide) (by decide)),
                      heqM1, write_read64_same]
                | 2 =>
                  rw [heqM4, write_read64_apart (hsep 2 4 (by decide) (by decide) (by decide)),
                      heqM3, write_read64_apart (hsep 2 3 (by decide) (by decide) (by decide)),
                      heqM2, write_read64_same]
                | 3 =>
                  rw [heqM4, write_read64_apart (hsep 3 4 (by decide) (by decide) (by decide)),
                      heqM3, write_read64_same]
                | 4 => rw [heqM4, write_read64_same]
                | k' + 5 => omega
              have hrbx : b6.readReg .rbx = core.memory.read64 (core.readReg .rsp) := by
                change argcW = _
                rw [read64?_value hargcW, eval_at core .rsp (by decide), show UInt64.ofNat 0 = 0 from rfl,
                  UInt64.add_zero]
              have hr12 : b6.readReg .r12 = core.readReg .rsp + 8 := by
                show (SB.at_ .rsp 8).eval a1 = _
                rw [eval_at a1 .rsp (by decide)]; rfl
              exact .inr ⟨b6, fl, _, ht4, hrbx, hr12, rfl, rfl, rfl, rfl, hslots, hfileM4, hout⟩
            · rcases TraceN.through (run_comp (run_one s0) (run_comp (run_one s1) (run_comp (run_one s2)
                (run_one s3)))) ht3 with rfl | ⟨-, ht'⟩
              · exact .inl rfl
              · exact .inl (TraceN.nil_of_step_fault ef ht')
          · rcases TraceN.through (run_comp (run_one s0) (run_comp (run_one s1) (run_one s2))) ht3 with
              rfl | ⟨-, ht'⟩
            · exact .inl rfl
            · exact .inl (TraceN.nil_of_step_fault ef ht')
        · rcases TraceN.through (run_comp (run_one s0) (run_one s1)) ht3 with rfl | ⟨-, ht'⟩
          · exact .inl rfl
          · exact .inl (TraceN.nil_of_step_fault ef ht')
      · rcases TraceN.through (run_one s0) ht3 with rfl | ⟨-, ht'⟩
        · exact .inl rfl
        · exact .inl (TraceN.nil_of_step_fault ef ht')
    · exact .inl (TraceN.nil_of_step_fault ef ht3)
  · exact .inl (TraceN.nil_of_step_fault efault ht)

/-- **The argument run** from block 2 with the loader's argument block at `rsp`: the trace is
empty, or reports a wrong count, or (with the right count) reports a non-numeral, or is empty or
reaches block 8 in `ArgsDone` for the arguments read as naturals of any size. -/
theorem exe_args_run (hE : ExeAt P s) (hA : ArgBlocksAt P) {args : List (List Nat)} (hargs : ArgsOk args)
    {core : Core} {fl : ByteEval.Flags} (hfile : FileIn P core.memory)
    (hab : ArgBlock core.memory (core.readReg .rsp) args
      (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a))
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 2 0, fl⟩ σ) :
    σ = [] ∨
    (args.length ≠ s.arity ∨ args = []) ∧ ReportsMsg s.arity .count σ ∨
    args.length = s.arity ∧
      match parseArgsListBig args with
      | .bad => ReportsMsg s.arity .numeral σ
      | .ok ns => σ = [] ∨ ∃ core' fl' n', TraceN P.image n' ⟨core', P.addr 8 0, fl'⟩ σ ∧
          ArgsDone P s (core.readReg .rsp) args ns core' := by
  rcases exe_args_setup hE hfile ht with rfl | ⟨c, fl4, n4, ht4, hrbx, hr12, hrsp, hrbp, hr13, hr14, hslots, hfileC, hout⟩
  · exact .inl rfl
  have hb2 : blockAt P.prog 2 = blockAt (X86.Exe.shell s) 2 :=
    hE.block 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have habC := argBlock_congr (fun a ho => hout a ho.1) hab
  obtain ⟨argc, hargcLt, hargcRead, hargcCase, -, -, -, -⟩ := hab
  have har : s.arity ≤ 5 := hE.arity
  have hbx : c.readReg .rbx = UInt64.ofNat argc := hrbx.trans hargcRead
  have hseAp1 : signExtend32 (UInt32.ofNat (s.arity + 1)) = UInt64.ofNat (s.arity + 1) := sx_ofNat (by omega)
  by_cases hcnt : argc = s.arity + 1
  · have hargsLen : args.length = s.arity := by
      rcases hargcCase with ⟨h0, _⟩ | h1 <;> omega
    have hcNeF : Condition.holds .ne .w64 (c.readReg .rbx) (signExtend32 (UInt32.ofNat (s.arity + 1))) = false := by
      rw [hbx, hseAp1, hcnt]; simp [Condition.holds]
    obtain ⟨f5, e12⟩ := ShellAt.run_cmpI (P := P) (b := 2) (j := 12) hE.lt
      (by rw [hb2, Plain.PB.block_args]; rfl) (by rw [hb2, Plain.PB.block_args]) c fl4 hcNeF
    have e13 := ShellAt.step_movI (P := P) (b := 3) (j := 0) hE.lt (r := .r15) (v := 0)
      (by eb hE 3 Plain.PB.block_loopInit) c f5
    let c7 := c.setReg .r15 0
    have e14 := ShellAt.step_jump (P := P) (b := 3) hE.lt (t := UInt32.ofNat 4)
      (by eb hE 3 Plain.PB.block_loopInit) (s := ⟨c7, P.addr 3 1, f5⟩) (by eb hE 3 Plain.PB.block_loopInit)
    rcases TraceN.through (run_comp e12 (run_comp (run_one e13) (run_one e14))) ht4 with rfl | ⟨-, ht5⟩
    · exact .inl rfl
    have hslots0 : ∀ k < 5, c7.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * k)) =
        (([] : List Nat)[k]?.map slotWord).getD 0 := fun k hk => hslots k hk
    have hloop := exe_args_loop hE hA hargs hargsLen (sp0 := core.readReg .rsp) s.arity 0 [] (core := c7)
      (Nat.zero_add _) rfl habC hr12 hrbp hr13 hr14 hrsp rfl hslots0 hfileC ht5
    rw [List.drop_zero] at hloop
    refine .inr (.inr ⟨hargsLen, ?_⟩)
    cases hpa : parseArgsListBig args with
    | bad => rw [hpa] at hloop; exact hloop
    | ok ns =>
      rw [hpa] at hloop
      simpa using hloop
  · have hwrong : args.length ≠ s.arity ∨ args = [] := by
      rcases hargcCase with ⟨_, hemp⟩ | h1
      · exact .inr hemp
      · exact .inl (by omega)
    have hbxNe : c.readReg .rbx ≠ UInt64.ofNat (s.arity + 1) := by
      rw [hbx]
      apply ne_of_toNat
      rw [toNat_small (by omega), toNat_small (by omega)]
      exact hcnt
    have hcNeT : Condition.holds .ne .w64 (c.readReg .rbx) (signExtend32 (UInt32.ofNat (s.arity + 1))) = true := by
      rw [hseAp1, holds_ne]
      simpa using hbxNe
    obtain ⟨f5, e12⟩ := ShellAt.run_cmpI (P := P) (b := 2) (j := 12) hE.lt
      (by rw [hb2, Plain.PB.block_args]; rfl) (by rw [hb2, Plain.PB.block_args]) c fl4 hcNeT
    rcases TraceN.through e12 ht4 with rfl | ⟨-, ht5⟩
    · exact .inl rfl
    exact .inr (.inl ⟨hwrong, exe_report_path hE .count hfileC ht5⟩)

end

/-- **The cells shell's argument run** (`exe_args_run` for `cellsAt ce`). -/
theorem cells_args_run {input : X86.Exe.Input} (ce : Certified input) {args : List (List Nat)}
    (hargs : ArgsOk args) {core : Core} {fl : ByteEval.Flags} (hfile : FileIn (cellsAt ce) core.memory)
    (hab : ArgBlock core.memory (core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a))
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cellsAt ce).addr 2 0, fl⟩ σ) :
    σ = [] ∨
    (args.length ≠ input.arity ∨ args = []) ∧ ReportsMsg input.arity .count σ ∨
    args.length = input.arity ∧
      match parseArgsListBig args with
      | .bad => ReportsMsg input.arity .numeral σ
      | .ok ns => σ = [] ∨ ∃ core' fl' n', TraceN ce.bytes n' ⟨core', (cellsAt ce).addr 8 0, fl'⟩ σ ∧
          ArgsDone (cellsAt ce) (cellsSpec ce) (core.readReg .rsp) args ns core' :=
  exe_args_run (cellsExeAt ce) (cellsArgBlocks ce) hargs hfile hab ht

end IxCC.X86.Exe.Cells
