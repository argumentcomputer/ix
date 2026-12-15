import IxCC.Exe.Cells.SafeShared
import IxCC.X86.Exe.Cells.Proof.RunArgs

/-! # Safe Simulation of the Cells Argument Parser and Loop (`IxCC.Exe.Cells.SafeArgs`)

Polymorphic over `(P : ShellAt)` holding `--exe`'s blocks (`hE : ExeAt P s`) and the cells
argument-storage blocks (`hA : ArgBlocksAt P`) with `64 ≤ P.origin`:
- `exe_safe_parse`: safe simulation of `B.parse` (blocks 23–32),
- `exe_safe_args`: safe simulation from block 2 (`args`) through the argument loop (blocks 2–7,
  23–32, 48–49) to either `exe_safe_report` (wrong count or bad numeral) or block 8 (`callInit`)
  in `ArgsDone` with the header-excluded `ArgBlock` intact. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Plain (parseArgBytes parseDigitsAux parseArgBytesBig parseArgsListBig)
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open SB CB

local macro "eb " h:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [ExeAt.block $h $b (by decide) (by decide) (by decide) (by decide)
      (by decide), $l:term]; try rfl))

theorem argBlock_weaken {m : Memory} {sp0 : Word} {args : List (List Nat)} {p q : Word → Prop}
    (hpq : ∀ a, p a → q a) (hab : ArgBlock m sp0 args p) : ArgBlock m sp0 args q :=
  let ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  ⟨argc, h1, h2, h3, h4, h5, fun k hk b hb => hpq _ (h6 k hk b hb),
    fun i a ha j hj => hpq _ (h7 i a ha j hj)⟩

theorem argsDone_withPerms {P : ShellAt} {s : Spec} {sp0 : Word} {args : List (List Nat)}
    {ns : List Nat} {c : Core} {rp wp : Word → Bool}
    (hd : ArgsDone P s sp0 args ns c) :
    ArgsDone P s sp0 args ns (c.withPerms rp wp) :=
  ⟨hd.rbp, hd.r12, hd.r13, hd.r14, hd.rsp,
    fun k hk => by
      change (c.memory.withPerms rp wp).read64 _ = _
      unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hd.slots k hk,
    hd.file, ArgBlock.withPerms hd.argv rp wp⟩

private theorem parse_ovf_iff (acc d : Nat) :
    (2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ 10 * (acc % 2 ^ 64) ∨ 2 ^ 64 ≤ 10 * (acc % 2 ^ 64) % 2 ^ 64 + d) ↔
      2 ^ 64 ≤ acc * 10 + d := by
  by_cases h1 : 2 ^ 64 ≤ acc
  · constructor <;> intro _ <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64)]
    by_cases h2 : 2 ^ 64 ≤ 10 * acc
    · constructor <;> intro _ <;> omega
    · rw [Nat.mod_eq_of_lt (by omega : 10 * acc < 2 ^ 64)]
      omega

private theorem parse_mod_step (acc d : Nat) :
    ((10 * (acc % 2 ^ 64)) % 2 ^ 64 + d) % 2 ^ 64 = (acc * 10 + d) % 2 ^ 64 := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm 10 acc,
    ← Nat.add_mod]

private theorem saved_setReg {c : Core} {r' : GPR} {v : Word}
    (h : r' = .rax ∨ r' = .rcx ∨ r' = .rdx ∨ r' = .rsi ∨ r' = .rdi ∨ r' = .r8 ∨
      r' = .r9 ∨ r' = .rsp) :
    ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
      (c.setReg r' v).readReg r = c.readReg r := by
  intro r hr
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr;
     rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

private theorem holds_signedLt_zero (v : Word) :
    Condition.holds .signedLt .w64 v (signExtend32 (UInt32.ofNat 0)) =
      decide (2 ^ 63 ≤ v.toNat) := by
  have hv := v.toNat_lt
  rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide]
  show decide (Width.w64.signedValue v < Width.w64.signedValue 0) = _
  rw [signedValue_w64, signedValue_w64, show (0 : Word).toNat = 0 from rfl,
    ite_eq_left (show (0 : Nat) < 9223372036854775808 by decide)]
  apply decide_eq_decide.mpr
  by_cases h : v.toNat < 9223372036854775808
  · rw [ite_eq_left h]; constructor <;> intro _ <;> omega
  · rw [ite_eq_right h]; constructor <;> intro _ <;> omega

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
      · simp only [h, ↓reduceIte]; exact ⟨trivial, trivial⟩
      · simp only [h, ↓reduceIte]; exact ⟨m, rfl, by omega⟩

section GenericArgs
variable {P : ShellAt} {s : Spec} (hE : ExeAt P s) (h64 : 64 ≤ P.origin)

/-! ## Section 1: Safe Simulation of `B.parse` (Blocks 23–32) -/

include hE h64 in
private theorem exe_safe_parseLoop {a : List Nat} (ha : ∀ b ∈ a, 0 < b ∧ b < 256)
    {ptr retAddr : Word} (hnh : ∀ i ≤ a.length, ¬ HeaderAddr (ptr + UInt64.ofNat i)) :
    ∀ (rem idx acc : Nat) {core : Core} {fl : ByteEval.Flags},
      idx + rem = a.length →
      (∀ i < a.length, core.memory.bytes (ptr + UInt64.ofNat i) = UInt8.ofNat a[i]!) →
      core.memory.bytes (ptr + UInt64.ofNat a.length) = 0 →
      core.readReg .rsi = ptr + UInt64.ofNat idx →
      core.readReg .rax = UInt64.ofNat (acc % 2 ^ 64) →
      core.readReg .r9 = (if 2 ^ 64 ≤ acc then 1 else 0) →
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 →
      core.memory.read64 (UInt64.ofNat s.layout.shellTop - 8) = retAddr →
      ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image s.layout.segments m ⟨core, P.addr 24 0, fl⟩
          ⟨core'.withPerms noHeaderR (inSegsW s.layout.segments), retAddr, fl'⟩ ∧
        core'.memory = core.memory ∧
        core'.readReg .rsp = UInt64.ofNat s.layout.shellTop ∧
        (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
          core'.readReg r = core.readReg r) ∧
        match parseDigitsAux acc (a.drop idx) with
        | none => core'.readReg .rdx = 2
        | some total =>
          if total < 2 ^ 64 then core'.readReg .rdx = 0 ∧ core'.readReg .rax = UInt64.ofNat total
          else core'.readReg .rdx = 1 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc core fl hsum _ hnul hsi hax hr9 hrsp hret
    have hidx : idx = a.length := by omega
    subst hidx
    rw [List.drop_length]
    have e0 := safe_load8 h64 (segs := s.layout.segments) (b := 24) (j := 0) (hE.lt (by decide))
      (by eb hE 24 Plain.PB.block_parseLoop) core fl
      (by
        rw [c_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi]
        exact hnh _ (Nat.le_refl _))
    let c0 := core.setReg .rcx (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core)))
    have hcx0 : c0.readReg .rcx = 0 := by
      apply UInt64.toNat_inj.mp
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core))).toNat = 0
      rw [load8_toNat, c_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl,
        UInt64.add_zero, hsi, hnul]; rfl
    have hc24 : Condition.holds .eq .w64 (c0.readReg .rcx)
        (signExtend32 (UInt32.ofNat 0)) = true := by rw [hcx0]; decide
    obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 24) (j := 1)
      (hE.lt (by decide)) (by eb hE 24 Plain.PB.block_parseLoop)
      (by eb hE 24 Plain.PB.block_parseLoop) c0 fl hc24
    have e2 := safe_movR h64 (segs := s.layout.segments) (b := 31) (j := 0) (hE.lt (by decide))
      (d := .rdx) (s := .r9) (by eb hE 31 Plain.PB.block_parseDone) c0 f1
    let c1 := c0.setReg .rdx (c0.readReg .r9)
    have e3 := safe_ret h64 (segs := s.layout.segments) (b := 31) (j := 1) (hE.lt (by decide))
      (by eb hE 31 Plain.PB.block_parseDone) (by eb hE 31 Plain.PB.block_parseDone) c1 f1
      (fun j hj => by
        rw [show c1.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 from hrsp]
        exact exe_shellTop_sub8_notHeader hE hj)
    rw [show c1.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 from hrsp,
      show c1.memory = core.memory from rfl, hret] at e3
    let c2 := c1.setReg .rsp ((UInt64.ofNat s.layout.shellTop - 8) + 8)
    refine ⟨_, c2, f1, e0 ⟫ e1 ⟫ e2 ⟫ e3, rfl, UInt64.sub_add_cancel _ _,
      fun r hr' => (saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) r hr').trans
        ((saved_setReg (.inr (.inr (.inl rfl))) r hr').trans
          (saved_setReg (.inr (.inl rfl)) r hr')), ?_⟩
    simp only [parseDigitsAux]
    by_cases hlt : acc < 2 ^ 64
    · simp only [hlt, ↓reduceIte]
      have hgeF : ¬ 2 ^ 64 ≤ acc := by omega
      exact ⟨by change core.readReg .r9 = 0; rw [hr9, ite_eq_right hgeF],
             by change core.readReg .rax = _; rw [hax, Nat.mod_eq_of_lt hlt]⟩
    · simp only [hlt, ↓reduceIte]
      have hgeT : 2 ^ 64 ≤ acc := by omega
      change core.readReg .r9 = 1; rw [hr9, ite_eq_left hgeT]
  | succ rem ih =>
    intro idx acc core fl hsum hbytes hnul hsi hax hr9 hrsp hret
    have hlt : idx < a.length := by omega
    have hdrop : a.drop idx = a[idx] :: a.drop (idx + 1) := List.drop_eq_getElem_cons hlt
    have e0 := safe_load8 h64 (segs := s.layout.segments) (b := 24) (j := 0) (hE.lt (by decide))
      (by eb hE 24 Plain.PB.block_parseLoop) core fl
      (by
        rw [c_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi]
        exact hnh idx (by omega))
    let c0 := core.setReg .rcx (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core)))
    have hmem : a[idx] ∈ a := List.getElem_mem hlt
    have hbPos := (ha _ hmem).1
    have hbLt := (ha _ hmem).2
    have hcxVal : (c0.readReg .rcx).toNat = a[idx] := by
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core))).toNat = a[idx]
      rw [load8_toNat, c_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl,
        UInt64.add_zero, hsi, hbytes idx hlt, getElem!_pos a idx hlt]
      exact Nat.mod_eq_of_lt hbLt
    have hc24 : Condition.holds .eq .w64 (c0.readReg .rcx)
        (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_eq]
      have hne : c0.readReg .rcx ≠ 0 := ne_of_toNat (by rw [hcxVal]; show a[idx] ≠ 0; omega)
      simpa using hne
    obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 24) (j := 1)
      (hE.lt (by decide)) (by eb hE 24 Plain.PB.block_parseLoop)
      (by eb hE 24 Plain.PB.block_parseLoop) c0 fl hc24
    obtain ⟨f2, e2⟩ := safe_alu h64 (segs := s.layout.segments) (b := 25) (j := 0)
      (hE.lt (by decide)) (by eb hE 25 Plain.PB.block_parseDigit) c0 f1
    let c1 := c0.writeReg .w64 .rcx
      (AluOp.sub.eval (c0.readReg .rcx) (signExtend32 (UInt32.ofNat 48)))
    have hcx1 : c1.readReg .rcx = c0.readReg .rcx - 48 := by
      change c0.readReg .rcx - signExtend32 (UInt32.ofNat 48) = _
      rw [show signExtend32 (UInt32.ofNat 48) = 48 by decide]
    by_cases hdig : 48 ≤ a[idx] ∧ a[idx] ≤ 57
    · have hcx1Nat : (c1.readReg .rcx).toNat = a[idx] - 48 := by
        rw [hcx1, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hcxVal]; exact hdig.1),
          hcxVal]; rfl
      have hc25 : Condition.holds .unsignedGt .w64 (c1.readReg .rcx)
          (signExtend32 (UInt32.ofNat 9)) = false := by
        rw [show signExtend32 (UInt32.ofNat 9) = 9 by decide, holds_unsignedGt, hcx1Nat]
        exact decide_eq_false (by
          show ¬ (9 : Word).toNat < a[idx] - 48
          rw [show (9 : Word).toNat = 9 from rfl]; omega)
      obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 25) (j := 1)
        (hE.lt (by decide)) (by eb hE 25 Plain.PB.block_parseDigit)
        (by eb hE 25 Plain.PB.block_parseDigit) c1 f2 hc25
      have e4 := safe_movI h64 (segs := s.layout.segments) (b := 26) (j := 0) (hE.lt (by decide))
        (r := .r8) (v := 10) (by eb hE 26 Plain.PB.block_parseMul) c1 f3
      let c2 := c1.setReg .r8 10
      obtain ⟨f5, e5⟩ := safe_umul64 h64 (segs := s.layout.segments) (b := 26) (j := 1)
        (hE.lt (by decide)) (r := .r8) (by eb hE 26 Plain.PB.block_parseMul) c2 f3
      let prod := 10 * (acc % 2 ^ 64)
      have hprodEq : (c2.readReg .r8).toNat * (c2.readReg .rax).toNat = prod := by
        have hax2 : c2.readReg .rax = UInt64.ofNat (acc % 2 ^ 64) := hax
        rw [hax2, show (c2.readReg .r8).toNat = 10 from rfl,
          toNat_small (Nat.mod_lt _ (by decide))]
      let c3 := (c2.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg
        .rdx (UInt64.ofNat (prod / 2 ^ 64))
      have e5' : SafeByteRun P.image s.layout.segments 1 ⟨c2, P.addr 26 1, f3⟩
          ⟨c3.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 26 2, f5⟩ := by
        simpa [c3, hprodEq] using e5
      have hcx3 : c3.readReg .rcx = UInt64.ofNat (a[idx] - 48) :=
        UInt64.toNat_inj.mp (by
          rw [show c3.readReg .rcx = c1.readReg .rcx from rfl, hcx1Nat, toNat_small (by omega)])
      have hdxLt : prod / 2 ^ 64 < 2 ^ 64 := by
        have : acc % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide); omega
      have hto28 : ∃ (m28 : Nat) (c28 : Core) (f28 : ByteEval.Flags),
          SafeByteRun P.image s.layout.segments m28 ⟨c3, P.addr 26 2, f5⟩
            ⟨c28.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 28 0, f28⟩ ∧
          c28.memory = core.memory ∧ c28.readReg .rsi = ptr + UInt64.ofNat idx ∧
          c28.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 ∧
          c28.readReg .rax = UInt64.ofNat (prod % 2 ^ 64) ∧
          c28.readReg .rcx = UInt64.ofNat (a[idx] - 48) ∧
          c28.readReg .r9 = (if 2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ prod then 1 else 0) ∧
          (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
            c28.readReg r = core.readReg r) := by
        have hsaved3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
            c3.readReg r = core.readReg r := by
          intro r hr'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        by_cases hov1 : 2 ^ 64 ≤ prod
        · have hdxNe : c3.readReg .rdx ≠ 0 := ne_of_toNat (by
            show (UInt64.ofNat (prod / 2 ^ 64)).toNat ≠ 0; rw [toNat_small hdxLt]; omega)
          have hc26 : Condition.holds .ne .w64 (c3.readReg .rdx)
              (signExtend32 (UInt32.ofNat 0)) = true := by
            rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_ne]
            simpa using hdxNe
          obtain ⟨f6, e6⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 26) (j := 2)
            (hE.lt (by decide)) (by eb hE 26 Plain.PB.block_parseMul)
            (by eb hE 26 Plain.PB.block_parseMul) c3 f5 hc26
          have e7 := safe_movI h64 (segs := s.layout.segments) (b := 27) (j := 0)
            (hE.lt (by decide)) (r := .r9) (v := 1) (by eb hE 27 Plain.PB.block_parseOvf1) c3 f6
          have e8 := safe_jump h64 (segs := s.layout.segments) (b := 27) (j := 1)
            (hE.lt (by decide)) (by eb hE 27 Plain.PB.block_parseOvf1)
            (by eb hE 27 Plain.PB.block_parseOvf1) (c3.setReg .r9 1) f6
          exact ⟨_, c3.setReg .r9 1, f6, e6 ⟫ e7 ⟫ e8, rfl, hsi, hrsp, rfl, hcx3,
            by simp only [hov1, or_true, ↓reduceIte]; rfl,
            fun r hr' => (saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
              r hr').trans (hsaved3 r hr')⟩
        · have hdx0 : c3.readReg .rdx = 0 := UInt64.toNat_inj.mp (by
            show (UInt64.ofNat (prod / 2 ^ 64)).toNat = 0; rw [toNat_small hdxLt]; omega)
          have hc26 : Condition.holds .ne .w64 (c3.readReg .rdx)
              (signExtend32 (UInt32.ofNat 0)) = false := by rw [hdx0]; decide
          obtain ⟨f6, e6⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 26) (j := 2)
            (hE.lt (by decide)) (by eb hE 26 Plain.PB.block_parseMul)
            (by eb hE 26 Plain.PB.block_parseMul) c3 f5 hc26
          exact ⟨_, c3, f6, e6, rfl, hsi, hrsp, rfl, hcx3,
            by change core.readReg .r9 = _; simp only [hr9, hov1, or_false], hsaved3⟩
      obtain ⟨m28, c28, f28, h28, hmem28, hsi28, hrsp28, hax28, hcx28, hr9_28, hsaved28⟩ := hto28
      let d := a[idx] - 48
      let nextAcc := acc * 10 + d
      have haddSum : c28.readReg .rax + c28.readReg .rcx = UInt64.ofNat (nextAcc % 2 ^ 64) := by
        rw [hax28, hcx28, ← UInt64.ofNat_add]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        show (prod % 2 ^ 64 + d) % 2 ^ 64 = (acc * 10 + d) % 2 ^ 64 % 2 ^ 64
        rw [Nat.mod_mod, parse_mod_step]
      have hsum28 : (c28.readReg .rax).toNat + (c28.readReg .rcx).toNat = prod % 2 ^ 64 + d := by
        rw [hax28, hcx28, toNat_small (Nat.mod_lt _ (by decide)), toNat_small (by omega)]
      let c28' := c28.setReg .rax (c28.readReg .rax + c28.readReg .rcx)
      let f28' := ByteEval.aluFlags .add .w64 (c28.readReg .rax) (c28.readReg .rcx)
      have hto30 : ∃ (m30 : Nat) (c30 : Core) (f30 : ByteEval.Flags),
          SafeByteRun P.image s.layout.segments m30 ⟨c28, P.addr 28 0, f28⟩
            ⟨c30.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 30 0, f30⟩ ∧
          c30.memory = core.memory ∧ c30.readReg .rsi = ptr + UInt64.ofNat idx ∧
          c30.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 ∧
          c30.readReg .rax = UInt64.ofNat (nextAcc % 2 ^ 64) ∧
          c30.readReg .r9 = (if 2 ^ 64 ≤ nextAcc then 1 else 0) ∧
          (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
            c30.readReg r = core.readReg r) := by
        by_cases hov2 : 2 ^ 64 ≤ prod % 2 ^ 64 + d
        · have hbr28 := safe_addCarry (segs := s.layout.segments) h64 (b := 28) (j := 0)
            (hE.lt (by decide)) (by eb hE 28 Plain.PB.block_parseAdd)
            (by eb hE 28 Plain.PB.block_parseAdd) c28 f28 (taken := true)
            (by rw [hsum28]; exact decide_eq_true hov2)
          have e29 := safe_movI h64 (segs := s.layout.segments) (b := 29) (j := 0)
            (hE.lt (by decide)) (r := .r9) (v := 1)
            (by eb hE 29 Plain.PB.block_parseOvf2) c28' f28'
          have e29j := safe_jump h64 (segs := s.layout.segments) (b := 29) (j := 1)
            (hE.lt (by decide)) (by eb hE 29 Plain.PB.block_parseOvf2)
            (by eb hE 29 Plain.PB.block_parseOvf2) (c28'.setReg .r9 1) f28'
          have hgeNext : 2 ^ 64 ≤ nextAcc := (parse_ovf_iff acc d).mp (.inr (.inr hov2))
          exact ⟨_, c28'.setReg .r9 1, f28', hbr28 ⟫ e29 ⟫ e29j, hmem28, hsi28, hrsp28,
            haddSum, by simp only [hgeNext, ↓reduceIte]; rfl,
            fun r hr' => (saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
              r hr').trans ((saved_setReg (.inl rfl) r hr').trans (hsaved28 r hr'))⟩
        · have hbr28 := safe_addCarry (segs := s.layout.segments) h64 (b := 28) (j := 0)
            (hE.lt (by decide)) (by eb hE 28 Plain.PB.block_parseAdd)
            (by eb hE 28 Plain.PB.block_parseAdd) c28 f28 (taken := false)
            (by rw [hsum28]; exact decide_eq_false hov2)
          have hr9Next : c28'.readReg .r9 = (if 2 ^ 64 ≤ nextAcc then 1 else 0) := by
            change c28.readReg .r9 = _
            rw [hr9_28]
            have hiff : (2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ prod) ↔ 2 ^ 64 ≤ nextAcc := by
              constructor
              · intro h; exact (parse_ovf_iff acc d).mp (h.elim .inl (fun h' => .inr (.inl h')))
              · intro h; rcases (parse_ovf_iff acc d).mpr h with h' | h' | h'
                · exact .inl h'
                · exact .inr h'
                · exact absurd h' hov2
            by_cases hp : 2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ prod
            · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
            · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.mpr h))]
          exact ⟨_, c28', f28', hbr28, hmem28, hsi28, hrsp28, haddSum, hr9Next,
            fun r hr' => (saved_setReg (.inl rfl) r hr').trans (hsaved28 r hr')⟩
      obtain ⟨m30, c30, f30, h30, hmem30, hsi30, hrsp30, hax30, hr9_30, hsaved30⟩ := hto30
      obtain ⟨f31, e30⟩ := safe_alu h64 (segs := s.layout.segments) (b := 30) (j := 0)
        (hE.lt (by decide)) (by eb hE 30 Plain.PB.block_parseNext) c30 f30
      let c31 := c30.writeReg .w64 .rsi
        (AluOp.add.eval (c30.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
      have e30j := safe_jump h64 (segs := s.layout.segments) (b := 30) (j := 1)
        (hE.lt (by decide)) (by eb hE 30 Plain.PB.block_parseNext)
        (by eb hE 30 Plain.PB.block_parseNext) c31 f31
      have hsi31 : c31.readReg .rsi = ptr + UInt64.ofNat (idx + 1) := by
        show c30.readReg .rsi + signExtend32 (UInt32.ofNat 1) = _
        rw [hsi30, c_signExtend32_ofNat (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      obtain ⟨mR, core', fl', hrest, hmemR, hspR, hsavedR, hresR⟩ :=
        ih (idx + 1) nextAcc (core := c31) (fl := f31) (by omega)
          (by rw [show c31.memory = core.memory from hmem30]; exact hbytes)
          (by rw [show c31.memory = core.memory from hmem30]; exact hnul)
          hsi31 hax30 hr9_30 hrsp30
          (by rw [show c31.memory = core.memory from hmem30]; exact hret)
      refine ⟨_, core', fl',
        (e0 ⟫ e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5' ⟫ h28 ⟫ h30 ⟫ e30 ⟫ e30j) ⟫ hrest,
        hmemR.trans hmem30, hspR,
        fun r hr' => (hsavedR r hr').trans
          ((saved_setReg (.inr (.inr (.inr (.inl rfl)))) r hr').trans (hsaved30 r hr')), ?_⟩
      rw [hdrop]; simp only [parseDigitsAux, hdig, and_self, ↓reduceIte]; exact hresR
    · have hcx1Gt : 9 < (c1.readReg .rcx).toNat := by
        rw [hcx1]
        have hsub : (c0.readReg .rcx - 48).toNat = (2 ^ 64 - 48 + a[idx]) % 2 ^ 64 := by
          rw [UInt64.toNat_sub, hcxVal]; rfl
        rw [hsub]
        by_cases hlt48 : a[idx] < 48
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show 2 ^ 64 - 48 + a[idx] = 2 ^ 64 + (a[idx] - 48) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      have hc25 : Condition.holds .unsignedGt .w64 (c1.readReg .rcx)
          (signExtend32 (UInt32.ofNat 9)) = true := by
        rw [show signExtend32 (UInt32.ofNat 9) = 9 by decide, holds_unsignedGt]
        exact decide_eq_true hcx1Gt
      obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 25) (j := 1)
        (hE.lt (by decide)) (by eb hE 25 Plain.PB.block_parseDigit)
        (by eb hE 25 Plain.PB.block_parseDigit) c1 f2 hc25
      have e4 := safe_movI h64 (segs := s.layout.segments) (b := 32) (j := 0) (hE.lt (by decide))
        (r := .rdx) (v := 2) (by eb hE 32 Plain.PB.block_parseBad) c1 f3
      let c2 := c1.setReg .rdx 2
      have e5 := safe_ret h64 (segs := s.layout.segments) (b := 32) (j := 1) (hE.lt (by decide))
        (by eb hE 32 Plain.PB.block_parseBad) (by eb hE 32 Plain.PB.block_parseBad) c2 f3
        (fun j hj => by
          rw [show c2.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 from hrsp]
          exact exe_shellTop_sub8_notHeader hE hj)
      rw [show c2.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 from hrsp,
        show c2.memory = core.memory from rfl, hret] at e5
      let c3 := c2.setReg .rsp ((UInt64.ofNat s.layout.shellTop - 8) + 8)
      refine ⟨_, c3, f3, e0 ⟫ e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5, rfl, UInt64.sub_add_cancel _ _,
        fun r hr' => (saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) r hr').trans
          ((saved_setReg (.inr (.inr (.inl rfl))) r hr').trans
            ((saved_setReg (.inr (.inl rfl)) r hr').trans
              (saved_setReg (.inr (.inl rfl)) r hr'))), ?_⟩
      rw [hdrop]; simp only [parseDigitsAux, hdig, ↓reduceIte]; rfl

include hE h64 in
theorem exe_safe_parse {a : List Nat} (ha : ∀ b ∈ a, 0 < b ∧ b < 256)
    {ptr retAddr : Word} {core : Core} {fl : ByteEval.Flags}
    (hbytes : ∀ i < a.length, core.memory.bytes (ptr + UInt64.ofNat i) = UInt8.ofNat a[i]!)
    (hnul : core.memory.bytes (ptr + UInt64.ofNat a.length) = 0)
    (hnh : ∀ i ≤ a.length, ¬ HeaderAddr (ptr + UInt64.ofNat i))
    (hsi : core.readReg .rsi = ptr)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8)
    (hret : core.memory.read64 (UInt64.ofNat s.layout.shellTop - 8) = retAddr) :
    ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags),
      SafeByteRun P.image s.layout.segments m ⟨core, P.addr 23 0, fl⟩
        ⟨core'.withPerms noHeaderR (inSegsW s.layout.segments), retAddr, fl'⟩ ∧
      core'.memory = core.memory ∧
      core'.readReg .rsp = UInt64.ofNat s.layout.shellTop ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
        core'.readReg r = core.readReg r) ∧
      match parseArgBytes a with
      | .ok v => core'.readReg .rdx = 0 ∧ core'.readReg .rax = UInt64.ofNat v
      | .overflow => core'.readReg .rdx = 1
      | .bad => core'.readReg .rdx = 2 := by
  have e0 := safe_movI h64 (segs := s.layout.segments) (b := 23) (j := 0) (hE.lt (by decide))
    (r := .rax) (v := 0) (by eb hE 23 Plain.PB.block_parse) core fl
  let c0 := core.setReg .rax 0
  have e1 := safe_movI h64 (segs := s.layout.segments) (b := 23) (j := 1) (hE.lt (by decide))
    (r := .r9) (v := 0) (by eb hE 23 Plain.PB.block_parse) c0 fl
  let c1 := c0.setReg .r9 0
  have e2 := safe_load8 h64 (segs := s.layout.segments) (b := 23) (j := 2) (hE.lt (by decide))
    (by eb hE 23 Plain.PB.block_parse) c1 fl
    (by
      rw [c_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change ¬ HeaderAddr (core.readReg .rsi)
      rw [hsi]; simpa using hnh 0 (Nat.zero_le _))
  let c2 := c1.setReg .rcx (Width.w8.truncate (c1.memory.read .w8 ((SB.at_ .rsi).eval c1)))
  have hsaved2 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR),
      c2.readReg r = core.readReg r :=
    fun r hr' => (saved_setReg (.inr (.inl rfl)) r hr').trans
      ((saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) r hr').trans
        (saved_setReg (.inl rfl) r hr'))
  cases a with
  | nil =>
    have hcx0 : c2.readReg .rcx = 0 := by
      apply UInt64.toNat_inj.mp
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval c1))).toNat = 0
      rw [load8_toNat, c_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl,
        UInt64.add_zero]
      change (core.memory.bytes (core.readReg .rsi)).toNat = 0
      rw [hsi]; simpa using congrArg UInt8.toNat hnul
    have hc23 : Condition.holds .eq .w64 (c2.readReg .rcx)
        (signExtend32 (UInt32.ofNat 0)) = true := by rw [hcx0]; decide
    obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 23) (j := 3)
      (hE.lt (by decide)) (by eb hE 23 Plain.PB.block_parse)
      (by eb hE 23 Plain.PB.block_parse) c2 fl hc23
    have e4 := safe_movI h64 (segs := s.layout.segments) (b := 32) (j := 0) (hE.lt (by decide))
      (r := .rdx) (v := 2) (by eb hE 32 Plain.PB.block_parseBad) c2 f3
    let c3 := c2.setReg .rdx 2
    have e5 := safe_ret h64 (segs := s.layout.segments) (b := 32) (j := 1) (hE.lt (by decide))
      (by eb hE 32 Plain.PB.block_parseBad) (by eb hE 32 Plain.PB.block_parseBad) c3 f3
      (fun j hj => by
        rw [show c3.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 from hrsp]
        exact exe_shellTop_sub8_notHeader hE hj)
    rw [show c3.readReg .rsp = UInt64.ofNat s.layout.shellTop - 8 from hrsp,
      show c3.memory = core.memory from rfl, hret] at e5
    let c4 := c3.setReg .rsp ((UInt64.ofNat s.layout.shellTop - 8) + 8)
    exact ⟨_, c4, f3, e0 ⟫ e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ e5, rfl, UInt64.sub_add_cancel _ _,
      fun r hr' => (saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) r hr').trans
        ((saved_setReg (.inr (.inr (.inl rfl))) r hr').trans (hsaved2 r hr')), rfl⟩
  | cons b bs =>
    have hb0 := ha b List.mem_cons_self
    have hcxVal : (c2.readReg .rcx).toNat = b := by
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval c1))).toNat = b
      rw [load8_toNat, c_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl,
        UInt64.add_zero]
      change (core.memory.bytes (core.readReg .rsi)).toNat = b
      rw [hsi]
      have h0 := hbytes 0 (Nat.zero_lt_succ _)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
      simp only [List.getElem!_cons_zero] at h0
      rw [h0]; exact Nat.mod_eq_of_lt hb0.2
    have hc23 : Condition.holds .eq .w64 (c2.readReg .rcx)
        (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, Cells.holds_eq]
      have hne : c2.readReg .rcx ≠ 0 := ne_of_toNat (by rw [hcxVal]; show b ≠ 0; omega)
      simpa using hne
    obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 23) (j := 3)
      (hE.lt (by decide)) (by eb hE 23 Plain.PB.block_parse)
      (by eb hE 23 Plain.PB.block_parse) c2 fl hc23
    obtain ⟨mL, core', fl', hL, hmemL, hspL, hsavedL, hresL⟩ :=
      exe_safe_parseLoop hE h64 ha hnh (b :: bs).length 0 0 (core := c2) (fl := f3)
        (Nat.zero_add _) hbytes hnul
        (by show core.readReg .rsi = ptr + 0; rw [hsi, UInt64.add_zero])
        rfl (by simp; rfl) hrsp hret
    refine ⟨_, core', fl', (e0 ⟫ e1 ⟫ e2 ⟫ e3) ⟫ hL, hmemL, hspL,
      fun r hr' => (hsavedL r hr').trans (hsaved2 r hr'), ?_⟩
    simp only [parseArgBytes]
    rw [List.drop_zero] at hresL
    cases hpd : parseDigitsAux 0 (b :: bs) with
    | none => rw [hpd] at hresL; exact hresL
    | some total =>
      rw [hpd] at hresL
      by_cases hlt : total < 2 ^ 64
      · simp only [hlt, ↓reduceIte] at hresL ⊢; exact hresL
      · simp only [hlt, ↓reduceIte] at hresL ⊢; exact hresL

/-! ## Section 2: Safe Slot Storage (Blocks 6, 7, 48, 49) -/

include hE h64 in
private theorem exe_safe_store_tail (hA : ArgBlocksAt P) {b : Nat} (hb : b = 48 ∨ b = 49)
    {c : Core} {fl : ByteEval.Flags} {i : Nat} (hi : i < 5)
    (hrbp : c.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hr15 : c.readReg .r15 = UInt64.ofNat i) :
    ∃ (c' : Core) (fl' : ByteEval.Flags),
      SafeByteRun P.image s.layout.segments 3 ⟨c, P.addr b 1, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 4 0, fl'⟩ ∧
      c'.memory = c.memory.write .w64
        (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i)) (c.readReg .rax) ∧
      c'.readReg .r15 = UInt64.ofNat (i + 1) ∧
      (∀ r, r ≠ .r15 → c'.readReg r = c.readReg r) := by
  have hbnd : b < P.prog.blocks.size := by rcases hb with rfl | rfl <;> (have := hA.size; omega)
  have hi1 : (blockAt P.prog b).instructions[1]? = some (st (atIdx .rbp 0 .r15 .eight) .rax) := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have hi2 : (blockAt P.prog b).instructions[2]? = some (addI .r15 1) := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have hterm : (blockAt P.prog b).terminator = .jump (UInt32.ofNat 4) := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have hsz : (blockAt P.prog b).instructions.size = 3 := by
    rcases hb with rfl | rfl <;> simp only [hA.storeTag, hA.storeZero] <;> rfl
  have heval : (atIdx .rbp 0 .r15 .eight).eval c =
      UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i) := by
    simp only [MemAddr.eval, hrbp, IndexReg.gpr, Scale.word, hr15]
    rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.add_zero,
      show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul, Nat.mul_comm i 8]
  have e1 := safe_store64 h64 (segs := s.layout.segments) hbnd (j := 1) hi1 c fl
    (fun o ho => by
      rw [heval, UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_inStack hE (by omega))
  let c1 : Core :=
    { c with memory := c.memory.write .w64 ((atIdx .rbp 0 .r15 .eight).eval c) (c.readReg .rax) }
  obtain ⟨f2, e2⟩ := safe_alu h64 (segs := s.layout.segments) hbnd (j := 2) hi2 c1 fl
  let c2 := c1.writeReg .w64 .r15
    (AluOp.add.eval (c1.readReg .r15) (signExtend32 (UInt32.ofNat 1)))
  have e3 := safe_jump h64 (segs := s.layout.segments) hbnd (j := 3) hsz hterm c2 f2
  refine ⟨c2, f2, e1 ⟫ e2 ⟫ e3, ?_, ?_, ?_⟩
  · show c1.memory = _; rw [← heval]
  · simp only [c2, c1, Core.writeReg, Core.readReg, Core.setReg, Registers.set,
      AluOp.eval, BEq.rfl, ↓reduceIte]
    rw [show c.registers .r15 = UInt64.ofNat i from hr15,
      c_signExtend32_ofNat (by decide), ← UInt64.ofNat_add]
  · intro r hr; cases r <;> first | exact absurd rfl hr | rfl

include hE h64 in
private theorem exe_safe_after_parse (hA : ArgBlocksAt P) {a : List Nat} {c : Core}
    {fl : ByteEval.Flags} {i : Nat} (hi : i < 5)
    (hrbp : c.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hr15 : c.readReg .r15 = UInt64.ofNat i)
    (hres : match parseArgBytes a with
      | .ok v => c.readReg .rdx = 0 ∧ c.readReg .rax = UInt64.ofNat v
      | .overflow => c.readReg .rdx = 1
      | .bad => c.readReg .rdx = 2) :
    match parseArgBytesBig a with
    | .bad => ∃ m fl', SafeByteRun P.image s.layout.segments m ⟨c, P.addr 5 2, fl⟩
        ⟨c.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 39 0, fl'⟩
    | .ok v => ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image s.layout.segments m ⟨c, P.addr 5 2, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 4 0, fl'⟩ ∧
        c'.memory = c.memory.write .w64
          (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i)) (slotWord v) ∧
        c'.readReg .r15 = UInt64.ofNat (i + 1) ∧
        (∀ r, r ≠ .r15 → r ≠ .rax → c'.readReg r = c.readReg r) := by
  have hbig := parseBig_of a
  have h6 : 6 < P.prog.blocks.size := by have := hA.size; omega
  have h7 : 7 < P.prog.blocks.size := by have := hA.size; omega
  have h48 : 48 < P.prog.blocks.size := by have := hA.size; omega
  have h49 : 49 < P.prog.blocks.size := by have := hA.size; omega
  have zero_path : ∀ (f0 : ByteEval.Flags) (m0 : Nat),
      SafeByteRun P.image s.layout.segments m0 ⟨c, P.addr 5 2, fl⟩
        ⟨c.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 49 0, f0⟩ →
      ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun P.image s.layout.segments m ⟨c, P.addr 5 2, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW s.layout.segments), P.addr 4 0, fl'⟩ ∧
        c'.memory = c.memory.write .w64
          (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * i)) 0 ∧
        c'.readReg .r15 = UInt64.ofNat (i + 1) ∧
        (∀ r, r ≠ .r15 → r ≠ .rax → c'.readReg r = c.readReg r) := by
    intro f0 m0 hr0
    have e0 := safe_movI h64 (segs := s.layout.segments) h49 (j := 0) (r := .rax) (v := 0)
      (by rw [hA.storeZero]; rfl) c f0
    obtain ⟨c', fl', e1, hm, h15, hr⟩ :=
      exe_safe_store_tail hE h64 hA (b := 49) (.inr rfl) hi
        (c := c.setReg .rax 0) (fl := f0) hrbp hr15
    refine ⟨_, c', fl', hr0 ⟫ e0 ⟫ e1, hm, h15, fun r h1 h2 => ?_⟩
    rw [hr r h1]; cases r <;> first | exact absurd rfl h2 | rfl
  cases hpa : parseArgBytes a with
  | bad =>
    rw [hpa] at hres hbig; rw [hbig]; dsimp only
    have hc5 : Condition.holds .ne .w64 (c.readReg .rdx)
        (signExtend32 (UInt32.ofNat 0)) = true := by rw [hres]; decide
    obtain ⟨f4, e4⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 5) (j := 2)
      (hE.lt (by decide)) (by eb hE 5 Plain.PB.block_parseArg)
      (by eb hE 5 Plain.PB.block_parseArg) c fl hc5
    have hc6 : Condition.holds .eq .w64 (c.readReg .rdx)
        (signExtend32 (UInt32.ofNat 1)) = false := by rw [hres]; decide
    obtain ⟨f5, e5⟩ := safe_cmpI h64 (segs := s.layout.segments) h6 (j := 0)
      (by rw [hA.parseErr]; rfl) (by rw [hA.parseErr]) c f4 hc6
    exact ⟨_, f5, e4 ⟫ e5⟩
  | overflow =>
    rw [hpa] at hres hbig
    obtain ⟨v, hv, hge⟩ := hbig
    rw [hv]; dsimp only
    have hsw : slotWord v = 0 := by
      simp only [slotWord, show ¬ v < 2 ^ 63 by omega, ↓reduceIte]
    rw [hsw]
    have hc5 : Condition.holds .ne .w64 (c.readReg .rdx)
        (signExtend32 (UInt32.ofNat 0)) = true := by rw [hres]; decide
    obtain ⟨f4, e4⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 5) (j := 2)
      (hE.lt (by decide)) (by eb hE 5 Plain.PB.block_parseArg)
      (by eb hE 5 Plain.PB.block_parseArg) c fl hc5
    have hc6 : Condition.holds .eq .w64 (c.readReg .rdx)
        (signExtend32 (UInt32.ofNat 1)) = true := by rw [hres]; decide
    obtain ⟨f5, e5⟩ := safe_cmpI h64 (segs := s.layout.segments) h6 (j := 0)
      (by rw [hA.parseErr]; rfl) (by rw [hA.parseErr]) c f4 hc6
    exact zero_path f5 _ (e4 ⟫ e5)
  | ok v =>
    rw [hpa] at hres hbig
    obtain ⟨hdx0, hax⟩ := hres
    rw [hbig.1]; dsimp only
    have hc5 : Condition.holds .ne .w64 (c.readReg .rdx)
        (signExtend32 (UInt32.ofNat 0)) = false := by rw [hdx0]; decide
    obtain ⟨f4, e4⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 5) (j := 2)
      (hE.lt (by decide)) (by eb hE 5 Plain.PB.block_parseArg)
      (by eb hE 5 Plain.PB.block_parseArg) c fl hc5
    have hvlt := hbig.2
    by_cases hbig63 : 2 ^ 63 ≤ v
    · have hsw : slotWord v = 0 := by
        simp only [slotWord, show ¬ v < 2 ^ 63 by omega, ↓reduceIte]
      rw [hsw]
      have hc7 : Condition.holds .signedLt .w64 (c.readReg .rax)
          (signExtend32 (UInt32.ofNat 0)) = true := by
        rw [holds_signedLt_zero, hax, toNat_small hvlt]; exact decide_eq_true hbig63
      obtain ⟨f5, e5⟩ := safe_cmpI h64 (segs := s.layout.segments) h7 (j := 0)
        (by rw [hA.storeArg]; rfl) (by rw [hA.storeArg]) c f4 hc7
      exact zero_path f5 _ (e4 ⟫ e5)
    · have hc7 : Condition.holds .signedLt .w64 (c.readReg .rax)
          (signExtend32 (UInt32.ofNat 0)) = false := by
        rw [holds_signedLt_zero, hax, toNat_small hvlt]; exact decide_eq_false hbig63
      obtain ⟨f5, e5⟩ := safe_cmpI h64 (segs := s.layout.segments) h7 (j := 0)
        (by rw [hA.storeArg]; rfl) (by rw [hA.storeArg]) c f4 hc7
      have e6 := safe_lea h64 (segs := s.layout.segments) h48 (j := 0)
        (by rw [hA.storeTag]; rfl) c f5
      have hlea : (atIdx .rax 1 .rax .one).eval c = slotWord v := by
        simp only [slotWord, show v < 2 ^ 63 by omega, ↓reduceIte, MemAddr.eval, IndexReg.gpr,
          Scale.word, hax]
        rw [c_signExtend32_ofNat (by decide), show (1 : Word) = UInt64.ofNat 1 from rfl,
          ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
        congr 1; omega
      rw [hlea] at e6
      obtain ⟨c', fl', e7, hm, h15, hr⟩ :=
        exe_safe_store_tail hE h64 hA (b := 48) (.inl rfl) hi
          (c := c.setReg .rax (slotWord v)) (fl := f5) hrbp hr15
      refine ⟨_, c', fl', e4 ⟫ e5 ⟫ e6 ⟫ e7, hm, h15, fun r h1 h2 => ?_⟩
      rw [hr r h1]; cases r <;> first | exact absurd rfl h2 | rfl

/-! ## Section 3: Safe Simulation of the Argument Loop and Block 2 -/

include hE h64 in
private theorem exe_safe_args_loop (hA : ArgBlocksAt P)
    (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    {args : List (List Nat)} (hargs : ArgsOk args) (hlen : args.length = s.arity) {sp0 : Word}
    {img : ByteArray} (hag : ExecAgree P.image img) :
    ∀ (rem i : Nat) (acc : List Nat) {core : Core} {fl : ByteEval.Flags} {k : Nat}
      {s_img t_img : ByteEval.State} {σ : List Sys} {Q : Prop},
      i + rem = s.arity →
      acc.length = i →
      ArgBlock core.memory sp0 args
        (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) →
      core.readReg .r12 = sp0 + 8 →
      core.readReg .rbp = UInt64.ofNat s.layout.stackTop →
      core.readReg .r13 = UInt64.ofNat s.layout.stackTop →
      core.readReg .r14 = UInt64.ofNat s.layout.regionStart →
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop →
      core.readReg .r15 = UInt64.ofNat i →
      (∀ j < 5, core.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * j)) =
        (acc[j]?.map slotWord).getD 0) →
      FileIn P core.memory →
      HeaderEquiv ⟨core, P.addr 4 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      (∀ (rest : List Nat), parseArgsListBig (args.drop i) = .ok rest →
        ∀ {k' : Nat} {c' : Core} {fl' : ByteEval.Flags} {si' : ByteEval.State},
          ArgsDone P s sp0 args (acc ++ rest) c' →
          ArgBlock c'.memory sp0 args
            (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) →
          HeaderEquiv ⟨c', P.addr 8 0, fl'⟩ si' →
          (∀ a, OutsideSegments s.layout.segments a →
            si'.core.memory.bytes a = s_img.core.memory.bytes a) →
          Cert.RunN img k' si' σ t_img →
          SafeRunResult P.image img s.layout.segments ⟨c', P.addr 8 0, fl'⟩ si' t_img σ ∨ Q) →
      SafeRunResult P.image img s.layout.segments ⟨core, P.addr 4 0, fl⟩ s_img t_img σ ∨ Q := by
  intro rem
  induction rem with
  | zero =>
    intro i acc core fl k s_img t_img σ Q hi _ hab hr12 hrbp hr13 hr14 hrsp hr15 hslots hfile
      heq hr hcont
    have hieq : i = s.arity := by omega
    subst hieq
    have hdrop : args.drop s.arity = [] := List.drop_eq_nil_of_le (by omega)
    have har : s.arity ≤ 5 := hE.arity
    have hge : Condition.holds .unsignedGe .w64 (core.readReg .r15)
        (signExtend32 (UInt32.ofNat s.arity)) = true := by
      rw [hr15, c_signExtend32_ofNat (by omega), holds_unsignedGe]
      exact decide_eq_true (Nat.le_refl _)
    obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 4) (j := 0)
      (hE.lt (by decide)) (by eb hE 4 Plain.PB.block_loopHead)
      (by eb hE 4 Plain.PB.block_loopHead) core fl hge
    refine safeRun_through_bytes hag e1 heq hr fun s1 heq1 hk1 _ hr1 => ?_
    have hdone : ArgsDone P s sp0 args (acc ++ []) core := by
      rw [List.append_nil]
      exact ⟨hrbp, hr12, hr13, hr14, hrsp,
        fun j hj => by rw [UInt64.ofNat_add]; exact hslots j hj,
        hfile, argBlock_weaken (fun _ h => ⟨h.1, h.2.1⟩) hab⟩
    exact hcont [] (by rw [hdrop]; rfl) (argsDone_withPerms hdone)
      (ArgBlock.withPerms hab _ _) heq1 hk1 hr1
  | succ rem ih =>
    intro i acc core fl k s_img t_img σ Q hi haccLen hab hr12 hrbp hr13 hr14 hrsp hr15 hslots
      hfile heq hr hcont
    have har : s.arity ≤ 5 := hE.arity
    have hL := hE.numbers
    have hd : dataBase = 268435456 := rfl
    have hilt : i < args.length := by omega
    have hdrop : args.drop i = args[i] :: args.drop (i + 1) := List.drop_eq_getElem_cons hilt
    have hgeF : Condition.holds .unsignedGe .w64 (core.readReg .r15)
        (signExtend32 (UInt32.ofNat s.arity)) = false := by
      rw [hr15, c_signExtend32_ofNat (by omega), holds_unsignedGe,
        toNat_small (by omega), toNat_small (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨f1, e1⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 4) (j := 0)
      (hE.lt (by decide)) (by eb hE 4 Plain.PB.block_loopHead)
      (by eb hE 4 Plain.PB.block_loopHead) core fl hgeF
    have hevalPtr : (atIdx .r12 8 .r15 .eight).eval core = sp0 + UInt64.ofNat (8 * (i + 2)) := by
      simp only [MemAddr.eval, hr12, IndexReg.gpr, Scale.word, hr15]
      rw [c_signExtend32_ofNat (by decide), show (8 : Word) = UInt64.ofNat 8 from rfl,
        ← UInt64.ofNat_mul, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add]
      congr 1; congr 1; omega
    have ⟨argc, _, _, h3, _, _, h6, _⟩ := hab
    have hptrNH : ∀ b < 8,
        ¬ HeaderAddr ((atIdx .r12 8 .r15 .eight).eval core + UInt64.ofNat b) := by
      intro b hb
      rw [hevalPtr, UInt64.add_assoc, ← UInt64.ofNat_add]
      rcases h3 with ⟨rfl, rfl⟩ | rfl
      · simp at hilt
      · exact (h6 (i + 2) (by omega) b hb).2.2
    have e2 := safe_load64 h64 (segs := s.layout.segments) (b := 5) (j := 0) (hE.lt (by decide))
      (by eb hE 5 Plain.PB.block_parseArg) core f1 hptrNH
    let ptr := core.memory.read64 (sp0 + UInt64.ofNat (8 * (i + 2)))
    let c1 := core.setReg .rsi (core.memory.read64 ((atIdx .r12 8 .r15 .eight).eval core))
    have e3 := safe_call h64 (segs := s.layout.segments) (b := 5) (j := 1) (hE.lt (by decide))
      (t := 23) (by eb hE 5 Plain.PB.block_parseArg) c1 f1
      (fun o ho => by
        rw [show c1.readReg .rsp = UInt64.ofNat s.layout.shellTop from hrsp]
        exact exe_shellTop_sub8_inStack hE ho)
    have heq248 : UInt64.ofNat s.layout.shellTop - 8 =
        UInt64.ofNat s.layout.stackTop + UInt64.ofNat 248 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega),
          show (8 : Word).toNat = 8 from rfl]; omega),
        toNat_small (by omega), show (8 : Word).toNat = 8 from rfl,
        ← UInt64.ofNat_add, toNat_small (by omega)]
      omega
    let mem1 := core.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 248)
      (P.addr 5 2)
    let c2 : Core := { c1.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with memory := mem1 }
    have hc2Eq : ({ c1.setReg .rsp (c1.readReg .rsp - 8) with
        memory := c1.memory.write .w64 (c1.readReg .rsp - 8) (P.addr 5 2) } : Core) = c2 := by
      have hsp1 : c1.readReg .rsp = UInt64.ofNat s.layout.shellTop := hrsp
      simp only [c2, mem1, hsp1, heq248]; rfl
    rw [hc2Eq] at e3
    have hfile1 : FileIn P mem1 := exe_write_scratch_file hE (by decide) hfile
    have hout1 : ∀ a,
        (OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) →
        mem1.bytes a = core.memory.bytes a :=
      fun a ho => IxCC.Exe.Cells.exe_write_scratch_outside hE (by decide) a ho.1
    have hab1 := argBlock_congr hout1 hab
    have hptrEq1 : ptr = mem1.read64 (sp0 + UInt64.ofNat (8 * (i + 2))) := by
      symm; apply read64_congr hout1
      intro b hb; rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      rcases h3 with ⟨rfl, rfl⟩ | rfl
      · simp at hilt
      · exact h6 (i + 2) (by omega) b hb
    have ⟨_, _, _, _, _, hstr1, _, hnh1⟩ := hab1
    obtain ⟨_, hbytes1, hnul1⟩ := hstr1 i args[i] (List.getElem?_eq_getElem hilt)
    have hstrNH : ∀ j ≤ args[i].length, ¬ HeaderAddr (ptr + UInt64.ofNat j) := by
      intro j hj; rw [hptrEq1]; exact (hnh1 i args[i] (List.getElem?_eq_getElem hilt) j hj).2.2
    rw [← hptrEq1] at hbytes1 hnul1
    have hretW : mem1.read64 (UInt64.ofNat s.layout.shellTop - 8) = P.addr 5 2 := by
      show (core.memory.write .w64 _ _).read64 _ = _; rw [← heq248]; exact write_read64_same _ _ _
    have haOk : ∀ b ∈ args[i], 0 < b ∧ b < 256 := hargs args[i] (List.getElem_mem hilt)
    obtain ⟨mp, c3, f3, hrunP, hmemP, hspP, hsavedP, hresP⟩ :=
      exe_safe_parse hE h64 haOk (ptr := ptr) (retAddr := P.addr 5 2) (core := c2) (fl := f1)
        hbytes1 hnul1 hstrNH (by change core.memory.read64 _ = ptr; rw [hevalPtr]) rfl hretW
    have hrbp3 : c3.readReg .rbp = UInt64.ofNat s.layout.stackTop := by
      rw [hsavedP .rbp (by simp)]; exact hrbp
    have hr15_3 : c3.readReg .r15 = UInt64.ofNat i := by
      rw [hsavedP .r15 (by simp)]; exact hr15
    have hap := exe_safe_after_parse hE h64 hA (a := args[i]) (c := c3) (fl := f3)
      (by omega) hrbp3 hr15_3 hresP
    cases hpb : parseArgBytesBig args[i] with
    | bad =>
      rw [hpb] at hap
      obtain ⟨m5, f5, e5⟩ := hap
      exact safeRun_through_bytes hag (e1 ⟫ e2 ⟫ e3 ⟫ hrunP ⟫ e5) heq hr fun sR heqR _ _ hrR =>
        .inl (exe_safe_report hE h64 hdata64 hdataFit .numeral hag heqR hrR)
    | ok v =>
      rw [hpb] at hap
      obtain ⟨m5, c5, f5, e5, hm5, hr15_5, hregs5⟩ := hap
      have hfile5 : FileIn P c5.memory := by
        rw [hm5, hmemP]; exact exe_write_scratch_file hE (by omega) hfile1
      have hab5 : ArgBlock c5.memory sp0 args
          (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
        apply argBlock_congr _ hab1
        intro a ho; rw [hm5, hmemP]
        exact IxCC.Exe.Cells.exe_write_scratch_outside hE (by omega) a ho.1
      have hslots5 : ∀ j < 5,
          c5.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * j)) =
            (((acc ++ [v])[j]?).map slotWord).getD 0 := by
        intro j hj
        rw [hm5, hmemP]
        change (mem1.write .w64 _ _).read64 _ = _
        by_cases hji : j = i
        · subst hji
          rw [write_read64_same, List.getElem?_append_right (by omega)]
          simp [haccLen]
        · rw [write_read64_apart]
          · rw [write_read64_apart]
            · rw [hslots j hj]
              by_cases hlt' : j < i
              · rw [List.getElem?_append_left (by omega)]
              · rw [List.getElem?_eq_none (by omega),
                  List.getElem?_eq_none (by simp [haccLen]; omega)]
            · intro b1 hb1 b2 hb2 heqW
              have h1 := congrArg UInt64.toNat heqW
              rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                toNat_small (by omega),
                toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
              simp [Width.bytes] at hb2; omega
          · intro b1 hb1 b2 hb2 heqW
            have h1 := congrArg UInt64.toNat heqW
            rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
              ← UInt64.ofNat_add, ← UInt64.ofNat_add,
              toNat_small (by omega),
              toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
            simp [Width.bytes] at hb2; omega
      have hrsp5 : c5.readReg .rsp = UInt64.ofNat s.layout.shellTop := by
        rw [hregs5 .rsp (by decide) (by decide), hspP]
      refine safeRun_through_bytes hag (e1 ⟫ e2 ⟫ e3 ⟫ hrunP ⟫ e5) heq hr
        fun s5 heq5 hk5 _ hr5 => ?_
      have hslots5W : ∀ j < 5,
          (c5.withPerms noHeaderR (inSegsW s.layout.segments)).memory.read64
              (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * j)) =
            (((acc ++ [v])[j]?).map slotWord).getD 0 := fun j hj => by
        change (c5.memory.withPerms _ _).read64 _ = _
        unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hslots5 j hj
      exact ih (i + 1) (acc ++ [v]) (core := c5.withPerms noHeaderR (inSegsW s.layout.segments))
        (fl := f5) (by omega) (by simp [haccLen]) (ArgBlock.withPerms hab5 _ _)
        ((hregs5 .r12 (by decide) (by decide)).trans ((hsavedP .r12 (by simp)).trans hr12))
        ((hregs5 .rbp (by decide) (by decide)).trans ((hsavedP .rbp (by simp)).trans hrbp))
        ((hregs5 .r13 (by decide) (by decide)).trans ((hsavedP .r13 (by simp)).trans hr13))
        ((hregs5 .r14 (by decide) (by decide)).trans ((hsavedP .r14 (by simp)).trans hr14))
        hrsp5 hr15_5 hslots5W hfile5 heq5 hr5
        (fun rest hrest {k' c' fl' si'} hdone' hab' heq' hk' hr' => by
          have hpaI : parseArgsListBig (args.drop i) = .ok (v :: rest) := by
            rw [hdrop]; simp only [parseArgsListBig, hpb, hrest]
          rw [List.append_assoc, List.singleton_append] at hdone'
          exact hcont (v :: rest) hpaI hdone' hab' heq'
            (fun a ha => (hk' a ha).trans (hk5 a ha)) hr')

include hE h64 in
theorem exe_safe_args (hA : ArgBlocksAt P)
    (hdata64 : fileBase + 64 ≤ s.data)
    (hdataFit : s.data + (X86.Exe.dataBytes s.arity s.data).size < 2 ^ 64)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {img : ByteArray} (hag : ExecAgree P.image img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hfile : FileIn P core.memory)
    (hab : ArgBlock core.memory (core.readReg .rsp) args
      (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv ⟨core, P.addr 2 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) {Q : Prop}
    (hcont : ∀ (ns : List Nat), args.length = s.arity → parseArgsListBig args = .ok ns →
      ∀ {k' : Nat} {c' : Core} {fl' : ByteEval.Flags} {si' : ByteEval.State},
        ArgsDone P s (core.readReg .rsp) args ns c' →
        ArgBlock c'.memory (core.readReg .rsp) args
          (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv ⟨c', P.addr 8 0, fl'⟩ si' →
        (∀ a, OutsideSegments s.layout.segments a →
          si'.core.memory.bytes a = s_img.core.memory.bytes a) →
        Cert.RunN img k' si' σ t_img →
        SafeRunResult P.image img s.layout.segments ⟨c', P.addr 8 0, fl'⟩ si' t_img σ ∨ Q) :
    SafeRunResult P.image img s.layout.segments ⟨core, P.addr 2 0, fl⟩ s_img t_img σ ∨ Q := by
  have h2 := hE.lt (b := 2) (by decide)
  have hb2 : blockAt P.prog 2 = blockAt (X86.Exe.shell s) 2 :=
    hE.block 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL := hE.numbers
  have har : s.arity ≤ 5 := hE.arity
  have ⟨argc, hargcLt, hargcRead, hargcCase, _, _, h6, _⟩ := hab
  have e0 := safe_load64 h64 (segs := s.layout.segments) (b := 2) (j := 0) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) core fl
    (fun o ho => by
      rw [c_eval_at core .rsp (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      have := (h6 0 (by omega) o ho).2.2
      simpa using this)
  let a1 := core.setReg .rbx (core.memory.read64 ((SB.at_ .rsp).eval core))
  have e1 := safe_lea h64 (segs := s.layout.segments) (b := 2) (j := 1) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) a1 fl
  let a2 := a1.setReg .r12 ((SB.at_ .rsp 8).eval a1)
  have e2 := safe_movI h64 (segs := s.layout.segments) (b := 2) (j := 2) h2
    (r := .rsp) (v := s.layout.shellTop) (by rw [hb2, Plain.PB.block_args]; rfl) a2 fl
  let a3 := a2.setReg .rsp (UInt64.ofNat s.layout.shellTop)
  have e3 := safe_movI h64 (segs := s.layout.segments) (b := 2) (j := 3) h2
    (r := .rbp) (v := s.layout.stackTop) (by rw [hb2, Plain.PB.block_args]; rfl) a3 fl
  let a4 := a3.setReg .rbp (UInt64.ofNat s.layout.stackTop)
  have e4 := safe_movI h64 (segs := s.layout.segments) (b := 2) (j := 4) h2
    (r := .rax) (v := 0) (by rw [hb2, Plain.PB.block_args]; rfl) a4 fl
  let a5 := a4.setReg .rax 0
  have hevalRbp : ∀ (c : Core) (d : Nat), c.readReg .rbp = UInt64.ofNat s.layout.stackTop →
      d < 2 ^ 31 → (SB.at_ .rbp d).eval c = UInt64.ofNat s.layout.stackTop + UInt64.ofNat d :=
    fun c d hrb hd' => by rw [c_eval_at c .rbp hd', hrb]
  have s0 := safe_store64 h64 (segs := s.layout.segments) (b := 2) (j := 5) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) a5 fl
    (fun o ho => by
      rw [hevalRbp a5 0 rfl (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_inStack hE (by omega))
  obtain ⟨b0, hb0⟩ : ∃ x : Core,
      x = { a5 with memory := a5.memory.write .w64 ((SB.at_ .rbp 0).eval a5) (a5.readReg .rax) } :=
    ⟨_, rfl⟩
  rw [← hb0] at s0
  have hb0r : ∀ r, b0.readReg r = a5.readReg r := fun r => by rw [hb0]; rfl
  have s1 := safe_store64 h64 (segs := s.layout.segments) (b := 2) (j := 6) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) b0 fl
    (fun o ho => by
      rw [hevalRbp b0 8 (hb0r .rbp) (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_inStack hE (by omega))
  obtain ⟨b1, hb1⟩ : ∃ x : Core,
      x = { b0 with memory := b0.memory.write .w64 ((SB.at_ .rbp 8).eval b0) (b0.readReg .rax) } :=
    ⟨_, rfl⟩
  rw [← hb1] at s1
  have hb1r : ∀ r, b1.readReg r = a5.readReg r := fun r => by rw [hb1]; exact hb0r r
  have s2 := safe_store64 h64 (segs := s.layout.segments) (b := 2) (j := 7) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) b1 fl
    (fun o ho => by
      rw [hevalRbp b1 16 (hb1r .rbp) (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_inStack hE (by omega))
  obtain ⟨b2, hb2'⟩ : ∃ x : Core,
      x = { b1 with memory := b1.memory.write .w64 ((SB.at_ .rbp 16).eval b1) (b1.readReg .rax) } :=
    ⟨_, rfl⟩
  rw [← hb2'] at s2
  have hb2r : ∀ r, b2.readReg r = a5.readReg r := fun r => by rw [hb2']; exact hb1r r
  have s3 := safe_store64 h64 (segs := s.layout.segments) (b := 2) (j := 8) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) b2 fl
    (fun o ho => by
      rw [hevalRbp b2 24 (hb2r .rbp) (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_inStack hE (by omega))
  obtain ⟨b3, hb3⟩ : ∃ x : Core,
      x = { b2 with memory := b2.memory.write .w64 ((SB.at_ .rbp 24).eval b2) (b2.readReg .rax) } :=
    ⟨_, rfl⟩
  rw [← hb3] at s3
  have hb3r : ∀ r, b3.readReg r = a5.readReg r := fun r => by rw [hb3]; exact hb2r r
  have s4 := safe_store64 h64 (segs := s.layout.segments) (b := 2) (j := 9) h2
    (by rw [hb2, Plain.PB.block_args]; rfl) b3 fl
    (fun o ho => by
      rw [hevalRbp b3 32 (hb3r .rbp) (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      exact exe_scratch_inStack hE (by omega))
  obtain ⟨b4, hb4⟩ : ∃ x : Core,
      x = { b3 with memory := b3.memory.write .w64 ((SB.at_ .rbp 32).eval b3) (b3.readReg .rax) } :=
    ⟨_, rfl⟩
  rw [← hb4] at s4
  have hb4r : ∀ r, b4.readReg r = a5.readReg r := fun r => by rw [hb4]; exact hb3r r
  have e10 := safe_movI h64 (segs := s.layout.segments) (b := 2) (j := 10) h2
    (r := .r14) (v := s.layout.regionStart) (by rw [hb2, Plain.PB.block_args]; rfl) b4 fl
  let b5 := b4.setReg .r14 (UInt64.ofNat s.layout.regionStart)
  have e11 := safe_movI h64 (segs := s.layout.segments) (b := 2) (j := 11) h2
    (r := .r13) (v := s.layout.stackTop) (by rw [hb2, Plain.PB.block_args]; rfl) b5 fl
  let b6 := b5.setReg .r13 (UInt64.ofNat s.layout.stackTop)
  have hpre := e0 ⟫ e1 ⟫ e2 ⟫ e3 ⟫ e4 ⟫ s0 ⟫ s1 ⟫ s2 ⟫ s3 ⟫ s4 ⟫ e10 ⟫ e11
  have hm0 : b0.memory =
      core.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 0) 0 := by
    rw [hb0]; show core.memory.write .w64 ((SB.at_ .rbp 0).eval a5) 0 = _
    rw [hevalRbp a5 0 rfl (by decide)]
  have hm1 : b1.memory =
      b0.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 8) 0 := by
    rw [hb1]; show b0.memory.write .w64 ((SB.at_ .rbp 8).eval b0) (b0.readReg .rax) = _
    rw [hevalRbp b0 8 (hb0r .rbp) (by decide), hb0r .rax]; rfl
  have hm2 : b2.memory =
      b1.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 16) 0 := by
    rw [hb2']; show b1.memory.write .w64 ((SB.at_ .rbp 16).eval b1) (b1.readReg .rax) = _
    rw [hevalRbp b1 16 (hb1r .rbp) (by decide), hb1r .rax]; rfl
  have hm3 : b3.memory =
      b2.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 24) 0 := by
    rw [hb3]; show b2.memory.write .w64 ((SB.at_ .rbp 24).eval b2) (b2.readReg .rax) = _
    rw [hevalRbp b2 24 (hb2r .rbp) (by decide), hb2r .rax]; rfl
  have hm4 : b6.memory =
      b3.memory.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat 32) 0 := by
    show b4.memory = _; rw [hb4]
    show b3.memory.write .w64 ((SB.at_ .rbp 32).eval b3) (b3.readReg .rax) = _
    rw [hevalRbp b3 32 (hb3r .rbp) (by decide), hb3r .rax]; rfl
  have hout : ∀ a, OutsideSegments s.layout.segments a →
      b6.memory.bytes a = core.memory.bytes a := by
    intro a ho
    rw [hm4, IxCC.Exe.Cells.exe_write_scratch_outside hE (off := 32) (by decide) a ho,
      hm3, IxCC.Exe.Cells.exe_write_scratch_outside hE (off := 24) (by decide) a ho,
      hm2, IxCC.Exe.Cells.exe_write_scratch_outside hE (off := 16) (by decide) a ho,
      hm1, IxCC.Exe.Cells.exe_write_scratch_outside hE (off := 8) (by decide) a ho,
      hm0, IxCC.Exe.Cells.exe_write_scratch_outside hE (off := 0) (by decide) a ho]
  have hfileB6 : FileIn P b6.memory := by
    rw [hm4]; apply exe_write_scratch_file hE (off := 32) (by decide)
    rw [hm3]; apply exe_write_scratch_file hE (off := 24) (by decide)
    rw [hm2]; apply exe_write_scratch_file hE (off := 16) (by decide)
    rw [hm1]; apply exe_write_scratch_file hE (off := 8) (by decide)
    rw [hm0]; exact exe_write_scratch_file hE (off := 0) (by decide) hfile
  have habB6 := argBlock_congr (fun a ho => hout a ho.1) hab
  have hbx : b6.readReg .rbx = UInt64.ofNat argc := by
    change b4.readReg .rbx = _; rw [hb4r .rbx]
    change core.memory.read64 ((SB.at_ .rsp).eval core) = _
    rw [c_eval_at core .rsp (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    exact hargcRead
  have hr12 : b6.readReg .r12 = core.readReg .rsp + 8 := by
    change b4.readReg .r12 = _; rw [hb4r .r12]
    show (SB.at_ .rsp 8).eval a1 = _; rw [c_eval_at a1 .rsp (by decide)]; rfl
  have hseAp1 : signExtend32 (UInt32.ofNat (s.arity + 1)) = UInt64.ofNat (s.arity + 1) :=
    c_signExtend32_ofNat (by omega)
  by_cases hcnt : argc = s.arity + 1
  · have hargsLen : args.length = s.arity := by rcases hargcCase with ⟨h0, _⟩ | h1 <;> omega
    have hcNeF : Condition.holds .ne .w64 (b6.readReg .rbx)
        (signExtend32 (UInt32.ofNat (s.arity + 1))) = false := by
      rw [hbx, hseAp1, hcnt]; simp [Condition.holds]
    obtain ⟨f5, e12⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 2) (j := 12) h2
      (by rw [hb2, Plain.PB.block_args]; rfl) (by rw [hb2, Plain.PB.block_args]) b6 fl hcNeF
    have e13 := safe_movI h64 (segs := s.layout.segments) (b := 3) (j := 0) (hE.lt (by decide))
      (r := .r15) (v := 0) (by eb hE 3 Plain.PB.block_loopInit) b6 f5
    let c7 := b6.setReg .r15 0
    have e14 := safe_jump h64 (segs := s.layout.segments) (b := 3) (j := 1) (hE.lt (by decide))
      (by eb hE 3 Plain.PB.block_loopInit) (by eb hE 3 Plain.PB.block_loopInit) c7 f5
    have hsep : ∀ (a b : Nat), a ≠ b → a < 5 → b < 5 →
        ∀ i < 8, ∀ j < Width.w64.bytes,
          UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * a) + UInt64.ofNat i ≠
          UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * b) + UInt64.ofNat j := by
      intro a b hab' ha' hb' i hi j hj heqW
      have h1 := congrArg UInt64.toNat heqW
      rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        toNat_small (by omega), toNat_small (by simp [Width.bytes] at hj; omega)] at h1
      simp [Width.bytes] at hj; omega
    have hslots : ∀ j < 5,
        b6.memory.read64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * j)) = 0 := by
      intro j hj
      match j with
      | 0 =>
        rw [hm4, write_read64_apart (hsep 0 4 (by decide) (by decide) (by decide)),
          hm3, write_read64_apart (hsep 0 3 (by decide) (by decide) (by decide)),
          hm2, write_read64_apart (hsep 0 2 (by decide) (by decide) (by decide)),
          hm1, write_read64_apart (hsep 0 1 (by decide) (by decide) (by decide)),
          hm0, write_read64_same]
      | 1 =>
        rw [hm4, write_read64_apart (hsep 1 4 (by decide) (by decide) (by decide)),
          hm3, write_read64_apart (hsep 1 3 (by decide) (by decide) (by decide)),
          hm2, write_read64_apart (hsep 1 2 (by decide) (by decide) (by decide)),
          hm1, write_read64_same]
      | 2 =>
        rw [hm4, write_read64_apart (hsep 2 4 (by decide) (by decide) (by decide)),
          hm3, write_read64_apart (hsep 2 3 (by decide) (by decide) (by decide)),
          hm2, write_read64_same]
      | 3 =>
        rw [hm4, write_read64_apart (hsep 3 4 (by decide) (by decide) (by decide)),
          hm3, write_read64_same]
      | 4 => rw [hm4, write_read64_same]
      | j' + 5 => omega
    refine safeRun_through_bytes hag (hpre ⟫ e12 ⟫ e13 ⟫ e14) heq hr fun s4 heq4 hk4 _ hr4 => ?_
    have hslotsW : ∀ j < 5,
        (c7.withPerms noHeaderR (inSegsW s.layout.segments)).memory.read64
            (UInt64.ofNat s.layout.stackTop + UInt64.ofNat (8 * j)) =
          (([] : List Nat)[j]?.map slotWord).getD 0 := fun j hj => by
      change (b6.memory.withPerms _ _).read64 _ = 0
      unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hslots j hj
    let c7W := c7.withPerms noHeaderR (inSegsW s.layout.segments)
    have hc7_r12 : c7W.readReg .r12 = core.readReg .rsp + 8 := by
      rw [readReg_withPerms]; simp only [c7, Core.readReg, Core.setReg, Registers.set]
      exact hr12
    have hc7_rbp : c7W.readReg .rbp = UInt64.ofNat s.layout.stackTop := by
      rw [readReg_withPerms]
      change b4.readReg .rbp = _
      rw [hb4r .rbp]; rfl
    have hc7_r13 : c7W.readReg .r13 = UInt64.ofNat s.layout.stackTop := by
      rw [readReg_withPerms]; simp [c7, b6, Core.readReg, Core.setReg, Registers.set]
    have hc7_r14 : c7W.readReg .r14 = UInt64.ofNat s.layout.regionStart := by
      rw [readReg_withPerms]; simp [c7, b6, b5, Core.readReg, Core.setReg, Registers.set]
    have hc7_rsp : c7W.readReg .rsp = UInt64.ofNat s.layout.shellTop := by
      rw [readReg_withPerms]
      change b4.readReg .rsp = _
      rw [hb4r .rsp]; rfl
    have hc7_r15 : c7W.readReg .r15 = UInt64.ofNat 0 := by
      rw [readReg_withPerms]; simp [c7, Core.readReg, Core.setReg, Registers.set]
    have habC7 : ArgBlock c7W.memory (core.readReg .rsp) args
        (fun a => OutsideSegments s.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) :=
      ArgBlock.withPerms habB6 noHeaderR (inSegsW s.layout.segments)
    have hfileC7 : FileIn P c7W.memory := hfileB6
    exact exe_safe_args_loop hE h64 hA hdata64 hdataFit hargs hargsLen (sp0 := core.readReg .rsp)
      hag s.arity 0 [] (core := c7W) (fl := f5)
      (Nat.zero_add _) rfl habC7 hc7_r12 hc7_rbp hc7_r13 hc7_r14 hc7_rsp
      hc7_r15 hslotsW hfileC7 heq4 hr4
      (fun ns hpa {k' c' fl' si'} hdone' hab' heq' hk' hr' => by
        rw [List.drop_zero] at hpa
        rw [List.nil_append] at hdone'
        exact hcont ns hargsLen hpa hdone' hab' heq' (fun a ha => (hk' a ha).trans (hk4 a ha)) hr')
  · have hbxNe : b6.readReg .rbx ≠ UInt64.ofNat (s.arity + 1) := by
      rw [hbx]
      apply ne_of_toNat
      rw [toNat_small (by omega), toNat_small (by omega)]
      exact hcnt
    have hcNeT : Condition.holds .ne .w64 (b6.readReg .rbx)
        (signExtend32 (UInt32.ofNat (s.arity + 1))) = true := by
      rw [hseAp1, Cells.holds_ne]; simpa using hbxNe
    obtain ⟨f5, e12⟩ := safe_cmpI h64 (segs := s.layout.segments) (b := 2) (j := 12) h2
      (by rw [hb2, Plain.PB.block_args]; rfl) (by rw [hb2, Plain.PB.block_args]) b6 fl hcNeT
    exact safeRun_through_bytes hag (hpre ⟫ e12) heq hr fun sR heqR _ _ hrR =>
      .inl (exe_safe_report hE h64 hdata64 hdataFit .count hag heqR hrR)

end GenericArgs

end IxCC.Exe.Cells
