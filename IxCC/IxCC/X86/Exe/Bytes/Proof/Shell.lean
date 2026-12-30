import IxCC.X86.Exe.Bytes.Proof.Report
import IxCC.X86.Exe.Plain.Proof.Shell

/-! # The standard-input shell theorem (`byte_shell_sound`)

Every finite trace of a standard-input executable (`X86.Exe.Bytes.writeChecked`)
from `Process.Loaded` satisfies `ByteShows`, under the three platform
specifications (`Process.Loaded`, `Process.Syscall` with its `read` rule,
`Process.Step`):

- `byte_confine_run`: the confinement (blocks 0 and 1), as `--exe`'s;
- `byte_read_loop`: reading standard input (blocks 3–7) into the input buffer,
  each `read` as `Process.Syscall.read` answers it (`ReadsTo`);
- `byte_build`: the cell builder (blocks 23–32) computes `layList` on the bytes
  `cx_init` left, reading the input from the buffer, which no call can change
  (it is outside the driver's mapping, `bytesDriverAt`);
- `byte_calls`: `cx_init` and the root lifted from the per-call model
  (`AtCall.lifts`), with the builder between them, give `callBytes`'s outcome;
- `byte_shell_sound`: the composition.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Process

/-! ## The platform at a `read` -/

theorem syscall_read {s : ByteEval.State} {ev : Sys} {after : Option ByteEval.State} (h : Syscall s ev after)
    (hax : s.core.readReg .rax = 0) :
    ∃ result rcx r11 fl data fill, ev = .read (s.core.readReg .rdi) data result ∧
      after = some (returnedRead s result rcx r11 fl data fill) ∧
      (result.toNat < 2 ^ 63 → data.length = result.toNat ∧ result.toNat ≤ (s.core.readReg .rdx).toNat) ∧
      (2 ^ 63 ≤ result.toNat → data = []) := by
  cases h with
  | prctl h _ => rw [hax] at h; exact absurd h (by decide)
  | seccomp h _ _ => rw [hax] at h; exact absurd h (by decide)
  | write h _ => rw [hax] at h; exact absurd h (by decide)
  | exit h => rw [hax] at h; exact absurd h (by decide)
  | read _ hc he => exact ⟨_, _, _, _, _, _, rfl, rfl, hc, he⟩
  | other _ hr => exact absurd hax hr

/-- A trace from the shell's `read`: empty, or the read and a trace from the state after it. -/
theorem TraceN.read {image : ByteArray} {n : Nat} {s : ByteEval.State} {σ : List Sys}
    (hd : Decode.decodeAt image (s.rip - fetchBase).toNat = none) (hb : syscallAt image s.rip)
    (hax : s.core.readReg .rax = 0) (ht : TraceN image n s σ) :
    σ = [] ∨ ∃ result rcx r11 fl data fill σ', σ = .read (s.core.readReg .rdi) data result :: σ' ∧
      (result.toNat < 2 ^ 63 → data.length = result.toNat ∧ result.toNat ≤ (s.core.readReg .rdx).toNat) ∧
      (2 ^ 63 ≤ result.toNat → data = []) ∧
      1 ≤ n ∧ TraceN image (n - 1) (returnedRead s result rcx r11 fl data fill) σ' := by
  rcases TraceN.sys hd hb ht with rfl | ⟨ev, after, σ', hs, rfl, hrest⟩
  · exact .inl rfl
  · obtain ⟨result, rcx, r11, fl, data, fill, rfl, rfl, hc, he⟩ := syscall_read hs hax
    rcases hrest with ⟨s', hs', hn, ht'⟩ | ⟨hnone, -⟩
    · cases hs'
      exact .inr ⟨result, rcx, r11, fl, data, fill, σ', rfl, hc, he, hn, ht'⟩
    · cases hnone

/-- `readInto` changes no byte outside its buffer. -/
theorem readInto_apart {m : Memory} {buf count : Word} {data : List UInt8} {fill : Word → UInt8} {a : Word}
    (h : count.toNat ≤ (a - buf).toNat) : (readInto m buf count data fill).bytes a = m.bytes a := by
  simp only [readInto]
  rw [ite_eq_right (by omega)]

/-- `readInto` puts the delivered bytes at the buffer's start. -/
theorem readInto_data {m : Memory} {buf count : Word} {data : List UInt8} {fill : Word → UInt8} {j : Nat}
    (hj : j < data.length) (hc : data.length ≤ count.toNat) (hcount : count.toNat < 2 ^ 64) :
    (readInto m buf count data fill).bytes (buf + UInt64.ofNat j) = data[j] := by
  have hjn : (buf + UInt64.ofNat j - buf).toNat = j := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat_of_lt' (by show j < 18446744073709551616; omega)]
  simp only [readInto, hjn]
  rw [ite_eq_left (by omega), List.getElem?_eq_getElem hj, Option.getD_some]

end IxCC.X86.Exe.Process

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs)
open IxCC.X86.Exe.Plain (WriteSeq writeSeq_nil PrintsResult renderPlain PlainOutcome PlainCallMatches
  PlainRootMatches readback_nat_iff readback_enum_iff)
open BBk

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-! ## The driver contract with the heap for the region -/

/-- **The layout keeps the driver contract** with the heap for the region
(`bytesDriverAt`), as `Layout.driverAt_canonicalOk` for `--exe`'s. -/
theorem bytesDriverAt_canonicalOk (L : Layout) (hL : L.check = true) {textOffset textSize ret : Nat}
    (hText : fileBase + textOffset + textSize ≤ ret) (hRet : ret < dataBase)
    (init : Word → UInt8) (flags : ByteEval.Flags) (other : GPR → Word) :
    (bytesDriverAt L textOffset ret init flags other).CanonicalOk textSize := by
  simp only [Layout.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨h16, hs⟩, hr⟩, hmax⟩ := hL
  have hn := byteInput_numbers L hr
  simp only [maxDataBytes] at hmax
  have hd : dataBase = 268435456 := rfl
  have hf : fileBase = 4194304 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := by
    simp only [Layout.stackArea, pageAlign]
    omega
  have hsa_hi : L.stackArea < L.stack + scratch + 4096 := by
    simp only [Layout.stackArea, pageAlign]
    omega
  have hsa_16 : L.stackArea % 16 = 0 := by
    simp only [Layout.stackArea, pageAlign]
    omega
  have hbase : (UInt64.ofNat (fileBase + textOffset)).toNat = fileBase + textOffset :=
    toNat_small (by omega)
  have hreg : (UInt64.ofNat L.regionStart).toNat = L.regionStart :=
    toNat_small (by simp only [Layout.regionStart]; omega)
  have hsize : (UInt64.ofNat (heap L)).toNat = heap L := toNat_small (by omega)
  have hbud : (UInt64.ofNat L.budget).toNat = L.budget :=
    toNat_small (by simp only [Layout.budget, stackReserve]; omega)
  have hsp : (UInt64.ofNat (L.stackTop - 8)).toNat = L.stackTop - 8 :=
    toNat_small (by simp only [Layout.stackTop]; omega)
  have hret : (UInt64.ofNat ret).toNat = ret := toNat_small (by omega)
  have hsub : (UInt64.ofNat ret - UInt64.ofNat (fileBase + textOffset)).toNat =
      ret - (fileBase + textOffset) := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hret, hbase]
    · rw [UInt64.le_iff_toNat_le, hret, hbase]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [bytesDriverAt, Layout.driverAt, hbase, hreg, hsize, hbud, hsp, hret, hsub] <;>
    (try simp only [Layout.regionStart, Layout.stackTop, Layout.budget, stackReserve]) <;>
    omega

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-! ## The drivers of the two calls -/

/-- The driver of `cx_init`'s call at `baddr ce 8 9` (return address `baddr ce 8 10`),
from the state `s₀` at the call. -/
def byteInitDriver (s₀ : ByteEval.State) : Driver :=
  { bytesDriverAt input.layout ce.plan.placement.textOffset (byteAddr ce 8 10)
      s₀.core.memory.bytes s₀.flags s₀.core.registers with
    otherXmm := s₀.core.xmms, otherZmm := s₀.core.zmms }

/-- The root's call site at `baddr ce 10 10` (return address `baddr ce 10 11`): the
flags the shell's last compare left, the registers of `cx_init`'s call with `rax`,
`r10` and `r11` zero (the shell clears them), and the XMM/ZMM banks the process
holds at the root's call. -/
def byteRootSite (s₀ : ByteEval.State) (fl : ByteEval.Flags) (xmms : XMMRegisters := s₀.core.xmms)
    (zmms : ZMMRegisters := s₀.core.zmms) :
    Driver.Site :=
  ⟨baddr ce 10 11, fl, ((s₀.core.registers.set .rax 0).set .r10 0).set .r11 0, xmms, zmms⟩

theorem byteInitDriver_ok (s₀ : ByteEval.State) :
    (byteInitDriver ce s₀).Ok ce.plan.placement.textSize := by
  have ff := byteFileFacts ce
  have hlo : fileBase + ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ byteAddr ce 8 10 := by
    unfold byteAddr; have := ff.textEnd; have := ff.dataEnd; omega
  have hhi : byteAddr ce 8 10 < dataBase := by
    have h := byteAddr_term_in ce (b := 8) (by decide)
    rw [BBk.block_callInit] at h
    exact byteAddr_below ce h
  have h := (bytesDriverAt_canonicalOk input.layout ff.layoutCheck hlo hhi s₀.core.memory.bytes s₀.flags
    s₀.core.registers).toOk
  exact ⟨h.aligned, h.minSize, h.below, h.spAlign, h.spTop, h.budgetMin, h.spLow, h.apart, h.retOut⟩

theorem byteRootDriver_ok (s₀ : ByteEval.State) (fl : ByteEval.Flags) (xmms : XMMRegisters := s₀.core.xmms)
    (zmms : ZMMRegisters := s₀.core.zmms) :
    ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl xmms zmms)).Ok ce.plan.placement.textSize := by
  have ff := byteFileFacts ce
  have hlo : fileBase + ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ byteAddr ce 10 11 := by
    unfold byteAddr; have := ff.textEnd; have := ff.dataEnd; omega
  have hhi : byteAddr ce 10 11 < dataBase := by
    have h := byteAddr_term_in ce (b := 10) (by decide)
    rw [BBk.block_callRoot] at h
    exact byteAddr_below ce h
  have h := (bytesDriverAt_canonicalOk input.layout ff.layoutCheck hlo hhi s₀.core.memory.bytes
    (byteRootSite ce s₀ fl xmms).flags (byteRootSite ce s₀ fl xmms).other).toOk
  exact ⟨h.aligned, h.minSize, h.below, h.spAlign, h.spTop, h.budgetMin, h.spLow, h.apart, h.retOut⟩


/-! ## Arithmetic of the input buffer -/

theorem signedLt_zero (v : Word) :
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

/-- A wrapping difference of two addresses below `2 ^ 64`, the first below the second. -/
theorem sub_toNat_wrap {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hlt : a < b) :
    (UInt64.ofNat a - UInt64.ofNat b).toNat = 2 ^ 64 - (b - a) := by
  rw [UInt64.toNat_sub, toNat_small ha, toNat_small hb]
  show (2 ^ 64 - b + a) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The shell's registers while it reads standard input, up to `cx_init`'s call. -/
structure ReadRegs (input : X86.Exe.Input) (core : Core) (len : Nat) : Prop where
  rsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop
  rbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop
  r12 : core.readReg .r12 = UInt64.ofNat (inputBase input.layout)
  r13 : core.readReg .r13 = UInt64.ofNat input.layout.stackTop
  r14 : core.readReg .r14 = UInt64.ofNat input.layout.regionStart
  r15 : core.readReg .r15 = UInt64.ofNat len

/-- The buffer holds `acc` from its start. -/
def BufferHolds (input : X86.Exe.Input) (m : Memory) (acc : List UInt8) : Prop :=
  ∀ j < acc.length, m.bytes (UInt64.ofNat (inputBase input.layout + j)) = acc[j]!

/-- The file is at `fileBase`. -/
def FileAt (m : Memory) : Prop :=
  ∀ i < ce.bytes.size, m.bytes (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!

/-- The numbers of the input buffer for a checked file. -/
theorem byteBuffer_numbers :
    let L := input.layout
    dataBase < inputBase L ∧ inputBase L + inputCap L = L.regionStart + L.region ∧
      L.regionStart + L.region ≤ 2 ^ 47 ∧ 4096 ≤ heap L ∧ heapEnd L = inputBase L ∧
      inputBase L = L.regionStart + heap L ∧ fileBase + ce.bytes.size ≤ dataBase := by
  have hL := byteLayout_numbers ce
  have hn := byteInput_numbers input.layout hL.2.2.2.2.2.2.2.2.1
  have ff := byteFileFacts ce
  have hd : dataBase = 268435456 := rfl
  refine ⟨?_, ?_, ?_, hn.2.2.1, hn.2.2.2.2.2, hn.2.2.2.2.1, ?_⟩
  · rw [hn.2.2.2.2.1]; omega
  · rw [hn.2.2.2.2.1]; omega
  · omega
  · rw [ff.size]; exact ff.below

/-! ## Step 1: Confinement (blocks 0 and 1) -/

theorem byte_confine_run (core : Core) (fl : ByteEval.Flags)
    (hfile : ∀ i < ce.bytes.size, core.memory.bytes (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, baddr ce 0 0, fl⟩ σ) :
    ByteRefused (fileBase + ce.plan.placement.dataOffset) σ ∨
    σ <+: startedB (fileBase + ce.plan.placement.dataOffset) ∨
    ∃ core' fl' n' σ', σ = startedB (fileBase + ce.plan.placement.dataOffset) ++ σ' ∧
      TraceN ce.bytes n' ⟨core', baddr ce 2 0, fl'⟩ σ' ∧
      core'.memory = core.memory ∧ core'.readReg .rsp = core.readReg .rsp := by
  let D := fileBase + ce.plan.placement.dataOffset
  -- block 0: prctl(38, 1, 0, 0, 0)
  have e1 := bstep_movI ce (b := 0) (j := 0) (by decide) (r := .rax) (v := 157) (by rw [BBk.block_start]; rfl) core fl
  let k1 := core.setReg .rax 157
  have e2 := bstep_movI ce (b := 0) (j := 1) (by decide) (r := .rdi) (v := 38) (by rw [BBk.block_start]; rfl) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := bstep_movI ce (b := 0) (j := 2) (by decide) (r := .rsi) (v := 1) (by rw [BBk.block_start]; rfl) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := bstep_movI ce (b := 0) (j := 3) (by decide) (r := .rdx) (v := 0) (by rw [BBk.block_start]; rfl) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := bstep_movI ce (b := 0) (j := 4) (by decide) (r := .r10) (v := 0) (by rw [BBk.block_start]; rfl) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := bstep_movI ce (b := 0) (j := 5) (by decide) (r := .r8) (v := 0) (by rw [BBk.block_start]; rfl) k5 fl
  let k6 := k5.setReg .r8 0
  have hrun0 := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
    (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6)))))
  obtain ⟨hd0, hb0, hnext0⟩ := bsyscall_at ce (b := 0) (j := 6) (by decide)
    (by rw [BBk.block_start]; rfl) (s := ⟨k6, baddr ce 0 6, fl⟩) rfl
  rcases TraceN.through hrun0 ht with rfl | ⟨-, ht1⟩
  · exact .inr (.inl List.nil_prefix)
  rcases TraceN.prctl (s := ⟨k6, baddr ce 0 6, fl⟩) hd0 hb0 rfl rfl ht1 with
    rfl | ⟨r, rcx, r11, fl1, σ1, rfl, -, ht2⟩
  · exact .inr (.inl List.nil_prefix)
  let s2 := returned ⟨k6, baddr ce 0 6, fl⟩ r rcx r11 fl1
  by_cases hr : r = 0
  · subst hr
    obtain ⟨f3, e7⟩ := brun_ifNz ce (b := 0) (j := 7) (by decide) (by rw [BBk.block_start]; rfl)
      (by rw [BBk.block_start]) s2.core s2.flags (taken := false) rfl
    have e7' : ByteEval.run ce.bytes fetchBase 3 s2 = .ok ⟨s2.core, baddr ce 1 0, f3⟩ := by
      have hs2 : s2 = ⟨s2.core, baddr ce 0 7, s2.flags⟩ := by unfold s2 returned; dsimp only; rw [hnext0]
      rw [hs2]; exact e7
    rcases TraceN.through e7' ht2 with rfl | ⟨-, ht3⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    -- block 1: seccomp(1, 0, fprogAddr D)
    have g1 := bstep_movI ce (b := 1) (j := 0) (by decide) (r := .rax) (v := 317) (by rw [BBk.block_seccomp]; rfl) s2.core f3
    let m1 := s2.core.setReg .rax 317
    have g2 := bstep_movI ce (b := 1) (j := 1) (by decide) (r := .rdi) (v := 1) (by rw [BBk.block_seccomp]; rfl) m1 f3
    let m2 := m1.setReg .rdi 1
    have g3 := bstep_movI ce (b := 1) (j := 2) (by decide) (r := .rsi) (v := 0) (by rw [BBk.block_seccomp]; rfl) m2 f3
    let m3 := m2.setReg .rsi 0
    have g4 := bstep_movI ce (b := 1) (j := 3) (by decide) (r := .rdx) (v := fprogAddr D) (by rw [BBk.block_seccomp]; rfl) m3 f3
    let m4 := m3.setReg .rdx (UInt64.ofNat (fprogAddr D))
    have hrun1 := run_comp (run_one g1) (run_comp (run_one g2) (run_comp (run_one g3) (run_one g4)))
    obtain ⟨hd1, hb1, hnext1⟩ := bsyscall_at ce (b := 1) (j := 4) (by decide)
      (by rw [BBk.block_seccomp]; rfl) (s := ⟨m4, baddr ce 1 4, f3⟩) rfl
    rcases TraceN.through hrun1 ht3 with rfl | ⟨-, ht4⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    rcases TraceN.seccomp (s := ⟨m4, baddr ce 1 4, f3⟩) hd1 hb1 rfl rfl rfl ht4 with
      rfl | ⟨r2, rcx2, r112, fl2, σ2, rfl, -, ht5⟩
    · exact .inr (.inl ⟨[_], rfl⟩)
    let s3 := returned ⟨m4, baddr ce 1 4, f3⟩ r2 rcx2 r112 fl2
    by_cases hr2 : r2 = 0
    · subst hr2
      obtain ⟨f4, e8⟩ := brun_ifNz ce (b := 1) (j := 5) (by decide) (by rw [BBk.block_seccomp]; rfl)
        (by rw [BBk.block_seccomp]) s3.core s3.flags (taken := false) rfl
      have e8' : ByteEval.run ce.bytes fetchBase 3 s3 = .ok ⟨s3.core, baddr ce 2 0, f4⟩ := by
        have hs3 : s3 = ⟨s3.core, baddr ce 1 5, s3.flags⟩ := by unfold s3 returned; dsimp only; rw [hnext1]
        rw [hs3]; exact e8
      rcases TraceN.through e8' ht5 with rfl | ⟨-, ht6⟩
      · exact .inr (.inl (List.prefix_refl _))
      exact .inr (.inr ⟨s3.core, f4, _, σ2, rfl, ht6, rfl, rfl⟩)
    · have hne2 : (s3.core.readReg .rax != 0) = true := by
        change (r2 != 0) = true; simpa using hr2
      obtain ⟨f4, e8⟩ := brun_ifNz ce (b := 1) (j := 5) (by decide) (by rw [BBk.block_seccomp]; rfl)
        (by rw [BBk.block_seccomp]) s3.core s3.flags hne2
      have e8' : ByteEval.run ce.bytes fetchBase 2 s3 = .ok ⟨s3.core, baddr ce 46 0, f4⟩ := by
        have hs3 : s3 = ⟨s3.core, baddr ce 1 5, s3.flags⟩ := by unfold s3 returned; dsimp only; rw [hnext1]
        rw [hs3]; exact e8
      rcases TraceN.through e8' ht5 with rfl | ⟨-, ht6⟩
      · exact .inl (.inr ⟨r2, [], hr2, writeSeq_nil 2 _ _, List.prefix_refl _⟩)
      have hrep := byte_report_path ce .confine (core := s3.core) (fl := f4) hfile ht6
      exact .inl (.inr ⟨r2, σ2, hr2, hrep, List.prefix_refl _⟩)
  · have hne1 : (s2.core.readReg .rax != 0) = true := by
      change (r != 0) = true; simpa using hr
    obtain ⟨f3, e7⟩ := brun_ifNz ce (b := 0) (j := 7) (by decide) (by rw [BBk.block_start]; rfl)
      (by rw [BBk.block_start]) s2.core s2.flags hne1
    have e7' : ByteEval.run ce.bytes fetchBase 2 s2 = .ok ⟨s2.core, baddr ce 46 0, f3⟩ := by
      have hs2 : s2 = ⟨s2.core, baddr ce 0 7, s2.flags⟩ := by unfold s2 returned; dsimp only; rw [hnext0]
      rw [hs2]; exact e7
    rcases TraceN.through e7' ht2 with rfl | ⟨-, ht3⟩
    · exact .inl (.inl ⟨r, [], hr, writeSeq_nil 2 _ _, List.prefix_refl _⟩)
    have hrep := byte_report_path ce .confine (core := s2.core) (fl := f3) hfile ht3
    exact .inl (.inl ⟨r, σ1, hr, hrep, List.prefix_refl _⟩)

/-! ## Step 2: the argument count and the shell's registers (block 2) -/

/-- Block 2: `argc`, then the shell's registers; a count other than 1 is the `count`
report, a count of 1 means no arguments and reaches `readHead` (block 3). -/
theorem byte_args_run {args : List (List Nat)} {core : Core} {fl : ByteEval.Flags}
    (hab : ArgBlock core.memory (core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a))
    (hfile : FileAt ce core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, baddr ce 2 0, fl⟩ σ) :
    ReportsMsg .count σ ∨
    (args = [] ∧ ∃ core' fl' n', TraceN ce.bytes n' ⟨core', baddr ce 3 0, fl'⟩ σ ∧
      core'.memory = core.memory ∧ ReadRegs input core' 0) := by
  rcases bstep_load64 ce (b := 2) (j := 0) (by decide) (by rw [BBk.block_args]; rfl) core fl with
    ⟨argcW, hargcW, e0⟩ | ⟨_, efault⟩
  · let a1 := core.setReg .rbx argcW
    have e1 := bstep_movI ce (b := 2) (j := 1) (by decide) (r := .rsp) (v := input.layout.shellTop)
      (by rw [BBk.block_args]; rfl) a1 fl
    let a2 := a1.setReg .rsp (UInt64.ofNat input.layout.shellTop)
    have e2 := bstep_movI ce (b := 2) (j := 2) (by decide) (r := .rbp) (v := input.layout.stackTop)
      (by rw [BBk.block_args]; rfl) a2 fl
    let a3 := a2.setReg .rbp (UInt64.ofNat input.layout.stackTop)
    have e3 := bstep_movI ce (b := 2) (j := 3) (by decide) (r := .r14) (v := input.layout.regionStart)
      (by rw [BBk.block_args]; rfl) a3 fl
    let a4 := a3.setReg .r14 (UInt64.ofNat input.layout.regionStart)
    have e4 := bstep_movI ce (b := 2) (j := 4) (by decide) (r := .r13) (v := input.layout.stackTop)
      (by rw [BBk.block_args]; rfl) a4 fl
    let a5 := a4.setReg .r13 (UInt64.ofNat input.layout.stackTop)
    have e5 := bstep_movI ce (b := 2) (j := 5) (by decide) (r := .r12) (v := inputBase input.layout)
      (by rw [BBk.block_args]; rfl) a5 fl
    let a6 := a5.setReg .r12 (UInt64.ofNat (inputBase input.layout))
    have e6 := bstep_movI ce (b := 2) (j := 6) (by decide) (r := .r15) (v := 0)
      (by rw [BBk.block_args]; rfl) a6 fl
    let a7 := a6.setReg .r15 (UInt64.ofNat 0)
    have hrun := run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_one e6))))))
    rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
    · exact .inl (writeSeq_nil 2 _ _)
    have hargc : argcW = core.memory.read64 (core.readReg .rsp) := by
      have h := read64?_value hargcW
      rw [h, eval_at core .rsp (by decide)]
      simp
    obtain ⟨argc, hargc61, hargcRd, hcase, -⟩ := hab
    have hrbx : a7.readReg .rbx = UInt64.ofNat argc := by
      show argcW = _
      rw [hargc, hargcRd]
    by_cases h1 : argc = 1
    · have hc : Condition.holds .ne .w64 (a7.readReg .rbx) (signExtend32 (UInt32.ofNat 1)) = false := by
        rw [bholds_ne, show signExtend32 (UInt32.ofNat 1) = 1 by decide, hrbx, h1]; rfl
      obtain ⟨f1, e7⟩ := brun_cmpI ce (b := 2) (j := 7) (by decide) (by rw [BBk.block_args]; rfl)
        (by rw [BBk.block_args]) a7 fl hc
      rcases TraceN.through e7 ht1 with rfl | ⟨-, ht2⟩
      · exact .inl (writeSeq_nil 2 _ _)
      have hargs : args = [] := by
        rcases hcase with ⟨h0, _⟩ | h
        · omega
        · rw [h1] at h; exact List.length_eq_zero_iff.mp (by omega)
      refine .inr ⟨hargs, a7, f1, _, ht2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have hc : Condition.holds .ne .w64 (a7.readReg .rbx) (signExtend32 (UInt32.ofNat 1)) = true := by
        rw [hrbx]
        have hne : UInt64.ofNat argc ≠ 1 := by
          intro h
          have := congrArg UInt64.toNat h
          rw [toNat_small (by omega)] at this
          exact h1 this
        rw [bholds_ne, show signExtend32 (UInt32.ofNat 1) = 1 by decide]
        simpa using hne
      obtain ⟨f1, e7⟩ := brun_cmpI ce (b := 2) (j := 7) (by decide) (by rw [BBk.block_args]; rfl)
        (by rw [BBk.block_args]) a7 fl hc
      rcases TraceN.through e7 ht1 with rfl | ⟨-, ht2⟩
      · exact .inl (writeSeq_nil 2 _ _)
      exact .inl (byte_report_path ce .count (core := a7) (fl := f1) hfile ht2)
  · have := TraceN.nil_of_step_fault efault ht
    subst this
    exact .inl (writeSeq_nil 2 _ _)

/-! ## Step 3: reading standard input (blocks 3–7) -/

/-- What the read loop leads to from a state at `callInit` (block 8) after the end of the
input `bs`. -/
def AtCallInit (input : X86.Exe.Input) (ce : Certified input) (bs : List UInt8) (ρ : List Sys) : Prop :=
  ∃ core fl n, TraceN ce.bytes n ⟨core, baddr ce 8 0, fl⟩ ρ ∧ ReadRegs input core bs.length ∧
    BufferHolds input core.memory bs ∧ FileAt ce core.memory ∧ bs.length < (inputCap input.layout)

/-- After a returned `read`, `rax` holds the result. -/
theorem returnedRead_rax (s : ByteEval.State) (res rcx r11 : Word) (fl : ByteEval.Flags)
    (data : List UInt8) (fill : Word → UInt8) :
    (returnedRead s res rcx r11 fl data fill).core.readReg .rax = res := rfl

/-- After a returned `read`, every register but `rax`, `rcx` and `r11` is unchanged. -/
theorem returnedRead_other (s : ByteEval.State) (res rcx r11 : Word) (fl : ByteEval.Flags)
    (data : List UInt8) (fill : Word → UInt8) (r : GPR) (h1 : r ≠ .rax) (h2 : r ≠ .rcx)
    (h3 : r ≠ .r11) :
    (returnedRead s res rcx r11 fl data fill).core.readReg r = s.core.readReg r := by
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl

/-- **The read loop.** From `readHead` (block 3) with `acc` in the buffer, every trace is a
prefix of a reading of standard input (`ReadsTo`), or a whole reading followed by the
`tooLarge` or `readFail` report, or, at the end of the input, by a trace from `callInit`. -/
theorem byte_read_loop : ∀ (fuel : Nat) (acc : List UInt8) {core : Core} {fl : ByteEval.Flags} {n : Nat}
    {σ : List Sys},
    (inputCap input.layout) - acc.length < fuel →
    ReadRegs input core acc.length →
    BufferHolds input core.memory acc →
    FileAt ce core.memory →
    acc.length ≤ (inputCap input.layout) →
    TraceN ce.bytes n ⟨core, baddr ce 3 0, fl⟩ σ →
    (∃ out ρr, ReadsTo (inputCap input.layout) acc out ρr ∧ σ <+: ρr) ∨
    ∃ out ρr ρ', ReadsTo (inputCap input.layout) acc out ρr ∧ σ = ρr ++ ρ' ∧
      match out with
      | .full => ReportsMsg .tooLarge ρ'
      | .error => ReportsMsg .readFail ρ'
      | .eof bs => AtCallInit input ce bs ρ'
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, acc, core, fl, n, σ, hfuel, hregs, hbuf, hfile, hcap, ht => by
    have hnum := byteBuffer_numbers ce
    have hL := byteLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    -- readHead: rax := (inputCap input.layout); cmp r15, rax (unsignedGe → tooLarge)
    have e0 := bstep_movI ce (b := 3) (j := 0) (by decide) (r := .rax) (v := (inputCap input.layout))
      (by rw [BBk.block_readHead]; rfl) core fl
    let c0 := core.setReg .rax (UInt64.ofNat (inputCap input.layout))
    have hcapLt : (inputCap input.layout) < 2 ^ 47 := by omega
    have hge : Condition.holds .unsignedGe .w64 (c0.readReg .r15) (c0.readReg .rax) =
        decide (inputCap input.layout ≤ acc.length) := by
      rw [bholds_unsignedGe]
      show decide ((UInt64.ofNat (inputCap input.layout)).toNat ≤ (core.readReg .r15).toNat) = _
      rw [hregs.r15, toNat_small (by omega), toNat_small (by omega)]
    by_cases hfull : (inputCap input.layout) ≤ acc.length
    · -- the buffer is full: the `tooLarge` report
      obtain ⟨f1, e1⟩ := brun_cmpR ce (b := 3) (j := 1) (by decide) (by rw [BBk.block_readHead]; rfl)
        (by rw [BBk.block_readHead]) c0 fl (taken := true) (by rw [hge]; exact decide_eq_true hfull)
      rcases TraceN.through (run_comp (run_one e0) e1) ht with rfl | ⟨-, ht1⟩
      · exact .inl ⟨.full, [], .full hfull, List.nil_prefix⟩
      exact .inr ⟨.full, [], σ, .full hfull, rfl, byte_report_path ce .tooLarge (core := c0) (fl := f1) hfile ht1⟩
    have hroom : acc.length < (inputCap input.layout) := by omega
    have hnilPre : ∃ out ρr, ReadsTo (inputCap input.layout) acc out ρr ∧ ([] : List Sys) <+: ρr :=
      ⟨.eof acc, _, .eof hroom, List.nil_prefix⟩
    obtain ⟨f1, e1⟩ := brun_cmpR ce (b := 3) (j := 1) (by decide) (by rw [BBk.block_readHead]; rfl)
      (by rw [BBk.block_readHead]) c0 fl (taken := false) (by rw [hge]; exact decide_eq_false hfull)
    rcases TraceN.through (run_comp (run_one e0) e1) ht with rfl | ⟨-, ht1⟩
    · exact .inl hnilPre
    -- readSys: rax := 0; rdi := 0; rsi := r12 + r15; rdx := (inputCap input.layout); rdx -= r15; syscall
    have g0 := bstep_movI ce (b := 4) (j := 0) (by decide) (r := .rax) (v := 0)
      (by rw [BBk.block_readSys]; rfl) c0 f1
    let d0 := c0.setReg .rax (UInt64.ofNat 0)
    have g1 := bstep_movI ce (b := 4) (j := 1) (by decide) (r := .rdi) (v := 0)
      (by rw [BBk.block_readSys]; rfl) d0 f1
    let d1 := d0.setReg .rdi (UInt64.ofNat 0)
    have g2 := bstep_lea ce (b := 4) (j := 2) (by decide) (r := .rsi) (a := atIdx .r12 0 .r15 .one)
      (by rw [BBk.block_readSys]; rfl) d1 f1
    have hbuf0 : (atIdx .r12 0 .r15 .one).eval d1 = UInt64.ofNat (inputBase input.layout + acc.length) := by
      have h12 : d1.readReg .r12 = UInt64.ofNat (inputBase input.layout) := hregs.r12
      have h15 : d1.readReg .r15 = UInt64.ofNat acc.length := hregs.r15
      simp only [MemAddr.eval, h12, IndexReg.gpr, h15, Scale.word]
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.mul_one, UInt64.add_zero,
        ← UInt64.ofNat_add]
    let d2 := d1.setReg .rsi (UInt64.ofNat (inputBase input.layout + acc.length))
    rw [hbuf0] at g2
    have g3 := bstep_movI ce (b := 4) (j := 3) (by decide) (r := .rdx) (v := (inputCap input.layout))
      (by rw [BBk.block_readSys]; rfl) d2 f1
    let d3 := d2.setReg .rdx (UInt64.ofNat (inputCap input.layout))
    obtain ⟨f4, g4⟩ := bstep_alu ce (b := 4) (j := 4) (by decide) (op := .sub) (w := .w64) (r := .rdx)
      (src := .reg .r15) (by rw [BBk.block_readSys]; rfl) d3 f1
    have hcount : AluOp.sub.eval (d3.readReg .rdx) ((AluSource.reg .r15).eval d3) =
        UInt64.ofNat (inputCap input.layout - acc.length) := by
      show UInt64.ofNat (inputCap input.layout) - d3.readReg .r15 = _
      rw [show d3.readReg .r15 = UInt64.ofNat acc.length from hregs.r15]
      have hle : UInt64.ofNat acc.length ≤ UInt64.ofNat (inputCap input.layout) := by
        rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ hle, toNat_small (by omega), toNat_small (by omega),
        toNat_small (by omega)]
    let d4 := d3.setReg .rdx (UInt64.ofNat (inputCap input.layout - acc.length))
    have g4' : ByteEval.step ce.bytes fetchBase ⟨d3, baddr ce 4 4, f1⟩ = .ok ⟨d4, baddr ce 4 5, f4⟩ := by
      rw [g4, hcount] <;> rfl
    have hrunR := run_comp (run_one g0) (run_comp (run_one g1) (run_comp (run_one g2)
      (run_comp (run_one g3) (run_one g4'))))
    rcases TraceN.through hrunR ht1 with rfl | ⟨-, ht2⟩
    · exact .inl hnilPre
    obtain ⟨hdS, hbS, hnextS⟩ := bsyscall_at ce (b := 4) (j := 5) (by decide)
      (by rw [BBk.block_readSys]; rfl) (s := ⟨d4, baddr ce 4 5, f4⟩) rfl
    rcases TraceN.read (s := ⟨d4, baddr ce 4 5, f4⟩) hdS hbS rfl ht2 with
      rfl | ⟨res, rcx, r11, fl3, data, fill, σ', rfl, hcnt, herr, -, ht3⟩
    · exact .inl hnilPre
    -- the state after the read
    obtain ⟨cR, hcR⟩ : ∃ cR, cR = (returnedRead ⟨d4, baddr ce 4 5, f4⟩ res rcx r11 fl3 data fill).core :=
      ⟨_, rfl⟩
    have hsR : returnedRead ⟨d4, baddr ce 4 5, f4⟩ res rcx r11 fl3 data fill = ⟨cR, baddr ce 4 6, fl3⟩ := by
      rw [hcR, ← hnextS] <;> rfl
    rw [hsR] at ht3
    have hrax : cR.readReg .rax = res := by
      rw [hcR]; exact returnedRead_rax ..
    have hregsR : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → cR.readReg r = d4.readReg r := by
      intro r h1 h2 h3; rw [hcR]; exact returnedRead_other _ _ _ _ _ _ _ r h1 h2 h3
    have hrdx : cR.readReg .rdx = UInt64.ofNat (inputCap input.layout - acc.length) :=
      hregsR .rdx (by decide) (by decide) (by decide)
    have hmemR : cR.memory = readInto core.memory (UInt64.ofNat (inputBase input.layout + acc.length))
        (UInt64.ofNat (inputCap input.layout - acc.length)) data fill := by
      rw [hcR]; rfl
    have hfileR : FileAt ce cR.memory := by
      intro i hi
      rw [hmemR, readInto_apart]
      · exact hfile i hi
      · rw [sub_toNat_wrap (by omega) (by omega) (by omega), toNat_small (by omega)]
        omega
    have hbufR : ∀ j < acc.length, cR.memory.bytes (UInt64.ofNat (inputBase input.layout + j)) = acc[j]! := by
      intro j hj
      rw [hmemR, readInto_apart]
      · exact hbuf j hj
      · rw [sub_toNat_wrap (by omega) (by omega) (by omega), toNat_small (by omega)]
        omega
    -- the terminator: signed negative is a failed read
    have hlt := signedLt_zero res
    by_cases hneg : 2 ^ 63 ≤ res.toNat
    · obtain ⟨f5, e5⟩ := brun_cmpI ce (b := 4) (j := 6) (by decide) (by rw [BBk.block_readSys]; rfl)
        (by rw [BBk.block_readSys]) cR fl3 (taken := true) (by rw [hrax, hlt]; exact decide_eq_true hneg)
      have hdata : data = [] := herr hneg
      subst hdata
      have hev : (⟨d4, baddr ce 4 5, f4⟩ : ByteEval.State).core.readReg .rdi = 0 := rfl
      rw [hev]
      rcases TraceN.through e5 ht3 with rfl | ⟨-, ht4⟩
      · exact .inl ⟨.error, _, .error hroom hneg, List.prefix_refl _⟩
      exact .inr ⟨.error, _, σ', .error hroom hneg, rfl,
        byte_report_path ce .readFail (core := cR) (fl := f5) hfileR ht4⟩
    have hres63 : res.toNat < 2 ^ 63 := by omega
    obtain ⟨hdlen, hdle⟩ := hcnt hres63
    have hev : (⟨d4, baddr ce 4 5, f4⟩ : ByteEval.State).core.readReg .rdi = 0 := rfl
    rw [hev]
    obtain ⟨f5, e5⟩ := brun_cmpI ce (b := 4) (j := 6) (by decide) (by rw [BBk.block_readSys]; rfl)
      (by rw [BBk.block_readSys]) cR fl3 (taken := false) (by rw [hrax, hlt]; exact decide_eq_false hneg)
    have hdx : (⟨d4, baddr ce 4 5, f4⟩ : ByteEval.State).core.readReg .rdx = UInt64.ofNat (inputCap input.layout - acc.length) := rfl
    rw [hdx, toNat_small (by omega)] at hdle
    have hpre1 : ∃ out ρr, ReadsTo (inputCap input.layout) acc out ρr ∧ [Sys.read 0 data res] <+: ρr := by
      by_cases hz0 : res.toNat = 0
      · have hd0 : data = [] := List.length_eq_zero_iff.mp (by omega)
        subst hd0
        have hr0 : res = 0 := UInt64.toNat_inj.mp (by rw [hz0]; rfl)
        subst hr0
        exact ⟨.eof acc, _, .eof hroom, List.prefix_refl _⟩
      · by_cases hroom' : (acc ++ data).length < inputCap input.layout
        · exact ⟨.eof (acc ++ data), _, .more hroom (by omega) hdle hdlen (.eof hroom'), ⟨[_], rfl⟩⟩
        · exact ⟨.full, _, .more hroom (by omega) hdle hdlen (.full (by simp [hdlen] at hroom' ⊢; omega)),
            List.prefix_refl _⟩
    rcases TraceN.through e5 ht3 with rfl | ⟨-, ht4⟩
    · exact .inl hpre1
    by_cases hz : res = 0
    · -- the end of the input
      subst hz
      have hdnil : data = [] := List.length_eq_zero_iff.mp (by rw [hdlen]; rfl)
      subst hdnil
      obtain ⟨f6, e6⟩ := brun_cmpI ce (b := 5) (j := 0) (by decide) (by rw [BBk.block_readGot]; rfl)
        (by rw [BBk.block_readGot]) cR f5 (taken := true) (by rw [bholds_eq, hrax]; rfl)
      have hregs8 : ReadRegs input cR acc.length :=
        ⟨by rw [hregsR .rsp (by decide) (by decide) (by decide)]; exact hregs.rsp,
         by rw [hregsR .rbp (by decide) (by decide) (by decide)]; exact hregs.rbp,
         by rw [hregsR .r12 (by decide) (by decide) (by decide)]; exact hregs.r12,
         by rw [hregsR .r13 (by decide) (by decide) (by decide)]; exact hregs.r13,
         by rw [hregsR .r14 (by decide) (by decide) (by decide)]; exact hregs.r14,
         by rw [hregsR .r15 (by decide) (by decide) (by decide)]; exact hregs.r15⟩
      rcases TraceN.through e6 ht4 with rfl | ⟨-, ht5⟩
      · exact .inl ⟨.eof acc, _, .eof hroom, List.prefix_refl _⟩
      exact .inr ⟨.eof acc, _, σ', .eof hroom, rfl, cR, f6, _, ht5, hregs8, hbufR, hfileR, hroom⟩
    · -- more bytes
      have hpos : 0 < res.toNat := by
        rcases Nat.eq_zero_or_pos res.toNat with h | h
        · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hz
        · exact h
      obtain ⟨f6, e6⟩ := brun_cmpI ce (b := 5) (j := 0) (by decide) (by rw [BBk.block_readGot]; rfl)
        (by rw [BBk.block_readGot]) cR f5 (taken := false) (by rw [bholds_eq, hrax]; simpa using hz)
      have hgt : Condition.holds .unsignedGt .w64 (cR.readReg .rax) (cR.readReg .rdx) = false := by
        rw [bholds_unsignedGt, hrax, hrdx, toNat_small (by omega)]
        exact decide_eq_false (by omega)
      obtain ⟨f7, e7⟩ := brun_cmpR ce (b := 6) (j := 0) (by decide) (by rw [BBk.block_readAdv]; rfl)
        (by rw [BBk.block_readAdv]) cR f6 (taken := false) hgt
      obtain ⟨f8, e8⟩ := bstep_alu ce (b := 7) (j := 0) (by decide) (op := .add) (w := .w64) (r := .r15)
        (src := .reg .rax) (by rw [BBk.block_readStep]; rfl) cR f7
      let c8 := cR.setReg .r15 (UInt64.ofNat (acc.length + res.toNat))
      have hadd : cR.writeReg .w64 .r15 (AluOp.add.eval (cR.readReg .r15)
          ((AluSource.reg .rax).eval cR)) = c8 := by
        have h15 : cR.readReg .r15 = UInt64.ofNat acc.length :=
          (hregsR .r15 (by decide) (by decide) (by decide)).trans hregs.r15
        have hsum : UInt64.ofNat acc.length + res = UInt64.ofNat (acc.length + res.toNat) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toNat_small (by omega), toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [Core.writeReg, AluOp.eval, AluSource.eval, h15, hrax, hsum] <;> rfl
      rw [hadd] at e8
      have e9 := bstep_jump ce (b := 7) (by decide) (t := UInt32.ofNat 3) (by rw [BBk.block_readStep])
        (s := ⟨c8, baddr ce 7 1, f8⟩) (by rw [BBk.block_readStep]; rfl)
      have hrunM := run_comp e6 (run_comp e7 (run_comp (run_one e8) (run_one e9)))
      rcases TraceN.through hrunM ht4 with rfl | ⟨-, ht5⟩
      · exact .inl hpre1
      let acc' := acc ++ data
      have hlen' : acc'.length = acc.length + res.toNat := by simp [acc', hdlen]
      have hregs' : ReadRegs input c8 acc'.length :=
        ⟨by rw [Core.readReg, show c8.registers .rsp = cR.readReg .rsp from rfl,
            hregsR .rsp (by decide) (by decide) (by decide)]; exact hregs.rsp,
         by rw [Core.readReg, show c8.registers .rbp = cR.readReg .rbp from rfl,
            hregsR .rbp (by decide) (by decide) (by decide)]; exact hregs.rbp,
         by rw [Core.readReg, show c8.registers .r12 = cR.readReg .r12 from rfl,
            hregsR .r12 (by decide) (by decide) (by decide)]; exact hregs.r12,
         by rw [Core.readReg, show c8.registers .r13 = cR.readReg .r13 from rfl,
            hregsR .r13 (by decide) (by decide) (by decide)]; exact hregs.r13,
         by rw [Core.readReg, show c8.registers .r14 = cR.readReg .r14 from rfl,
            hregsR .r14 (by decide) (by decide) (by decide)]; exact hregs.r14,
         by rw [hlen']; rfl⟩
      have hbuf' : BufferHolds input c8.memory acc' := by
        intro j hj
        show cR.memory.bytes _ = _
        have hj' : j < (acc ++ data).length := by simpa [acc', hlen'] using hj
        rw [show acc' = acc ++ data from rfl, getElem!_pos (acc ++ data) j hj']
        by_cases hja : j < acc.length
        · rw [hbufR j hja, getElem!_pos acc j hja, List.getElem_append_left hja]
        · have hjd : j - acc.length < data.length := by simp at hj'; omega
          rw [show UInt64.ofNat (inputBase input.layout + j) = UInt64.ofNat (inputBase input.layout + acc.length) + UInt64.ofNat (j - acc.length) by
            rw [← UInt64.ofNat_add]; congr 1; omega]
          rw [hmemR, readInto_data hjd (by rw [toNat_small (by omega)]; omega) (by rw [toNat_small (by omega)]; omega)]
          rw [List.getElem_append_right (by omega)]
      have hfile' : FileAt ce c8.memory := hfileR
      have hcap' : acc'.length ≤ (inputCap input.layout) := by rw [hlen']; omega
      have hfuel' : (inputCap input.layout) - acc'.length < fuel := by rw [hlen']; omega
      rcases byte_read_loop fuel acc' hfuel' hregs' hbuf' hfile' hcap' ht5 with
        ⟨out, ρr, hrd, hpre⟩ | ⟨out, ρr, ρ', hrd, heq, hrest⟩
      · obtain ⟨t, ht⟩ := hpre
        exact .inl ⟨out, _, .more hroom hpos (by omega) hdlen hrd, ⟨t, by rw [List.cons_append, ht]⟩⟩
      · exact .inr ⟨out, _, ρ', .more hroom hpos (by omega) hdlen hrd, by rw [heq]; rfl, hrest⟩

end

end IxCC.X86.Exe.Bytes
