import IxCC.Exe.Cells.SafeStepMem
import IxCC.Exe.Cells.SafeStepMulDiv

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86 IxCC.X86.Exe IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Plain (exec_add64_mr add64_carry_test)
open IxCC.X86.Exe.Process IxCC.X86.Exe.Cert SB CB

section GenericBranch
variable {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}


private theorem shell_branch_target {taken : Bool} {t f : Nat}
    (ht : t < 2 ^ 32) (hf : f < 2 ^ 32) :
    UInt64.ofNat (fileBase + (P.origin +
      Shell.blockOffset P.prog (if taken then UInt32.ofNat t else UInt32.ofNat f).toNat)) =
    P.addr (if taken then t else f) 0 := by
  cases taken <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ShellAt.addr_zero,
      UInt32.toNat_ofNat_of_lt' ht, UInt32.toNat_ofNat_of_lt' hf]

include h64 in
theorem safe_ifNz {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : (core.readReg r != 0) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    ∃ fl', SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ := by
  have hex := exec_test
    ((⟨core, P.addr b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs)) r r
    (Encode.encodeOp { mn := .test, w := .w64, form := .MR } [.reg r, .reg r]).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := segs) P.valid h64 P.fit (P.get hb) hterm
    (s := ⟨core, P.addr b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := ByteEval.aluFlags .and .w64 (core.readReg r) (core.readReg r))
    hex (taken := taken) (by rw [test_ne_self, htk])
  rw [shell_branch_target ht hf] at h
  exact ⟨_, h⟩

include h64 in
theorem safe_cmpI {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    ∃ fl', SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
  let fl' := cmp.flags (core.withPerms noHeaderR (inSegsW segs))
  have hex := exec_compare cmp
    ((⟨core, P.addr b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs))
    (Encode.encodeOp cmp.row.1 cmp.row.2).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := segs) P.valid h64 P.fit (P.get hb)
    (o := cmp.row.1) (args := cmp.row.2) (cond := c) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, P.addr b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := fl') hex (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  rw [shell_branch_target ht hf] at h
  exact ⟨fl', h⟩

include h64 in
theorem safe_cmpR {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    ∃ fl', SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .reg s }
  let fl' := cmp.flags (core.withPerms noHeaderR (inSegsW segs))
  have hex := exec_compare cmp
    ((⟨core, P.addr b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs))
    (Encode.encodeOp cmp.row.1 cmp.row.2).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := segs) P.valid h64 P.fit (P.get hb)
    (o := cmp.row.1) (args := cmp.row.2) (cond := c) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, P.addr b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := fl') hex (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  rw [shell_branch_target ht hf] at h
  exact ⟨fl', h⟩

include h64 in
theorem safe_addCarry {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {d s : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = CB.addC d s t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : decide (2 ^ 64 ≤ (core.readReg d).toNat + (core.readReg s).toNat) = taken)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    let core' := core.setReg d (core.readReg d + core.readReg s)
    let fl' := ByteEval.aluFlags .add .w64 (core.readReg d) (core.readReg s)
    SafeByteRun P.image segs (if taken then 2 else 3) ⟨core, P.addr b j, fl⟩
      ⟨core'.withPerms noHeaderR (inSegsW segs), P.addr (if taken then t else f) 0, fl'⟩ := by
  intro core' fl'
  have hadd := exec_add64_mr
    ((⟨core, P.addr b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs)) d s
    (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg d, .reg s]).size
  simp only [ByteEval.State.withPerms, readReg_withPerms, setReg_withPerms] at hadd
  have hadd' : ByteEval.execute
      ⟨.op { mn := .add, w := .w64, form := .MR } [.reg d, .reg s],
        (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg d, .reg s]).size⟩
      ((⟨core, P.addr b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW segs)) =
      .ok ⟨core'.withPerms noHeaderR (inSegsW segs),
        (⟨core, P.addr b j, fl⟩ : ByteEval.State).rip +
          UInt64.ofNat
            (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg d, .reg s]).size,
        fl'⟩ := hadd
  have htest : fl'.test .unsignedLt = some taken := by
    rw [show fl' = ByteEval.aluFlags .add .w64 (core.readReg d) (core.readReg s) from rfl,
      add64_carry_test, htk]
  have h := safe_run_branch (segs := segs) P.valid h64 P.fit (P.get hb)
    (o := { mn := .add, w := .w64, form := .MR }) (args := [.reg d, .reg s])
    (cond := .unsignedLt) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, P.addr b j, fl⟩) (by rw [hsz]; rfl)
    (core := core') (fl := fl') hadd' htest
  rw [shell_branch_target ht hf] at h
  exact h

include h64 in
theorem safe_sys {b j : Nat} (hb : b < P.prog.blocks.size)
    (hi : (blockAt P.prog b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = P.addr b j)
    (hdoc : Documented s)
    (hbuf : s.core.readReg .rax = 1 →
      ∀ i < (s.core.readReg .rdx).toNat, ¬ HeaderAddr (s.core.readReg .rsi + UInt64.ofNat i)) :
    SafeSysStep P.image s := by
  obtain ⟨-, hsys, -⟩ := ShellAt.syscall_at hb hi hrip
  have hlt1 : (s.rip - fetchBase).toNat + 1 < P.image.size := by
    by_cases h : (s.rip - fetchBase).toNat + 1 < P.image.size
    · exact h
    · exfalso
      have hnone := getElem?_neg P.image ((s.rip - fetchBase).toNat + 1) h
      unfold syscallAt at hsys; rw [hnone] at hsys; cases hsys.2
  have hlt0 : fileBase + (P.origin + Shell.blockOffset P.prog b +
      Shell.instrOffset (blockAt P.prog b) j) < fileBase + P.image.size := by
    have hm := P.valid.instr b _ (P.get hb) j _ hi
    simp only [Shell.instrMatches, Bool.and_eq_true, beq_iff_eq] at hm
    let off := P.origin + Shell.blockOffset P.prog b + Shell.instrOffset (blockAt P.prog b) j
    have hlt_off : off < P.image.size := by
      by_cases hlt' : off < P.image.size
      · exact hlt'
      · exfalso
        have hnone := getElem?_neg P.image off hlt'
        have h1 : P.image[off]? = some 15 := hm.1.2
        rw [hnone] at h1; cases h1
    omega
  exact ⟨by rw [hrip]; exact shell_addr_ge64 h64 hlt0, hlt1, hsys, hdoc, hbuf⟩

end GenericBranch

end IxCC.Exe.Cells
