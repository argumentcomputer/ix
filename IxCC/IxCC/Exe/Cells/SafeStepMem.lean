import IxCC.Exe.Cells.SafeStepBase

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86 IxCC.X86.Exe IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process IxCC.X86.Exe.Cert SB CB

section GenericMem
variable {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}

private theorem mem_withPerms_of (c : Core) (r w : Word → Bool) :
    (c.withPerms r w).memory = c.memory.withPerms r w := rfl

private theorem with_mem_withPerms (c : Core) (m : Memory) (r w : Word → Bool) :
    ({ c.withPerms r w with memory := m.withPerms r w } : Core) =
      ({ c with memory := m } : Core).withPerms r w := rfl

include h64 in
theorem safe_load64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld r a))
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ∀ k < 8, ¬ HeaderAddr (a.eval core + UInt64.ofNat k)) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg r (core.memory.read64 (a.eval core))).withPerms noHeaderR (inSegsW segs),
        P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hr : (core.memory.withPerms noHeaderR (inSegsW segs)).read64? (a.eval core) =
      .ok (core.memory.read64 (a.eval core)) := strict_read? hnh
  have hx := exec_load64 ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩ r a
    (Shell.Instr.size (SB.ld r a))
  dsimp only at hx
  rw [eval_withPerms, mem_withPerms_of, hr] at hx
  dsimp only at hx
  rw [setReg_withPerms] at hx
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt,
    ShellAt.step_ok hb hi (fun _ h => by cases h) rfl hx⟩

include h64 in
theorem safe_load8 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld8 r a))
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ¬ HeaderAddr (a.eval core)) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg r (Width.w8.truncate (core.memory.read .w8 (a.eval core)))).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hr : (core.memory.withPerms noHeaderR (inSegsW segs)).read? .w8 (a.eval core) =
      .ok (core.memory.read .w8 (a.eval core)) :=
    strict_read? (fun k hk => by
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0; rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hnh)
  have hx := exec_load8 ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩ r a
    (Shell.Instr.size (SB.ld8 r a))
  dsimp only at hx
  rw [eval_withPerms, mem_withPerms_of, hr] at hx
  dsimp only at hx
  rw [setReg_withPerms] at hx
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt,
    ShellAt.step_ok hb hi (fun _ h => by cases h) rfl hx⟩

include h64 in
theorem safe_store64 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st a r))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments segs (a.eval core + UInt64.ofNat k)) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨({ core with memory := core.memory.write .w64 (a.eval core) (core.readReg r) }).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hw : (core.memory.withPerms noHeaderR (inSegsW segs)).write64?
        (a.eval core) (core.readReg r) =
      .ok ((core.memory.write .w64 (a.eval core) (core.readReg r)).withPerms
        noHeaderR (inSegsW segs)) := strict_write? hseg
  have hx := exec_store64 ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩ a r
    (Shell.Instr.size (SB.st a r))
  dsimp only at hx
  rw [eval_withPerms, readReg_withPerms, mem_withPerms_of, hw] at hx
  dsimp only at hx
  rw [with_mem_withPerms] at hx
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt,
    ShellAt.step_ok hb hi (fun _ h => by cases h) rfl hx⟩

include h64 in
theorem safe_store8 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st8 a r))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ¬ OutsideSegments segs (a.eval core)) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨({ core with memory := core.memory.write .w8 (a.eval core) (core.readReg r) }).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hw : (core.memory.withPerms noHeaderR (inSegsW segs)).write? .w8
        (a.eval core) (core.readReg r) =
      .ok ((core.memory.write .w8 (a.eval core) (core.readReg r)).withPerms
        noHeaderR (inSegsW segs)) :=
    strict_write? (fun k hk => by
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0; rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hseg)
  have hx := exec_store8 ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩ a r
    (Shell.Instr.size (SB.st8 a r))
  dsimp only at hx
  rw [eval_withPerms, readReg_withPerms, mem_withPerms_of, hw] at hx
  dsimp only at hx
  rw [with_mem_withPerms] at hx
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt,
    ShellAt.step_ok hb hi (fun _ h => by cases h) rfl hx⟩

include h64 in
theorem safe_jump {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {t : Nat} (hterm : (blockAt P.prog b).terminator = SB.jmp t)
    (core : Core) (fl : ByteEval.Flags) (ht : t < 2 ^ 32 := by decide) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW segs), P.addr t 0, fl⟩ := by
  have hlt := hsz ▸ shell_term_lt hb
  have hst := ShellAt.step_jmp hb hterm ht
    (s := ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩) (by rw [hsz])
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩

include h64 in
theorem safe_call {b j : Nat} (hb : b < P.prog.blocks.size) {t : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments segs (core.readReg .rsp - 8 + UInt64.ofNat k))
    (ht : t < 2 ^ 32 := by decide) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨({ core.setReg .rsp (core.readReg .rsp - 8) with
          memory := core.memory.write .w64 (core.readReg .rsp - 8) (P.addr b (j + 1)) }).withPerms
        noHeaderR (inSegsW segs), P.addr t 0, fl⟩ := by
  have hlt : fileBase + (P.origin + Shell.blockOffset P.prog b +
      Shell.instrOffset (blockAt P.prog b) j) < fileBase + P.image.size := by
    have hm := P.valid.instr b _ (P.get hb) j _ hi
    simp only [Shell.instrMatches, Shell.targets, Bool.and_eq_true] at hm
    have hd := decodeAt_lt (decodes_some hm.2)
    omega
  have hst := ShellAt.step_call hb hi
    (s := ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩) rfl
  have hw : (core.memory.withPerms noHeaderR (inSegsW segs)).write64?
        (core.readReg .rsp - 8) (P.addr b (j + 1)) =
      .ok ((core.memory.write .w64 (core.readReg .rsp - 8) (P.addr b (j + 1))).withPerms
        noHeaderR (inSegsW segs)) := strict_write? hseg
  dsimp only at hst
  rw [UInt32.toNat_ofNat_of_lt' ht, readReg_withPerms, mem_withPerms_of, hw] at hst
  dsimp only at hst
  rw [setReg_withPerms, with_mem_withPerms] at hst
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩

include h64 in
theorem safe_ret {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    (hterm : (blockAt P.prog b).terminator = .ret)
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ∀ k < 8, ¬ HeaderAddr (core.readReg .rsp + UInt64.ofNat k)) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg .rsp (core.readReg .rsp + 8)).withPerms noHeaderR (inSegsW segs),
        core.memory.read64 (core.readReg .rsp), fl⟩ := by
  have hlt := hsz ▸ shell_term_lt hb
  have hst := ShellAt.step_ret hb hterm
    (s := ⟨core.withPerms noHeaderR (inSegsW segs), P.addr b j, fl⟩) (by rw [hsz])
  have hr : (core.memory.withPerms noHeaderR (inSegsW segs)).read64? (core.readReg .rsp) =
      .ok (core.memory.read64 (core.readReg .rsp)) := strict_read? hnh
  dsimp only at hst
  rw [readReg_withPerms, mem_withPerms_of, hr] at hst
  dsimp only at hst
  rw [setReg_withPerms] at hst
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩

end GenericMem

end IxCC.Exe.Cells
