import IxCC.Exe.Cells.SafeStepBase

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86 IxCC.X86.Exe IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process IxCC.X86.Exe.Cert SB CB

section GenericMulDiv
variable {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}

include h64 in
theorem safe_umul64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.mulM r))
    (core : Core) (fl : ByteEval.Flags) :
    let prod := (core.readReg r).toNat * (core.readReg .rax).toNat
    ∃ fl', SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨((core.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx
          (UInt64.ofNat (prod / 2 ^ 64))).withPerms noHeaderR (inSegsW segs),
        P.addr b (j + 1), fl'⟩ := by
  intro prod
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  obtain ⟨fl', hst⟩ := ShellAt.step_umul64 hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [readReg_withPerms, readReg_withPerms, setReg_withPerms, setReg_withPerms] at hst
  exact ⟨fl', SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩⟩

include h64 in
theorem safe_div64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.divM r))
    (core : Core) (fl : ByteEval.Flags)
    (hhi : core.readReg .rdx = 0) (hd : 0 < (core.readReg r).toNat) :
    ∃ fl', SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨((core.setReg .rax
          (UInt64.ofNat ((core.readReg .rax).toNat / (core.readReg r).toNat))).setReg
          .rdx (UInt64.ofNat ((core.readReg .rax).toNat % (core.readReg r).toNat))).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl'⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  obtain ⟨fl', hst⟩ := ShellAt.step_div64 hb hi (core.withPerms noHeaderR (inSegsW segs)) fl hhi hd
  rw [readReg_withPerms, readReg_withPerms, setReg_withPerms, setReg_withPerms] at hst
  exact ⟨fl', SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩⟩

include h64 in
theorem safe_div128 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.divM r))
    (core : Core) (fl : ByteEval.Flags)
    (hhi : (core.readReg .rdx).toNat < (core.readReg r).toNat) :
    let d := (core.readReg .rdx).toNat * 2 ^ 64 + (core.readReg .rax).toNat
    ∃ fl', SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨((core.setReg .rax (UInt64.ofNat (d / (core.readReg r).toNat))).setReg
          .rdx (UInt64.ofNat (d % (core.readReg r).toNat))).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl'⟩ := by
  intro d
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  obtain ⟨fl', hst⟩ := ShellAt.step_div128 hb hi (core.withPerms noHeaderR (inSegsW segs)) fl hhi
  rw [readReg_withPerms, readReg_withPerms, readReg_withPerms,
    setReg_withPerms, setReg_withPerms] at hst
  exact ⟨fl', SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩⟩

end GenericMulDiv

end IxCC.Exe.Cells
