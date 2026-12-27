/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.X86.Exe.Thread.ConIxShell
import IxCC.X86.Exe.Machine.Proof.Steps

/-!
# `IxCC.X86.Exe.Thread.ConIxShellProof`: Confinement, Dual-Seal `ByteEval` & Arena Exit Code Proofs

Section 3 factored out of `ConIxNativeElf` (builds in parallel with `ConIxAsm`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.ConIxNativeElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.Verifiers.ConIxVerify
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf

/-! ## Section 3: Confinement, Dual `mprotect(PROT_READ)` Seal, `ByteEval` & Arena Exit Code Proofs -/

/-- Exact 22 blocks permitted to contain `.syscall` in `conIxShell`:
- 15 pre-seccomp (`< 120`): `mmapOpen(52)`, `mmapFstat(53)`, `mmapMap(57)`, `mmapClose(58)`,
  `mmapMadvise(59)`, `pipeMmap(62)`, `pipeRead(68)`, `pipeClose(75)`, `oleanOpen(79)`,
  `oleanFstat(80)`, `sealInput(86)`, `phaseAMadviseSys(89)`, `sealEnv(116)`, `prctl(118)`, `seccomp(119)`;
- 7 post-seccomp (`≥ 120`): `spawnOne(123)`, `workerMadvHeapSys(129)`, `workerMadvStkSys(131)`,
  `threadExit(153)`, `joinFutex(158)`, `exitGroup(173)`, `writeSys(175)`. -/
def conIxAllowedSyscallBlocks : List Nat :=
  [CIB.mmapOpen, CIB.mmapFstat, CIB.mmapMap, CIB.mmapClose, CIB.mmapMadvise,
   CIB.pipeMmap, CIB.pipeRead, CIB.pipeClose, CIB.oleanOpen, CIB.oleanFstat,
   CIB.sealInput, CIB.phaseAMadviseSys, CIB.sealEnv, CIB.prctl, CIB.seccomp,
   CIB.spawnOne, CIB.workerMadvHeapSys, CIB.workerMadvStkSys,
   CIB.threadExit, CIB.joinFutex, CIB.exitGroup, CIB.writeSys]

private theorem conIxBlockCli_noSyscall (s : ConIxShellSpec) (k : Nat) (hk : k < 57) :
    blockHasSyscall (conIxBlockCli s k) = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _
  | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _
  | 50, _ | 51, _ | 52, _ | 53, _ | 54, _ | 55, _ | 56, _ => rfl
  | _ + 57, h => exact absurd h (by omega)

private theorem conIxBlockIngress_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 42)
    (hsys : blockHasSyscall (conIxBlockIngress s k) = true) :
    k = 3 ∨ k = 4 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 20 ∨ k = 28 ∨ k = 32 ∨ k = 33 ∨ k = 40 := by
  match k, hk with
  | 3, _  => exact .inl rfl
  | 4, _  => exact .inr (.inl rfl)
  | 9, _  => exact .inr (.inr (.inl rfl))
  | 10, _ => exact .inr (.inr (.inr (.inl rfl)))
  | 11, _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 14, _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | 20, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | 28, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  | 32, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  | 33, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  | 40, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))
  | 0, _ | 1, _ | 2, _ | 5, _ | 6, _ | 7, _ | 8, _ | 12, _ | 13, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _
  | 26, _ | 27, _ | 29, _ | 30, _ | 31, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _ | 41, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 42, h => exact absurd h (by omega)

private theorem conIxBlockPhaseA_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 7)
    (hsys : blockHasSyscall (conIxBlockPhaseA s k) = true) : k = 1 := by
  match k, hk with
  | 1, _ => rfl
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 7, h => exact absurd h (by omega)

private theorem conIxBlockImmortal_noSyscall (cfg : IxckShellConfig) (k : Nat) (hk : k < 21) :
    blockHasSyscall (conIxBlockImmortal cfg k) = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | _ + 21, h => exact absurd h (by omega)

private theorem conIxBlockSeal_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 4)
    (hsys : blockHasSyscall (conIxBlockSeal s k) = true) : k = 0 ∨ k = 2 ∨ k = 3 := by
  match k, hk with
  | 0, _ => exact .inl rfl
  | 1, _ => exact False.elim (Bool.noConfusion hsys)
  | 2, _ => exact .inr (.inl rfl)
  | 3, _ => exact .inr (.inr rfl)
  | _ + 4, h => exact absurd h (by omega)

private theorem conIxBlockSpawn_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 14)
    (hsys : blockHasSyscall (conIxBlockSpawn s k) = true) : k = 3 ∨ k = 9 ∨ k = 11 := by
  match k, hk with
  | 3, _  => exact .inl rfl
  | 9, _  => exact .inr (.inl rfl)
  | 11, _ => exact .inr (.inr rfl)
  | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 12, _ | 13, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 14, h => exact absurd h (by omega)

private theorem conIxBlockWork_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 20)
    (hsys : blockHasSyscall (conIxBlockWork s k) = true) : k = 19 := by
  match k, hk with
  | 19, _ => rfl
  | 11, _ =>
      unfold conIxBlockWork at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 20, h => exact absurd h (by omega)

private theorem conIxBlockJoin_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 35)
    (hsys : blockHasSyscall (conIxBlockJoin s k) = true) : k = 4 ∨ k = 19 ∨ k = 21 := by
  match k, hk with
  | 4, _  => exact .inl rfl
  | 19, _ => exact .inr (.inl rfl)
  | 21, _ => exact .inr (.inr rfl)
  | 13, _ =>
      unfold conIxBlockJoin at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 20, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _
  | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 35, h => exact absurd h (by omega)

private theorem conIxBlockMsg_noSyscall (s : ConIxShellSpec) (k : Nat) :
    blockHasSyscall (conIxBlockMsg s k) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _ + 16 => rfl

/-- **Static AST Syscall Confinement (`conIxShell_syscall_blocks_confined`):**
every block containing `.syscall` in `conIxShell` lies in `conIxAllowedSyscallBlocks`. -/
theorem conIxShell_syscall_blocks_confined (s : ConIxShellSpec) (idx : Nat)
    (hi : idx < (conIxShell s).blocks.size)
    (hsys : blockHasSyscall ((conIxShell s).blocks[idx]'hi) = true) :
    idx ∈ conIxAllowedSyscallBlocks := by
  have hlt : idx < 217 := by rw [conIxShell_blocks_size] at hi; exact hi
  rw [conIxShell_getElem] at hsys
  unfold conIxBlock at hsys
  split at hsys
  · rename_i h; rw [conIxBlockCli_noSyscall s idx h] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2
    rcases conIxBlockIngress_syscalls s (idx - 57) (by omega) hsys with
      h | h | h | h | h | h | h | h | h | h | h
    · exact (show idx = 60 by omega) ▸ (by decide)
    · exact (show idx = 61 by omega) ▸ (by decide)
    · exact (show idx = 66 by omega) ▸ (by decide)
    · exact (show idx = 67 by omega) ▸ (by decide)
    · exact (show idx = 68 by omega) ▸ (by decide)
    · exact (show idx = 71 by omega) ▸ (by decide)
    · exact (show idx = 77 by omega) ▸ (by decide)
    · exact (show idx = 85 by omega) ▸ (by decide)
    · exact (show idx = 89 by omega) ▸ (by decide)
    · exact (show idx = 90 by omega) ▸ (by decide)
    · exact (show idx = 97 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3
    have h := conIxBlockPhaseA_syscalls s (idx - 99) (by omega) hsys
    exact (show idx = 100 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4
    rw [conIxBlockImmortal_noSyscall s.config.base (idx - 106) (by omega)] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2 h3 h4 h5
    rcases conIxBlockSeal_syscalls s (idx - 127) (by omega) hsys with h | h | h
    · exact (show idx = 127 by omega) ▸ (by decide)
    · exact (show idx = 129 by omega) ▸ (by decide)
    · exact (show idx = 130 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6
    rcases conIxBlockSpawn_syscalls s (idx - 131) (by omega) hsys with h | h | h
    · exact (show idx = 134 by omega) ▸ (by decide)
    · exact (show idx = 140 by omega) ▸ (by decide)
    · exact (show idx = 142 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7
    have h := conIxBlockWork_syscalls s (idx - 145) (by omega) hsys
    exact (show idx = 164 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8
    rcases conIxBlockJoin_syscalls s (idx - 165) (by omega) hsys with h | h | h
    · exact (show idx = 169 by omega) ▸ (by decide)
    · exact (show idx = 184 by omega) ▸ (by decide)
    · exact (show idx = 186 by omega) ▸ (by decide)
  · rw [conIxBlockMsg_noSyscall s (idx - 200)] at hsys; exact Bool.noConfusion hsys

private def conIxBlockClosedFrom (minB : Nat) (b : Shell.Block) : Bool :=
  (ixckBlockTermTargets b).all (fun t => decide (minB ≤ t)) &&
  (ixckBlockCallTargets b).all (fun t => decide (minB ≤ t))

private theorem conIxBlockClosedFrom_sound {minB : Nat} {b : Shell.Block}
    (h : conIxBlockClosedFrom minB b = true) :
    (∀ t ∈ ixckBlockTermTargets b, minB ≤ t) ∧
    (∀ t ∈ ixckBlockCallTargets b, minB ≤ t) := by
  simp only [conIxBlockClosedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

private theorem conIxBlockSpawn_closed (s : ConIxShellSpec) (k : Nat) (hk : k < 14) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockSpawn s k) = true := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ => rfl
  | _ + 14, h => exact absurd h (by omega)

private theorem conIxBlockWork_closed (s : ConIxShellSpec) (k : Nat) (hk : k < 20) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockWork s k) = true := by
  match k, hk with
  | 11, _ => unfold conIxBlockWork; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ => rfl
  | _ + 20, h => exact absurd h (by omega)

private theorem conIxBlockJoin_closed (s : ConIxShellSpec) (k : Nat) (hk : k < 35) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockJoin s k) = true := by
  match k, hk with
  | 13, _ => unfold conIxBlockJoin; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ => rfl
  | _ + 35, h => exact absurd h (by omega)

private theorem conIxBlockMsg_closed (s : ConIxShellSpec) (k : Nat) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockMsg s k) = true := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _ + 16 => rfl

/-- **Post-Seccomp Phase-B Control-Flow Closure (`conIxShell_postSeccomp_closed`):**
NO post-seccomp block (`b ≥ CIB.postSeccomp = 120`) has ANY jump, branch, tail-call, or `call`
back into ANY pre-seccomp block (`< 120`)! -/
theorem conIxShell_postSeccomp_closed (s : ConIxShellSpec) :
    ∀ (b : Nat) (hb : b < (conIxShell s).blocks.size), CIB.postSeccomp ≤ b →
      (∀ t ∈ ixckBlockTermTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t) ∧
      (∀ t ∈ ixckBlockCallTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t) := by
  intro b hb hge
  apply conIxBlockClosedFrom_sound
  rw [conIxShell_getElem]
  unfold conIxBlock
  have h131 : CIB.postSeccomp = 131 := rfl
  have h1 : ¬ b < 57 := by omega
  have h2 : ¬ b < 99 := by omega
  have h3 : ¬ b < 106 := by omega
  have h4 : ¬ b < 127 := by omega
  have h5 : ¬ b < 131 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  split
  · rename_i h6; exact conIxBlockSpawn_closed s (b - 131) (by omega)
  split
  · rename_i h6 h7; exact conIxBlockWork_closed s (b - 145) (by omega)
  split
  · rename_i h6 h7 h8; exact conIxBlockJoin_closed s (b - 165) (by omega)
  · exact conIxBlockMsg_closed s (b - 200)

theorem conIxMk_toList {α : Type} (l : List α) : (Array.mk l).toList = l := rfl

private theorem isSyscallInstr_sMovI (r : GPR) (v : Nat) : isSyscallInstr (sMovI r v) = false := rfl

private theorem blockHasSyscallNr_eq (nr : Nat) (b : Shell.Block) :
    blockHasSyscallNr nr b = (blockHasSyscall b && b.instructions.toList.any (· == sMovI .rax nr)) := rfl

private theorem sMovI_ne_sMovI_rax {r : GPR} (hr : r ≠ .rax) (v nr : Nat)
    (hnr : (UInt64.ofNat nr).toNat < 2 ^ 32) :
    (sMovI r v == sMovI .rax nr) = false := by
  unfold sMovI sIns X86.Instr.mov X86.Instr.ofRow movImmRow
  simp only [hnr, ↓reduceIte]
  split
  · cases r <;> first | exact absurd rfl hr | rfl
  · split <;> rfl

/-- **Pre-Seccomp Syscall Uniqueness & Isolation (`conIxShell_syscalls_strictly_pre_seccomp`):**
1. `SYS_mprotect (10)` occurs ONLY in `CIB.sealInput (86)` (`0x0200_0000_0000`) and
   `CIB.sealEnv (116)` (`0x0180_0000_0000`), BOTH strictly `< CIB.prctl (118) < CIB.seccomp (119) < CIB.postSeccomp (120)`;
2. `SYS_openat (257)` occurs ONLY in `CIB.mmapOpen (52)` and `CIB.oleanOpen (79)` (`< CIB.seccomp`);
3. `SYS_mmap (9)` occurs ONLY in `CIB.mmapMap (57)` and `CIB.pipeMmap (62)` (`< CIB.seccomp`);
4. `SYS_read (0)` occurs ONLY in `CIB.pipeRead (68)` (`< CIB.seccomp`)! -/
theorem conIxShell_syscalls_strictly_pre_seccomp (s : ConIxShellSpec) :
    CIB.mmapOpen < CIB.mmapMap ∧ CIB.mmapMap < CIB.pipeMmap ∧
    CIB.pipeMmap < CIB.pipeRead ∧ CIB.pipeRead < CIB.sealInput ∧
    CIB.sealInput < CIB.sealEnv ∧ CIB.sealEnv < CIB.prctl ∧
    CIB.prctl < CIB.seccomp ∧ CIB.seccomp < CIB.postSeccomp ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasMprotectSyscall ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.sealInput ∨ idx = CIB.sealEnv) ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasSyscallNr nrOpenat ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.mmapOpen ∨ idx = CIB.oleanOpen) ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasSyscallNr nrMmap ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.mmapMap ∨ idx = CIB.pipeMmap) ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasSyscallNr nrRead ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.pipeRead) := by
  have hCheck : ∀ (nr : Nat) (pred : Nat → Prop),
      (∀ idx ∈ conIxAllowedSyscallBlocks, ¬ pred idx →
        blockHasSyscallNr nr (conIxBlock s idx) = false) →
      ∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nr ((conIxShell s).blocks[idx]'hi) = true → pred idx := by
    intro nr pred hother idx hi hm
    simp only [blockHasSyscallNr, Bool.and_eq_true] at hm
    have hmem := conIxShell_syscall_blocks_confined s idx hi hm.1
    exact Classical.byContradiction fun hnp => by
      have hf := hother idx hmem hnp
      rw [conIxShell_getElem] at hm
      have hboth : blockHasSyscallNr nr (conIxBlock s idx) = true := by
        simp [blockHasSyscallNr, hm.1, hm.2]
      exact Bool.noConfusion (hboth.symm.trans hf)
  have hRsi : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (sMovI .rsi v == sMovI .rax nr) = false :=
    fun nr hnr v => sMovI_ne_sMovI_rax (by decide) v nr hnr
  have hRdx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (sMovI .rdx v == sMovI .rax nr) = false :=
    fun nr hnr v => sMovI_ne_sMovI_rax (by decide) v nr hnr
  have hRcx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (sMovI .rcx v == sMovI .rax nr) = false :=
    fun nr hnr v => sMovI_ne_sMovI_rax (by decide) v nr hnr
  have hList : ∀ (nr : Nat) (b : Shell.Block),
      b.instructions.toList.any (· == sMovI .rax nr) = false →
      blockHasSyscallNr nr b = false := by
    intro nr b h; rw [blockHasSyscallNr_eq, h, Bool.and_false]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  -- nrMprotect (10)
  · refine hCheck nrMprotect (fun i => i = CIB.sealInput ∨ i = CIB.sealEnv) (fun idx hmem hne => ?_)
    have h10 : (UInt64.ofNat nrMprotect).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 14).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockIngress, conIxPipeMmapInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd (.inl rfl) hne
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, Bool.false_or]; rfl
    · exact absurd (.inr rfl) hne
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrMprotect h10, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrMprotect h10, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, hRcx nrMprotect h10, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- nrOpenat (257)
  · refine hCheck nrOpenat (fun i => i = CIB.mmapOpen ∨ i = CIB.oleanOpen) (fun idx hmem hne => ?_)
    have h257 : (UInt64.ofNat nrOpenat).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (.inl rfl) hne
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 14).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockIngress, conIxPipeMmapInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · rfl
    · rfl
    · exact absurd (.inr rfl) hne
    · rfl
    · apply hList; change (conIxBlockIngress s 40).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockIngress, conIxSealInputInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSeal s 0).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSeal, conIxSealEnvInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, hRcx nrOpenat h257, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- nrMmap (9)
  · refine hCheck nrMmap (fun i => i = CIB.mmapMap ∨ i = CIB.pipeMmap) (fun idx hmem hne => ?_)
    have h9 : (UInt64.ofNat nrMmap).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd (.inl rfl) hne
    · rfl
    · rfl
    · exact absurd (.inr rfl) hne
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 40).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockIngress, conIxSealInputInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSeal s 0).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSeal, conIxSealEnvInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, hRcx nrMmap h9, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- nrRead (0)
  · refine hCheck nrRead (fun i => i = CIB.pipeRead) (fun idx hmem hne => ?_)
    have h0 : (UInt64.ofNat nrRead).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 14).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockIngress, conIxPipeMmapInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 40).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockIngress, conIxSealInputInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSeal s 0).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSeal, conIxSealEnvInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, hRcx nrRead h0, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- `ixckSeccompBpf` also unconditionally kills post-seccomp `SYS_read (0)`! -/
theorem conIxSeccomp_kills_read (a0l a0h a1l a1h a2l a2h : Nat) :
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrRead,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess := by
  rw [ixckSeccompBpf_sound]
  have hnot : ¬ ThreadSeccompAllowed
      { arch := auditArchX8664, nr := nrRead,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } := by
    intro ⟨_, h⟩
    rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  simp [hnot]

/-! ### Real x86-64 `ByteEval` Machine-Code Proofs (`sealInput`, `sealEnv`, `mmapMap`, Arena Exit Codes) -/

private theorem cRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : ByteEval.step text base st0 = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (n + 1) st0 = .ok st2 := by
  simp only [ByteEval.run, h1, bind, Except.bind]; exact h2

private theorem cStep_mov_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (r : GPR) (v : Word)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.mov .w64 r (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg r v, instrAddr p origin b bl (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov, X86.Instr.ofRow] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b bl j, fl⟩ r (.imm v) _)

private theorem cStep_mov_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (d src : GPR)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.mov .w64 d (.reg src))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg src), instrAddr p origin b bl (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b bl j, fl⟩ d (.reg src) _)

private theorem conIxShell_block_eq (s : ConIxShellSpec) {idx : Nat} (hi : idx < 217)
    {bl : Shell.Block} (h : conIxBlock s idx = bl) :
    (conIxShell s).blocks[idx]? = some bl := by
  rw [Array.getElem?_eq_getElem (by rw [conIxShell_blocks_size]; exact hi), conIxShell_getElem, h]

private theorem conIxBlock_sealInput_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.sealInput =
      sBlk (conIxSealInputInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark) := by
  unfold conIxBlock
  have h1 : ¬ CIB.sealInput < 57 := by decide
  have h2 : CIB.sealInput < 99 := by decide
  simp only [h1, h2, ↓reduceIte]; rfl

private theorem conIxBlock_sealEnv_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.sealEnv =
      sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark) := by
  unfold conIxBlock
  have h1 : ¬ CIB.sealEnv < 57 := by decide
  have h2 : ¬ CIB.sealEnv < 99 := by decide
  have h3 : ¬ CIB.sealEnv < 106 := by decide
  have h4 : ¬ CIB.sealEnv < 127 := by decide
  have h5 : CIB.sealEnv < 131 := by decide
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]; rfl

private theorem conIxBlock_mmapMap_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.mmapMap =
      sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose) := by
  unfold conIxBlock
  have h1 : ¬ CIB.mmapMap < 57 := by decide
  have h2 : CIB.mmapMap < 99 := by decide
  simp only [h1, h2, ↓reduceIte]; rfl

private theorem conIxBlock_exitGroup_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.exitGroup =
      sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup) := by
  unfold conIxBlock
  have h1 : ¬ CIB.exitGroup < 57 := by decide
  have h2 : ¬ CIB.exitGroup < 99 := by decide
  have h3 : ¬ CIB.exitGroup < 106 := by decide
  have h4 : ¬ CIB.exitGroup < 127 := by decide
  have h5 : ¬ CIB.exitGroup < 131 := by decide
  have h6 : ¬ CIB.exitGroup < 145 := by decide
  have h7 : ¬ CIB.exitGroup < 165 := by decide
  have h8 : CIB.exitGroup < 200 := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; rfl

private theorem conIxBlock_msg_eq (s : ConIxShellSpec) (m : ConIxMessage) :
    conIxBlock s (CIB.message m) = conIxMessageBlock s m := by
  have hlt : ∀ k < 200, ¬ CIB.message m < k := by
    intro k hk; unfold CIB.message; omega
  unfold conIxBlock
  have h1 : ¬ CIB.message m < 57 := hlt 57 (by decide)
  have h2 : ¬ CIB.message m < 99 := hlt 99 (by decide)
  have h3 : ¬ CIB.message m < 106 := hlt 106 (by decide)
  have h4 : ¬ CIB.message m < 127 := hlt 127 (by decide)
  have h5 : ¬ CIB.message m < 131 := hlt 131 (by decide)
  have h6 : ¬ CIB.message m < 145 := hlt 145 (by decide)
  have h7 : ¬ CIB.message m < 165 := hlt 165 (by decide)
  have h8 : ¬ CIB.message m < 200 := by unfold CIB.message; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  cases m <;> rfl

private theorem sealInput_byteEval_of_block (p : Shell.Program) (cfg : ConIxShellConfig)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.sealInput]? =
      some (sBlk (conIxSealInputInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.sealInput) :
    let bl := sBlk (conIxSealInputInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.sealInput bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = UInt64.ofNat cfg.pipeMaxBytes ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect := by
  let bl := sBlk (conIxSealInputInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.sealInput bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := cStep_mov_imm hv hfit hb .rsi (UInt64.ofNat cfg.pipeMaxBytes) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat cfg.pipeMaxBytes)
  have hs2 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMprotect) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMprotect)
  refine ⟨⟨c4, instrAddr p origin CIB.sealInput bl 4, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 rfl))), rfl, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c4, c3, c2, Core.setReg, Core.readReg]
  · simp [c4, c3, Core.setReg, Core.readReg]
  · simp [c4, Core.setReg, Core.readReg]

/-- Real `ByteEval` proof: `CIB.sealInput` invokes `mprotect(0x0200_0000_0000, cfg.pipeMaxBytes, PROT_READ)`. -/
theorem conIxShell_sealInput_byteEval (s : ConIxShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (conIxShell s) origin CIB.sealInput) :
    let bl := sBlk (conIxSealInputInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.sealInput bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.config.pipeMaxBytes ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect :=
  sealInput_byteEval_of_block (conIxShell s) s.config hv hfit
    (conIxShell_block_eq s (idx := CIB.sealInput) (by decide) (conIxBlock_sealInput_eq s)) st hrip

private theorem sealEnv_byteEval_of_block (p : Shell.Program) (cfg : ConIxShellConfig)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.sealEnv]? =
      some (sBlk (conIxSealEnvInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.sealEnv) :
    let bl := sBlk (conIxSealEnvInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat cfg.base.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect := by
  let bl := sBlk (conIxSealEnvInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.sealEnv bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rdi (UInt64.ofNat ixckEnvRegionBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat ixckEnvRegionBase)
  have hs1 := cStep_mov_imm hv hfit hb .rsi (UInt64.ofNat cfg.base.envArea) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat cfg.base.envArea)
  have hs2 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMprotect) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMprotect)
  refine ⟨⟨c4, instrAddr p origin CIB.sealEnv bl 4, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 rfl))), rfl, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c4, c3, c2, Core.setReg, Core.readReg]
  · simp [c4, c3, Core.setReg, Core.readReg]
  · simp [c4, Core.setReg, Core.readReg]

/-- Real `ByteEval` proof: `CIB.sealEnv` invokes `mprotect(0x0180_0000_0000, cfg.base.envArea, PROT_READ)`. -/
theorem conIxShell_sealEnv_byteEval (s : ConIxShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (conIxShell s) origin CIB.sealEnv) :
    let bl := sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.config.base.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect :=
  sealEnv_byteEval_of_block (conIxShell s) s.config hv hfit
    (conIxShell_block_eq s (idx := CIB.sealEnv) (by decide) (conIxBlock_sealEnv_eq s)) st hrip

private theorem mmapMap_byteEval_of_block (p : Shell.Program)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.mmapMap]? =
      some (sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.mmapMap) :
    let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap := by
  let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.mmapMap bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := cStep_mov_reg hv hfit hb .rsi .r15 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (c1.readReg .r15)
  have hs2 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := cStep_mov_imm hv hfit hb .r10 (UInt64.ofNat mapPrivateFixedNoreplace) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .r10 (UInt64.ofNat mapPrivateFixedNoreplace)
  have hs4 := cStep_mov_reg hv hfit hb .r8 .rbx (j := 4) rfl (c := c4) (fl := fl)
  let c5 := c4.setReg .r8 (c4.readReg .rbx)
  have hs5 := cStep_mov_imm hv hfit hb .r9 0 (j := 5) rfl (c := c5) (fl := fl)
  let c6 := c5.setReg .r9 0
  have hs6 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMmap) (j := 6) rfl (c := c6) (fl := fl)
  let c7 := c6.setReg .rax (UInt64.ofNat nrMmap)
  refine ⟨⟨c7, instrAddr p origin CIB.mmapMap bl 7, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 (cRun_succ hs4 (cRun_succ hs5 (cRun_succ hs6 rfl)))))),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, Core.setReg, Core.readReg]
  · simp [c7, Core.setReg, Core.readReg]

/-- Real `ByteEval` proof: `CIB.mmapMap` invokes `mmap(0x0200_0000_0000, st_size, PROT_READ, MAP_PRIVATE|MAP_FIXED_NOREPLACE, fd, 0)`. -/
theorem conIxShell_mmap_byteEval (s : ConIxShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (conIxShell s) origin CIB.mmapMap) :
    let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap :=
  mmapMap_byteEval_of_block (conIxShell s) hv hfit
    (conIxShell_block_eq s (idx := CIB.mmapMap) (by decide) (conIxBlock_mmapMap_eq s)) st hrip

private theorem msg_byteEval_of_block (p : Shell.Program) (s : ConIxShellSpec) (m : ConIxMessage)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.message m]? = some (conIxMessageBlock s m))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin (CIB.message m)) :
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = blockAddr p origin CIB.report ∧
      st'.core.readReg .r15 = UInt64.ofNat m.status := by
  rcases hmn : conIxMessageAt s.data m with ⟨a, n⟩
  have hbl : conIxMessageBlock s m =
      sBlk #[sMovI .rsi a, sMovI .rdx n, sMovI .r15 m.status] (sJump CIB.report) := by
    simp [conIxMessageBlock, hmn]
  rw [hbl] at hb
  let bl := sBlk #[sMovI .rsi a, sMovI .rdx n, sMovI .r15 m.status] (sJump CIB.report)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin (CIB.message m) bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rsi (UInt64.ofNat a) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsi (UInt64.ofNat a)
  have hs1 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat n) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rdx (UInt64.ofNat n)
  have hs2 := cStep_mov_imm hv hfit hb .r15 (UInt64.ofNat m.status) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .r15 (UInt64.ofNat m.status)
  have hs3 := hv.step_jump hfit hb (t := UInt32.ofNat CIB.report) rfl
    (s := ⟨c3, instrAddr p origin (CIB.message m) bl 3, fl⟩) rfl
  refine ⟨⟨c3, blockAddr p origin CIB.report, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 rfl))), rfl, ?_⟩
  simp [c3, Core.setReg, Core.readReg]

private theorem exitGroup_byteEval_of_block (p : Shell.Program)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.exitGroup]? =
      some (sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.exitGroup) :
    let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.exitGroup bl 1 ∧
      st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
      st'.core.readReg .rdi = st.core.readReg .rdi := by
  let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.exitGroup bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrExitGroup) (j := 0) rfl (c := c) (fl := fl)
  refine ⟨⟨c.setReg .rax (UInt64.ofNat nrExitGroup), instrAddr p origin CIB.exitGroup bl 1, fl⟩,
    cRun_succ hs0 rfl, rfl, ?_, ?_⟩
  · simp [Core.setReg, Core.readReg]
  · simp [Core.setReg, Core.readReg]

private theorem conIxShell_exitGroup_byteEval (s : ConIxShellSpec)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr (conIxShell s) origin CIB.exitGroup) :
    let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.exitGroup bl 1 ∧
      st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
      st'.core.readReg .rdi = st.core.readReg .rdi :=
  exitGroup_byteEval_of_block (conIxShell s) hv hfit
    (conIxShell_block_eq s (idx := CIB.exitGroup) (by decide) (conIxBlock_exitGroup_eq s)) st hrip

/-- **Headline Theorem 5 (`conIxArenaExitCode_preserved`):**
Machine-checked proof that `ConIxNativeElf` strictly preserves exact Lean Kernel Arena
exit codes (`0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE`):
1. Algebraic injectivity & deterministic multi-thread verdict reduction laws (`combine`
   commutativity, associativity, idempotence; `verdictOfFlags` priority `reject > decline > accept`);
2. Exact block-level routing in `conIxShell`:
   - `CIB.checkRejectFlag` routes nonzero `rejectFlag` → `CIB.message .reject` (`exit 1`),
     zero → `CIB.checkDeclineFlag`;
   - `CIB.checkDeclineFlag` routes nonzero `declineFlag` → `CIB.message .decline` (`exit 2`),
     zero → `CIB.render` → `CIB.output` (`rdi = 0`) → `CIB.exitGroup` (`exit 0`);
   - `CIB.fail72` routes status `72` → `CIB.message .reject` (`exit 1`);
   - `CIB.fail73` routes status `73` → `CIB.message .decline` (`exit 2`);
3. Real x86-64 `ByteEval.run` machine-code proofs proving:
   - `CIB.message .reject` sets `r15 = 1 = ConIxVerdict.reject.exitCode` and jumps to `CIB.report`;
   - `CIB.message .decline` sets `r15 = 2 = ConIxVerdict.decline.exitCode` and jumps to `CIB.report`;
   - `CIB.exitGroup` invokes `SYS_exit_group (231)` preserving the exact exit code in `rdi`! -/
theorem conIxArenaExitCode_preserved (s : ConIxShellSpec) :
    (ConIxVerdict.accept.exitCode = 0 ∧
     ConIxVerdict.reject.exitCode = 1 ∧
     ConIxVerdict.decline.exitCode = 2) ∧
    (∀ v₁ v₂ : ConIxVerdict, v₁.exitCode = v₂.exitCode → v₁ = v₂) ∧
    (∀ a b c : ConIxVerdict,
      a.combine b = b.combine a ∧ (a.combine b).combine c = a.combine (b.combine c) ∧ a.combine a = a) ∧
    (verdictOfFlags 0 0 = .accept ∧
     (∀ r d, r ≠ 0 → verdictOfFlags r d = .reject) ∧
     (∀ d, d ≠ 0 → verdictOfFlags 0 d = .decline)) ∧
    (ixckBlockTermTargets ((conIxShell s).blocks[CIB.checkRejectFlag]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .reject, CIB.checkDeclineFlag] ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.checkDeclineFlag]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .decline, CIB.render] ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.fail72]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .reject, CIB.fail73] ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.fail73]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .decline, CIB.message .abi] ∧
     ((conIxShell s).blocks[CIB.output]'(by rw [conIxShell_blocks_size]; decide)).instructions[4]? =
      some (sMovI .rdi ConIxVerdict.accept.exitCode) ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.output]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.exitGroup]) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Shell.Valid (conIxShell s) image origin ex →
      fileBase + image.size < 2 ^ 64 →
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin (CIB.message .reject) →
        ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = blockAddr (conIxShell s) origin CIB.report ∧
          st'.core.readReg .r15 = UInt64.ofNat ConIxVerdict.reject.exitCode) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin (CIB.message .decline) →
        ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = blockAddr (conIxShell s) origin CIB.report ∧
          st'.core.readReg .r15 = UInt64.ofNat ConIxVerdict.decline.exitCode) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.exitGroup →
        let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
        ∃ st', ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.exitGroup bl 1 ∧
          st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
          st'.core.readReg .rdi = st.core.readReg .rdi)) := by
  have hbRej : (conIxShell s).blocks[CIB.message .reject]? = some (conIxMessageBlock s .reject) :=
    conIxShell_block_eq s (by decide) (conIxBlock_msg_eq s .reject)
  have hbDec : (conIxShell s).blocks[CIB.message .decline]? = some (conIxMessageBlock s .decline) :=
    conIxShell_block_eq s (by decide) (conIxBlock_msg_eq s .decline)
  refine ⟨⟨rfl, rfl, rfl⟩,
    fun _ _ h => ConIxVerdict.exitCode_injective h,
    fun a b c => ⟨ConIxVerdict.combine_comm a b, ConIxVerdict.combine_assoc a b c, ConIxVerdict.combine_idem a⟩,
    ⟨rfl, fun r d hr => by simp [verdictOfFlags, hr], fun d hd => by simp [verdictOfFlags, hd]⟩,
    ⟨by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; unfold conIxBlock
        simp only [CIB.output, show ¬ (183 < 57) by decide, show ¬ (183 < 99) by decide,
          show ¬ (183 < 106) by decide, show ¬ (183 < 127) by decide, show ¬ (183 < 131) by decide,
          show ¬ (183 < 145) by decide, show ¬ (183 < 165) by decide, show 183 < 200 by decide,
          ↓reduceIte]; rfl,
     by rw [conIxShell_getElem]; rfl⟩,
    fun hv hfit =>
      ⟨fun st hr => msg_byteEval_of_block (conIxShell s) s .reject hv hfit hbRej st hr,
       fun st hr => msg_byteEval_of_block (conIxShell s) s .decline hv hfit hbDec st hr,
       fun st hr => conIxShell_exitGroup_byteEval s hv hfit st hr⟩⟩


end IxCC.X86.Exe.Thread.ConIxNativeElf
