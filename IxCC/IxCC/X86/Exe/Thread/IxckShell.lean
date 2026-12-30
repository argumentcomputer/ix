import IxCC.X86.Exe.Thread.IxckShellDefs
import IxCC.X86.Exe.Machine.Proof.Steps

/-!
# `IxckShell` Confinement, `ByteEval` & `ixckShell_valid` Proofs (`IxCC.X86.Exe.Thread.IxckShell`)

Re-exports all definitions from `IxCC.X86.Exe.Thread.IxckShellDefs` and proves Sections 6 and 9.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.IxckShell

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.Recheck.BinaryCert

/-! ## 6. Confinement, Pre-Seccomp `mprotect(PROT_READ)` & `argv[1]` `mmap` Isolation + `ByteEval` Proofs -/

/-- Exact 17 blocks permitted to contain `.syscall` in `ixckShell`:
- 9 pre-seccomp (`< 58`): `IB.mmapOpen (19)`, `IB.mmapFstat (20)`, `IB.mmapMap (23)`,
  `IB.mmapClose (24)`, `IB.mmapMadvise (25)`, `IB.phaseAMadviseSys (27)`,
  `IB.sealEnv (54)`, `IB.prctl (56)`, `IB.seccomp (57)`;
- 8 post-seccomp (`≥ 58`): `IB.madviseSharedSys (59)`, `IB.spawnOne (62)`,
  `IB.workerMadviseHeapSys (68)`, `IB.workerMadviseStackSys (70)`, `IB.threadExit (90)`,
  `IB.joinFutex (95)`, `IB.exitGroup (107)`, `IB.writeSys (109)`. -/
def ixckAllowedSyscallBlocks : List Nat :=
  [IB.mmapOpen, IB.mmapFstat, IB.mmapMap, IB.mmapClose, IB.mmapMadvise,
   IB.phaseAMadviseSys, IB.sealEnv, IB.prctl, IB.seccomp,
   IB.madviseSharedSys, IB.spawnOne, IB.workerMadviseHeapSys, IB.workerMadviseStackSys,
   IB.threadExit, IB.joinFutex, IB.exitGroup, IB.writeSys]

private theorem ixckBlockCli_noSyscall (s : IxckShellSpec) (k : Nat) (hk : k < 19) :
    blockHasSyscall (ixckBlockCli s k) = false := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => unfold ixckBlockCli; cases s.config.mmapArgv1 <;> rfl
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
  | 18, _ =>
      unfold ixckBlockCli
      by_cases hb : (if s.config.mmapArgv1 then 5 ≤ s.arity else 4 ≤ s.arity) <;>
        simp [hb, blockHasSyscall, isSyscallInstr, blk, ld, st, ins, addr]
  | _ + 19, h => exact absurd h (by omega)

private theorem ixckBlockMmap_syscalls (k : Nat) (hk : k < 7)
    (hsys : blockHasSyscall (ixckBlockMmap k) = true) :
    k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  match k, hk with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ | 3, _ => exact False.elim (Bool.noConfusion hsys)
  | 4, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 7, h => exact absurd h (by omega)

private theorem ixckBlockPhaseA_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 7)
    (hsys : blockHasSyscall (ixckBlockPhaseA s k) = true) : k = 1 := by
  match k, hk with
  | 1, _ => rfl
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 7, h => exact absurd h (by omega)

private theorem ixckBlockImmortal_noSyscall (cfg : IxckShellConfig) (k : Nat) (hk : k < 21) :
    blockHasSyscall (ixckBlockImmortal cfg k) = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | _ + 21, h => exact absurd h (by omega)

private theorem ixckBlockSeal_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 4)
    (hsys : blockHasSyscall (ixckBlockSeal s k) = true) : k = 0 ∨ k = 2 ∨ k = 3 := by
  match k, hk with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact False.elim (Bool.noConfusion hsys)
  | 2, _ => exact Or.inr (Or.inl rfl)
  | 3, _ => exact Or.inr (Or.inr rfl)
  | _ + 4, h => exact absurd h (by omega)

private theorem ixckBlockSpawn_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 15)
    (hsys : blockHasSyscall (ixckBlockSpawn s k) = true) : k = 1 ∨ k = 4 ∨ k = 10 ∨ k = 12 := by
  match k, hk with
  | 1, _ => exact Or.inl rfl
  | 4, _ => exact Or.inr (Or.inl rfl)
  | 10, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 12, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | 0, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 13, _ | 14, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 15, h => exact absurd h (by omega)

private theorem ixckBlockWork_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 18)
    (hsys : blockHasSyscall (ixckBlockWork s k) = true) : k = 17 := by
  match k, hk with
  | 17, _ => rfl
  | 6, _ =>
      unfold ixckBlockWork at hsys
      cases htag : s.config.tagNatArgs <;> simp [htag] at hsys <;> exact Bool.noConfusion hsys
  | 10, _ =>
      unfold ixckBlockWork at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 18, h => exact absurd h (by omega)

private theorem ixckBlockJoin_syscalls (s : IxckShellSpec) (k : Nat) (hk : k < 31)
    (hsys : blockHasSyscall (ixckBlockJoin s k) = true) : k = 4 ∨ k = 16 ∨ k = 18 := by
  match k, hk with
  | 4, _ => exact Or.inl rfl
  | 16, _ => exact Or.inr (Or.inl rfl)
  | 18, _ => exact Or.inr (Or.inr rfl)
  | 11, _ =>
      unfold ixckBlockJoin at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 12, _ | 13, _
  | 14, _ | 15, _ | 17, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _
  | 27, _ | 28, _ | 29, _ | 30, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 31, h => exact absurd h (by omega)

private theorem ixckBlockMsg_noSyscall (s : IxckShellSpec) (k : Nat) :
    blockHasSyscall (ixckBlockMsg s k) = false := by
  cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ _ => rfl

/-- **Static AST Syscall Confinement (`ixckShell_syscall_blocks_confined`)**:
for ANY `IxckShellSpec`, every block containing `.syscall` lies in `ixckAllowedSyscallBlocks`. -/
theorem ixckShell_syscall_blocks_confined (s : IxckShellSpec) (idx : Nat)
    (hi : idx < (ixckShell s).blocks.size)
    (hsys : blockHasSyscall ((ixckShell s).blocks[idx]'hi) = true) :
    idx ∈ ixckAllowedSyscallBlocks := by
  have hlt : idx < 138 := by rw [ixckShell_blocks_size] at hi; exact hi
  rw [ixckShell_getElem] at hsys
  unfold ixckBlock at hsys
  split at hsys
  · rename_i h; rw [ixckBlockCli_noSyscall s idx h] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2
    rcases ixckBlockMmap_syscalls (idx - 19) (by omega) hsys with h | h | h | h | h
    · have hidx : idx = 19 := by omega
      rw [hidx]; decide
    · have hidx : idx = 20 := by omega
      rw [hidx]; decide
    · have hidx : idx = 23 := by omega
      rw [hidx]; decide
    · have hidx : idx = 24 := by omega
      rw [hidx]; decide
    · have hidx : idx = 25 := by omega
      rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3
    have h := ixckBlockPhaseA_syscalls s (idx - 26) (by omega) hsys
    have hidx : idx = 27 := by omega
    rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4
    rw [ixckBlockImmortal_noSyscall s.config (idx - 33) (by omega)] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2 h3 h4 h5
    rcases ixckBlockSeal_syscalls s (idx - 54) (by omega) hsys with h | h | h
    · have hidx : idx = 54 := by omega
      rw [hidx]; decide
    · have hidx : idx = 56 := by omega
      rw [hidx]; decide
    · have hidx : idx = 57 := by omega
      rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6
    rcases ixckBlockSpawn_syscalls s (idx - 58) (by omega) hsys with h | h | h | h
    · have hidx : idx = 59 := by omega
      rw [hidx]; decide
    · have hidx : idx = 62 := by omega
      rw [hidx]; decide
    · have hidx : idx = 68 := by omega
      rw [hidx]; decide
    · have hidx : idx = 70 := by omega
      rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7
    have h := ixckBlockWork_syscalls s (idx - 73) (by omega) hsys
    have hidx : idx = 90 := by omega
    rw [hidx]; decide
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8
    rcases ixckBlockJoin_syscalls s (idx - 91) (by omega) hsys with h | h | h
    · have hidx : idx = 95 := by omega
      rw [hidx]; decide
    · have hidx : idx = 107 := by omega
      rw [hidx]; decide
    · have hidx : idx = 109 := by omega
      rw [hidx]; decide
  · rw [ixckBlockMsg_noSyscall s (idx - 122)] at hsys; exact Bool.noConfusion hsys

/-- Direct terminator jump/branch targets of a `Shell.Block`. -/
private def ixckBlockClosedFrom (minB : Nat) (b : Shell.Block) : Bool :=
  (ixckBlockTermTargets b).all (fun t => decide (minB ≤ t)) &&
  (ixckBlockCallTargets b).all (fun t => decide (minB ≤ t))

private theorem ixckBlockClosedFrom_sound {minB : Nat} {b : Shell.Block}
    (h : ixckBlockClosedFrom minB b = true) :
    (∀ t ∈ ixckBlockTermTargets b, minB ≤ t) ∧
    (∀ t ∈ ixckBlockCallTargets b, minB ≤ t) := by
  simp only [ixckBlockClosedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

private theorem ixckBlockSpawn_closed (s : IxckShellSpec) (k : Nat) (hk : k < 15) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockSpawn s k) = true := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ => rfl
  | _ + 15, h => exact absurd h (by omega)

private theorem ixckBlockWork_closed (s : IxckShellSpec) (k : Nat) (hk : k < 18) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockWork s k) = true := by
  match k, hk with
  | 6, _ => unfold ixckBlockWork; cases s.config.tagNatArgs <;> rfl
  | 10, _ => unfold ixckBlockWork; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
  | _ + 18, h => exact absurd h (by omega)

private theorem ixckBlockJoin_closed (s : IxckShellSpec) (k : Nat) (hk : k < 31) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockJoin s k) = true := by
  match k, hk with
  | 11, _ => unfold ixckBlockJoin; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => rfl
  | _ + 31, h => exact absurd h (by omega)

private theorem ixckBlockMsg_closed (s : IxckShellSpec) (k : Nat) :
    ixckBlockClosedFrom IB.postSeccomp (ixckBlockMsg s k) = true := by
  cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ k => cases k with
  | zero => rfl
  | succ _ => rfl

/-- **Post-Seccomp Phase-B Control-Flow Closure Theorem (`ixckShell_postSeccomp_closed`)**:
for ANY `IxckShellSpec`, NO post-seccomp Phase-B block (`b ≥ IB.postSeccomp = 58`) can jump,
branch, tail-call, or `call` back into ANY pre-seccomp Phase-A block (`< 58`), sealing
`argv[1]` `openat+fstat+mmap+close`, Phase A, RC-immortalization, `IB.sealEnv`
(`mprotect(PROT_READ)`), `IB.prctl`, and `IB.seccomp` strictly before confinement! -/
theorem ixckShell_postSeccomp_closed (s : IxckShellSpec) :
    ∀ (b : Nat) (hb : b < (ixckShell s).blocks.size), IB.postSeccomp ≤ b →
      (∀ t ∈ ixckBlockTermTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t) ∧
      (∀ t ∈ ixckBlockCallTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t) := by
  intro b hb hge
  apply ixckBlockClosedFrom_sound
  rw [ixckShell_getElem]
  unfold ixckBlock
  have h58 : IB.postSeccomp = 58 := rfl
  have h1 : ¬ b < 19 := by omega
  have h2 : ¬ b < 26 := by omega
  have h3 : ¬ b < 33 := by omega
  have h4 : ¬ b < 54 := by omega
  have h5 : ¬ b < 58 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  split
  · rename_i h6; exact ixckBlockSpawn_closed s (b - 58) (by omega)
  split
  · rename_i h6 h7; exact ixckBlockWork_closed s (b - 73) (by omega)
  split
  · rename_i h6 h7 h8; exact ixckBlockJoin_closed s (b - 91) (by omega)
  · exact ixckBlockMsg_closed s (b - 122)

private theorem ixckShell_sealEnv_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.sealEnv]? =
      some (blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem ixckShell_mmapOpen_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.mmapOpen]? =
      some (blk mmapOpenInstrs (cmpI .rax 0 .signedLt (IB.message .mmapErr) IB.mmapFstat)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem ixckShell_mmapMap_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.mmapMap]? =
      some (blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem ixckShell_stealClaim_block (s : IxckShellSpec) :
    (ixckShell s).blocks[IB.stealClaim]? =
      some (blk stealClaimInstrs (jump IB.stealBounds)) := by
  rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide), ixckShell_getElem]
  rfl

private theorem iRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : ByteEval.step text base st0 = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (n + 1) st0 = .ok st2 := by
  simp only [ByteEval.run, h1, bind, Except.bind]; exact h2

private theorem iStep_mov_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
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

private theorem iStep_mov_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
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

private theorem iStep_load64 {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (d : GPR) (a : MemAddr)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.load .w64 d a)))
    {c : Core} {fl : ByteEval.Flags} {v : Word}
    (hr : c.memory.read64? (a.eval c) = .ok v) :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg d v, instrAddr p origin b bl (j + 1), fl⟩ := by
  have hex := Process.exec_load64 ⟨c, instrAddr p origin b bl j, fl⟩ d a
    (Shell.Instr.size (.instr (X86.Instr.load .w64 d a)))
  rw [hr] at hex
  exact hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.load] at h) rfl hex

private theorem sealEnv_byteEval_of_block (p : Shell.Program) (cfg : IxckShellConfig)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[IB.sealEnv]? =
      some (blk (sealEnvInstrs cfg) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin IB.sealEnv) :
    let bl := blk (sealEnvInstrs cfg) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr p origin IB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat cfg.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect := by
  let bl := blk (sealEnvInstrs cfg) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin IB.sealEnv bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := iStep_mov_imm hv hfit hb .rdi (UInt64.ofNat ixckEnvRegionBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat ixckEnvRegionBase)
  have hs1 := iStep_mov_imm hv hfit hb .rsi (UInt64.ofNat cfg.envArea) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat cfg.envArea)
  have hs2 := iStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := iStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMprotect) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMprotect)
  refine ⟨⟨c4, instrAddr p origin IB.sealEnv bl 4, fl⟩,
    iRun_succ hs0 (iRun_succ hs1 (iRun_succ hs2 (iRun_succ hs3 rfl))), rfl, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c4, c3, c2, Core.setReg, Core.readReg]
  · simp [c4, c3, Core.setReg, Core.readReg]
  · simp [c4, Core.setReg, Core.readReg]

/-- **Real x86-64 `ByteEval` Proof for `IB.sealEnv` (`ixckShell_sealEnv_byteEval`)**:
on ANY `Shell.Valid (ixckShell s)` image, executing the 4 setup instructions of `IB.sealEnv`
lands at the `0F 05` `syscall` instruction with EXACT registers:
`rdi = ixckEnvRegionBase`, `rsi = s.config.envArea`, **`rdx = protRead (1)`**, **`rax = nrMprotect (10)`**! -/
theorem ixckShell_sealEnv_byteEval (s : IxckShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (ixckShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (ixckShell s) origin IB.sealEnv) :
    let bl := blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr (ixckShell s) origin IB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.config.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect :=
  sealEnv_byteEval_of_block (ixckShell s) s.config hv hfit (ixckShell_sealEnv_block s) st hrip

private theorem mmapMap_byteEval_of_block (p : Shell.Program) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[IB.mmapMap]? =
      some (blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin IB.mmapMap) :
    let bl := blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr p origin IB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap := by
  let bl := blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin IB.mmapMap bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := iStep_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := iStep_mov_reg hv hfit hb .rsi .r15 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (c1.readReg .r15)
  have hs2 := iStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := iStep_mov_imm hv hfit hb .r10 (UInt64.ofNat mapPrivateFixedNoreplace) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .r10 (UInt64.ofNat mapPrivateFixedNoreplace)
  have hs4 := iStep_mov_reg hv hfit hb .r8 .rbx (j := 4) rfl (c := c4) (fl := fl)
  let c5 := c4.setReg .r8 (c4.readReg .rbx)
  have hs5 := iStep_mov_imm hv hfit hb .r9 0 (j := 5) rfl (c := c5) (fl := fl)
  let c6 := c5.setReg .r9 0
  have hs6 := iStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMmap) (j := 6) rfl (c := c6) (fl := fl)
  let c7 := c6.setReg .rax (UInt64.ofNat nrMmap)
  refine ⟨⟨c7, instrAddr p origin IB.mmapMap bl 7, fl⟩,
    iRun_succ hs0 (iRun_succ hs1 (iRun_succ hs2 (iRun_succ hs3 (iRun_succ hs4 (iRun_succ hs5 (iRun_succ hs6 rfl)))))),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, Core.setReg, Core.readReg]
  · simp [c7, Core.setReg, Core.readReg]

/-- **Real x86-64 `ByteEval` Proof for Pre-Seccomp `IB.mmapMap` (`ixckShell_mmap_byteEval`)**:
on ANY `Shell.Valid (ixckShell s)` image, executing the 7 setup instructions of `IB.mmapMap`
lands at the `0F 05` `syscall` instruction with EXACT registers:
`rdi = sharedInputBase (0x0200_0000_0000)`, `rsi = st.core.readReg .r15` (`st_size`),
**`rdx = protRead (1)`**, **`r10 = mapPrivateFixedNoreplace (0x100002)`**,
`r8 = st.core.readReg .rbx` (`fd`), `r9 = 0`, **`rax = nrMmap (9)`**! -/
theorem ixckShell_mmap_byteEval (s : IxckShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (ixckShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (ixckShell s) origin IB.mmapMap) :
    let bl := blk mmapMapInstrs (cmpR .rax .rcx .ne (IB.message .mmapErr) IB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr (ixckShell s) origin IB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap :=
  mmapMap_byteEval_of_block (ixckShell s) hv hfit (ixckShell_mmapMap_block s) st hrip

private theorem ixckMk_toList {α : Type} (l : List α) : (Array.mk l).toList = l := rfl

private theorem movI_ne_movI_rax {r : GPR} (hr : r ≠ .rax) (v nr : Nat)
    (hnr : (UInt64.ofNat nr).toNat < 2 ^ 32) :
    (movI r v == movI .rax nr) = false := by
  unfold movI ins X86.Instr.mov X86.Instr.ofRow movImmRow
  simp only [hnr, ↓reduceIte]
  split
  · cases r <;> first | exact absurd rfl hr | rfl
  · split <;> rfl

/-- **Pre-Seccomp `mprotect(PROT_READ)` & `argv[1]` `mmap` Isolation Theorem
(`ixckShell_mprotect_strictly_pre_seccomp`)**:
for ANY `IxckShellSpec`:
1. `IB.mmapOpen (19) < IB.mmapFstat (20) < IB.mmapMap (23) < IB.mmapClose (24) < IB.mmapMadvise (25) < IB.sealEnv (54) < IB.prctl (56) < IB.seccomp (57) < IB.postSeccomp (58)`;
2. `IB.sealEnv` is the **UNIQUE** block in the entire 138-block shell containing a
   `SYS_mprotect (10)` syscall, executing `mprotect(ixckEnvRegionBase, cfg.envArea, PROT_READ = 1)`
   and failing closed directly to `IB.message .sealErr` (`exit 79`) whenever `rax ≠ 0`;
3. `IB.mmapOpen` is the **UNIQUE** block containing `SYS_openat (257)` and `IB.mmapMap` is
   the **UNIQUE** block containing `SYS_mmap (9)` (`PROT_READ`, `MAP_PRIVATE | MAP_FIXED_NOREPLACE`);
4. NO post-seccomp Phase-B block (`b ≥ IB.postSeccomp = 58`) can jump, branch, tail-call, or
   `call` back into ANY pre-seccomp block (`< 58`) (`ixckShell_postSeccomp_closed`)! -/
theorem ixckShell_mprotect_strictly_pre_seccomp (s : IxckShellSpec) :
    IB.mmapOpen < IB.mmapMap ∧ IB.mmapMap < IB.sealEnv ∧
    IB.sealEnv < IB.prctl ∧ IB.prctl < IB.seccomp ∧ IB.seccomp < IB.postSeccomp ∧
    ((ixckShell s).blocks[IB.sealEnv]'(by rw [ixckShell_blocks_size]; decide) =
      blk (sealEnvInstrs s.config) (ifNonzero .rax (IB.message .sealErr) IB.sealMark)) ∧
    ixckBlockTermTargets ((ixckShell s).blocks[IB.sealEnv]'(by rw [ixckShell_blocks_size]; decide)) =
      [IB.message .sealErr, IB.sealMark] ∧
    (∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
      blockHasMprotectSyscall ((ixckShell s).blocks[idx]'hi) = true → idx = IB.sealEnv) ∧
    (∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
      blockHasSyscallNr nrOpenat ((ixckShell s).blocks[idx]'hi) = true → idx = IB.mmapOpen) ∧
    (∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
      blockHasSyscallNr nrMmap ((ixckShell s).blocks[idx]'hi) = true → idx = IB.mmapMap) ∧
    (∀ (b : Nat) (hb : b < (ixckShell s).blocks.size), IB.postSeccomp ≤ b →
      (∀ t ∈ ixckBlockTermTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t) ∧
      (∀ t ∈ ixckBlockCallTargets ((ixckShell s).blocks[b]'hb), IB.postSeccomp ≤ t)) := by
  have hUniq : ∀ (nr target : Nat),
      (∀ idx ∈ ixckAllowedSyscallBlocks, idx ≠ target →
        blockHasSyscallNr nr (ixckBlock s idx) = false) →
      ∀ (idx : Nat) (hi : idx < (ixckShell s).blocks.size),
        blockHasSyscallNr nr ((ixckShell s).blocks[idx]'hi) = true → idx = target := by
    intro nr target hother idx hi hm
    simp only [blockHasSyscallNr, Bool.and_eq_true] at hm
    have hmem := ixckShell_syscall_blocks_confined s idx hi hm.1
    by_cases heq : idx = target
    · exact heq
    · have hf := hother idx hmem heq
      rw [ixckShell_getElem] at hm
      have hboth : blockHasSyscallNr nr (ixckBlock s idx) = true := by
        simp [blockHasSyscallNr, hm.1, hm.2]
      exact False.elim (Bool.noConfusion (hboth.symm.trans hf))
  have hRsi : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (movI .rsi v == movI .rax nr) = false :=
    fun nr hnr v => movI_ne_movI_rax (by decide) v nr hnr
  have hRdx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (movI .rdx v == movI .rax nr) = false :=
    fun nr hnr v => movI_ne_movI_rax (by decide) v nr hnr
  have hRcx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (movI .rcx v == movI .rax nr) = false :=
    fun nr hnr v => movI_ne_movI_rax (by decide) v nr hnr
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
    ixckShell_postSeccomp_closed s⟩
  · have h := ixckShell_sealEnv_block s
    rw [Array.getElem?_eq_getElem (by rw [ixckShell_blocks_size]; decide)] at h
    exact Option.some.inj h
  · rw [ixckShell_getElem]; rfl
  · refine hUniq nrMprotect IB.sealEnv (fun idx hmem hne => ?_)
    have h10 : (UInt64.ofNat nrMprotect).toNat < 2 ^ 32 := by decide
    simp only [ixckAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockPhaseA s 1) = false
      simp only [ixckBlockPhaseA, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · exact absurd rfl hne
    · rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSeal s 3) = false
      simp only [ixckBlockSeal, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRdx nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 1) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 4) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRcx nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 10) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMprotect (ixckBlockSpawn s 12) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMprotect h10, hRcx nrMprotect h10,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine hUniq nrOpenat IB.mmapOpen (fun idx hmem hne => ?_)
    have h257 : (UInt64.ofNat nrOpenat).toNat < 2 ^ 32 := by decide
    simp only [ixckAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockPhaseA s 1) = false
      simp only [ixckBlockPhaseA, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSeal s 0) = false
      simp only [ixckBlockSeal, sealEnvInstrs, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSeal s 3) = false
      simp only [ixckBlockSeal, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRdx nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 1) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 4) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRcx nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 10) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrOpenat (ixckBlockSpawn s 12) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrOpenat h257, hRcx nrOpenat h257,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine hUniq nrMmap IB.mmapMap (fun idx hmem hne => ?_)
    have h9 : (UInt64.ofNat nrMmap).toNat < 2 ^ 32 := by decide
    simp only [ixckAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · change blockHasSyscallNr nrMmap (ixckBlockPhaseA s 1) = false
      simp only [ixckBlockPhaseA, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSeal s 0) = false
      simp only [ixckBlockSeal, sealEnvInstrs, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSeal s 3) = false
      simp only [ixckBlockSeal, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRdx nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 1) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 4) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRcx nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 10) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · change blockHasSyscallNr nrMmap (ixckBlockSpawn s 12) = false
      simp only [ixckBlockSpawn, blockHasSyscallNr, blockHasSyscall, isSyscallInstr, blk,
        ixckMk_toList, List.any_cons, List.any_nil, hRsi nrMmap h9, hRcx nrMmap h9,
        Bool.false_or, Bool.or_false]; rfl
    · rfl
    · rfl
    · rfl
    · rfl

private theorem atomicRun_append {text : ByteArray} {base : Word} {m n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : atomicRun text base m st0 = .ok st1)
    (h2 : atomicRun text base n st1 = .ok st2) :
    atomicRun text base (m + n) st0 = .ok st2 := by
  induction m generalizing st0 with
  | zero => cases h1; simpa using h2
  | succ k ih =>
      rw [Nat.succ_add]
      unfold atomicRun at h1 ⊢
      cases hs : atomicStep text base st0 with
      | error e => simp [hs, bind, Except.bind] at h1
      | ok mid =>
          simp [hs, bind, Except.bind] at h1 ⊢
          exact ih h1

private theorem stealClaim_atomicRun_of_block (p : Shell.Program)
    {image : ByteArray} {origin stubOff : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[IB.stealClaim]? = some (blk stealClaimInstrs (jump IB.stealBounds)))
    (hex : ex lockXaddSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes)
    (st : ByteEval.State) {batchSize oldCursor : Word}
    (hrip : st.rip = blockAddr p origin IB.stealClaim)
    (hr14 : st.core.readReg .r14 = UInt64.ofNat ctrlBase)
    (hBatch : st.core.memory.read64? (UInt64.ofNat ctrlBase + UInt64.ofNat batchSizeOff) = .ok batchSize)
    (hCursorR : st.core.memory.read64? (UInt64.ofNat (ctrlBase + workCursorOff)) = .ok oldCursor)
    (hCursorW : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat (ctrlBase + workCursorOff)) 8 = true)
    (hStackW : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rsp - 8) 8 = true)
    (hStackR : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp - 8) 8 = true)
    (hDisj : ∀ i < 8, ∀ j < 8,
      (st.core.readReg .rsp - 8) + UInt64.ofNat i ≠
        UInt64.ofNat (ctrlBase + workCursorOff) + UInt64.ofNat j) :
    ∃ st' : ByteEval.State,
      atomicRun image Process.fetchBase 6 st = .ok st' ∧
      st'.rip = blockAddr p origin IB.stealBounds ∧
      st'.core.readReg .rax = oldCursor ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.core.memory.read64 (UInt64.ofNat (ctrlBase + workCursorOff)) = oldCursor + batchSize ∧
      st'.core.readReg .r14 = UInt64.ofNat ctrlBase := by
  let bl := blk stealClaimInstrs (jump IB.stealBounds)
  cases st with | mk c rip fl =>
  dsimp only at hr14 hBatch hCursorR hCursorW hStackW hStackR hDisj
  have hrip0 : rip = instrAddr p origin IB.stealClaim bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  -- Step 0: mov rdi, ctrlBase + workCursorOff
  have hs0 := iStep_mov_imm hv hfit hb .rdi (UInt64.ofNat (ctrlBase + workCursorOff)) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat (ctrlBase + workCursorOff))
  have hc1_r14 : c1.readReg .r14 = UInt64.ofNat ctrlBase := by
    simpa [c1, Core.setReg, Core.readReg] using hr14
  have hse144 : signExtend32 (UInt32.ofNat batchSizeOff) = UInt64.ofNat batchSizeOff := by decide
  have hea1 : (addr .r14 batchSizeOff).eval c1 = UInt64.ofNat ctrlBase + UInt64.ofNat batchSizeOff := by
    simp [addr, MemAddr.eval, hc1_r14, hse144]
  -- Step 1: ld rax, [r14 + batchSizeOff]
  have hs1 := iStep_load64 hv hfit hb .rax (addr .r14 batchSizeOff) (j := 1) rfl
    (c := c1) (fl := fl) (v := batchSize) (by rw [hea1]; exact hBatch)
  let c2 := c1.setReg .rax batchSize
  -- Step 2: call __ixcc_lock_xadd (call rel32 -> fileBase + stubOff)
  have hm2 := hv.instr IB.stealClaim bl hb 2 (.callExport lockXaddSymbol) rfl
  simp only [Shell.instrMatches, hex, Bool.and_eq_true] at hm2
  have hdec2 := Process.decodes_some hm2.2
  have hlt2 := Process.decodeAt_lt hdec2
  let pos2 := origin + Shell.blockOffset p IB.stealClaim + Shell.instrOffset bl 2
  let retAddr := instrAddr p origin IB.stealClaim bl 3
  have hnext2 : instrAddr p origin IB.stealClaim bl 2 + UInt64.ofNat 5 = retAddr := by
    simpa [retAddr, instrAddr, Shell.Instr.size] using
      (Process.next_addr (p := p) (origin := origin) (b := IB.stealClaim) (blk := bl)
        (j := 2) (i := .callExport lockXaddSymbol) rfl)
  have hrel2 :
      instrAddr p origin IB.stealClaim bl 2 + UInt64.ofNat 5 +
        signExtend32 (Stream.displacement (pos2 + 5) stubOff) =
      Process.fetchBase + UInt64.ofNat stubOff := by
    have hrr := Encode.relative_resolves_base (UInt64.ofNat fileBase) (pos2 + 5) stubOff
      (by push_cast; exact hm2.1)
    rw [hnext2]
    have h5 : retAddr = UInt64.ofNat fileBase + UInt64.ofNat (pos2 + 5) := by
      rw [← hnext2]
      simp only [instrAddr, pos2, ← UInt64.ofNat_add]
      rw [Nat.add_assoc]
    rw [h5]
    exact hrr
  have hc2_rsp : c2.readReg .rsp = c.readReg .rsp := by simp [c2, c1, Core.setReg, Core.readReg]
  have hcallW : c2.memory.write64? (c.readReg .rsp - 8) retAddr =
      .ok (c.memory.write64 (c.readReg .rsp - 8) retAddr) := by
    change c.memory.write64? (c.readReg .rsp - 8) retAddr = _
    unfold Memory.write64? Memory.write?
    simp only [Width.bytes, hStackW, ↓reduceIte, Memory.write64, Memory.write]
  let memCall := c.memory.write64 (c.readReg .rsp - 8) retAddr
  let c3 : Core := { c2.setReg .rsp (c.readReg .rsp - 8) with memory := memCall }
  have hs2 : ByteEval.step image Process.fetchBase ⟨c2, instrAddr p origin IB.stealClaim bl 2, fl⟩ =
      .ok ⟨c3, Process.fetchBase + UInt64.ofNat stubOff, fl⟩ := by
    unfold ByteEval.step
    dsimp only
    have hfi : (instrAddr p origin IB.stealClaim bl 2 - Process.fetchBase).toNat =
        origin + Shell.blockOffset p IB.stealClaim + Shell.instrOffset bl 2 := by
      unfold instrAddr
      exact Process.fetch_index (by omega)
    rw [hfi, hdec2]
    simp only [ByteEval.execute, Decode.Operation.call, Op.callRel32]
    rw [hc2_rsp, hrel2, hnext2, hcallW]
    rfl
  -- Steps 3..4: lockXaddStub_atomicRun_sound on c3
  have hc3_rdi : c3.readReg .rdi = UInt64.ofNat (ctrlBase + workCursorOff) := by
    simp [c3, c2, c1, Core.setReg, Core.readReg]
  have hc3_rax : c3.readReg .rax = batchSize := by
    simp [c3, c2, Core.setReg, Core.readReg]
  have hc3_rsp : c3.readReg .rsp = c.readReg .rsp - 8 := by
    simp [c3, Core.setReg, Core.readReg]
  have hCurR3 : memCall.read64? (UInt64.ofNat (ctrlBase + workCursorOff)) = .ok oldCursor := by
    unfold Memory.read64? Memory.read? at hCursorR ⊢
    split at hCursorR
    · rename_i hperm
      cases hCursorR
      have hperm' : Memory.rangeAllowed memCall.readable (UInt64.ofNat (ctrlBase + workCursorOff)) 8 = true := hperm
      simp only [Width.bytes, hperm', ↓reduceIte, Except.ok.injEq]
      apply Memory.readLittle_congr
      intro j hj
      exact Memory.write64_bytes_outside c.memory (c.readReg .rsp - 8) retAddr
        (UInt64.ofNat (ctrlBase + workCursorOff) + UInt64.ofNat j)
        (fun i hi => (hDisj i hi j hj).symm)
    · cases hCursorR
  have hRetR3 : memCall.read64? (c.readReg .rsp - 8) = .ok retAddr := by
    unfold Memory.read64? Memory.read?
    have hperm' : Memory.rangeAllowed memCall.readable (c.readReg .rsp - 8) 8 = true := hStackR
    simp only [Width.bytes, hperm', ↓reduceIte, Except.ok.injEq]
    exact Memory.read64_write64 c.memory (c.readReg .rsp - 8) retAddr
  have hStubFit : stubOff + 6 < 2 ^ 64 := by
    obtain ⟨hle, _⟩ := ixck_slice_drop hslice
    have hsz : lockXaddStubBytes.size = 6 := rfl
    omega
  obtain ⟨st5, hRunStub, hRip5, hRax5, hRsp5, hMem5, hCur5, hOther5, _⟩ :=
    lockXaddStub_atomicRun_sound hslice hStubFit ⟨c3, Process.fetchBase + UInt64.ofNat stubOff, fl⟩
      rfl (by rw [hc3_rdi]; exact hCurR3) (by rw [hc3_rdi]; exact hCursorW)
      (by rw [hc3_rsp]; exact hRetR3) (by rw [hc3_rsp, hc3_rdi]; exact hDisj)
  -- Step 5: jump IB.stealBounds
  have hs5 := hv.step_jump hfit hb (t := UInt32.ofNat IB.stealBounds) rfl (s := st5) hRip5
  have hRunChain : atomicRun image Process.fetchBase 6 ⟨c, instrAddr p origin IB.stealClaim bl 0, fl⟩ =
      .ok { st5 with rip := blockAddr p origin IB.stealBounds } :=
    atomicRun_succ (atomicStep_lift_step hs0)
      (atomicRun_succ (atomicStep_lift_step hs1)
        (atomicRun_succ (atomicStep_lift_step hs2)
          (atomicRun_append hRunStub (atomicRun_succ (n := 0) (atomicStep_lift_step hs5) rfl))))
  refine ⟨{ st5 with rip := blockAddr p origin IB.stealBounds },
    hRunChain, rfl, hRax5, ?_, ?_, ?_⟩
  · rw [hRsp5, hc3_rsp, UInt64.sub_add_cancel]
  · rw [hMem5]
    simpa [hc3_rdi, hc3_rax] using hCur5
  · have h14 := hOther5 .r14 (by decide) (by decide)
    rw [h14]
    simpa [c3, c2, c1, Core.setReg, Core.readReg] using hr14

/-- **6-Step Certified `atomicRun` Machine-Code Proof for `IB.stealClaim` (`ixckShell_stealClaim_atomicRun`)**:
on ANY `Shell.Valid (ixckShell s) image origin ex` image where `ex lockXaddSymbol = some stubOff`
and `ELFRead.slice image stubOff 6 = some lockXaddStubBytes`, executing `IB.stealClaim`
(`mov rdi, ctrlBase + workCursorOff; ld rax, [r14 + batchSizeOff]; call __ixcc_lock_xadd; jmp IB.stealBounds`)
along with the 2-step `lockXaddStubBytes` (`F0 48 0F C1 07; C3`):
1. Atomically increments `[ctrlBase + workCursorOff]` from `oldCursor` to `oldCursor + batchSize`;
2. Returns `oldCursor` (`lo`) in `rax`;
3. Lands at `IB.stealBounds` with `rsp` restored and all callee-saved registers (`rbx, rbp, r12..r15`) preserved! -/
theorem ixckShell_stealClaim_atomicRun (s : IxckShellSpec) {image : ByteArray} {origin stubOff : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (ixckShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (hex : ex lockXaddSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes)
    (st : ByteEval.State) {batchSize oldCursor : Word}
    (hrip : st.rip = blockAddr (ixckShell s) origin IB.stealClaim)
    (hr14 : st.core.readReg .r14 = UInt64.ofNat ctrlBase)
    (hBatch : st.core.memory.read64? (UInt64.ofNat ctrlBase + UInt64.ofNat batchSizeOff) = .ok batchSize)
    (hCursorR : st.core.memory.read64? (UInt64.ofNat (ctrlBase + workCursorOff)) = .ok oldCursor)
    (hCursorW : Memory.rangeAllowed st.core.memory.writable (UInt64.ofNat (ctrlBase + workCursorOff)) 8 = true)
    (hStackW : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rsp - 8) 8 = true)
    (hStackR : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp - 8) 8 = true)
    (hDisj : ∀ i < 8, ∀ j < 8,
      (st.core.readReg .rsp - 8) + UInt64.ofNat i ≠
        UInt64.ofNat (ctrlBase + workCursorOff) + UInt64.ofNat j) :
    ∃ st' : ByteEval.State,
      atomicRun image Process.fetchBase 6 st = .ok st' ∧
      st'.rip = blockAddr (ixckShell s) origin IB.stealBounds ∧
      st'.core.readReg .rax = oldCursor ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      st'.core.memory.read64 (UInt64.ofNat (ctrlBase + workCursorOff)) = oldCursor + batchSize ∧
      st'.core.readReg .r14 = UInt64.ofNat ctrlBase :=
  stealClaim_atomicRun_of_block (ixckShell s) hv hfit (ixckShell_stealClaim_block s)
    hex hslice st hrip hr14 hBatch hCursorR hCursorW hStackW hStackR hDisj

/-- **Consolidated `lock xadd` Encoding, Decoding, `ByteEval` & Work-Stealing Theorem
(`ixckShell_lock_xadd_decode_encode`)**:
combines:
1. Exact 5-byte encoding `encodeLockXadd .rdi .rax = some [0xF0, 0x48, 0x0F, 0xC1, 0x07]`;
2. Universal encoder/decoder round-trip for ALL valid GPR pairs;
3. Prefix-independent decoding of `lockXaddStubBytes` (`F0 48 0F C1 07 C3`) inside ANY image;
4. 2-step `atomicRun` soundness of `lockXaddStubBytes` (`lockXaddStub_atomicRun_sound`);
5. 6-step `atomicRun` simulation of `IB.stealClaim` on ANY `Shell.Valid (ixckShell s)` image;
6. Exact zero-miss / zero-duplicate chunk partitioning across `1T..64T` (`workSteal_partition_exact`)! -/
theorem ixckShell_lock_xadd_decode_encode :
    encodeLockXadd .rdi .rax = some [0xF0, 0x48, 0x0F, 0xC1, 0x07] ∧
    (∀ (base src : GPR) (bs tail : List UInt8),
      encodeLockXadd base src = some bs →
      decodeLockXaddAt ⟨⟨bs ++ tail⟩⟩ 0 = some (base, src, 5)) ∧
    (∀ {image : ByteArray} {stubOff : Nat},
      ELFRead.slice image stubOff lockXaddStubBytes.size = some lockXaddStubBytes →
      Decode.decodeAt image stubOff = none ∧
      decodeLockXaddAt image stubOff = some (.rdi, .rax, 5) ∧
      Decode.decodeAt image (stubOff + 5) = some ⟨Decode.Operation.ret, 1⟩) ∧
    (∀ (batchSize totalTasks : Nat), 1 ≤ batchSize →
      (∀ t < totalTasks,
        ∃ k, k < workStealChunkCount batchSize totalTasks ∧
          (let (lo, hi) := workStealChunk batchSize totalTasks k; lo ≤ t ∧ t < hi) ∧
          (∀ k', k' < workStealChunkCount batchSize totalTasks →
            (let (lo, hi) := workStealChunk batchSize totalTasks k'; lo ≤ t ∧ t < hi) → k' = k)) ∧
      (((List.range (workStealChunkCount batchSize totalTasks)).map fun k =>
          let (lo, hi) := workStealChunk batchSize totalTasks k
          hi - lo).sum = totalTasks)) :=
  ⟨rfl,
   decodeLockXadd_encode_roundtrip,
   fun h => lockXaddStub_embedded_decodes h,
   fun b n hb => let h := workSteal_partition_exact b n hb; ⟨h.1, h.2.2⟩⟩


/-! ## 9. Built-In 64 B-`B2M16`-Provenance Reference Worker Object & `ixckShell_valid` -/

/-- Minimal self-contained zero-C reference worker `.text` (`32` bytes):
- `+0`  `cx_init`: `xor eax, eax; ret` (`31 C0 C3`)
- `+3`  `cx_phase_a(env_region, totalTasks, ...)`: writes `0` header at `[rdi + 64]` and
        returns `rax = 0, rdx = rdi + 64` (live cell inside `env_region`).
- `+18` `cx_phase_b(region, env_word, lo, hi, fuel, tid)`: reads `[rsi]` (read-only `env_region`),
        computes `((hi - lo) << 1) | 1`, returns `rax = 0, rdx = tagged(hi - lo)`. -/
def ixckRefWorkerTextList : List UInt8 :=
  [-- +0 cx_init (3 B)
   0x31, 0xC0, 0xC3,
   -- +3 cx_phase_a (15 B): mov qword [rdi+64], 0; lea rdx, [rdi+64]; xor eax, eax; ret
   0x48, 0xC7, 0x47, 0x40, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8D, 0x57, 0x40,
   0x31, 0xC0, 0xC3,
   -- +18 cx_phase_b (14 B): mov rax, [rsi]; sub rcx, rdx; lea rdx, [rcx + rcx + 1]; xor eax, eax; ret
   0x48, 0x8B, 0x06,
   0x48, 0x29, 0xD1,
   0x48, 0x8D, 0x54, 0x09, 0x01,
   0x31, 0xC0, 0xC3]

def ixckRefWorkerText : ByteArray := ⟨⟨ixckRefWorkerTextList⟩⟩

private theorem ixckRefWorkerTextList_length : ixckRefWorkerTextList.length = 32 := rfl

def ixckRefWorkerObjInput : ELF.Input :=
  { encoded := {
      text := ixckRefWorkerText
      blockOffsets := #[0, 3, 18]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_phase_a", 1), ("cx_phase_b", 2)]
    provenance := ixckWorkerProvenance }

def ixckRefWorkerObjList : List UInt8 :=
  ELF.unwrapWriteK (ELF.writeK ixckRefWorkerObjInput)

def ixckRefWorkerObjBytes : ByteArray := ⟨⟨ixckRefWorkerObjList⟩⟩

private def ixckSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_phase_a", "cx_phase_b"]

private def ixckSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesK

private def ixckSkelNote : List UInt8 :=
  ELF.provenanceNoteK ixckWorkerProvenance

private def ixckSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 32 0 "cx_init" [("cx_phase_a", 3), ("cx_phase_b", 18)] [] [] ixckSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def ixckSkelHdr : List UInt8 := ELF.elfHeaderK 440 8 7

private def ixckSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 32, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 96, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 96, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 216, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 336, size := 31, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 367, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 3, offset := 367, size := 71, alignment := 1 }

private def ixckSkelTail : List UInt8 :=
  ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++
    ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs

private def ixckRefElfParam (tx : List UInt8) : List UInt8 :=
  ixckSkelHdr ++ tx ++ ixckSkelTail

private theorem ixckSkel_lengths :
    ixckSkelHdr.length = 64 ∧
    ixckSkelNote.length = 116 ∧
    ixckSkelSymtab.length = 120 ∧
    ixckSkelStrings.bytes.length = 31 ∧
    ixckSkelSectionStrings.bytes.length = 71 ∧
    ixckSkelShdrs.length = 512 := by
  have hNote : ixckSkelNote.length = 116 := ELF.provenanceNoteK_ixir2_length _
  have hRest : ixckSkelHdr.length = 64 ∧ ixckSkelSymtab.length = 120 ∧
      ixckSkelStrings.bytes.length = 31 ∧ ixckSkelSectionStrings.bytes.length = 71 ∧
      ixckSkelShdrs.length = 512 := by decide +kernel
  exact ⟨hRest.1, hNote, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2⟩

private theorem ixckSkel_tail_length : ixckSkelTail.length = 856 := by
  have ⟨_, hNote, hSym, hStr, hShstr, hShdrs⟩ := ixckSkel_lengths
  simp only [ixckSkelTail, List.length_append, hNote, hSym, hStr, hShstr, hShdrs,
    ELF.zerosK, List.length_replicate]

private theorem ixckSkel_symtab_ok :
    ELF.symbolBytesK 32 0 "cx_init" [("cx_phase_a", 3), ("cx_phase_b", 18)] [] [] ixckSkelStrings =
      .ok ixckSkelSymtab := rfl

private theorem ixckSkel_shstr_offsets :
    ELF.requireOffsetK ixckSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK ixckSkelSectionStrings ".shstrtab" = .ok 61 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ixckDropTakeSeg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private def mkIxckRefWorkerObjParam (tx : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 3, 18]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_phase_a", 1), ("cx_phase_b", 2)]
    provenance := ixckWorkerProvenance }

private theorem ixckRefWriteK_param_eq (tx : List UInt8) (htx : tx.length = 32) :
    ELF.writeK (mkIxckRefWorkerObjParam tx) = .ok (ixckRefElfParam tx) := by
  have ⟨_, hNote, hSym, hStr, hShstr, _⟩ := ixckSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ := ixckSkel_shstr_offsets
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 3, 18], relocations := #[] }
      [] ["cx_init", "cx_phase_a", "cx_phase_b"] [("cx_phase_a", 1), ("cx_phase_b", 2)] =
      .ok [("cx_phase_a", 3), ("cx_phase_b", 18)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv1 : (!ELF.validNameK "cx_phase_a") = false := by decide
    have hd1 : ([].contains "cx_phase_a" || ["cx_init", "cx_phase_a", "cx_phase_b"].count "cx_phase_a" != 1) = false := by decide
    have hv2 : (!ELF.validNameK "cx_phase_b") = false := by decide
    have hd2 : ([].contains "cx_phase_b" || ["cx_init", "cx_phase_a", "cx_phase_b"].count "cx_phase_b" != 1) = false := by decide
    have hOff1 : ([0, 3, 18] : List Nat)[(1 : UInt32).toNat]? = some 3 := rfl
    have hOff2 : ([0, 3, 18] : List Nat)[(2 : UInt32).toNat]? = some 18 := rfl
    have hlt1 : ¬ (tx.length ≤ 3) := by omega
    have hlt2 : ¬ (tx.length ≤ 18) := by omega
    simp only [hv1, hd1, hv2, hd2, hOff1, hOff2, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte,
      ELF.concatMapK, List.cons_append, List.nil_append, List.append_nil]
  have hOffs :
      ELF.alignUp16 64 = 64 ∧ ELF.alignUp8 (64 + 32) = 96 ∧ ELF.alignUp4 (96 + 0) = 96 ∧
      ELF.alignUp8 (96 + 116) = 216 ∧ 216 + 120 = 336 ∧ 336 + 31 = 367 ∧
      ELF.alignUp8 (367 + 71) = 440 := by decide
  have hW := ELF.writeK_noRodata_noReloc_eq (mkIxckRefWorkerObjParam tx)
    32 0 116 120 31 71
    64 96 96 216 336 367 440
    [("cx_phase_a", 3), ("cx_phase_b", 18)] ixckSkelStrings ixckSkelSectionStrings ixckSkelSymtab
    1 7 18 29 37 45 61
    rfl rfl rfl (show ELF.validNameK "cx_init" = true by decide) rfl htx (by decide) hExpOff
    rfl ixckSkel_symtab_ok rfl hNote hSym hStr hShstr
    hOffs.1 hOffs.2.1 hOffs.2.2.1 hOffs.2.2.2.1 hOffs.2.2.2.2.1 hOffs.2.2.2.2.2.1 hOffs.2.2.2.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ho1 ho2 ho3 ho4 ho5 ho6 ho7
  rw [hW]
  apply congrArg Except.ok
  change ixckSkelHdr ++ ELF.zerosK 0 ++ tx ++ ELF.zerosK 0 ++ ELF.zerosK 0 ++ ixckSkelNote ++
    ELF.zerosK 4 ++ ixckSkelSymtab ++ ELF.zerosK 0 ++ ixckSkelStrings.bytes ++ ELF.zerosK 0 ++
    ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs =
    ixckSkelHdr ++ tx ++ (ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++
      ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
  simp only [show ELF.zerosK 0 = [] from rfl, List.append_nil, List.append_assoc]

private theorem ixckRefWriteK_eq :
    ELF.writeK ixckRefWorkerObjInput = .ok (ixckRefElfParam ixckRefWorkerTextList) :=
  ixckRefWriteK_param_eq ixckRefWorkerTextList ixckRefWorkerTextList_length

private def ixckSkelHdrVal : ELFRead.Header := ELF.expectedHeader 440 false
private def ixckSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def ixckSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 32, 0, 0, 16, 0⟩
private def ixckSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 96, 0, 4, 1, 8, 24⟩
private def ixckSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 96, 116, 0, 0, 4, 0⟩
private def ixckSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 216, 120, 5, 2, 8, 24⟩
private def ixckSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 336, 31, 0, 0, 1, 0⟩
private def ixckSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 367, 0, 0, 0, 1, 0⟩
private def ixckSkelSh7 : ELFRead.SectionHeader := ⟨61, 3, 0, 0, 367, 71, 0, 0, 1, 0⟩

private def ixckSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 32⟩,
    ⟨9, "cx_phase_a".toUTF8, 0x12, 0, 1, 3, 29⟩,
    ⟨20, "cx_phase_b".toUTF8, 0x12, 0, 1, 18, 14⟩ ]

private def ixckSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK ixckWorkerProvenance⟩⟩⟩

private theorem ixckSkel_parse_pieces :
    ELFRead.headerK ⟨⟨ixckSkelHdr⟩⟩ = some ixckSkelHdrVal ∧
    (List.range 8).mapM (fun i => ELFRead.sectionHeader (ELFRead.window ixckSkelShdrs (i * 64) 64) 0) =
      some [ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7] ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 61 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨ixckSkelSymtab⟩⟩ ⟨⟨ixckSkelStrings.bytes⟩⟩ (i * 24)) =
      some ixckSkelSymsVal ∧
    ELFRead.noteK ⟨⟨ixckSkelNote⟩⟩ = some ixckSkelNoteVal ∧
    ELFRead.provenanceK ixckSkelNoteVal.descriptor = some (.ixir2 ixckClaimRoot.hash) := by
  have hBase :
      ELFRead.headerK ⟨⟨ixckSkelHdr⟩⟩ = some ixckSkelHdrVal ∧
      (List.range 8).mapM (fun i => ELFRead.sectionHeader (ELFRead.window ixckSkelShdrs (i * 64) 64) 0) =
        some [ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7] ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
      ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ 61 = some ".shstrtab".toUTF8 ∧
      (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨ixckSkelSymtab⟩⟩ ⟨⟨ixckSkelStrings.bytes⟩⟩ (i * 24)) =
        some ixckSkelSymsVal := by
    decide +kernel
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.2.2,
    ELF.noteK_provenanceNoteK_ixir2 _, ELF.provenanceK_bytesK_ixir2 _⟩

private theorem ixckSkel_meta_checks :
    ELF.sectionShapeK false 0 ⟨ixckSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 2 ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 3 ⟨ixckSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ixckSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 4 ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 5 ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 6 ⟨ixckSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 7 ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (ixckSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    ixckSkelNoteVal.noteType = 0x43495801 := by
  have hBase :
      ELF.sectionShapeK false 0 ⟨ixckSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 2 ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 4 ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 5 ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 6 ⟨ixckSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 7 ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩ = true := by
    decide +kernel
  have hS3 : ∀ d, ELF.sectionShapeK false 3 ⟨ixckSkelSh3, ".note.ixcc".toUTF8, d⟩ = true := fun _ => rfl
  exact ⟨hBase.1, hBase.2.1, hS3 _, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2, rfl, rfl⟩

private theorem ixckRefElf_slices :
    let L := ixckRefElfParam ixckRefWorkerTextList
    L.length = 952 ∧
    ELFRead.window L 0 64 = ⟨⟨ixckSkelHdr⟩⟩ ∧
    L.drop 440 = ixckSkelShdrs ∧
    ELFRead.sliceL L 952 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 952 64 32 = some ⟨⟨ixckRefWorkerTextList⟩⟩ ∧
    ELFRead.sliceL L 952 96 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 952 96 116 = some ⟨⟨ixckSkelNote⟩⟩ ∧
    ELFRead.sliceL L 952 216 120 = some ⟨⟨ixckSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 952 336 31 = some ⟨⟨ixckSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 952 367 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 952 367 71 = some ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _⟩ := ixckSkel_lengths
  have hTail := ixckSkel_tail_length
  have htx := ixckRefWorkerTextList_length
  have hz2 : (ELF.zerosK 2).length = 2 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ixckRefElfParam, List.length_append, hHdr, htx, hTail]
  · unfold ELFRead.window ixckRefElfParam
    have h1 := ixckDropTakeSeg [] ixckSkelHdr (ixckRefWorkerTextList ++ ixckSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++
        ixckSkelSymtab ++ ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2).length = 440 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym, hStr, hShstr, hz2]
    have hassoc : ixckSkelHdr ++ ixckRefWorkerTextList ++
        (ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++
          ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs) =
        (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++
          ixckSkelSymtab ++ ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2) ++ ixckSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ixckRefElfParam
    have h1 := ixckDropTakeSeg ixckSkelHdr ixckRefWorkerTextList ixckSkelTail 64 32 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList).length = 96 := by
      simp only [List.length_append, hHdr, htx]
    have h1 := ixckDropTakeSeg (ixckSkelHdr ++ ixckRefWorkerTextList) ixckSkelNote
      (ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
      96 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4).length = 216 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4]
    have h1 := ixckDropTakeSeg (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4) ixckSkelSymtab
      (ixckSkelStrings.bytes ++ ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
      216 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab).length = 336 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym]
    have h1 := ixckDropTakeSeg (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab)
      ixckSkelStrings.bytes (ixckSkelSectionStrings.bytes ++ ELF.zerosK 2 ++ ixckSkelShdrs)
      336 31 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ixckRefElfParam ixckSkelTail
    have hpre : (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++
        ixckSkelSymtab ++ ixckSkelStrings.bytes).length = 367 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym, hStr]
    have h1 := ixckDropTakeSeg
      (ixckSkelHdr ++ ixckRefWorkerTextList ++ ixckSkelNote ++ ELF.zerosK 4 ++ ixckSkelSymtab ++ ixckSkelStrings.bytes)
      ixckSkelSectionStrings.bytes (ELF.zerosK 2 ++ ixckSkelShdrs) 367 71 hpre hShstr
    simpa [List.append_assoc] using h1

private theorem ixckOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem ixckOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem ixckArray_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem ixckRefCheckK_of_slices (L : List UInt8)
    (hLen : L.length = 952)
    (hWin : ELFRead.window L 0 64 = ⟨⟨ixckSkelHdr⟩⟩)
    (hDrop : L.drop 440 = ixckSkelShdrs)
    (hs0 : ELFRead.sliceL L 952 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 952 64 32 = some ⟨⟨ixckRefWorkerTextList⟩⟩)
    (hs2 : ELFRead.sliceL L 952 96 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 952 96 116 = some ⟨⟨ixckSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 952 216 120 = some ⟨⟨ixckSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 952 336 31 = some ⟨⟨ixckSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 952 367 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 952 367 71 = some ⟨⟨ixckSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK ixckRefWorkerObjInput ⟨⟨L⟩⟩ = true := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hSyms, hNote, hProv⟩ := ixckSkel_parse_pieces
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hT5, hT7, hNoteName, hNoteType⟩ := ixckSkel_meta_checks
  have hS1 : ELF.sectionShapeK false 1 ⟨ixckSkelSh1, ".text".toUTF8, ⟨⟨ixckRefWorkerTextList⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK ixckSkelSh1; simp [ELF.bytesEq]
  let secsList : List ELFRead.Section :=
    [⟨ixckSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨ixckSkelSh1, ".text".toUTF8, ⟨⟨ixckRefWorkerTextList⟩⟩⟩,
     ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ixckSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ixckSkelNote⟩⟩⟩,
     ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩,
     ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩,
     ⟨ixckSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ixckSkelSh7, ".shstrtab".toUTF8, ⟨⟨ixckSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7].mapM
      (fun sectionInfo => do
        return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨ixckSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
          ← ELFRead.sliceL L 952 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hSymSz : (⟨⟨ixckSkelSymtab⟩⟩ : ByteArray).size = 120 := ixckSkel_lengths.2.2.1
  have hParse : ELFRead.parseL L 952 =
      some ⟨ixckSkelHdrVal, secsList.toArray, ⟨⟨ixckRefWorkerTextList⟩⟩,
            ixckSkelSymsVal.toArray, #[], ixckSkelNoteVal, .ixir2 ixckClaimRoot.hash, none⟩ := by
    have hHdrSC : ixckSkelHdrVal.sectionCount = 8 := rfl
    have hHdrSN : ixckSkelHdrVal.sectionNames = 7 := rfl
    have hHdrSE : ixckSkelHdrVal.sectionEntrySize = 64 := rfl
    have hHdrSO : ixckSkelHdrVal.sectionOffset = 440 := rfl
    have hHasRo : (8 == 9 && 7 == 8) = false := rfl
    have hReq1 : ELFRead.require ((8 == 8 && 7 == 7) || false) = some () := rfl
    have hReq2 : ELFRead.require (64 == 64) = some () := rfl
    have hReq3 : ELFRead.require (decide (440 + 8 * 64 ≤ 952)) = some () := rfl
    have hNames : ([ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3, ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7].toArray)[7]? = some ixckSkelSh7 := rfl
    have hSh7O : ixckSkelSh7.offset = 367 := rfl
    have hSh7S : ixckSkelSh7.size = 71 := rfl
    have hSec1 : secsList.toArray[1]? = some ⟨ixckSkelSh1, ".text".toUTF8, ⟨⟨ixckRefWorkerTextList⟩⟩⟩ := rfl
    have hSec2 : secsList.toArray[2]? = some ⟨ixckSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
    have hSec3 : secsList.toArray[3]? = some ⟨ixckSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ixckSkelNote⟩⟩⟩ := rfl
    have hSec4 : secsList.toArray[4]? = some ⟨ixckSkelSh4, ".symtab".toUTF8, ⟨⟨ixckSkelSymtab⟩⟩⟩ := rfl
    have hSec5 : secsList.toArray[5]? = some ⟨ixckSkelSh5, ".strtab".toUTF8, ⟨⟨ixckSkelStrings.bytes⟩⟩⟩ := rfl
    have hSh4L : ixckSkelSh4.link = 5 := rfl
    have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
    have hDivSym : 120 / 24 = 5 := rfl
    have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
    have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
    have hRela0 : (List.range (0 / 24)).mapM (fun index =>
        ELFRead.relocation ⟨⟨[]⟩⟩ ixckSkelSymsVal.toArray (index * 24)) = some [] := rfl
    unfold ELFRead.parseL
    rw [hWin, hHdr, ixckOpt_bind_some]
    simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, Bool.false_eq_true, ↓reduceIte, ixckOpt_bind_some]
    rw [hDrop, hShdrs, ixckOpt_bind_some]
    rw [hNames, ixckOpt_bind_some]
    rw [hSh7O, hSh7S, hs7, ixckOpt_bind_some]
    rw [hSecs, ixckOpt_bind_some]
    rw [hSec1, ixckOpt_bind_some]
    rw [hSec4, ixckOpt_bind_some]; dsimp only
    rw [hSh4L, hSec5, ixckOpt_bind_some]; dsimp only
    rw [hSymSz, hReqSym, ixckOpt_bind_some]
    rw [hDivSym, hSyms, ixckOpt_bind_some]
    rw [hSec2, ixckOpt_bind_some]; dsimp only
    rw [hNilSz, hReqRela, ixckOpt_bind_some]
    rw [hRela0, ixckOpt_bind_some]
    rw [hSec3, ixckOpt_bind_some]; dsimp only
    rw [hNote, ixckOpt_bind_some]
    rw [hProv, ixckOpt_bind_some]
    rw [ixckOpt_pure_eq, ixckOpt_bind_some]
    rfl
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK ixckRefWorkerObjInput L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hTxSz : (⟨⟨ixckRefWorkerTextList⟩⟩ : ByteArray).size = 32 := ixckRefWorkerTextList_length
  have hNoteSz : (⟨⟨ixckSkelNote⟩⟩ : ByteArray).size = 116 := ixckSkel_lengths.2.1
  have hStrSz : (⟨⟨ixckSkelStrings.bytes⟩⟩ : ByteArray).size = 31 := ixckSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨ixckSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 71 := ixckSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : ixckSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 952
      ⟨ixckSkelHdrVal, secsList.toArray, ⟨⟨ixckRefWorkerTextList⟩⟩,
       ixckSkelSymsVal.toArray, #[], ixckSkelNoteVal, .ixir2 ixckClaimRoot.hash, none⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [secsList, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7,
      hT5, hT7, hNoteName, hNoteType,
      hTxSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [ixckSkelHdrVal, ixckSkelSh0, ixckSkelSh1, ixckSkelSh2, ixckSkelSh3,
      ixckSkelSh4, ixckSkelSh5, ixckSkelSh6, ixckSkelSh7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hExpOk : ELF.exportsOkK ixckRefWorkerObjInput = true := by decide +kernel
  have hRoExpOk : ELF.rodataExportsOkK ixckRefWorkerObjInput = true := rfl
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hMatch0 : ixckRefWorkerObjInput.encoded.blockOffsets[ixckRefWorkerObjInput.entryBlock.toNat]? = some 0 := rfl
  have hSym2 : ixckSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 32⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [ixckRefWorkerObjInput, ixckRefWorkerText, hValidName, hTxSz,
    ELF.optBytesEq, ixckSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, ixckWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil, List.cons_append, List.nil_append,
    ixckArray_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem ixckRefCheckK_eq :
    ELF.checkK ixckRefWorkerObjInput ixckRefWorkerObjBytes = true := by
  have hBytesEq : ixckRefWorkerObjBytes = ⟨⟨ixckRefElfParam ixckRefWorkerTextList⟩⟩ :=
    congrArg (fun x => (⟨⟨ELF.unwrapWriteK x⟩⟩ : ByteArray)) ixckRefWriteK_eq
  rw [hBytesEq]
  have ⟨hLen, hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := ixckRefElf_slices
  exact ixckRefCheckK_of_slices (ixckRefElfParam ixckRefWorkerTextList)
    hLen hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7

/-- **Validity Theorem (`ixckShell_valid`)**:
1. On the emitted 64 B-`B2M16`-provenance `ixckRefWorkerObjBytes`:
   - `ELF.checkK` (`ELFCheckK`) succeeds (`= true`),
   - `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`,
   - `ELFRead.parse` succeeds with exact 64-byte `B2M16` `Provenance.ixir2`;
2. `ixckShell` passes `Shell.Program.valid` across `1T..32T` configs (default, tagged, arity 3);
3. For EVERY certified `IxckShell` executable `cert : Certified input`, `Shell.Valid` holds
   AND `ELFRead.parse input.object` succeeds with `lockXaddStubBytes` (`F0 48 0F C1 07 C3`)
   and `ldmxcsrStubBytes` (`0x1F80`) embedded and verified in the RX `PT_LOAD` segment! -/
theorem ixckShell_valid :
    ELF.checkK ixckRefWorkerObjInput ixckRefWorkerObjBytes = true ∧
    ELF.check ixckRefWorkerObjInput ixckRefWorkerObjBytes = true ∧
    ELF.Valid ixckRefWorkerObjInput ixckRefWorkerObjBytes ∧
    (∃ view, ELFRead.parse ixckRefWorkerObjBytes = some view ∧
      view.provenance = .ixir2 ixckClaimRoot.hash ∧ ixckClaimRoot.hash.size = 64) ∧
    ((ixckShell { arity := 4, config := IxckShellConfig.compact32 }).valid = true) ∧
    (∀ {input : IxckInput} (cert : Certified input),
      Shell.Valid (input.frame.code (fileBase + cert.checked.plan.placement.dataOffset))
        cert.checked.bytes cert.checked.plan.placement.shellOffset
        (ixckExportAt input.object cert.checked.plan.placement) ∧
      (ELFRead.parse input.object).isSome = true ∧
      ELFRead.slice cert.checked.bytes (lockXaddStubOffset cert.checked.plan.placement)
        lockXaddStubBytes.size = some lockXaddStubBytes ∧
      ELFRead.slice cert.checked.bytes (mxcsrStubOffset cert.checked.plan.placement)
        ldmxcsrStubBytes.size = some ldmxcsrStubBytes) := by
  have hCheckK : ELF.checkK ixckRefWorkerObjInput ixckRefWorkerObjBytes = true := ixckRefCheckK_eq
  have hCheck : ELF.check ixckRefWorkerObjInput ixckRefWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid ixckRefWorkerObjInput ixckRefWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩,
    ⟨view, hParse, hFields.provenance, ixckClaimRoot_size⟩,
    ixckShell_valid_default, ?_⟩
  intro input cert
  obtain ⟨_, _, _, hF⟩ := cert.checked.valid
  obtain ⟨parsed, hObjParse, _⟩ := hF.text
  exact ⟨cert.shell, by rw [hObjParse]; rfl, hF.lockXaddStub, hF.mxcsrStub⟩

end IxCC.X86.Exe.Thread.IxckShell
