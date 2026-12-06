import IxCC.X86.Exe.CallSpec
import IxCC.X86.Exe.Process.Loaded

/-!
# Linux x86-64 Process Startup (`argv` / `envp` / `auxv` & `SIGPIPE` Guard) (`IxCC.X86.Exe.Startup`)

Formalizes the Linux x86-64 initial process stack (System V x86-64 psABI §3.4.1, Figure 3.9;
Linux `fs/binfmt_elf.c: create_elf_tables`) and startup `SIGPIPE` ignore payload per
Rust Parity Plan §5.2:

1. **ELF Auxiliary Vector constants (`<linux/auxvec.h>`)**: `AT_NULL`, `AT_PHDR`, `AT_PHENT`,
   `AT_PHNUM`, `AT_PAGESZ`, `AT_ENTRY`, `AT_UID`/`AT_EUID`/`AT_GID`/`AT_EGID`, `AT_SECURE`,
   `AT_RANDOM`, `AT_EXECFN`, `AT_SYSINFO_EHDR`.
2. **Startup `SIGPIPE` ignore record (`sigIgnActionBytes`)**: 32-byte x86-64
   `struct kernel_sigaction` with `sa_handler = SIG_IGN (1)`, `sa_flags = 0`, `sa_restorer = 0`,
   `sa_mask = 0`, proved to satisfy `sigIgnActionBytes.take 8 = CallSpec.sigIgnBytes` (matching
   `CallSpec.Precond` for `rt_sigaction(2)`).
3. **Initial stack specification (`InitialStack`) & proved walkers**:
   - `envpPtr`: computes `envp = sp + (argc + 2) * 8` (`envpPtr_eq`);
   - `walkEnvp`: scans `envp[0..envc]` until NULL and returns `auxv` (`walkEnvp_finds_auxv`);
   - `lookupAuxv`: scans `(a_type, a_val)` pairs until `AT_NULL` (`lookupAuxv_spec`).
4. **Typed x86-64 `Shell.Block` startup helpers (`emitWalkEnvp`, `emitLookupAuxv`)**, proved
   valid by `Shell.Program.valid` (`startupProbe_valid`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Startup

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.Process

/-! ## Linux ELF Auxiliary Vector tags (`<linux/auxvec.h>`, `<asm/auxvec.h>`) -/

def atNull : Word := 0
def atPhdr : Word := 3
def atPhent : Word := 4
def atPhnum : Word := 5
def atPagesz : Word := 6
def atEntry : Word := 9
def atUid : Word := 11
def atEuid : Word := 12
def atGid : Word := 13
def atEgid : Word := 14
def atSecure : Word := 23
def atRandom : Word := 25
def atExecfn : Word := 31
def atSysinfoEhdr : Word := 33

/-! ## Startup `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` payload -/

/-- 32-byte Linux x86-64 `struct kernel_sigaction` ignoring a signal:
`sa_handler = SIG_IGN (1)`, `sa_flags = 0`, `sa_restorer = 0`, `sa_mask = 0`. -/
def sigIgnActionBytes : List UInt8 :=
  le64 1 ++ List.replicate 24 (0 : UInt8)

theorem sigIgnActionBytes_length : sigIgnActionBytes.length = 32 := by
  decide

theorem sigIgnActionBytes_prefix : sigIgnActionBytes.take 8 = CallSpec.sigIgnBytes := by
  decide

/-! ## Formal Initial Stack (`argc` / `argv` / `envp` / `auxv`) and Proved Walkers -/

/-- One `(a_type, a_val)` entry of the Linux ELF auxiliary vector (`Elf64_auxv_t`). -/
structure AuxvEntry where
  aType : Word
  aVal : Word
  deriving BEq, DecidableEq, Repr, Inhabited

/-- System V x86-64 psABI §3.4.1 initial process stack layout at `sp`:
- `sp + 0`: `argc`
- `sp + 8 .. sp + 8 * argc`: `argv[0 .. argc - 1]`
- `sp + 8 * (argc + 1)`: `NULL` (end of `argv`)
- `sp + 8 * (argc + 2) .. sp + 8 * (argc + 1 + envc)`: non-null `envp` pointers
- `sp + 8 * (argc + 2 + envc)`: `NULL` (end of `envp`)
- `sp + 8 * (argc + 3 + envc) + 16 * i`: `auxv[i]` (`a_type ≠ 0`, `a_val`), terminated by `AT_NULL (0)`. -/
structure InitialStack (m : Memory) (sp : Word) where
  argc : Nat
  envc : Nat
  auxv : List AuxvEntry
  hBounds : argc + envc + 2 * auxv.length + 5 < 2 ^ 60
  hArgc : m.read64 sp = UInt64.ofNat argc
  hArgvNull : m.read64 (sp + UInt64.ofNat (8 * (argc + 1))) = 0
  hEnvNonNull : ∀ i < envc, m.read64 (sp + UInt64.ofNat (8 * (argc + 2 + i))) ≠ 0
  hEnvNull : m.read64 (sp + UInt64.ofNat (8 * (argc + 2 + envc))) = 0
  hAuxvNonNull : ∀ i (hi : i < auxv.length),
    let off := 8 * (argc + 3 + envc) + 16 * i
    (auxv[i]'hi).aType ≠ 0 ∧
    m.read64 (sp + UInt64.ofNat off) = (auxv[i]'hi).aType ∧
    m.read64 (sp + UInt64.ofNat (off + 8)) = (auxv[i]'hi).aVal
  hAuxvNull :
    m.read64 (sp + UInt64.ofNat (8 * (argc + 3 + envc) + 16 * auxv.length)) = 0

/-- Pointer to `argv[0]` (`sp + 8`). -/
def argvPtr (sp : Word) : Word :=
  sp + 8

/-- Pointer to `envp[0]` (`sp + (argc + 2) * 8`), matching the x86-64 startup sequence
`lea envp, [rsp + argc*8 + 16]`. -/
def envpPtr (sp argc : Word) : Word :=
  sp + (argc + 2) * 8

/-- Base address of `envp[0]` for a well-formed `InitialStack`. -/
def InitialStack.envpBase {m : Memory} {sp : Word} (st : InitialStack m sp) : Word :=
  sp + UInt64.ofNat (8 * (st.argc + 2))

/-- Base address of `auxv[0]` for a well-formed `InitialStack`. -/
def InitialStack.auxvBase {m : Memory} {sp : Word} (st : InitialStack m sp) : Word :=
  sp + UInt64.ofNat (8 * (st.argc + 3 + st.envc))

/-- `InitialStack` agrees with `Process.ArgBlock` on `argc` and the terminating `argv[argc] = NULL`. -/
theorem InitialStack.matches_argBlock {m : Memory} {sp : Word} {args : List (List Nat)}
    {apart : Word → Prop} (st : InitialStack m sp) (hab : ArgBlock m sp args apart) :
    ∃ argc, m.read64 sp = UInt64.ofNat argc ∧
      m.read64 (sp + UInt64.ofNat (8 * (argc + 1))) = 0 ∧
      UInt64.ofNat st.argc = UInt64.ofNat argc := by
  obtain ⟨argc, _, hArgc, _, hNull, _, _, _⟩ := hab
  exact ⟨argc, hArgc, hNull, st.hArgc.symm.trans hArgc⟩

/-- `envpPtr sp (m.read64 sp)` computes the exact `envp[0]` address `sp + 8 * (argc + 2)`. -/
theorem envpPtr_eq {m : Memory} {sp : Word} (st : InitialStack m sp) :
    envpPtr sp (m.read64 sp) = st.envpBase := by
  unfold envpPtr InitialStack.envpBase
  rw [st.hArgc]
  congr 1
  change (UInt64.ofNat st.argc + UInt64.ofNat 2) * UInt64.ofNat 8 = UInt64.ofNat (8 * (st.argc + 2))
  rw [← UInt64.ofNat_add, ← UInt64.ofNat_mul, Nat.mul_comm]

/-- Walk `envp` from `p` (at 8-byte stride) until `m.read64 p = 0`, returning `(envc, p + 8)`
where `p + 8` is `auxv[0]`. Bounded by explicit `fuel` (zero `partial`). -/
def walkEnvp (m : Memory) (p : Word) (count : Nat := 0) : Nat → Option (Nat × Word)
  | 0 => none
  | fuel + 1 =>
      if m.read64 p == 0 then
        some (count, p + 8)
      else
        walkEnvp m (p + 8) (count + 1) fuel

private theorem word_add_ofNat_8 (a : Word) (n : Nat) :
    a + UInt64.ofNat n + 8 = a + UInt64.ofNat (n + 8) := by
  rw [UInt64.add_assoc]
  exact congrArg (a + ·) (UInt64.ofNat_add n 8).symm

private theorem walkEnvp_loop {m : Memory} {sp : Word} (st : InitialStack m sp) :
    ∀ (rem : Nat) (idx count fuel : Nat),
      idx + rem = st.envc →
      rem < fuel →
      walkEnvp m (sp + UInt64.ofNat (8 * (st.argc + 2 + idx))) count fuel =
        some (count + rem, st.auxvBase)
  | 0, idx, count, fuel, hsum, hlt => by
      cases fuel with
      | zero => omega
      | succ f =>
          have hidx : idx = st.envc := by omega
          subst hidx
          simp only [walkEnvp, st.hEnvNull, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
          congr 2
          rw [word_add_ofNat_8]
          have h8 : 8 * (st.argc + 2 + st.envc) + 8 = 8 * (st.argc + 3 + st.envc) := by omega
          rw [h8]
          rfl
  | rem + 1, idx, count, fuel, hsum, hlt => by
      cases fuel with
      | zero => omega
      | succ f =>
          have hltEnv : idx < st.envc := by omega
          have hne : m.read64 (sp + UInt64.ofNat (8 * (st.argc + 2 + idx))) ≠ 0 :=
            st.hEnvNonNull idx hltEnv
          have hbeq : (m.read64 (sp + UInt64.ofNat (8 * (st.argc + 2 + idx))) == 0) = false :=
            beq_false_of_ne hne
          simp only [walkEnvp, hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [word_add_ofNat_8]
          have h8 : 8 * (st.argc + 2 + idx) + 8 = 8 * (st.argc + 2 + (idx + 1)) := by omega
          rw [h8]
          have ih := walkEnvp_loop st rem (idx + 1) (count + 1) f (by omega) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- **Exact `envp` → `auxv` walking theorem**: starting at `envpPtr sp (m.read64 sp)` with
any `fuel > st.envc`, `walkEnvp` returns `(st.envc, st.auxvBase)` (the exact `envp` count
and `auxv[0]` pointer). -/
theorem walkEnvp_finds_auxv {m : Memory} {sp : Word} (st : InitialStack m sp)
    {fuel : Nat} (hfuel : st.envc < fuel) :
    walkEnvp m (envpPtr sp (m.read64 sp)) 0 fuel = some (st.envc, st.auxvBase) := by
  rw [envpPtr_eq st]
  have h := walkEnvp_loop st st.envc 0 0 fuel (Nat.zero_add _) hfuel
  simpa [InitialStack.envpBase] using h

/-- Walk `auxv` from `p` (at 16-byte `(a_type, a_val)` stride) until `AT_NULL (0)`, returning
`some a_val` for the first entry with `a_type = key`, or `none` if absent. -/
def lookupAuxv (m : Memory) (p key : Word) : Nat → Option Word
  | 0 => none
  | fuel + 1 =>
      let tag := m.read64 p
      if tag == 0 then
        none
      else if tag == key then
        some (m.read64 (p + 8))
      else
        lookupAuxv m (p + 16) key fuel

private theorem word_add_ofNat_16 (a : Word) (n : Nat) :
    a + UInt64.ofNat n + 16 = a + UInt64.ofNat (n + 16) := by
  rw [UInt64.add_assoc]
  exact congrArg (a + ·) (UInt64.ofNat_add n 16).symm

private theorem lookupAuxv_loop {m : Memory} {sp : Word} (st : InitialStack m sp)
    (key : Word) :
    ∀ (idx fuel : Nat),
      idx ≤ st.auxv.length →
      st.auxv.length - idx < fuel →
      lookupAuxv m (sp + UInt64.ofNat (8 * (st.argc + 3 + st.envc) + 16 * idx)) key fuel =
        ((st.auxv.drop idx).find? (fun e => e.aType == key)).map (·.aVal) := by
  intro idx fuel hle hlt
  induction fuel generalizing idx with
  | zero => omega
  | succ f ih =>
      by_cases heq : idx = st.auxv.length
      · subst heq
        simp only [lookupAuxv, st.hAuxvNull, beq_self_eq_true, ↓reduceIte,
          List.drop_length, List.find?_nil, Option.map_none]
      · have hi : idx < st.auxv.length := Nat.lt_of_le_of_ne hle heq
        obtain ⟨hne, htag, hval⟩ := st.hAuxvNonNull idx hi
        have hdrop : st.auxv.drop idx = st.auxv[idx]'hi :: st.auxv.drop (idx + 1) :=
          List.drop_eq_getElem_cons hi
        rw [hdrop]
        have hbeq0 : ((st.auxv[idx]'hi).aType == 0) = false := beq_false_of_ne hne
        simp only [lookupAuxv, htag, hbeq0, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
        cases hmatch : ((st.auxv[idx]'hi).aType == key) with
        | true =>
            simp only [↓reduceIte, Option.map_some]
            rw [word_add_ofNat_8]
            exact congrArg some hval
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [word_add_ofNat_16]
            have h16 : 8 * (st.argc + 3 + st.envc) + 16 * idx + 16 =
                8 * (st.argc + 3 + st.envc) + 16 * (idx + 1) := by omega
            rw [h16]
            exact ih (idx + 1) (by omega) (by omega)

/-- **Exact `auxv` lookup theorem**: scanning from `st.auxvBase` with `fuel > st.auxv.length`
finds the exact first entry matching `key` in `st.auxv` (or `none` if absent). -/
theorem lookupAuxv_spec {m : Memory} {sp : Word} (st : InitialStack m sp)
    (key : Word) {fuel : Nat} (hfuel : st.auxv.length < fuel) :
    lookupAuxv m st.auxvBase key fuel =
      (st.auxv.find? (fun e => e.aType == key)).map (·.aVal) := by
  have h := lookupAuxv_loop st key 0 fuel (Nat.zero_le _) (by omega)
  simpa [InitialStack.auxvBase] using h

/-! ## Typed x86-64 `Shell.Block` Startup Probe (verifies `envp` & `auxv` on real Linux) -/

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.mov .w64 d (.reg s))
private def at_ (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def addI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 d (.reg s))
private def shlI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def callBlk (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
private def jumpBlk (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

def probeAllowed : List P0Call := [.write, .exitGroup]

def probeDataBytes (addr : Nat) : ByteArray :=
  let filt := seccompFilter probeAllowed
  let filtLen := (seccompBpf probeAllowed).length
  let okMsg := "AUXV_OK\n".toUTF8.data.toList
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    sigIgnActionBytes ++ okMsg).toArray⟩

/-- Typed x86-64 startup probe shell demonstrating `envpPtr`, `walkEnvp`, `lookupAuxv`, and
startup `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` + seccomp confinement on real Linux x86-64:
1. Reads `argc = [rsp]`, computes `envp = rsp + (argc + 2) * 8` (`envpPtr`);
2. Walks `envp` until NULL (`walkEnvp`), counting `envc` in `r14` and landing `auxv` in `r13`;
3. Walks `auxv` (`lookupAuxv`) for `AT_PAGESZ (6)` (requiring `4096`) and `AT_RANDOM (25)`
   (requiring non-null pointer);
4. Installs `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` + `prctl(NO_NEW_PRIVS)` +
   `seccompFilter [.write, .exitGroup]`, prints `"AUXV_OK\n"`, and exits `0`. -/
def startupProbeShell (dataAddr : Nat) : Shell.Program :=
  let filtLen := (seccompBpf probeAllowed).length
  let fprog := dataAddr + 8 * filtLen
  let sigIgnAddr := fprog + 16
  let okMsgAddr := sigIgnAddr + 32
  let stackTop := dataBase + 0xF000
  { blocks := #[
      -- 0: r12 := argc = [rsp], r13 := envp = rsp + (argc + 2) * 8, r14 := 0 (envc), switch stack
      blk #[ld .r12 (at_ .rsp 0), movR .rax .r12, addI .rax 2, shlI .rax 3,
            movR .r13 .rsp, addR .r13 .rax,
            movI .r14 0, movI .r15 0, movI .rbp 0,
            movI .rsp stackTop]
        (jumpBlk 1),
      -- 1: walkEnvp loop: load *r13; if 0 -> advance past NULL to auxv (blk 3), else count++ (blk 2)
      blk #[ld .rax (at_ .r13 0)] (cmpI .rax 0 .eq 3 2),
      -- 2: envc += 1, r13 += 8
      blk #[addI .r14 1, addI .r13 8] (jumpBlk 1),
      -- 3: r13 := auxv = r13 + 8 (past envp NULL)
      blk #[addI .r13 8] (jumpBlk 4),
      -- 4: lookupAuxv loop: rax := a_type = [r13]; if 0 (AT_NULL) -> verify (blk 8)
      blk #[ld .rax (at_ .r13 0)] (cmpI .rax 0 .eq 8 5),
      -- 5: check AT_PAGESZ (6) -> store a_val in r15
      blk #[] (cmpI .rax 6 .eq 6 7),
      -- 6: r15 := [r13 + 8]; r13 += 16
      blk #[ld .r15 (at_ .r13 8), addI .r13 16] (jumpBlk 4),
      -- 7: check AT_RANDOM (25) -> store a_val in rbp; else advance r13 += 16
      blk #[] (cmpI .rax 25 .eq 9 10),
      -- 8: verify AT_PAGESZ == 4096 (r15) and AT_RANDOM != 0 (rbp)
      blk #[] (cmpI .r15 4096 .ne 16 11),
      -- 9: rbp := [r13 + 8]; r13 += 16
      blk #[ld .rbp (at_ .r13 8), addI .r13 16] (jumpBlk 4),
      -- 10: r13 += 16
      blk #[addI .r13 16] (jumpBlk 4),
      -- 11: verify AT_RANDOM != 0 and install rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)
      blk #[] (cmpI .rbp 0 .eq 16 12),
      -- 12: rt_sigaction(13, sigIgnAddr, 0, 8), fail-closed if rax != 0
      blk #[movI .rdi 13, movI .rsi sigIgnAddr, movI .rdx 0, movI .rcx 8, callBlk 17]
        (ifNonzero .rax 16 13),
      -- 13: prctl(38, 1, 0, 0, 0), fail-closed if rax != 0
      blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0, callBlk 18]
        (ifNonzero .rax 16 14),
      -- 14: seccomp(1, 0, fprog), fail-closed if rax != 0
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk 19]
        (ifNonzero .rax 16 15),
      -- 15: write(1, "AUXV_OK\n", 8) and exit_group(0)
      blk #[movI .rdi 1, movI .rsi okMsgAddr, movI .rdx 8, callBlk 20, movI .rdi 0]
        (jumpBlk 21),
      -- 16: fail exit_group(79)
      blk #[movI .rdi 79] (jumpBlk 21),
      -- 17..21: CallSpec generated syscall procedure blocks
      (p0Spec .rtSigaction).emitBlock,
      (p0Spec .prctl).emitBlock,
      (p0Spec .seccomp).emitBlock,
      (p0Spec .write).emitBlock,
      (p0Spec .exitGroup).emitBlock 21
    ] }

theorem startupProbe_valid : (startupProbeShell fileBase).valid = true := by
  decide +kernel

def startupProbeFrame : Frame where
  data := probeDataBytes
  code := startupProbeShell
  exports := []
  segments := [(dataBase, 0x10000)]

end IxCC.X86.Exe.Startup
