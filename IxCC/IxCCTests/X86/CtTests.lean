import IxCC.X86.Ct.Proof
import IxCC.X86.Encode
import IxCCTests.GuardRunner

/-!
# End-to-End Constant-Time Checker Tests on Compiled x86-64 Machine Code

Tests `IxCC.X86.Ct` directly on compiled x86-64 machine code emitted by
`IxCC.X86.Encode.encode` (verified against `ByteEval` and `runTrace`):

## Positive Tests (MUST PASS `ctCheck` + bit-identical `runTrace` on distinct secrets)
1. **ChaCha20 ARX Quarter-Round** (RFC 8439 test vector + differential trace equality)
2. **BLAKE3 G-Function Mixing Kernel** (loads/stores secret state buffer `[rdi + off]`,
   `ror` by 16/12/8/7, declared disjoint 16-byte buffer on writable stack)
3. **`cmov`-based Constant-Time Select** (secret condition flag + `cmovne`, branch-free)
4. **Constant-Time Loop + Stack Spill + Internal `call`/`ret`** (CFG back-edges,
   `push`/`rbp` frame, secret stack spill/reload, internal ARX helper call)
5. **SSE2 / SSSE3 / AES-NI Vector Crypto Kernel** (`movdqu`, `pxor`, `paddd`, `pslld`,
   `pshufd`, `pshufb`, `aesenc`, `aesenclast`, `movdqu` store to declared disjoint buffer)
6. **Public-Count Variable Shift, `lea` on Secrets, & Self-Zeroing Sanitization**
   (`shl rdi, cl` with public `rcx`, `lea` on secret, `xor rdi, rdi` sanitizing `rdi`)

## Negative Adversarial Tests (MUST REJECT with exact `ViolationKind`)
1. **Secret Conditional Branch** (`cmp rdi, 0; je`) → `.secretBranch .eq`
2. **Table-Driven AES Secret-Indexed S-box Lookup** (`movzx eax, byte [rdi + rsi]`) → `.secretMemAddress`
3. **Secret Variable-Time `div`** (secret dividend & secret divisor) → `.secretDivOperand`
4. **Secret Variable Shift Count** (`shl rax, cl` and BMI2 `shlx`) → `.secretShiftCount`
5. **Secret Variable-Time `bsr`** (`bsr rax, rdi`) → `.secretBsrOperand`
6. **Transitive Cross-Domain Leak** (GPR → XMM → `cmov` → branch) → `.secretBranch`
7. **Stack-Spill Transitive Leak** (secret spilled to `[rbp - 8]`, reloaded, branched) → `.secretBranch`
8. **Partial-Register High-Byte Leak** (`mov al, 0` leaves upper 56 bits secret!) → `.secretBranch`
9. **Secret Return-Address Overwrite** (`mov [rsp], rdi; ret`) → `.secretReturnAddress`
10. **P0-1 Undefined-Flag Sanitization Bypass** (`cmp secret, 0; imul rcx, rdx; je`) → `.secretBranch .eq`
11. **P0-2 `bsr` Zero-Source Secret Preservation & Undefined Flags** (`bsr secret_dst, pub_src; cmp; je` and `bsr pub, pub; jc`) → `.secretBranch`
12. **P0-3 Shift/Rotate Count-0 Stale Flags & Count≠1 Undefined `OF`** (`shl rax, cl`, `shl rax, 0`, `rol eax, 32`, `rol eax, 5`) → `.secretBranch`
13. **P0-4 Aliasing General-Pointer Return-Slot Overwrite & OOB Disjoint Buffer Store** (`mov [rdi], secret; ret` default fail-closed & `mov [rdi + 16], secret; ret` past 16-byte buffer) → `.secretReturnAddress`
-/

set_option compiler.extract_closed false

namespace IxCCTests.X86.CtTests

open IxCC.X86 IxCC.X86.Ct

private def textBase : Word := 0x400000
private def returnRip : Word := 0xdeadbeef0000
private def stackTop : Word := 0x7fff0000

/-- Build a `ByteEval.State` at `entryOff` with `rsp = stackTop` and `returnRip`
stored at writable `[stackTop .. stackTop + 7]` (matching real Linux `PF_R|PF_W` stacks). -/
private def mkState (entryOff : Nat) (regInit : GPR → Word)
    (xmmInit : XMM → Vec128 := fun _ => 0)
    (memInit : Memory := Memory.flat) : ByteEval.State :=
  let m := memInit.write64 stackTop returnRip
  { core := { registers := fun r => if r == .rsp then stackTop else regInit r
              memory := m
              xmms := xmmInit }
    rip := textBase + UInt64.ofNat entryOff
    flags := {} }

/-- Encode a `Program` with `Encode.encode` (failing loudly if invalid). -/
private def compileProgram (prog : Program) : Option (Encode.Output × Nat) := do
  match prog.check with
  | .error _ => none
  | .ok checked =>
      match Encode.encode checked with
      | .error _ => none
      | .ok out =>
          let entryOff := out.blockOffsets[prog.entry.toNat]?.getD 0
          some (out, entryOff)

/-- Helper: execute `ByteEval` until `returnRip` or fault/fuel. -/
private def runFinalState (text : ByteArray) : Nat → ByteEval.State → Option ByteEval.State
  | 0, _ => none
  | fuel + 1, st =>
      if st.rip == returnRip then some st
      else
        match ByteEval.step text textBase st with
        | .error _ => none
        | .ok next => runFinalState text fuel next

/-- Policy helper: mark listed GPRs as `.secret`, all others `.pub`, with optional
explicit `disjointBuffers` (empty / fail-closed by default). -/
private def secretGprs (secrets : List GPR) (disjointBufs : List DisjointBuffer := []) : CtPolicy :=
  { gpr := fun r => if secrets.contains r then .secret else .pub
    xmm := fun _ => .pub
    flag := fun _ => .pub
    memDefault := .secret
    roMem := .pub
    disjointBuffers := disjointBufs }

/-! ## Positive Test 1: ChaCha20 ARX Quarter-Round (RFC 8439 §2.1.1) -/

/-- Real RFC 8439 ChaCha20 quarter-round on 4 secret 32-bit words `(edi, esi, edx, ecx)`:
`a += b; d ^= a; d <<<= 16;`
`c += d; b ^= c; b <<<= 12;`
`a += b; d ^= a; d <<<= 8;`
`c += d; b ^= c; b <<<= 7;`
Returns `a` in `eax` (leaving updated `(a, b, c, d)` in `(edi, esi, edx, ecx)`). -/
private def chachaQuarterRound : Program :=
  let rol32 (r : GPR) (k : UInt8) : Instr :=
    .op { mn := .rol, w := .w32, form := .MI } [.reg r, .imm (signExtend8 k)]
  { entry := 0
    blocks := #[{
      instructions := #[
        -- a += b; d ^= a; d <<<= 16
        .alu .add .w32 .rdi (.reg .rsi),
        .alu .xor .w32 .rcx (.reg .rdi),
        rol32 .rcx 16,
        -- c += d; b ^= c; b <<<= 12
        .alu .add .w32 .rdx (.reg .rcx),
        .alu .xor .w32 .rsi (.reg .rdx),
        rol32 .rsi 12,
        -- a += b; d ^= a; d <<<= 8
        .alu .add .w32 .rdi (.reg .rsi),
        .alu .xor .w32 .rcx (.reg .rdi),
        rol32 .rcx 8,
        -- c += d; b ^= c; b <<<= 7
        .alu .add .w32 .rdx (.reg .rcx),
        .alu .xor .w32 .rsi (.reg .rdx),
        rol32 .rsi 7,
        -- return a in eax
        .mov .w32 .rax (.reg .rdi)
      ]
      terminator := .ret
    }] }

private def chachaPolicy : CtPolicy := secretGprs [.rdi, .rsi, .rdx, .rcx]

private def testChaCha20 : Bool :=
  match compileProgram chachaQuarterRound with
  | none => false
  | some (out, entryOff) =>
      let okCheck := ctCheck out.text textBase entryOff chachaPolicy
      -- RFC 8439 §2.1.1 test vector: (0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567)
      let s1 := mkState entryOff (fun
        | .rdi => 0x11111111 | .rsi => 0x01020304 | .rdx => 0x9b8d6f43 | .rcx => 0x01234567 | _ => 0)
      let s2 := mkState entryOff (fun
        | .rdi => 0xfedcba98 | .rsi => 0x76543210 | .rdx => 0x13579bdf | .rcx => 0x2468ace0 | _ => 0)
      let t1 := runTrace out.text textBase returnRip 64 s1
      let t2 := runTrace out.text textBase returnRip 64 s2
      let okVec := match runFinalState out.text 64 s1 with
        | none => false
        | some fin =>
            fin.core.readReg .rdi == 0xea2a92f4 &&
            fin.core.readReg .rsi == 0xcb1cf8ce &&
            fin.core.readReg .rdx == 0x4581472e &&
            fin.core.readReg .rcx == 0x5881c4bb &&
            fin.core.readReg .rax == 0xea2a92f4
      okCheck && okVec && (t1 == t2) && t1.length == 14

private def _guard_1 (_ : Unit) : Bool :=
  testChaCha20 == true

/-! ## Positive Test 2: BLAKE3 G-Function Mixing Kernel on Secret Memory Buffer -/

/-- BLAKE3 G-function operating in-place on secret state buffer `[rdi + 0..12]` with
secret message words `rsi` (`mx`) and `rdx` (`my`). Tests public-pointer memory loads,
secret ARX + `ror` 16/12/8/7, secret memory stores, and read-only return slot `ret`. -/
private def blake3GKernel : Program :=
  let ror32 (r : GPR) (k : UInt8) : Instr :=
    .op { mn := .ror, w := .w32, form := .MI } [.reg r, .imm (signExtend8 k)]
  let slot (disp : Imm32) : MemAddr := { base := some .rdi, displacement := disp }
  { entry := 0
    blocks := #[{
      instructions := #[
        -- Load secret words a, b, c, d from [rdi + 0..12]
        .load .w32 .r8  (slot 0),
        .load .w32 .r9  (slot 4),
        .load .w32 .r10 (slot 8),
        .load .w32 .r11 (slot 12),
        -- a = a + b + mx; d = (d ^ a) >>> 16
        .alu .add .w32 .r8 (.reg .r9),
        .alu .add .w32 .r8 (.reg .rsi),
        .alu .xor .w32 .r11 (.reg .r8),
        ror32 .r11 16,
        -- c = c + d; b = (b ^ c) >>> 12
        .alu .add .w32 .r10 (.reg .r11),
        .alu .xor .w32 .r9 (.reg .r10),
        ror32 .r9 12,
        -- a = a + b + my; d = (d ^ a) >>> 8
        .alu .add .w32 .r8 (.reg .r9),
        .alu .add .w32 .r8 (.reg .rdx),
        .alu .xor .w32 .r11 (.reg .r8),
        ror32 .r11 8,
        -- c = c + d; b = (b ^ c) >>> 7
        .alu .add .w32 .r10 (.reg .r11),
        .alu .xor .w32 .r9 (.reg .r10),
        ror32 .r9 7,
        -- Store secret words back to [rdi + 0..12]
        .store .w32 (slot 0) .r8,
        .store .w32 (slot 4) .r9,
        .store .w32 (slot 8) .r10,
        .store .w32 (slot 12) .r11,
        .mov .w32 .rax (.reg .r8)
      ]
      terminator := .ret
    }] }

private def testBlake3G : Bool :=
  match compileProgram blake3GKernel with
  | none => false
  | some (out, entryOff) =>
      -- rdi is public 16-byte buffer pointer disjoint from [rsp0..rsp0+7], rsi/rdx are secret
      let policy := secretGprs [.rsi, .rdx] (disjointBufs := [{ reg := .rdi, size := 16 }])
      let okCheck := ctCheck out.text textBase entryOff policy
      let bufBase : Word := 0x500000
      let m1 := (((Memory.flat.write .w32 bufBase 0x6a09e667).write .w32 (bufBase + 4) 0xbb67ae85).write
        .w32 (bufBase + 8) 0x3c6ef372).write .w32 (bufBase + 12) 0xa54ff53a
      let m2 := (((Memory.flat.write .w32 bufBase 0x12345678).write .w32 (bufBase + 4) 0x9abcdef0).write
        .w32 (bufBase + 8) 0x0fedcba9).write .w32 (bufBase + 12) 0x87654321
      let s1 := mkState entryOff (fun | .rdi => bufBase | .rsi => 0x01020304 | .rdx => 0x05060708 | _ => 0)
        (memInit := m1)
      let s2 := mkState entryOff (fun | .rdi => bufBase | .rsi => 0xdeadbeef | .rdx => 0xcafebabe | _ => 0)
        (memInit := m2)
      let t1 := runTrace out.text textBase returnRip 64 s1
      let t2 := runTrace out.text textBase returnRip 64 s2
      okCheck && (t1 == t2) && t1.length == 24

private def _guard_2 (_ : Unit) : Bool :=
  testBlake3G == true

/-! ## Positive Test 3: `cmov`-based Constant-Time Select -/

/-- Branch-free constant-time select: returns `rsi` if secret `rdi != 0`, else `rdx`. -/
private def ctSelectCmov : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .rax (.reg .rdx),
        .fused
          { mn := .test, w := .w64, form := .MR } [.reg .rdi, .reg .rdi]
          (Op.cmovRM .ne .w64) [.reg .rax, .reg .rsi]
      ]
      terminator := .ret
    }] }

private def testCmovSelect : Bool :=
  match compileProgram ctSelectCmov with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi, .rsi, .rdx]
      let okCheck := ctCheck out.text textBase entryOff policy
      let s1 := mkState entryOff (fun | .rdi => 0 | .rsi => 0xaaaa | .rdx => 0xbbbb | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 1 | .rsi => 0xcccc | .rdx => 0xdddd | _ => 0)
      let t1 := runTrace out.text textBase returnRip 32 s1
      let t2 := runTrace out.text textBase returnRip 32 s2
      let okFunc := match runFinalState out.text 32 s1, runFinalState out.text 32 s2 with
        | some f1, some f2 => f1.core.readReg .rax == 0xbbbb && f2.core.readReg .rax == 0xcccc
        | _, _ => false
      okCheck && okFunc && (t1 == t2)

private def _guard_3 (_ : Unit) : Bool :=
  testCmovSelect == true

/-! ## Positive Test 4: Constant-Time Loop + Secret Stack Spill + Internal Call -/

/-- Multi-block program with:
- stack frame prologue (`push rbp; mov rbp, rsp; sub rsp, 16`),
- spilling secret `rdi` to `[rbp - 8]`,
- public loop over counter `rcx` (with back-edge),
- internal `call` to a constant-time ARX helper block,
- reloading spilled secret from `[rbp - 8]`, epilogue & `ret`. -/
private def ctLoopSpillCall : Program :=
  let spillSlot : MemAddr := { base := some .rbp, displacement := (0 - (8 : Word)).toUInt32 }
  { entry := 0
    blocks := #[
      -- Block 0 (entry): push rbp; mov rbp, rsp; sub rsp, 16; mov [rbp-8], rdi; mov rax, rdi
      { instructions := #[
          .push .rbp,
          .mov .w64 .rbp (.reg .rsp),
          .allocFrame ⟨1⟩,
          .store .w64 spillSlot .rdi,
          .mov .w64 .rax (.reg .rdi)
        ]
        terminator := .jump 1 },
      -- Block 1 (loop header): if rcx == 0 goto exit (3) else body (2)
      { instructions := #[]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rcx, .imm 0] .eq 3 2 .fall },
      -- Block 2 (body): call helper (4); rcx -= 1; jump header (1)
      { instructions := #[
          .call 4,
          .alu .sub .w64 .rcx (.imm 1)
        ]
        terminator := .jump 1 },
      -- Block 3 (exit): xor rax, [rbp - 8]; add rsp, 16; pop rbp; ret
      { instructions := #[
          .load .w64 .r10 spillSlot,
          .alu .xor .w64 .rax (.reg .r10),
          .freeFrame ⟨1⟩,
          .pop .rbp
        ]
        terminator := .ret },
      -- Block 4 (helper): ARX mix on secret rax; ret
      { instructions := #[
          .op { mn := .rol, w := .w64, form := .MI } [.reg .rax, .imm 13],
          .alu .add .w64 .rax (.imm 7)
        ]
        terminator := .ret }
    ] }

private def testLoopSpillCall : Bool :=
  match compileProgram ctLoopSpillCall with
  | none => false
  | some (out, entryOff) =>
      -- rdi is secret, rcx is public loop count
      let policy := secretGprs [.rdi]
      let okCheck := ctCheck out.text textBase entryOff policy
      let s1 := mkState entryOff (fun | .rdi => 0x123456789abcdef0 | .rcx => 4 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 0x0fedcba987654321 | .rcx => 4 | _ => 0)
      let t1 := runTrace out.text textBase returnRip 128 s1
      let t2 := runTrace out.text textBase returnRip 128 s2
      okCheck && (t1 == t2) && t1.length > 20

private def _guard_4 (_ : Unit) : Bool :=
  testLoopSpillCall == true

/-! ## Positive Test 5: SSE2 / SSSE3 / AES-NI SIMD Vector Crypto Kernel -/

/-- SIMD + AES-NI constant-time round kernel on secret `xmm0` (state), secret `xmm1`
(round key), and public pointer `rdi` to a 16-byte secret memory block. -/
private def simdAesKernel : Program :=
  let mem0 : MemAddr := { base := some .rdi, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .op Op.movdquLoad [.xmm .xmm2, .mem mem0],
        .op Op.pxorRR [.xmm .xmm0, .xmm .xmm2],
        .op Op.padddRR [.xmm .xmm0, .xmm .xmm1],
        .op Op.pslldMI8 [.xmm .xmm0, .imm 7],
        .op Op.pshufdRRI8 [.xmm .xmm0, .xmm .xmm0, .imm 0x39],
        .op Op.pshufbRR [.xmm .xmm0, .xmm .xmm1],
        .op Op.aesencRR [.xmm .xmm0, .xmm .xmm1],
        .op Op.aesenclastRR [.xmm .xmm0, .xmm .xmm1],
        .op Op.movdquStore [.mem mem0, .xmm .xmm0]
      ]
      terminator := .ret
    }] }

private def testSimdAes : Bool :=
  match compileProgram simdAesKernel with
  | none => false
  | some (out, entryOff) =>
      let policy : CtPolicy := {
        gpr := fun _ => .pub
        xmm := fun | .xmm0 | .xmm1 => .secret | _ => .pub
        flag := fun _ => .pub
        memDefault := .secret
        roMem := .pub
        disjointBuffers := [{ reg := .rdi, size := 16 }]
      }
      let okCheck := ctCheck out.text textBase entryOff policy
      let bufBase : Word := 0x600000
      let s1 := mkState entryOff (fun | .rdi => bufBase | _ => 0)
        (xmmInit := fun | .xmm0 => BitVec.ofNat 128 0x0011223344556677 | .xmm1 => BitVec.ofNat 128 0x8899aabbccddeeff | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => bufBase | _ => 0)
        (xmmInit := fun | .xmm0 => BitVec.ofNat 128 0xffeeddccbbaa9988 | .xmm1 => BitVec.ofNat 128 0x7766554433221100 | _ => 0)
      let t1 := runTrace out.text textBase returnRip 32 s1
      let t2 := runTrace out.text textBase returnRip 32 s2
      okCheck && (t1 == t2) && t1.length == 10

private def _guard_5 (_ : Unit) : Bool :=
  testSimdAes == true

/-! ## Positive Test 6: Public-Count Shift, `lea` on Secrets, & Self-Zeroing Sanitization -/

/-- Tests:
1. `shl rdi, cl` with secret `rdi` and public `rcx` (ACCEPTED!),
2. `lea rax, [rdi + rdi*2 + 7]` on secret `rdi` (no memory access → ACCEPTED!),
3. `xor rdi, rdi` sanitizing secret `rdi` back to public `0` so a subsequent
   conditional branch on `rdi` is ACCEPTED! -/
private def ctShiftLeaZero : Program :=
  { entry := 0
    blocks := #[
      { instructions := #[
          .op { mn := .shl, w := .w64, form := .MC } [.reg .rdi],
          .lea .rax { base := some .rdi, index := some .rdi, scale := .two, displacement := 7 },
          .alu .xor .w64 .rdi (.reg .rdi)
        ]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rdi, .imm 0] .eq 2 1 .fall },
      { instructions := #[.alu .add .w64 .rax (.imm 1)]
        terminator := .ret },
      { instructions := #[.alu .sub .w64 .rax (.imm 1)]
        terminator := .ret }
    ] }

private def testShiftLeaZero : Bool :=
  match compileProgram ctShiftLeaZero with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let okCheck := ctCheck out.text textBase entryOff policy
      let s1 := mkState entryOff (fun | .rdi => 0x1111 | .rcx => 3 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 0x9999 | .rcx => 3 | _ => 0)
      let t1 := runTrace out.text textBase returnRip 32 s1
      let t2 := runTrace out.text textBase returnRip 32 s2
      okCheck && (t1 == t2)

private def _guard_6 (_ : Unit) : Bool :=
  testShiftLeaZero == true

/-! ## Negative Adversarial Tests (Exact Witness + Concrete Leakage Counterexample) -/

/-- Neg 1: Secret conditional branch (`cmp rdi, 0; je ...`). -/
private def badSecretBranch : Program :=
  { entry := 0
    blocks := #[
      { instructions := #[]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rdi, .imm 0] .eq 2 1 .fall },
      { instructions := #[.mov .w64 .rax (.imm 1)]
        terminator := .ret },
      { instructions := #[.mov .w64 .rax (.imm 2)]
        terminator := .ret }
    ] }

private def testBadSecretBranch : Bool :=
  match compileProgram badSecretBranch with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => v.kind == .secretBranch .eq
        | .ok _ => false
      -- Concrete counterexample: secret rdi = 0 vs rdi = 1 produces different traces!
      let s1 := mkState entryOff (fun | .rdi => 0 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 1 | _ => 0)
      let leaks := runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2
      rejected && !ctCheck out.text textBase entryOff policy && leaks

private def _guard_7 (_ : Unit) : Bool :=
  testBadSecretBranch == true

/-- Neg 2: Table-driven AES S-box lookup indexed by secret byte (`movzx eax, byte [rdi + rsi]`). -/
private def badAesSboxLookup : Program :=
  let sboxAddr : MemAddr := { base := some .rdi, index := some .rsi, scale := .one, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .alu .and .w64 .rsi (.imm 0xff),
        .load .w8 .rax sboxAddr
      ]
      terminator := .ret
    }] }

private def testBadAesSboxLookup : Bool :=
  match compileProgram badAesSboxLookup with
  | none => false
  | some (out, entryOff) =>
      let sboxBase : Word := 0x20000
      let policy : CtPolicy := {
        gpr := fun | .rsi => .secret | _ => .pub
        regions := [{ base := sboxBase, size := 256, sec := .pub }]
        memDefault := .pub
      }
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => match v.kind with | .secretMemAddress _ => true | _ => false
        | .ok _ => false
      -- Concrete counterexample: secret rsi = 0x05 vs 0x42 leaks distinct cache-line addresses!
      let s1 := mkState entryOff (fun | .rdi => sboxBase | .rsi => 0x05 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => sboxBase | .rsi => 0x42 | _ => 0)
      let leaks := runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2
      rejected && !ctCheck out.text textBase entryOff policy && leaks

private def _guard_8 (_ : Unit) : Bool :=
  testBadAesSboxLookup == true

/-- Neg 3a: Secret dividend in variable-time `div`. -/
private def badSecretDivDividend : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .rax (.reg .rdi),
        .alu .xor .w32 .rdx (.reg .rdx),
        .op (Op.divM .w64) [.reg .rcx]
      ]
      terminator := .ret
    }] }

/-- Neg 3b: Secret divisor in variable-time `div`. -/
private def badSecretDivDivisor : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .rax (.imm 100),
        .alu .xor .w32 .rdx (.reg .rdx),
        .op (Op.divM .w64) [.reg .rdi]
      ]
      terminator := .ret
    }] }

private def testBadSecretDiv : Bool :=
  let checkOne (prog : Program) (s1Reg s2Reg : GPR → Word) : Bool :=
    match compileProgram prog with
    | none => false
    | some (out, entryOff) =>
        let policy := secretGprs [.rdi]
        let rejected := match ctVerifyBytes out.text textBase entryOff policy with
          | .error v => v.kind == .secretDivOperand
          | .ok _ => false
        let s1 := mkState entryOff s1Reg
        let s2 := mkState entryOff s2Reg
        let leaks := runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2
        rejected && !ctCheck out.text textBase entryOff policy && leaks
  checkOne badSecretDivDividend
    (fun | .rdi => 42 | .rcx => 7 | _ => 0)
    (fun | .rdi => 99 | .rcx => 7 | _ => 0) &&
  checkOne badSecretDivDivisor
    (fun | .rdi => 3 | _ => 0)
    (fun | .rdi => 11 | _ => 0)

private def _guard_9 (_ : Unit) : Bool :=
  testBadSecretDiv == true

/-- Neg 4a: Secret variable shift count via `cl` (`shl rax, cl`). -/
private def badSecretShiftCl : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .op { mn := .shl, w := .w64, form := .MC } [.reg .rax]
      ]
      terminator := .ret
    }] }

/-- Neg 4b: Secret variable shift count via BMI2 `shlx rax, rdi, rsi`. -/
private def badSecretShlx : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .op (Op.shlxRMV .w64) [.reg .rax, .reg .rdi, .reg .rsi]
      ]
      terminator := .ret
    }] }

private def testBadSecretShift : Bool :=
  let ok1 := match compileProgram badSecretShiftCl with
    | none => false
    | some (out, entryOff) =>
        let policy := secretGprs [.rcx]
        let rejected := match ctVerifyBytes out.text textBase entryOff policy with
          | .error v => v.kind == .secretShiftCount
          | .ok _ => false
        let s1 := mkState entryOff (fun | .rax => 1 | .rcx => 2 | _ => 0)
        let s2 := mkState entryOff (fun | .rax => 1 | .rcx => 5 | _ => 0)
        rejected && (runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2)
  let ok2 := match compileProgram badSecretShlx with
    | none => false
    | some (out, entryOff) =>
        let policy := secretGprs [.rsi]
        let rejected := match ctVerifyBytes out.text textBase entryOff policy with
          | .error v => v.kind == .secretShiftCount
          | .ok _ => false
        let s1 := mkState entryOff (fun | .rdi => 1 | .rsi => 3 | _ => 0)
        let s2 := mkState entryOff (fun | .rdi => 1 | .rsi => 9 | _ => 0)
        rejected && (runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2)
  ok1 && ok2

private def _guard_10 (_ : Unit) : Bool :=
  testBadSecretShift == true

/-- Neg 5: Secret `bsr` operand (`bsr rax, rdi`). -/
private def badSecretBsr : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .op { mn := .bsr, w := .w64, form := .RM } [.reg .rax, .reg .rdi]
      ]
      terminator := .ret
    }] }

private def testBadSecretBsr : Bool :=
  match compileProgram badSecretBsr with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => v.kind == .secretBsrOperand
        | .ok _ => false
      let s1 := mkState entryOff (fun | .rdi => 8 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 0 | _ => 0)
      rejected && (runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2)

private def _guard_11 (_ : Unit) : Bool :=
  testBadSecretBsr == true

/-- Neg 6: Transitive cross-domain taint leak (`rdi` → `xmm0` → `pxor` → `r8` → `cmov` → `r9` → `je`). -/
private def badTransitiveXmmCmov : Program :=
  { entry := 0
    blocks := #[
      { instructions := #[
          .op Op.movqToXmm [.xmm .xmm0, .reg .rdi],
          .op Op.pxorRR [.xmm .xmm0, .xmm .xmm1],
          .op Op.movqFromXmm [.reg .r8, .xmm .xmm0],
          .mov .w64 .r9 (.imm 0),
          .mov .w64 .r10 (.imm 1),
          .fused
            { mn := .test, w := .w64, form := .MR } [.reg .r8, .reg .r8]
            (Op.cmovRM .ne .w64) [.reg .r9, .reg .r10]
        ]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .r9, .imm 0] .eq 2 1 .fall },
      { instructions := #[.mov .w64 .rax (.imm 10)]
        terminator := .ret },
      { instructions := #[.mov .w64 .rax (.imm 20)]
        terminator := .ret }
    ] }

private def testBadTransitiveXmmCmov : Bool :=
  match compileProgram badTransitiveXmmCmov with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => v.kind == .secretBranch .eq
        | .ok _ => false
      let s1 := mkState entryOff (fun | .rdi => 0 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 1 | _ => 0)
      rejected && (runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2)

private def _guard_12 (_ : Unit) : Bool :=
  testBadTransitiveXmmCmov == true

/-- Neg 7: Stack-spill transitive leak (secret `rdi` spilled to `[rbp - 8]`, reloaded to `r10`, branched). -/
private def badStackSpillLeak : Program :=
  let slot : MemAddr := { base := some .rbp, displacement := (0 - (8 : Word)).toUInt32 }
  { entry := 0
    blocks := #[
      { instructions := #[
          .push .rbp,
          .mov .w64 .rbp (.reg .rsp),
          .allocFrame ⟨1⟩,
          .store .w64 slot .rdi,
          .load .w64 .r10 slot,
          .freeFrame ⟨1⟩,
          .pop .rbp
        ]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .r10, .imm 0] .eq 2 1 .fall },
      { instructions := #[.mov .w64 .rax (.imm 1)]
        terminator := .ret },
      { instructions := #[.mov .w64 .rax (.imm 2)]
        terminator := .ret }
    ] }

private def testBadStackSpillLeak : Bool :=
  match compileProgram badStackSpillLeak with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => v.kind == .secretBranch .eq
        | .ok _ => false
      let s1 := mkState entryOff (fun | .rdi => 0 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 1 | _ => 0)
      rejected && (runTrace out.text textBase returnRip 64 s1 != runTrace out.text textBase returnRip 64 s2)

private def _guard_13 (_ : Unit) : Bool :=
  testBadStackSpillLeak == true

/-- Neg 8: Partial-register high-byte leak (`mov al, 0` does NOT clear upper 56 secret bits of `rax`!). -/
private def badPartialRegLeak : Program :=
  { entry := 0
    blocks := #[
      { instructions := #[
          .mov .w64 .rax (.reg .rdi),
          .mov .w8 .rax (.imm 0)
        ]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rax, .imm 0] .eq 2 1 .fall },
      { instructions := #[.mov .w64 .rax (.imm 1)]
        terminator := .ret },
      { instructions := #[.mov .w64 .rax (.imm 2)]
        terminator := .ret }
    ] }

private def testBadPartialRegLeak : Bool :=
  match compileProgram badPartialRegLeak with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => v.kind == .secretBranch .eq
        | .ok _ => false
      -- rdi = 0x0000 vs rdi = 0x0100: after `mov al, 0`, rax is 0 vs 0x0100 -> branch leaks!
      let s1 := mkState entryOff (fun | .rdi => 0x0000 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 0x0100 | _ => 0)
      rejected && (runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2)

private def _guard_14 (_ : Unit) : Bool :=
  testBadPartialRegLeak == true

/-- Neg 9: Return-address overwrite attack (`mov [rsp], rdi; ret`). -/
private def badRetOverwrite : Program :=
  let retSlot : MemAddr := { base := some .rsp, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .store .w64 retSlot .rdi
      ]
      terminator := .ret
    }] }

private def testBadRetOverwrite : Bool :=
  match compileProgram badRetOverwrite with
  | none => false
  | some (out, entryOff) =>
      let policy := secretGprs [.rdi]
      let rejected := match ctVerifyBytes out.text textBase entryOff policy with
        | .error v => v.kind == .secretReturnAddress
        | .ok _ => false
      let s1 := mkState entryOff (fun | .rdi => 0x1000 | _ => 0)
      let s2 := mkState entryOff (fun | .rdi => 0x2000 | _ => 0)
      rejected && (runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2)

private def _guard_15 (_ : Unit) : Bool :=
  testBadRetOverwrite == true

/-! ## Hardware Edge-Case Adversarial Regressions (P0-1 .. P0-4) -/

/-- Encode a raw sequence of x86-64 rows directly to machine code bytes. -/
private def encodeRawRows (rows : List (Op × List Arg)) : ByteArray :=
  Encode.bytes (Encode.encodeRowsList rows)

private def opRet : Op × List Arg := ({ mn := .ret, w := .w64, form := .ZO }, [])
private def opJcc1 (cond : Condition) : Op × List Arg :=
  ({ mn := .jcc cond, w := .w8, form := .D32 }, [.imm 1])

/-- Neg 10 (P0-1): Undefined-flag sanitization bypass (`cmp secret, 0; imul rcx, rdx; je`).
On real x86-64 CPUs, `imul` leaves `ZF` undefined (can retain stale secret `ZF`!).
`ctCheck` MUST refuse with `.secretBranch .eq`. -/
private def testBadImulUndefFlag : Bool :=
  let text := encodeRawRows [
    ({ mn := .cmp, w := .w64, form := .MI8 }, [.reg .rdi, .imm 0]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .rcx, .reg .rdx]),
    opJcc1 .eq,
    opRet,
    opRet
  ]
  let policy := secretGprs [.rdi]
  let rejected := match ctVerifyBytes text textBase 0 policy with
    | .error v => v.kind == .secretBranch .eq
    | .ok _ => false
  rejected && !ctCheck text textBase 0 policy

private def _guard_16 (_ : Unit) : Bool :=
  testBadImulUndefFlag == true

/-- Neg 11 (P0-2): `bsr` zero-source secret preservation & undefined flags:
1. `bsr rdi, rsi; cmp rdi, 0; je` with secret `rdi` and public `rsi` (`rsi = 0` leaves
   secret `rdi` unchanged on real x86-64!) → MUST refuse with `.secretBranch .eq`.
2. `bsr rax, rsi; jc` with public `rax`/`rsi` (`bsr` leaves `CF` undefined!) → MUST
   refuse with `.secretBranch .lt`. -/
private def testBadBsrHardwareBypass : Bool :=
  let text1 := encodeRawRows [
    ({ mn := .bsr, w := .w64, form := .RM }, [.reg .rdi, .reg .rsi]),
    ({ mn := .cmp, w := .w64, form := .MI8 }, [.reg .rdi, .imm 0]),
    opJcc1 .eq,
    opRet,
    opRet
  ]
  let ok1 := match ctVerifyBytes text1 textBase 0 (secretGprs [.rdi]) with
    | .error v => v.kind == .secretBranch .eq
    | .ok _ => false
  let text2 := encodeRawRows [
    ({ mn := .bsr, w := .w64, form := .RM }, [.reg .rax, .reg .rsi]),
    opJcc1 .unsignedLt,
    opRet,
    opRet
  ]
  let ok2 := match ctVerifyBytes text2 textBase 0 (secretGprs []) with
    | .error v => v.kind == .secretBranch .unsignedLt
    | .ok _ => false
  ok1 && ok2 && !ctCheck text1 textBase 0 (secretGprs [.rdi]) &&
    !ctCheck text2 textBase 0 (secretGprs [])

private def _guard_17 (_ : Unit) : Bool :=
  testBadBsrHardwareBypass == true

/-- Neg 12 (P0-3): Shift/rotate zero-count stale flags & multi-bit undefined `OF`:
1. `cmp rdi, 0; shl rax, cl; je` (`cl = 0` leaves `ZF` unchanged on real x86-64!).
2. `cmp rdi, 0; shl rax, 0; je` (immediate count `0` leaves `ZF` unchanged!).
3. `cmp rdi, 0; rol eax, 32; jb` (count `32 % 32 == 0` leaves `CF` unchanged!).
4. `rol eax, 5; jle` (count `5 != 1` leaves `OF` undefined; `jle` reads `OF`!). -/
private def testBadShiftRotateFlagBypass : Bool :=
  let policy := secretGprs [.rdi]
  let textCl := encodeRawRows [
    ({ mn := .cmp, w := .w64, form := .MI8 }, [.reg .rdi, .imm 0]),
    ({ mn := .shl, w := .w64, form := .MC }, [.reg .rax]),
    opJcc1 .eq,
    opRet,
    opRet
  ]
  let okCl := match ctVerifyBytes textCl textBase 0 policy with
    | .error v => v.kind == .secretBranch .eq
    | .ok _ => false
  let textShl0 := encodeRawRows [
    ({ mn := .cmp, w := .w64, form := .MI8 }, [.reg .rdi, .imm 0]),
    ({ mn := .shl, w := .w64, form := .MI }, [.reg .rax, .imm 0]),
    opJcc1 .eq,
    opRet,
    opRet
  ]
  let okShl0 := match ctVerifyBytes textShl0 textBase 0 policy with
    | .error v => v.kind == .secretBranch .eq
    | .ok _ => false
  let textRol32 := encodeRawRows [
    ({ mn := .cmp, w := .w64, form := .MI8 }, [.reg .rdi, .imm 0]),
    ({ mn := .rol, w := .w32, form := .MI }, [.reg .rax, .imm 32]),
    opJcc1 .unsignedLt,
    opRet,
    opRet
  ]
  let okRol32 := match ctVerifyBytes textRol32 textBase 0 policy with
    | .error v => v.kind == .secretBranch .unsignedLt
    | .ok _ => false
  let textRol5 := encodeRawRows [
    ({ mn := .rol, w := .w32, form := .MI }, [.reg .rax, .imm 5]),
    opJcc1 .signedLe,
    opRet,
    opRet
  ]
  let okRol5 := match ctVerifyBytes textRol5 textBase 0 (secretGprs []) with
    | .error v => v.kind == .secretBranch .signedLe
    | .ok _ => false
  okCl && okShl0 && okRol32 && okRol5 &&
    !ctCheck textCl textBase 0 policy &&
    !ctCheck textShl0 textBase 0 policy &&
    !ctCheck textRol32 textBase 0 policy &&
    !ctCheck textRol5 textBase 0 (secretGprs [])

private def _guard_18 (_ : Unit) : Bool :=
  testBadShiftRotateFlagBypass == true

/-- Neg 13 (P0-4): Aliasing general-pointer return-slot overwrite under default fail-closed
policy (`mov [rdi], rsi; ret`) and out-of-bounds store beyond a declared 16-byte
`DisjointBuffer` (`mov [rdi + 16], rsi; ret`), each paired with a concrete aliasing
counterexample on a real writable Linux stack (`rdi = rsp₀` / `rdi = rsp₀ - 16`) that
diverges in `runTrace`. -/
private def badAliasingStoreRet : Program :=
  let ptr : MemAddr := { base := some .rdi, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[.store .w64 ptr .rsi]
      terminator := .ret
    }] }

private def badOobDisjointBufStoreRet : Program :=
  let ptr : MemAddr := { base := some .rdi, displacement := 16 }
  { entry := 0
    blocks := #[{
      instructions := #[.store .w64 ptr .rsi]
      terminator := .ret
    }] }

private def testBadAliasingPointerRetOverwrite : Bool :=
  let ok1 := match compileProgram badAliasingStoreRet with
    | none => false
    | some (out, entryOff) =>
        -- Default fail-closed CtPolicy (disjointBuffers := []) MUST reject!
        let policy := secretGprs [.rsi]
        let rejected := match ctVerifyBytes out.text textBase entryOff policy with
          | .error v => v.kind == .secretReturnAddress
          | .ok _ => false
        -- Concrete aliasing attack: rdi = stackTop overwrites return address with secret rsi!
        let s1 := mkState entryOff (fun | .rdi => stackTop | .rsi => 0x1000 | _ => 0)
        let s2 := mkState entryOff (fun | .rdi => stackTop | .rsi => 0x2000 | _ => 0)
        let leaks := runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2
        rejected && !ctCheck out.text textBase entryOff policy && leaks
  let ok2 := match compileProgram badOobDisjointBufStoreRet with
    | none => false
    | some (out, entryOff) =>
        -- Declared 16-byte buffer [rdi..rdi+16) does NOT cover [rdi+16..rdi+24) -> MUST reject!
        let policy := secretGprs [.rsi] (disjointBufs := [{ reg := .rdi, size := 16 }])
        let rejected := match ctVerifyBytes out.text textBase entryOff policy with
          | .error v => v.kind == .secretReturnAddress
          | .ok _ => false
        let s1 := mkState entryOff (fun | .rdi => stackTop - 16 | .rsi => 0x1000 | _ => 0)
        let s2 := mkState entryOff (fun | .rdi => stackTop - 16 | .rsi => 0x2000 | _ => 0)
        let leaks := runTrace out.text textBase returnRip 32 s1 != runTrace out.text textBase returnRip 32 s2
        rejected && !ctCheck out.text textBase entryOff policy && leaks
  ok1 && ok2

private def _guard_19 (_ : Unit) : Bool :=
  testBadAliasingPointerRetOverwrite == true

/-- Neg 14: Narrow (`w8`/`w16`) shifts (`shl`/`shr`/`sar`) with masked count `≥ o.w.bits`
or variable `cl` leave `CF` architecturally undefined on x86-64 hardware, so branching on
`CF` (`jb` / `.unsignedLt`) MUST be rejected even on public operands! -/
private def testBadNarrowOverWidthShiftCf : Bool :=
  let pubPol := secretGprs []
  let textShl8 := encodeRawRows [
    ({ mn := .shl, w := .w8, form := .MI }, [.reg .rax, .imm 8]),
    opJcc1 .unsignedLt,
    opRet,
    opRet
  ]
  let okShl8 := match ctVerifyBytes textShl8 textBase 0 pubPol with
    | .error v => v.kind == .secretBranch .unsignedLt
    | .ok _ => false
  let textShr16 := encodeRawRows [
    ({ mn := .shr, w := .w16, form := .MI }, [.reg .rax, .imm 16]),
    opJcc1 .unsignedLt,
    opRet,
    opRet
  ]
  let okShr16 := match ctVerifyBytes textShr16 textBase 0 pubPol with
    | .error v => v.kind == .secretBranch .unsignedLt
    | .ok _ => false
  let textSar9 := encodeRawRows [
    ({ mn := .sar, w := .w8, form := .MI }, [.reg .rax, .imm 9]),
    opJcc1 .unsignedLt,
    opRet,
    opRet
  ]
  let okSar9 := match ctVerifyBytes textSar9 textBase 0 pubPol with
    | .error v => v.kind == .secretBranch .unsignedLt
    | .ok _ => false
  let textVarShl8 := encodeRawRows [
    ({ mn := .shl, w := .w8, form := .MC }, [.reg .rax]),
    opJcc1 .unsignedLt,
    opRet,
    opRet
  ]
  let okVarShl8 := match ctVerifyBytes textVarShl8 textBase 0 pubPol with
    | .error v => v.kind == .secretBranch .unsignedLt
    | .ok _ => false
  okShl8 && okShr16 && okSar9 && okVarShl8 &&
    !ctCheck textShl8 textBase 0 pubPol &&
    !ctCheck textShr16 textBase 0 pubPol &&
    !ctCheck textSar9 textBase 0 pubPol &&
    !ctCheck textVarShl8 textBase 0 pubPol

private def _guard_20 (_ : Unit) : Bool :=
  testBadNarrowOverWidthShiftCf == true


/-! ## AVX2 (`Ymm`) & AVX-512 (`Zmm`) `BLAKE2b-512` & `BlackQuartz` CT Tests -/

private def testSimdBlake2b512Ct : Bool :=
  let pol512 : Avx512CtPolicy := {
    gpr := fun _ => .pub
    zmm := fun r =>
      match r with
      | .zmm0 | .zmm1 | .zmm2 | .zmm3 | .zmm4 | .zmm5 => .secret
      | _ => .pub
    roMem := .pub
    rwMem := .secret
    requireExitZero := true
    exemptZmms := []
  }
  let blake2b512Kernel : List Avx2.Avx512.Avx512Instr := [
    -- Load secret state words from public address `[rdi + 0]` & `[rdi + 64]`
    .vmovdqu64Load .zmm0 { base := some .rdi, displacement := 0 },
    .vmovdqu64Load .zmm1 { base := some .rdi, displacement := 64 },
    -- BLAKE2b-512 G round using single-instruction `vprorqImm` 32, 24, 16, 63
    .vpaddq .zmm0 .zmm0 .zmm1,
    .vpaddq .zmm0 .zmm0 .zmm4,
    .vpxorq .zmm3 .zmm3 .zmm0,
    .vprorqImm .zmm3 .zmm3 32,
    .vpaddq .zmm2 .zmm2 .zmm3,
    .vpxorq .zmm1 .zmm1 .zmm2,
    .vprorqImm .zmm1 .zmm1 24,
    .vpaddq .zmm0 .zmm0 .zmm1,
    .vpaddq .zmm0 .zmm0 .zmm5,
    .vpxorq .zmm3 .zmm3 .zmm0,
    .vprorqImm .zmm3 .zmm3 16,
    .vpaddq .zmm2 .zmm2 .zmm3,
    .vprorqImm .zmm1 .zmm1 63,
    -- Store mixed state to public address `[rsi + 0]`
    .vmovdqu64Store { base := some .rsi, displacement := 0 } .zmm0,
    -- Explicit `vpxorq` self-zeroing wipe of all secret `zmm0..zmm5`
    .vpxorq .zmm0 .zmm0 .zmm0,
    .vpxorq .zmm1 .zmm1 .zmm1,
    .vpxorq .zmm2 .zmm2 .zmm2,
    .vpxorq .zmm3 .zmm3 .zmm3,
    .vpxorq .zmm4 .zmm4 .zmm4,
    .vpxorq .zmm5 .zmm5 .zmm5,
    .vzeroupper
  ]
  let pol256 : Avx2CtPolicy := {
    gpr := fun _ => .pub
    ymm := fun r =>
      match r with
      | .ymm0 | .ymm1 | .ymm2 | .ymm3 => .secret
      | _ => .pub
    roMem := .pub
    rwMem := .secret
    requireExitZero := true
    exemptYmms := []
  }
  let blake2b256Kernel : List Avx2.Avx2Instr := [
    .vmovdquLoad .ymm0 { base := some .rdi, displacement := 0 },
    .vpaddq .ymm0 .ymm0 .ymm1,
    .vpxor .ymm3 .ymm3 .ymm0,
    .vpsrlqImm .ymm6 .ymm3 32,
    .vpsllqImm .ymm7 .ymm3 32,
    .vpor .ymm3 .ymm6 .ymm7,
    .vmovdquStore { base := some .rsi, displacement := 0 } .ymm3,
    .vpxor .ymm0 .ymm0 .ymm0,
    .vpxor .ymm1 .ymm1 .ymm1,
    .vpxor .ymm2 .ymm2 .ymm2,
    .vpxor .ymm3 .ymm3 .ymm3,
    .vpxor .ymm6 .ymm6 .ymm6,
    .vpxor .ymm7 .ymm7 .ymm7,
    .vzeroupper
  ]
  let ok512 := (checkAvx512Ct pol512 blake2b512Kernel).isOk
  let ok256 := (checkAvx2Ct pol256 blake2b256Kernel).isOk
  -- Differential leakage trace check on two distinct secret states
  let mk512 (k : UInt64) : Avx2.Avx512.Avx512State := {
    core := Core.empty 0
    zmms := (Avx2.Avx512.ZmmRegisters.zero.set .zmm0 (Avx2.Avx512.vec512Broadcast64Word k)).set
              .zmm1 (Avx2.Avx512.vec512Broadcast64Word (k ^^^ 0xa5a5a5a5a5a5a5a5))
  }
  let traceEq := avx512RunTrace 0 blake2b512Kernel (mk512 0x1122334455667788) ==
                 avx512RunTrace 0 blake2b512Kernel (mk512 0xdeadbeefcafebabe)
  ok512 && ok256 && traceEq

private def _guard_21 (_ : Unit) : Bool :=
  testSimdBlake2b512Ct == true

private def testSimdBlackQuartzPrfCt : Bool :=
  let pol : Avx512CtPolicy := {
    gpr := fun _ => .pub
    zmm := fun r => match r with | .zmm16 | .zmm17 => .secret | _ => .pub
    roMem := .pub
    rwMem := .secret
    requireExitZero := true
  }
  -- BlackQuartz PRF/WOTS-style secret-keyed masking + domain-sep broadcast + byte shuffle + wipe
  let kernel : List Avx2.Avx512.Avx512Instr := [
    .vpbroadcastqRR .zmm18 .zmm16,
    .vpshufb .zmm19 .zmm17 .zmm18,
    .vpaddq .zmm20 .zmm19 .zmm16,
    .vprorqImm .zmm20 .zmm20 16,
    .vpxorq .zmm21 .zmm20 .zmm17,
    .vmovdqu64Store { base := some .rdi, displacement := 0 } .zmm21,
    -- Wipe all secret-tainted ZMM registers
    .vpxorq .zmm16 .zmm16 .zmm16,
    .vpxorq .zmm17 .zmm17 .zmm17,
    .vpxorq .zmm18 .zmm18 .zmm18,
    .vpxorq .zmm19 .zmm19 .zmm19,
    .vpxorq .zmm20 .zmm20 .zmm20,
    .vpxorq .zmm21 .zmm21 .zmm21,
    .vzeroupper
  ]
  (checkAvx512Ct pol kernel).isOk &&
  kernel.all isAvx512DoitOk

private def _guard_22 (_ : Unit) : Bool :=
  testSimdBlackQuartzPrfCt == true

private def testBadSimdPlantedLeaks : Bool :=
  let polIdx : Avx512CtPolicy := {
    gpr := fun r => if r == .rbx then .secret else .pub
    roMem := .pub
    rwMem := .pub
  }
  let polIdx256 : Avx2CtPolicy := {
    gpr := fun r => if r == .rbx then .secret else .pub
    roMem := .pub
    rwMem := .pub
  }
  -- 1. Secret memory index in AVX2 & AVX-512 load/broadcast
  let badIdx512 := match checkAvx512Ct polIdx
      [.vmovdqu64Load .zmm0 { base := some .rdi, index := some .rbx, scale := .eight }] with
    | .error v => match v.kind with | .secretMemAddress _ => true | _ => false
    | .ok _ => false
  let badIdx256 := match checkAvx2Ct polIdx256
      [.vmovdquLoad .ymm0 { base := some .rdi, index := some .rbx, scale := .four }] with
    | .error v => match v.kind with | .secretMemAddress _ => true | _ => false
    | .ok _ => false
  let badBcast512 := match checkAvx512Ct polIdx
      [.vpbroadcastqMem .zmm20 { base := some .rbx, displacement := 0 }] with
    | .error v => match v.kind with | .secretMemAddress _ => true | _ => false
    | .ok _ => false
  -- 2. Unzeroed secret YMM and ZMM rejected when requireExitZero = true
  let polZero256 : Avx2CtPolicy := {
    ymm := fun r => if r == .ymm9 then .secret else .pub
    roMem := .pub, rwMem := .pub, requireExitZero := true
  }
  let badUnzero256 := match checkAvx2Ct polZero256 [.vpxor .ymm9 .ymm9 .ymm0] with
    | .error v => v.kind == .unzeroedSecretYmm .ymm9
    | .ok _ => false
  let polZero512 : Avx512CtPolicy := {
    zmm := fun r => if r == .zmm25 then .secret else .pub
    roMem := .pub, rwMem := .pub, requireExitZero := true
  }
  let badUnzero512 := match checkAvx512Ct polZero512 [.vprorqImm .zmm25 .zmm25 24] with
    | .error v => v.kind == .unzeroedSecretZmm .zmm25
    | .ok _ => false
  -- 3. Self-zeroing clears taint so storing the zeroed reg leaves `rwMem = .pub`!
  let okZeroClears512 := match checkAvx512Ct polZero512 [
      .vpxorq .zmm25 .zmm25 .zmm25,
      .vmovdqu64Store { base := some .rdi, displacement := 0 } .zmm25
    ] with
    | .ok post => post.rwMem == .pub && post.zmm.getZmm .zmm25 == .pub
    | .error _ => false
  let okZeroClears256 := match checkAvx2Ct polZero256 [
      .vpxor .ymm9 .ymm9 .ymm9,
      .vmovdquStore { base := some .rdi, displacement := 0 } .ymm9
    ] with
    | .ok post => post.rwMem == .pub && post.ymm.getYmm .ymm9 == .pub
    | .error _ => false
  badIdx512 && badIdx256 && badBcast512 && badUnzero256 && badUnzero512 &&
    okZeroClears512 && okZeroClears256

private def _guard_23 (_ : Unit) : Bool :=
  testBadSimdPlantedLeaks == true

/-- Executable runner summarizing all positive and negative constant-time tests. -/
def main : IO Unit := do
  let checks : List (String × Bool) := [
    ("pos/chacha20-arx-quarter-round", testChaCha20),
    ("pos/blake3-g-mem-kernel", testBlake3G),
    ("pos/cmov-ct-select", testCmovSelect),
    ("pos/loop-spill-call", testLoopSpillCall),
    ("pos/simd-aesni-kernel", testSimdAes),
    ("pos/shift-lea-selfzero", testShiftLeaZero),
    ("neg/secret-branch", testBadSecretBranch),
    ("neg/aes-sbox-secret-index", testBadAesSboxLookup),
    ("neg/secret-div", testBadSecretDiv),
    ("neg/secret-shift-count", testBadSecretShift),
    ("neg/secret-bsr", testBadSecretBsr),
    ("neg/transitive-xmm-cmov-leak", testBadTransitiveXmmCmov),
    ("neg/stack-spill-leak", testBadStackSpillLeak),
    ("neg/partial-reg-highbyte-leak", testBadPartialRegLeak),
    ("neg/ret-addr-overwrite", testBadRetOverwrite),
    ("neg/p0-1-imul-undef-flag", testBadImulUndefFlag),
    ("neg/p0-2-bsr-zero-dst-and-flags", testBadBsrHardwareBypass),
    ("neg/p0-3-shift-rotate-flag-bypass", testBadShiftRotateFlagBypass),
    ("neg/p0-4-aliasing-ptr-ret-overwrite", testBadAliasingPointerRetOverwrite),
    ("neg/p1-7a-narrow-overwidth-shift-cf", testBadNarrowOverWidthShiftCf),
    ("pos/simd-blake2b512-ct-doit", testSimdBlake2b512Ct),
    ("pos/simd-blackquartz-prf-ct-doit", testSimdBlackQuartzPrfCt),
    ("neg/simd-planted-leaks-and-unzeroed", testBadSimdPlantedLeaks)
  ]
  for (name, ok) in checks do
    if !ok then
      throw (IO.userError s!"CtTests failed: {name}")
  IO.println s!"CtTests ok: {checks.length}/{checks.length} constant-time checks passed (8 positive crypto/SIMD/cmov/loop kernels + 15 adversarial leak/hardware-bypass rejections)"


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "X86.CtTests"
  r.check "L149" (_guard_1 ())
  r.check "L216" (_guard_2 ())
  r.check "L248" (_guard_3 ())
  r.check "L309" (_guard_4 ())
  r.check "L355" (_guard_5 ())
  r.check "L391" (_guard_6 ())
  r.check "L421" (_guard_7 ())
  r.check "L454" (_guard_8 ())
  r.check "L500" (_guard_9 ())
  r.check "L545" (_guard_10 ())
  r.check "L569" (_guard_11 ())
  r.check "L604" (_guard_12 ())
  r.check "L639" (_guard_13 ())
  r.check "L669" (_guard_14 ())
  r.check "L694" (_guard_15 ())
  r.check "L723" (_guard_16 ())
  r.check "L753" (_guard_17 ())
  r.check "L807" (_guard_18 ())
  r.check "L858" (_guard_19 ())
  r.check "L907" (_guard_20 ())
  r.check "L992" (_guard_21 ())
  r.check "L1022" (_guard_22 ())
  r.check "L1079" (_guard_23 ())
  r.finish

end IxCCTests.X86.CtTests
