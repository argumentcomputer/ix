# Certified Baseline SSE2 / 128-bit SIMD Architecture Plan for IxCC

> **Status:** Wave 5 Track E Read-Only Architecture Blueprint (based on `sb/ixcc` @ `95b95d4a9` and Wave 4 paired benchmark artifacts at `/tmp/ixcc-bench-final/out/`).
> **Scope:** Quantifies exact **scalar vs. SSE2** performance attribution on `blake3`, `aes`, and `stark-key-validate` from disassembled binaries, and specifies a minimal-TCB, end-to-end formally certified baseline **SSE2 (`x86-64-v1`)** extension across `Lam` → `Fir` → `Cfg` → `Lir` → `Xv` → `X86` → `.ix.cert` → live-silicon differential testing (`check-x86-hardware`).

---

## 1. Executive Summary & Headline Empirical Findings

Disassembly (`objdump -d`) of the Wave 4 paired binaries (`/tmp/ixcc-bench-final/out/bin/{rustc,clang-O3,gcc-O3,compcert}/*` and `/tmp/ixcc-bench-final/out/obj/ixcc-rc-opt/*`) reveals **two critical, non-obvious facts** that directly govern the Wave 5 / Wave 6 roadmap:

1. **On `blake3` (4 MiB), 100% of the current 10.7× gap vs. portable Rust (`94.46 ms` vs. `8.84 ms`) is SCALAR compiler overhead — NOT missing SSE2!**
   - Rust (`8.84 ms`) and Clang (`8.93 ms`) emit **ZERO (`0`) `%xmm` instructions inside `compress`**!
   - Rust's `compress` is a fully unrolled 7-round scalar GPR kernel (`960` instructions: `332 add`, `232 xor`, `224 rol`, `150 mov`, `0 xmm`, `0` branches). Even CompCert (`17.06 ms`, **5.54× faster** than Wave 4 IxCC) emits **`0` XMM and `0` `rol`/`ror`**.
   - Wave 4 IxCC (`blake3.o`, `0x4f1f..0x53a3`) executes **~228 dynamic instructions and ~28 taken branches per `g` call** (vs. **16 instructions and 0 branches** in Rust/Clang — a **14.2× instruction inflation**), caused by un-inlined `g` (3.67M calls), cold `.w32` (`0x7f04`) array bounds/tag/RC checks on every `st[i]!`/`st.set!`, 63-bit tagged `UInt32` masking (`movabs $0x1ffffffff` on every `add`), and 9-instruction tagged `rotr32` (even though `rol`/`ror` are already in `IxCC/X86/Table/Rows.lean`!).
   - **What SSE2 actually unlocks for `blake3`:** Once Wave 5 scalar fixes close the gap to scalar parity (`~10–14 ms`), **4-way SSE2 chunk vectorization (`Vec4U32`)** leaps **2× PAST portable scalar Rust/Clang** (`~3.8–4.8 ms` on 4 MiB, a **~20–25×** total speedup over Wave 4 IxCC), and intra-block 4-lane `Vec4U32` accelerates single-block BLAKE3 (`stark-key-validate`, Merkle nodes) by a further **~1.8–2.2×**.

2. **On `aes` (200k blocks), the 28.7× gap vs. Rust (`1,784 ms` vs. `62.08 ms`) splits sharply into BOTH scalar/allocation (~5–7×) AND true 16-lane SSE2 (~3.5–4.5×)!**
   - In Clang (`58.16 ms`), `encrypt_block` (`0x12a0..0x1cb0`, 540 insns) uses only **1 XMM op** (`movdqa`) — its ~9× edge over CompCert (`530 ms`) comes from full inlining and keeping the 16-byte state in registers/stack.
   - By contrast, Clang's `decrypt_block` + loop tail (`0x1cb0..0x2698`, 557 insns) emits **233 baseline SSE2 instructions** (`pxor:55`, `movdqa:43`, `movd:16`, `pand:15`, `por:13`, `pandn:13`, `paddb:12`, `pcmpgtb:12`, `punpcklbw:11`, `pshuflw:10`, `pshufd:9`, `packuswb:7`, `punpckldq:6`, `pshufhw:5`, `punpcklwd:4`, `pcmpeqb:1`, `pmovmskb:1`), vectorizing 16-byte `InvMixColumns` (`GF(2^8)` `xtime` across all 16 lanes in parallel), `AddRoundKey` (`pxor`), and `bytesEq16` (`pcmpeqb`+`pmovmskb`).
   - Keeping the 16-byte AES state in a single unboxed `Vec16U8` (`xmm`) register eliminates heap `ByteArray` `copyBlock` allocations AND achieves full parity with Clang/Rust (`~55–75 ms`).

3. **Pure baseline SSE2 (`x86-64-v1`) is sufficient — NO SSSE3/AVX2/AES-NI required.**
   - Every x86-64 CPU since 2003 guarantees baseline SSE2. Zero CPUID gating, zero `SIGILL` risk, and `OpMap` stays 2-constructor (`.legacy | .x0F`) with no 3-byte `0F 38` map required in Phase 1.
   - By restricting ALU/shuffle SSE2 rows to **register-only `xmm` operands** and routing **all 16-byte memory traffic exclusively through unaligned `movdqu`** (`F3 0F 6F` / `F3 0F 7F`), **zero 16-byte alignment traps (`#GP(0)`) exist anywhere in the ISA model**, eliminating alignment proof obligations while running at full 1-cycle aligned throughput on naturally aligned stack slots and arrays.

4. **Recommended Architecture:** **Dual-bank (`VReg`/`GPR` + orthogonal `XReg`/`XMM`) backend** + **Hybrid IR strategy**:
   - **Phase 1:** Explicit certified `IxCC.Simd.Vec4U32` & `IxCC.Simd.Vec16U8` value types + primitive erasure (`Lam/Erase/Simd.lean`, matching Wave 2's `Lam/Erase/Limb.lean` & `Array.lean` pattern). Pure Lean reference semantics → **0 new axioms**, **0 TCB growth in the Lean kernel**, and **0 RC/GC overhead** (`Fir.Rep.vec128` is an unboxed non-pointer value).
   - **Phase 2:** Certified 16-byte `movdqu`/`pxor`/`pcmpeqb` auto-vectorization peephole/SLP in `Lir/Opt` (checked by `Lir/Opt/Check.lean`) so unmodified scalar `ByteArray` loops also gain SSE2 speedups automatically.

---

## 2. Quantitative Scalar vs. SIMD Attribution (Disassembly Evidence)

### 2.1 Cross-Compiler Binary Census (`/tmp/ixcc-bench-final/out/bin/*`)

All peers were compiled for portable baseline x86-64 (`-O3`, zero AVX2/AVX-512/AES-NI) and timed in paired blocks on AMD Ryzen 9 7900 (CPU 2).

| Benchmark | Compiler | Median Time | vs IxCC | Hot Function(s) | Total Insns (hot/bin) | `%xmm` Insns (hot / bin) | `rol`/`ror` (hot / bin) | Primary Codegen Strategy |
|---|---|---:|---:|---|---:|---:|---:|---|
| **`blake3`** *(4 MiB)* | **IxCC** (`ixcc-rc-opt`) | **94.46 ms** | 1.00× | `blake3.o` (`g` un-inlined) | 8,441 (obj) | **0** / 0* | **0** / 0 | Un-inlined `g`, cold `.w32` (`109` checks), tagged 63-bit ops |
| | **CompCert 3.16** | **17.06 ms** | 5.54× | `compress` (loop) | 401 / 755 | **0** / 0 | **0** / 0 | Scalar GPR loop, `shr`+`shl`+`or` rotates, stack `[u32; 16]` |
| | **GCC 14 `-O3`** | **10.21 ms** | 9.25× | `compress` + `subtree` | ~380 / 712 | **12** / 143 | **32** / 32 | Scalar 7-round `rol` loop + SSE2 `cv` load / final `pxor` / `block_words` |
| | **Clang 21 `-O3`** | **8.93 ms** | 10.6× | `compress` (loop) | ~240 / 724 | **0** / 25 | **32** / 32 | Scalar 7-round `rol` loop; XMM only for 16B struct copies (`movaps`/`movups`) |
| | **Rust 1.98 `-O3`** | **8.84 ms** | 10.7× | `blake3::compress` | 960 / 68,888 | **0** / 2,799† | **224** / 227 | Fully unrolled 7-round scalar GPR (`332 add`, `232 xor`, `224 rol`, `0` branches) |
| **`aes`** *(200k blks)* | **IxCC** (`ixcc-rc-opt`) | **1,784 ms** | 1.00× | `aes.o` (`168` `.w8` checks) | ~18k (obj) | **0** / 0 | 0 / 0 | Heap `ByteArray` per block (`copyBlock`), cold `.w8` checks, tagged `UInt8` |
| | **CompCert 3.16** | **530.0 ms** | 3.37× | `main` + `mul9..14` + `xtime` | 745 (bin) | **0** / 0 | 0 / 0 | Un-inlined scalar byte helpers on stack `[u8; 16]` |
| | **GCC 14 `-O3`** | **64.50 ms** | 27.7× | `main` (all inlined) | 1,481 (bin) | **213** / 213 | 0 / 0 | Full inline + SSE2 `invMixColumns` (`pxor:46`, `movdqa:42`, `paddb:12`, `pcmpgtb:12`) |
| | **Rust 1.98 `-O3`** | **62.08 ms** | 28.7× | `aes::main` (all inlined) | 1,623 / 68,654 | **323** / 3,057† | 0 / 3 | Full inline + SSE2 `invMixColumns` (`pxor:55`, `movd:55`, `movdqa:48`, `paddb:12`) |
| | **Clang 21 `-O3`** | **58.16 ms** | 30.7× | `main` (enc: 540, dec: 557) | 1,169 / 1,255 | **237** / 237 | 0 / 0 | Scalar inlined `encrypt_block` (1 XMM) + 16-lane SSE2 `decrypt_block` (233 XMM) |
| **`stark-key-validate`** *(4k)* | **IxCC** (`ixcc-rc-opt`) | **531.3 ms** | 1.00× | `578` `.w8` + `578` `.w32` | ~58k (obj) | **0** / 0 | 0 / 0 | Scalar BLAKE3 + cold `.w8`/`.w32` wire decode + DAG sweep |
| | **CompCert 3.16** | **163.0 ms** | 3.26× | `b3_compress` + decode | 3,800 (bin) | **0** / 0 | 0 / 0 | Pure scalar C99, zero XMM, zero `rol` |
| | **Clang 21 `-O3`** | **41.61 ms** | 12.8× | `b3_compress` (237) + `main` | 4,649 (bin) | **0** (`b3`) / 133 | **32** / 32 | Scalar `b3_compress` + SSE2 16B copies/compares (`movups`/`movdqu`/`pxor`) |
| | **Rust 1.98 `-O3`** | **36.06 ms** | 14.7× | `b3_compress` (960) + `main` | 5,203 / 73,835 | **0** (`b3`) / 220‡ | **224** / 227 | Unrolled scalar `b3_compress` + SSE2 `Vec`/slice copy & eq (`movups`/`pcmpeqb`) |

*\*`ixcc-rc-opt/blake3` is dynamically linked against `ixcc_harness.c` (`3` XMM ops in glibc/harness startup, `0` in `blake3.o`); `aes` and `stark-key-validate` are standalone certified ELFs with `0` XMM ops.*
*†Rust binary totals include statically linked `libstd`.*
*‡Sum across user functions `b3_subtree` (57), `b3_compress` (0), `vk_digest_preimage` (0), `main` (163).*

### 2.2 Anatomy of IxCC's `blake3.o` Hot Path (`0x4f1f..0x53a3`)

Inspecting the emitted `g` function in `/tmp/ixcc-bench-final/out/obj/ixcc-rc-opt/blake3/blake3.o` explains the entire 10.7× gap mechanically:

```asm
; Inside Blake3Bench.g (0x4f1f..0x5116) — NOT inlined into round!
; 1. Prologue/epilogue: 5 callee-saved regs saved/restored per g call (3.67M calls on 4 MiB)
4f1f: sub $0x38, %rsp ; mov %rbx/%rbp/%r12/%r13/%r14 -> stack

; 2. Each of 4 st[i]! reads jumps out-of-line to cold .w32 block (0x512e..0x51a1):
;    16 instructions + 4 taken branches per read (bounds check, tag check, 0x7f02/0x7f04
;    ElemKind dispatch, mov 0x18(%r8,%rcx,4), lea 1(%rcx,%rcx) re-tag, test $1)
514e: cmp $0x7f02, %rdx ; je ... ; cmp $0x7f04, %rdx ; je 5197
5197: mov 0x18(%r8,%rcx,4), %ecx ; lea 0x1(%rcx,%rcx,1), %rdx ; jmp 5167 ; test $1,%dl ; jne

; 3. Each tagged UInt32 add + rotr32(16) is 14 instructions vs 2 in Rust/Clang:
4fa0: add %rdi, %rdx
4fa3: lea -0x2(%r9,%rdx,1), %rdx
4fa8: movabs $0x1ffffffff, %r9    ; 10-byte immediate mask for tagged 32-bit wrap
4fb2: and %r9, %rdx
4fb5: xor %rdx, %rcx ; or $0x1, %rcx
4fbc: mov %rcx, %r9 ; shr $0x10, %r9 ; or $0x1, %r9
4fc7: lea -0x1(%rcx), %rcx ; shl $0x10, %rcx ; lea 0x1(%rcx), %rcx
4fd3: movabs $0x1ffffffff, %r13 ; and %r13, %rcx ; or %rcx, %r9

; 4. Each of 4 st.set! writes jumps out-of-line (0x52ed..0x53a1):
;    ~22 instructions + 3 taken branches per write (including movabs $0xfffffffe00000001
;    range guard, cmpl $0, 4(%r8) RC uniqueness check, re-loading st.size between writes)
```

| Cost Component per `g` Call | IxCC Wave 4 (`blake3.o`) | Rust `-O3` (`blake3`) | Ratio | Fixed By |
|---|---:|---:|---:|---|
| Function call + prologue/epilogue | 16 insns (5 spills) | 0 insns (inlined) | ∞ | Wave 5 scalar (`Anf.Inline` / `Lir.Opt.Inline`) |
| 4 × `st[i]!` array reads | 64 insns (16 taken br) | 0 insns (in GPRs) | ∞ | Wave 5 scalar (hot `.w32` + SROA / scalarized state) |
| 4 × `st.set!` array writes | ~95 insns (12 taken br) | 0 insns (in GPRs) | ∞ | Wave 5 scalar (hot `.w32` + SROA / scalarized state) |
| 6 adds + 4 xors + 4 rotates | 53 insns (6 × `movabs`) | 16 insns (4 × `rol`) | 3.3× | Wave 5 scalar (unboxed `UInt32` + `rol`/`ror` match) |
| **Total per `g` call** | **~228 insns (~28 br)** | **16 insns (0 br)** | **14.2×** | **Wave 5 scalar closes ~100% to scalar Rust** |
| **4-way SSE2 `g4` (per block equiv.)** | — | 16 insns / block | **~0.30× of Rust** | **SSE2 Phase 1 (`Vec4U32`: 4 chunks in parallel)** |

### 2.3 Exact Attribution Breakdown (Scalar vs. SSE2)

| Benchmark | Wave 4 IxCC | Scalar Rust `-O3` | Total Gap | Gap from Scalar/Alloc/RC (Wave 5 Tracks A+B) | Gap from Missing SSE2 (Track E) | Upside *Beyond* Scalar Rust with SSE2 |
|---|---:|---:|---:|---:|---:|---|
| **`blake3` (4 MiB)** | `94.46 ms` | `8.84 ms` | **10.7×** | **~95–100%** (`94.5 → ~10–13 ms`) | **~0–5%** vs scalar Rust | **~2.0× faster than scalar Rust** (`~3.8–4.8 ms` via 4-way `Vec4U32` chunk hashing) |
| **`aes` (200k blocks)** | `1,784 ms` | `62.08 ms` | **28.7×** | **~65–75%** (`1,784 → ~190–240 ms`) | **~25–35%** (`~200 → ~55–70 ms`, 3.5× speedup via 16-lane `Vec16U8`) | Ties Clang/Rust (`~55–70 ms`), beats CompCert by **~8–9×** |
| **`stark-key-validate` (4k)** | `531.3 ms` | `36.06 ms` | **14.7×** | **~80–85%** (`531 → ~55–75 ms`) | **~15–20%** (`~65 → ~38–48 ms` via intra-block `Vec4U32` BLAKE3 + 16B `memeq`/`copy`) | Approaches Rust (`~38–48 ms`), beats CompCert by **~3.5–4×** |

---

## 3. Minimal Certified Baseline SSE2 Instruction Subset

### 3.1 Baseline SSE2 (`x86-64-v1`) vs. SSSE3 (`pshufb`)

**Design Decision: Target pure baseline SSE2 (`x86-64-v1`) exclusively in Phase 1.**

| Criterion | Baseline SSE2 (`x86-64-v1`) | Adding SSSE3 (`pshufb`, `palignr`) |
|---|---|---|
| CPU universality | **100% of x86-64 CPUs** (architectural baseline since 2003) | Requires CPUID bit `ECX.SSSE3[9]` (Intel Core 2 / AMD Bobcat+) |
| Opcode map complexity | Uses existing 2-byte `0F` map (`OpMap := .legacy \| .x0F`) | Requires new 3-byte `0F 38` / `0F 3A` maps + larger `Table.index` |
| Alignment & `.rodata` | Zero `.rodata` shuffle-mask constants needed for BLAKE3 | `pshufb` needs 16-byte `.rodata` mask constants (`[2,3,0,1,...]`) + RIP-relative addressing (currently rejected by `Decode.memory`!) |
| BLAKE3 4-way throughput | 3 ops per rotate (`psrld`+`pslld`+`por`), ~1.5 GiB/s on Zen 4 | Saves 4 ops/G-round (`rotr 16`/`8` via `pshufb`), ~15–20% faster |
| AES `InvMixColumns` | Exact same instruction set Clang 21 emitted (`58.16 ms`!) | Only marginally cleaner `ShiftRows` |
| **Verdict** | **Phase 1 target (zero TCB/ABI/CPUID friction)** | **Optional Phase 3** if RIP-relative `.rodata` loads are added |

### 3.2 Key Safety-by-Construction Invariant: Zero Alignment Faults

On x86-64, SSE2 arithmetic/shuffle instructions with a **memory operand** (`pxor xmm, m128`, `paddd xmm, m128`, `movdqa xmm, m128`) raise `#GP(0)` (`SIGSEGV`) if the effective address is not 16-byte aligned.

**Rule:**
1. Every memory-accessing 128-bit row is **exclusively `movdqu`** (`F3 0F 6F /r` load, `F3 0F 7F /r` store), which has **no alignment requirement** on x86-64 and runs at full 1-cycle aligned latency on Zen 4 / Skylake+ whenever the address is naturally aligned.
2. Every SSE2 ALU, shift, compare, unpack, and shuffle row accepts **`xmmReg`-only operands** (no `m128` memory slot in `desc o`).
3. `movdqa` (`66 0F 6F /r`) is restricted to **register-to-register** (`xmm, xmm`) moves (enabling zero-latency register renaming in hardware with zero alignment fault).

**Consequence:** Every SSE2 instruction row has `safe := fun _ => true`, touches **zero EFLAGS** (`flagsIn := []`, `flagsOut := unchanged`), and can fault **only** via standard byte-range permission checks (`Memory.rangeAllowed readable/writable addr 16`) — reusing `X86/ByteAgree.lean`'s exact fault/frame machinery!

### 3.3 Exact Opcode, Prefix, ModRM & Length Table (Phase 1a + Phase 1b)

To support `66`, `F2`, and `F3` mandatory prefixes cleanly, replace `p66 : Bool` in `IxCC/X86/Table/Op.lean` (`EncDesc`) with:

```lean
inductive LegacyPrefix where
  | none | p66 | pF2 | pF3
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited
```

#### Phase 1a Core Subset (15 rows — Complete 4-way & Intra-block BLAKE3 + 16B Copy/XOR)

| # | Mnemonic | OpEn | Mandatory Prefix | Map | Opcode | ModRM | REX.W | Imm | Slots (Width / Kind / Role) | Max Len | Semantics (`BitVec 128` / `Word`) |
|---:|---|---|---|---|---|---|---|---|---|---:|---|
| 1 | `movdqu` (load) | `RM` | `F3` | `0F` | `6F` | `/r` | `0` | — | `[xmmReg .w128 .write, mem .w128 .read]` | 10 B | `dst := mem.read128(addr)` |
| 2 | `movdqu` (store) | `MR` | `F3` | `0F` | `7F` | `/r` | `0` | — | `[mem .w128 .write, xmmReg .w128 .read]` | 10 B | `mem.write128(addr, src)` |
| 3 | `movdqa` (copy) | `RM` | `66` | `0F` | `6F` | `/r` | `0` | — | `[xmmReg .w128 .write, xmmReg .w128 .read]` | 5 B | `dst := src` (reg-reg only) |
| 4 | `movd` (to XMM) | `RM` | `66` | `0F` | `6E` | `/r` | `0` | — | `[xmmReg .w128 .write, gpr .w32 .read]` | 5 B | `dst := zeroExt128(src[31:0])` |
| 5 | `movd` (from XMM) | `MR` | `66` | `0F` | `7E` | `/r` | `0` | — | `[gpr .w32 .write, xmmReg .w128 .read]` | 5 B | `dst := zeroExt64(src[31:0])` |
| 6 | `movq` (to XMM) | `RM` | `66` | `0F` | `6E` | `/r` | `1` | — | `[xmmReg .w128 .write, gpr .w64 .read]` | 5 B | `dst := zeroExt128(src[63:0])` |
| 7 | `movq` (from XMM) | `MR` | `66` | `0F` | `7E` | `/r` | `1` | — | `[gpr .w64 .write, xmmReg .w128 .read]` | 5 B | `dst := src[63:0]` |
| 8 | `pxor` | `RM` | `66` | `0F` | `EF` | `/r` | `0` | — | `[xmmReg .w128 .readWrite, xmmReg .w128 .read]` | 5 B | `dst := dst ^^^ src` (also zero-idiom) |
| 9 | `por` | `RM` | `66` | `0F` | `EB` | `/r` | `0` | — | `[xmmReg .w128 .readWrite, xmmReg .w128 .read]` | 5 B | `dst := dst \|\|\| src` |
| 10 | `pand` | `RM` | `66` | `0F` | `DB` | `/r` | `0` | — | `[xmmReg .w128 .readWrite, xmmReg .w128 .read]` | 5 B | `dst := dst &&& src` |
| 11 | `pandn` | `RM` | `66` | `0F` | `DF` | `/r` | `0` | — | `[xmmReg .w128 .readWrite, xmmReg .w128 .read]` | 5 B | `dst := (~~~dst) &&& src` |
| 12 | `paddd` | `RM` | `66` | `0F` | `FE` | `/r` | `0` | — | `[xmmReg .w128 .readWrite, xmmReg .w128 .read]` | 5 B | 4 × `u32` wrapping add |
| 13 | `psubd` | `RM` | `66` | `0F` | `FA` | `/r` | `0` | — | `[xmmReg .w128 .readWrite, xmmReg .w128 .read]` | 5 B | 4 × `u32` wrapping sub |
| 14 | `pslld` (imm8) | `MI8` | `66` | `0F` | `72` | `/6` | `0` | `imm8` | `[xmmReg .w128 .readWrite, imm8 .w8 .read]` | 6 B | 4 × `u32` logical shift left (`c ≥ 32 ⇒ 0`) |
| 15 | `psrld` (imm8) | `MI8` | `66` | `0F` | `72` | `/2` | `0` | `imm8` | `[xmmReg .w128 .readWrite, imm8 .w8 .read]` | 6 B | 4 × `u32` logical shift right (`c ≥ 32 ⇒ 0`) |
| 16 | `pshufd` | `RMI8` | `66` | `0F` | `70` | `/r` | `0` | `imm8` | `[xmmReg .w128 .write, xmmReg .w128 .read, imm8 .w8 .read]` | 6 B | 4 × `u32` lane permute (`dst[i] := src[(imm >> 2i) & 3]`) |

*Note on `pslld`/`psrld`: Intel SDM Vol. 2 specifies that unlike GPR shifts (which mask count mod 32), SSE2 `pslld`/`psrld` saturate: if `imm8 ≥ 32`, every 32-bit lane becomes `0`. The Lean semantics MUST model `if imm.toNat ≥ 32 then 0 else ...` so `check-x86-hardware` matches silicon on all `0..255` immediates.*

#### Phase 1b Extensions (11 rows — 4×4 BLAKE3 Transpose, Full 16-Lane AES, `memeq`/`memchr`)

| # | Mnemonic | OpEn | Prefix | Map | Opcode | ModRM | REX.W | Imm | Slots | Max Len | Purpose |
|---:|---|---|---|---|---|---|---|---|---|---:|---|
| 17 | `punpckldq` | `RM` | `66` | `0F` | `62` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 4×4 `u32` transpose (4-way BLAKE3) |
| 18 | `punpckhdq` | `RM` | `66` | `0F` | `6A` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 4×4 `u32` transpose (4-way BLAKE3) |
| 19 | `punpcklqdq` | `RM` | `66` | `0F` | `6C` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 4×4 `u32` transpose & 2×64-bit pack |
| 20 | `punpckhqdq` | `RM` | `66` | `0F` | `6D` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 4×4 `u32` transpose |
| 21 | `paddb` | `RM` | `66` | `0F` | `FC` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 16×`u8` add (AES `xtime`: `a + a = a << 1`) |
| 22 | `pcmpeqb` | `RM` | `66` | `0F` | `74` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 16×`u8` eq mask (`0xFF`/`0x00`) — `memeq`/`memchr` |
| 23 | `pcmpgtb` | `RM` | `66` | `0F` | `64` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | 16×`i8` signed `>` mask (AES `xtime` MSB check: `0 > a`) |
| 24 | `pmovmskb` | `RM` | `66` | `0F` | `D7` | `/r` | `0` | — | `[gprW32, xmmR]` | 5 B | Extract 16 sign bits into 32-bit GPR (`bytesEq16`, `memchr`) |
| 25 | `punpcklbw` | `RM` | `66` | `0F` | `60` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | AES `ShiftRows` / `InvMixColumns` byte interleave |
| 26 | `punpckhbw` | `RM` | `66` | `0F` | `68` | `/r` | `0` | — | `[xmmRW, xmmR]` | 5 B | AES byte interleave |
| 27 | `pshuflw` | `RMI8` | `F2` | `0F` | `70` | `/r` | `0` | `imm8` | `[xmmW, xmmR, imm8]` | 6 B | Low 4×`u16` shuffle (AES / `rotr16` helper) |
| 28 | `pshufhw` | `RMI8` | `F3` | `0F` | `70` | `/r` | `0` | `imm8` | `[xmmW, xmmR, imm8]` | 6 B | High 4×`u16` shuffle (AES / `rotr16` helper) |

*Note on `Table.index` collision safety:*
- Every SSE2 row uses `map = .x0F` with `prefix ∈ {.p66, .pF2, .pF3}` and `opcode ∈ {0x60..0x7F, 0xD7, 0xDB, 0xDF, 0xEB, 0xEF, 0xFA, 0xFC, 0xFE}`.
- Existing scalar `.x0F` rows in `X86/Table/Rows.lean` occupy `0x80..0x8F` (`jcc`), `0x90..0x9F` (`setcc`), `0x40..0x4F` (`cmovcc`), `0xAF` (`imul`), `0xB6/0xB7` (`movzx`), `0xBE/0xBF` (`movsx`), `0xBD` (`bsr`), `0xC8..0xCF` (`bswap`).
- **Zero opcode collisions** exist with any scalar row; `table_injective`, `table_reachable`, `table_shaped`, and `table_bounded` (`maxLength ≤ 11 ≤ 15`) continue to prove automatically by `decide`!
- In `Decode.one`, recognizing `0x66`, `0xF2`, and `0xF3` as mutually exclusive single mandatory prefixes (`LegacyPrefix`) also guarantees zero ambiguity because no existing `.legacy` opcode in `Op.rows` is `0xF2` or `0xF3` (checked automatically by `Table.opcodeClear`).

---

## 4. Machine State & Proof-Surface Isolation (`X86` Layer)

### 4.1 Extending `X86/Types.lean` and `X86/State.lean`

```lean
-- X86/Types.lean
inductive XMM where
  | xmm0 | xmm1 | xmm2 | xmm3 | xmm4 | xmm5 | xmm6 | xmm7
  | xmm8 | xmm9 | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

abbrev Vec128 := BitVec 128

-- Width gains .w128 (bits := 128, bytes := 16) OR keep scalar Width untouched
-- and add inductive SlotWidth | scalar (w : Width) | vec128 to avoid touching
-- Width case splits in Lir/Xv scalar proofs!
```

> **Critical Proof-Churn Minimization Trick:**
> Do **NOT** add `.w128` to `X86.Width`! `Width` is pattern-matched across ~40 scalar lemmas in `Lir`, `Xv`, and `X86` (e.g., `Width.mask : Width → UInt64`, `Width.truncate`, `Core.writeReg`).
> Instead, keep `X86.Width` strictly 4-constructor (`w8 | w16 | w32 | w64`), and introduce:
> - `inductive RegBank | gpr | xmm`
> - `inductive RegVal | word (w : Word) | vec (v : Vec128)` (ONLY inside `X86/Table/{Op,Rows,Exec}.lean`!)
> - `inductive SlotWidth | scalar (w : Width) | vec128` (with `SlotWidth.bytes : SlotWidth → Nat`, returning `16` for `.vec128`).

In `X86/State.lean`:
```lean
abbrev XMMRegisters := XMM → Vec128

structure Core where
  registers : Registers
  memory : Memory
  xmms : XMMRegisters := fun _ => 0  -- default preserves existing record literals!
```

Add `Memory.read128?` and `Memory.write128?` using the exact same `Memory.rangeAllowed` over `16` bytes:
- `readLittle128 (memory : Memory) (address : Word) : Vec128` (16-byte little-endian fold into `BitVec 128`, or two `read64` combined: `lo.toBitVec ++ hi.toBitVec` — wait: combining two `readLittle 8` calls lets `read128_withPerms` and `write128_frame` be **5-line corollaries** of the already-proved `readLittle`/`writeLittle` lemmas in `ByteAgree.lean`!).
- `Core.applyIntrinsicResult` clobbers `xmms` via a new `clobberXmm : XMM → Vec128` field (matching System V AMD64 ABI where all 16 XMM registers are caller-saved).
- `Core.calleeSavedSnapshot` is **100% unchanged** (`rbx, rbp, r12, r13, r14, r15`).
- In `X86/Basic.lean`: `Form.simd` already exists as a constructor of `Form` (line 210)! Add `Form.InV1 : Form → Prop` (allowing `.simd` alongside `InV0`), keeping `Form.InV0` for pure-scalar programs or updating `InV0` cleanly (only `X86/Basic.lean` and two examples in `EvalExamples.lean` reference `InV0`).

### 4.2 Extending `X86/Table/{Op,Rows,Exec,Index}` and `Encode`/`Decode`

- `X86.Arg` gains `| xmm (register : XMM)`.
- `X86.ArgKind` gains `| xmm`.
- `Encode.Fields` gains `reg : Option RegCode` (a unified 4-bit register index `0..15` with `gprCode`/`xmmCode` — because x86-64 ModRM.reg, ModRM.rm, REX.R, and REX.B encode `xmm0..xmm15` with the **exact same 4-bit encoding** as `rax..r15`!).
- `Decode.modrmFields` and `Decode.rmOperand` consult the row's slot kinds (`Slot.isXmm`) to decode 4-bit register indices as `.xmm` vs. `.reg`!
- **Result for E1 (`EncodeForms.lean`, `EncodeRegisters.lean`, `EncodeExecution.lean`):** Because encoding/decoding is already completely table-driven per `OpEn` class (`RM`, `MR`, `MI8`, `RMI8`), proving round-trip decoding for `LegacyPrefix` + `.xmm` operands requires **~120 LOC** total across `EncodeForms.lean` / `EncodeRegisters.lean`, and automatically covers **all 28 SSE2 rows** at once!
- **Result for `DecodeFast.lean`:** `KeyBST` is constructed generically from `Table.index`, so `Table.lookupFast_eq` and `Decode.oneFast_eq` continue to hold with **zero structural changes** (only bumping `Table.key` prefix radix from `2` to `4`).

---

## 5. IR & Surface Abstraction Options (Honest Comparison)

### Option 1: Explicit Certified `Vec4U32` / `Vec16U8` Primitives + Erasure
- **Surface API (Pure Lean library `IxCC/Simd/Vec128.lean`):**
  ```lean
  structure Vec4U32 where
    w0 : UInt32; w1 : UInt32; w2 : UInt32; w3 : UInt32
  structure Vec16U8 where
    lo : UInt64; hi : UInt64   -- or 16 UInt8s; pure total Lean ops!
  ```
  Operations (`Vec4U32.add`, `xor`, `or`, `and`, `andnot`, `shlImm`, `shrImm`, `rotrImm`, `shuffle`, `splat`, `ofUInt32s`, `getLane`, `loadByteArrayLE`, `storeByteArrayLE`, `loadArrayU32`, `storeArrayU32`, `transpose4x4`; and `Vec16U8.add`, `xor`, `and`, `andnot`, `or`, `cmpeq`, `cmpgt`, `movemask`, `loadByteArray`, `storeByteArray`) are **ordinary total Lean definitions**!
- **Equivalence Proofs (User / Library Level, ZERO TCB):**
  - Just as `Ix.Cert.MultiStark.Blake3Parity` proves `CertiFri.P3.blake3 = Blake3.Pure.digest` in Lean's kernel, `blake3_sse2_4way_eq_pure` and `aes_sse2_eq_pure` are ordinary Lean theorems with **0 custom axioms**.
- **Compiler Erasure (`Lam/Erase/Simd.lean`):**
  - Follows the exact proven pattern of `IxCC/Lam/Erase/Limb.lean` (Wave 2 `BigNat.LimbOps`) and `IxCC/Lam/Erase/Array.lean`:
    - Pin `IxCC.Simd.Vec4U32` / `Vec16U8` ops via `SimdPins` (role-bound constants in `Src.Table`).
    - Erase pinned ops to `Lam.Prim.simd (op : Src.SimdOp)` inside `Lam/Syntax.lean`.
    - Grounding proof (`IxCCGrounding/SimdBridge.lean`, analogous to `LimbWord.lean`) proves each `SimdOp`'s operational `Lam.Prim` semantics equals the Lean reference definition!
- **Pros:**
  - Unlocks **true 4-way chunk BLAKE3** (impossible for any auto-vectorizer — not even Clang 21 / Rust 1.98 auto-vectorizes 4-way BLAKE3!).
  - Unlocks **16-lane AES**, **STARK/FRI Goldilocks/BabyBear NTT**, and **batch Merkle hashing** in Ix!
  - Deterministic, predictable codegen, minimal proof complexity (~1/4 the proof cost of certified SLP).
- **Cons:**
  - Benchmarks/libraries must opt in to `Vec4U32`/`Vec16U8` (though standard `ByteArray.copySlice`/`beq` can wrap `Vec16U8` transparently inside the runtime library!).

### Option 2: Auto-Vectorization (SLP / Loop Vectorization) in `Lir/Opt`
- **Mechanism:** Pattern-match 4× independent 32-bit ops or 16× contiguous `ByteArray` byte ops in `Lir/Opt/Vectorize.lean`, emit `Lir.VecStmt`, and prove equivalence in `Lir/Opt/Check.lean` (`Sym.lean`).
- **Pros:** Accelerates unmodified scalar source (`Aes.lean`, `Blake3.lean`, `StarkKeyValidate.lean`).
- **Cons:**
  - **Cannot achieve 4-way BLAKE3** (requires algorithmic restructuring across 4 independent 1 KiB chunks).
  - Requires proving memory non-aliasing and bounds-check hoisting before vectorizing `ByteArray` loops.
  - High symbolic-execution proof burden in `Lir/Opt/Check.lean` for general SLP lane packing/unpacking (`~1,500–2,500` LOC of intricate `Sym.lean` / `Lir/Proof/Opt/Sim.lean` proofs).

### Option 3 (RECOMMENDED): Hybrid — Explicit Certified Primitives (Phase 1) + Targeted 16B `Lir/Opt` Peephole/SLP (Phase 2)

| Dimension | Option 1 (Explicit) | Option 2 (Auto-Vec Only) | **Option 3 (Hybrid — Recommended)** |
|---|---|---|---|
| Unlocks 4-way BLAKE3 (~4 ms, 2× faster than scalar Rust) | **YES** | **NO** | **YES (Phase 1)** |
| Unlocks 16-lane AES (~58 ms, ties Clang/Rust) | **YES** | Partial (only after SROA + unrolling) | **YES (Phase 1 explicit + Phase 2 scalar `addRoundKey`/`bytesEq16`)** |
| Accelerates unmodified `ByteArray` loops (`memeq`/`memcpy`/`xor`) | Only via stdlib | **YES** | **YES (Phase 2)** |
| Proof complexity & TCB risk | **Low–Medium** (follows `LimbOps` blueprint) | **High** (aliasing + SLP replay) | **Staged**: Phase 1 ships fast & clean; Phase 2 builds on proven backend |

---

## 6. Dual-Bank Backend, Register Allocation, ABI & RC Interaction

### 6.1 Dual-Bank `Lir` / `Xv` / `Xl` Design (Zero Scalar Proof Churn!)

The single highest-leverage design choice in the backend is **keeping GPR and XMM in orthogonal register banks** rather than changing `Lir.Env`'s codomain from `Word` to a sum type `Word ⊕ Vec128`:

| Layer | Existing Scalar Bank (UNCHANGED) | New Vector Bank (ORTHOGONAL) |
|---|---|---|
| **`Fir.Rep`** | `.obj \| .tobj \| .word \| .erased` | `+ .vec128` (pure unboxed 128-bit value, non-pointer) |
| **`Lir` registers** | `VReg := Nat`, `Env.gpr : HashMap VReg Word` | `XReg := Nat`, `Env.xmm : HashMap XReg Vec128` |
| **`Lir.Stmt`** | `.assign`, `.limb`, `.store`, `.call` | `+ .vassign (x : XReg) (r : VecRhs)` (load128, bin128, shuf128, shiftImm128, ofGpr32/64)<br>`+ .vstore (m : Addr) (x : XReg)`<br>`+ .vextract (d : VReg) (op : VecExtractOp) (x : XReg)` (`movd`, `movq`, `pmovmskb`) |
| **`Xv.Loc`** | `.reg GPR \| .slot Nat \| .inArg Nat \| .outArg Nat` | `+ .xreg XMM \| .xslot Nat` (16-byte stack spill slot) |
| **`Xv.Inst`** | `.op`, `.fused`, `.move`, `.zero`, `.call` | Reuses `.op` (table-driven!) + `.xmove (dst src : XLoc)` + `.xzero (x : XLoc)` (`pxor x, x`) |
| **`Xv.Alloc`** | Existing 14-GPR `LinearScan` (`GPR`) | Independent 16-XMM `XmmLinearScan` (`xmm0..xmm15`, all caller-saved!) |
| **`Xv.Validate`** | Existing `AState` / `Tracked` for `VReg → Loc` | Parallel `XState` / `XTracked` for `XReg → XLoc` inside the same single-pass walk |

**Why Dual-Bank is vastly superior to a unified `Val` sum type:**
- Every existing scalar theorem in `Lir/Proof`, `Lir/Opt/Proof`, `Xv/Select/Proof`, `Xv/Validate/Proof`, and `Xv/Stacking/Proof` sees the exact same `VReg → Word` map and stays **95%+ untouched**!
- There is **zero possibility** of the allocator placing a 128-bit vector in a 64-bit GPR or an 8-byte stack slot — bank separation is enforced **by Lean's type system**!

### 6.2 Register Allocation (`xmm0..xmm15`) & System V AMD64 Calling Convention

1. **All 16 XMM registers (`xmm0..xmm15`) are allocatable and caller-saved** under the System V AMD64 ABI:
   - **Zero callee-saved spills** in any prologue/epilogue!
   - **Zero reserved registers** (no `rsp`, `rbp`, or `r15` equivalent in the XMM file).
   - **Zero implicit fixed-register instructions** (no `rax`/`rdx` `mul`/`div` or `cl` shift constraints).
   - **Zero 8/16-bit partial-register writes** (every SSE2 instruction writes the full 128 bits of its destination `xmm`).
   - Consequently, `XmmLinearScan` is ~180 LOC (less than 1/4 of `LinearScan.lean`), and its validator `Xv/Validate/XmmCheck.lean` is ~150 LOC!
2. **RC Runtime Call Preservation Win:**
   - Look at `Xv/Alloc/State.lean:130` (`rcSavedRegs := [.r8, .r9, .r10]`) and `Xv/XlSemantics.lean:55` (`Env.clobbers`).
   - Because IxCC's internal RC runtime helpers (`rc_marker_inc1`, `rc_marker_dec`, `rc_publish_*`, `array_grow`, etc.) execute **zero XMM instructions**, `Env.xmmClobbers` for RC helpers can be **provably empty (`[]`)**!
   - Live `xmm` values survive inline RC checks and slow-path RC calls without spilling; only user functions that actually write XMM registers (or external C calls) clobber `xmm0..xmm15`.
3. **Staged Calling Convention:**
   - **Phase 1a (Function-Local `Vec128`):** `Vec128` values live in SSA registers / `xslot`s within a function (all `Vec4U32`/`Vec16U8` ops are inlined by `Anf.Inline`; helper functions taking/returning `Vec4U32` are inlined or pass via memory/`Array`). **Zero changes to `Lir.Conv`, `Xl.argLoc`, `Xl.paramLoc`, or `Xv/Stacking/Wrapper.lean`!**
   - **Phase 1b (Cross-Call `xmm0..xmm7`):** Extend `Lir.Conv` with 8 XMM argument registers (`xmm0..xmm7`) and 2 XMM result registers (`xmm0, xmm1`), matching System V AMD64 ABI verbatim, so non-inlined SIMD functions (e.g., `compress4x`) pass vectors in registers with zero memory round-trips.

### 6.3 16-Byte Stack Alignment & Spill Slots (`Xv/Stacking/Frame.lean`)

`Xv/Stacking/Frame.lean` **already maintains 16-byte stack alignment** (`align16_8`, lines 167–175):
- On function entry, `rsp % 16 == 8` (`SysV.functionEntryAligned`).
- Whenever `size > 0`, `expectedSize` rounds up via `align16_8` so `(size + 8) % 16 == 0`, guaranteeing **`rsp % 16 == 0` throughout the entire function body**!
- Frame layout extension:
  ```text
  [rsp, rsp + 8·outArgs)                     outgoing stack arguments (8B each)
  [8·outArgs .. xslotBase)                   8B scalar spill slots & callee-saved GPR saves
  [alignUp(xslotBase, 16) .. size)           16B XMM spill slots (xslot i at 16B-aligned offset)
  [rsp + size]                               return address (8B)
  ```
- Extend `FrameLayout` with `xslotOff : List Nat`, checked by `xcellOk l o := o % 16 == 0 && 8 * l.outArgs ≤ o && o + 16 ≤ l.size` + disjointness from `slotOff` and `saveOff` (all `slotOff`/`saveOff` strictly below `xslotOff.head`, preserving linear `O(n)` `ascending` verification!).
- Emit `movdqu [rsp + o], xmm` / `movdqu xmm, [rsp + o]` for spills/reloads: hits the fast aligned path in hardware (since `rsp % 16 == 0` and `o % 16 == 0`) while keeping the formal semantics 100% free of alignment-fault preconditions!

### 6.4 Garbage Collection / Reference Counting Interaction

- `Vec4U32` and `Vec16U8` have representation `Fir.Rep.vec128` — **pure unboxed 128-bit bitvectors, never heap pointers, never 63-bit tagged**.
- In `Own` / `Cfg/Rc`: `.vec128` has ownership kind `.scalar` (same as `.word` / `.erased`) → **zero `rc_inc`, zero `rc_dec`, zero `takeUnique`, zero heap allocation**.
- In `Array.load128` / `Array.store128` (loading/storing a `Vec4U32` or `Vec16U8` from/to a `ByteArray` `.w8` or `Array UInt32` `.w32` at byte offset `off`):
  - Single bounds check `off + 16 ≤ arr.byteLen` (and single RC uniqueness check `arr.rc == 0` on `store128`) replaces **16 separate byte checks** (AES) or **4 separate word checks** (BLAKE3)!
  - Once checked, emits a single `movdqu xmm, [arr + 0x18 + off]` or `movdqu [arr + 0x18 + off], xmm`.

---

## 7. File-by-File Change Map, Proof Obligations & TCB Impact

### 7.1 TCB & Certification Boundary Analysis

| Trust / Verification Layer | Impact of SSE2 Extension | TCB Growth? |
|---|---|---|
| **Lean Kernel & `check-build-graph`** | `0 sorry`, `0 custom axioms`, `0 native_decide`, `0 foreign symbols` preserved strictly | **ZERO** |
| **Grounding (`IxCCGrounding`)** | New `SimdBridge.lean` proves `Lam.Prim.simd` agrees with pure Lean `IxCC.Simd.*` definitions | **ZERO** (proved in Lean) |
| **Instruction Semantics (`X86/Table/Rows.lean`)** | +16 rows (Phase 1a) / +12 rows (Phase 1b) added to the trusted ISA spec table, **cross-checked on real silicon** by `check-x86-hardware` | **+~280 LOC** of declarative ISA semantics (tested against live CPU!) |
| **Encoder/Decoder (`X86/Encode`, `X86/Decode`)** | `LegacyPrefix` + `.xmm` operands; E1 round-trip proved in Lean (`EncodeForms.lean`); `table_injective`/`reachable`/`shaped`/`bounded` by `decide` | **ZERO** (fully proved) |
| **Stream & ELF Cert (`X86/Stream*`, `X86/Exe/Cert`)** | `.ix.cert` v1 trailer format (`IXCERT\0\1`) is **100% UNCHANGED**! `Recheck` certificate JSON adds optional `xalloc` + `xslotOff` fields | **ZERO** |
| **`IxCCCorrect/VerifySoundShipped.lean`** | Top-level theorem statement (`Tier1 ∧ Tier2 ∧ LayoutIs ∧ MetricsMatch`) is **100% UNCHANGED**! | **ZERO** |
| **Fences (`IxCCTests/Fences/*`)** | `VerifySoundShipped`, `ExeCert`, `RcPromotion` fences continue to pass with zero axiom additions | **ZERO** |
| **Live Silicon Oracle (`check-x86-hardware`)** | Extend `hw_diff_harness.c` + `CheckX86Hardware.lean` to load/compare `xmm0..xmm15` on host Ryzen 9 7900 | Test oracle only (not in compiler TCB) |

### 7.2 Exact File-by-File Engineering Map

| Phase | Layer | Exact Files Touched / Added | Concrete Change & Proof Obligation | Est. LOC |
|---|---|---|---|---:|
| **P0** | **X86 ISA Core** | `IxCC/IxCC/X86/Types.lean`<br>`IxCC/IxCC/X86/State.lean`<br>`IxCC/IxCC/X86/Basic.lean` | Add `XMM`, `Vec128 := BitVec 128`, `XMMRegisters`, `Core.xmms := fun _ => 0`, `Memory.read128?`/`write128?`, `Form.InV1`. | ~180 |
| **P0** | **X86 Table** | `IxCC/IxCC/X86/Table/Op.lean`<br>`IxCC/IxCC/X86/Table/Rows.lean`<br>`IxCC/IxCC/X86/Table/Exec.lean`<br>`IxCC/IxCC/X86/Table/Index.lean`<br>`IxCC/IxCC/X86/Table/Safe.lean` | Replace `p66 : Bool` with `LegacyPrefix`; add `SlotWidth`, `Arg.xmm`, `ArgKind.xmm`, `RegVal`; add 16 (Phase 1a) + 12 (Phase 1b) SSE2 rows; prove `safe_ok` for each; `table_{injective,reachable,shaped,bounded}` by `decide`. | ~480 |
| **P0** | **X86 Encode / Decode** | `IxCC/IxCC/X86/Encode.lean`<br>`IxCC/IxCC/X86/Decode.lean`<br>`IxCC/IxCC/X86/DecodeFast.lean`<br>`IxCC/IxCC/X86/EncodeForms.lean`<br>`IxCC/IxCC/X86/EncodeRegisters.lean`<br>`IxCC/IxCC/X86/EncodeLength.lean` | Emit/parse `LegacyPrefix` (`66`/`F2`/`F3`) and `.xmm` ModRM/REX.R/REX.B fields; prove E1 round-trip (`row_decode`) and length bounds for all SSE2 rows. | ~320 |
| **P0** | **X86 Proofs** | `IxCC/IxCC/X86/Eval.lean`<br>`IxCC/IxCC/X86/ByteEval.lean`<br>`IxCC/IxCC/X86/ByteAgree.lean`<br>`IxCC/IxCC/X86/StreamMemory.lean`<br>`IxCC/IxCC/X86/StreamEffects.lean`<br>`IxCC/IxCC/X86/Layout/Proof/{Rows,Linearize}.lean`<br>`IxCC/IxCC/X86/WordRegionExecution.lean` | Propagate `xmms` field in `Core` equivalence relations (`LRel`, `StreamMemory`, `Frame`); prove `read128_withPerms`, `write128_withPerms`, `write128_frame` as corollaries of `readLittle`/`writeLittle`. | ~280 |
| **P0** | **Hardware Oracle** | `IxCC/fixtures/x86/hw_diff_harness.c`<br>`IxCC/IxCCTests/Scripts/CheckX86Hardware.lean` | Add `in_xmm[16][16]` / `out_xmm[16][16]` (`movups` load/save in trampoline); add randomized + edge-case vectors for all 28 SSE2 rows (including `xmm0..xmm15`, REX.R/B, `pslld`/`psrld` count `0, 1, 7, 16, 31, 32, 255`, `pshufd` masks, `pandn` operand order, `pcmpgtb` signed edge `0x7F`/`0x80`, unaligned `movdqu`, fault boundaries). | ~300 |
| **P1a** | **Dual-Bank LIR** | `IxCC/IxCC/Lir/Syntax.lean`<br>`IxCC/IxCC/Lir/Semantics.lean`<br>`IxCC/IxCC/Lir/WellFormed.lean`<br>`IxCC/IxCC/Lir/Opt/{Sym,Check}.lean`<br>`IxCC/IxCC/Lir/Proof/*` | Add `XReg`, `VecRhs`, `VecExtractOp`, `Stmt.{vassign,vstore,vextract}`, `Env.xmm`; preserve identity pass-through in `Lir/Opt/Check.lean` (Phase 1a keeps vector ops opaque to scalar opts; Phase 2 adds symbolic vector rules). | ~450 |
| **P1a** | **Xv Select + Alloc + Validate + Stacking** | `IxCC/IxCC/Xv/{Syntax,Slots,Operands,Semantics,XlSemantics}.lean`<br>`IxCC/IxCC/Xv/Select/{Rules,Proof/*}.lean`<br>`IxCC/IxCC/Xv/Alloc/{XmmScan,Apply,Output}.lean`<br>`IxCC/IxCC/Xv/Validate/{Check,XmmCheck,Proof/*}.lean`<br>`IxCC/IxCC/Xv/Stacking/{Frame,Emit,Proof/*}.lean` | Lower `VecRhs`/`vstore`/`vextract` to SSE2 table rows (`Select`); add orthogonal 16-XMM linear scan (`Alloc/XmmScan`); validate XMM allocations (`Validate/XmmCheck` + soundness proof); add 16B `xslotOff` to `FrameLayout` + `movdqu` spills (`Stacking`). | ~1,450 |
| **P1a** | **Frontend, Erasure & Grounding** | `IxCC/IxCC/Simd/Vec128.lean` *(new pure Lean lib)*<br>`IxCC/IxCC/Src/SimdOp.lean` *(new)*<br>`IxCC/IxCC/Lam/{Syntax,Erase/Simd}.lean`<br>`IxCC/IxCC/Fir/{Syntax,Rep,Lower}.lean`<br>`IxCC/IxCC/Cfg/Rc/ArrayInline.lean`<br>`IxCC/IxCC/Rt/Lower.lean`<br>`IxCC/IxCCGrounding/SimdBridge.lean` *(new)* | Define pure Lean `Vec4U32`/`Vec16U8`; pin & erase ops to `Lam.Prim.simd`; add `Fir.Rep.vec128` (zero RC); lower `load128`/`store128` with fused single bounds+RC check on `.w8`/`.w32` arrays; prove `SimdBridge` grounding theorem. | ~950 |
| **P1b** | **Cross-Call XMM ABI + AES/Transpose** | `IxCC/IxCC/Lir/Operands.lean`<br>`IxCC/IxCC/Xv/{XlSemantics,Stacking/Wrapper}.lean` + 12 Phase 1b rows | Add `xmm0..xmm7` internal argument / `xmm0..xmm1` return locations; add 12 transpose/byte/AES SSE2 rows + `Vec16U8` ops. | ~550 |
| **P2** | **Certified 16B Auto-Vec in `Lir/Opt`** | `IxCC/IxCC/Lir/Opt/Vectorize16.lean` *(new)*<br>`IxCC/IxCC/Lir/Opt/{Sym,Check}.lean`<br>`IxCC/IxCC/Lir/Proof/Opt/Sim.lean` | Pattern-match unrolled 16-byte `ByteArray` load/xor/eq/store sequences (`aes` `addRoundKey`/`bytesEq16`/`copyBlock`, `blake3` `blockWords`); certify in `Lir/Opt/Check.lean` by expanding 16-byte `SymVec` into 16 byte-level `MemFact`s. | ~900 |

**Total Estimated Effort:**
- **Phase 0 (Certified SSE2 ISA + Live Silicon Oracle):** ~1,560 LOC (~1 wave, 2 parallel agents: ISA/Table/Encode + Proofs/Hardware Oracle).
- **Phase 1a (Dual-Bank Backend + `Vec4U32` Erasure + 4-way & Intra-block BLAKE3):** ~2,850 LOC (~1.5–2 waves, cleanly parallelizable across LIR/Select, XMM Alloc/Validate/Stacking, and Lam/Fir/Grounding).
- **Phase 1b (AES `Vec16U8` + Transpose + `xmm0..xmm7` ABI):** ~550 LOC (~0.5 wave).
- **Phase 2 (Certified 16B `Lir/Opt` Auto-Vectorization):** ~900 LOC (~1 wave).

---

## 8. Concrete Runtime Projections

Baseline measurements are from Wave 4 (`/tmp/ixcc-bench-final/out/report.md`, AMD Ryzen 9 7900). Projections model dynamic instruction reduction, branch elimination, and SSE2 throughput (Ryzen 9 7900 Zen 4 executes 3× 128-bit vector ALU/shuffle ops + 2× 128-bit loads + 1× 128-bit store per cycle):

| Benchmark | Wave 4 IxCC (measured) | Portable Rust `-O3` (measured) | CompCert 3.16 (measured) | After Wave 5 Scalar (Tracks A+B)* | After SSE2 Phase 1a/1b (Explicit `Vec4U32`/`Vec16U8`) | After SSE2 Phase 2 (Auto-Vec on Unmodified Source) |
|---|---:|---:|---:|---:|---:|---:|
| **`blake3`** *(4 MiB)* | **94.46 ms** | `8.84 ms` (scalar) | `17.06 ms` | **~10.5–13.5 ms** *(beats CompCert, ~1.2–1.5× of Rust)* | **~3.8–4.8 ms** *(4-way `Vec4U32`: **~2.0× faster than scalar Rust**, **21× faster than Wave 4**!)* | **~6.5–8.0 ms** *(intra-block `Vec4U32` + 16B `blockWords`, beats scalar Rust on unmodified source)* |
| **`aes`** *(200k blocks)* | **1,784 ms** | `62.08 ms` (SSE2) | `530.0 ms` | **~180–240 ms** *(2.5× faster than CompCert, ~3–4× of Rust)* | **~55–70 ms** *(16-lane `Vec16U8`: **ties Clang `58 ms` & Rust `62 ms`**, **~28× faster than Wave 4**!)* | **~90–125 ms** *(auto-vectorized `addRoundKey`/`bytesEq16`/`copyBlock` + scalar `mixColumns`)* |
| **`stark-key-validate`** *(4k)* | **531.3 ms** | `36.06 ms` (scalar b3 + SSE2 copy) | `163.0 ms` | **~55–75 ms** *(2.5× faster than CompCert)* | **~35–46 ms** *(intra-block `Vec4U32` BLAKE3 + 16B `memeq`/`copy`: **ties Rust/Clang**!)* | **~45–60 ms** *(auto-vectorized 16B byte ops + scalar `b3_compress`)* |

*\*Wave 5 Scalar assumes: hot-path `.w8`/`.w32` inline specialization (`Cfg/Rc/ArrayInline.lean`), `g`/small-helper inlining, unboxed `UInt32`/`UInt8` arithmetic, and `ror`/`rol` peephole matching into the already-certified `X86.Table` rotate rows.*

### Why 4-Way SSE2 BLAKE3 Reaches `~3.8–4.8 ms` on 4 MiB
- `4 MiB = 4,096 × 1 KiB` chunks = `1,024` 4-way chunk batches = `16,384` 4-way compressions (`hash4`) + `4,095` parent compressions.
- Each 4-way `G` step executes `6 paddd + 4 pxor + 4 × (psrld + pslld + por) = 22` SSE2 instructions across **4 chunks simultaneously** = **5.5 instructions per chunk-`G`** (vs. 16 scalar GPR instructions in Rust — a **2.9× instruction reduction**, with zero register spills because 16 state rows fit directly in `xmm0..xmm15`!).
- Across 7 rounds + 4×4 `punpck*` message transpose + 16-byte `movdqu` loads: ~1,350 SSE2 insns per 4-chunk block (`~338` insns/block vs. `960` in Rust), sustaining ~1.5–1.8 GiB/s hashing (`~2.3–2.8 ms`) + `~1.5–2.0 ms` `mkInput` = **`~3.8–4.8 ms` total**.

---

## 9. Phased Execution Roadmap & Verification Gates

1. **Prerequisite (Wave 5 Tracks A+B — Already In Flight):**
   - Land hot `.w8`/`.w32` specialization, `ror`/`rol` pattern selection, unboxed `UInt32`/`UInt8`, and `g`/AES helper inlining.
   - Verify `blake3` drops from `94.46 ms` to `~11–14 ms` and `aes` drops from `1,784 ms` to `~180–240 ms` **before** introducing SSE2, so scalar and SIMD wins are cleanly attributed.

2. **Wave 6 — Phase 0: Certified Baseline SSE2 ISA + Live Silicon Gate (`~1,560 LOC`):**
   - Extend `X86/{Types,State,Table/*,Encode*,Decode*,Eval,ByteEval,ByteAgree,Stream*}` with `XMM`, `LegacyPrefix`, and the 16 Phase 1a SSE2 rows.
   - Extend `hw_diff_harness.c` + `CheckX86Hardware.lean` to execute and diff `xmm0..xmm15` on live Ryzen 9 7900 silicon across ≥500 randomized + boundary vectors.
   - **Exit Gate:** `check-x86-hardware` 100% PASS, `table_{injective,reachable,shaped,bounded}` PASS, all existing `IxCCCorrect` / `Fences` PASS with 0 `sorry` / 0 custom axioms.

3. **Wave 7 — Phase 1a: Dual-Bank `Lir`/`Xv` + Certified `Vec4U32` + 4-Way BLAKE3 (`~2,850 LOC`):**
   - Implement orthogonal `XReg` bank in `Lir`, `Xv/Select`, `Xv/Alloc/XmmScan`, `Xv/Validate/XmmCheck`, and 16-byte `xslotOff` in `Xv/Stacking/Frame`.
   - Ship `IxCC.Simd.Vec4U32` + `Lam/Erase/Simd.lean` + `IxCCGrounding/SimdBridge.lean`.
   - Implement pure-Lean `Blake3.hash4SSE2` with a kernel-checked Lean theorem `hash4SSE2_eq_pure`.
   - **Exit Gate:** Certified standalone ELF `blake3` passes `ixcc verify-exe`, beats portable scalar Rust `8.84 ms` (target `≤ 5.0 ms` on 4 MiB), `check-build-graph` 0 custom axioms.

4. **Wave 8 — Phase 1b & Phase 2: `Vec16U8` AES + `xmm0..xmm7` ABI + Certified 16B `Lir/Opt` (`~1,450 LOC`):**
   - Add the 12 Phase 1b SSE2 rows (`paddb`, `pcmpgtb`, `pcmpeqb`, `pmovmskb`, `punpck*`, `pshuflw`/`pshufhw`) + `xmm0..xmm7` calling convention.
   - Ship `IxCC.Simd.Vec16U8` + certified `Aes.sse2` (target `≤ 70 ms`, tying Clang/Rust) and `ByteArray.beq`/`copySlice` 16-byte SSE2 fast paths (accelerating `stark-key-validate` and all Ix protocol verifiers).
   - Add targeted 16-byte `movdqu`/`pxor`/`pcmpeqb` auto-vectorization in `Lir/Opt/Vectorize16.lean` verified by `Lir/Opt/Check.lean`.
   - **Exit Gate:** All 34 benchmarks pass `verify-exe`/`check-cert`, `aes` ≤ `70 ms`, `blake3` ≤ `5 ms`, `stark-key-validate` ≤ `45 ms`, zero TCB regression.
