# `tools/x86-model-diff` — Off-TCB Quarantined `x86-model` Differential Oracle

Isolated, **zero-TCB** Lake package (`leanprover/lean4:v4.37.1`) comparing all
**345 rows** of `IxCC.X86.Op.rows` (`Encode.encodeOp`, `Decode.decodeAt`,
`ByteEval.execute`) against a focused Apache-2.0 vendored slice of
`x86-model/x86/lean` (`Decode`, `Encode`, `Insn` semantics).

## Quarantine Rules
- **ZERO TCB:** Never imported by `Ix`, `IxCC`, `IxCCGrounding`, `IxCCCorrect`,
  or root `lakefile.lean` / `lake-manifest.json`.
- `vendor/X86/` contains the exact 250-file transitive import closure of
  `X86.Decode.Decoder`, `X86.Encode.Encoder`, and `X86.Insn.Instr` (2.1 MB,
  versus 415 files / 3.3 MB for all of `x86/lean`), excluding `Proofs/`, `Virt/`,
  `Theory/`, `Chip/`, `Machine/Step`, and `Exec/`.
- Toolchain bumped from `v4.33.1` to `v4.37.1` with zero edits to any vendored
  `.lean` file. All upstream attributions and licenses are preserved in
  [`NOTICE`](NOTICE) and `third_party/`.
- `IxCCX86` compiles the 14 pure `IxCC.X86.*` files directly via
  `srcDir := "../../IxCC"` with zero `Blake3` or `IxCK` dependencies and zero
  edits to `IxCC/`.
- `hw_diff_harness.c` remains silicon ground truth; `x86-model` is an
  over-approximating external differential oracle only.

## Report Format (ZERO JSON)
- Typed Lean structures in [`Oracle/Report.lean`](Oracle/Report.lean).
- Canonical binary `IxON` (`[0xE9, 0x0F, 0x00, 0x06]` `ToolReport` header) with
  exact trailing-byte rejection, `4096`-byte field capping (`abridged`), and
  automated round-trip + negative-control self-tests on every run.
- Pure human-readable text renderer over `DiffReport`.

## Build & Run
```sh
cd tools/x86-model-diff
lake build x86-model-diff
.lake/build/bin/x86-model-diff --ixon report.ixon
```

## Baseline Findings (345 Rows / 57 Unmapped Sail-x86 Rows)
- `total_rows`: `345` (`unmapped_sail_rows`: `57`, **`57/57 exact`**)
- `exact`: `304`
- `refined`: `41` (`40` shift/rotate + `1` `bsr` `src = 0` SDM UB-refinement)
- `fault_mismatch`: `0`
- `value_mismatch`: `0`, `flag_mismatch`: `0`, `decode_mismatch`: `0`,
  `encode_mismatch`: `0`, `oracle_stuck`: `0`, `oracle_unsupported`: `0`

### Audited Flag-Refinement & `bsr` UB-Refinement Inventory
1. **40 Shift/Rotate Rows** (`{shl, shr, sar, rol, ror} × {w8, w16, w32, w64} × {MI, MC}`, typed in `IxCC.X86.Spec.shiftRotateRefinementRows`):
   - `shl`/`shr`/`sar` (24 rows):
     - `count == 0` (incl. `64` at `w64`, `32` at `w32`): `IxCC.X86.ByteEval.shiftFlags` leaves all 4 flags `none` (default `before := {}`), soundly refining hardware/oracle unchanged flags (`shift_zero_flags_refines`).
     - `count >= width.bits` (possible at `w8`/`w16` with 5-bit mask `& 31`): `IxCC` sets `CF = none` for `shl`/`shr`/`sar`, refining `x86-model` (which only frees `CF` for `shl`/`shr` under `quirk .longShiftFreesCarry` and defines `CF = sign` for `sar`).
     - `count != 1` (and `count != 0`): `IxCC` sets `OF = none`, refining `x86-model` when `shows .sarFreesOverflow = false` (`OF = 0`).
     - `count == 1`: `CF`/`ZF`/`SF`/`OF` match exact on both oracle and real silicon.
   - `rol`/`ror` (16 rows):
     - `count % width.bits == 0` (incl. `count == 0`, `8` on `w8`, `16` on `w16`, `32` on `w32`, `64` on `w64`): `IxCC.X86.ByteEval.rotateFlags` leaves `CF`/`OF = none` (default `before := {}`), soundly refining hardware unchanged flags and `x86-model` nonzero-multiple-of-width defined `CF` (`rotate_mod_zero_flags_refines`).
     - `count == 1`: `CF`/`OF` match exact (`SF`/`ZF` unchanged).
     - `count != 1` and `count % width.bits != 0`: `CF` matches exact, `OF = none` (matches oracle), `SF`/`ZF` unchanged.
2. **`ROW [273] bsr w64 RM`** (typed in `IxCC.X86.Spec.bsrZeroAuditRow`):
   - Intel SDM Vol. 2A leaves `dst` and `CF`/`PF`/`AF`/`SF`/`OF` architecturally undefined on `src = 0` (`ZF = 1`, no hardware exception).
   - `IxCC.X86.Table.bsrSem` deliberately traps with `.error (.undefinedCondition .eq)` on `src = 0` (enforcing `bsrSafe : src ≠ 0`, matching `Lir.Rhs.eval` `.bsr64 0 = none`) rather than promising `dst = oldDst` across Intel/AMD silicon.
   - `Oracle/Main.lean` classifies this exact case as `refined` (`bsr-zero-ub-refined`) ONLY when `src = 0`, `ixOut = .error (.undefinedCondition .eq)`, oracle `ZF = 1`, `rip` matches `textBase + len`, and memory is unchanged.

## Standalone & V2 Streaming Silicon Differential Harness
```sh
cc -O2 -Wall -Wextra -o /tmp/hw_diff_harness tools/x86-model-diff/hw_diff_harness.c
/tmp/hw_diff_harness                # standalone silicon self-checks
```
Probes `CPUID` + `XGETBV` feature bits (`ssse3`, `sse42`, `popcnt`, `aesni`, `pclmulqdq`, `abm`, `bmi1`, `bmi2`, `adx`, `avx2`, `fma`, `avx512f`, `avx512dq`, `avx512bw`, `avx512vl`, `avx512vbmi`, `vaes`, `vpclmulqdq`, `avx512ifma`) before executing optional ISA extensions, verifying real silicon behavior including:
- `bsr` (`src = 0` and nonzero), shift/rotate edge counts, `dec`/`cdq`/`cqo`/`idiv`/`div` `#DE` faults, BMI2 (`mulx` alias), ADX (`adcx`/`adox`), SSE2/SSSE3, AES-NI, `pclmulqdq`;
- `VZEROUPPER` across all 32 ZMM registers (`zmm0..zmm15` bits `[511:128]` cleared and `[127:0]` preserved; `zmm16..zmm31` all 512 bits preserved per Intel SDM Vol. 2C);
- 512-bit AVX-512 (`vprorq`, `vfmadd213ps512`) and `MXCSR` rounding/FTZ/DAZ/sticky-exception controls.

In `--stream` mode, `hw_diff_harness` serves as the v2 differential silicon executor for `IxCC/IxCCTests/Scripts/CheckX86Hardware.lean` (`--avx-harness`), supporting full 32×512-bit `in_zmm[32][8]`/`out_zmm[32][8]`, 32-bit `in_mxcsr`/`out_mxcsr`, safe host `MXCSR`/`RSP`/callee-saved register restoration, `sigaltstack` fault trapping, and optional `--sde` Intel SDE execution:
```sh
cd IxCC
./.lake/build/bin/check-x86-hardware --avx-harness /tmp/hw_diff_harness --llvm-mc llvm-mc
```
- Note: `ROW [116] ret w64 ZO` requires a canonical 64-bit return address on
  the stack in `x86-model` (raises `#GP` on non-canonical addresses), whereas
  `IxCC`'s flat local `ByteEval` omits canonical-RIP checks.
