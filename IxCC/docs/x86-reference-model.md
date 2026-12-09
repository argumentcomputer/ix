# x86 reference-model readiness

The 2026-09-09 decision is to proceed with local E1 proofs while preparing
the Sail x86 reference route. The candidate model is pinned and its emitted
subset is mapped. Reference execution has not been run, so S0's dynamic
comparison is pending; S1 and S2 are also pending. This decision does not
retire the local ISA specification assumption.

The inspected snapshot is
[`sail-x86-from-acl2` at `0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf`](https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9bb49d62bf).
The downloaded archive's SHA-256 is
`3b4df2a26433915a8b8789cd7f4240dda82835a6bad7b8d118535e2557d0c6f6`.
[`x86-reference-model.json`](x86-reference-model.json) records the exact
archive, inspected entry points and unfinished adapter pins. The metadata
is integrity-pinned by the trust ledger. The archive is not a build input.

## Inspected coverage (288 of the 345 `Op.rows`: 34 of 76 mnemonics, all 27 control rows)

| Emitted forms | Snapshot implementation |
| --- | --- |
| MOV registers/immediates, stores, MOV loads at 32/64 bits, MOVZX/MOVSX/MOVSXD loads, LEA | [`move.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/move.sail) |
| Register ALU/CMP/TEST, ADC/SBB carry arithmetic, NOT/NEG, and immediate groups 80/81/83 | [`arith_and_logic.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic.sail) |
| SHL/SHR/SAR shifts and ROL/ROR rotates | [`rotate_and_shift.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rotate_and_shift.sail) |
| BSWAP (`0F C8+rd`) and BSR (`REX.W 0F BD /r`, nonzero precondition matching SDM undefined `dst` on `src = 0`) | [`exchange.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/exchange.sail), [`bit.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/bit.sail) |
| Two/three-operand IMUL, widening unsigned MUL, and unsigned DIV | [`multiply.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/multiply.sail), [`divide.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/divide.sail) |
| SETcc and CMOVcc | [`conditional.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/conditional.sail) |
| Register PUSH/POP | [`push_and_pop.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/push_and_pop.sail) |
| rel32/rel8 JMP/tail JMP, near/short Jcc, and canonical multi-byte NOPs (`66 90`, `0F 1F /0`, `66 0F 1F /0`) | [`jump_and_loop.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/jump_and_loop.sail), [`conditional.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/conditional.sail), [`nop.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/nop.sail) |
| Direct and runtime CALL, RET | [`subroutine.sail`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/subroutine.sail) |

Frame allocation/free use ordinary SUB/ADD; spills/reloads use ordinary
memory operands. There are no reference pseudo-opcodes to assume. The model
sets IMUL CF/OF from signed-product overflow and leaves SF/ZF undefined,
matching the local model's explicit unknown flags. Mapping an entry point is
source inspection, not a decode or execution equivalence theorem.

The other 57 rows (42 mnemonics) were added to the table after this
inspection and have no entry-point mapping yet: `dec`, `idiv`, `cdq`/`cqo`,
`lzcnt`/`tzcnt`, the SSE2/SSSE3/SSE4.2 vector and `popcnt` rows, AES-NI and
`pclmulqdq`, the BMI2 (`rorx`, `shlx`, `shrx`, `sarx`, `mulx`) and ADX
(`adcx`, `adox`) rows. The metadata lists them in
`table_summary.unmapped_mnemonics`; `IxCCTests.X86.ReferenceModelTests`
fails when the metadata's counts or mnemonic lists disagree with `Op.rows`,
or when a table mnemonic is neither mapped nor listed as unmapped.

## Build readiness and route

The snapshot's [Makefile](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/Makefile)
provides C-emulator and Isla generation targets, with no Lean generation
recipe. Its [validation instructions](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/validation/Readme.md)
were last tested with Sail revision `4f8532ae` and describe a 64-bit
application view (`set64bit=1`, `app_view=1`). The current project environment
has no Sail/OCaml/opam/dune/Z3 installation; no reference generator or emulator
was built or executed during this review.

Sail introduced an experimental Lean backend in 0.19, and a
[`lean-sail` support library](https://github.com/rems-project/lean-sail)
exists. Thus an absent Lean target in this older x86 snapshot does not imply
that Sail lacks Lean support. Compatibility of this snapshot, the current
backend and this project's Lean 4.34.1 has not been established.
[Sail changelog](https://github.com/rems-project/sail/blob/sail2/CHANGELOG.md).

The route has three steps: S0 compares emitted forms dynamically against the
generated reference; S1 generates a reproducible Lean model from the Sail
sources; S2 proves the local machine agrees with that model. The next
reference steps are concrete:

1. Finish S0 by establishing a pinned generator build for this exact snapshot
   and running emitted load/store/branch cases in the 64-bit application
   view, then extending the comparison to every form in the metadata.
   Compare registers, RIP, defined flags, memory effects and faults. Existing
   GNU and native gates are useful independent evidence but do not execute
   this reference model.
2. For S1, pin the Sail compiler and Lean support-library revisions; record
   all generation options and source inputs from `model/Makefile`; generate
   the Lean model and kernel-check it with Lean 4.34.1. Make generation
   reproducible in Nix and audit the generated definitions and axioms.
   Keep any syntax compatibility changes as reviewed patches against the
   pinned source. A hand-written replacement for the reference step is not
   a reference adapter.
3. For S2, define explicit local/reference relations for registers, byte RIP,
   relevant flags, mapped memory and faults. Start with load/store/branch,
   then prove every emitted form and compose the native observation. Account
   for canonical addresses, alignment behavior, undefined flags, stack
   return addresses and external procedure contracts. Only that theorem
   can discharge the ISA ledger entry.

## Concrete Dual-Track S0/S1/S2 Bridge Plan (the 288 mapped `Op.rows`)

[`x86-reference-model.json`](x86-reference-model.json) now includes 36 canonical
`reference_vectors` covering the 34 mapped mnemonics (including 32-bit zero-extension,
8-bit partial-register preservation, `IMUL`/`DIV` undefined-flag semantics,
`ADC`/`SBB` carry chains, `BSR` nonzero precondition, `SETcc`/`CMOVcc`,
`PUSH`/`POP`, `CALL`/`RET`, short/near jumps, and multi-byte NOPs) together with
a machine-readable `bridge_plan`.

### Track A (Primary Lean-Native S1/S2): AWS LNSym (`awslabs/LNSym` / `s2n-bignum`)
- **Why primary:** LNSym is already written in Lean 4 (transcribed from
  `aws/s2n-bignum`'s HOL Light x86-64 semantics), requiring zero OCaml/opam/Sail/Z3
  toolchain dependencies and compiling directly under Lean 4.34.1.
- **S1 step:** Pin a reviewed `awslabs/LNSym` commit (or extracted x86-64 subset
  package) in `lakefile.lean`, verify zero axioms beyond the standard three, and
  define the explicit state abstraction relation `RefRel : ByteEval.State → RefState → Prop`:
  - `gpr_eq`: all 16 GPRs (`Core.readReg`) agree bit-for-bit;
  - `rip_eq`: 64-bit byte `RIP` agrees;
  - `flags_refines`: each defined `Option Bool` flag (`CF`, `ZF`, `SF`, `OF`) in
    `ByteEval.Flags` equals the reference RFLAGS bit, while `none` admits any
    reference bit (handling `IMUL` `SF`/`ZF`, multi-bit shift `OF`, and `DIV`
    flags soundly without over-constraining hardware);
  - `mem_eq`: canonical user-space byte memory (`< 2^47`) agrees on every mapped
    address (including read-only `.rodata` at `0x08000000` and RW stack/heap/IO
    segments at `≥ 0x10000000`);
  - `fault_refines`: `#GP` (non-canonical), `#PF` (unmapped or RO store), and
    `#DE` (divide by zero / quotient overflow) correspond to `ByteEval.step = .error`.

### Track B (Cross-Validation S0/S1): `sail-x86-from-acl2` (`0c6c023d...`)
- **S0 step:** Build the pinned `0c6c023d...` C emulator (`set64bit=1, app_view=1`)
  inside a reproducible Nix derivation and run all 36 `reference_vectors` plus
  randomized per-row differential tests across the 288 mapped `Op.rows` against
  `IxCC.X86.ByteEval.step`.
- **S1 step:** Pin `sail >= 0.19` + `lean-sail`, generate Lean 4 definitions from
  the pinned Sail snapshot, and audit generated axioms under Lean 4.34.1.

### Five-Wave S2 Discharge Schedule (`RefinesRow` → `x86-v0-local-semantics` Retirement)

| Wave | Rows | Mnemonics | Key Semantic Obligations |
| --- | ---: | --- | --- |
| 1 | 27 | `mov`, `movzx`, `movsx`, `movsxd`, `lea`, `push`, `pop` | 32-bit zero-ext, 8/16-bit partial-reg preservation, ModRM/SIB addressing, stack order |
| 2 | 116 | `add`, `or`, `and`, `sub`, `xor`, `cmp`, `adc`, `sbb`, `not`, `neg`, `test` | Exact `CF`/`ZF`/`SF`/`OF` laws across `w8`/`w16`/`w32`/`w64` & `MR`/`RM`/`MI`/`MI8`/`M` |
| 3 | 48 | `shl`, `shr`, `sar`, `rol`, `ror`, `bswap`, `bsr` | Count masking (`% 64`/`% 32`), count-0 flag preservation, count > 1 undefined `OF`, `BSR` nonzero precondition |
| 4 | 70 | `imul`, `mul`, `div`, `setcc`, `cmovcc` | Widening 128-bit `rdx:rax`, `#DE` traps, `IMUL` undefined `SF`/`ZF`, all 10 condition codes |
| 5 | 27 | `call`, `jmp`, `jcc`, `ret`, multi-byte `nop` | `rel8`/`rel32` sign-extended PC-relative targets, stack return address push/pop, canonical NOPs |

Once all 5 waves establish `∀ row ∈ Op.rows, RefinesRow row`, composing with
`X86.ByteEval.step` and `X86.Exe.Process.Step` discharges the
`x86-v0-local-semantics` trust-ledger entry.

These compatibility and proof obligations remain open. [E2 stream/ELF proofs](x86-stream-objects.md)
use the [local E1 interface](x86-encoded-instructions.md) while
the reference route is established.
