# R7-ixcc-deep — round 2 deep dive: IxCC x86 model, ELF/OS model, RC/modes, EP1 ELF route

Tree: `/home/sam/repos/ix.audit-694` at `3772dda3b`. This was a static review: nothing was built and nothing was run. It builds on A5-ixcc, A4-compile, A1-hygiene and A11-ep1.

## Findings

### R7-ixcc-deep-1 — The EP1 verifier ELF binds neither the inner verifying key nor the statement. Its outer circuit takes the inner system digest as a prover-chosen public input, so a valid outer proof over an attacker-chosen inner circuit is accepted unless the relying party re-derives the full claims words, and no document or tool says how
- **Severity:** High (soundness break on a supported non-default verification route). Tags: DOC-MISMATCH. This firms up A5-ixcc-2 and raises it from Medium.
- **Confidence:**
  - The missing binding is **confirmed**: I read the circuit, the ELF function, the theorem, the frame tool and the docs.
  - End-to-end exploitability is **plausible**: no forgery was built or run.
- **Locations:**
  - Outer circuit: `/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/Recursion.lean:15-33`.
    - `verify_multi_stark_proof(system_digest, claims_digest)` reads the inner system bytes as a hinted witness stream.
    - It asserts `Blake3(sbytes) == system_digest`, then verifies the inner batch under that system.
    - The inner key is therefore a free witness. Only its digest is public.
  - ELF verifier: `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/OuterCompiledPinned.lean:138-206`.
    - `verifyEp1{Compact,Balanced}Pinned` checks `blake3(vkBytes) == pinned` and then runs `verifyCompactWithParams32Strict`.
    - That function checks only `claims.size ≤ 4`, each claim ≤ 64 words, `fixedActiveOk32`, zero commit-PoW witnesses, and STARK acceptance.
    - No expected claim is compared.
  - Theorem: `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/OuterCompiledPinnedSound.lean:316-335` (`verifyEp1CompactPinned_sound_bits_124_ep1`; the balanced variant is at `:243-262`).
    - Conclusion: `∃ vkBytes claimsBytes compactBytes, decodeEp1Frame bs = some (…) ∧ hash vkBytes = pin ∧ outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes = true ∧ ∀ fixed, outerKeyCheck … → ∃ P, … ∧ (OuterSoundImportedBits124 P vkBytes k sys T ∨ OuterSoundNoFixedBits124 P vkBytes k sys)`.
    - The 124-bit clause is a property of the verifier `P` and key `k`. It mentions no claim value.
    - The theorem's own header (`:31-33`) says that the relying party "still validates the public claim commitment (`outerClaimOk*`) itself".
  - Frame builder: `/home/sam/repos/ix.audit-694/Scripts/Ep1/MakeEp1Frame.lean:106-116`.
    - It takes `innerVk := env.extract 70 102` and `claimDigest := env.extract 102 134` from the unauthenticated envelope header.
    - It builds `claims = [1,0] ++ digestWords innerVk ++ digestWords claimDigest`.
    - Its docstring (`:26-28`) says "Comparing the two header digests with the statement you mean is the caller's job … this tool does not do it".
    - `/home/sam/repos/ix.audit-694/Scripts/Ep1/MakeEp1Tiling2Frame.lean:182-195` does the same for the 4-hop ELFs. There hop 1 is `CompressWrap::verify_root`, which also hashes a witness inner key (A11-ep1, Q1).
  - Accept wrapper: `/home/sam/repos/ix.audit-694/Scripts/Ep1/accept.sh:29-33` checks only exit 0 and stdout `#1\n`.
  - The `ix verify` counterpart, for contrast:
    - `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAggregate.lean:1293-1297` computes `expectedInnerVk = blake3(vctx.aggr.key)` (the pinned aggregation key from `verifyContextCore`, `:249-279`).
    - The same lines compute `expectedClaim = blake3(serializeClaims #[buildClaim aggr.index (Aggr.pubInput allowed (Ix.Claim.ser claim))])` (`:93-96`).
    - `/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:530-537` then requires `outerClaimOkWideWithEntry expectedEntry claims innerVk stmt`.
  - Docs, none of which mention the inner key:
    - `/home/sam/repos/ix.audit-694/docs/claims.md:316`: "the consumer still binds the public claim commitment independently".
    - `/home/sam/repos/ix.audit-694/docs/security.md:124`: "leaving public claim binding to the relying party".
    - `/home/sam/repos/ix.audit-694/docs/security.md:131`: "still require external public claim binding".
    - `/home/sam/repos/ix.audit-694/Scripts/VerifyEp1Elf.sh:116`: "Only the public claim commitment requires independent validation".
    - `/home/sam/repos/ix.audit-694/Scripts/VerifyEp1Elf.sh:285`: "Bind the intended public claims independently".
    - `/home/sam/repos/ix.audit-694/IxCC/docs/ep1-bridge.md:73-76` (stale, describes the unpinned balanced target): "bind the STARK key and claims independently".
    - `IxCC/docs/release-0.5-claim.md` does not mention EP1 at all.
- **Exact stdin frame layout:** `[u32 LE |vk|][vk][u32 LE |claims|][claims][u32 LE |proof|][proof]`. `decodeEp1Frame` requires exact EOF (A5). The fields are filled as follows:
  - `vk` is the outer key file, checked by the ELF against the in-binary pin `pinnedCompactVkDigest`/`pinnedBalancedVkDigest` (`OuterCompiledPinned.lean:63-77`; compared with `digestBeq (blake3KeyDigest32 vkBytes) pin`).
  - `claims` is derived entirely from two 32-byte prover-supplied header fields.
  - `proof` is the envelope payload.
- **What an ELF accept means:** some inner multi-STARK system `S` with digest `innerVk` has an accepting batch for claims whose BLAKE3 is `claimDigest`, up to the 124-bit bound. This needs `outerKeyCheck` of the pinned key, which is evaluated only by the `ep1-pinned-keys` run. `S` is whatever the prover chose.
- **Attack, step by step:**
  1. The attacker writes any multi-STARK system `S`, for example a circuit with no constraints, or one whose FRI parameters are trivially weak. The parameters come from `S`'s own key bytes, which the circuit reads from the witness.
  2. The attacker picks a false `Ix.Claim` `c*` and computes the statement bytes exactly as `ix verify` would: `serializeClaims #[buildClaim aggr.index (Aggr.pubInput allowed (ser c*))]`.
  3. The attacker produces an honest proof of `S` whose claims are those bytes. Then `claimDigest` equals the value an honest relying party computes for `c*`.
  4. The attacker runs the public recursion program `verify_multi_stark_proof(blake3(S), claimDigest)` under the pinned outer key. That key is derived from public `recursionSpec` by `ep1-pinned-keys`, so no secret is involved. A modified `ix compress` or a direct Aiur prove call does this.
  5. The attacker writes an envelope header with honest-looking pins: bytes 38..70 hold the keys-file shrinker digest, byte 134 = 0, `innerVk = blake3(S)`, and `claimDigest` as above.
  6. `MakeEp1Frame` accepts the envelope: it checks only the configuration bytes, the shrinker pin and the key's BLAKE3. The ELF prints `#1` and exits 0, and `accept.sh` reports "accepted".
  7. A relying party that follows the docs and compares only the "claim commitment" (`claimDigest`) against `c*` is satisfied. `ix verify` on the same envelope rejects, because `innerVk ≠ blake3(pinned aggregation key)`.
- **Comparisons a relying party must make outside the ELF to match `ix verify`:**
  1. `claimsBytes == serializeSingleClaimWords([1,0] ++ digestWords(blake3(K_aggr)) ++ digestWords(blake3(stmt)))`. This means byte equality of the whole claims field. Bounding size or entry is not enough: the ELF admits up to 4 claims to any function of the outer program. The terms are:
     - `K_aggr` is the pinned aggregation key that `ix verify` would load for the claim's mode (`FormalAiur.loadPinnedVk p .aggregation`, aggregation vs fixed-IxVM `aggregation-c`).
     - `stmt = serializeClaims #[buildClaim aggrIndex (Aggr.pubInput allowed (Ix.Claim.ser claim))]`.
     - `allowed` is the pinned identity blob (`FormalKeys.pinnedAllowed*`, which depends on the IxVM key and entry).
  2. The claim passes `ClaimPolicy` admission. `ix verify` accepts only CheckEnv/Catalog claims for shrunk proofs and applies the role-binding and axiom policy. The ELF knows nothing of the claim's structure.
  3. Trust or repeat `lake exe ep1-pinned-keys`, which supplies the `outerKeyCheck` hypothesis. This one is disclosed.
  4. For tiling2 ELFs, additionally recompute the hop-pin chain (`tiling2ExpectedArgs` over `outer-meta.json`) and compare the terminal claim rows.

  No doc states (1) as a requirement on the inner key, no doc says what the expected inner digest is, and no tool computes it for an ELF user.
- **Refutation attempts:**
  - I looked for any fixed inner key in the outer circuit and found none. `system_digest` is a function argument, the bytes are a hint stream, and the only binding is the in-circuit hash.
  - I looked for an expected-claim constant in `OuterCompiledPinned*` and found none.
  - I looked for an `--expect-*` option in `MakeEp1Frame`/`MakeEp1Tiling2Frame`/`VerifyEp1Elf.sh` and found none.
  - I looked for doc text naming the inner VK and found none (rg over docs, IxCC/docs, Scripts).
  - Evidence that would refute the finding: a doc or tool that tells ELF users to compare `innerVk` with the pinned aggregation key, or an outer circuit whose fixed tables fix the inner key. The FixedHop hops 2–4 have that property; the shipped 1-hop key and tiling2 hop 1 do not.
- **Fix direction:**
  - Pin the expected inner aggregation-key digest inside the ELF target, i.e. check `claims[2..10]` against a constant, so that only `claimDigest` is left to the relying party.
  - Or ship a `MakeEp1Frame --claim <Ixon.Proof|Ix.Claim>` mode that recomputes `innerVk` and `stmt` as `ix verify` does and refuses a mismatch.
  - In either case, state the inner-key requirement in claims.md:316, security.md:124/131 and ep1-bridge.md.

### R7-ixcc-deep-2 — A trap-allowing (`certOkT`) Mode 0x03 `--nat-cells` file labelled "grounded" has no shipped theorem of any tier, and `GroundedShipped`/`Embedded.shipped_of_grounded` do not cover Mode 0x03 files at all
- **Severity:** Medium. Tags: DOC-MISMATCH. This firms up A5-ixcc-1 and corrects one of its statements.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Exe/Cert/CellsGrounded.lean:439-443`: `requireB (isScalarShape || SrcShape.certOkT art.src sc)`, with no trap-free decision.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Cli.lean:2055-2068`: the producer falls back to `produceAllT`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Cli.lean:2185-2186`: prints `certification: grounded`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/CellsGroundedSound.lean`:
    - `:1054` `cellsGrounded_shipped_sound` needs `hscalar`.
    - `:1086` `cellsGrounded_shipped_sound_shapeT`, `:979` `…_of_trailer_kept`, `:852` `cellsGrounded_core_sound_shapeT` and `:651` all take `hnoTrap`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/CellsGroundedSound.lean:231-308` (`cells_neverWrong_of_groundShapeT`): `Progress.NeverStuck` is derived from `certOkT`, but the lemma's conclusion `¬ SrcCellsGoesWrong` uses `hnoTrap` at `:308` (`| trap => exact hnoTrap k hsrc`).
  - `/home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/CliCompile.lean:55-99`: `GroundedShipped` is defined over `verifyExeBytesCertified .grounded`.
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/Cli.lean:2318-2325`: `Embedded.verified : ∃ vc, verifyExeBytesCertified level bytes … = .ok vc`.
- **What is wrong:**
  - A5 wrote that NeverStuck "still holds". Internally it does (`Progress.NeverStuck` from `certOkT`). But every shipped-file theorem for Mode 0x03, including Tier1 (`CellsFileTier1`) and Tier2 (`SysAllowed ∧ ¬Unspecified ∧ Kept`), routes through `¬ SrcCellsGoesWrong`, which counts a trap as going wrong.
  - Every such theorem is therefore conditional on `hnoTrap`, quantified over all inputs. A program that can trap on any input has no shipped theorem for any input, not even Tier2 safety.
  - Separately, the release claim says §1 holds for "every grounded `--embed-cert` executable" via `Embedded.shipped_of_grounded` (`IxCC/docs/release-0.5-claim.md:53-63`). That theorem quantifies over `Cli.Embedded`, which records acceptance by `verifyExeBytesCertified`. The nat-cells compile path never builds an `Embedded`: it calls `verifyCellsExeBytesGrounded` and returns `some shipped` directly (Cli.lean:2066-2068). So the cited theorem does not apply to Mode 0x03 files, scalar or not.
  - The scalar case is covered separately by `cellsGrounded_shipped_sound`, but the doc does not cite it there.
- **Scenario:** A `--nat-cells` program with an array panic path is compiled with `--exe --embed-cert` at the default grounded level. `verify-exe --nat-cells` prints "certification: grounded". The release-claim line 507 promises "full … soundness". No Lean theorem states anything about that file.
- **Refutation attempts:**
  - I rg'd `IxCCCorrect/Cells*.lean` for any NoStuck/NoWrong shipped theorem without `hnoTrap`; the only hit is the internal `:248`.
  - I checked `CellsShipped.lean:914-958`. It also takes a per-entry `hnoTrap` and a `hrootOk … ¬ SrcCellsGoesWrong` hypothesis.
- **Fix direction:**
  - Refuse `certOkT` at the grounded level on the cells route, or run `trapFree*` and discharge `hnoTrap` from it.
  - Cite `cellsGrounded_shipped_sound` (scalar) in the release claim, and stop citing `Embedded.shipped_of_grounded` for Mode 0x03.

### R7-ixcc-deep-3 — `lzcnt`/`tzcnt`/`popcnt` rows are decodable and accepted, but no selector emits them; confirms A5-ixcc-6
- **Severity:** Info.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/IxCC/IxCC/X86/Table/Rows.lean:1575-1604`: the rows.
  - `rg 'lzcntRM|tzcntRM|popcntRM|mn := .lzcnt|…'` outside `Table/Rows.lean` finds only classifiers: `Ring0.lean:110,127`, `X86/Ct/HwControl.lean:42` and `X86/Basic.lean:230`. No selector uses them.
- **Detail:**
  - On a CPU without ABM/BMI1, `F3 0F BD`/`F3 0F BC` executes as `bsr`/`bsf` and gives a different result without faulting.
  - `verify-exe` rebuilds the expected core from the certified producer and requires byte equality, so these bytes cannot appear unless a selector emits them. Today none does.
  - The hardware differential would not catch this on CI runners, since all of them have LZCNT.
- **Fix direction:** Add a fence test that no `Xv.Select` path produces these ops, or emit a CPUID prologue for non-base tiers.

No other x86 finding: see "Verified sound". I found no instruction whose modelled semantics differ from hardware.

## Answers to the assigned questions

### Task 1 — x86 machine model
- **Emitted forms by tier.** These are the rows of `Op.rows`, `/home/sam/repos/ix.audit-694/IxCC/IxCC/X86/Table/Rows.lean:1487-1609`. The only decoder is `X86/Decode.lean`, which accepts legacy, 0F, 0F38 and 0F3A maps, plus 3-byte VEX (`C4`) with `L=0` only.
  - **base:**
    - ALU add/or/and/sub/xor/cmp in MR/RM/MI at w8–w64, and MI8 at w16–w64;
    - adc/sbb;
    - mov MR/RM/OI/MI (movabs); movzx/movsx/movsxd; lea w64;
    - imul RM/RMI8/RMI at w16–w64;
    - not/neg at all widths; dec w32/w64; test MR/MI;
    - shl/shr/sar/rol/ror (imm8 and cl) at all widths;
    - bswap; bsr w64; mul/div/idiv w32/w64; cdq/cqo;
    - setcc; cmovcc at w16–w64;
    - push/pop, call rel32, jmp rel32/rel8, jcc rel32/rel8, ret;
    - multi-byte nops (`66 90`, `0F 1F /0`, `66 0F 1F /0`);
    - SSE2: movdqu load/store, movdqa reg-reg, pxor/por/pand, paddb/d/q, psubb/d, pslld/psrld imm, punpckl/hdq, pshufd, pcmpeqb/d, pmovmskb, movd, movq.
  - **modern:** adds pshufb (SSSE3), popcnt, lzcnt, tzcnt, AES-NI (5 ops plus keygenassist), pclmulqdq, BMI2 (rorx, shlx, shrx, sarx, mulx) and ADX (adcx, adox).
  - **avx512:** nothing beyond modern is decodable. EVEX, VEX.L=1 and `C5` are all rejected (`Decode.lean:337-350`).
  - The `X86/Avx2/*` module is imported by no file outside its own directory, so AVX/AVX-512 forms are not on any certified path.
- **Semantics checked against the SDM. All match, or are strictly more conservative (undefined or fault) than hardware:**
  - **Partial-register writes:** 32-bit writes zero-extend, and 8/16-bit writes merge (`State.lean:189-198`). AH/CH/DH/BH encodings without REX are rejected (`Decode.lean:208-211`).
  - **cmov:** a 32-bit cmov writes its destination even when the condition fails, and always reads a memory source (`Rows.lean:251-260`).
  - **ALU flags:**
    - add/sub/cmp/neg: CF/OF/ZF/SF are correct (`Op.lean:319-336`).
    - and/or/xor/test: CF=OF=0.
    - adc/sbb: carry/borrow and signed OF are correct, and an undefined CF faults.
    - dec keeps CF.
    - PF/AF are not modelled, and no condition reads them.
  - **Shifts:**
    - Counts are masked to 5 or 6 bits (`Op.lean:386-387`).
    - A zero count makes all flags undefined in the table semantics, which is conservative against "unchanged".
    - CF is the last bit out, and is undefined at count ≥ width, including SAR, which is conservative.
    - OF is defined only for a masked count of 1, with the correct formula for shl/shr/sar.
  - **Rotates:** CF is the LSB of the result (ROL) or the MSB (ROR). OF is defined for a masked count of 1. ZF/SF are unchanged.
  - **Multiply:** imul sets CF=OF from signed overflow, with ZF/SF undefined. mul sets CF=OF to high≠0.
  - **Divide:** div raises #DE on a zero divisor or high ≥ divisor. idiv rounds toward zero (tdiv/tmod), with a range check that also catches INT_MIN/-1.
  - **bsr on zero:** modelled as a semantic fault, which becomes `undefinedCondition` and hence `Unspecified`.
  - **lzcnt/tzcnt/popcnt flags:** correct.
  - **BMI2 operand order:** mulx is [lo=vvvv, hi=reg, rm], with hi written last. shlx/shrx/sarx use pp 66/F2/F3 and the count in vvvv. rorx is F2.0F3A F0.
  - **ADX:** adcx updates only CF and adox only OF.
  - **pshufb:** bit 7 zeroes the byte, and the low nibble indexes.
  - **AES:** ShiftRows, InvShiftRows, the S-box and its inverse, MixColumns, KeygenAssist with RotWord and zero-extended RCON, and pclmulqdq immediate bits 0 and 4 are all correct.
  - **Alignment:** every SSE form that would require alignment is register-only (movdqa, pxor and the rest), so the model has no alignment fault to miss.
  - **Memory operands:**
    - RIP-relative is rejected, including `rm=5` with REX.B.
    - SIB with index 4 and no REX.X means no index; base 5 at mode 0 means disp32 with no base; REX.B on that base is rejected, which is conservative.
    - rsp/r12 bases need SIB, and rbp/r13 bases need a displacement.
    - disp8 is sign-extended, and disp32 is sign-extended in `MemAddr.eval`.
    - REX.X without SIB is rejected.
  - **push/pop:** pop reads `[rsp]`, increments, then writes the destination, so `pop rsp` is correct. push of rsp pushes the old value (`Exec.lean:163-171`).
  - **call/ret:** correct (`ByteEval.lean:63-82`).
  - **syscall:** rcx, r11 and the flags are arbitrary after the call, and all other state is preserved (`Process/Syscall.lean:102-105`).
  - **Immediates:** all are sign-extended (`Op.lean:160-165`). Every zero-extending consumer (pshufd, shifts, aeskeygenassist) uses only the low 8 bits.
- **Unspecified behaviour:** `Process.Unspecified` (`Process/Step.lean:109-111`) covers decode failure that is not `syscall`, and any `undefinedCondition`, i.e. an undefined flag read or bsr on zero. `Tier2` includes `¬ Unspecified`, so the theorem does force the compiler never to depend on these. Memory faults and #DE are "no step", i.e. the trace ends. That is sound because traces are prefix-closed and `Loaded` assumes no permissions (`Process/Loaded.lean:22-25`).
- **Encoder.** `X86/EncodeSound.lean` proves that each instruction decodes back from the encoder's output (`encode_instructionMatches`/`encode_terminatorMatches`, `:1170`, `:1309`). The trusted spec is therefore `Decode.one` plus `desc`.
  - I spot-checked about 60 table opcode bytes and about 38 frozen byte strings in `X86/EncodeExamples.lean:21-185` against x86-64 encoding rules: REX W/R/X/B, ModRM/SIB holes, the 66 prefix, `83`/`6B` byte immediates, movabs, the SIL REX rule, setcc, cmov, div, shifts by cl, rel32. All are correct.
  - The VEX field layout (`Decode.lean:337-350`: R̄X̄B̄ inverted, mmmmm 1/2/3, W, inverted vvvv, L, pp 66/F3/F2) is correct.
- **Differential testing in CI:** `.github/workflows/ixcc.yml:139-162`.
  - `check-x86-encoder --objdump` covers the golden byte strings.
  - `check-x86-hardware` with the native harness `fixtures/x86/hw_diff_harness.c` covers every non-control row of `Op.rows` (`CheckX86Hardware.lean:390-450`), plus control-row recipes, shift-count sweeps, div/adc/ADX chains and fault cases. It compares registers, defined flags, memory and fault signals.
  - SIGILL on the host counts as a mismatch, so a missing CPU feature fails the gate rather than skipping it.
  - Runners are r7i/r8i/r7a/r8a, which support every tier-modern feature.

### Task 2 — ELF, loader and OS model
- **Image layout:** static `ET_EXEC` at `0x400000` with no ASLR or PIE.
  - The file is mapped `PF_R|PF_X`, rodata `PF_R` at `0x08000000`, and RW zero-filled segments `PF_R|PF_W` with guard pages. `PT_GNU_STACK` is RW (`X86/Exe/Validate.lean:65-69`). This is W^X, so the fixed-text fetch model is sound.
  - There is no mmap or brk. The heap is a fixed bump region, and exhaustion is `.fail .heap`, a status report.
  - The RC counter saturates and goes to `.fail .heap` on overflow (`Rt/Rc/Procs.lean:41-56`).
- **Initial state:** `Loaded` assumes only that `rip` is the entry, the file bytes are at `fileBase`, and argc/argv sit at `rsp` per the psABI. It assumes no permissions, other registers, flags, zero fill, envp or auxv. This is a robust model.
- **Syscalls:**
  - The stdin shell (`X86/Exe/Bytes.lean:18-50`) runs prctl, seccomp (read fd 0, write fd 1/2, exit), the read loop, write and exit(60).
  - A `read` result < 0 or > count gives status 77, and a full buffer gives 76.
  - Short writes are looped. A `write` result ≤ 0 or > count gives writeFailed.
  - EINTR is not retried, which fails closed.
  - The `read` model leaves the rest of the buffer arbitrary (`Process/Syscall.lean:107-113, 160-168`), which is conservative.
  - Signals end the trace. Every report status is nonzero, and only the success path calls exit(0), so `accept.sh` distinguishes every abnormal end from accept.
- **Assumption that remains:** the kernel loads the segments as specified (`Process.Loaded`, `Process.Syscall`). This is disclosed.

### Task 3 — RC, ownership and binder modes (A4's question)
- **The modes are not trusted at the machine level.**
  - `zeroRc` and `immortal` compile to identical code. `RcReplay.finishZeroRcCert` lowers `Own.immortal front.rawFir` (`Recheck/Rc/Produce.lean:643-664`), and verify-exe replays both with `Recheck.run`/`runWithContracts` into the same `.zero cert a` (`Exe/Cert.lean:520-562`).
  - The immortal backend has no frees, no RC operations and no reset/reuse (`Own/Immortal.lean:1-60`).
  - The modes (`Own/Plain/Check.lean:360-767`) choose only the policy label (`.zeroRc` vs `.immortal`), and the label requires `checkContractOwn` to accept (`Compile.lean:281-305`).
- **A false mode** gives at most a misleading "zero-RC" label or a rejection. It never gives memory-unsafe code.
  - `Recheck.sound` (`Recheck/Proof/Soundness.lean:58`) has only `run … = .ok`, driver validity and `Covered` as hypotheses.
  - On the plain-RC route, `RcReplay.soundUnified` (`Recheck/Rc/Proof/UnifiedSound.lean:1659`) is unconditional given `runUnified … = .ok`. The RC discipline, uniqueness before in-place writes, and drop/reuse are re-validated by the replay simulation proof on the emitted code.
  - So unchecked `let @[borrow]` and result `@[borrowed]` annotations cannot break safety either.
  - Bounds and array panics are source-level traps.
- **Theorem connecting the mode check to execution:** none is needed. The machine theorems do not mention modes.

### Task 4 — BigNat, NatLib and IxMP
- IxMP is Lean source over `Array UInt64` and is compiled by the certified pipeline like any program. `toNat_mulFast` and `toNat_sqrFast` (`IxMP/Nat/Proof/MulFast.lean:205, 312`) state full correctness with no side condition.
- No IxCC compiler module imports IxMP except the `BigNat/LimbOps` bridge.
- `IxCC/lib/IxccExe.lean` is Lean source compiled with the program.
- NatLib entries on the cells route are closure constants ground-checked against kernel theorems (`Ground/Pipeline.lean:1379-1409`).
- The ledger lists `native_interfaces: []`.
- I found no route that injects unverified machine code.
- The EP1 verifier's Goldilocks and BLAKE3 code is Lean in `OuterCompiled.lean`. It is covered by the compiler theorem plus `blake3KeyDigest32_eq`.

### Task 5 — see R7-ixcc-deep-1.

### Task 6 — see R7-ixcc-deep-2.

## Boundary assumptions
- `outerKeyCheck` of the pinned 1-hop keys holds. It is evaluated only by `lake exe ep1-pinned-keys` (`Scripts/CheckEp1PinnedKeys.lean`), and its CI coverage is ci.yml/nightly (A5-ixcc-4).
- The relying party re-derives the full claims words, including the inner aggregation-key digest (R7-1). The pinned aggregation key and `allowed` blob are the A11 and aggregation reviewers' scope.
- The kernel ELF loader and the syscall semantics match `Process.Loaded` and `Process.Syscall`. The CPU matches `Decode` plus `desc` on the emitted rows; the hardware differential tests this but does not prove it.
- CI runs `check-x86-hardware` as a failing gate. The job aggregation was checked by A5.

## Verified sound
- The x86 table encodings and decoder field layout, as listed under Task 1.
- The flag semantics for every emitted row, and the partial-register rules.
- Undefined behaviour maps to `Unspecified` or a fault, and is never guessed.
- RIP-relative addressing and the high-byte registers are excluded.
- `EncodeSound` together with the objdump golden check and the hardware differential over all rows.
- No AVX/EVEX code is on a certified path.
- W^X segments, fixed layout, `Loaded` assuming no permissions, and the fail-closed read/write loops. Every abnormal end is nonzero or a signal.
- The zero-RC label is pure labelling over the immortal backend. Plain-RC safety comes from the replay, not from modes. RC counts saturate.
- IxMP and NatLib involve no hand-written machine code.

## Coverage
- **Read in depth:**
  - `X86/Table/Rows.lean` (all), `Table/Op.lean` (flags, shifts, immediates), `Table/Exec.lean`, `X86/Decode.lean`, `ByteEval.lean`, `State.lean` (`writeReg`);
  - `EncodeExamples.lean`, `EncodeSound.lean` header and theorem list;
  - `Process/Step.lean` (Unspecified), `Process/Syscall.lean`, `Process/Loaded.lean`;
  - `Exe/Layout.lean`, `StreamShell.lean` and `Bytes.lean` (shell notes and blocks), `Validate.lean` (program headers);
  - `Own/Plain/Check.lean:360-767`, `Own/Immortal.lean`, `Compile.lean:260-370`, `Exe/Cert.lean:110-150, 520-575`, `Recheck/Rc/Produce.lean:643-664`;
  - the statements of `Recheck.sound` and `soundUnified`;
  - `CellsGroundedSound.lean` (theorem statements, `cells_neverWrong_of_groundShapeT`), `CliCompile.lean`;
  - the EP1 scripts, `OuterCompiledPinned.lean:1-206`, `OuterCompiledPinnedSound.lean` (all), `Recursion.lean`, `StarkShrinker.lean:280-310`, `FormalAggregate.lean:85-96, 249-280, 1285-1330`, `BatchVerifier.checkOuter`, and the EP1 doc passages.
- **Skimmed:**
  - `CheckX86Hardware.lean` (case generation), `hw_diff_harness.c` (signal handling), `IsaTarget.lean`, `Rt/Rc/Procs.lean` (`inc`), `IxMP/Nat/MulFast.lean`, `Bridge/X86.lean`, `Ground/Pipeline.lean:1379-1409`.
- **Not reviewed:**
  - the proofs of `EncodeSound` and of the replay/RC simulation (statements only, relying on axiom fences);
  - `Encode.lean` REX/VEX construction (covered by decode∘encode plus goldens, not read line by line);
  - `Memory.read?/write?` internals;
  - the `Bytes` shell proof (`X86.Exe.Bytes.Proof`), the seccomp BPF bytes, and the Ring0 and IxCCGrounding internals;
  - BigNat runtime procedure proofs, the IxMP Field/Fixed/Frodo libraries, and the `DefAsserts` in_place/unboxed checkers;
  - whether the shipped EP1 ELF uses IxMP at all;
  - the in-circuit `read_system` limits on inner FRI parameters (irrelevant to R7-1, since a constraint-free inner circuit suffices).
