# `tools/ixcc-sdm` — Quarantined Intel SDM XML Differential & Formal Equivalence Oracle for `IxCC`

Off-TCB, zero-dependency-impact cross-validation and machine-checked Lean 4 equivalence suite comparing `IxCC`'s x86-64, SSE2/SSSE3, AES-NI, `PCLMULQDQ`, ADX/BMI1/BMI2, AVX2, AVX-512, and `Avx512.Ext` (NTT) semantics directly against Intel's machine-readable SDM XML specification (`github.com/intel/SDM`).

- **Zero TCB contamination:** Quarantined under `tools/ixcc-sdm/` (mirroring `tools/x86-model-diff/`). Never imported by `Ix`, `IxCC`, `IxCCCorrect`, `IxCCGrounding`, or the root `lakefile.lean`; adds zero dependencies to `IxCC/lakefile.lean`.
- **Closes `docs/ixcc-x86.md:94`'s primary Sail TCB gap:** Cross-validates **100% (`57/57 exact`)** of the Sail-unmapped `Table/Op.rows` (SSE2/SSSE3, `popcnt`, AES-NI, `pclmulqdq`, `lzcnt`/`tzcnt`, ADX, BMI2) plus all **30 `Avx2`**, **32 `Avx512`**, and **8 `Avx512.Ext`** NTT instructions — **`415/415` (`not_in_sdm_xml = 0`)**.
- **Machine-checked formal equivalence:** Proves **135 Lean 4 theorems** (`133` `ixcc_matches_sdm_*` equivalence proofs + `1` AVX-512 `VZEROUPPER` Intel SDM spec + `1` live `GAP-12` `LDMXCSR` bug witness), verified at compile time via `Lean.collectAxioms` and `#print axioms` to depend strictly on `⊆ [propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `bv_decide`, zero custom axioms).

---

## Upstream Attribution & Legal Hygiene

See [`NOTICE`](./NOTICE) for full license text.

| Component | Source | Exact Commit | License / Redistribution |
|---|---|---|---|
| SDM XML→Lean translator (`translate/`), interim XMLs (`interim/`), ISA runtime (`Isa.lean`, `Mem.lean`, `Env.lean`, `FormSimp.lean`) | `https://github.com/AeneasVerif/kraken` (`bugfinders/KrakenSDM`) | `0ed346cb96b11324208bfecc55392edd8e5a25c7` | MIT License (attributed in `NOTICE`) |
| Official Intel SDM machine-readable XML (`tool/sdm/`) | `https://github.com/intel/SDM` | `35eface1b7ee003a1cda95005ec5fd83de658a64` | © Intel Corporation — **never vendored or committed** (`.gitignore` excludes `tool/sdm/` and `IxCCSdm/Generated/`); fetched on demand via `tool/get-sdm.sh` |

Three instructions missing from the Intel SDM XML preview (`intel/SDM#11`) are supplied as faithful XML transcriptions under `interim/` (`NOP.xml`, `VZEROUPPER.xml`, `VPRORQ.xml`), adapted from KrakenSDM (`MIT`).

---

## Reproducing the Build, Differential Oracle, and Formal Proofs

Run from the repository root (requires `lean` matching `tools/ixcc-sdm/lean-toolchain` (`v4.37.1`), `python3`, `git`):

```bash
# 1. Fetch pinned Intel SDM XML (sparse checkout of commit 35eface1...)
./tools/ixcc-sdm/tool/get-sdm.sh

# 2. Generate IxCCSdm/Generated/{Types,Code}.lean (683 forms, 226 defs, 15 types)
python3 tools/ixcc-sdm/translate/generate.py
python3 tools/ixcc-sdm/translate/generate.py --check
(cd tools/ixcc-sdm/translate && python3 -m unittest test_translate)

# 3. Build library, all 135 formal proofs + compile-time axiom gate, and differential binary
lake -d tools/ixcc-sdm build

# 4. Run full Phase A differential oracle across all 415 instruction rows/ops (6,442 test cases)
LEAN_ABORT_ON_PANIC=1 tools/ixcc-sdm/.lake/build/bin/ixcc-sdm-diff --report-md tools/ixcc-sdm/report.md
```

---

## Phase A — Full Differential Oracle Coverage (`ixcc-sdm-diff`)

Full machine-generated output is recorded in [`report.md`](./report.md). Every single `IxCC` instruction row and vector op maps cleanly to Intel SDM XML (`not_in_sdm_xml = 0`):

| Instruction Family | Total | `exact` | `audited_refinement` | `sdm_mismatch_found` | `not_in_sdm_xml` | Test Cases |
|---|---:|---:|---:|---:|---:|---:|
| `Table/Op.rows` (All 345) | 345 | 304 | 41 | 0 | 0 | 6,265 |
| └ `Table/Op.rows` (**57 Sail-Unmapped**, `docs/ixcc-x86.md:94`) | 57 | **57** | 0 | 0 | 0 | 385 |
| `IxCC.X86.Avx2` (`Avx2Instr`, 30 ops) | 30 | **30** | 0 | 0 | 0 | 76 |
| `IxCC.X86.Avx2.Avx512` (`Avx512Instr`, 32 ops)* | 32 | 31 | 0 | 1 | 0 | 80 |
| `IxCC.X86.Avx2.Avx512.Ext` (`Avx512ExtInstr`, 8 NTT ops) | 8 | **8** | 0 | 0 | 0 | 21 |
| **ALL FAMILIES COMBINED** | **415** | **373** | **41** | **1** | **0** | **6,442** |

*\*Note on `Avx512Instr`: `IxCC.X86.Avx2.Avx512.Avx512Instr` defines 32 constructors (`vmovdqa64Load`..`vzeroupper`). On this branch's base commit (`cc3dbdea95`), `avx512[31] vzeroupper` reports `sdm_mismatch_found` because `ZmmRegisters.zeroAllUpper128` zeroes `zmm16..31[511:128]`; once `r.code < 16` gating lands, `ixcc-sdm-diff` dynamically reports `32/32 exact`.*

### Audited Refinements (`41` rows)

- **40 shift/rotate rows (`rows[157..196]`):** `shl`/`shr`/`sar`/`rol`/`ror` across `{w8, w16, w32, w64}` × `{MI, MC}`. `IxCC` soundly refines Intel SDM flag behavior by leaving undefined/edge-case flags as `none` (`count = 0`, `count > 1` `OF`, and `kraken#302` `count ≥ width` `CF` on 8/16-bit shifts).
- **1 bit-scan row (`row[273] bsr w64 RM`):** When `src = 0`, Intel SDM leaves destination undefined (`ZF = 1`); `IxCC` fail-closed traps with `undefinedCondition .eq` (sound refinement).

### Targeted Edge-Case Audits

| Audit ID | Target | Verdict | Summary |
|---|---|---|---|
| `EDGE-VZEROUPPER` | `VZEROUPPER` `zmm16..31[511:128]` | `sdm_mismatch_found` (on `cc3dbdea95`) | Caught pre-fix `ZmmRegisters.zeroAllUpper128` (`Avx512/Semantics.lean:38-40`) zeroing `zmm16..31`; Intel SDM preserves `zmm16..31` untouched. |
| `GAP-1` | Non-canonical `RET` (`0x0000800000000000`) | `audited_refinement` | `ByteEval` uses flat 64-bit RIP; `Spec.Deterministic.specStepCanonical` enforces 48-bit canonical RIP (`.nonCanonicalRip`) matching Intel SDM `#GP(0)`. |
| `GAP-12` | `LDMXCSR` reserved bits (`0xFFFF1F80`) | **`sdm_mismatch_found` (LIVE)** | `IxCC` (`Fp/Semantics.lean:310-313` & `ByteEval.lean:133-140`) loads `0xFFFF1F80` without faulting; Intel SDM `Check_MXCSR_Reserved_Bits` raises `#GP(0)`. |
| `KRAKEN-302` | 8/16-bit shift `CF` at `count = width` | `audited_refinement` | `IxCC` conservatively leaves `CF = none` whenever `count ≥ width.bits`, so compiled code never relies on `kraken#302` edge-case `CF`. |

---

## Phase B — Machine-Checked Formal Equivalence Theorems (`135` Theorems)

All 135 formal theorems are verified by the Lean 4.37.1 kernel and compile-time audited in [`IxCCSdm/Axioms.lean`](./IxCCSdm/Axioms.lean) (`Lean.collectAxioms` across all 135 names + `#print axioms` on 17 headline theorems), depending strictly on `⊆ [propext, Classical.choice, Quot.sound]`:

| Module | Theorems | Covered `IxCC` Families & Specs |
|---|---:|---|
| [`IxCCSdm/Proofs/Alu.lean`](./IxCCSdm/Proofs/Alu.lean) | 19 | `ADD`, `SUB`, `CMP`, `ADC`, `SBB`, `AND`, `OR`, `XOR`, `TEST`, `NOT`, `NEG`, `DEC`, `MOV`, `LEA`, `MOVZX`, `MOVSX`, `BSWAP`, `CDQ`, `CQO` |
| [`IxCCSdm/Proofs/AdxBmi.lean`](./IxCCSdm/Proofs/AdxBmi.lean) | 14 | `ADCX`/`ADOX` (helper + full-form 64-bit), `MULX` (helper + full-form 64-bit), `RORX`, `SHLX`, `SHRX`, `SARX`, `LZCNT`, `TZCNT`, `POPCNT`, `BSR` (nonzero) |
| [`IxCCSdm/Proofs/ShiftMul.lean`](./IxCCSdm/Proofs/ShiftMul.lean) | 13 | `SHL`, `SHR`, `SAR` (incl. `kraken#302` soundness), `ROL`, `ROR`, `IMUL` (single-op), `MUL`, `DIV`, `IDIV` (incl. `#DE` zero/overflow), `Condition_Holds` (all 10 codes), `SETcc`, `CMOVcc`, `Jcc` (not-taken) |
| [`IxCCSdm/Proofs/Simd.lean`](./IxCCSdm/Proofs/Simd.lean) | 34 | 17 SSE2/SSSE3 ops (`PXOR`, `POR`, `PAND`, `PADDB`, `PSUBB`, `PADDD`, `PSUBD`, `PADDQ`, `PSLLD`, `PSRLD`, `PUNPCKLDQ`, `PUNPCKHDQ`, `PSHUFD`, `PSHUFB`, `PCMPEQB`, `PCMPEQD`, `PMOVMSKB`), `clmul64` & `PCLMULQDQ`, FIPS-197 S-Box / InvS-Box / `GF(2^8)` multipliers (`×2,3,9,b,d,e`), and all 6 AES-NI ops (`AESENC_128`, `AESENC`, `AESENCLAST`, `AESDEC`, `AESDECLAST`, `AESIMC`, `AESKEYGENASSIST`) |
| [`IxCCSdm/Proofs/Avx.lean`](./IxCCSdm/Proofs/Avx.lean) (AVX2) | 23 | All 22 pure 256-bit AVX2 ops (`VPXOR`, `VPAND`, `VPOR`, `VPADDB`, `VPSUBB`, `VPADDW`, `VPMULLW`, `VPADDD`, `VPSUBD`, `VPADDQ`, `VPSLLD`, `VPSRLD`, `VPSLLQ`, `VPSRLQ`, `VPCMPEQB`, `VPCMPGTB`, `VPBROADCASTB` byte/xmm, `VPBROADCASTD`, `VPSHUFD`, `VPSHUFB`, `VPERM2I128`) + `Avx2State` `VZEROUPPER` |
| [`IxCCSdm/Proofs/Avx.lean`](./IxCCSdm/Proofs/Avx.lean) (AVX-512 Core) | 22 | `VPXORQ`, `VPANDQ`, `VPORQ`, `VPADDB`, `VPSUBB`, `VPADDD`, `VPSUBD`, `VPADDQ`, `VPSUBQ`, `VPMULLQ`, `VPSLLD`, `VPSRLD`, `VPSLLQ`, `VPSRLQ`, `VPRORQ`, `VPBROADCASTB/D/Q`, `VPSHUFB`, `VPERMB`, `VAESENC`, `VPCLMULQDQ` |
| [`IxCCSdm/Proofs/Avx.lean`](./IxCCSdm/Proofs/Avx.lean) (`Avx512.Ext` NTT) | 8 | **All 8** `IxMP` NTT ops: `VPMULUDQ`, `VPMINUQ`, `VPERMT2Q`, `VPBROADCASTQ` (GPR), `VPUNPCKLQDQ`, `VPUNPCKHQDQ`, `VSHUFI64X2`, `VINSERTI64X2` |
| [`IxCCSdm/Proofs/Avx.lean`](./IxCCSdm/Proofs/Avx.lean) (Spec & Witness) | 2 | `ixcc_sdm_vzeroupper_avx512_spec` (exact Intel SDM `zmm0..15` vs `zmm16..31` spec) + `ldmxcsr_reserved_bits_disagrees_with_sdm` (constructive live `GAP-12` bug witness) |
| **TOTAL** | **135** | **0 `sorry`, 0 `native_decide`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`** |

---

## `IxCC` ISA Discrepancies Caught Against Intel SDM XML

### 1. Live Bug (`GAP-12`): `LDMXCSR` Accepts Reserved MXCSR Bits `[31:16]` Without Faulting
- **Exact locations:**
  - `IxCC/IxCC/X86/Fp/Semantics.lean:310-313` (`execFpInstr .ldmxcsr`)
  - `IxCC/IxCC/X86/ByteEval.lean:133-140` (`fpStep` `decodeLdmxcsrAt` branch)
- **Intel SDM XML (`LDMXCSR.xml` → `Instr_LDMXCSR` → `Check_MXCSR_Reserved_Bits`):**
  ```
  IF (MXCSR[31:16] != 0) THEN #GP(0); FI;
  MXCSR := SRC[31:0];
  ```
- **`IxCC` behavior:** Loads `val : UInt32` (e.g. `0xFFFF1F80`) directly into `s.mxcsr` and returns `.ok`, never checking reserved bits `[31:16]`.
- **Formal witness:** `IxCCSdm.Proofs.ldmxcsr_reserved_bits_disagrees_with_sdm` (`IxCCSdm/Proofs/Avx.lean`).
- **Recommended fix:** Reject `(val &&& 0xFFFF0000) != 0` with a fault (`Fault` / `FpFault` / `SpecFault`) in both `Fp/Semantics.lean:310-313` and `ByteEval.lean:133-140` (and document/gate `MXCSR_MASK` reserved bits `[31:16]`).

### 2. Pre-Fix Discrepancy Caught on Base `cc3dbdea95`: `Avx512.vzeroupper` Zeroed `zmm16..31[511:128]`
- **Exact location (on `cc3dbdea95`):** `IxCC/IxCC/X86/Avx2/Avx512/Semantics.lean:38-40` (`ZmmRegisters.zeroAllUpper128`) & `IxCC/IxCC/X86/Avx2/Avx512/Proof.lean:907-911` (`vzeroupper_clears_upper`).
- **Intel SDM Vol. 2C (`VZEROUPPER`):** Only zeroes bits `[511:128]` of `zmm0..zmm15` (in 64-bit mode) and leaves `zmm16..zmm31` completely untouched.
- **Verification:** Caught dynamically by `ixcc-sdm-diff` (`avx512[31] vzeroupper` & `EDGE-VZEROUPPER`) and formally specified in `IxCCSdm.Proofs.ixcc_sdm_vzeroupper_avx512_spec` (written rebase-safely so `tools/ixcc-sdm` builds cleanly both pre-fix and post-fix).

---

## Package Layout

```text
tools/ixcc-sdm/
├── .gitignore              # Ignores .lake/, tool/sdm/, IxCCSdm/Generated/
├── NOTICE                  # Kraken MIT + Intel SDM XML attribution
├── README.md               # This guide
├── report.md               # Full Phase A differential verification report (415 rows/ops, 6,442 cases)
├── lean-toolchain          # leanprover/lean4:v4.37.1
├── lakefile.lean           # Quarantined package linking ../../IxCC (default targets: IxCCSdm + ixcc-sdm-diff)
├── tool/get-sdm.sh         # Pinned sparse checkout of intel/SDM @ 35eface1...
├── interim/                # Faithful XML transcriptions for intel/SDM#11 (NOP, VZEROUPPER, VPRORQ)
├── translate/              # Adapted KrakenSDM XML→Lean translator + 26-test unittest suite
├── IxCCSdm.lean            # Umbrella library module
└── IxCCSdm/
    ├── Mem.lean, Isa.lean, FormSimp.lean, Env.lean   # Adapted KrakenSDM runtime & execution monad
    ├── Bridge.lean         # IxCC <-> Intel SDM state/operand/register/flag bridge
    ├── DiffCore.lean       # Phase A differential runner across all 345 Table/Op.rows (incl. 57 Sail-unmapped)
    ├── DiffVec.lean        # Phase A differential runner across Avx2 (30), Avx512 (32), Avx512.Ext (8) + 4 edge audits
    ├── DiffMain.lean       # CLI entrypoint (`ixcc-sdm-diff [--report-md <path>]`)
    ├── Axioms.lean         # Compile-time `Lean.collectAxioms` gate over all 135 theorems + 17 `#print axioms`
    └── Proofs/
        ├── Core.lean       # Shared bitvector, fold, flag, and `Inv` proof library
        ├── Alu.lean        # 19 ALU / logic / move / BSWAP / CDQ / CQO proofs
        ├── AdxBmi.lean     # 14 ADX / BMI1 / BMI2 / ABM proofs
        ├── ShiftMul.lean   # 13 shift / rotate / mul / div / conditional proofs
        ├── Simd.lean       # 34 SSE2 / SSSE3 / PCLMULQDQ / FIPS-197 AES-NI proofs
        ├── Avx.lean        # 55 AVX2 + AVX-512 + Avx512.Ext NTT + VZEROUPPER spec + LDMXCSR witness proofs
        └── Headline.lean   # Per-family headline aggregations
```
