# IxCC vs. Intel SDM XML Differential Verification Report

- **Intel SDM XML pin:** `https://github.com/intel/SDM` @ `35eface1b7ee003a1cda95005ec5fd83de658a64`
- **Interim PDF specs (`intel/SDM#11`):** `NOP.xml`, `VZEROUPPER.xml`, `VPRORQ.xml` (MIT-licensed from `AeneasVerif/kraken` @ `0ed346cb96b11324208bfecc55392edd8e5a25c7`)
- **Generated SDM forms loaded:** 683

## Per-Family Coverage Summary

| Instruction Family | Total | `exact` | `audited_refinement` | `sdm_mismatch_found` | `not_in_sdm_xml` | Test Cases |
|---|---:|---:|---:|---:|---:|---:|
| Table/Op.rows (All 345) | 345 | 304 | 41 | 0 | 0 | 6265 |
| Table/Op.rows (57 Sail-Unmapped) | 57 | 57 | 0 | 0 | 0 | 385 |
| IxCC.X86.Avx2 (30 ops) | 30 | 30 | 0 | 0 | 0 | 76 |
| IxCC.X86.Avx2.Avx512 (32 ops) | 32 | 31 | 0 | 1 | 0 | 80 |
| IxCC.X86.Avx2.Avx512.Ext (8 NTT ops) | 8 | 8 | 0 | 0 | 0 | 21 |
| **ALL FAMILIES COMBINED** | 415 | 373 | 41 | 1 | 0 | 6442 |

## Targeted Architectural Edge-Case Audits

| Audit ID | Edge Case | Verdict | IxCC Behavior | Intel SDM Behavior | Finding |
|---|---|---|---|---|---|
| `EDGE-VZEROUPPER` | VZEROUPPER upper bits of zmm16..31 | `sdm_mismatch_found` | Avx512State zeroes zmm16..31[511:128] (zmm17 hi256=0x0) | Intel SDM VZEROUPPER preserves zmm16..31 untouched (zmm17 hi256=0xffffffffffffffff7fffffffffffffff8000000000000000fedcba9876543210) | LIVE IXCC BUG at IxCC/IxCC/X86/Avx2/Avx512/Semantics.lean:38-40 (ZmmRegisters.zeroAllUpper128) & Proof.lean:907-911 (vzeroupper_clears_upper): must gate clearing on r.code < 16. |
| `GAP-1` | Non-canonical RET target (0x0000800000000000) | `audited_refinement` | ByteEval=ok(rip=0x0000800000000000); specStepCanonical=IxCC.X86.Spec.SpecFault.nonCanonicalRip 140737488355328 | IxCCSdm.Spec.FormName.RET_NEAR raised #GP | ByteEval uses flat 64-bit RIP without canonicality check (safe under verified user-space Low RIP), whereas Spec.Deterministic.specStepCanonical enforces canonical 48-bit RIP and raises .nonCanonicalRip matching Intel SDM #GP(0). |
| `GAP-12` | LDMXCSR valid (0x1F80) vs reserved bits (0xFFFF1F80) | `sdm_mismatch_found` | valid(0x1F80)=ok(mxcsr=0x1f80); reserved(0xFFFF1F80)=ok(mxcsr=0xffff1f80) | valid(0x1F80)=ok(mxcsr=0x1f80); reserved(0xFFFF1F80)=#GP | LIVE IXCC GAP/BUG at IxCC/IxCC/X86/ByteEval.lean:133-140 (fpStep) & IxCC/IxCC/X86/Fp/Semantics.lean:310-313 (execFpInstr .ldmxcsr): accepts reserved MXCSR[31:16] bits without faulting, whereas Intel SDM LDMXCSR Check_MXCSR_Reserved_Bits raises #GP(0) whenever bits[31:16] != 0. |
| `KRAKEN-302` | 8/16-bit shift CF when masked count >= width (count=8 on w8) | `audited_refinement` | IxCC leaves CF=none (undefined) for shl/shr/sar whenever count >= width.bits | shl8/c=8: ixCF=? sdmCF=1; shr8/c=8: ixCF=? sdmCF=1; sar8/c=8: ixCF=? sdmCF=1 | Sound refinement: Intel SDM pseudocode defines CF for shl/shr (last bit shifted out at count=width) and sar (sign bit); IxCC conservatively marks CF=none so compiled code never relies on kraken#302 edge-case CF. |

## Discrepancies & Non-Exact Findings (`sdm_mismatch_found` / `not_in_sdm_xml`: 1)

### [Avx512] `vzeroupper` (avx512[31]) — `sdm_mismatch_found`
- Matched SDM forms: `IxCCSdm.Spec.FormName.VZEROUPPER`
- Audit note: LIVE IXCC BUG: Avx512/Semantics.lean:38-40 zeroAllUpper128 zeroes zmm16..31[511:128]; Intel SDM VZEROUPPER leaves zmm16..31 unchanged
- `zmm(zmm16)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xba06d39eedb906a0a6af37bfc95059c0` vs SDM=`0x2e147ad9c82d13e01abcdefaa3c467000765431b7f5bba20f40da73c5af30d40e0b60b5d368a6060cd5e6f7e1221b380ba06d39eedb906a0a6af37bfc95059c0`
- `zmm(zmm17)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0x1122334455667788deadbeefcafebabe` vs SDM=`0xffffffffffffffff7fffffffffffffff8000000000000000fedcba9876543210010203040506070899aabbccddeeff001122334455667788deadbeefcafebabe`
- `zmm(zmm18)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xa0000000000000001` vs SDM=`0x7000000000000000e0000000000000005000000000000000c0000000000000003000000000000000a0000000000000001`
- `zmm(zmm19)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xbd70a3d58abc706daa1907f66653c38d` vs SDM=`0x317e4b1065307dad1e26af3140c7d0cd0acf13521c5f23edf7777772f7f6770de41fdb93d38dca2dd0c83fb4af251d4dbd70a3d58abc706daa1907f66653c38d`
- `zmm(zmm20)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xbe93e93d14683e5cab3c4d5defff917c` vs SDM=`0x32a19077eedc4b9c1f49f498ca739ebc0bf258b9a60af1dcf89abcda81a244fce54320fb5d39981cd1eb851c38d0eb3cbe93e93d14683e5cab3c4d5defff917c`
- `zmm(zmm21)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xbfb72ea49e140c4bac5f92c579ab5f6b` vs SDM=`0x33c4d5df7888198b206d3a00541f6cab0d159e212fb6bfcbf9be02420b4e12ebe6666662e6e5660bd30eca83c27cb92bbfb72ea49e140c4bac5f92c579ab5f6b`
- `zmm(zmm22)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xc0da740c27bfda3aad82d82d03572d5a` vs SDM=`0x34e81b470233e77a21907f67ddcb3a9a0e38e388b9628dbafae147a994f9e0dae789abca709133fad4320feb4c28871ac0da740c27bfda3aad82d82d03572d5a`
- `zmm(zmm23)` (`vzeroupper-0`, bytes `c5 f8 77`, form `IxCCSdm.Spec.FormName.VZEROUPPER`): IxCC=`0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa` vs SDM=`0xfedcba987654321123456789abcdef0ffffffffffffffffeeeeeeeeeeeeeeeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa`


## Audited Refinements (`41` rows)

- `Table.Op` `row[157]` `shl w8 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[158]` `shl w8 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[159]` `shl w16 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[160]` `shl w16 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[161]` `shl w32 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[162]` `shl w32 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[163]` `shl w64 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[164]` `shl w64 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[165]` `shr w8 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[166]` `shr w8 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[167]` `shr w16 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[168]` `shr w16 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[169]` `shr w32 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[170]` `shr w32 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[171]` `shr w64 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[172]` `shr w64 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[173]` `sar w8 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[174]` `sar w8 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[175]` `sar w16 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[176]` `sar w16 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[177]` `sar w32 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[178]` `sar w32 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[179]` `sar w64 MI`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[180]` `sar w64 MC`: shift flag refinement (count=0 / count>=width CF [kraken#302] / count>1 OF)
- `Table.Op` `row[181]` `rol w8 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[182]` `rol w8 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[183]` `rol w16 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[184]` `rol w16 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[185]` `rol w32 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[186]` `rol w32 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[187]` `rol w64 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[188]` `rol w64 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[189]` `ror w8 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[190]` `ror w8 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[191]` `ror w16 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[192]` `ror w16 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[193]` `ror w32 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[194]` `ror w32 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[195]` `ror w64 MI`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[196]` `ror w64 MC`: rotate flag refinement (count%width=0 CF/OF)
- `Table.Op` `row[273]` `bsr w64 RM`: bsr src=0 UB refinement (SDM dst/flags undef; IxCC traps undefinedCondition .eq)

## 57 Sail-Unmapped Rows (`docs/ixcc-x86.md:94`) — Detailed Intel SDM Coverage

| Row | Instruction | Verdict | Cases | Intel SDM XML Form(s) |
|---|---|---|---:|---|
| `row[288]` | `movdqu w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVDQU_XMMdq_MEMdq` |
| `row[289]` | `movdqu w64 MR` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVDQU_MEMdq_XMMdq` |
| `row[290]` | `movdqa w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVDQA_XMMdq_XMMdq_0F6F` |
| `row[291]` | `pxor w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PXOR_XMMdq_XMMdq` |
| `row[292]` | `por w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.POR_XMMdq_XMMdq` |
| `row[293]` | `pand w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PAND_XMMdq_XMMdq` |
| `row[294]` | `paddb w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PADDB_XMMdq_XMMdq` |
| `row[295]` | `paddd w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PADDD_XMMdq_XMMdq` |
| `row[296]` | `paddq w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PADDQ_XMMdq_XMMdq` |
| `row[297]` | `psubb w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PSUBB_XMMdq_XMMdq` |
| `row[298]` | `psubd w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PSUBD_XMMdq_XMMdq` |
| `row[299]` | `pslld w64 MI8` | `exact` | 6 | `IxCCSdm.Spec.FormName.PSLLD_XMMdq_IMMb` |
| `row[300]` | `psrld w64 MI8` | `exact` | 6 | `IxCCSdm.Spec.FormName.PSRLD_XMMdq_IMMb` |
| `row[301]` | `punpckldq w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PUNPCKLDQ_XMMdq_XMMq` |
| `row[302]` | `punpckhdq w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PUNPCKHDQ_XMMdq_XMMq` |
| `row[303]` | `pshufd w64 RMI8` | `exact` | 2 | `IxCCSdm.Spec.FormName.PSHUFD_XMMdq_XMMdq_IMMb` |
| `row[304]` | `pcmpeqb w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PCMPEQB_XMMdq_XMMdq` |
| `row[305]` | `pcmpeqd w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.PCMPEQD_XMMdq_XMMdq` |
| `row[306]` | `pmovmskb w32 RM` | `exact` | 5 | `IxCCSdm.Spec.FormName.PMOVMSKB_GPR32_XMMdq` |
| `row[307]` | `movd w32 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVD_XMMdq_GPR32_0, IxCCSdm.Spec.FormName.MOVD_XMMdq_MEMd_4` |
| `row[308]` | `movd w32 MR` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVD_GPR32_XMMd_0, IxCCSdm.Spec.FormName.MOVD_MEMd_XMMd_4` |
| `row[309]` | `movq w64 RM` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVQ_XMMdq_GPR64, IxCCSdm.Spec.FormName.MOVQ_XMMdq_MEMq_0F6E_3` |
| `row[310]` | `movq w64 MR` | `exact` | 2 | `IxCCSdm.Spec.FormName.MOVQ_GPR64_XMMq, IxCCSdm.Spec.FormName.MOVQ_MEMq_XMMq_0F7E_3` |
| `row[311]` | `pshufb w64 RM` | `exact` | 3 | `IxCCSdm.Spec.FormName.PSHUFB_XMMdq_XMMdq` |
| `row[312]` | `popcnt w32 RM` | `exact` | 10 | `IxCCSdm.Spec.FormName.POPCNT_GPRv_GPRv, IxCCSdm.Spec.FormName.POPCNT_GPRv_MEMv` |
| `row[313]` | `popcnt w64 RM` | `exact` | 10 | `IxCCSdm.Spec.FormName.POPCNT_GPRv_GPRv, IxCCSdm.Spec.FormName.POPCNT_GPRv_MEMv` |
| `row[314]` | `aesenc w64 RM` | `exact` | 3 | `IxCCSdm.Spec.FormName.AESENC_XMMdq_XMMdq` |
| `row[315]` | `aesenclast w64 RM` | `exact` | 3 | `IxCCSdm.Spec.FormName.AESENCLAST_XMMdq_XMMdq` |
| `row[316]` | `aesdec w64 RM` | `exact` | 3 | `IxCCSdm.Spec.FormName.AESDEC_XMMdq_XMMdq` |
| `row[317]` | `aesdeclast w64 RM` | `exact` | 3 | `IxCCSdm.Spec.FormName.AESDECLAST_XMMdq_XMMdq` |
| `row[318]` | `aesimc w64 RM` | `exact` | 3 | `IxCCSdm.Spec.FormName.AESIMC_XMMdq_XMMdq` |
| `row[319]` | `aeskeygenassist w64 RMI8` | `exact` | 7 | `IxCCSdm.Spec.FormName.AESKEYGENASSIST_XMMdq_XMMdq_IMMb` |
| `row[320]` | `rorx w32 RMI8` | `exact` | 5 | `IxCCSdm.Spec.FormName.RORX_GPR32d_GPR32d_IMMb_1, IxCCSdm.Spec.FormName.RORX_GPR32d_MEMd_IMMb_1` |
| `row[321]` | `rorx w64 RMI8` | `exact` | 5 | `IxCCSdm.Spec.FormName.RORX_GPR64q_GPR64q_IMMb, IxCCSdm.Spec.FormName.RORX_GPR64q_MEMq_IMMb` |
| `row[322]` | `shlx w32 RMV` | `exact` | 8 | `IxCCSdm.Spec.FormName.SHLX_GPR32d_GPR32d_GPR32d_1, IxCCSdm.Spec.FormName.SHLX_GPR32d_MEMd_GPR32d_1` |
| `row[323]` | `shlx w64 RMV` | `exact` | 8 | `IxCCSdm.Spec.FormName.SHLX_GPR64q_GPR64q_GPR64q, IxCCSdm.Spec.FormName.SHLX_GPR64q_MEMq_GPR64q` |
| `row[324]` | `shrx w32 RMV` | `exact` | 8 | `IxCCSdm.Spec.FormName.SHRX_GPR32d_GPR32d_GPR32d_1, IxCCSdm.Spec.FormName.SHRX_GPR32d_MEMd_GPR32d_1` |
| `row[325]` | `shrx w64 RMV` | `exact` | 8 | `IxCCSdm.Spec.FormName.SHRX_GPR64q_GPR64q_GPR64q, IxCCSdm.Spec.FormName.SHRX_GPR64q_MEMq_GPR64q` |
| `row[326]` | `sarx w32 RMV` | `exact` | 8 | `IxCCSdm.Spec.FormName.SARX_GPR32d_GPR32d_GPR32d_1, IxCCSdm.Spec.FormName.SARX_GPR32d_MEMd_GPR32d_1` |
| `row[327]` | `sarx w64 RMV` | `exact` | 8 | `IxCCSdm.Spec.FormName.SARX_GPR64q_GPR64q_GPR64q, IxCCSdm.Spec.FormName.SARX_GPR64q_MEMq_GPR64q` |
| `row[328]` | `mulx w32 VRM` | `exact` | 11 | `IxCCSdm.Spec.FormName.MULX_GPR32d_GPR32d_GPR32d_1, IxCCSdm.Spec.FormName.MULX_GPR32d_GPR32d_MEMd_1` |
| `row[329]` | `mulx w64 VRM` | `exact` | 11 | `IxCCSdm.Spec.FormName.MULX_GPR64q_GPR64q_GPR64q, IxCCSdm.Spec.FormName.MULX_GPR64q_GPR64q_MEMq` |
| `row[330]` | `adcx w32 RM` | `exact` | 20 | `IxCCSdm.Spec.FormName.ADCX_GPR32d_GPR32d, IxCCSdm.Spec.FormName.ADCX_GPR32d_MEMd` |
| `row[331]` | `adcx w64 RM` | `exact` | 20 | `IxCCSdm.Spec.FormName.ADCX_GPR64q_GPR64q, IxCCSdm.Spec.FormName.ADCX_GPR64q_MEMq` |
| `row[332]` | `adox w32 RM` | `exact` | 20 | `IxCCSdm.Spec.FormName.ADOX_GPR32d_GPR32d, IxCCSdm.Spec.FormName.ADOX_GPR32d_MEMd` |
| `row[333]` | `adox w64 RM` | `exact` | 20 | `IxCCSdm.Spec.FormName.ADOX_GPR64q_GPR64q, IxCCSdm.Spec.FormName.ADOX_GPR64q_MEMq` |
| `row[334]` | `cdq w32 ZO` | `exact` | 7 | `IxCCSdm.Spec.FormName.CDQ_2` |
| `row[335]` | `cqo w64 ZO` | `exact` | 7 | `IxCCSdm.Spec.FormName.CQO` |
| `row[336]` | `idiv w32 M` | `exact` | 12 | `IxCCSdm.Spec.FormName.IDIV_GPRv, IxCCSdm.Spec.FormName.IDIV_MEMv` |
| `row[337]` | `idiv w64 M` | `exact` | 12 | `IxCCSdm.Spec.FormName.IDIV_GPRv, IxCCSdm.Spec.FormName.IDIV_MEMv` |
| `row[338]` | `lzcnt w32 RM` | `exact` | 10 | `IxCCSdm.Spec.FormName.LZCNT_GPRv_GPRv, IxCCSdm.Spec.FormName.LZCNT_GPRv_MEMv` |
| `row[339]` | `lzcnt w64 RM` | `exact` | 10 | `IxCCSdm.Spec.FormName.LZCNT_GPRv_GPRv, IxCCSdm.Spec.FormName.LZCNT_GPRv_MEMv` |
| `row[340]` | `tzcnt w32 RM` | `exact` | 10 | `IxCCSdm.Spec.FormName.TZCNT_GPRv_GPRv, IxCCSdm.Spec.FormName.TZCNT_GPRv_MEMv` |
| `row[341]` | `tzcnt w64 RM` | `exact` | 10 | `IxCCSdm.Spec.FormName.TZCNT_GPRv_GPRv, IxCCSdm.Spec.FormName.TZCNT_GPRv_MEMv` |
| `row[342]` | `pclmulqdq w64 RMI8` | `exact` | 11 | `IxCCSdm.Spec.FormName.PCLMULQDQ_XMMdq_XMMdq_IMMb` |
| `row[343]` | `dec w32 M` | `exact` | 17 | `IxCCSdm.Spec.FormName.DEC_GPRv_FFr1, IxCCSdm.Spec.FormName.DEC_MEMv` |
| `row[344]` | `dec w64 M` | `exact` | 17 | `IxCCSdm.Spec.FormName.DEC_GPRv_FFr1, IxCCSdm.Spec.FormName.DEC_MEMv` |

## AVX2 (30 Ops) — Detailed Intel SDM Coverage

| Op | Verdict | Cases | Intel SDM XML Form(s) |
|---|---|---:|---|
| `vmovdquRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VMOVDQU_YMMqq_YMMqq_6F` |
| `vmovdquLoad` | `exact` | 2 | `IxCCSdm.Spec.FormName.VMOVDQU_YMMqq_MEMqq` |
| `vmovdquStore` | `exact` | 2 | `IxCCSdm.Spec.FormName.VMOVDQU_MEMqq_YMMqq` |
| `vmovdqaRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VMOVDQA_YMMqq_YMMqq_6F` |
| `vmovdqaLoad` | `exact` | 3 | `IxCCSdm.Spec.FormName.VMOVDQA_YMMqq_MEMqq` |
| `vmovdqaStore` | `exact` | 3 | `IxCCSdm.Spec.FormName.VMOVDQA_MEMqq_YMMqq` |
| `vpaddd` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDD_YMMqq_YMMqq_YMMqq` |
| `vpaddq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDQ_YMMqq_YMMqq_YMMqq` |
| `vpsubd` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSUBD_YMMqq_YMMqq_YMMqq` |
| `vpxor` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPXOR_YMMqq_YMMqq_YMMqq` |
| `vpand` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPAND_YMMqq_YMMqq_YMMqq` |
| `vpor` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPOR_YMMqq_YMMqq_YMMqq` |
| `vpslldImm` | `exact` | 5 | `IxCCSdm.Spec.FormName.VPSLLD_YMMqq_YMMqq_IMMb` |
| `vpsrldImm` | `exact` | 5 | `IxCCSdm.Spec.FormName.VPSRLD_YMMqq_YMMqq_IMMb` |
| `vpsllqImm` | `exact` | 5 | `IxCCSdm.Spec.FormName.VPSLLQ_YMMqq_YMMqq_IMMb` |
| `vpsrlqImm` | `exact` | 5 | `IxCCSdm.Spec.FormName.VPSRLQ_YMMqq_YMMqq_IMMb` |
| `vpshufd` | `exact` | 3 | `IxCCSdm.Spec.FormName.VPSHUFD_YMMqq_YMMqq_IMMb` |
| `vpshufb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSHUFB_YMMqq_YMMqq_YMMqq` |
| `vperm2i128` | `exact` | 4 | `IxCCSdm.Spec.FormName.VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb` |
| `vzeroupper` | `exact` | 1 | `IxCCSdm.Spec.FormName.VZEROUPPER` |
| `vpbroadcastdRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTD_YMMqq_XMMd` |
| `vpbroadcastdMem` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTD_YMMqq_MEMd` |
| `vpaddb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDB_YMMqq_YMMqq_YMMqq` |
| `vpsubb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSUBB_YMMqq_YMMqq_YMMqq` |
| `vpcmpeqb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPCMPEQB_YMMqq_YMMqq_YMMqq` |
| `vpcmpgtb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPCMPGTB_YMMqq_YMMqq_YMMqq` |
| `vpbroadcastbRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTB_YMMqq_XMMb` |
| `vpbroadcastbMem` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTB_YMMqq_MEMb` |
| `vpaddw` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDW_YMMqq_YMMqq_YMMqq` |
| `vpmullw` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPMULLW_YMMqq_YMMqq_YMMqq` |

## AVX-512 (32 Ops) — Detailed Intel SDM Coverage

| Op | Verdict | Cases | Intel SDM XML Form(s) |
|---|---|---:|---|
| `vmovdqu64RR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VMOVDQU64_ZMMu64_MASKmskw_ZMMu64_AVX512_MASK_0` |
| `vmovdqu64Load` | `exact` | 3 | `IxCCSdm.Spec.FormName.VMOVDQU64_ZMMu64_MASKmskw_MEMu64_AVX512_MASK` |
| `vmovdqu64Store` | `exact` | 3 | `IxCCSdm.Spec.FormName.VMOVDQU64_MEMu64_MASKmskw_ZMMu64_AVX512_MASK` |
| `vmovdqa64RR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VMOVDQA64_ZMMu64_MASKmskw_ZMMu64_AVX512_MASK_0` |
| `vmovdqa64Load` | `exact` | 3 | `IxCCSdm.Spec.FormName.VMOVDQA64_ZMMu64_MASKmskw_MEMu64_AVX512_MASK` |
| `vmovdqa64Store` | `exact` | 3 | `IxCCSdm.Spec.FormName.VMOVDQA64_MEMu64_MASKmskw_ZMMu64_AVX512_MASK` |
| `vpaddq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpsubq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSUBQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpaddd` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK` |
| `vpsubd` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSUBD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK` |
| `vpaddb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPADDB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK` |
| `vpsubb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSUBB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK` |
| `vpxorq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPXORQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpandq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPANDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vporq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPORQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpsllqImm` | `exact` | 4 | `IxCCSdm.Spec.FormName.VPSLLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK` |
| `vpsrlqImm` | `exact` | 4 | `IxCCSdm.Spec.FormName.VPSRLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK` |
| `vprorqImm` | `exact` | 5 | `IxCCSdm.Spec.FormName.VPRORQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK` |
| `vpslldImm` | `exact` | 4 | `IxCCSdm.Spec.FormName.VPSLLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK` |
| `vpsrldImm` | `exact` | 4 | `IxCCSdm.Spec.FormName.VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK` |
| `vpshufb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPSHUFB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK` |
| `vpbroadcastqRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTQ_ZMMu64_MASKmskw_XMMu64_AVX512_MASK` |
| `vpbroadcastqMem` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTQ_ZMMu64_MASKmskw_MEMu64_AVX512_MASK` |
| `vpbroadcastdRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTD_ZMMu32_MASKmskw_XMMu32_AVX512_MASK` |
| `vpbroadcastdMem` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTD_ZMMu32_MASKmskw_MEMu32_AVX512_MASK` |
| `vpbroadcastbRR` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTB_ZMMu8_MASKmskw_XMMu8_AVX512_MASK` |
| `vpbroadcastbMem` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPBROADCASTB_ZMMu8_MASKmskw_MEMu8_AVX512_MASK` |
| `vaesenc` | `exact` | 2 | `IxCCSdm.Spec.FormName.VAESENC_ZMMu128_ZMMu128_ZMMu128_AVX512` |
| `vpclmulqdq` | `exact` | 4 | `IxCCSdm.Spec.FormName.VPCLMULQDQ_ZMMu128_ZMMu64_ZMMu64_IMM8_AVX512` |
| `vpmullq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPMULLQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpermb` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPERMB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK` |
| `vzeroupper` | `sdm_mismatch_found` | 1 | `IxCCSdm.Spec.FormName.VZEROUPPER` |

## Avx512.Ext (8 NTT Ops) — Detailed Intel SDM Coverage

| Op | Verdict | Cases | Intel SDM XML Form(s) |
|---|---|---:|---|
| `vpmuludq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPMULUDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpminuq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPMINUQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpermt2q` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPERMT2Q_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpbroadcastqGPR` | `exact` | 3 | `IxCCSdm.Spec.FormName.VPBROADCASTQ_ZMMu64_MASKmskw_GPR64u64_AVX512_MASK` |
| `vpunpcklqdq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPUNPCKLQDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vpunpckhqdq` | `exact` | 2 | `IxCCSdm.Spec.FormName.VPUNPCKHQDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK` |
| `vshufi64x2` | `exact` | 4 | `IxCCSdm.Spec.FormName.VSHUFI64X2_ZMMu64_MASKmskw_ZMMu64_ZMMu64_IMM8_AVX512_MASK` |
| `vinserti64x2Mem` | `exact` | 4 | `IxCCSdm.Spec.FormName.VINSERTI64X2_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK` |
