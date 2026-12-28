import Lean
import IxCCSdm.Proofs.Headline

/-!
# Compile-Time Axiom Audit Gate (`IxCCSdm.Axioms`)

Verifies at compile time via `Lean.collectAxioms` that EVERY SINGLE ONE of the 135 exported
`IxCCSdm.Proofs` equivalence & bug-witness theorems (and all aggregated headline suites) uses
strictly `⊆ [propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool`
(`native_decide`), zero `Lean.trustCompiler`, zero `bv_decide`, and zero custom axioms!
-/

set_option autoImplicit false

open Lean Elab Command

#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    -- ALU / Data Movement (19)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_add,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_sub,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_cmp,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_adc,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_sbb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_and,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_or,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_xor,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_test,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_not,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_neg,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_dec,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_mov,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_lea,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_movzx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_movsx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_bswap,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_cdq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_cqo,
    -- ADX / BMI1 / BMI2 / ABM (14)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_adcx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_adox,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_adcx_form64,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_adox_form64,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_mulx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_mulx_form64,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_rorx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_shlx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_shrx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_sarx,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_lzcnt,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_tzcnt,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_popcnt,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_bsr_nonzero,
    -- Shifts / Rotates / Mul / Div / Conditionals (13)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_shl,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_shr,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_sar,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_rol,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ror,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_imul_single,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_mul,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_div,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_idiv,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_cond,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_setcc,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_cmovcc,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_jcc_not_taken,
    -- SSE2 / SSSE3 / PCLMULQDQ / FIPS-197 AES-NI (34)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pxor,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_por,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pand,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_paddb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_psubb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_paddd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_psubd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_paddq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pslld,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_psrld,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_punpckldq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_punpckhdq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pshufd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pshufb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pcmpeqb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pcmpeqd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pmovmskb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_clmul64,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_pclmulqdq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_sbox,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_inv_sbox,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_ffmul_2,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_ffmul_3,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_ffmul_9,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_ffmul_b,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_ffmul_d,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aes_ffmul_e,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aesenc_128,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aesenc,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aesenclast,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aesdec,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aesdeclast,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aesimc,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_aeskeygenassist,
    -- AVX2 (23)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpxor,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpand,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpor,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpaddb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpsubb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpaddw,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpmullw,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpaddd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpsubd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpaddq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpslld,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpsrld,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpsllq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpsrlq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpcmpeqb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpcmpgtb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpbroadcastb_byte,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpbroadcastb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpbroadcastd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpshufd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vpshufb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vperm2i128,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vzeroupper,
    -- AVX-512 Core (22)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpxorq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpandq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vporq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpaddb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpsubb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpaddd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpsubd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpaddq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpsubq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpmullq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpslld,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpsrld,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpsllq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpsrlq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vprorq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpbroadcastb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpbroadcastd,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpbroadcastq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpshufb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpermb,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vaesenc,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpclmulqdq,
    -- Avx512.Ext NTT (8)
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpmuludq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpminuq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpermt2q,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpbroadcastqGPR,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpunpcklqdq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpunpckhqdq,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vshufi64x2,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_ext_vinserti64x2,
    -- AVX-512 VZEROUPPER Spec & GAP-12 LDMXCSR Equivalence (2)
    ``IxCCSdm.Proofs.ixcc_sdm_vzeroupper_avx512_spec,
    ``IxCCSdm.Proofs.ixcc_sdm_ldmxcsr_reserved_bits_matches_sdm,
    -- Headline Suites
    ``IxCCSdm.Proofs.ixcc_matches_sdm_alu_suite,
    ``IxCCSdm.Proofs.ixcc_matches_sdm_bug_witnesses
  ]
  for nm in targets do
    let axs ← collectAxioms nm
    for ax in axs do
      if !allowed.contains ax then
        throwError "FORBIDDEN AXIOM {ax} in theorem {nm}"

#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_adcx_form64
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_adox_form64
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_mulx_form64
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_shl
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_div
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_idiv
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_pclmulqdq
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_aesenc
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_aeskeygenassist
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_avx2_vzeroupper
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vaesenc
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_avx512_vpclmulqdq
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpmuludq
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_ext_vpermt2q
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_ext_vshufi64x2
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_ext_vinserti64x2
#print axioms IxCCSdm.Proofs.ixcc_sdm_ldmxcsr_reserved_bits_matches_sdm
#print axioms IxCCSdm.Proofs.ixcc_matches_sdm_bug_witnesses
