import IxCC.X86.Avx2.Avx512.Ext
import IxCC.X86.IxMP.Algs
import IxCC.X86.IxMP.Machine
import IxCC.X86.IxMP.LimbKernels
import IxCC.X86.IxMP.AddMulKernels
import IxCC.X86.IxMP.NttScalarKernels
import IxCC.X86.IxMP.NttAvx512Pointwise
import IxCC.X86.IxMP.NttAvx512Kernels
import IxCC.X86.IxMP.Emit

/-!
# Axiom Fence: Certified x86-64 ADX/BMI2 & AVX-512 IxMP Kernels (`IxCCTests.Fences.IxMPAsm`)

Verifies that EVERY public refinement, EVEX extension, algebraic, and ELF64 certification
theorem across `IxCC.X86.Avx2.Avx512.Ext` and `IxCC.X86.IxMP.*` strictly depends only on
subsets of `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool`
/ `Lean.trustCompiler`, zero custom axioms.
-/

/-! ## 1. EVEX.512 Instruction Extensions (`IxCC.X86.Avx2.Avx512.Ext`) -/

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.decodeExt_encodeExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.decodeExt_encodeExt

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.avx512_decode_none_of_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.avx512_decode_none_of_ext

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vpmuludq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vpmuludq

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vpminuq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vpminuq

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vpermt2q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vpermt2q

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vpbroadcastqGPR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vpbroadcastqGPR

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vpunpcklqdq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vpunpcklqdq

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vpunpckhqdq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vpunpckhqdq

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane64_vshufi64x2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane64_vshufi64x2

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.lane128_vinserti64x2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.lane128_vinserti64x2

/-- info: 'IxCC.X86.Avx2.Avx512.Ext.execExtInstr_preserves_gprs_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.Avx512.Ext.execExtInstr_preserves_gprs_flags

/-! ## 2. Algebraic & 32-Bit Limb-Split Identities (`IxCC.X86.IxMP.Algs`) -/

/-- info: 'IxCC.X86.IxMP.Algs.add2Q_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Algs.add2Q_eq_min

/-- info: 'IxCC.X86.IxMP.Algs.sub2Q_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Algs.sub2Q_eq_min

/-- info: 'IxCC.X86.IxMP.Algs.sub2Q_eq_cmov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Algs.sub2Q_eq_cmov

/-- info: 'IxCC.X86.IxMP.Algs.mulWideUDQ_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Algs.mulWideUDQ_exact

/-- info: 'IxCC.X86.IxMP.Algs.mulShoup_udq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Algs.mulShoup_udq_eq

/-- info: 'IxCC.X86.IxMP.Algs.mulMont_udq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Algs.mulMont_udq_eq

/-! ## 3. Certified Scalar ADX/BMI2 Limb Kernels (`LimbKernels`, `AddMulKernels`) -/

/-- info: 'IxCC.X86.IxMP.LimbKernels.ixmp_add_n_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.LimbKernels.ixmp_add_n_spec

/-- info: 'IxCC.X86.IxMP.LimbKernels.ixmp_add_n_refines_addW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.LimbKernels.ixmp_add_n_refines_addW

/-- info: 'IxCC.X86.IxMP.LimbKernels.ixmp_sub_n_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.LimbKernels.ixmp_sub_n_spec

/-- info: 'IxCC.X86.IxMP.LimbKernels.ixmp_sub_n_refines_subW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.LimbKernels.ixmp_sub_n_refines_subW

/-- info: 'IxCC.X86.IxMP.AddMulKernels.ixmp_addmul1_adx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.AddMulKernels.ixmp_addmul1_adx_spec

/--
info: 'IxCC.X86.IxMP.AddMulKernels.ixmp_addmul1_adx_refines_addMulRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.AddMulKernels.ixmp_addmul1_adx_refines_addMulRow

/-- info: 'IxCC.X86.IxMP.AddMulKernels.ixmp_addmul2_adx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.AddMulKernels.ixmp_addmul2_adx_spec

/--
info: 'IxCC.X86.IxMP.AddMulKernels.ixmp_addmul2_adx_refines_addMul2Row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.AddMulKernels.ixmp_addmul2_adx_refines_addMul2Row

/-! ## 4. Certified Scalar NTT Kernels (`NttScalarKernels`) -/

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_mul_scalar_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_mul_scalar_refines

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_mul_scalar_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_mul_scalar_refines_U32

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_sqr_scalar_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_sqr_scalar_refines

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_sqr_scalar_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_pointwise_sqr_scalar_refines_U32

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_last2_scalar_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_last2_scalar_refines

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_last2_scalar_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_last2_scalar_refines_U32

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_first2_scalar_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_first2_scalar_refines

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_first2_scalar_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_first2_scalar_refines_U32

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_r4_scalar_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_r4_scalar_refines

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_r4_scalar_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dif_r4_scalar_refines_U32

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_r4_scalar_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_r4_scalar_refines

/--
info: 'IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_r4_scalar_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttScalarKernels.ixmp_ntt_dit_r4_scalar_refines_U32

/-! ## 5. Certified 8-Wide AVX-512 NTT Kernels (`NttAvx512Pointwise`, `NttAvx512Kernels`) -/

/--
info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_mul_avx512_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_mul_avx512_refines

/--
info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_mul_avx512_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_mul_avx512_refines_U32

/--
info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_sqr_avx512_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_sqr_avx512_refines

/--
info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_sqr_avx512_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_pointwise_sqr_avx512_refines_U32

/-- info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_last2_avx512_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_last2_avx512_refines

/--
info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_last2_avx512_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_last2_avx512_refines_U32

/-- info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_first2_avx512_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_first2_avx512_refines

/--
info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_first2_avx512_refines_U32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_first2_avx512_refines_U32

/-- info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_r4_avx512_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_r4_avx512_refines

/-- info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_r4_avx512_refines_U32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dif_r4_avx512_refines_U32

/-- info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_r4_avx512_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_r4_avx512_refines

/-- info: 'IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_r4_avx512_refines_U32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.NttAvx512.ixmp_ntt_dit_r4_avx512_refines_U32

/-! ## 6. Certified ELF64 Object Emission (`IxCC.X86.IxMP.Emit`) -/

/-- info: 'IxCC.X86.IxMP.Emit.ixmpKernelsModernElf_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsModernElf_valid

/--
info: 'IxCC.X86.IxMP.Emit.ixmpKernelsModern_noDeniedControlAtBoundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsModern_noDeniedControlAtBoundaries

/-- info: 'IxCC.X86.IxMP.Emit.ixmpKernelsModern_exports_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsModern_exports_aligned

/-- info: 'IxCC.X86.IxMP.Emit.ixmpKernelsModern_symbol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsModern_symbol_eq

/-- info: 'IxCC.X86.IxMP.Emit.ixmpKernelsAvx512Elf_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsAvx512Elf_valid

/-- info: 'IxCC.X86.IxMP.Emit.ixmpKernelsAvx512_exports_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsAvx512_exports_aligned

/-- info: 'IxCC.X86.IxMP.Emit.ixmpKernelsAvx512_symbol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsAvx512_symbol_eq

/--
info: 'IxCC.X86.IxMP.Emit.ixmpKernelsAvx512_noDeniedControlAtBoundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.IxMP.Emit.ixmpKernelsAvx512_noDeniedControlAtBoundaries
