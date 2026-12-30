import IxCC.X86.Proof.Sep
import IxCC.X86.Proof.SepMem
import IxCC.X86.Proof.SeparationTactics
import IxCC.X86.Proof.X86WP
import IxCC.X86.Proof.SymAttr
import IxCC.X86.Proof.SymStep
import IxCC.X86.Proof.LabelSet
import IxCC.X86.Proof.Monotonicity
import IxCC.X86.Proof.CallSpec
import IxCC.X86.Proof.FastFileHash
import IxCCTests.X86.KrakenTacticsTests

/-! Required axiom fences for the zero-TCB proof-only Kraken/Doppio x86-64 verification
infrastructure (`IxCC.X86.Proof.{Sep,SepMem,SeparationTactics,X86WP,SymAttr,SymStep,
LabelSet,Monotonicity,CallSpec,FastFileHash}` and `IxCCTests.X86.KrakenTacticsTests`).

Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

/-! ## 1. Separation Logic (`Sep` & `SepMem`) -/

/-- info: 'IxCC.X86.Proof.SepPred.sep_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.SepPred.sep_comm

/-- info: 'IxCC.X86.Proof.SepPred.sep_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.SepPred.sep_assoc

/-- info: 'IxCC.X86.Proof.SepPred.emp_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.SepPred.emp_sep

/-- info: 'IxCC.X86.Proof.read?_sep_ro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.read?_sep_ro

/-- info: 'IxCC.X86.Proof.read64?_sep_rw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.read64?_sep_rw

/-- info: 'IxCC.X86.Proof.write64?_sep_rw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.write64?_sep_rw

/-- info: 'IxCC.X86.Proof.write64?_sep_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.write64?_sep_owned

/-- info: 'IxCC.X86.Proof.write64?_sep_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.write64?_sep_reserve

/-- info: 'IxCC.X86.Proof.pop64_sep_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.pop64_sep_reserve

/-- info: 'IxCC.X86.Proof.read512?_sep_ro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.read512?_sep_ro

/-- info: 'IxCC.X86.Proof.write512?_sep_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.write512?_sep_owned

/-- info: 'IxCC.X86.Proof.write512?_sep_rw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.write512?_sep_rw

/-- info: 'IxCC.X86.Proof.sep_of_memArray_disjoint2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.sep_of_memArray_disjoint2

/-- info: 'IxCC.X86.Proof.sep_of_memArray_disjoint3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.sep_of_memArray_disjoint3

/-- info: 'IxCC.X86.Proof.memArray_of_arr64RW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.memArray_of_arr64RW

/-! ## 2. Weakest-Precondition Stepping (`X86WP`) -/

/-- info: 'IxCC.X86.Proof.X86WP.wpS_to_specRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_to_specRun

/-- info: 'IxCC.X86.Proof.X86WP.wpFlatS_to_mixedRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpFlatS_to_mixedRun

/-- info: 'IxCC.X86.Proof.X86WP.wpS_adcRM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_adcRM

/-- info: 'IxCC.X86.Proof.X86WP.wpS_mulxRM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_mulxRM

/-- info: 'IxCC.X86.Proof.X86WP.wpS_adcxRM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_adcxRM

/-- info: 'IxCC.X86.Proof.X86WP.wpS_adoxRM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_adoxRM

/-- info: 'IxCC.X86.Proof.X86WP.wpS_push64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_push64

/-- info: 'IxCC.X86.Proof.X86WP.wpS_pop64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpS_pop64

/-- info: 'IxCC.X86.Proof.X86WP.wpFlatS_vmovdqu64Load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpFlatS_vmovdqu64Load

/-- info: 'IxCC.X86.Proof.X86WP.wpFlatS_vmovdqu64Store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.X86WP.wpFlatS_vmovdqu64Store

/-! ## 3. Lean 4.37 `SymM` Symbolic Execution (`SymStep`) -/

/-- info: 'IxCC.X86.Proof.kspec_exec_load64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.kspec_exec_load64

/-- info: 'IxCC.X86.Proof.kspec_exec_adcxRM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.kspec_exec_adcxRM

/-- info: 'IxCC.X86.Proof.kspec_execFlat_vmovdqu64Load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.kspec_execFlat_vmovdqu64Load

/-- info: 'IxCC.X86.Proof.kspec_execFlat_vmovdqu64Store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.kspec_execFlat_vmovdqu64Store

/-! ## 4. Compositional Slicing & Offset-Free Linking (`LabelSet`, `Monotonicity`, `CallSpec`) -/

/-- info: 'IxCC.X86.Proof.Layout.addrOf_add_rel32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.Layout.addrOf_add_rel32

/-- info: 'IxCC.X86.Proof.mixedStep_at_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.mixedStep_at_directive

/-- info: 'IxCC.X86.Proof.mixedStep_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.mixedStep_of_slice

/-- info: 'IxCC.X86.Proof.Eventually.mono_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.Eventually.mono_of_slice

/-- info: 'IxCC.X86.Proof.CallSpec.of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.CallSpec.of_slice

/-- info: 'IxCC.X86.Proof.CallSpec.of_padded_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.CallSpec.of_padded_bundle

/-- info: 'IxCC.X86.Proof.CallSpec.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.CallSpec.append

/-- info: 'IxCC.X86.Proof.FragmentSpec.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FragmentSpec.append

/-- info: 'IxCC.X86.Proof.FragmentSpec.of_wpFlatS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FragmentSpec.of_wpFlatS

/-- info: 'IxCC.X86.Proof.eventually_stepAt_to_mixedRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.eventually_stepAt_to_mixedRun

/-! ## 5. 1024B-`Nat` Kernel-Fast ELF Hashing (`FastFileHash`) -/

/-- info: 'IxCC.X86.Proof.FastFileHash.FastFile.wf_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.FastFile.wf_of_ok

/--
info: 'IxCC.X86.Proof.FastFileHash.FastFile.toByteArray_ofByteArray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.FastFile.toByteArray_ofByteArray

/-- info: 'IxCC.X86.Proof.FastFileHash.Sha256.kat_empty' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.Sha256.kat_empty

/-- info: 'IxCC.X86.Proof.FastFileHash.Sha256.kat_abc' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.Sha256.kat_abc

/-- info: 'IxCC.X86.Proof.FastFileHash.Sha256.kat_a1024' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.Sha256.kat_a1024

/-- info: 'IxCC.X86.Proof.FastFileHash.FastFile.b2m16Root_eq_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.FastFile.b2m16Root_eq_root

/--
info: 'IxCC.X86.Proof.FastFileHash.FastFile.b2m16Address_eq_b2m16Pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.FastFile.b2m16Address_eq_b2m16Pure

/-- info: 'IxCC.X86.Proof.FastFileHash.FastFile.ofByteArray_b2m16Root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.FastFile.ofByteArray_b2m16Root

/--
info: 'IxCC.X86.Proof.FastFileHash.FastFile.ofByteArray_b2m16Address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Proof.FastFileHash.FastFile.ofByteArray_b2m16Address

/-! ## 6. Live Benchmark & Proof-Compression Theorems (`KrakenTacticsTests`) -/

/-- info: 'IxCCTests.X86.KrakenTacticsTests.test_ecancel_perm12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.test_ecancel_perm12

/-- info: 'IxCCTests.X86.KrakenTacticsTests.addN_loop4Body_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.addN_loop4Body_wp

/-- info: 'IxCCTests.X86.KrakenTacticsTests.addN_loop4Body_specRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.addN_loop4Body_specRun

/-- info: 'IxCCTests.X86.KrakenTacticsTests.am1_tail1Body_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.am1_tail1Body_wp

/-- info: 'IxCCTests.X86.KrakenTacticsTests.am1_loop4Body_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.am1_loop4Body_wp

/-- info: 'IxCCTests.X86.KrakenTacticsTests.stackFrameSeq_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.stackFrameSeq_wp

/-- info: 'IxCCTests.X86.KrakenTacticsTests.avx512AddXorSeq_mixedRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.avx512AddXorSeq_mixedRun

/-- info: 'IxCCTests.X86.KrakenTacticsTests.test_sym_kstep_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.test_sym_kstep_scalar

/-- info: 'IxCCTests.X86.KrakenTacticsTests.test_sym_kstep_adx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.test_sym_kstep_adx

/-- info: 'IxCCTests.X86.KrakenTacticsTests.test_sym_kstep_avx512' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.test_sym_kstep_avx512

/-- info: 'IxCCTests.X86.KrakenTacticsTests.multiKernelBundle_inc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.multiKernelBundle_inc

/-- info: 'IxCCTests.X86.KrakenTacticsTests.multiKernelBundle_add4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.multiKernelBundle_add4

/--
info: 'IxCCTests.X86.KrakenTacticsTests.multiKernelBundle_add4_relocated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.multiKernelBundle_add4_relocated

/--
info: 'IxCCTests.X86.KrakenTacticsTests.sampleFastFile_b2m16_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.sampleFastFile_b2m16_bridge

/--
info: 'IxCCTests.X86.KrakenTacticsTests.syntheticElf2KiB_b2m16_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCCTests.X86.KrakenTacticsTests.syntheticElf2KiB_b2m16_bridge
