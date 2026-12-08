import IxCC.X86.Exe.Bytes.Proof.Main
import IxCC.Exe.Cert.Proof
import IxCC.Exe.CertShaped
import IxCC.Exe.Bytes.RcExe
import IxCC.Exe.Bytes.Kept
import IxCC.Shape.Src.ByteCheck

/-! The standard-input shell (`X86/Exe/Bytes.lean`): the platform's `read`
(`syscall_read`, `TraceN.read`, `readInto_apart`, `readInto_data`), the driver
contract with the heap for the region, the cells (`writeCells_*`), the shell's
confinement, argument count, read loop and cell builder, and the call outcomes'
lemmas. Every theorem's axiom set, exactly. -/


/-- info: 'IxCC.X86.Exe.Process.Documented.rax_ne_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.X86.Exe.Process.Documented.rax_ne_zero

/-- info: 'IxCC.X86.Exe.Process.syscall_read' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Process.syscall_read

/-- info: 'IxCC.X86.Exe.Process.TraceN.read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Process.TraceN.read

/-- info: 'IxCC.X86.Exe.Process.readInto_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Process.readInto_apart

/-- info: 'IxCC.X86.Exe.Process.readInto_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Process.readInto_data

/-- info: 'IxCC.X86.Exe.Bytes.bytesDriverAt_canonicalOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.bytesDriverAt_canonicalOk

/-- info: 'IxCC.X86.Exe.Bytes.byteInitDriver_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byteInitDriver_ok

/-- info: 'IxCC.X86.Exe.Bytes.byteRootDriver_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byteRootDriver_ok

/-- info: 'IxCC.X86.Exe.Bytes.writeCells_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.writeCells_snoc

/-- info: 'IxCC.X86.Exe.Bytes.writeCells_addr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.writeCells_addr

/-- info: 'IxCC.X86.Exe.Bytes.writeCells_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.writeCells_outside

/-- info: 'IxCC.X86.Exe.Bytes.byte_confine_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_confine_run

/-- info: 'IxCC.X86.Exe.Bytes.byte_args_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_args_run

/-- info: 'IxCC.X86.Exe.Bytes.byte_read_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_read_loop

/-- info: 'IxCC.X86.Exe.Bytes.byte_build_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_build_loop

/-- info: 'IxCC.X86.Exe.Bytes.byte_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_build

/-- info: 'IxCC.X86.Exe.Bytes.byte_report_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_report_path

/-- info: 'IxCC.X86.Exe.Bytes.byte_result_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_result_path

/-- info: 'IxCC.X86.Exe.Bytes.byte_fail_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_fail_path

/-- info: 'IxCC.X86.Exe.Bytes.callBytes_nat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.callBytes_nat_lt

/-- info: 'IxCC.X86.Exe.Bytes.byte_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_nil

/-- info: 'IxCC.X86.Exe.Bytes.byte_back_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_back_fail

/-- info: 'IxCC.X86.Exe.Bytes.layList_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.layList_low

/-- info: 'IxCC.X86.Exe.Bytes.byteDriver_unmapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byteDriver_unmapped

/-- info: 'IxCC.X86.Exe.Bytes.byte_root_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_root_call

/-- info: 'IxCC.X86.Exe.Bytes.byte_after_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_after_init

/-- info: 'IxCC.X86.Exe.Bytes.byte_from_callInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_from_callInit

/-- info: 'IxCC.X86.Exe.Bytes.byte_shell_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.byte_shell_sound

/-- info: 'IxCC.Exe.Cert.verifyExeBytesStdin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesStdin_sound

/-- info: 'IxCC.Rt.Proof.layList_heapAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.layList_heapAt

/-- info: 'IxCC.Recheck.callBytes_sim_fir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.callBytes_sim_fir

/-- info: 'IxCC.Anf.Pipeline.Proof.run_refines_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Anf.Pipeline.Proof.run_refines_fo

/-- info: 'IxCC.Anf.Pipeline.Proof.closures_refines_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Anf.Pipeline.Proof.closures_refines_fo

/-- info: 'IxCC.Recheck.sound_bytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.sound_bytes_at

/-- info: 'IxCC.Recheck.sound_withContracts_bytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.sound_withContracts_bytes_at

/-- info: 'IxCC.Exe.Bytes.byte_exe_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.byte_exe_sound

/-- info: 'IxCC.Exe.Bytes.verifyExeBytesStdin_exe_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.verifyExeBytesStdin_exe_sound

/-- info: 'IxCC.Rt.Rc.Proof.bytesArrEntry_sim_fir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Proof.bytesArrEntry_sim_fir

/-- info: 'IxCC.Rt.Rc.Proof.bytesListEntry_sim_fir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Proof.bytesListEntry_sim_fir

/-- info: 'IxCC.Recheck.RcReplay.soundUnified_bytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundUnified_bytes_at

/-- info: 'IxCC.Recheck.OptReplay.soundOpt_bytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.soundOpt_bytes_at

/-- info: 'IxCC.Recheck.OptReplay.soundOptRc_bytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.soundOptRc_bytes_at

/-- info: 'IxCC.Exe.Bytes.Rc.byte_exe_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.Rc.byte_exe_soundT

/-- info: 'IxCC.Exe.Bytes.Opt.byte_exe_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.Opt.byte_exe_soundT

/-- info: 'IxCC.Exe.Bytes.RcOpt.byte_exe_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.RcOpt.byte_exe_soundT

/-- info: 'IxCC.SrcShape.byteArrayEntryOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.byteArrayEntryOk_sound

/-- info: 'IxCC.SrcShape.byteRun_ok_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.byteRun_ok_of_cert

/-- info: 'IxCC.SrcShape.byteNotGoesWrong_of_cert_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.byteNotGoesWrong_of_cert_nat

/-- info: 'IxCC.SrcShape.byteNotGoesWrong_of_cert_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.byteNotGoesWrong_of_cert_enum

/-- info: 'IxCC.Exe.Bytes.byte_shell_kept_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.byte_shell_kept_safe

/-- info: 'IxCC.Exe.Bytes.byte_shell_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.byte_shell_kept

/-- info: 'IxCC.Exe.Bytes.byte_shell_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.byte_shell_trailer_sound

/-- info: 'IxCC.Exe.Bytes.byte_shell_trailer_unspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.byte_shell_trailer_unspecified

/-- info: 'IxCC.Exe.Bytes.byte_exe_trailer_allT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.byte_exe_trailer_allT

/-- info: 'IxCC.Exe.Bytes.Rc.byte_exe_trailer_allT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.Rc.byte_exe_trailer_allT

/-- info: 'IxCC.Exe.Bytes.Opt.byte_exe_trailer_allT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.Opt.byte_exe_trailer_allT

/-- info: 'IxCC.Exe.Bytes.RcOpt.byte_exe_trailer_allT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.RcOpt.byte_exe_trailer_allT

/-- info: 'IxCC.Exe.Cert.verifyExeBytesGroundedBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesGroundedBytes_sound
