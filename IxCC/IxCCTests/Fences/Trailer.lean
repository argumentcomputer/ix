import IxCC.Exe.Plain.Kept

/-! Exact axiom fences for:
1. Single-parse, single-replay certificate verification equivalence (`verifyCertSinglePass_ok_iff`,
   `verifyExeBytes_sound`);
2. Structural `.ix.cert` v1 trailer preservation (`read_parse_trailer`, `extractTrailer_of_checked`,
   `execAgree_trailer`, `restoreHeaderState_*`);
3. Generic execution-transfer and memory-envelope engine (`execute_equiv_of_strict`,
   `call_lifts_safe`, `two_calls_safe`, `SafeRunResult.toTrace`);
4. Machine standalone shell & executable `Kept` and shipped-file trailer transfer
   (`machine_shell_kept`, `machine_shell_trailer_sound`, `machine_exe_kept`,
   `machine_exe_trailer_sound`, `Rc.machine_exe_kept`, `Rc.machine_exe_trailer_sound`);
5. Plain standalone shell & executable `Kept` and shipped-file trailer transfer
   (`plain_shell_kept`, `plain_shell_trailer_sound`, `plain_exe_kept`, `Rc.plain_exe_kept`,
   `plain_exe_trailer_sound`, `Rc.plain_exe_trailer_sound`,
   `verifyExeBytes_plain_trailer_sound`, `verifyExeBytes_machine_trailer_sound`). -/

/-- info: 'IxCC.Exe.Cert.verifyCertSinglePass_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCertSinglePass_ok_iff

/-- info: 'IxCC.Exe.Cert.verifyExeBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytes_sound

/-- info: 'IxCC.X86.Exe.Cert.patchShdr_data_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.patchShdr_data_getElem?

/-- info: 'IxCC.X86.Exe.Cert.checkTrailer_getElem?_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.checkTrailer_getElem?_core

/-- info: 'IxCC.X86.Exe.Cert.checkTrailer_bytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.checkTrailer_bytes_eq

/-- info: 'IxCC.X86.Exe.Cert.checkTrailer_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.checkTrailer_sizes

/-- info: 'IxCC.X86.Exe.Cert.read_parse_trailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.read_parse_trailer

/-- info: 'IxCC.X86.Exe.Cert.extractTrailer_of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.extractTrailer_of_checked

/-- info: 'IxCC.X86.Exe.Cert.execAgree_trailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.execAgree_trailer

/-- info: 'IxCC.X86.Exe.Cert.headerEquiv_restoreHeaderState' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.headerEquiv_restoreHeaderState

/-- info: 'IxCC.X86.Exe.Cert.restoreHeaderState_file_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.restoreHeaderState_file_bytes

/-- info: 'IxCC.X86.Exe.Cert.restoreHeaderState_argBlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.restoreHeaderState_argBlock

/-- info: 'IxCC.X86.Exe.Cert.decodeAt_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.decodeAt_transfer

/-- info: 'IxCC.X86.Exe.Cert.syscallAt_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.syscallAt_transfer

/-- info: 'IxCC.X86.Exe.Cert.execute_mono_perms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.execute_mono_perms

/-- info: 'IxCC.X86.Exe.Cert.execute_equiv_of_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.execute_equiv_of_strict

/-- info: 'IxCC.X86.Exe.Cert.Run.through_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.Run.through_safe

/-- info: 'IxCC.X86.Exe.Cert.Trace.through_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.Trace.through_safe

/-- info: 'IxCC.X86.Exe.Cert.call_lifts_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.call_lifts_safe

/-- info: 'IxCC.X86.Exe.Cert.two_calls_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.two_calls_safe

/-- info: 'IxCC.X86.Exe.Cert.SafeRunResult.toTrace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.SafeRunResult.toTrace

/-- info: 'IxCC.X86.Exe.Cert.machine_shell_kept_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.machine_shell_kept_safe

/-- info: 'IxCC.X86.Exe.Cert.machine_shell_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.machine_shell_kept

/-- info: 'IxCC.X86.Exe.Cert.machine_shell_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.machine_shell_trailer_sound

/-- info: 'IxCC.X86.Exe.Cert.machine_exe_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.machine_exe_kept

/-- info: 'IxCC.X86.Exe.Cert.machine_exe_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.machine_exe_trailer_sound

/-- info: 'IxCC.X86.Exe.Cert.machine_exe_trailer_unspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.machine_exe_trailer_unspecified

/-- info: 'IxCC.X86.Exe.Cert.Rc.machine_exe_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.Rc.machine_exe_kept

/-- info: 'IxCC.X86.Exe.Cert.Rc.machine_exe_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.Rc.machine_exe_trailer_sound

/-- info: 'IxCC.X86.Exe.Cert.Rc.machine_exe_trailer_unspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.Rc.machine_exe_trailer_unspecified

/-- info: 'IxCC.Exe.Plain.plain_shell_kept_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_shell_kept_safe

/-- info: 'IxCC.Exe.Plain.plain_shell_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_shell_kept

/-- info: 'IxCC.Exe.Plain.plain_shell_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_shell_trailer_sound

/-- info: 'IxCC.Exe.Plain.plain_exe_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_exe_kept

/-- info: 'IxCC.Exe.Plain.Rc.plain_exe_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Rc.plain_exe_kept

/-- info: 'IxCC.Exe.Plain.plain_exe_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_exe_trailer_sound

/-- info: 'IxCC.Exe.Plain.plain_exe_trailer_unspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_exe_trailer_unspecified

/-- info: 'IxCC.Exe.Plain.Rc.plain_exe_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Rc.plain_exe_trailer_sound

/-- info: 'IxCC.Exe.Plain.Rc.plain_exe_trailer_unspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Rc.plain_exe_trailer_unspecified

/-- info: 'IxCC.Exe.Plain.verifyExeBytes_plain_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.verifyExeBytes_plain_trailer_sound

/-- info: 'IxCC.Exe.Plain.verifyExeBytes_machine_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.verifyExeBytes_machine_trailer_sound
