import IxCC.Sys.Net.Op
import IxCC.Sys.Net.Types
import IxCC.Sys.Panic.Model
import IxCC.Sys.Panic.Proof
import IxCC.Sys.Session.Bridge
import IxCC.Sys.Session.Model
import IxCC.Sys.Thread.Model
import IxCC.Sys.Thread.Syscall
import IxCC.X86.Exe.CallSpec
import IxCC.X86.Exe.NetCallSpec
import IxCC.X86.Exe.Net.Proof
import IxCC.X86.Exe.NetShell
import IxCC.X86.Exe.Session.Proof
import IxCC.X86.Exe.SessionShell
import IxCC.X86.Exe.Thread.Proof
import IxCC.X86.Exe.ThreadShell

/-! Required axiom fences for the network and session shells (`IxCC.X86.Exe.{Net,Session}*`,
`IxCC.Sys.{Net,Session,Panic}`), the thread shell and its seccomp filter (`IxCC.X86.Exe.ThreadShell`,
`IxCC.X86.Exe.Thread.Proof`, `IxCC.Sys.Thread`) and the P0 seccomp filter (`CallSpec.seccompBpf_sound`).
The session and I/O capstones take the whole trace as a premise; see their docstrings.

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Sys.Session.X4Performs.refines_stepMachine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Sys.Session.X4Performs.refines_stepMachine

/-- info: 'IxCC.Sys.Session.X4Reaches.refines_stepMachine' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Sys.Session.X4Reaches.refines_stepMachine

/-- info: 'IxCC.Sys.Session.runStepMachineAux_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Sys.Session.runStepMachineAux_sound

/-- info: 'IxCC.X86.Exe.NetCallSpec.netSeccompBpfCore_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetCallSpec.netSeccompBpfCore_sound

/-- info: 'IxCC.X86.Exe.NetCallSpec.netSeccompBpf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetCallSpec.netSeccompBpf_sound

/-- info: 'IxCC.X86.Exe.NetShell.netShell_syscall_blocks_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetShell.netShell_syscall_blocks_confined

/-- info: 'IxCC.X86.Exe.NetShell.netShell_syscalls_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetShell.netShell_syscalls_confined

/-- info: 'IxCC.X86.Exe.NetShell.tcpEchoShell_syscall_blocks_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetShell.tcpEchoShell_syscall_blocks_confined

/-- info: 'IxCC.X86.Exe.NetShell.udpEchoShell_syscall_blocks_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetShell.udpEchoShell_syscall_blocks_confined

/-- info: 'IxCC.X86.Exe.Session.Proof.FullSessionTrace.capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.FullSessionTrace.capstone

/-- info: 'IxCC.X86.Exe.Session.Proof.SessionStartupTrace.confined_exact_order' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.SessionStartupTrace.confined_exact_order

/-- info: 'IxCC.X86.Exe.Session.Proof.X4ExecTrace.refines_stepMachine_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.X4ExecTrace.refines_stepMachine_from

/-- info: 'IxCC.X86.Exe.Session.Proof.catSession_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.catSession_capstone

/-- info: 'IxCC.X86.Exe.Session.Proof.wcSession_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.wcSession_capstone

/-- info: 'IxCC.X86.Exe.SessionShell.sessionShell_syscall_blocks_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.SessionShell.sessionShell_syscall_blocks_confined

/-- info: 'IxCC.X86.Exe.Thread.Proof.threadShell_forkJoin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Thread.Proof.threadShell_forkJoin_sound

/-- info: 'IxCC.X86.Exe.CallSpec.seccompBpf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.CallSpec.seccompBpf_sound

/-- info: 'IxCC.Sys.Thread.Syscall.threadSeccompBpf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Sys.Thread.Syscall.threadSeccompBpf_sound

/-- info: 'IxCC.Sys.Thread.ParSystem.forkJoin_lift_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Sys.Thread.ParSystem.forkJoin_lift_soundness

/-- info: 'IxCC.X86.Exe.ThreadShell.checkThreadFor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.ThreadShell.checkThreadFor_sound

/-- info: 'IxCC.X86.Exe.ThreadShell.checkThreadForWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.ThreadShell.checkThreadForWith_sound

/-- info: 'IxCC.X86.Exe.ThreadShell.sharedInputMatches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.ThreadShell.sharedInputMatches_sound
