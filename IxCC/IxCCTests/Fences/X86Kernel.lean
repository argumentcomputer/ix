import IxCC.X86.CheckK
import IxCC.X86.StreamK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.ValidateK

/-! Required axiom fences for the kernel-evaluable twins of the backend's
last steps: each twin on `Recheck.run`'s path equals the original
it replaces there, so the recheck path's object and its `Stream.Valid` and
`ELF.Valid` certificates are the originals' (`Recheck.sound` composes through these).
Expected messages are preserved verbatim. -/

/-- info: 'IxCC.X86.Program.wellFormedK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Program.wellFormedK_eq

/-- info: 'IxCC.X86.Program.checkK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Program.checkK_eq

/-- info: 'IxCC.X86.Encode.encodeK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encodeK_eq

/-- info: 'IxCC.X86.Stream.checkK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Stream.checkK_eq

/-- info: 'IxCC.X86.Stream.encodeK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Stream.encodeK_eq

/-- info: 'IxCC.X86.ELFRead.parseK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELFRead.parseK_eq

/-- info: 'IxCC.X86.ELF.checkK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.checkK_eq

/-- info: 'IxCC.X86.ELF.writeK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.writeK_eq

/-- info: 'IxCC.X86.ELF.writeCheckedK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.writeCheckedK_eq

/-- info: 'IxCC.X86.ELF.symbolK?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.symbolK?_eq

/-- info: 'IxCC.X86.Exe.objectPartsForK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.objectPartsForK_eq

/-- info: 'IxCC.X86.Exe.objectPartsK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.objectPartsK_eq

/-- info: 'IxCC.X86.Exe.callLandsK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.callLandsK_eq

/-- info: 'IxCC.X86.Exe.checkForK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.checkForK_eq

/-- info: 'IxCC.X86.Exe.checkWithK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.checkWithK_eq

/-- info: 'IxCC.X86.Exe.Shell.Instr.sizeK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.Instr.sizeK_eq

/-- info: 'IxCC.X86.Exe.Shell.Block.sizeK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.Block.sizeK_eq

/-- info: 'IxCC.X86.Exe.Shell.blockStarts_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.blockStarts_getD

/-- info: 'IxCC.X86.Exe.Shell.instrStarts_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.instrStarts_getD

/-- info: 'IxCC.X86.Exe.Shell.targetsK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.targetsK_eq

/-- info: 'IxCC.X86.Exe.Shell.instrMatchesK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.instrMatchesK_eq

/-- info: 'IxCC.X86.Exe.Shell.terminatorMatchesK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.terminatorMatchesK_eq

/-- info: 'IxCC.X86.Exe.Shell.all_range_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.all_range_congr

/-- info: 'IxCC.X86.Exe.Shell.checkK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.checkK_eq

/-- info: 'IxCC.X86.Exe.shellOkK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.shellOkK_eq

/-- info: 'IxCC.X86.Exe.Shell.Chunk.toK_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.Chunk.toK_append

/-- info: 'IxCC.X86.Exe.Shell.ofEncode_toK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.ofEncode_toK

/-- info: 'IxCC.X86.Exe.Shell.encodeInstr_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.encodeInstr_toK

/-- info: 'IxCC.X86.Exe.Shell.encodeBlock_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.encodeBlock_toK

/-- info: 'IxCC.X86.Exe.Shell.forIn_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.forIn_map

/-- info: 'IxCC.X86.Exe.Shell.encodeK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Shell.encodeK_eq

/-- info: 'IxCC.X86.Exe.planForK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.planForK_eq

/-- info: 'IxCC.X86.Exe.planK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.planK_eq

/-- info: 'IxCC.X86.Exe.writeCheckedK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.writeCheckedK_eq
