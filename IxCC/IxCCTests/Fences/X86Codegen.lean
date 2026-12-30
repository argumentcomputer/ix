import IxCC.X86.DecodeFast
import IxCC.X86.StreamK
import IxCC.X86.Compact
import IxCC.X86.CompactProof
import IxCC.X86.Layout.RelaxShort
import IxCC.X86.Layout.Proof.RelaxShort

/-! Required axiom fences for the linearized `Stream.checkK` / BST decoder
lookup, short `rel8` jumps/branches, multi-byte canonical NOP alignment, and
end-to-end compact stream & object soundness theorems. All headline theorems
must stay strictly within `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.X86.Table.lookupFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Table.lookupFast_eq

/-- info: 'IxCC.X86.Decode.oneFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Decode.oneFast_eq

/-- info: 'IxCC.X86.Stream.OffsetTree.get?_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Stream.OffsetTree.get?_ofList

/-- info: 'IxCC.X86.Stream.checkK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Stream.checkK_eq

/-- info: 'IxCC.X86.Encode.patchSigned8_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.patchSigned8_splice

/-- info: 'IxCC.X86.Encode.signed8_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.signed8_checked

/-- info: 'IxCC.X86.Encode.relative8_resolves_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.relative8_resolves_base

/-- info: 'IxCC.X86.Encode.jump8_bytes_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.jump8_bytes_execution

/-- info: 'IxCC.X86.Encode.nop2_bytes_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.nop2_bytes_execution

/-- info: 'IxCC.X86.Compact.nopPadBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Compact.nopPadBytes_size

/-- info: 'IxCC.X86.Compact.padForAlign_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Compact.padForAlign_mod

/-- info: 'IxCC.X86.Compact.execute_nopRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Compact.execute_nopRow

/-- info: 'IxCC.X86.EncodeCompact.encodeWith_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.EncodeCompact.encodeWith_default

/-- info: 'IxCC.X86.StreamCompact.checkWith_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.checkWith_default

/-- info: 'IxCC.X86.StreamCompact.checkWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.checkWith_sound

/-- info: 'IxCC.X86.StreamCompact.chain_progress_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.chain_progress_with

/-- info: 'IxCC.X86.StreamCompact.checkWithIndexed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.checkWithIndexed_eq

/-- info: 'IxCC.X86.StreamCompact.checkWithK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.checkWithK_eq

/-- info: 'IxCC.X86.StreamCompact.nopPad_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.nopPad_run

/-- info: 'IxCC.X86.StreamCompact.branch_compact_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.branch_compact_at

/-- info: 'IxCC.X86.StreamCompact.run_to_return_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.run_to_return_compact

/-- info: 'IxCC.X86.StreamCompact.run_with_calls_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.StreamCompact.run_with_calls_compact

/-- info: 'IxCC.X86.ObjectEval.run_from_typed_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ObjectEval.run_from_typed_compact

/-- info: 'IxCC.X86.ObjectEval.run_with_calls_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ObjectEval.run_with_calls_compact

/-- info: 'IxCC.X86.Layout.Proof.runWith_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.runWith_eq_run

/-- info: 'IxCC.X86.Layout.Proof.runWith_default_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.runWith_default_plan

/-- info: 'IxCC.X86.Layout.Proof.relaxShortNoAlign_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.relaxShortNoAlign_size_le

/-- info: 'IxCC.X86.Layout.Proof.planCompact_noAlign_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.planCompact_noAlign_size_le

/-- info: 'IxCC.X86.Layout.Proof.computeAlignment_pad_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.computeAlignment_pad_valid

/-- info: 'IxCC.X86.Layout.Proof.computeAlignment_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.computeAlignment_mod

/-- info: 'IxCC.X86.Layout.Proof.planCompact_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.planCompact_aligned

/-- info: 'IxCC.X86.Layout.Proof.relaxShort_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Layout.Proof.relaxShort_certified
