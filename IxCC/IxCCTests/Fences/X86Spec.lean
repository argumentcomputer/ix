import IxCC.X86.EncodeSound
import IxCC.X86.Proof.EncodeComplete
import IxCC.X86.Spec.Syntax
import IxCC.X86.Spec.Deterministic
import IxCC.X86.Spec.Bisim
import IxCC.X86.Spec.NoStuck
import IxCC.X86.Spec.TsoReadOnly

/-! Required axiom fences for the certified in-TCB `x86-64` ISA model (`W2-G`):
revived `IxCC.X86.EncodeSound`, bidirectional `IxCC.X86.Proof.EncodeComplete`,
`Choice`-free `IxCC.X86.Spec.{Syntax,Deterministic,Bisim,NoStuck,TsoReadOnly}`.

Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

/-- info: 'IxCC.X86.Encode.encode_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_valid

/-- info: 'IxCC.X86.Encode.encode_run_to_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_run_to_return

/-- info: 'IxCC.X86.Encode.encode_run_with_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_run_with_calls

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_encode_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_encode_one

/-- info: 'IxCC.X86.Proof.EncodeComplete.decodeAt_encode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decodeAt_encode_exact

/-- info: 'IxCC.X86.Proof.EncodeComplete.encodeList_prefix_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.encodeList_prefix_free

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_one_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_one_sound

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_one_reencode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_one_reencode

/-- info: 'IxCC.X86.Proof.EncodeComplete.encode_decode_iff_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.encode_decode_iff_canonical

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_sequence_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_sequence_encode

/-- info: 'IxCC.X86.Proof.EncodeComplete.decodeAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decodeAt_sound

/-- info: 'IxCC.X86.Spec.execute_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.execute_bisim

/-- info: 'IxCC.X86.Spec.step_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.step_bisim

/-- info: 'IxCC.X86.Spec.run_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.run_bisim

/-- info: 'IxCC.X86.Spec.row_bisim_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.row_bisim_all

/-- info: 'IxCC.X86.Spec.encode_spec_run_to_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.encode_spec_run_to_return

/-- info: 'IxCC.X86.Spec.encode_spec_run_with_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.encode_spec_run_with_calls

/-- info: 'IxCC.X86.Spec.op_rows_no_privileged' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.X86.Spec.op_rows_no_privileged

/-- info: 'IxCC.X86.Spec.noStuckA1A49_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.noStuckA1A49_step

/-- info: 'IxCC.X86.Spec.noStuckA1A49_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.noStuckA1A49_run

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_sc

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_ro_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_ro_unchanged

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_eq_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_eq_seq

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_lift_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_lift_soundness

/-- info: 'IxCC.X86.Spec.specExec_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.specExec_frame

/-- info: 'IxCC.X86.Spec.emitted_discharges_insnClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.emitted_discharges_insnClass

/-- info: 'IxCC.X86.Spec.decoded_discharges_insnClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.decoded_discharges_insnClass

/-- info: 'IxCC.X86.Spec.encodeRows_discharges_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.encodeRows_discharges_all

/-- info: 'IxCC.X86.Spec.archExec_ok_of_validMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.archExec_ok_of_validMem

/-- info: 'IxCC.X86.Spec.emitter_noStuckA1A49_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.emitter_noStuckA1A49_step

/-- info: 'IxCC.X86.Spec.emitter_noStuckA1A49_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.emitter_noStuckA1A49_run
