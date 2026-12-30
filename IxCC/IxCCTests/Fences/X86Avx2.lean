import IxCC.X86.Avx2.Decode
import IxCC.X86.Avx2.Encode
import IxCC.X86.Avx2.Proof
import IxCC.X86.Avx2.Semantics
import IxCC.X86.Avx2.Syntax

/-! Required axiom fences for the AVX2 encoder, decoder and semantics (`IxCC.X86.Avx2.*`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.X86.Avx2.decodeAt_encode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.decodeAt_encode_prefix

/-- info: 'IxCC.X86.Avx2.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.decode_encode

/-- info: 'IxCC.X86.Avx2.run_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.run_deterministic

/-- info: 'IxCC.X86.Avx2.step_encode_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Avx2.step_encode_at
