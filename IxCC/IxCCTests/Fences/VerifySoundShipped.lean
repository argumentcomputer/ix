import IxCC.X86.Exe.Cert
import IxCC.VerifySound
import IxCC.Exe.Plain.OptTrap

/-! Exact axiom fences for `.ix.cert` mode `0x02` payload codec and hash-identity
separation theorems (`IxCC.X86.Exe.Cert`) and the shipped-file verifier core
(`IxCC.VerifySound`). Every theorem depends only on standard Lean axioms
`⊆ [propext, Classical.choice, Quot.sound]`.

The `IxCCCorrect.VerifySoundShipped` theorems (`verifySoundShipped_sound`,
`verifySoundShipped_tier12Core`, `verifySoundShippedList_sound`,
`verifySoundShipped_binds`, `verifySoundShippedMode02_sound`,
`Rc.tier2_plain_shipped`, `coreElfHeaderOk_of_checked`) carry matching exact
fences inside `IxCCCorrect/VerifySoundShipped.lean` so that `IxCCTests.Fences`
preserves the production import boundary (`IxCC.Tools.BuildGraph.beside`). -/

/-- info: 'IxCC.X86.Exe.Cert.ProofProtocol.ofUInt8?_toUInt8' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.ProofProtocol.ofUInt8?_toUInt8

/-- info: 'IxCC.X86.Exe.Cert.CertKind.ofUInt8?_toUInt8' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.CertKind.ofUInt8?_toUInt8

/-- info: 'IxCC.X86.Exe.Cert.decodeMode02Payload_encodeMode02Payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.decodeMode02Payload_encodeMode02Payload

/-- info: 'IxCC.X86.Exe.Cert.encodeMode02Payload_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.encodeMode02Payload_injective

/-- info: 'IxCC.X86.Exe.Cert.extractTrailer_of_coreElfHeaderOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.extractTrailer_of_coreElfHeaderOk

/-- info: 'IxCC.X86.Exe.Cert.coreHashOf_of_checkTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.coreHashOf_of_checkTrailer

/-- info: 'IxCC.X86.Exe.Cert.checkTrailer_mode02_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.checkTrailer_mode02_injective

/-- info: 'IxCC.X86.Exe.Cert.checkTrailer_mode02_hashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.checkTrailer_mode02_hashes

/-- info: 'IxCC.X86.Exe.Cert.checkTrailer_mode02_envelope_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.checkTrailer_mode02_envelope_pins

/-- info: 'IxCC.verifySoundShippedCore_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundShippedCore_ok

/-- info: 'IxCC.checkMode02Header_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.checkMode02Header_ok

/-- info: 'IxCC.verifySoundShippedMode02Core_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundShippedMode02Core_ok

/-- info: 'IxCC.verifySoundShippedCoreWithAsserts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundShippedCoreWithAsserts_ok

/-- info: 'IxCC.verifySoundShippedMode02CoreWithAsserts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundShippedMode02CoreWithAsserts_ok

/--
info: 'IxCC.Exe.Plain.verifyExeBytesShapeChecked_plain_trailer_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Plain.verifyExeBytesShapeChecked_plain_trailer_sound

/--
info: 'IxCC.Exe.Plain.verifyExeBytesShapeChecked_plain_trailer_sound_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Plain.verifyExeBytesShapeChecked_plain_trailer_sound_at

/--
info: 'IxCC.Exe.Plain.verifyExeBytesCertified_plain_trailer_sound_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Exe.Plain.verifyExeBytesCertified_plain_trailer_sound_at
