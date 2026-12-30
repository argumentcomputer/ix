import Ix.Cert.ProgramBridge.OuterTiling2Key
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound

set_option autoImplicit false

/-! # The two transparent pinned-VK key checks are one Boolean (`Ix.Cert.ProgramBridge.OuterTiling2PinnedVkBridge`)

Two Booleans check a transparent `lean-tiling2-v1` terminal key without recomputing its fixed root:

* `OuterCompact.outerKeyCheckPinnedVk profile key`, the key hypothesis of the key-pinning verifier
  theorems (`Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`, `TerminalOuterSoundBits124`), which
  `ix verify` evaluates;
* `outerTiling2KeyCheckPinnedVk false true profile key`, the hop-4 key hypothesis of the multi-hop
  packages (`ShippedMixedStrictTransparentHop`; `notes/t2-interface.md`, section 1).

They run the same checks under profiles that differ in one flag, `rejectInactivePreprocessed`, which
none of the checks reads. This module proves them **equal on every input**, for either value of that
flag (`outerTiling2KeyCheckPinnedVk_false_eq`), so a run that evaluates one has evaluated the other,
and restates the terminal bound of the pinned verifiers under the multi-hop packages' hypotheses
(`terminalOuterSoundBits124_tiling2`).

Not covered: `balance = true` (the integer-balance variant runs an additional check, so it is a
different Boolean), and the hiding keys, where both sides already use the one
`OuterCompact.outerZkKeyCheckPinnedVk`. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled (TerminalOuterSoundBits124 OuterSoundImportedBits124)

/-- CertiFRI's one-shard system check without the balance check (`balance = false`) reads neither
`statementChecks` nor `rejectInactivePreprocessed` of the profile. -/
theorem oneShardSysOk_false_flags (P : Profile) (s r : Bool) (pre : Preset)
    (sys : System Goldilocks Digest) (plain : Bool) :
    KeyChecks.oneShardSysOk { P with statementChecks := s, rejectInactivePreprocessed := r }
        pre sys false plain =
      KeyChecks.oneShardSysOk P pre sys false plain := by
  unfold KeyChecks.oneShardSysOk
  cases pre <;> rfl

/-- CertiFRI's one-shard gate check reads neither `statementChecks` nor
`rejectInactivePreprocessed` of the profile. -/
theorem oneShardGateOk_flags (P : Profile) (s r : Bool) (sys : System Goldilocks Digest) :
    KeyChecks.oneShardGateOk { P with statementChecks := s, rejectInactivePreprocessed := r } sys =
      KeyChecks.oneShardGateOk P sys := rfl

/-- **The two transparent pinned-VK key checks are equal on every input.** At `balance = false`,
`outerTiling2KeyCheckPinnedVk` is `OuterCompact.outerKeyCheckPinnedVk` whatever the
`rejectInactive` flag: the flag changes the profile the checks are run under, and no check reads
it. (`outerTiling2KeyCheckPinnedVk_false_false` is the case `rejectInactive = false`.) -/
theorem outerTiling2KeyCheckPinnedVk_false_eq (rejectInactive : Bool) (profile : String)
    (key : ByteArray) :
    outerTiling2KeyCheckPinnedVk false rejectInactive profile key =
      outerKeyCheckPinnedVk profile key := by
  unfold outerTiling2KeyCheckPinnedVk outerKeyCheckPinnedVk outerTiling2Profile
  cases outerProfile false profile with
  | none => rfl
  | some P =>
    cases outerPreset profile with
    | none => rfl
    | some pre =>
      cases decodeKey key with
      | none => rfl
      | some k =>
        simp only [Option.map_some]
        cases k.toSystem with
        | none => rfl
        | some sys =>
          simp only [oneShardSysOk_false_flags, oneShardGateOk_flags]

/-- The hop-4 key hypothesis of the multi-hop packages, `outerTiling2KeyCheckPinnedVk false true`,
is the key hypothesis of the key-pinning verifier theorems. -/
theorem outerTiling2KeyCheckPinnedVk_false_true_eq (profile : String) (key : ByteArray) :
    outerTiling2KeyCheckPinnedVk false true profile key = outerKeyCheckPinnedVk profile key :=
  outerTiling2KeyCheckPinnedVk_false_eq true profile key

/-- From the multi-hop packages' key check to the pinned verifiers'. -/
theorem outerKeyCheckPinnedVk_of_tiling2 {rejectInactive : Bool} {profile : String}
    {key : ByteArray}
    (h : outerTiling2KeyCheckPinnedVk false rejectInactive profile key = true) :
    outerKeyCheckPinnedVk profile key = true := by
  rw [← outerTiling2KeyCheckPinnedVk_false_eq rejectInactive profile key]
  exact h

/-- From the pinned verifiers' key check to the multi-hop packages'. -/
theorem outerTiling2KeyCheckPinnedVk_of_outer {profile : String} {key : ByteArray}
    (rejectInactive : Bool) (h : outerKeyCheckPinnedVk profile key = true) :
    outerTiling2KeyCheckPinnedVk false rejectInactive profile key = true := by
  rw [outerTiling2KeyCheckPinnedVk_false_eq rejectInactive profile key]
  exact h

/-- **The terminal bound of an accepted pinned frame under the multi-hop packages' hop-4
hypotheses.** `TerminalOuterSoundBits124` (what the key-pinning verifier theorems conclude of an
accepted frame) gives CertiFRI's 124-bit bound from exactly the hypotheses a
`ShippedMixedStrictTransparentHop` carries: `hk` (evaluated on the key bytes), `hdec`, `hsys`, and
the fixed-root hypothesis `hT`, `hRoot` (evaluated by no run today). -/
theorem terminalOuterSoundBits124_tiling2 {profile : String}
    {vkBytes claimsBytes compactBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes)
    (hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true)
    (hdec : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P, outerProfileStrict false profile = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      OuterSoundImportedBits124 P vkBytes k sys T :=
  hsound.1 (outerKeyCheckPinnedVk_of_tiling2 hk) k sys T hdec hsys hT hRoot

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk_false_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outerTiling2KeyCheckPinnedVk_false_eq

/-- info: 'Ix.Cert.ProgramBridge.terminalOuterSoundBits124_tiling2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminalOuterSoundBits124_tiling2

end Ix.Cert.ProgramBridge
