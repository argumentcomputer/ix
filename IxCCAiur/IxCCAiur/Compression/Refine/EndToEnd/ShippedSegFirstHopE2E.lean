import IxCCAiur.Compression.Refine.EndToEnd.SegFirstHopE2E
import Ix.Cert.ProgramBridge.SegOuterLinkKey
import Ix.Cert.ProgramBridge.SegOuterProfile

/-!
# The shipped segmented first hop, from what a run computes (`Refine.EndToEnd.ShippedSegFirstHopE2E`)

`SegFirstHopE2E.ShippedSegPinnedHop` is the first hop of the shipped `lean-tiling2-v1` ladder as a
record of data and hypotheses. This file builds the record from the values and Booleans that
`Scripts/CheckHop1SegLink.lean` computes, so that every field has one of three sources:

* **proved**: `hpre`, `hS16` (`segHopProfile_shards_le`), `hdec` (`segOuterKeyOfCertOf_decode`),
  and `LO`, `hret` given the runs below (`segOuterLink_formalKey_of_checks_cert`);
* **a value a run computes**: the preparation, the certificate and its numbering, the execution
  export, the key (`segOuterKeyOfCertOf` at the `compact` profile), its pinned system;
* **a Boolean a run evaluates**, each a hypothesis here and a line of the runner: `hm` (`matches`),
  `hret` (`retained`), `hlink` (`segOuterLinkChecksB`), `hchk` (`rootChecksOfB`), `hkc`
  (`keyChecksPinnedImported`).

The hypotheses are stated on the terms the runner evaluates (`callableIndexFast` for the callable
numbering, the certificate `buildExportedOf` returns), so a line of its output is a hypothesis
without a further step. That the key is the pinned one (`digest_match`: the BLAKE3 digest of
`encodeKey key` is `hop_pins[0].vk_digest`) is not a hypothesis of the hop: it says which key the
ladder's second hop fixes, and belongs to the statement about the shipped ladder.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.SegFirstHopE2E

open Aiur
open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (callableIndexFast callableIndexFast_eq)

/-- **The shipped segmented first hop, from what a run computes.** For a preparation of
`MultiStark.compressWrapProgram`, the certificate and export of `CompressWrap::verify_root`, and
the key `segOuterKeyOfCertOf` computes at the `compact` profile: if the five Booleans hold, there
is a `ShippedSegPinnedHop` at that key, its own encoding as key bytes, the profile
`segHopProfile key sys` and the preset `.ultraZk`. -/
theorem shippedSegPinnedHop_of_checks
    {prep : Aiur.Modules.Prepared MultiStark.compressWrapProgram}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source MultiStark.compressWrapEntry id}
    {ex : Aiur.Execution.Export Fp} {key : Key} {sys : System Goldilocks Digest}
    (hm : MultiStarkSource.WideCW.Matches prep)
    (hb : buildExportedOf prep.environment.source MultiStark.compressWrapEntry
      MultiStark.functionGroups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution [MultiStark.compressWrapEntry] = .ok ex)
    (hret : retainedOkB retainedNamesRec cert = true)
    (hk : segOuterKeyOfCertOf OuterProfile.compact.fri cert ex
      (callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry) = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hlink : segOuterLinkChecksB OuterProfile.compact.fri (certBytecodeOf cert ex)
      (callableIndexFast (certBytecodeOf cert ex)) cert.plan key = true)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      (callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry) = true)
    (hkc : (segHopProfile key sys).keyChecksPinnedImported .ultraZk (encodeKey key)
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
        (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex))) false true = true) :
    ∃ h : ShippedSegPinnedHop,
      h.prep = prep ∧
      h.idx = callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry ∧
      h.vkBytes = encodeKey key ∧ h.key = key ∧ h.sys = sys ∧
      h.Pf = segHopProfile key sys ∧ h.pre = .ultraZk ∧ h.balance = false := by
  have hlink' := hlink
  rw [callableIndexFast_eq] at hlink'
  obtain ⟨L, hL⟩ := segOuterLink_formalKey_of_checks_cert (widths := [8, 8]) hb hex hk hsys
    hlink' hchk
  have hret' : retainedOkB retainedNamesRec L.cert = true := by
    have h := congrArg (fun p : (Σ id : String → Except String Nat,
      CompiledCertOf prep.environment.source MultiStark.compressWrapEntry id) =>
        retainedOkB retainedNamesRec p.2) hL
    exact h.trans hret
  exact ⟨{ prep := prep
           hm := hm
           idx := callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry
           balance := false
           Pf := segHopProfile key sys
           pre := .ultraZk
           hpre := Or.inr rfl
           hS16 := segHopProfile_shards_le key sys
           vkBytes := encodeKey key
           key := key
           sys := sys
           T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
             (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex))
           LO := L
           hret := hret'
           hdec := segOuterKeyOfCertOf_decode hk
           hsys := hsys
           hkc := hkc }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The shipped first hop as a stated hop of a ladder, from what a run computes**: a
`WideStatedHop` with the key bytes `encodeKey key`, transparent, charged the transcript load of a
batch of `2 ^ 16 + 1` segments. Its specification, statement equality and 124-bit bound are those
of `CompressWrapSegPinnedHop.toStated`. -/
theorem shippedSegStatedHop_of_checks
    {prep : Aiur.Modules.Prepared MultiStark.compressWrapProgram}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source MultiStark.compressWrapEntry id}
    {ex : Aiur.Execution.Export Fp} {key : Key} {sys : System Goldilocks Digest}
    (hm : MultiStarkSource.WideCW.Matches prep)
    (hb : buildExportedOf prep.environment.source MultiStark.compressWrapEntry
      MultiStark.functionGroups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution [MultiStark.compressWrapEntry] = .ok ex)
    (hret : retainedOkB retainedNamesRec cert = true)
    (hk : segOuterKeyOfCertOf OuterProfile.compact.fri cert ex
      (callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry) = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hlink : segOuterLinkChecksB OuterProfile.compact.fri (certBytecodeOf cert ex)
      (callableIndexFast (certBytecodeOf cert ex)) cert.plan key = true)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      (callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry) = true)
    (hkc : (segHopProfile key sys).keyChecksPinnedImported .ultraZk (encodeKey key)
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
        (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex))) false true = true) :
    ∃ h : ShippedSegPinnedHop,
      h.toStated.vkBytes = encodeKey key ∧
      h.toStated.idx = callableIndexFast (certBytecodeOf cert ex) MultiStark.compressWrapEntry ∧
      h.toStated.isTransparent = true ∧ h.toStated.loadCap = 2 ^ 16 + 1 := by
  obtain ⟨h, -, hidx, hvk, -, -, hPf, -, -⟩ :=
    shippedSegPinnedHop_of_checks hm hb hex hret hk hsys hlink hchk hkc
  refine ⟨h, hvk, hidx, rfl, ?_⟩
  show h.Pf.bounds.shards + 1 = 2 ^ 16 + 1
  rw [hPf, segHopProfile_shards]

/-! ## Axiom fence -/

/-- info: 'Refine.EndToEnd.SegFirstHopE2E.shippedSegPinnedHop_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedSegPinnedHop_of_checks

/-- info: 'Refine.EndToEnd.SegFirstHopE2E.shippedSegStatedHop_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedSegStatedHop_of_checks

end Refine.EndToEnd.SegFirstHopE2E
