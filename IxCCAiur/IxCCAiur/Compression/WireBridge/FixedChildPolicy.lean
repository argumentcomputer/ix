import IxCCAiur.Compression.WireBridge.FixedBudget
import IxCCAiur.Compression.WireBridge.FixedChildChecks
import IxCCAiur.Compression.WireBridge.FixedChildCore
import IxCCAiur.Compression.WireBridge.FixedChildRows
import IxCCAiur.Compression.WireBridge.FixedChildShard
import IxCCAiur.Compression.WireBridge.FixedMessages

/-! # A pinned byte verification from the fixed table checks

The table side checks cover all circuit indices and ROM widths. The
batch side uses those same weights and widths on the decoded headers and
messages. No comparison with the generic mirror weights occurs here.
-/

set_option autoImplicit false

namespace WireBridge.FixedChild

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open MultiStark.FixedIxvmKey
open Ix.Cert.MultiStark.Pinned (keyOk keyHasUnsegmentedRom aiurProfile proofMessagesBytes
  verifyBatchBytesPinnedQ verifyBatchBytesPinnedQ_of)

/-- All static checks use the same key and table. -/
def keyChecks (tbl : FlatIxvmTables) (kb : ByteArray) (k : Key) : Bool :=
  keyOk k && !keyHasUnsegmentedRom k && fixedWeightsCover tbl k && fixedRomWidthsOk tbl k &&
    Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb &&
    Ix.Cert.MultiStark.KeyBounds.claimLenOk k 10

/-- Construct the flat table from the exact bytes submitted to the native
key decoder. The fixed controller obtains the key from this table, not
from the child's proof stream. -/
def tableFor (kb : ByteArray) : Option FlatIxvmTables := do
  let pk ← (parseIxvmKey kb).toOption
  return FlatIxvmTables.ofParsed pk (Address.blake3Pure kb).hash

def checkKey (kb : ByteArray) : Bool :=
  match tableFor kb, decodeKey kb with
  | some tbl, some k => keyChecks tbl kb k
  | _, _ => false

theorem checkKey_spec {kb : ByteArray} :
    checkKey kb = true ↔ ∃ tbl k, tableFor kb = some tbl ∧ decodeKey kb = some k ∧
      keyChecks tbl kb k = true := by
  cases ht : tableFor kb <;> cases hk : decodeKey kb <;> simp [checkKey, ht, hk]

/-- These are the table-dependent checks on one proof. The row model
includes the unsegmented ROM charge. -/
structure TableChecks (tbl : FlatIxvmTables) (pb : ByteArray) : Prop where
  rows : ∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws (proof pb).headers 0 = 1
  widths : (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).fst ≠ 0
  count : (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).snd ≤
    shardHeaderListLen (proof pb).headers * natListLen (fixedRomWidths tbl)

variable {kb cb pb : ByteArray} {k : Key} {tbl : FlatIxvmTables}

/-- Transfer both batch policy and the field verifier for a selectable
quotient-domain check. The residual Boolean test is on these same bytes. -/
theorem Run.pinned {qlog : Circuit Goldilocks → Nat}
    (r : Run kb cb pb) (hk : decodeKey kb = some k)
    (checks : keyChecks tbl kb k = true) (t : TableChecks tbl pb)
    (rest : restDerivedBQ qlog kb pb k = true) :
    verifyBatchBytesPinnedQ qlog kb cb (proofMessagesBytes pb) pb = true := by
  simp only [keyChecks, Bool.and_eq_true, Bool.not_eq_true'] at checks
  obtain ⟨⟨⟨⟨⟨hkey, hunseg⟩, cover⟩, rom⟩, hbounds⟩, hwidth⟩ := checks
  obtain ⟨hpin, -, S, hS, hB, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨a, ha, hr, hc⟩ := r.decoded
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (sys kb).params.pinning = 1 := by
    unfold sys
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcov := r.covered hrel hr hwidth
  have hpow := r.pow hrel hr
  have hrank := (readSystem_sound _ r.keyRead).2.2.2.2.2.1.prepIndices_ranked
  have hfixed := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  have hchecks := mirrorRunnableFullAtQ_of_fixed hk hkey ha hS hr r.keyRead r.count
    r.accepted hbounds hcov (fun _ _ _ _ hh hp hP hok =>
      pins_fixedActive_of_fixed hrel (decodeKey_check hk) hS hp1 hr r.challenges hh hp hP hok) rest
  have core := r.core hk hkey ha hS hr (qlog := qlog) fun _ _ _ _ hch hz hsh hh hp hP hok =>
    shardObligations_of_fixed hrel (decodeKey_check hk) hS hrank hfixed hp1 hr r.challenges
      hch hz hsh hh hp hP hok hchecks
  simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true, Bool.not_eq_true'] at hkey
  have hmsg : Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
      a.batch.preamble.messages = true := by
    refine messagesOk_of_fixed rom hkey.2 hunseg hr.1.2.1 (readBatchProof_messagesBytes 1 _)
      r.pairs t.widths ?_
    rw [← Array.length_toList, ← hr.1.1.length_eq, ← shardHeaderListLen_eq]
    exact t.count
  obtain ⟨ws, hw, hrows⟩ := t.rows
  have rows := batchRowsOk_of_fixed_with_rom (pre := a.batch.preamble) cover hw hr.1.1 hrows
  have budget := rowBudgetOk_of_weights (pre := a.batch.preamble) hrel hS hB hkey.1.1.2 hp1
    hr.1.1 (fixedRowWeightsWithRom_length cover hw) hrows r.budget r.logHeight
  have hfix : Stark.Admissible.fixedActiveOk S a.batch.preamble = true :=
    fixedActiveOk_of_verifyShards hrel hS hr.1.1 r.accepted
  have hpre : (aiurProfile k).pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true]
    refine ⟨⟨hcov, ?_, ?_⟩, budget⟩
    · show (!true || _) = true
      simpa using hfix
    · exact hpow
  have hm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hr.1.2.1 r.pairs)
  exact verifyBatchBytesPinnedQ_of hk (by simpa only [keyOk, Bool.and_eq_true,
    Bool.not_eq_true'] using hkey) hS hc hm ha (by simp [hmsg, rows, hpow]) hpre core rfl rfl
    (by simp [Profile.statementAdmitted, aiurProfile])

/-- info: 'WireBridge.FixedChild.Run.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.pinned

end WireBridge.FixedChild
