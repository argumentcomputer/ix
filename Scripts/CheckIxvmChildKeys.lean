import Ix.Cert.Aggr.FixedIxvmKey
import IxCCAiur.Compression.WireBridge.FixedChild
import IxCCAiur.Compression.WireBridge.UnsegRomMirror
import IxCCAiur.Compression.Refine.Aggr.FixedRangeExecution
import IxCCAiur.Compression.Refine.Aggr.FixedTraversal
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecution
import Ix.Cli.FormalKeys

/-! Evaluate the executable IX-5 child-key premise against the key bytes
from `formal-keys --export`. This makes no assumptions about a proof,
the completeness of an extracted graph, or its query log. -/

open Ix.Cli.FormalKeys Refine.EndToEnd.CompiledIxVMAggrExecution

example : childWidth 0 = 10 ∧ childWidth 1 = 18 := by decide

open Cryptix.CertiFRI.P3.Wire Ix.Cert.MultiStark.Pinned

/-- Each circuit can be checked independently. Queue every circuit before
joining the results so one costly weight calculation cannot block the rest. -/
private def parallelRows (k : Key) : Bool :=
  let tasks := k.circuits.toList.map fun c =>
    Task.spawn fun _ => WireBridge.keyRowWeightsMirrorOk { k with circuits := #[c] }
  tasks.all Task.get

private theorem parallelRows_eq (k : Key) :
    parallelRows k = WireBridge.keyRowWeightsMirrorOk k := by
  apply Bool.eq_iff_iff.mpr
  simp only [parallelRows, List.all_eq_true, List.forall_mem_map, Task.spawn,
    WireBridge.keyRowWeightsMirrorOk, WireBridge.keyRomWidthsMirrorOk, Bool.and_eq_true,
    List.forall_mem_singleton, forall_and]

/-- Per-circuit native ⇒ generic unsegmented-ROM differential check evaluated in parallel
(`D3` §2 item 2b / L14). Provably equal to `WireBridge.keyCircuitUnsegRomMirrorOk`. -/
private def parallelUnsegRomMirror (k : Key) : Bool :=
  let tasks := k.circuits.toList.map fun c =>
    Task.spawn fun _ =>
      !keyCircuitHasUnsegmentedRomPull c || WireBridge.mirrorKeyCircuitHasUnsegmentedRom c
  tasks.all Task.get

theorem parallelUnsegRomMirror_eq (k : Key) :
    parallelUnsegRomMirror k = WireBridge.keyCircuitUnsegRomMirrorOk k := by
  apply Bool.eq_iff_iff.mpr
  simp only [parallelUnsegRomMirror, WireBridge.keyCircuitUnsegRomMirrorOk,
    List.all_eq_true, Array.all_eq_true', List.forall_mem_map, Task.spawn, Array.mem_toList_iff]

private def parallelCheck (vk : ByteArray) (width : Nat) : Bool :=
  match decodeKey vk with
  | none => false
  | some k => keyOk k && !keyHasUnsegmentedRom k &&
      parallelRows k && Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vk &&
      Ix.Cert.MultiStark.KeyBounds.claimLenOk k width

theorem parallelCheck_eq (vk : ByteArray) (width : Nat) :
    parallelCheck vk width = checkChildKey vk width := by
  cases he : decodeKey vk <;> simp [parallelCheck, checkChildKey, he, parallelRows_eq]

namespace ChildKeyDiagnostic

open WireBridge StarkWire CompressWrapPure CompressWrapSpec AggregatePure RecursionEntryPure

private theorem lanes_pos (n : Nat) : romLanesOf n ≠ 0 := by
  unfold romLanesOf
  split_ifs <;> decide

private theorem head_weight (c : SysCircuit) (cs : SysCircuitList)
    (h : circuitCallPullsOk (.cons c cs) ≠ 0) :
    mirrorCircuitRowWeight c ≠ 0 ∧ circuitCallPullsOk cs ≠ 0 := by
  simp only [circuitCallPullsOk, mirrorCircuitRowWeight] at h ⊢
  cases hl : c.lookups <;> simp only [hl] at h ⊢
  · exact ⟨by decide, h⟩
  split at h
  · rename_i hm
    simp only [hm, ↓reduceIte]
    exact ⟨by split <;> first | exact lanes_pos _ | decide, h⟩
  · rename_i hm
    split at h
    · contradiction
    · rename_i hn
      simp only [beq_iff_eq] at hn
      simp only [hm]
      refine ⟨?_, h⟩
      split_ifs <;> first | exact hn | exact lanes_pos _ | decide

private theorem all_weights : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs → circuitCallPullsOk cs ≠ 0 →
    ∀ c ∈ kcs, mirrorKeyCircuitRowWeight c ≠ 0
  | _, [], _, _, _, h => by contradiction
  | .nil, _ :: _, hr, _, _, _ => absurd hr id
  | .cons c cs, kc :: kcs, ⟨hc, hr⟩, ok, x, hx => by
    obtain ⟨hw, ht⟩ := head_weight c cs ok
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [sysCircuit_eq_of_circuitRel hc] at hw
      exact hw
    · exact all_weights cs kcs hr ht x hx

/-- A zero row weight rules out acceptance in the generic child mirror,
even without assuming that the key passes the row-dominance check. -/
theorem no_child_of_zero_weight {kb cb pb : ByteArray} {k : Key} {c : KeyCircuit}
    (hk : decodeKey kb = some k) (hc : c ∈ k.circuits.toList)
    (hz : mirrorKeyCircuitRowWeight c = 0) (kind : Nat) (dV dA : Digest32Words) :
    aggrVerifyChildBytes kind dV dA (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) ≠ 1 := by
  intro h
  have hroot := (aggrVerifyChildBytes_mirrorAccepts h).2
  obtain ⟨hrel, -⟩ := verifyRootBytesWithFloor_decoders hroot hk
  apply all_weights _ _ hrel.2.1 _ c hc hz
  intro bad
  have fail : (verifyBatchWithFloor 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
        (ofBytes pb.data.toList)).val).ok = 0 := by simp [verifyBatchWithFloor, bad]
  simp [verifyRootBytesWithFloor, fail] at hroot

theorem no_result_of_zero_weight {n : Ix.Cert.Aggr.Recursion.ByteNode}
    {k : Key} {c : KeyCircuit} (hk : decodeKey n.1 = some k) (hc : c ∈ k.circuits.toList)
    (hz : mirrorKeyCircuitRowWeight c = 0) : ∀ ap ad, ¬ ChildResult ap ad n := by
  rintro ap ad ⟨kind, _, _, hm, _⟩
  simp only [← ofBytes_eq_ofUInt8List] at hm
  exact no_child_of_zero_weight hk hc hz kind _ _ hm

end ChildKeyDiagnostic

/-- info: 'ChildKeyDiagnostic.no_result_of_zero_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildKeyDiagnostic.no_result_of_zero_weight
/-- info: 'parallelCheck_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parallelCheck_eq

/-- info: 'parallelUnsegRomMirror_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parallelUnsegRomMirror_eq

/-- Compare the fixed-key table model and the pinned row charge on the
same authenticated key. This does not execute the compiled controller. -/
private def compareFixed (raw : ByteArray) : IO Unit := do
  let pk ← IO.ofExcept (MultiStark.FixedIxvmKey.parseIxvmKey raw)
  let tbl := MultiStark.FixedIxvmKey.FlatIxvmTables.ofParsed pk (Address.blake3 raw).hash
  let some k := decodeKey raw | throw (IO.userError "IxVM-C key decoding failed")
  unless pk.circuits.size == k.circuits.size do
    throw (IO.userError "fixed and pinned key circuit counts differ")
  let mut mismatches := 0
  for i in [:k.circuits.size] do
    let fixed := Ix.Cert.Aggr.circuitRowWeightFixedModel tbl i
    let weight := keyCircuitRowWeight k.circuits[i]!
    if fixed != some weight then mismatches := mismatches + 1
    if i == 134 || fixed != some weight then
      IO.println s!"ixvm-c circuit {i}: fixed model {fixed}, pinned {weight}"
  IO.println s!"ixvm-c fixed model: {mismatches} differences across {k.circuits.size} circuits"
  (← IO.getStdout).flush
  unless mismatches == 0 do throw (IO.userError "fixed model row weights differ")


/-- Fast rejection witness for the current pinned IxVM-C key. A successful
probe never bypasses the full check, including on a future key rotation. -/
private def checkKnownMismatch (raw : ByteArray) : IO Unit := do
  let some k := decodeKey raw | throw (IO.userError "IxVM-C key decoding failed")
  let some c := k.circuits[134]? | return
  let mirror := WireBridge.mirrorKeyCircuitRowWeight c
  let pinnedWeight := keyCircuitRowWeight c
  if mirror < pinnedWeight then
    throw (IO.userError s!"ixvm-c circuit 134: mirror weight {mirror}, pinned weight {pinnedWeight}")

open Aiur.Generic

/-- Read the multi-megabyte key without one pending constructor per byte
on the interpreter stack. -/
private def keyBytes (xs : List UInt8) : StarkWire.ByteList :=
  xs.reverse.foldl (fun acc b => .cons b.toNat acc) .nil

private theorem keyBytes_eq (xs : List UInt8) : keyBytes xs = WireBridge.ofBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [keyBytes, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, WireBridge.ofBytes] at *
    rw [ih]

private def checkProgram (s : Source MultiStark.F) (raw : ByteArray)
    (tbl : MultiStark.FixedIxvmKey.FlatIxvmTables) : Bool :=
  let parsed := StarkWire.readSystem (keyBytes raw.data.toList)
  (parsed.ok == 1 && Refine.Aggr.FixedBudget.check s tbl parsed.val &&
    Refine.Aggr.FixedPolicy.programChecks s tbl && Refine.Aggr.FixedExecution.check s tbl parsed.val) &&
    Refine.Aggr.FixedShard.check s tbl parsed.val && Refine.Aggr.FixedVerifier.oodChecks s tbl parsed.val.circuits

theorem checkProgram_eq (s : Source MultiStark.F) (raw : ByteArray)
    (tbl : MultiStark.FixedIxvmKey.FlatIxvmTables) :
    checkProgram s raw tbl = Refine.Aggr.FixedVerifier.programChecks s raw tbl := by
  unfold checkProgram Refine.Aggr.FixedVerifier.programChecks Refine.Aggr.FixedExecution.programChecks
  rw [keyBytes_eq]

private theorem decodeKey_check_eq {bytes : ByteArray} {k : Key} (h : decodeKey bytes = some k) :
    k.check = true := by
  unfold decodeKey at h
  cases hr : Decoder.run key bytes with
  | none => simp [hr] at h
  | some k' =>
    simp only [hr] at h
    split at h
    · cases Option.some.inj h; assumption
    · cases h

private def parallelCheckDecoded (vk : ByteArray) (k : Key) (width : Nat) : Bool :=
  keyOk k && !keyHasUnsegmentedRom k &&
    parallelRows k && Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vk &&
    Ix.Cert.MultiStark.KeyBounds.claimLenOk k width

private theorem parallelCheckDecoded_eq {vk : ByteArray} {k : Key} (hk : decodeKey vk = some k)
    (width : Nat) : parallelCheckDecoded vk k width = checkChildKey vk width := by
  rw [← parallelCheck_eq]
  simp [parallelCheck, parallelCheckDecoded, hk]

private def oneCommitFast (k : Key) : Bool :=
  match k.preprocessedCommit with
  | some ⟨[_]⟩ => true
  | _ => false

private theorem oneCommitFast_spec {k : Key} (h : oneCommitFast k = true) :
    ∃ r, k.preprocessedCommit = some #[r] := by
  unfold oneCommitFast at h
  split at h
  · exact ⟨_, by assumption⟩
  · contradiction

/-- Fast key-distinctness check avoiding quadratic `encodeKey` serialization whenever the two
keys already differ in circuit count or verifying-key digest. Provably equal to
`CompiledIxVMAggrChecks.checkKeys` for all keys. -/
private def checkKeysFast (kA kV : Key) : Bool :=
  oneCommitFast kA && oneCommitFast kV && kA.wireOk && kV.wireOk &&
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check &&
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check &&
    (kA.circuits.size != kV.circuits.size || kA.vkDigest != kV.vkDigest ||
      ((encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default)).data !=
       (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default)).data))

theorem checkKeysFast_eq (kA kV : Key) :
    checkKeysFast kA kV = Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV := by
  unfold checkKeysFast Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys
  change
    (oneCommitFast kA && oneCommitFast kV && kA.wireOk && kV.wireOk &&
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check &&
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check &&
      (kA.circuits.size != kV.circuits.size || kA.vkDigest != kV.vkDigest ||
        ((encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default)).data !=
         (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default)).data))) =
    (oneCommitFast kA && oneCommitFast kV && kA.wireOk && kV.wireOk &&
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check &&
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check &&
      ((encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default)).data !=
       (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default)).data))
  cases hca : oneCommitFast kA <;> cases hcv : oneCommitFast kV <;>
    cases hwa : kA.wireOk <;> cases hwv : kV.wireOk <;>
    cases hka : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check <;>
    cases hkv : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check <;>
    simp only [Bool.false_and, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [Bool.or_eq_true, bne_iff_ne] at h ⊢
    intro hEq
    have hDec := congrArg decodeKey (ByteArray.ext hEq)
    rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwa) hka default,
        Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwv) hkv default] at hDec
    have hKey : Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default =
        Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default := Option.some.inj hDec
    rcases h with (hSz | hDig) | hNe
    · exact hSz (congrArg (fun k => k.circuits.size) hKey)
    · exact hDig (congrArg (fun k => k.vkDigest) hKey)
    · exact hNe hEq
  · intro h
    simp [h]

/-- info: 'checkKeysFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkKeysFast_eq

/-- Decoded-key variant of `checkKeysFast` that skips re-running `Key.check` on keys
already validated by `decodeKey`. -/
private def checkKeysDecodedFast (kA kV : Key) : Bool :=
  oneCommitFast kA && oneCommitFast kV && kA.wireOk && kV.wireOk &&
    (kA.circuits.size != kV.circuits.size || kA.vkDigest != kV.vkDigest ||
      ((encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default)).data !=
       (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default)).data))

private theorem checkKeysDecodedFast_eq {kA kV : Key}
    (hA : kA.check = true) (hV : kV.check = true) :
    checkKeysDecodedFast kA kV = Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV := by
  rw [← checkKeysFast_eq]
  unfold checkKeysDecodedFast checkKeysFast
  cases hca : oneCommitFast kA with
  | false => simp
  | true =>
    cases hcv : oneCommitFast kV with
    | false => simp
    | true =>
      obtain ⟨rA, hrA⟩ := oneCommitFast_spec hca
      obtain ⟨rV, hrV⟩ := oneCommitFast_spec hcv
      have hchkA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true := by
        rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check kA default rA,
            Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hrA]
        exact hA
      have hchkV : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check = true := by
        rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check kV default rV,
            Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hrV]
        exact hV
      simp [hchkA, hchkV]

/-- Stack-safe, parallel executable twin of `FixedTraversal.checkStaticPolicy`,
short-circuiting on the cheap allowed-blob, entry-index, size, and key-digest
checks before decoding either key, avoiding duplicate `decodeKey`/`tableFor`/`Key.check`/
`encodeKey`/`StarkWire.readSystem` passes. Provably equal to `FixedTraversal.checkStaticPolicy`
for every input. -/
private def checkStaticPolicyFast (s : Source MultiStark.F) (kb vkA : ByteArray)
    (tbl : MultiStark.FixedIxvmKey.FlatIxvmTables) (idxA idxV : Nat)
    (blob : List UInt8) : Bool :=
  (blob.length == 80) &&
  ((Refine.Aggr.FixedAllowed.params blob).aggrIdx == idxA) &&
  ((Refine.Aggr.FixedAllowed.params blob).verifyIdx == idxV) &&
  decide (kb.size < 2 ^ 40) &&
  decide (vkA.size < 2 ^ 40) &&
  (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).selfVkDigest
    (Refine.Aggr.FixedTraversal.blake3Words vkA) == 1) &&
  (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).ixvmVkDigest
    (Refine.Aggr.FixedTraversal.blake3Words kb) == 1) &&
  match decodeKey vkA, decodeKey kb with
  | some kA, some kV =>
      checkKeysDecodedFast kA kV &&
      Refine.Aggr.FixedRangeExecution.check s &&
      (match WireBridge.FixedChild.tableFor kb with
       | some t => (t == tbl) && WireBridge.FixedChild.keyChecks t kb kV
       | none => false) &&
      parallelCheckDecoded vkA kA 18 &&
      checkProgram s kb tbl
  | _, _ => false

theorem checkStaticPolicyFast_eq (s : Source MultiStark.F) (kb vkA : ByteArray)
    (tbl : MultiStark.FixedIxvmKey.FlatIxvmTables) (idxA idxV : Nat) (blob : List UInt8) :
    checkStaticPolicyFast s kb vkA tbl idxA idxV blob =
      Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob := by
  unfold checkStaticPolicyFast Refine.Aggr.FixedTraversal.checkStaticPolicy
  cases hA : decodeKey vkA with
  | none => simp
  | some kA =>
    cases hV : decodeKey kb with
    | none => simp
    | some kV =>
      dsimp only
      rw [checkKeysDecodedFast_eq (decodeKey_check_eq hA) (decodeKey_check_eq hV),
          parallelCheckDecoded_eq hA 18, checkProgram_eq]
      have hRead :
          Refine.Aggr.FixedVerifier.programChecks s kb tbl =
            (((StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok == 1) &&
              Refine.Aggr.FixedVerifier.programChecks s kb tbl) := by
        unfold Refine.Aggr.FixedVerifier.programChecks Refine.Aggr.FixedExecution.programChecks
        cases hok : ((StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok == 1) <;> simp [hok]
      have hFixedKey :
          (match WireBridge.FixedChild.tableFor kb with
           | some t => (t == tbl) && WireBridge.FixedChild.keyChecks t kb kV
           | none => false) =
          (WireBridge.FixedChild.checkKey kb &&
            (match WireBridge.FixedChild.tableFor kb with
             | some t => t == tbl
             | none => false)) := by
        unfold WireBridge.FixedChild.checkKey
        cases ht : WireBridge.FixedChild.tableFor kb <;> simp [hV, Bool.and_comm]
      have hOne :
          Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV =
            (oneCommitFast kA && oneCommitFast kV &&
              Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV) := by
        unfold Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys
        change
          (oneCommitFast kA && oneCommitFast kV && kA.wireOk && kV.wireOk &&
            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check &&
            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check &&
            ((encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default)).data !=
             (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default)).data)) =
          (oneCommitFast kA && oneCommitFast kV &&
            (oneCommitFast kA && oneCommitFast kV && kA.wireOk && kV.wireOk &&
              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check &&
              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check &&
              ((encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default)).data !=
               (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default)).data)))
        cases oneCommitFast kA <;> cases oneCommitFast kV <;> simp
      rw [hFixedKey]
      conv_lhs => rw [hOne, hRead]
      change
        ((blob.length == 80) &&
          ((Refine.Aggr.FixedAllowed.params blob).aggrIdx == idxA) &&
          ((Refine.Aggr.FixedAllowed.params blob).verifyIdx == idxV) &&
          decide (kb.size < 2 ^ 40) &&
          decide (vkA.size < 2 ^ 40) &&
          (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).selfVkDigest
            (Refine.Aggr.FixedTraversal.blake3Words vkA) == 1) &&
          (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).ixvmVkDigest
            (Refine.Aggr.FixedTraversal.blake3Words kb) == 1) &&
          ((oneCommitFast kA && oneCommitFast kV &&
              Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV) &&
            Refine.Aggr.FixedRangeExecution.check s &&
            (WireBridge.FixedChild.checkKey kb &&
              (match WireBridge.FixedChild.tableFor kb with | some t => t == tbl | none => false)) &&
            checkChildKey vkA 18 &&
            (((StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok == 1) &&
              Refine.Aggr.FixedVerifier.programChecks s kb tbl))) =
        (oneCommitFast kA &&
          oneCommitFast kV &&
          Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV &&
          Refine.Aggr.FixedRangeExecution.check s &&
          Refine.Aggr.FixedVerifier.programChecks s kb tbl &&
          WireBridge.FixedChild.checkKey kb &&
          (match WireBridge.FixedChild.tableFor kb with | some t => t == tbl | none => false) &&
          ((StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok == 1) &&
          decide (kb.size < 2 ^ 40) &&
          decide (vkA.size < 2 ^ 40) &&
          checkChildKey vkA 18 &&
          (blob.length == 80) &&
          ((Refine.Aggr.FixedAllowed.params blob).aggrIdx == idxA) &&
          ((Refine.Aggr.FixedAllowed.params blob).verifyIdx == idxV) &&
          (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).selfVkDigest
            (Refine.Aggr.FixedTraversal.blake3Words vkA) == 1) &&
          (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).ixvmVkDigest
            (Refine.Aggr.FixedTraversal.blake3Words kb) == 1))
      generalize (blob.length == 80) = b1
      generalize ((Refine.Aggr.FixedAllowed.params blob).aggrIdx == idxA) = b2
      generalize ((Refine.Aggr.FixedAllowed.params blob).verifyIdx == idxV) = b3
      generalize (decide (kb.size < 2 ^ 40)) = b4
      generalize (decide (vkA.size < 2 ^ 40)) = b5
      generalize (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).selfVkDigest
        (Refine.Aggr.FixedTraversal.blake3Words vkA) == 1) = b6
      generalize (AggregatePure.digest32WordsEq (Refine.Aggr.FixedAllowed.params blob).ixvmVkDigest
        (Refine.Aggr.FixedTraversal.blake3Words kb) == 1) = b7
      generalize (oneCommitFast kA) = b8
      generalize (oneCommitFast kV) = b9
      generalize (Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV) = b10
      generalize (Refine.Aggr.FixedRangeExecution.check s) = b11
      generalize (WireBridge.FixedChild.checkKey kb) = b12
      generalize (match WireBridge.FixedChild.tableFor kb with | some t => t == tbl | none => false) = b13
      generalize (checkChildKey vkA 18) = b14
      generalize ((StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok == 1) = b15
      generalize (Refine.Aggr.FixedVerifier.programChecks s kb tbl) = b16
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true]
      tauto

/-- info: 'checkStaticPolicyFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticPolicyFast_eq

private def u64LeBytes (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n >>> (8 * i)) &&& 0xFF)

private def buildAllowedBlob (vmRaw aggrRaw : ByteArray) (idxV idxA : Nat) : List UInt8 :=
  (Address.blake3 vmRaw).hash.data.toList ++ u64LeBytes idxV ++
    (Address.blake3 aggrRaw).hash.data.toList ++ u64LeBytes idxA

private def checkStaticPolicyOnKeys (vmLabel aggrLabel : String) (vmRaw aggrRaw : ByteArray)
    (tbl : MultiStark.FixedIxvmKey.FlatIxvmTables) (src : Source MultiStark.F) : IO Unit := do
  let idxV := 0
  let idxA := 0
  let blob := buildAllowedBlob vmRaw aggrRaw idxV idxA
  unless checkStaticPolicyFast src vmRaw aggrRaw tbl idxA idxV blob do
    throw (IO.userError s!"StaticPolicy failed on the shipped {vmLabel} and {aggrLabel} keys")
  -- Negative controls: swapped keys, swapped digests, wrong blob length, wrong entry indices,
  -- mutated digest byte.
  if checkStaticPolicyFast src aggrRaw vmRaw tbl idxA idxV blob then
    throw (IO.userError s!"StaticPolicy accepted swapped {vmLabel} and {aggrLabel} keys")
  let swappedBlob := buildAllowedBlob aggrRaw vmRaw idxV idxA
  if checkStaticPolicyFast src vmRaw aggrRaw tbl idxA idxV swappedBlob then
    throw (IO.userError "StaticPolicy accepted swapped digests in the allowed blob")
  if checkStaticPolicyFast src vmRaw aggrRaw tbl idxA idxV (blob.take 79) ||
      checkStaticPolicyFast src vmRaw aggrRaw tbl idxA idxV (blob ++ [0]) then
    throw (IO.userError "StaticPolicy accepted a malformed allowed blob length")
  if checkStaticPolicyFast src vmRaw aggrRaw tbl (idxA + 1) idxV blob ||
      checkStaticPolicyFast src vmRaw aggrRaw tbl idxA (idxV + 1) blob then
    throw (IO.userError "StaticPolicy accepted mismatched entry indices")
  let mutatedBlob := match blob with
    | b :: rest => (b ^^^ 1) :: rest
    | [] => []
  if checkStaticPolicyFast src vmRaw aggrRaw tbl idxA idxV mutatedBlob then
    throw (IO.userError "StaticPolicy accepted a mutated digest byte in the allowed blob")
  IO.println s!"StaticPolicy passed on shipped {vmLabel} and {aggrLabel} keys and rejected all 5 negative controls"
  (← IO.getStdout).flush

/-- Compare both fixed function bodies and their actual parameter lists
with the definitions used by the path proofs. The remaining shared
readers are checked on their full call closures. -/
private def checkController (s : Source MultiStark.F) : Bool :=
  Refine.Aggr.FixedDispatch.check s && Refine.Aggr.FixedDispatch.checkLeaf s &&
    Refine.Aggr.FixedClaims.check s

private def checkParent (s : Source MultiStark.F) : IO Unit := do
  unless Refine.Aggr.FixedRangeExecution.check s do
    throw (IO.userError "fixed parent shape, range helper or shared argument reader mismatch")
  for name in ["MultiStark::ix_aggr", "UInt64::to_field", "Aggregation::aggr_wrap",
      "Aggregation::aggr_pair", "Aggregation::aggr_pair_structural",
      "Aggregation::aggr_load_preimage", "Aggregation::aggr_child_range",
      "Aggregation::aggr_output_range", "Aggregation::aggr_range_leaf",
      "Aggregation::aggr_range_join", "Aggregation::aggr_range_root",
      "Aggregation::aggr_load_preamble", "Aggregation::aggr_verify_range_fixed",
      "ProofDeserialize::read_count_at", "ProofDeserialize::read_proof",
      "StarkVerifier::bytes8_le", "Pcs::eg3_add", "Pcs::eg3_eq", "Bytes::address_eq",
      "Aggregation::aggr_discharge_binding", "Aggregation::aggr_cross_binding",
      "Aggregation::aggr_catalog_join", "Aggregation::aggr_dynamic_link",
      "Aggregation::aggr_verify_bridge_cert", "Aggregation::aggr_discharge_eval"] do
    let rest := s.program.functions.filter (·.name != name)
    let missing := { s with program := { s.program with functions := rest } }
    if Refine.Aggr.FixedRangeExecution.check missing then
      throw (IO.userError s!"fixed parent accepted a missing {name}")
  IO.println "prepared parent passed all 19 dispatch cases and missing-function controls"

/-- Evaluate the native ⇒ generic unsegmented-ROM differential gate (`D3` §2 item 2b) on a
key's decoded circuits and verify `fixedIxvmKeyAdmissible` consistency. -/
private def checkUnsegRomDifferential (name : String) (raw : ByteArray) : IO Unit := do
  let some k := decodeKey raw | throw (IO.userError s!"{name} key decoding failed")
  unless parallelUnsegRomMirror k do
    throw (IO.userError s!"{name} failed native ⇒ generic unsegmented-ROM differential gate")
  let natFlag := keyHasUnsegmentedRom k
  let mirFlag := WireBridge.mirrorKeyHasUnsegmentedRom k
  if natFlag && !mirFlag then
    throw (IO.userError s!"{name} violated keyUnsegRomMirrorOk (native=true, mirror=false)")
  IO.println s!"{name} native ⇒ circuit unsegmented-ROM differential gate passed across {k.circuits.size} circuits (native={natFlag}, mirror={mirFlag})"
  (← IO.getStdout).flush

/-- Exercise the 6 adversarial native-true unsegmented-ROM fixtures and clean control against
both `Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible` (`D3` item 2a) and
`WireBridge.keyCircuitUnsegRomMirrorOk` (`D3` item 2b). -/
private def checkAdmissibleAndDifferentialFixtures : IO Unit := do
  for (label, k) in WireBridge.unsegRomAdversarialFixtures do
    unless keyHasUnsegmentedRom k do
      throw (IO.userError s!"adversarial fixture {label} was not flagged by native keyHasUnsegmentedRom")
    unless WireBridge.mirrorKeyHasUnsegmentedRom k do
      throw (IO.userError s!"adversarial fixture {label} was not flagged by mirrorKeyHasUnsegmentedRom")
    unless WireBridge.keyCircuitUnsegRomMirrorOk k && WireBridge.keyUnsegRomMirrorOk k do
      throw (IO.userError s!"adversarial fixture {label} failed keyUnsegRomMirrorOk")
    let raw := encodeKey k
    if Ix.Cert.Aggr.fixedIxvmKeyAdmissible raw || (Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible raw).isOk then
      throw (IO.userError s!"fixedIxvmKeyAdmissible accepted adversarial unsegmented-ROM fixture {label}")
  let clean := WireBridge.unsegRomFixtureClean
  if keyHasUnsegmentedRom clean || WireBridge.mirrorKeyHasUnsegmentedRom clean then
    throw (IO.userError "clean fixture unexpectedly flagged as unsegmented ROM")
  unless WireBridge.keyCircuitUnsegRomMirrorOk clean && WireBridge.keyUnsegRomMirrorOk clean do
    throw (IO.userError "clean fixture failed keyUnsegRomMirrorOk")
  let cleanRaw := encodeKey clean
  unless Ix.Cert.Aggr.fixedIxvmKeyAdmissible cleanRaw do
    throw (IO.userError "fixedIxvmKeyAdmissible rejected clean v6 key fixture")
  IO.ofExcept (Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible cleanRaw)
  IO.println s!"admissible-key refusal and native ⇒ circuit ROM differential gate passed all {WireBridge.unsegRomAdversarialFixtures.length} adversarial fixtures and clean control"
  (← IO.getStdout).flush

/-- Check the table consumed by the fixed child model, including the ROM
charge. Comparing lists also checks the circuit count and order. -/
private def checkFixed (vmName : String) (raw : ByteArray) :
    IO (MultiStark.FixedIxvmKey.FlatIxvmTables × Source MultiStark.F) := do
  IO.ofExcept (Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible raw)
  let some k := decodeKey raw | throw (IO.userError s!"{vmName} key decoding failed")
  let some tbl := WireBridge.FixedChild.tableFor raw | throw (IO.userError "table decoding failed")
  let some ws := WireBridge.fixedRowWeightsWithRom tbl | throw (IO.userError "invalid row charge")
  unless WireBridge.natListToList ws == k.circuits.toList.map keyCircuitRowWeight do
    throw (IO.userError "fixed ROM row charges differ from pinned charges")
  unless WireBridge.FixedChild.checkKey raw do throw (IO.userError "fixed child key rejected")
  if WireBridge.FixedChild.checkEntry tbl raw ByteArray.empty ByteArray.empty then
    throw (IO.userError "fixed child accepted empty claims and proof")
  IO.println s!"{vmName} fixed child key passed, including {k.circuits.size} ROM-aware row charges"
  (← IO.getStdout).flush
  let prog ← IO.ofExcept (MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure raw)
  let prepared ← IO.ofExcept (Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"])
  let src := prepared.environment.source
  checkParent src
  unless raw.size < 2 ^ 40 && tbl.digestWords.size == 8 do
    throw (IO.userError "invalid fixed key length or digest width")
  let expected := Refine.Aggr.FixedBatch.tableDigest tbl
  unless checkProgram src raw tbl do
    throw (IO.userError "fixed controller, batch, key, budget, transcript or shard verification check failed")
  let system := (StarkWire.readSystem (keyBytes raw.data.toList)).val
  let .cons c tail := system.circuits | throw (IO.userError "missing circuits")
  let alteredParams := { system.params with numQueries := system.params.numQueries + 1 }
  if Refine.Aggr.FixedShardPath.constants src { system with params := alteredParams } ||
      Refine.Aggr.FixedActive.check src tbl
        (.cons { c with prepHeight := c.prepHeight + 1 } tail) system.prepIndices ||
      Refine.Aggr.FixedSplit.check src tbl (.cons { c with mainWidth := c.mainWidth + 1 } tail) ||
      Refine.Aggr.FixedNode.checkCircuits src tbl (.cons { c with nodeCount := c.nodeCount + 1 } tail) then
    throw (IO.userError "fixed shard checks accepted altered parameters or circuit metadata")
  let .cons word rest := system.transcriptLimbs | throw (IO.userError "missing transcript limbs")
  let alteredWord := { word with b0 := (word.b0 + 1) % 256 }
  if Refine.Aggr.FixedLimbs.check src (.cons alteredWord rest) ||
      Refine.Aggr.FixedLimbs.check src rest then
    throw (IO.userError "transcript table accepted a changed or missing limb")
  let cap := CompressWrapPure.optCommitCap system.prepCommit
  let changedCap : StarkWire.DigestBytesList := match cap with
    | .nil => .cons ⟨word, word, word, word⟩ .nil
    | .cons d _ => .cons { d with d0 := { d.d0 with b0 := (d.d0.b0 + 1) % 256 } } .nil
  if Refine.Aggr.FixedPrep.check src changedCap then
    throw (IO.userError "preprocessed commitment accepted a changed digest")
  for name in ["batch_challenges_fixed", "fixed_tlimbs", "fixed_prep_cap",
      "assert_batch_pins_shape_fixed", "assert_shard_pins_shape_fixed", "verify_shards_fixed"] do
    let rest := src.program.functions.filter (·.name != ("FixedIxvmKey::" ++ name))
    let missing := { src with program := { src.program with functions := rest } }
    if Refine.Aggr.FixedExecution.check missing tbl system then
      throw (IO.userError s!"fixed program accepted a missing {name}")
  for name in ["verify_shard_fixed", "select_active_fixed", "split_shard_pins_fixed",
      "ood_loop_fixed", "ood_composition_fixed", "logup_steps_fold_fixed",
      "logup_fingerprint_fixed", "fold_roots_fixed", "eval_at_fixed"] do
    let rest := src.program.functions.filter (·.name != ("FixedIxvmKey::" ++ name))
    let missing := { src with program := { src.program with functions := rest } }
    if Refine.Aggr.FixedShard.check missing tbl system &&
        Refine.Aggr.FixedVerifier.oodChecks missing tbl system.circuits then
      throw (IO.userError s!"fixed shard accepted a missing {name}")
  -- Check that the comparisons use the populated tables and count. The
  -- control changes the data while retaining the original prepared source.
  let some row := tbl.circuits[0]? | throw (IO.userError "no circuits")
  let some lk := tbl.lookups[0]? | throw (IO.userError "no lookups")
  let some id := tbl.ids[0]? | throw (IO.userError "no IDs")
  let some nd := tbl.nodes[0]? | throw (IO.userError "no nodes")
  let nd' : MultiStark.FixedIxvmKey.SysNodeData := if nd == .const 0 then .const 1 else .const 0
  let altered := { tbl with circuits := tbl.circuits.set! 0 (row.set! 6 (row.getD 6 0 + 1)) }
  if Refine.Aggr.FixedRows.check src (tbl.circuits.size + 1) ||
      Refine.Aggr.FixedWidths.check src (tbl.circuits.size + 1) ||
      Refine.Aggr.FixedMaps.checkMap src "FixedIxvmKey::key_circuit"
        altered.circuits Refine.Aggr.FixedMaps.circuitV ||
      Refine.Aggr.FixedMaps.checkMap src "FixedIxvmKey::key_lookup"
        (tbl.lookups.set! 0 { lk with argBase := lk.argBase + 1 }) Refine.Aggr.FixedMaps.lookupV ||
      Refine.Aggr.FixedMaps.checkMap src "FixedIxvmKey::key_id" (tbl.ids.set! 0 (id + 1)) Refine.natV ||
      Refine.Aggr.FixedMaps.checkMap src "FixedIxvmKey::key_node" (tbl.nodes.set! 0 nd')
        (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) then
    throw (IO.userError "fixed table comparison accepted a changed count or row")
  if Refine.Aggr.FixedKeyDigest.check src { expected with w7 := (expected.w7 + 1) % 2 ^ 32 } ||
      Refine.Aggr.FixedKeyDigest.check src { expected with w0 := expected.w0 + Refine.p } then
    throw (IO.userError "key assertion accepted a changed or noncanonical word")
  for name in ["FixedIxvmKey::verify_batch_at_fixed", "FixedIxvmKey::verify_batch_fixed",
      "FixedIxvmKey::assert_vk_digest"] do
    let rest := src.program.functions.filter (·.name != name)
    let missing := { src with program := { src.program with functions := rest } }
    if Refine.Aggr.FixedBatch.check missing && Refine.Aggr.FixedKeyDigest.check missing expected then
      throw (IO.userError s!"source comparison accepted a missing {name}")
  let kept := src.program.functions.filter (·.name != "StarkVerifier::batch_rows")
  let missing := { src with program := { src.program with functions := kept } }
  if Refine.StarkVerifier.FixedSource.check missing then
    throw (IO.userError "shared call comparison accepted a missing row checker")
  if checkController MultiStarkSource.Aggregate.source then
    throw (IO.userError "generic controller accepted in place of the fixed controller")
  let name := "Aggregation::aggr_child_check_env_digest"
  let some generic := MultiStarkSource.Aggregate.program.findFunction? name
    | throw (IO.userError "missing reference controller")
  let replaced := src.program.functions.map fun f => if f.name == name then generic else f
  if checkController { src with program := { src.program with functions := replaced } } then
    throw (IO.userError "generic dispatch accepted with fixed helpers")
  for helper in ["Aggregation::aggr_verify_child_fixed", "Aggregation::aggr_claim_digest",
      "StarkVerifier::read_claims"] do
    let rest := src.program.functions.filter (·.name != helper)
    if checkController { src with program := { src.program with functions := rest } } then
      throw (IO.userError s!"controller check accepted a missing {helper}")
  IO.println "prepared fixed aggregator passed the controller, batch, digest, table, row budget, transcript and shard checks including out-of-domain evaluations"
  (← IO.getStdout).flush
  return (tbl, src)

def main (args : List String) : IO Unit := do
  checkAdmissibleAndDifferentialFixtures
  let (fixed, vmProg, aggrProg, vmLabel, aggrLabel, vm, aggr) ← match args with
    | [vm, aggr] =>
      pure (false, compiledIxvmProgram, compiledAggrProgram, "IxVM-C", "aggregation-c", vm, aggr)
    | ["--fixed", vm, aggr] =>
      pure (true, compiledIxvmProgram, compiledAggrProgram, "IxVM-C", "aggregation-c", vm, aggr)
    | ["--fixed-a", vm, aggr] =>
      pure (true, ixvmAProgram, ixvmAFixedAggrProgram, "IxVM-A", "aggregation-a", vm, aggr)
    | _ =>
      throw (IO.userError "expected [--fixed | --fixed-a] IXVM_KEY AGGREGATION_KEY")
  let keys ← [(vmProg, vm, 0), (aggrProg, aggr, 1)].mapM
    fun (name, path, kind) => do
      let p ← pinned name
      let raw ← IO.FS.readBinFile path
      unless p.key == keyDigest raw do throw (IO.userError s!"{name} key digest mismatch")
      return (name, raw, childWidth kind)
  let mut fixedPrepared : Option (MultiStark.FixedIxvmKey.FlatIxvmTables × Source MultiStark.F) := none
  for (name, raw, width) in keys do
    checkUnsegRomDifferential name raw
    if name == vmProg then
      if fixed then
        fixedPrepared := some (← checkFixed name raw)
        continue
      compareFixed raw
      checkKnownMismatch raw
    unless parallelCheck raw width do throw (IO.userError s!"{name} failed checkChildKey")
    IO.println s!"{name} child verifier key conditions passed at width {width}"
  if fixed then
    match keys, fixedPrepared with
    | [(_, vmRaw, _), (_, aggrRaw, _)], some (tbl, src) =>
      checkStaticPolicyOnKeys vmLabel aggrLabel vmRaw aggrRaw tbl src
    | _, _ => pure ()
