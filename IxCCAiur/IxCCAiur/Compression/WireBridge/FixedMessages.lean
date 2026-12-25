import IxCCAiur.Compression.WireBridge.MessagePolicy
import Ix.Cert.Aggr.FixedIxvmKey

/-! # Closure message policy for the fixed IxVM table

The fixed child verifier reads the baked-in circuit table. Its MEMSEG
lookup analysis can differ from the generic verifier's. We compare its
deduplicated widths directly with the decoded key, independently of the
batch and of the generic mirror's row weights. -/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open MultiStark.FixedIxvmKey (FlatIxvmTables)

/-- Scan the remaining circuit rows as in `system_rom_widths_fixed`. The
recursive tail takes priority when several circuits share one width. -/
def fixedRomWidthsFrom (tbl : FlatIxvmTables) (ci : Nat) : Nat → NatList
  | 0 => .nil
  | rem + 1 =>
    let tail := fixedRomWidthsFrom tbl (ci + 1) rem
    match tbl.circuits[ci]? with
    | none => tail
    | some row =>
      match Ix.Cert.Aggr.circuitMemsegWidthFixedModel tbl
          (row.getD 0 0) (row.getD 5 0) (row.getD 6 0) with
      | none => tail
      | some w => if natInList tail w == 1 then tail else .cons w tail

/-- The list used by the fixed-key closure-width check. -/
def fixedRomWidths (tbl : FlatIxvmTables) : NatList :=
  fixedRomWidthsFrom tbl 0 tbl.circuits.size

/-- Compare both the membership policy and the pair-count multiplier.
The count test also guards against duplicate widths inflating that bound. -/
def fixedRomWidthsOk (tbl : FlatIxvmTables) (k : Key) : Bool :=
  let fixed := natListToList (fixedRomWidths tbl)
  let pinned := Ix.Cert.MultiStark.Pinned.keyRomWidths k
  fixed.all (fun w => pinned.contains w) && decide (fixed.length ≤ pinned.size)

theorem fixedRomWidthsOk_spec {tbl : FlatIxvmTables} {k : Key}
    (h : fixedRomWidthsOk tbl k = true) :
    (∀ w ∈ natListToList (fixedRomWidths tbl),
      w ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths k).toList) ∧
    (natListToList (fixedRomWidths tbl)).length ≤
      (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size := by
  simpa only [fixedRomWidthsOk, Bool.and_eq_true, List.all_eq_true,
    Array.contains_iff_mem, Array.mem_toList_iff, decide_eq_true_eq] using h

/-- The pair shape, width loop and pair count checked with the fixed table
give the pinned batch message policy. The static certificate compares the
two lists of widths once per key. -/
theorem messagesOk_of_fixed {tbl : FlatIxvmTables} {k : Key}
    (hrom : fixedRomWidthsOk tbl k = true)
    (hnomem : Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    {ms : BatchMessageList}
    {msgs : Array (Stark.BatchMessage Goldilocks)} {shards : Nat}
    (hmr : LRel MessageRel (batchMessageListToList ms) msgs.toList)
    (hB : ∀ mm ∈ batchMessageListToList ms, MsgB mm)
    (hpairs : assertClosurePairs ms u64Zero u64Zero 0 = 1)
    (hw : (assertClosureWidthsLoop ms (fixedRomWidths tbl) 0).fst ≠ 0)
    (hcount : (assertClosureWidthsLoop ms (fixedRomWidths tbl) 0).snd ≤
      shards * natListLen (fixedRomWidths tbl)) :
    Ix.Cert.MultiStark.Pinned.messagesOk k shards msgs = true := by
  have hlen : (batchMessageListToList ms).length = msgs.size := hmr.length_eq
  obtain ⟨hsub, hlenW⟩ := fixedRomWidthsOk_spec hrom
  obtain ⟨hsnd, hpull⟩ := closureWidths_spec ms (fixedRomWidths tbl) 0 hw
  have hixr : LRel IxMessageRel (batchMessageListToList ms) (msgs.map toIxMessage).toList := by
    rw [Array.toList_map]
    clear hlen hsnd hpull hB hpairs
    generalize batchMessageListToList ms = l at hmr ⊢
    generalize msgs.toList = l' at hmr ⊢
    induction l generalizing l' with
    | nil => cases l' with
      | nil => trivial
      | cons _ _ => exact absurd hmr id
    | cons x xs ih => cases l' with
      | nil => exact absurd hmr id
      | cons y ys => exact ⟨hmr.1, ih ys hmr.2⟩
  have hcp := checkClosurePairs_of_assert hixr hB hpairs
  unfold Ix.Cert.MultiStark.Pinned.messagesOk
  simp only [hunseg, hnomem, Bool.not_false, Bool.or_true, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hcp, ?_⟩, fun i hi => ?_⟩
  · have e1 : natListLen (fixedRomWidths tbl) ≤
        (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size := by
      rw [natListLen_eq]; exact hlenW
    have hmul : shards * natListLen (fixedRomWidths tbl) ≤
        shards * (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size :=
      Nat.mul_le_mul_left shards e1
    rw [← hlen]
    rw [hsnd] at hcount
    omega
  · rw [← hlen] at hi
    obtain ⟨pull, hp, pc, pw, pa, hpa, hnat⟩ := hpull i hi
    obtain ⟨b, hb, hrb⟩ := lrel_getElem? hmr hp
    rw [Array.getElem?_toList] at hb
    have hargs := hrb.1
    rw [hpa] at hargs
    obtain ⟨c, w, a, hba, -, hrw, -⟩ := words3_of hargs
    rw [glValBytes_of_rel hrw] at hnat
    have hmem := hsub _ (mem_of_natInList hnat)
    have hx : msgs[2 * i]?.bind (fun x => x.args[1]?) = some w := by
      rw [hb]
      show b.args[1]? = some w
      rw [hba]
      rfl
    rw [hx]
    exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hmem)

/-- Changing the commitment within a fixed-key family does not change this
certificate for a given table. -/
theorem fixedRomWidthsOk_with_commit (tbl : FlatIxvmTables) (k : Key)
    (pc : Option (Array Digest)) :
    fixedRomWidthsOk tbl { k with preprocessedCommit := pc } = fixedRomWidthsOk tbl k := rfl

/-- info: 'WireBridge.fixedRomWidthsOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.fixedRomWidthsOk_spec

/-- info: 'WireBridge.messagesOk_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.messagesOk_of_fixed

/-- info: 'WireBridge.fixedRomWidthsOk_with_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.fixedRomWidthsOk_with_commit

end WireBridge
