import Ix.Cert.IxVMBridge.ShardedRom
import Ix.Cert.IxVMBridge.Budget

set_option autoImplicit false

/-! # The ROM of a one-shard batch with unsegmented memory

An unsegmented ROM circuit starts every trace at address `0` (`isFirstRow · addr = 0`) and steps
the address by its lane count, so one trace of a width addresses each entry once
(`extractWidthROM_valid_unsegmented`). In a batch of one shard, every circuit has at most one
trace (`shardTraces_length_le_one`): the active circuits of the one header are distinct. So the
ROM read off the sharded ROM traces is the ROM of one trace per width, and it is valid
(`extractWidthROMSharded_valid_unsegmented`).
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge
open Aiur Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (SmallCast)

section Heads

variable {F : Type} [Field F] [DecidableEq F]

/-- The trace of no rows. -/
def emptyTrace : CircuitTrace F := ⟨0, fun _ _ => 0, fun _ _ => 0⟩

/-- The first trace of a list, or the trace of no rows. -/
def headTrace : List (CircuitTrace F) → CircuitTrace F
  | [] => emptyTrace
  | tr :: _ => tr

theorem extractRomEntries_emptyTrace (w : ℕ) (layout : RomLayout) :
    extractRomEntries w layout (emptyTrace (F := F)) = [] := by
  unfold extractRomEntries klaneRomEntries
  split
  · simp [scalarRomTraceEntries, emptyTrace]
  · simp [vecTraceEntries, emptyTrace]

theorem flatMap_eq_headTrace (w : ℕ) (layout : RomLayout) {trs : List (CircuitTrace F)}
    (h : trs.length ≤ 1) :
    trs.flatMap (extractRomEntries w layout) = extractRomEntries w layout (headTrace trs) := by
  match trs, h with
  | [], _ => simp [headTrace, extractRomEntries_emptyTrace]
  | [tr], _ => simp [headTrace]
  | _ :: _ :: _, h => simp at h

/-- With at most one trace per width, the sharded ROM is the ROM of the first traces. -/
theorem extractWidthROMSharded_eq_heads (romWidths : List ℕ) (layout : RomLayout) :
    ∀ (romTrs : List (List (CircuitTrace F))), (∀ trs ∈ romTrs, trs.length ≤ 1) →
      extractWidthROMSharded romWidths layout romTrs =
        extractWidthROM romWidths layout (romTrs.map headTrace) := by
  induction romWidths with
  | nil => intro _ _; simp [extractWidthROMSharded, extractWidthROM]
  | cons w ws ih =>
    intro romTrs h
    match romTrs with
    | [] => simp [extractWidthROMSharded, extractWidthROM]
    | trs :: rest =>
      have hrest := ih rest fun t ht => h t (List.mem_cons_of_mem _ ht)
      simp only [extractWidthROMSharded, extractWidthROM] at hrest ⊢
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.map_cons]
      rw [flatMap_eq_headTrace w layout (h trs List.mem_cons_self)]
      simp only [WidthROM.mk.injEq] at hrest
      rw [hrest]

/-- **The ROM of one-trace-per-width unsegmented ROM circuits is valid**: from the AIR of the
unsegmented ROM circuits on their traces, distinct widths, and lanes times height within the
small-cast bound. -/
theorem extractWidthROMSharded_valid_unsegmented {bound : ℕ} (small : SmallCast F bound)
    (romWidths : List ℕ) (hnd : romWidths.Nodup) (layout : RomLayout) (logBlowup extDegree : ℕ)
    (romTrs : List (List (CircuitTrace F)))
    (hair : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr)
      ((lowerRomCircuitsWithLayout (F := F) romWidths false layout).map
        (compileRetune logBlowup extDegree)) romTrs)
    (hone : ∀ trs ∈ romTrs, trs.length ≤ 1)
    (hcap : List.Forall₂ (fun w trs => ∀ tr ∈ trs, romLayoutLanes layout w * tr.height ≤ bound)
      romWidths romTrs) :
    (extractWidthROMSharded romWidths layout romTrs).Valid := by
  rw [extractWidthROMSharded_eq_heads romWidths layout romTrs hone]
  refine extractWidthROM_valid_unsegmented small romWidths hnd layout logBlowup extDegree _ ?_ ?_
  · refine List.forall₂_map_right_iff.mpr (hair.imp fun c trs htr => ?_)
    match trs, htr with
    | [], _ => intro r hr; simp [headTrace, emptyTrace] at hr
    | tr :: _, htr => exact htr tr List.mem_cons_self
  · refine List.forall₂_map_right_iff.mpr (hcap.imp fun w trs htr => ?_)
    match trs, htr with
    | [], _ => simp [headTrace, emptyTrace]
    | tr :: _, htr => exact htr tr List.mem_cons_self

end Heads

/-! ## One shard -/

section OneShard

variable {F D : Type}

/-- The active circuits of a header are distinct. -/
theorem activeIndices_nodup (active : Array Bool) : (activeIndices active).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- **In a batch of one shard every circuit has at most one pair.** -/
theorem shardPairs_filter_length_le_one {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hpre : pre.headers = #[hdr]) (ci : ℕ) :
    ((shardPairs pre).filter fun q => q.2.2.1 == ci).length ≤ 1 := by
  have hsp : shardPairs pre = (activeIndices hdr.active).zipIdx.map fun p => (0, hdr, p) := by
    simp [shardPairs, hpre]
  rw [hsp, List.filter_map, List.length_map]
  have key : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Nodup → ∀ g : ℕ × ℕ → Bool,
      (∀ p, g p = true → p.1 = ci) → (l.filter g).length ≤ 1 := by
    intro l hnd g hg
    have hnd' : ((l.filter g).map Prod.fst).Nodup :=
      hnd.sublist (List.Sublist.map _ List.filter_sublist)
    have hsub : (l.filter g).map Prod.fst ⊆ [ci] := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simp [hg p (List.mem_filter.mp hp).2]
    simpa using (hnd'.subperm hsub).length_le
  refine key _ ?_ _ fun p hp => ?_
  · rw [List.zipIdx_map_fst]
    exact activeIndices_nodup hdr.active
  · simpa using hp

end OneShard

theorem shardTraces_length_le_one (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks
      Cryptix.CertiFRI.P3.Digest)
    {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    {hdr : ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} (hpre : pre.headers = #[hdr])
    (t : ℕ × ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest × (ℕ × ℕ) → ℕ → ℕ →
      Cryptix.CertiFRI.P3.Goldilocks) (n : ℕ) :
    ∀ trs ∈ shardTraces sys pre t n, trs.length ≤ 1 := by
  intro trs htrs
  simp only [shardTraces, List.mem_map, List.mem_range] at htrs
  obtain ⟨ci, -, rfl⟩ := htrs
  rw [List.length_map]
  exact shardPairs_filter_length_le_one hpre ci

end Ix.Cert.ProgramBridge
