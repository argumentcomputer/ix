import Ix.Cert.ProgramBridge.Claimed
import Ix.Cert.ProgramBridge.Retained

set_option autoImplicit false

/-! # The program bridge with the claim table

The claimed observed headline
`Physical.Prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed` gives, besides
the field-argument bound, the claim table it derives the bound from: a predicate `claimed`
listing, for each function the compilation retains, at most `2 ^ 39` argument lists
(`ClaimTable`), such that every recorded call of a retained function has arguments the trace
ROM represents by a claimed argument list (`CallsClaimed`). These are the hypotheses under which
a rejection-sampling loop that never repeats a state runs fewer than `2 ^ 39` rejections.

* `CircuitSoundClaimedTableOf`: `CircuitSoundOf` whose conclusion carries the claim table, the
  claimed calls and the field-argument bound. `circuitSoundClaimedTableOf_of_sourceSoundOf`
  proves it from the source statement.
* `consumerOf_fieldPlainBase_claimedTable(_obs)`: an accepted base-field batch statement gives an
  observed derivation of the entry, a valid ROM of at most `2 ^ 39` entries whose decoded trace
  ROM is valid and carries the calls, a claim table over the retained functions at `2 ^ 39`
  claiming those calls, the field-argument bound, and `P`.
* `retained_ch_sample_of_retainedOkB_aggr` / `_rec`: the transcript samplers
  `Transcript::ch_sample_field` and `Transcript::ch_sample_ext` are retained by every certificate
  on which `retainedOkB` passes for `retainedNamesAggr` / `retainedNamesRec`.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (batchClaimsFp)
open Aiur
open Aiur.Generic.SourceSemantics
  (ObsFn CallsInROM FieldArgsBoundedOn ClaimTable CallsClaimed)

/-- **Circuit-level soundness of `entry` for `P`, with the claim table** over the functions the
compilation retains, the claimed calls and the field-argument bound. -/
def CircuitSoundClaimedTableOf (source : Aiur.Generic.Source Fp) (entry : String) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp))
    (P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop) : Prop :=
  ∀ {id : String → Except String Nat}
    {specialized : Aiur.Generic.Specialized source [entry]}
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config},
    Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg → cfg.bits ≤ 24 →
    ∀ (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id),
    plan.WellFormedActivation →
    ∀ {rom : Aiur.WidthROM Fp}, rom.Valid → rom.entries.length ≤ 2 ^ 39 →
    ∀ (p : Pub) {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
      {result : Aiur.Value Fp},
      Aiur.Circuit.Erasure.Signed compiled.system
          { channel := entry, args := wires, result := output } →
    ∀ {root : Aiur.Circuit.Message Fp},
      Aiur.Optimized.Depth.erase cfg root =
          Aiur.Circuit.Erasure.message compiled.system
            { channel := entry, args := wires, result := output } →
      root.channel ∉ cfg.names →
    ∀ {rows : List (Aiur.Circuit.WeightedRow Fp)}, rows.length ≤ 2 ^ 39 →
      plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () →
      Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues (argsOf p)) →
      Aiur.WireValue.decode specialized.program.enums output = some result →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp))
        (claimed : String → List (Aiur.Value Fp) → Prop),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
          CallsInROM (compiled.traceROM rom) calls ∧
          ClaimTable compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls ∧
          FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) ∧ P calls p

/-- **The claim-table circuit statement follows from the source statement**, through the
claimed observed headline over the depth pass. -/
theorem circuitSoundClaimedTableOf_of_sourceSoundOf {source : Aiur.Generic.Source Fp}
    {entry : String} {Pub : Type} {argsOf : Pub → List (SourceValue Fp)}
    {P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop}
    (sound : SourceSoundOf source entry argsOf P) :
    CircuitSoundClaimedTableOf source entry argsOf P := by
  intro id specialized compiled physical cfg certified bits plan activated rom valid _ p wires
    output result signed root rooted outside rows bound checked arguments decoded
  obtain ⟨value, heap, calls, claimed, observed, -, carried, table, claims, bounded⟩ :=
    physical.depth_grouped_activated_native_heap_sound_goldilocks_claimed compiled certified bits
      plan activated (List.mem_singleton.mpr rfl) valid signed rooted outside bound checked
      arguments decoded
  exact ⟨value, heap, calls, claimed, observed, carried, table, claims, bounded,
    sound p value heap calls observed⟩

/-- The claim-table circuit statement for the trivial `P` holds for every program. -/
theorem circuitSoundClaimedTableOf_true (source : Aiur.Generic.Source Fp) (entry : String)
    {Pub : Type} (argsOf : Pub → List (SourceValue Fp)) :
    CircuitSoundClaimedTableOf source entry argsOf (fun _ _ => True) :=
  circuitSoundClaimedTableOf_of_sourceSoundOf fun _ _ _ _ _ => trivial

/-- The decoded trace ROM of a valid width ROM is valid. -/
theorem traceROM_valid {source : Aiur.Generic.Source Fp} {entries : List String}
    {specialized : Aiur.Generic.Specialized source entries}
    (compiled : Aiur.Optimized.GenericArtifact specialized) {rom : Aiur.WidthROM Fp}
    (valid : rom.Valid) : (compiled.traceROM rom).Valid :=
  Aiur.WireROM.decode_valid (rom.toWireROM_valid valid _ _)

/-- **An accepted batch statement gives an observed derivation of the entry on `p` with the
claim table**: a valid ROM of at most `2 ^ 39` entries whose decoded trace ROM is valid and
carries the calls, a table claiming at most `2 ^ 39` argument lists for each function the
compilation of the link retains and claiming every recorded call of such a function, the
field-argument bound, and `P` for every `P` whose claim-table circuit statement holds. -/
theorem consumerOf_fieldPlainBase_claimedTable {source : Aiur.Generic.Source Fp}
    {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∀ P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop,
      CircuitSoundClaimedTableOf source entry argsOf P →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
        (∃ (rom : WidthROM Fp) (claimed : String → List (Aiur.Value Fp) → Prop),
          rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
          (L.cert.compiled.traceROM rom).Valid ∧
          CallsInROM (L.cert.compiled.traceROM rom) calls ∧
          ClaimTable L.cert.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.cert.compiled.Retained (L.cert.compiled.traceROM rom) claimed calls) ∧
        FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) ∧
        P calls p := by
  intro P hP
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, calls, claimed, hobs, hcarried, htable, hclaimed, hbound, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.signed p) (L.rooted p) (L.outside p)
      hrowsLen hmemo (L.arguments p) L.decoded
  exact ⟨value, heap, calls, hobs,
    ⟨rom, claimed, hvalid, hromLen, traceROM_valid L.cert.compiled hvalid, hcarried, htable,
      hclaimed⟩, hbound, hpc⟩

/-- `consumerOf_fieldPlainBase_claimedTable` at the trivial statement: no hypothesis on the
program beyond the link. -/
theorem consumerOf_fieldPlainBase_claimedTable_obs {source : Aiur.Generic.Source Fp}
    {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (value : SourceValue Fp) (heap : Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      ObsFn source.world entry (argsOf p) [] value heap calls ∧
      (∃ (rom : WidthROM Fp) (claimed : String → List (Aiur.Value Fp) → Prop),
        rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        (L.cert.compiled.traceROM rom).Valid ∧
        CallsInROM (L.cert.compiled.traceROM rom) calls ∧
        ClaimTable L.cert.compiled.Retained claimed (2 ^ 39) ∧
        CallsClaimed L.cert.compiled.Retained (L.cert.compiled.traceROM rom) claimed calls) ∧
      FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨value, heap, calls, hobs, hrom, hbound, -⟩ := consumerOf_fieldPlainBase_claimedTable L
    h hmsg hrows hheights htwo hlk hclaims _ (circuitSoundClaimedTableOf_true source entry argsOf)
  exact ⟨value, heap, calls, hobs, hrom, hbound⟩

/-! ## The transcript samplers are retained -/

theorem ch_sample_field_mem_retainedNamesAggr :
    "Transcript::ch_sample_field" ∈ retainedNamesAggr := by decide +kernel

theorem ch_sample_ext_mem_retainedNamesAggr :
    "Transcript::ch_sample_ext" ∈ retainedNamesAggr := by decide +kernel

theorem ch_sample_field_mem_retainedNamesRec :
    "Transcript::ch_sample_field" ∈ retainedNamesRec := by decide +kernel

theorem ch_sample_ext_mem_retainedNamesRec :
    "Transcript::ch_sample_ext" ∈ retainedNamesRec := by decide +kernel

/-- A certificate on which `retainedOkB retainedNamesAggr` passes retains both transcript
samplers. -/
theorem retained_ch_sample_of_retainedOkB_aggr {source : Aiur.Generic.Source Fp}
    {entry : String} {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    (h : retainedOkB retainedNamesAggr cert = true) :
    cert.compiled.Retained "Transcript::ch_sample_field" ∧
      cert.compiled.Retained "Transcript::ch_sample_ext" :=
  ⟨retainedOkB_spec h _ ch_sample_field_mem_retainedNamesAggr,
    retainedOkB_spec h _ ch_sample_ext_mem_retainedNamesAggr⟩

/-- A certificate on which `retainedOkB retainedNamesRec` passes retains both transcript
samplers. -/
theorem retained_ch_sample_of_retainedOkB_rec {source : Aiur.Generic.Source Fp}
    {entry : String} {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    (h : retainedOkB retainedNamesRec cert = true) :
    cert.compiled.Retained "Transcript::ch_sample_field" ∧
      cert.compiled.Retained "Transcript::ch_sample_ext" :=
  ⟨retainedOkB_spec h _ ch_sample_field_mem_retainedNamesRec,
    retainedOkB_spec h _ ch_sample_ext_mem_retainedNamesRec⟩

end Ix.Cert.ProgramBridge
