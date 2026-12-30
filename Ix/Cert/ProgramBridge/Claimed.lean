import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.ProgramBridge.RootCheck
import Aiur.Optimized.Claimed.Headline

set_option autoImplicit false

/-! # The program bridge with the field-argument bound

The memo checker accepts one row per distinct claim, so an accepted batch of at most `2 ^ 39`
rows bounds the distinct calls of the derivation it certifies: by the claimed observed headline
`Physical.Prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed`, every recorded
call of a function the compilation retains (`GenericArtifact.Retained`: not inlined) is claimed
by a row, so at most `2 ^ 39` distinct field elements occur at any argument position of any
retained function (`FieldArgsBoundedOn`).

* `CircuitSoundClaimedOf`: `CircuitSoundOf` whose conclusion also carries that bound.
  `circuitSoundClaimedOf_of_sourceSoundOf` proves it from the source statement through the
  claimed headline.
* `consumerOf_fieldPlainBase_claimed`: an accepted base-field batch statement gives an observed
  derivation of the entry, its calls carried by a valid ROM of at most `2 ^ 39` entries, the
  field-argument bound on the retained functions, and `P`.
* `retainedOkB_spec`: the runnable check `retainedOkB names cert` gives that every function of
  `names` is retained, so the bound holds at every function of `names`
  (`fieldArgsBounded_of_retainedOkB`).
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
open Aiur.Generic.SourceSemantics (ObsFn CallsInROM FieldArgsBoundedOn fieldArgsAt)

/-- **Circuit-level soundness of `entry` for `P`, with the field-argument bound** on the
functions the compilation retains. -/
def CircuitSoundClaimedOf (source : Aiur.Generic.Source Fp) (entry : String) {Pub : Type}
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
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
          CallsInROM (compiled.traceROM rom) calls ∧
          FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) ∧ P calls p

/-- **The claimed circuit statement follows from the source statement**, through the claimed
observed headline over the depth pass. -/
theorem circuitSoundClaimedOf_of_sourceSoundOf {source : Aiur.Generic.Source Fp}
    {entry : String} {Pub : Type} {argsOf : Pub → List (SourceValue Fp)}
    {P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop}
    (sound : SourceSoundOf source entry argsOf P) :
    CircuitSoundClaimedOf source entry argsOf P := by
  intro id specialized compiled physical cfg certified bits plan activated rom valid _ p wires
    output result signed root rooted outside rows bound checked arguments decoded
  obtain ⟨value, heap, calls, -, observed, -, carried, -, -, bounded⟩ :=
    physical.depth_grouped_activated_native_heap_sound_goldilocks_claimed compiled certified bits
      plan activated (List.mem_singleton.mpr rfl) valid signed rooted outside bound checked
      arguments decoded
  exact ⟨value, heap, calls, observed, carried, bounded, sound p value heap calls observed⟩

/-- The claimed circuit statement for the trivial `P` holds for every program. -/
theorem circuitSoundClaimedOf_true (source : Aiur.Generic.Source Fp) (entry : String)
    {Pub : Type} (argsOf : Pub → List (SourceValue Fp)) :
    CircuitSoundClaimedOf source entry argsOf (fun _ _ => True) :=
  circuitSoundClaimedOf_of_sourceSoundOf fun _ _ _ _ _ => trivial

/-- **An accepted batch statement gives an observed derivation of the entry on `p` with the
field-argument bound**: its calls are carried by a valid ROM of at most `2 ^ 39` entries, at most
`2 ^ 39` distinct field elements occur at any argument position of any function the
compilation of the link retains, and `P` holds for every `P` whose claimed circuit statement
holds. -/
theorem consumerOf_fieldPlainBase_claimed {source : Aiur.Generic.Source Fp} {entry : String}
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
      CircuitSoundClaimedOf source entry argsOf P →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
        (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
          CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
        FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) ∧
        P calls p := by
  intro P hP
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, calls, hobs, hcarried, hbound, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.signed p) (L.rooted p) (L.outside p)
      hrowsLen hmemo (L.arguments p) L.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hbound, hpc⟩

/-- `consumerOf_fieldPlainBase_claimed` at the trivial statement: no hypothesis on the program
beyond the link. -/
theorem consumerOf_fieldPlainBase_claimed_obs {source : Aiur.Generic.Source Fp}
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
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
      FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨value, heap, calls, hobs, hrom, hbound, -⟩ := consumerOf_fieldPlainBase_claimed L h
    hmsg hrows hheights htwo hlk hclaims _ (circuitSoundClaimedOf_true source entry argsOf)
  exact ⟨value, heap, calls, hobs, hrom, hbound⟩

/-! ## Retained functions -/

theorem retainedOkB_spec {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {names : List String}
    {cert : CompiledCertOf source entry id} (h : retainedOkB names cert = true) :
    ∀ f ∈ names, cert.compiled.Retained f := by
  intro f hf
  simp only [retainedOkB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hinl, hfind⟩ := h f hf
  refine ⟨?_, hfind⟩
  intro hmem
  rw [List.contains_eq_any_beq] at hinl
  simp only [List.any_eq_false, beq_iff_eq] at hinl
  exact hinl _ hmem rfl

/-- **The field-argument bound at the functions of `names`**, when `retainedOkB names` passes on
the certificate. -/
theorem fieldArgsBounded_of_retainedOkB {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {names : List String}
    {cert : CompiledCertOf source entry id} (h : retainedOkB names cert = true)
    {calls : List (Aiur.Generic.SourceSemantics.Call Fp)} {N : ℕ}
    (hb : FieldArgsBoundedOn cert.compiled.Retained calls N) :
    ∀ name ∈ names, ∀ j, (fieldArgsAt name j calls).dedup.length ≤ N :=
  fun name hn j => hb name (retainedOkB_spec h name hn) j

end Ix.Cert.ProgramBridge
