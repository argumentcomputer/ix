import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.RootFacts
import Ix.Cert.ProgramBridge.Consumer

set_option autoImplicit false

/-! # The links of the aggregation program and of the recursive verifier

Both legacy v6 entries, `MultiStark::ix_aggr(allowed_digest: [Field; 8], out_claim_digest: [Field; 8]) -> ()`
and `MultiStark::verify_multi_stark_proof(system_digest: [Field; 8], claims_digest: [Field; 8]) ->
()`, take two digests and return unit, so their public input is `TuplePub [8, 8]`, made of two
digests by `digestPair`. Their claim (`claimFpOf idx (tupleWords (digestPair a b))`) is 18
words: the channel `1`, the entry index, the eight words of `a` and the eight words of `b`
(`claimFpOf_digestPair`), the 18-word claim the aggregator reads from a recursive child
(`Aggregation.lean`, `aggr_child_check_env_digest`: word 0 is `1`, word 1 the aggregation entry
index, words `2 … 9` the allowed digest, words `10 … 17` the child's output claim digest).

* `aggrLink_formalKey_of_checks`, `recursionLink_formalKey_of_checks`: the Lean-computed key of
  each program (`aggrKeyBuild`, `recursionKeyBuild`) is linked to the program at its entry, with
  the entry index pinned (`aggrEntryIndex`, `recursionEntryIndex`), when the runnable checks
  pass.
* `aggr_consumer`, `recursion_consumer`: through such a link, an accepted base-field batch
  statement for the claim on two digests gives an observed derivation of the entry on them.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.IxVMBridge (Digest8 Digest16 batchClaimsFp callableIndexFast)
open Aiur
open Aiur.Generic.SourceSemantics (Call ObsFn CallsInROM)

/-! ## Full-width v7 aggregation public inputs -/

/-- The two full-width arguments of `MultiStark::ix_aggr_v7`. -/
def aggrDigestPairV7 (allowed out : Digest16) : TuplePub [16, 16] :=
  ⟨[List.ofFn allowed, List.ofFn out], by simp⟩

/-- The live host statement has exactly the two arguments of the v7 entry, in order.
This is a statement-encoding theorem independent of the v6 verification links below. -/
theorem aggrDigestPairV7_pubInput (idx : ℕ) (allowed out : ByteArray) :
    let a := IxVM.Refinement.packDigest (Address.b2m16 allowed)
    let b := IxVM.Refinement.packDigest (Address.b2m16 out)
    let p := aggrDigestPairV7 a b
    tupleArgs p = [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] ∧
      (claimFpOf idx (tupleWords p)).length = 34 ∧
      ClaimsForOf idx (tupleWords p) (MultiStark.serializeClaims
        #[Aiur.buildClaim idx (Aggr.pubInput allowed out) #[]]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tupleArgs, aggrDigestPairV7, IxVM.Refinement.digestValue]
  · simp [claimFpOf, tupleWords, aggrDigestPairV7]
  · simpa only [ClaimsForOf, claimFpOf, tupleWords, aggrDigestPairV7,
      List.flatMap_cons, List.flatMap_nil, id_eq, List.append_nil, Ix.Cert.IxVMBridge.aggrClaimFp]
      using Ix.Cert.IxVMBridge.aggrClaimsFor_pubInput idx allowed out

/-! ## Legacy pairs of 32-byte digests -/

/-- Two digests as the public input of an entry with two `[Field; 8]` parameters. -/
def digestPair (a b : Digest8) : TuplePub [8, 8] :=
  ⟨[List.ofFn a, List.ofFn b], by simp⟩

theorem tupleArgs_digestPair (a b : Digest8) :
    tupleArgs (digestPair a b) =
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] := by
  simp [tupleArgs, digestPair, IxVM.Refinement.digestValue]

theorem tupleWords_digestPair (a b : Digest8) :
    tupleWords (digestPair a b) = List.ofFn a ++ List.ofFn b := by
  simp [tupleWords, digestPair]

/-- **The claim on two digests** is 18 words: the channel `1`, the entry index, the words of
`a`, the words of `b`. -/
theorem claimFpOf_digestPair (idx : ℕ) (a b : Digest8) :
    claimFpOf idx (tupleWords (digestPair a b)) =
      (1 : Fp) :: (idx : Fp) :: (List.ofFn a ++ List.ofFn b) := by
  rw [tupleWords_digestPair]; rfl

theorem claimFpOf_digestPair_layout (idx : ℕ) (a b : Digest8) :
    (claimFpOf idx (tupleWords (digestPair a b))).length = 18 ∧
      (claimFpOf idx (tupleWords (digestPair a b))).take 2 = [1, (idx : Fp)] ∧
      ((claimFpOf idx (tupleWords (digestPair a b))).drop 2).take 8 = List.ofFn a ∧
      (claimFpOf idx (tupleWords (digestPair a b))).drop 10 = List.ofFn b := by
  rw [claimFpOf_digestPair]
  refine ⟨by simp, rfl, ?_, ?_⟩
  · simp
  · simp

/-! ## The links -/

/-- **The aggregation program's link, from runnable checks only.** -/
theorem aggrLink_formalKey_of_checks {id : String → Except String Nat}
    {cert : CompiledCertOf aggrSource aggrEntry id} {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    (hb : buildExportedOf aggrSource aggrEntry MultiStark.functionGroups = .ok ⟨id, cert⟩)
    (hex : aggrSource.exportExecution [aggrEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex aggrEntryIndex = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      aggrEntryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (ProgramLink aggrSource aggrEntry key sys T aggrEntryIndex
        (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))) :=
  programLink_formalKey_of_checks hb hex hk hsys hchk

/-- **The `aggregation-c` / fixed-IxVM-key aggregation program's exact unit-result link, from
runnable checks only (`buildExportedOf`).** Constructs the `ProgramLink` (= `DigestLink`) for any
prepared fixed-IxVM-key aggregation source `source` (e.g. `prepared.environment.source` of
`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) with unit result `.tuple []` and
exact certificate identity `(⟨L.id, L.cert⟩ = ⟨id, cert⟩)`. -/
theorem fixedAggrLink_unit_of_checks {source : Aiur.Generic.Source Fp}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf source aggrEntry id} {ex : Aiur.Execution.Export Fp}
    {entryIdx : ℕ} {key : Key} {sys : System Goldilocks Digest}
    (hb : buildExportedOf source aggrEntry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [aggrEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source aggrEntry key sys T entryIdx
        (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])),
        L.result = .tuple [] ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source aggrEntry i) = ⟨id, cert⟩ :=
  programLink_unit_exact_of_checks hb hex hk hsys hchk

/-- **The `aggregation-c` / fixed-IxVM-key aggregation program's exact unit-result link, from
runnable checks only (`buildFromExport`, covering `Modules.Prepared.exportExecutionFromInlined`).** -/
theorem fixedAggrLink_unit_fromExport_of_checks {source : Aiur.Generic.Source Fp}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {id : String → Except String Nat} {cert : CompiledCertOf source aggrEntry id}
    {entryIdx : ℕ} {key : Key} {sys : System Goldilocks Digest}
    (hb : buildFromExport source aggrEntry groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source aggrEntry key sys T entryIdx
        (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])),
        L.result = .tuple [] ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source aggrEntry i) = ⟨id, cert⟩ :=
  programLink_unit_exact_fromExport_of_checks hb hk hsys hchk

/-- **The recursive verifier's link, from runnable checks only.** -/
theorem recursionLink_formalKey_of_checks {id : String → Except String Nat}
    {cert : CompiledCertOf recursionSource recursionEntry id} {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    (hb : buildExportedOf recursionSource recursionEntry MultiStark.functionGroups =
      .ok ⟨id, cert⟩)
    (hex : recursionSource.exportExecution [recursionEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex recursionEntryIndex = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      recursionEntryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (ProgramLink recursionSource recursionEntry key sys T recursionEntryIndex
        (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))) :=
  programLink_formalKey_of_checks hb hex hk hsys hchk

/-! ## The consumer statements on two digests -/

/-- **An accepted batch statement for the claim of `entry` on two digests gives an observed
derivation of `entry` on them**, for every link of an entry with two `[Field; 8]` parameters and
unit result, and every `P` whose circuit statement holds. -/
theorem pair_consumer {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : ProgramLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {a b : Digest8}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [(1 : Fp) :: (idx : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (P : List (Call Fp) → TuplePub [8, 8] → Prop)
    (hP : CircuitSoundOf source entry (tupleArgs (widths := [8, 8])) P) :
    ∃ (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
      ObsFn source.world entry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] []
        value heap calls ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
      P calls (digestPair a b) := by
  rw [← claimFpOf_digestPair] at hclaims
  have := consumerOf_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims P hP
  rwa [tupleArgs_digestPair] at this

end Ix.Cert.ProgramBridge
