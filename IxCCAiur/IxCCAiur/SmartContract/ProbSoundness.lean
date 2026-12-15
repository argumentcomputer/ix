import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.FrontendIxe
import IxCCAiur.SmartContract.KeyBridge
import IxCCAiur.GroundCompose
import IxCCAiur.TypedClaim
import Ix.Cert.MultiStark.PinnedSoundness
import Ix.Cert.IxVMBridge.Imported
import Ix.Cert.ProgramBridge.Cert

set_option autoImplicit false

/-! # End-to-End Deterministic & ~124-Bit Probabilistic Smart-Contract Soundness

Composes `IxCCAiur.SmartContract.FrontendIxe` (`GroundedFrontResult`),
`IxCCAiur.SmartContract.KeyBridge` (`ContractProgramLink`, `formalKeyOfCertOfAny`,
`contractKeySafetyOk`, `rootFactsScalarNat_of_checks`, `rootFactsScalarEnum_of_checks`,
`accepted_of_fieldPlainBase`, `factsOf_accepted_fixed`, `factsOf_accepted_noFixed`),
`IxCCAiur.GroundCompose` (`grounded_typed_accepted_nat_*`, `grounded_typed_accepted_enum_*`),
and CertiFRI's tight Byte-ROM soundness (`Ix.Cert.MultiStark.Pinned`) with **zero** direct or
transitive `IxVM_A` imports (strictly 0/0 TCB-clean under `Scripts/CheckTcbDisjointness.lean`
Fence 2c):

1. **Deterministic Trace-to-Kernel Soundness (Fixed & Table-Free Unified via
   `ContractProgramLink`)**:
   - `contract_nat_trace_sound_sameDenotation`, `contract_nat_trace_sound_model`,
     `contract_nat_trace_sound_VSet`, `contract_nat_trace_sound_defEq_eq`,
     `contract_nat_trace_sound_defEq_eq_VSet`
   - `contract_enum_trace_sound_sameDenotation`, `contract_enum_trace_sound_model`,
     `contract_enum_trace_sound_VSet`
2. **Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness — Fixed-Table Keys
   (`noFixedOk key = false`)**:
   - `contract_nat_vk_soundness_prob_fixed_model`, `contract_nat_vk_soundness_prob_fixed_VSet`
   - `contract_enum_vk_soundness_prob_fixed_model`, `contract_enum_vk_soundness_prob_fixed_VSet`
3. **Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness — Table-Free Keys
   (`noFixedOk key = true`)**:
   - `contract_nat_vk_soundness_prob_noFixed_model`, `contract_nat_vk_soundness_prob_noFixed_VSet`
   - `contract_enum_vk_soundness_prob_noFixed_model`, `contract_enum_vk_soundness_prob_noFixed_VSet`

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace IxCC.AiurBackend.SmartContract.ProbSoundness

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned Encoding
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge (CompiledCertOf certBytecodeOf buildExportedOf)
open Ix.Cert.IxVMBridge (batchClaimsFp)
open IxCC.AiurBackend.SmartContract
open IxCC.AiurBackend.SmartContract.KeyBridge
open Aiur Aiur.Generic Aiur.Execution

universe u w

/-! ## Shared Predicates & Helpers -/

/-- Denotation equality in an arbitrary set theory `(V : Type w) [Ix.Kernel.SetTheory V]`
witnessed by a concrete `Ix.Kernel.Cached.StrongModel V env`. At `Ix.Kernel.VSet.{u}` under
`Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`, this is definitionally
`GroundCompose.StrongModelDenotesEqVSet hΩ env e₁ e₂`. -/
def StrongModelDenotesEq (V : Type w) [Ix.Kernel.SetTheory V]
    (env : IxCC.Grounding.KEnv) (e₁ e₂ : IxCC.Grounding.KExpr) : Prop :=
  ∃ sm : Ix.Kernel.Cached.StrongModel V env,
    ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
      ∃ X, Ix.Kernel.Denotes sm.model.cval env φ ρ e₁ X ∧
        Ix.Kernel.Denotes sm.model.cval env φ ρ e₂ X

/-- Mapping from each dedicated-enum constructor tag `t : Fin ctorNames.length` to its source
constructor `ctorCidOf t`, witnessing that `ctorNames[t.1]` is `Lower.ctorNameOf idx entry.key`
for some row `P.ctors[idx]? = some entry` with `entry.key = .src (ctorCidOf t)`. -/
def EnumCtorMapping (P : IxCC.Fir.Program) (ctorNames : List String)
    (ctorCidOf : Fin ctorNames.length → IxCC.Src.CId) : Prop :=
  ∀ t : Fin ctorNames.length,
    ∃ (idx : Nat) (entry : IxCC.Lam.CtorInfo),
      P.ctors[idx]? = some entry ∧
      entry.key = .src (ctorCidOf t) ∧
      ctorNames[t.1] = Lower.ctorNameOf idx entry.key

/-- Runnable check that `ctorNames` and `ctorCids` have equal length and each `(nm, cid)` pair
matches a row `(idx, entry)` of `P.ctors` with `entry.key = .src cid` and
`nm = Lower.ctorNameOf idx entry.key`. -/
def enumCtorTableOkB (P : IxCC.Fir.Program) (ctorNames : List String)
    (ctorCids : List IxCC.Src.CId) : Bool :=
  ctorCids.length == ctorNames.length &&
    (ctorNames.zip ctorCids).all fun (nm, cid) =>
      match Lower.ctorEntry? P (.src cid) with
      | some (idx, entry) => decide (nm = Lower.ctorNameOf idx entry.key)
      | none => false

/-- Soundness of `enumCtorTableOkB`: yields length agreement and `EnumCtorMapping`. -/
theorem enumCtorMapping_of_tableOkB {P : IxCC.Fir.Program} {ctorNames : List String}
    {ctorCids : List IxCC.Src.CId}
    (h : enumCtorTableOkB P ctorNames ctorCids = true) :
    ∃ hLen : ctorCids.length = ctorNames.length,
      EnumCtorMapping P ctorNames (fun t => ctorCids[t.1]'(Nat.lt_of_lt_of_eq t.2 hLen.symm)) := by
  simp only [enumCtorTableOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hLen, hall⟩ := h
  refine ⟨hLen, fun t => ?_⟩
  have ht : t.1 < ctorCids.length := Nat.lt_of_lt_of_eq t.2 hLen.symm
  have hmem : (ctorNames[t.1], ctorCids[t.1]'ht) ∈ ctorNames.zip ctorCids := by
    have hidx : t.1 < (ctorNames.zip ctorCids).length := by
      simp [List.length_zip, hLen, t.2]
    have hget : (ctorNames.zip ctorCids)[t.1]'hidx = (ctorNames[t.1], ctorCids[t.1]'ht) := by
      simp [List.getElem_zip]
    rw [← hget]
    exact List.getElem_mem hidx
  have hrow := hall _ hmem
  cases hce : Lower.ctorEntry? P (.src (ctorCids[t.1]'ht)) with
  | none => rw [hce] at hrow; cases hrow
  | some p =>
    obtain ⟨idx, entry⟩ := p
    rw [hce] at hrow
    obtain ⟨hget, hkey⟩ := Lower.ctorEntry?_sound hce
    exact ⟨idx, entry, hget, hkey, of_decide_eq_true hrow⟩

/-- `Pinned.batchPolicyOk` is invariant under `keyWith key d` (which updates only
`preprocessedCommit` and `vkDigest`). -/
theorem batchPolicyOk_keyWith (key : Key) (d : Digest) (messagesBytes proofBytes : ByteArray) :
    Pinned.batchPolicyOk (keyWith key d) messagesBytes proofBytes =
      Pinned.batchPolicyOk key messagesBytes proofBytes := by
  unfold Pinned.batchPolicyOk
  cases Wire.decodeMessages messagesBytes <;> cases Wire.decodeBatchPinned proofBytes <;> rfl

/-- Acceptance by `verifyBatchBytes` on `encodeKey (keyWith key d)` yields both
`Pinned.batchPolicyOk key` and acceptance by `(Pinned.aiurProfile key).verifyBytesPinnedOf`. -/
theorem verifyBatchBytes_policy_pinnedOf_keyWith {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hkey : Pinned.keyOk key = true) (hbase : Pinned.keyedBaseOk key = true)
    (hfix : Pinned.noFixedOk key = false) (hsys : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat)
    (h : Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes
      maxLogDeg? = true) :
    Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true := by
  obtain ⟨hpin, _, _, _, hbs, _⟩ := Pinned.keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey
    exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfix, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, -, -⟩ := hbase
  have hdecK : decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT) d
  obtain ⟨hpol, hv⟩ := Pinned.verifyBatchBytes_policy_pinnedOf hdecK
    (by simpa [keyWith] using hpin) h
  rw [batchPolicyOk_keyWith] at hpol
  rw [Pinned.aiurProfile_keyWith hbs d] at hv
  exact ⟨hpol, hv⟩

/-- For a key produced by `formalKeyOfCertOfAny` with fixed tables (`noFixedOk key = false`),
the compiled key itself equals `keyWith key (FixedKeygen.fixedRoot sys T)`. -/
theorem keyWith_fixedRoot_eq_self {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hfix : Pinned.noFixedOk key = false) :
    let bc := certBytecodeOf cert ex
    let T := FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables
    keyWith key (FixedKeygen.fixedRoot sys T) = key := by
  intro bc T
  obtain ⟨-, -, -, -, -, _, -, -, -, hmode⟩ := formalKeyOfCertOfAny_ok hk hsys
  rcases hmode with ⟨-, hroot, -⟩ | ⟨hnf, -, -⟩
  · exact VerifyBytesPinnedImported.keyWith_eq_self hroot
  · rw [hnf] at hfix
    cases hfix

/-! ## 1. Deterministic Trace-to-Kernel Soundness (Fixed & NoFixed Unified) -/

section DeterministicNat

/-- **Deterministic trace-to-kernel soundness (`Nat^k → Nat`, `SameDenotation`)**:
for any `ContractProgramLink` (fixed-table or table-free), an accepted base-field batch statement
at public statement `(as, y)` implies `GroundedFrontWitness`, target key agreement, and
`IxCC.Correct.SameDenotation` between the kernel application of `gf.rootCid` on `as` and
`litE y.val`. -/
theorem contract_nat_trace_sound_sameDenotation {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fp)
      (fun p => p.1.1.map Value.field)
      (fun p => ⟨.field, [p.2]⟩)
      (fun p => .field p.2)
      (fun p => p.1.1 ++ [p.2]))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{w} gf.front.input.env opts.kernelLimits
        gf.front.cfg gf.front.input gf.front.cert gf.front.levels ∧
      IxCC.Correct.keyOf gf.front.input.kernel.acc gf.targetAddr =
        some (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) ∧
      IxCC.Correct.SameDenotation.{w} gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  have hacc : Claim.Accepted prepared 0 (p.1.1.map Value.field) (.field p.2) :=
    accepted_of_fieldPlainBase prepared hsel hentries hname L h hmsg hrows hheights htwo hlk
      hclaims
  exact GroundCompose.grounded_typed_accepted_nat_of_groundShapeCheckFir.{w}
    gf.hAccept gf.hReading gf.hCanonRel gf.hRunFir hnc hlow prepared hw hexp hret hfn
    gf.hGroundShape hnat gf.hRootHead (p.1.2.trans harity) hacc

/-- **Deterministic trace-to-kernel soundness (`Nat^k → Nat`, arbitrary set-theoretic model
`V`)**: constructs a concrete `Ix.Kernel.Cached.StrongModel V gf.front.input.kernel.acc.env` and
proves denotation agreement between the kernel root application on `p.1.1` and `litE p.2.val`. -/
theorem contract_nat_trace_sound_model (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fp)
      (fun p => p.1.1.map Value.field)
      (fun p => ⟨.field, [p.2]⟩)
      (fun p => .field p.2)
      (fun p => p.1.1 ++ [p.2]))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{w} gf.front.input.env opts.kernelLimits
        gf.front.cfg gf.front.input gf.front.cert gf.front.levels ∧
      StrongModelDenotesEq V gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  obtain ⟨hwit, -, hsame⟩ :=
    contract_nat_trace_sound_sameDenotation.{w} gf hnat hnc hlow prepared hw hexp hret hfn
      hsel hentries hname harity L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨sm⟩ := GroundCompose.acceptedEnv_strongModel V gf.front.input.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Deterministic trace-to-kernel soundness (`Nat^k → Nat`, concrete `Ix.Kernel.VSet.{u}`)**:
zero abstract `SetTheory` typeclass parameter under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem contract_nat_trace_sound_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fp)
      (fun p => p.1.1.map Value.field)
      (fun p => ⟨.field, [p.2]⟩)
      (fun p => .field p.2)
      (fun p => p.1.1 ++ [p.2]))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{u + 1} gf.front.input.env opts.kernelLimits
        gf.front.cfg gf.front.input gf.front.cert gf.front.levels ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_nat_trace_sound_model Ix.Kernel.VSet.{u} gf hnat hnc hlow prepared hw hexp hret
    hfn hsel hentries hname harity L h hmsg hrows hheights htwo hlk hclaims

/-- **Exact numerical equality against kernel `DefEq` (`Nat^k → Nat`)**:
if the kernel's `DefEq` reduces the root application on `p.1.1` to `litE n`, then literally
`p.2.val = n`. -/
theorem contract_nat_trace_sound_defEq_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    (hrec : IxCC.Grounding.natRecBG gf.front.input.kernel.acc.env = true)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fp)
      (fun p => p.1.1.map Value.field)
      (fun p => ⟨.field, [p.2]⟩)
      (fun p => .field p.2)
      (fun p => p.1.1 ++ [p.2]))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf entryIdx (p.1.1 ++ [p.2])])
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer gf.front.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer gf.front.input.kernel.acc.env .full 0
      (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq gf.front.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n)) :
    p.2.val = n := by
  have hacc : Claim.Accepted prepared 0 (p.1.1.map Value.field) (.field p.2) :=
    accepted_of_fieldPlainBase prepared hsel hentries hname L h hmsg hrows hheights htwo hlk
      hclaims
  obtain ⟨hg, hshape⟩ := GroundCompose.groundShapeCheckFir_nat_spec gf.hGroundShape hnat
  have hlen : p.1.1.length = gf.correctAbi.arity := p.1.2.trans harity
  rw [← hlen] at hshape
  exact GroundCompose.grounded_typed_accepted_nat_defEq_eq V gf.hRunFir hnc hlow prepared hw
    hexp hret hfn hg gf.hRootHead hrec hlen hacc hshape hi₁ hi₂ hde

/-- Concrete `VSet.OmegaUniverses.{u}` specialization of `contract_nat_trace_sound_defEq_eq`. -/
theorem contract_nat_trace_sound_defEq_eq_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    (hrec : IxCC.Grounding.natRecBG gf.front.input.kernel.acc.env = true)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fp)
      (fun p => p.1.1.map Value.field)
      (fun p => ⟨.field, [p.2]⟩)
      (fun p => .field p.2)
      (fun p => p.1.1 ++ [p.2]))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf entryIdx (p.1.1 ++ [p.2])])
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer gf.front.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer gf.front.input.kernel.acc.env .full 0
      (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq gf.front.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n)) :
    p.2.val = n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_nat_trace_sound_defEq_eq Ix.Kernel.VSet.{u} gf hnat hrec hnc hlow prepared hw
    hexp hret hfn hsel hentries hname harity L h hmsg hrows hheights htwo hlk hclaims
    hi₁ hi₂ hde

end DeterministicNat

section DeterministicEnum

/-- **Deterministic trace-to-kernel soundness (`Nat^k → Enum`, `SameDenotation`)**:
for any `ContractProgramLink` (fixed-table or table-free) returning a dedicated fieldless enum
`TypedRep.enumQName ind`, an accepted base-field batch statement at `(as, tag)` implies
`GroundedFrontWitness`, root and constructor key agreement, and `IxCC.Correct.SameDenotation`
between the kernel application of `gf.rootCid` on `as` and `.const (keyMap rd (ctorCidOf tag)) []`. -/
theorem contract_enum_trace_sound_sameDenotation {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fin ctorNames.length)
      (fun p => p.1.1.map Value.field)
      (fun p => enumOutputWire ind ctorNames p.2)
      (fun p => .construct (TypedRep.enumQName ind) ctorNames[p.2.1] [])
      (fun p => p.1.1 ++ enumTagWords ctorNames.length p.2.1))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf entryIdx (p.1.1 ++ enumTagWords ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{w} gf.front.input.env opts.kernelLimits
        gf.front.cfg gf.front.input gf.front.cert gf.front.levels ∧
      IxCC.Correct.keyOf gf.front.input.kernel.acc gf.targetAddr =
        some (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) ∧
      IxCC.Correct.keyOf gf.front.input.kernel.acc (gf.front.levels.src.addr (ctorCidOf p.2)) =
        some (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf p.2)) ∧
      IxCC.Correct.SameDenotation.{w} gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf p.2)) []) := by
  have hacc : Claim.Accepted prepared 0 (p.1.1.map Value.field)
      (.construct (TypedRep.enumQName ind) ctorNames[p.2.1] []) :=
    accepted_of_fieldPlainBase prepared hsel hentries hname L h hmsg hrows hheights htwo hlk
      hclaims
  obtain ⟨idx, entry, hget, hkey, hnm⟩ := hctors p.2
  rw [hnm] at hacc
  exact GroundCompose.grounded_typed_accepted_enum_of_groundShapeCheckFir.{w}
    gf.hAccept gf.hReading gf.hCanonRel gf.hRunFir hnc hlow prepared hw hexp hret
    hget hkey gf.hGroundShape gf.hRootHead hresD (p.1.2.trans harity) hacc

/-- **Deterministic trace-to-kernel soundness (`Nat^k → Enum`, arbitrary set-theoretic model
`V`)**. -/
theorem contract_enum_trace_sound_model (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fin ctorNames.length)
      (fun p => p.1.1.map Value.field)
      (fun p => enumOutputWire ind ctorNames p.2)
      (fun p => .construct (TypedRep.enumQName ind) ctorNames[p.2.1] [])
      (fun p => p.1.1 ++ enumTagWords ctorNames.length p.2.1))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf entryIdx (p.1.1 ++ enumTagWords ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{w} gf.front.input.env opts.kernelLimits
        gf.front.cfg gf.front.input gf.front.cert gf.front.levels ∧
      StrongModelDenotesEq V gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf p.2)) []) := by
  obtain ⟨hwit, -, -, hsame⟩ :=
    contract_enum_trace_sound_sameDenotation.{w} gf hresD hnc hlow prepared hw hexp hret
      hctors hsel hentries hname harity L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨sm⟩ := GroundCompose.acceptedEnv_strongModel V gf.front.input.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Deterministic trace-to-kernel soundness (`Nat^k → Enum`, concrete `Ix.Kernel.VSet.{u}`)**:
zero abstract `SetTheory` typeclass parameter under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem contract_enum_trace_sound_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {entryIdx arity : Nat} (harity : arity = gf.correctAbi.arity)
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T entryIdx
      ({ as : List Fp // as.length = arity } × Fin ctorNames.length)
      (fun p => p.1.1.map Value.field)
      (fun p => enumOutputWire ind ctorNames p.2)
      (fun p => .construct (TypedRep.enumQName ind) ctorNames[p.2.1] [])
      (fun p => p.1.1 ++ enumTagWords ctorNames.length p.2.1))
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf entryIdx (p.1.1 ++ enumTagWords ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{u + 1} gf.front.input.env opts.kernelLimits
        gf.front.cfg gf.front.input gf.front.cert gf.front.levels ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf p.2)) []) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_enum_trace_sound_model Ix.Kernel.VSet.{u} gf hresD hnc hlow prepared hw hexp
    hret hctors hsel hentries hname harity L h hmsg hrows hheights htwo hlk hclaims

end DeterministicEnum

/-! ## 2. Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness — Fixed-Table Keys -/

section ProbabilisticFixed

/-- **Probabilistic ~124-bit Byte-ROM soundness for fixed-table smart-contract keys
(`Nat^k → Nat`, arbitrary set-theoretic model `V`)**:
composes `Pinned.soundness_verifyBatchBytes_imported_field_base_tight`,
`KeyBridge.factsOf_accepted_fixed`, and `contract_nat_trace_sound_model`. -/
theorem contract_nat_vk_soundness_prob_fixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hfix : Pinned.noFixedOk key = false)
    (hrootChk : rootChecksScalarNatB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity = true)
    (s₀ : Digest) :
    let bc := certBytecodeOf cert ex
    let T := FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2]) (output out.1.2).1 ∧
              ¬ StrongModelDenotesEq V gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1.2).2.val))
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  intro bc T
  obtain ⟨hkey, hbase, hplain, hbl, hqn, hqpow⟩ := contractKeySafetyOk_spec hsafe
  obtain ⟨-, -, -, hwire, hdec, -, -, -, -, -⟩ := formalKeyOfCertOfAny_ok hk hsys
  obtain ⟨hmode, L, -⟩ :=
    contractProgramLink_of_formalKey hb hex hk hsys (rootFactsScalarNat_of_checks hrootChk)
  have hTeq : contractFixedTrace key sys bc = T := by
    simp [contractFixedTrace, hfix, T]
  rw [hTeq] at hmode L
  rcases hmode with ⟨-, hroot, hTok⟩ | ⟨hnf, -, -⟩
  · obtain ⟨hkd, -, -, -, verifyM, hcomp, hbound⟩ :=
      Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix
        hsys hTok hroot hbl hqn hqpow s₀
    have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
    have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
      simp [Pinned.familySystem, hfix, Pinned.templateKey_eq, hsysT]
    have hbase' := hbase
    simp only [Pinned.keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase'
    obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase'
    have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hwire)
        (by simpa [Pinned.templateKey_eq] using hckT)
    have hfixed : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
    refine ⟨fun d cbs pbs mld h =>
      verifyBatchBytes_policy_pinnedOf_keyWith hkey hbase hfix hsys hroot d cbs pbs mld h,
      hkd, verifyM, hcomp, fun A adv Q W hQ hW output pubOf => ?_⟩
    refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW output)
    obtain ⟨⟨G, hG, hacc⟩, hpol, hcl, hnot⟩ := hE
    refine ⟨⟨G, hG, hacc⟩, fun hStmt => ?_⟩
    obtain ⟨hmsg, hrows, hheights, htwo, hlk, hclaimsFn⟩ :=
      factsOf_accepted_fixed hsys hroot hdecK hfixed hacc hpol
    exact hnot (contract_nat_trace_sound_model V gf hnat hnc hlow prepared hw hexp hret hfn
      hsel hentries hname harity L hStmt hmsg hrows hheights htwo hlk (hclaimsFn _ _ hcl)).2
  · rw [hnf] at hfix
    cases hfix

/-- **Probabilistic ~124-bit Byte-ROM soundness for fixed-table smart-contract keys
(`Nat^k → Nat`, concrete `Ix.Kernel.VSet.{u}`)**: zero abstract `SetTheory` parameter under
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem contract_nat_vk_soundness_prob_fixed_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hfix : Pinned.noFixedOk key = false)
    (hrootChk : rootChecksScalarNatB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity = true)
    (s₀ : Digest) :
    let bc := certBytecodeOf cert ex
    let T := FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2]) (output out.1.2).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1.2).2.val))
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_nat_vk_soundness_prob_fixed_model Ix.Kernel.VSet.{u} gf hnat hnc hlow prepared
    hw hexp hret hfn hsel hentries hname harity hb hex hk hsys hsafe hfix hrootChk s₀

/-- **Probabilistic ~124-bit Byte-ROM soundness for fixed-table smart-contract keys
(`Nat^k → Enum`, arbitrary set-theoretic model `V`)**. -/
theorem contract_enum_vk_soundness_prob_fixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hfix : Pinned.noFixedOk key = false)
    (hrootChk : rootChecksScalarEnumB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity ind ctorNames = true)
    (s₀ : Digest) :
    let bc := certBytecodeOf cert ex
    let T := FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor entryIdx
                ((pubOf out.1.2).1.1 ++ enumTagWords ctorNames.length (pubOf out.1.2).2.1)
                (output out.1.2).1 ∧
              ¬ StrongModelDenotesEq V gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf (pubOf out.1.2).2))
                    []))
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  intro bc T
  obtain ⟨hkey, hbase, hplain, hbl, hqn, hqpow⟩ := contractKeySafetyOk_spec hsafe
  obtain ⟨-, -, -, hwire, hdec, -, -, -, -, -⟩ := formalKeyOfCertOfAny_ok hk hsys
  obtain ⟨hmode, L, -⟩ :=
    contractProgramLink_of_formalKey hb hex hk hsys (rootFactsScalarEnum_of_checks hrootChk)
  have hTeq : contractFixedTrace key sys bc = T := by
    simp [contractFixedTrace, hfix, T]
  rw [hTeq] at hmode L
  rcases hmode with ⟨-, hroot, hTok⟩ | ⟨hnf, -, -⟩
  · obtain ⟨hkd, -, -, -, verifyM, hcomp, hbound⟩ :=
      Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix
        hsys hTok hroot hbl hqn hqpow s₀
    have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
    have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
      simp [Pinned.familySystem, hfix, Pinned.templateKey_eq, hsysT]
    have hbase' := hbase
    simp only [Pinned.keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase'
    obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase'
    have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hwire)
        (by simpa [Pinned.templateKey_eq] using hckT)
    have hfixed : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
    refine ⟨fun d cbs pbs mld h =>
      verifyBatchBytes_policy_pinnedOf_keyWith hkey hbase hfix hsys hroot d cbs pbs mld h,
      hkd, verifyM, hcomp, fun A adv Q W hQ hW output pubOf => ?_⟩
    refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW output)
    obtain ⟨⟨G, hG, hacc⟩, hpol, hcl, hnot⟩ := hE
    refine ⟨⟨G, hG, hacc⟩, fun hStmt => ?_⟩
    obtain ⟨hmsg, hrows, hheights, htwo, hlk, hclaimsFn⟩ :=
      factsOf_accepted_fixed hsys hroot hdecK hfixed hacc hpol
    exact hnot (contract_enum_trace_sound_model V gf hresD hnc hlow prepared hw hexp hret
      hctors hsel hentries hname harity L hStmt hmsg hrows hheights htwo hlk
      (hclaimsFn _ _ hcl)).2
  · rw [hnf] at hfix
    cases hfix

/-- **Probabilistic ~124-bit Byte-ROM soundness for fixed-table smart-contract keys
(`Nat^k → Enum`, concrete `Ix.Kernel.VSet.{u}`)**: zero abstract `SetTheory` parameter under
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem contract_enum_vk_soundness_prob_fixed_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hfix : Pinned.noFixedOk key = false)
    (hrootChk : rootChecksScalarEnumB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity ind ctorNames = true)
    (s₀ : Digest) :
    let bc := certBytecodeOf cert ex
    let T := FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor entryIdx
                ((pubOf out.1.2).1.1 ++ enumTagWords ctorNames.length (pubOf out.1.2).2.1)
                (output out.1.2).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf (pubOf out.1.2).2))
                    []))
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_enum_vk_soundness_prob_fixed_model Ix.Kernel.VSet.{u} gf hresD hnc hlow prepared
    hw hexp hret hctors hsel hentries hname harity hb hex hk hsys hsafe hfix hrootChk s₀

end ProbabilisticFixed

/-! ## 3. Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness — Table-Free Keys -/

section ProbabilisticNoFixed

/-- **Probabilistic ~124-bit Byte-ROM soundness for table-free smart-contract keys
(`Nat^k → Nat`, arbitrary set-theoretic model `V`)**:
composes `Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight`,
`KeyBridge.factsOf_accepted_noFixed`, and `contract_nat_trace_sound_model` directly against
`encodeKey key` with tight bound `tightBound P.bounds.shards 0 N SQ Q W`. -/
theorem contract_nat_vk_soundness_prob_noFixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hnf : Pinned.noFixedOk key = true)
    (hrootChk : rootChecksScalarNatB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity = true)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey key) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey key)
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor entryIdx ((pubOf out.1).1.1 ++ [(pubOf out.1).2]) (output out.1).1 ∧
              ¬ StrongModelDenotesEq V gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1).2.val))
            (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  obtain ⟨hkey, hbase, hplain, hbl, hqn, hqpow⟩ := contractKeySafetyOk_spec hsafe
  obtain ⟨hpin, -, -, -, -, -, -, -, -⟩ := Pinned.keyOk_checks hkey
  obtain ⟨-, -, -, -, hdec, -, -, -, -, -⟩ := formalKeyOfCertOfAny_ok hk hsys
  obtain ⟨hmode, L, -⟩ :=
    contractProgramLink_of_formalKey hb hex hk hsys (rootFactsScalarNat_of_checks hrootChk)
  have hTeq : contractFixedTrace key sys (certBytecodeOf cert ex) =
      VerifyBytesPinnedNoFixed.emptyTrace sys := by
    simp [contractFixedTrace, hnf]
  rw [hTeq] at L
  obtain ⟨-, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight hdec hkey hbase hplain hnf hsys
      hbl hqn hqpow s₀
  have hfam : Pinned.familySystem key = some sys := by
    simp [Pinned.familySystem, hnf, hsys]
  have hbase' := hbase
  simp only [Pinned.keyedBaseOk, hnf, Bool.true_or, hfam, Bool.true_and, Bool.and_eq_true] at hbase'
  obtain ⟨⟨hadm, -⟩, -⟩ := hbase'
  have hfixed : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨fun cbs pbs mld h => Pinned.verifyBatchBytes_policy_pinnedOf hdec hpin h,
    verifyM, hcomp, fun A adv Q W hQ hW output pubOf => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW output)
  obtain ⟨⟨G, hG, hacc⟩, hpol, hcl, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hStmt => ?_⟩
  obtain ⟨hmsg, hrows, hheights, htwo, hlk, hclaimsFn⟩ :=
    factsOf_accepted_noFixed hsys hdec hfixed hacc hpol
  exact hnot (contract_nat_trace_sound_model V gf hnat hnc hlow prepared hw hexp hret hfn
    hsel hentries hname harity L hStmt hmsg hrows hheights htwo hlk (hclaimsFn _ _ hcl)).2

/-- **Probabilistic ~124-bit Byte-ROM soundness for table-free smart-contract keys
(`Nat^k → Nat`, concrete `Ix.Kernel.VSet.{u}`)**: zero abstract `SetTheory` parameter under
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem contract_nat_vk_soundness_prob_noFixed_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (hnat : gf.correctAbi.result = .nat)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hnf : Pinned.noFixedOk key = true)
    (hrootChk : rootChecksScalarNatB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity = true)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey key) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey key)
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor entryIdx ((pubOf out.1).1.1 ++ [(pubOf out.1).2]) (output out.1).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1).2.val))
            (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_nat_vk_soundness_prob_noFixed_model Ix.Kernel.VSet.{u} gf hnat hnc hlow prepared
    hw hexp hret hfn hsel hentries hname harity hb hex hk hsys hsafe hnf hrootChk s₀

/-- **Probabilistic ~124-bit Byte-ROM soundness for table-free smart-contract keys
(`Nat^k → Enum`, arbitrary set-theoretic model `V`)**. -/
theorem contract_enum_vk_soundness_prob_noFixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hnf : Pinned.noFixedOk key = true)
    (hrootChk : rootChecksScalarEnumB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity ind ctorNames = true)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey key) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey key)
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor entryIdx
                ((pubOf out.1).1.1 ++ enumTagWords ctorNames.length (pubOf out.1).2.1)
                (output out.1).1 ∧
              ¬ StrongModelDenotesEq V gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf (pubOf out.1).2))
                    []))
            (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  obtain ⟨hkey, hbase, hplain, hbl, hqn, hqpow⟩ := contractKeySafetyOk_spec hsafe
  obtain ⟨hpin, -, -, -, -, -, -, -, -⟩ := Pinned.keyOk_checks hkey
  obtain ⟨-, -, -, -, hdec, -, -, -, -, -⟩ := formalKeyOfCertOfAny_ok hk hsys
  obtain ⟨hmode, L, -⟩ :=
    contractProgramLink_of_formalKey hb hex hk hsys (rootFactsScalarEnum_of_checks hrootChk)
  have hTeq : contractFixedTrace key sys (certBytecodeOf cert ex) =
      VerifyBytesPinnedNoFixed.emptyTrace sys := by
    simp [contractFixedTrace, hnf]
  rw [hTeq] at L
  obtain ⟨-, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight hdec hkey hbase hplain hnf hsys
      hbl hqn hqpow s₀
  have hfam : Pinned.familySystem key = some sys := by
    simp [Pinned.familySystem, hnf, hsys]
  have hbase' := hbase
  simp only [Pinned.keyedBaseOk, hnf, Bool.true_or, hfam, Bool.true_and, Bool.and_eq_true] at hbase'
  obtain ⟨⟨hadm, -⟩, -⟩ := hbase'
  have hfixed : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨fun cbs pbs mld h => Pinned.verifyBatchBytes_policy_pinnedOf hdec hpin h,
    verifyM, hcomp, fun A adv Q W hQ hW output pubOf => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW output)
  obtain ⟨⟨G, hG, hacc⟩, hpol, hcl, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hStmt => ?_⟩
  obtain ⟨hmsg, hrows, hheights, htwo, hlk, hclaimsFn⟩ :=
    factsOf_accepted_noFixed hsys hdec hfixed hacc hpol
  exact hnot (contract_enum_trace_sound_model V gf hresD hnc hlow prepared hw hexp hret
    hctors hsel hentries hname harity L hStmt hmsg hrows hheights htwo hlk
    (hclaimsFn _ _ hcl)).2

/-- **Probabilistic ~124-bit Byte-ROM soundness for table-free smart-contract keys
(`Nat^k → Enum`, concrete `Ix.Kernel.VSet.{u}`)**: zero abstract `SetTheory` parameter under
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem contract_enum_vk_soundness_prob_noFixed_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    {D : IxCC.Src.CId}
    (hresD : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum D))
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram}
    (hnc : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram gf.front.levels.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source lp = true)
    {g : IxCC.Fir.FunId} (hexp : gf.front.levels.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {ctorNames : List String} {ctorCidOf : Fin ctorNames.length → IxCC.Src.CId}
    (hctors : EnumCtorMapping gf.front.levels.fir ctorNames ctorCidOf)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName 0))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source sel.resolved.name id}
    {ex : Execution.Export Fp} {entryIdx arity : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (harity : arity = gf.correctAbi.arity)
    (hb : buildExportedOf prepared.environment.source sel.resolved.name groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [sel.resolved.name] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hsafe : contractKeySafetyOk key = true)
    (hnf : Pinned.noFixedOk key = true)
    (hrootChk : rootChecksScalarEnumB cert (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx arity ind ctorNames = true)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey key) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey key)
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor entryIdx
                ((pubOf out.1).1.1 ++ enumTagWords ctorNames.length (pubOf out.1).2.1)
                (output out.1).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap gf.front.input.kernel.rd gf.rootCid) [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap gf.front.input.kernel.rd (ctorCidOf (pubOf out.1).2))
                    []))
            (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact contract_enum_vk_soundness_prob_noFixed_model Ix.Kernel.VSet.{u} gf hresD hnc hlow prepared
    hw hexp hret hctors hsel hentries hname harity hb hex hk hsys hsafe hnf hrootChk s₀

end ProbabilisticNoFixed

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.enumCtorMapping_of_tableOkB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms enumCtorMapping_of_tableOkB

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_trace_sound_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_trace_sound_sameDenotation

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_trace_sound_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_trace_sound_model

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_trace_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_trace_sound_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_trace_sound_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_trace_sound_defEq_eq

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_trace_sound_defEq_eq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_trace_sound_defEq_eq_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_trace_sound_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_trace_sound_sameDenotation

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_trace_sound_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_trace_sound_model

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_trace_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_trace_sound_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_vk_soundness_prob_fixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_vk_soundness_prob_fixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_vk_soundness_prob_fixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_vk_soundness_prob_fixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_vk_soundness_prob_fixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_vk_soundness_prob_fixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_vk_soundness_prob_fixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_vk_soundness_prob_fixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_vk_soundness_prob_noFixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_vk_soundness_prob_noFixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_nat_vk_soundness_prob_noFixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_nat_vk_soundness_prob_noFixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_vk_soundness_prob_noFixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_vk_soundness_prob_noFixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.ProbSoundness.contract_enum_vk_soundness_prob_noFixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contract_enum_vk_soundness_prob_noFixed_VSet

end IxCC.AiurBackend.SmartContract.ProbSoundness
