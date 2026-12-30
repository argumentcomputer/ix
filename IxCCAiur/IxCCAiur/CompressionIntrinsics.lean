import IxCCAiur.CompressionIntrinsicsPlain
import IxCCAiur.CompiledCert

set_option autoImplicit false



namespace IxCC.AiurBackend.CompiledCert

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Claim

/-! ## Aliased / Compression-Linked Typed Artifact Certificate (`AliasedTypedCert`) -/

/-- **Certificate of an aliased, compression-linked typed `IxCCAiur` artifact**
(e.g., `--entry-name IxVM::verify_claim --assert-ok --link-blake3 --witness-io`):
pins `TypedLower.lowerProgram`, `TypedBackward.natCoreProgram`, `TypedWorld.checkTypedWorld`,
the entry-alias specification (`spec`) together with `CompressionIntrinsics.checkCompressionWorld`
(covering `checkAliasEntry`, `Blake3`, `StarkIO`, `KzgIO`, and `IxVMIO` whenever referenced),
`checkDepthPlan`, the selected aliased entry `spec.entry`, and the pure-Lean BLAKE3 digest of
the serialized `.ixa` bytes. -/
structure AliasedTypedCert {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : TypedBackward.natCoreProgram P shapeCert = true
  worldOk : TypedWorld.checkTypedWorld prepared.environment.source lp = true
  spec : CompressionIntrinsics.AliasSpec
  hasWrapper : spec.hasWrapper = true
  targetEq : spec.targetEntry = qualified (entryName entryIdx)
  compressionWorldOk :
    CompressionIntrinsics.checkCompressionWorld prepared.environment.source lp (some spec) = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = spec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactBytesValid :
    ArtifactBytesValid compiled physical dcfg measures plan artifactKind artifactBytes
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- `S8-05`: for any reusable `.program` `AliasedTypedCert`, `cert.artifactBytes` is literally
the output of `Aiur.Artifact.package` on the certificate's own checked plan, and
`cert.artifactDigest` is its exact pure-Lean BLAKE3 digest. -/
theorem AliasedTypedCert.artifactBytes_eq_package {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hkind : cert.artifactKind = .program) :
    encodeCheckedPlan cert.compiled cert.physical cert.dcfg cert.measures cert.plan =
      .ok cert.artifactBytes ∧
    (∃ (ex : Aiur.Execution.Export G) (trace : ByteArray),
      Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
        .ok cert.artifactBytes) ∧
    cert.artifactDigest = Ixon.Address.blake3Pure cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hpkg⟩ := encodeCheckedPlan_eq_package hv
  exact ⟨hv, ⟨{ raw with bytecode }, trace, hpkg⟩, cert.digestEq⟩

/-- `checkCompressionWorld` implies `checkAliasEntry` for the certificate's alias wrapper. -/
theorem AliasedTypedCert.checkAliasEntry_eq_true
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i) :
    CompressionIntrinsics.checkAliasEntry prepared.environment.source cert.spec = true := by
  have h := cert.compressionWorldOk
  unfold CompressionIntrinsics.checkCompressionWorld at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h.1

/-- `checkCompressionWorld` implies `WitnessIO.checkIxvmIOFunctions` whenever `IxVMIO` is referenced. -/
theorem AliasedTypedCert.checkIxvmIO_eq_true
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hUse : CompressionIntrinsics.usesIxvmIOLibrary lp.program.functions = true) :
    WitnessIO.checkIxvmIOFunctions prepared.environment.source = true := by
  have h := cert.compressionWorldOk
  unfold CompressionIntrinsics.checkCompressionWorld at h
  simp only [hUse, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

/-- Rows accepted by an aliased certified plan's `checkMemo` yield a Formal Aiur
`EvalFn` derivation of `cert.spec.entry` on `prepared.environment.source.world`. -/
theorem AliasedTypedCert.evalFn_alias_of_checkMemo
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (Aiur.SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    ∃ (value : Aiur.SourceValue G) (heap : Aiur.Heap G),
      Aiur.Generic.SourceSemantics.EvalFn prepared.environment.source.world
        cert.spec.entry args [] value heap ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM cert.compiled.circuit.system rom).decode
        cert.compiled.specialized.program.enums) heap value result := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevalFn
  exact ⟨value, heap, hevalFn, hrep⟩

/-- **Certified aliased `--assert-ok` artifact claim (`IxVM::verify_claim(as) -> ()`),
read at the source (escape-free via `Progress.checkShape`)**: any accepted trace of
`cert.spec.entry` on Goldilocks field arguments `as` directly implies that the source
program evaluates on `as.map ZMod.val` to observable `Nat` `1`. -/
theorem AliasedTypedCert.accepted_assertOk_nat
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : AliasedTypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hAssert : cert.spec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {result : Aiur.Value G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨_, _, evAlias, _⟩ :=
    cert.evalFn_alias_of_checkMemo valid signed rooted outside bound checked arguments decoded
  have hal := CompressionIntrinsics.aliasEntry_sound_of_check
    cert.hasWrapper cert.checkAliasEntry_eq_true evAlias
  simp only [hAssert, ↓reduceIte, cert.targetEq] at hal
  obtain ⟨_, evTarget⟩ := hal
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    TypedClaim.typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered
      TypedGadgets.fieldCompatible64_goldilocks cert.worldOk hexp evTarget
      (fun ns hnsEq => by
        have hlen : ns.length = as.length := by
          have h := congrArg List.length hnsEq
          simp only [List.length_map] at h
          exact h.symm
        exact Progress.neverStuck_of_checkShape (ns := ns) (by rw [hlen]; exact hshape))
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : ((n : Nat) : G) = ((1 : Nat) : G) := by
    rw [Nat.cast_one]
    exact Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rwa [val_natCast_lt hn, val_natCast_lt (by decide)] at hv
  subst hn1
  obtain ⟨k, v, hk, hobs⟩ := hsrc hcov
  exact ⟨k, v, hk, Eq.trans hobs (obs_nat 1)⟩

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.evalFn_alias_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AliasedTypedCert.evalFn_alias_of_checkMemo

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.accepted_assertOk_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AliasedTypedCert.accepted_assertOk_nat

end IxCC.AiurBackend.CompiledCert
