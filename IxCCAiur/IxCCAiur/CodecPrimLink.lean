import IxCCAiur.CodecPrimLinkCore
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompiledCert
import IxCCAiur.TypedClaim

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.Gadgets (FieldCompatible goldilocks_fieldCompatible WorldHasFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.CompressionIntrinsics
  (AliasSpec checkAliasEntry LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld aliasEntry_sound_of_check)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF depth_characteristic_goldilocks depth_characteristic_bn254 depth_characteristic_bls12381
   natLimit_le_goldilocks natLimit_le_bn254 natLimit_le_bls12381
   val_natCast_lt_zmod vals_of_fields_zmod checkCompressionWorld_sound)
open IxCC.AiurBackend.FieldLowerProof
  (fieldCompatible64_bn254 fieldCompatible64_bls12381)
open IxCC.AiurBackend.CodecPrimSpec
  (u64Limit split56 decodeTagN0 decodeTagN2 decodeTagN4 decodeU64LE decodeAddr32
   takeBytesSlice skipBytesN encodeU32LE encodeTagN0 encodeTagN4
   codecPrimModule checkCodecPrimWorld checkCodecPrimBaseFns checkCodecPrimFunctions
   CodecPrimBaseContracts CodecPrimContracts qualifyName_ixCodec)

/-! ## Section 6: `CodecPrimLowerBridge`, 3-Field Corollaries & End-to-End `Claim.Accepted` / `CodecPrimCert` -/

section EndToEndCodecPrim

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.CompiledCert (ArtifactKind)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram)
open IxCC.AiurBackend.TypedClaim (typed_entry_source_sound_checked result_fieldNat)
open IxCC.AiurBackend.Claim (Accepted obs_nat)
open IxCC.AiurBackend.Progress (checkShape neverStuck_of_checkShape)

/-- Bundles the structural world correspondence connecting a final pruned `IxCodec`-linked
world `wPruned` back through its unpruned intermediate world `wMid` to the pre-intrinsic
`TypedLower` world `wOrig`. -/
structure CodecPrimLowerBridge {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : CodecPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  noEnums : cfg.enums = []
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerCodecPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerCodecPrimOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerCodecPrimOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerCodecPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerCodecPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  intrinsicWorld : CodecPrimIntrinsicWorld wOrig (activeCodecPrimBindings cfg)

/-- Lift any `EvalFn` derivation across a `CodecPrimLowerBridge`. -/
theorem CodecPrimLowerBridge.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCodecPrimOps_backward bridge.noEnums bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld ev

/-- Goldilocks (`p_G`) specialization of `lowerCodecPrimOps_backward`. -/
theorem lowerCodecPrimOps_backward_goldilocks
    {wPruned wOrig : World GLF} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BN254 `Fr` specialization of `lowerCodecPrimOps_backward`. -/
theorem lowerCodecPrimOps_backward_bn254
    {wPruned wOrig : World Aiur.Library.Field.BN254.F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BN254.F)}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BLS12-381 `Fr` specialization of `lowerCodecPrimOps_backward`. -/
theorem lowerCodecPrimOps_backward_bls12381
    {wPruned wOrig : World Aiur.Library.Field.BLS12381.F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- **Direct `Claim.Accepted` Soundness Bridge (Goldilocks)**: composes an accepted Goldilocks
`Claim.Accepted` proof on a `lowerCodecPrimOps`-linked circuit directly with
`CodecPrimLowerBridge` + `TypedClaim` + `Progress.checkShape`. -/
theorem accepted_codecPrim_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GLF} (prepared : Aiur.Modules.Prepared moduleProg)
    {sOrig : Aiur.Generic.Source GLF}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List GLF} {y : GLF}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected valid signed rooted outside bound checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : GLF → SourceValue GLF)) [] value heap :=
    bridge.backward hevalFn
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : GLF → SourceValue GLF) = ns.map (fun n => .field (n : GLF)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs; simp only [List.length_map] at this; exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf hnc hlow fieldCompatible64_goldilocks hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod natLimit_le_goldilocks hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hny : y.val = n := by rw [← hy]; exact val_natCast_lt_zmod natLimit_le_goldilocks hn
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, by rw [hny]; exact Eq.trans hobs (obs_nat n)⟩

/-- End-to-end compilation certificate for `IxCodec`-linked circuits over any prime field `F`. -/
structure CodecPrimCert {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : natCoreProgram P shapeCert = true
  linkedEq : lpLinked = lowerCodecPrimProgram cpCfg lp
  aliasSpec : AliasSpec
  targetEntryEq : aliasSpec.targetEntry = qualified (entryName entryIdx)
  identityOk : aliasSpec.hasWrapper = false →
    aliasSpec.entry = aliasSpec.targetEntry ∧ aliasSpec.assertOk = false
  worldOk : checkCodecPrimLinkedWorld prepared.environment.source lpLinked (some aliasSpec) = true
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
  entryNameEq : entry.resolved.name = aliasSpec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- **End-to-End Multi-Field `--assert-ok` Theorem for `CodecPrimCert`** over any prime field
`ZMod p` (`[Fact (Nat.Prime p)]`). -/
theorem CodecPrimCert.accepted_assertOk_source {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, _⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound characteristic
      checked arguments decoded
  obtain ⟨entry', hsel', hevEntry⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevEntry
  have hCompChk : checkCompressionWorld prepared.environment.source lpLinked (some cert.aliasSpec) = true :=
    (checkCodecPrimLinkedWorld_sound cert.worldOk).1
  have hAliasChk : checkAliasEntry prepared.environment.source cert.aliasSpec = true :=
    (checkCompressionWorld_sound hCompChk).1 cert.aliasSpec rfl
  have hTarget : EvalFn prepared.environment.source.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap := by
    cases hWrap : cert.aliasSpec.hasWrapper with
    | true =>
      have hS := aliasEntry_sound_of_check hWrap hAliasChk hevEntry
      simp only [hAssert, ↓reduceIte, cert.targetEntryEq] at hS
      exact hS.2
    | false =>
      have hAF := (cert.identityOk hWrap).2
      rw [hAssert] at hAF; cases hAF
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap :=
    bridge.backward hTarget
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : ZMod p → SourceValue (ZMod p)) =
        ns.map (fun n => .field (n : ZMod p)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs; simp only [List.length_map] at this; exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered fc hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod hnat hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : (n : ZMod p) = (1 : ZMod p) := Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rw [val_natCast_lt_zmod hnat hn, ZMod.val_one] at hv
    exact hv
  subst hn1
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, Eq.trans hobs (obs_nat 1)⟩

/-- Goldilocks (`p_G`) concrete end-to-end `CodecPrimCert` theorem. -/
theorem codecPrimCert_assertOk_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source GLF} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List GLF}
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_goldilocks depth_characteristic_goldilocks
    natLimit_le_goldilocks hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- BN254 `Fr` concrete end-to-end `CodecPrimCert` theorem. -/
theorem codecPrimCert_assertOk_bn254
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BN254.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bn254 depth_characteristic_bn254
    natLimit_le_bn254 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- BLS12-381 `Fr` concrete end-to-end `CodecPrimCert` theorem. -/
theorem codecPrimCert_assertOk_bls12381
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BLS12381.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bls12381 depth_characteristic_bls12381
    natLimit_le_bls12381 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

end EndToEndCodecPrim

/-! ## Section 7: Dual-Mode Goldilocks Smoke Check & Kernel-Checked Axiom Fences -/

/-- Goldilocks elaboration smoke check verifying BOTH:
1. Direct zero-copy `Bytes::Stream` canonical lowering (`inlineOps := true`), AND
2. Pre-elim `DataByteList` (`Prog::D0`) + strictly monomorphic structs (`BoolE`, `DigestW`,
   `ParseTag4S`, `ParseAddrS`, `ParseBytesS`, `SkipResS`) with `splitTagToU32 := true`
   and demand-synthesized `_codec_D0_to_stream` / `_codec_stream_to_D0` adapters,
while verifying `Rep.obj` (`Lower.objTy`) is rejected fail-closed! -/
def smokeCheckCodecPrimLink : String :=
  -- Fail-closed check: Rep.obj (`Lower.objTy`) must be rejected by `codecPrimOpBody`
  let objRejected :=
    (codecPrimOpBody .readTag0 [("s", Lower.objTy)] Lower.objTy []).isNone &&
    (codecPrimOpBody .writeTag0 [("v", Lower.objTy), ("t", byteStreamTy)] byteStreamTy []).isNone
  if !objRejected then "fail: obj not rejected"
  else
    -- Mode 1: Direct zero-copy Bytes::Stream canonical lowering
    let fnsZeroCopy : List Fn :=
      [ { name := "f_w0", params := [("v", .field), ("t", byteStreamTy)], result := byteStreamTy,
          isInline := false, body := vE "t" }
      , { name := "f_r0", params := [("s", byteStreamTy)],
          result := .tuple [.field, .field, .field, byteStreamTy],
          isInline := false, body := .tuple [litE 0, litE 0, litE 0, vE "s"] }
      , { name := "entry_zc", params := [("v", .field)], result := .field, isInline := false,
          body :=
            letE "nilS" (.store (.construct "Lists::Node" (some [u8Ty]) "Nil" [])) <|
            letE "s1" (callE "f_w0" [vE "v", vE "nilS"]) <|
            .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .wildcard])
              (callE "f_r0" [vE "s1"]) <|
            .binary .add (vE "ok") (vE "lo") } ]
    let cfgZC : CodecPrimConfig :=
      { bindings := [{ fnName := "f_w0", op := .writeTag0, canInline := true },
                     { fnName := "f_r0", op := .readTag0, canInline := true }]
        inlineOps := true }
    let loweredZC := lowerCodecPrimOps cfgZC fnsZeroCopy
    if !usesCodecPrimLibrary loweredZC then "fail: usesCodecPrimLibrary ZC"
    else
      -- Mode 2: Pre-elim DataByteList + monomorphic structs + splitTagToU32
      let enumsMono : List Aiur.Generic.EnumDecl :=
        [ { name := "BoolE", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }
        , { name := "D0", constructors :=
              [{ name := "Nil", fields := [] },
               { name := "Cons", fields := [.field, .ptr (.named "D0" [])] }] }
        , { name := "DigestW", constructors := [{ name := "Mk", fields := List.replicate 8 .field }] }
        , { name := "ParseTag4S", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .field, .field, .field, .named "D0" []] }] }
        , { name := "ParseAddrS", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .named "DigestW" [], .named "D0" []] }] }
        , { name := "ParseBytesS", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .named "D0" [], .named "D0" []] }] }
        , { name := "SkipResS", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .named "D0" []] }] } ]
      let fnsMono : List Fn :=
        [ { name := "m_w4", params := [("fl", .field), ("v", .field), ("t", .named "D0" [])],
            result := .named "D0" [], isInline := false, body := vE "t" }
        , { name := "m_r4", params := [("s", .named "D0" [])],
            result := .named "ParseTag4S" [], isInline := false,
            body := .construct "ParseTag4S" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [], litE 0, litE 0, litE 0, vE "s"] }
        , { name := "m_ra", params := [("s", .named "D0" [])],
            result := .named "ParseAddrS" [], isInline := false,
            body := .construct "ParseAddrS" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [],
               .construct "DigestW" (some []) "Mk" (List.replicate 8 (litE 0)), vE "s"] }
        , { name := "m_rs", params := [("n", .field), ("s", .named "D0" [])],
            result := .named "ParseBytesS" [], isInline := false,
            body := .construct "ParseBytesS" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [], vE "s", vE "s"] }
        , { name := "m_sk", params := [("n", .field), ("s", .named "D0" [])],
            result := .named "SkipResS" [], isInline := false,
            body := .construct "SkipResS" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [], vE "s"] }
        , { name := "entry_mono", params := [("fl", .field), ("v", .field)],
            result := .field, isInline := false,
            body :=
              letE "d0" (.construct "D0" (some []) "Nil" []) <|
              letE "d1" (callE "m_w4" [vE "fl", vE "v", vE "d0"]) <|
              matchE (callE "m_r4" [vE "d1"])
                [(.construct (.named "ParseTag4S" []) "Mk"
                    [.wildcard, .bind "f", .bind "lo", .wildcard, .bind "r1"],
                  matchE (callE "m_ra" [vE "r1"])
                    [(.construct (.named "ParseAddrS" []) "Mk"
                        [.wildcard, .wildcard, .wildcard],
                      .binary .add (vE "f") (vE "lo"))])] } ]
      let cfgMono : CodecPrimConfig :=
        { bindings :=
            [ { fnName := "m_w4", op := .writeTag4, canInline := false }
            , { fnName := "m_r4", op := .readTag4, canInline := false }
            , { fnName := "m_ra", op := .readAddr32, canInline := false }
            , { fnName := "m_rs", op := .readBytesSlice, canInline := false }
            , { fnName := "m_sk", op := .skipBytesN, canInline := false } ]
          enums := enumsMono
          splitTagToU32 := true }
      let loweredMono := lowerCodecPrimOps cfgMono fnsMono
      let adaptedInlineOk :=
        ["m_w4", "m_r4", "m_ra", "m_rs", "m_sk"].all fun nm =>
          match loweredMono.find? (·.name == nm) with
          | some f => f.isInline
          | none => false
      if !adaptedInlineOk then "fail: adapted wrapper not isInline"
      else
        let progMod : Aiur.Modules.Program Nat :=
          { modules := [{
              name := moduleName
              body := .definitions { program := {
                enums := enumsMono
                functions := loweredZC ++ loweredMono
              }}
            }] }
        let fullProg : Aiur.Modules.Program GLF :=
          ((((Aiur.Library.U8.templates.append Aiur.Library.List.declarations).append
              Aiur.Library.Bytes.declarations).append codecPrimModule).append progMod).toField _
        match Aiur.Modules.prepare fullProg ["Prog::entry_zc", "Prog::entry_mono"] with
        | .error e => s!"prepare_error: {e}"
        | .ok prep =>
          let s := prep.environment.source
          let d : MonoByteListDesc := ⟨"D0", "Nil", "Cons"⟩
          let adapters := [codecDataByteListToStreamFn d, codecStreamToDataByteListFn d]
          let names := adapters.map fun f => qualified f.name
          let changedFns := s.program.functions.map fun f =>
            if names.contains f.name then { f with body := .tuple [] } else f
          let changed := { s with program := { s.program with functions := changedFns } }
          if !(checkCodecPrimBaseFns s && checkCodecPrimFunctions s) then "fail: codecPrim checks"
          else if adapters.all fun f => checkPreparedFunction s enumsMono f &&
              !checkPreparedFunction s enumsMono { f with body := .tuple [] } &&
              !checkPreparedFunction changed enumsMono f then "ok"
          else "fail: codec adapter bodies"


section AxiomFences

/-- info: 'IxCC.AiurBackend.CodecPrimLink.eval_codecDataByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_codecDataByteListToStream_sound

/-- info: 'IxCC.AiurBackend.CodecPrimLink.eval_codecStreamToDataByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_codecStreamToDataByteList_sound

/-- info: 'IxCC.AiurBackend.CodecPrimLink.lowerCodecPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCodecPrimOps_plain

/-- info: 'IxCC.AiurBackend.CodecPrimLink.evalFn_codecPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_codecPrimOp_sound

/-- info: 'IxCC.AiurBackend.CodecPrimLink.lowerCodecPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCodecPrimOps_backward

/-- info: 'IxCC.AiurBackend.CodecPrimLink.accepted_codecPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_codecPrim_nat

/-- info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrimCert_assertOk_goldilocks

/-- info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrimCert_assertOk_bn254

/-- info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrimCert_assertOk_bls12381

end AxiomFences

end IxCC.AiurBackend.CodecPrimLink


