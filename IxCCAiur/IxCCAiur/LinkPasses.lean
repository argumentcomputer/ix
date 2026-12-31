import IxCCAiur.LinkPassesDefs
import IxCCAiur.BigNatWholeProof
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink

/-! # Certified 5-Linker Preservation (`hRunSub`) & Composed Backward Simulation (`H8` / `C2b-2`)

Closes Audit Gap `H8` (`C2b-2`) between the 5 post-lowering intrinsic linkers executed by
`Driver.applyTypedOptsCheckedWithTrace` (`CompressionIntrinsics` → `KernelPrimLink` →
`BytesPrimLink` → `CodecPrimLink` → `ContainerPrimLink`) and the `IxVMCertChain` soundness
headlines (`ixvmC_sound_inlineFuse` / `ixvmC_sound_inlineFuse_except`):

1. **Exact `inlineOps := false` Unbound-Function Preservation (`certifiedLinkFns_preserves_unbound`,
   `certifiedLinkFns_hRunSub`)**:
   With `inlineOps := true`, the linkers rewrite call sites inside *unbound* functions, which
   invalidates `hRunSub` (`∀ g ∈ lpOrig.program.functions, isUnboundFnName boundFids g.name →
   g ∈ lpRun.program.functions`). With `inlineOps := false` and `pruneRoots := none` (certified
   link mode, leaving inlining of `isInline := true` bound chips to `Aiur.Inlining`), every
   `lower*Expr` is the exact identity and every unbound function `g ∈ lpOrig.program.functions`
   is preserved verbatim in `lpRun.program.functions` across all 5 linkers.
2. **Decidable `checkRunSub` Checker & Soundness (`runSub_of_checkRunSub`)**:
   Executable Boolean checker verifying `hRunSub` directly between any `(lpOrig, lpRun)` pair
   (together with exact structural equality `fnEq` backed by `Aiur.Generic.LawfulBEq` and
   per-function diagnostics `missingUnboundFns`).
3. **Legacy 5-Linker Backward Simulation (`LinkPassesBundle`, DEPRECATED — `S5-15`)**:
   Retained only for historical axiom-fence compatibility; has zero external callers and
   depends on the legacy `cfg.enums = []` `*LowerBridge` interfaces superseded by
   `PrimLinkBridges`'s non-vacuous enum-preserving bridges (`S5-12`, `S5-13`, `S5-06`).
   The certified driver path in `Driver.applyTypedOptsCheckedWithTrace` executes
   `certifiedLinkFns` directly (Section 1) and discharges `hRunSub` via
   `certifiedLinkFns_preserves_unbound` / `certifiedLinkFns_hRunSub` / `checkRunSub` (Sections 1–2).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.LinkPasses

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (FunId)
open IxCC.AiurBackend.Lower (Expr Pat Fn qualified entryName funName)
open IxCC.AiurBackend.PtrEqReflect (slowFunName)
open IxCC.AiurBackend.BigNatWholeProof (isUnboundFnName)

section NoInlinePreservation

/-- **Direct `hRunSub` discharge (`certifiedLinkFns_hRunSub`)**: when every binding across the 5
linkers names `funName fid` for some `fid ∈ boundFids`, `certifiedLinkFns` discharges the exact
`hRunSub` hypothesis consumed by `IxVMCertChain.ixvmC_sound_inlineFuse` and
`ixvmC_sound_inlineFuse_except`. -/
theorem certifiedLinkFns_hRunSub
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId} {fns : List Fn}
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid) :
    ∀ g ∈ fns, isUnboundFnName boundFids g.name →
      g ∈ certifiedLinkFns cCfg kCfg bCfg codCfg contCfg fns := by
  intro g hg hunb
  refine certifiedLinkFns_preserves_unbound hg ?_ ?_ ?_ ?_ ?_
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hComp b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hKern b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hBytes b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hCodec b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hCont b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)


end NoInlinePreservation

section CheckRunSub

theorem isUnboundFnName_of_bool {boundFids : List FunId} {nm : String}
    (h : isUnboundFnNameB boundFids nm = true) : isUnboundFnName boundFids nm := by
  intro fid hfid
  have h1 := List.all_eq_true.mp h fid hfid
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  exact h1

theorem isUnboundFnNameB_of_prop {boundFids : List FunId} {nm : String}
    (h : isUnboundFnName boundFids nm) : isUnboundFnNameB boundFids nm = true := by
  apply List.all_eq_true.mpr
  intro fid hfid
  obtain ⟨h1, h2⟩ := h fid hfid
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨h1, h2⟩

/-- **Soundness of `checkRunSub`**: passing `checkRunSub` formally discharges `hRunSub`. -/
theorem runSub_of_checkRunSub {lpOrig lpRun : TypedLower.LoweredProgram}
    {boundFids : List FunId} (h : checkRunSub lpOrig lpRun boundFids = true) :
    ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName boundFids g.name → g ∈ lpRun.program.functions := by
  intro g hg hunb
  have h1 := List.all_eq_true.mp h g hg
  rw [isUnboundFnNameB_of_prop hunb] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact mem_of_fnMemB h1


end CheckRunSub

/-! ## Section 3: Legacy 5-Linker Backward Simulation (DEPRECATED — `S5-15`)

**DEPRECATED (`S5-15`):** `LinkPassesBundle` and the `linkPasses_backward*` wrappers in this
section have zero external callers across `IxCCAiur` and wrap the legacy `cfg.enums = []`
`*LowerBridge` interfaces. For non-vacuous enum-preserving 5-linker backward simulation, use
`IxCCAiur.PrimLinkBridges` (`S5-12`, `S5-13`, `S5-06`); for the certified driver path,
`Driver.applyTypedOptsCheckedWithTrace` invokes `certifiedLinkFns` directly and discharges
unbound-function preservation via `certifiedLinkFns_preserves_unbound` / `certifiedLinkFns_hRunSub`
and `checkRunSub` (Sections 1–2). Retained solely to preserve existing `#guard_msgs` axiom fences. -/

section ComposedLinkPasses

variable {F : Type} [Field F] [DecidableEq F]

/-- **DEPRECATED (`S5-15`)** legacy stage-wise backward bridge bundle (zero external callers).
Wraps the legacy `cfg.enums = []` `*LowerBridge` interfaces; superseded by
`PrimLinkBridges` for backward simulation and by `certifiedLinkFns` (executed directly by
`Driver.applyTypedOptsCheckedWithTrace`) for the certified build path. -/
structure LinkPassesBundle (wFinal wOrig : World F) where
  wComp : World F
  wKern : World F
  wBytes : World F
  wCodec : World F
  /-- Stage 1 (`CompressionIntrinsics`): direct backward bridge `wComp → wOrig`
  (with optional `notAdapterCall` guard at call sites). -/
  compCfg : CompressionIntrinsics.CompressionConfig
  compFns : List Fn
  compBridge : CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp compCfg compFns wOrig
  /-- Stage 2 (`KernelPrimLink`): `wKern → wComp` (or identity). -/
  kernStep :
    (wKern = wComp) ∨
    ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
      Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp)
  /-- Stage 3 (`BytesPrimLink`): `wBytes → wKern` (or identity). -/
  bytesStep :
    (wBytes = wKern) ∨
    ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
      Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern)
  /-- Stage 4 (`CodecPrimLink`): `wCodec → wBytes` (or identity). -/
  codecStep :
    (wCodec = wBytes) ∨
    ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
      Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes)
  /-- Stage 5 (`ContainerPrimLink`): `wFinal → wCodec` (or identity). -/
  containerStep :
    (wFinal = wCodec) ∨
    ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
      Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec)

/-- **DEPRECATED (`S5-15`)** legacy helper lifting `EvalFn` backward across the 4 legacy
`cfg.enums = []` downstream primitive linkers (`ContainerPrim` → `CodecPrim` → `BytesPrim` →
`KernelPrim`); superseded by `PrimLinkBridges.downstreamPrimLinks_gen_backward`. -/
theorem downstreamLinkPasses_backward
    {wFinal wCodec wBytes wKern wComp : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wComp nm args h r h' := by
  have evCodec : EvalFn wCodec nm args h r h' := by
    rcases hCont with rfl | ⟨_, _, ⟨b⟩⟩
    · exact ev
    · exact b.backward ev
  have evBytes : EvalFn wBytes nm args h r h' := by
    rcases hCodec with rfl | ⟨_, _, ⟨b⟩⟩
    · exact evCodec
    · exact b.backward evCodec
  have evKern : EvalFn wKern nm args h r h' := by
    rcases hBytes with rfl | ⟨_, _, ⟨b⟩⟩
    · exact evBytes
    · exact b.backward evBytes
  rcases hKern with rfl | ⟨_, _, ⟨b⟩⟩
  · exact evKern
  · exact b.backward evKern

/-- **DEPRECATED (`S5-15`)** legacy composed 5-linker backward simulation over `LinkPassesBundle`
(zero external callers; superseded by `PrimLinkBridges` and `certifiedLinkFns`). -/
theorem linkPasses_backward_gen {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    {nm : String}
    (hNotAdap : CompressionIntrinsicsProof.notAdapterCall
      (CompressionIntrinsicsProof.compressionAdapters bundle.compCfg bundle.compFns) nm = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evComp : EvalFn bundle.wComp nm args h r h' :=
    downstreamLinkPasses_backward bundle.kernStep bundle.bytesStep
      bundle.codecStep bundle.containerStep ev
  exact bundle.compBridge.backward hNotAdap evComp

/-- **DEPRECATED (`S5-15`)** legacy arbitrary-entry 5-linker backward simulation over
`LinkPassesBundle` (zero external callers; superseded by `PrimLinkBridges` and `certifiedLinkFns`). -/
theorem linkPasses_backward_any_entry {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    (i : Nat) {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal (qualified (entryName i)) args h r h') :
    EvalFn wOrig (qualified (entryName i)) args h r h' := by
  have evComp : EvalFn bundle.wComp (qualified (entryName i)) args h r h' :=
    downstreamLinkPasses_backward bundle.kernStep bundle.bytesStep
      bundle.codecStep bundle.containerStep ev
  exact bundle.compBridge.backward_entry i evComp

/-- **DEPRECATED (`S5-15`)** legacy `paramsEntryFn`-specialized 5-linker backward simulation
over `LinkPassesBundle` (zero external callers; superseded by `PrimLinkBridges` and `certifiedLinkFns`). -/
theorem linkPasses_backward_paramsEntry {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    (i : Nat) {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : F} {h h' : Heap F}
    (ev : EvalFn wFinal (qualified (entryName i))
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Value.field) h (.tuple []) h') :
    EvalFn wOrig (qualified (entryName i))
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Value.field) h (.tuple []) h' :=
  linkPasses_backward_any_entry bundle i ev

/-- **DEPRECATED (`S5-15`)** legacy two-branch 5-linker backward simulation for field-returning
entries (zero external callers; superseded by `PrimLinkBridges`). -/
theorem linkPasses_backward
    {cfg : CompressionIntrinsics.CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wCodec wBytes wKern wComp wStream wOrig : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (c : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern c fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (c : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes c fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (c : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec c fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (c : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal c fns wCodec))
    {f : Fn} (hf : f ∈ lp.program.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hNotAdap : ∀ {enums active fns objBL},
      CompressionIntrinsicsProof.notAdapterCall
        (CompressionIntrinsics.demandedAdapterFns enums active fns objBL)
        (qualified f.name) = true)
    (hZeroCopy : ∀ d,
      CompressionIntrinsics.canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wComp (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      CompressionIntrinsicsProof.StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  have evComp : EvalFn wComp (qualified f.name) (xs.map Value.field) hOpt r hOpt' :=
    downstreamLinkPasses_backward hKern hBytes hCodec hCont ev
  exact CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields
    hf hFieldParams hFieldRes hlen hNotAdap hZeroCopy hDirect evComp

/-- **DEPRECATED (`S5-15`)** legacy entry-specialized `linkPasses_backward` (zero external callers). -/
theorem linkPasses_backward_entry
    {cfg : CompressionIntrinsics.CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wCodec wBytes wKern wComp wStream wOrig : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (c : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern c fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (c : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes c fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (c : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec c fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (c : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal c fns wCodec))
    {i : Nat} {f : Fn} (hf : f ∈ lp.program.functions) (hName : f.name = entryName i)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hZeroCopy : ∀ d,
      CompressionIntrinsics.canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wComp (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      CompressionIntrinsicsProof.StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  have evComp : EvalFn wComp (qualified f.name) (xs.map Value.field) hOpt r hOpt' :=
    downstreamLinkPasses_backward hKern hBytes hCodec hCont ev
  exact CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry
    hf hName hFieldParams hFieldRes hlen hZeroCopy hDirect evComp

end ComposedLinkPasses

/-! ## Section 4: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.LinkPasses.certifiedLinkFns_hRunSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedLinkFns_hRunSub

/-- info: 'IxCC.AiurBackend.LinkPasses.runSub_of_checkRunSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runSub_of_checkRunSub

/-- info: 'IxCC.AiurBackend.LinkPasses.certifiedLinkFns_hRunSubStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedLinkFns_hRunSubStream

/-- info: 'IxCC.AiurBackend.LinkPasses.runSubStream_of_checkRunSubStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runSubStream_of_checkRunSubStream

/-- info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_gen

/-- info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_any_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_any_entry

/-- info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_paramsEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_paramsEntry

end IxCC.AiurBackend.LinkPasses
