import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.Blake3Prelude
import IxCCAiur.SmartContract.FrontendIxe
import IxCCAiur.SmartContract.KeyBridge
import IxCCAiur.TypedLower
import IxCCAiur.TypedWorld
import IxCCAiur.TypedBackward
import IxCCAiur.CompiledCert
import IxCCAiur.GroundCompose
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.BytesPrimLink
import IxCCAiur.LinkPasses
import IxCCAiur.BoundSound
import IxCCAiur.Blake3Spec
import IxCCAiur.BytesPrimSpec
import IxCC.Fir.ShapeInfer
import Ix.Cert.ProgramBridge.Cert
import Ix.Cert.MultiStark.FormalKey
import Ix.Cert.MultiStark.FixedTables
import CertiFriP3.Wire

/-! # Certified Smart-Contract End-to-End Pipeline (`IxCCAiur.SmartContract.Pipeline`)

Pure, deterministic, 0/0 TCB-clean compilation pipeline taking a `.ix` smart-contract
source `String` (or raw role-bound `.ixe` bytes) all the way to:
1. a kernel-grounded `GroundedFrontResult` (`IxCK` admission + `Recheck.runFir` +
   `GroundCompose.groundShapeCheckFir`);
2. a typed/unboxed Formal Aiur circuit (`TypedLower.lowerProgram` +
   `TypedBackward.natCoreProgram` + `TypedWorld.checkTypedWorld`);
3. a certified compilation certificate (`Ix.Cert.ProgramBridge.CompiledCertOf`) and canonical
   `.ixa` program package (`CompiledCert.encodeCheckedPlan`, `packageDigest`);
4. a CertiFRI Multi-STARK verifying key (`KeyBridge.formalKeyOfCertOfAny`,
   `KeyBridge.contractKeySafetyOk`, `vkBytes`, `vkDigest`); and
5. an ABI-specialized proof witness (`ContractAbiWitness`) covering both `Nat^k → Nat` and
   `Nat^k → Enum` smart contracts, bundled into `CertifiedContractCore` / `CertifiedContract`
   and projected to `ContractBinding` / `ContractArtifact`.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero `bv_decide`.
Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract

/-- Goldilocks base field shared by `TypedLower`, `KeyBridge`, and CertiFRI. -/
abbrev Fp : Type := Ix.Cert.MultiStark.Fp

/-! ## 1. Enum Constructor Mapping (`EnumCtorBinding`) -/

/-- Decidable pairwise alignment check tying `(ctorNames, ctorIndices, ctorCids)` to `fir.ctors`:
every `j`-th entry references `fir.ctors[idx]? = some entry` with `entry.key = .src cid` and
`nm = Lower.ctorNameOf idx entry.key`. -/
def enumCtorTriplesOkB (fir : IxCC.Fir.Program) :
    List String → List Nat → List IxCC.Src.CId → Bool
  | [], [], [] => true
  | nm :: nms, idx :: idxs, cid :: cids =>
    (match fir.ctors[idx]? with
     | some entry =>
       decide (entry.key = .src cid) && decide (nm = Lower.ctorNameOf idx entry.key)
     | none => false) &&
    enumCtorTriplesOkB fir nms idxs cids
  | _, _, _ => false

theorem enumCtorTriplesOkB_lengths {fir : IxCC.Fir.Program} :
    ∀ {nms : List String} {idxs : List Nat} {cids : List IxCC.Src.CId},
      enumCtorTriplesOkB fir nms idxs cids = true →
      nms.length = idxs.length ∧ idxs.length = cids.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: nms, _ :: idxs, _ :: cids, h => by
    unfold enumCtorTriplesOkB at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := enumCtorTriplesOkB_lengths h.2
    exact ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
  | [], _ :: _, _, h => by cases h
  | [], [], _ :: _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h

theorem enumCtorTriplesOkB_get {fir : IxCC.Fir.Program} :
    ∀ {nms : List String} {idxs : List Nat} {cids : List IxCC.Src.CId}
      (h : enumCtorTriplesOkB fir nms idxs cids = true)
      (j : Fin nms.length),
      ∃ entry : IxCC.Lam.CtorInfo,
        fir.ctors[idxs[j.1]'((enumCtorTriplesOkB_lengths h).1 ▸ j.2)]? = some entry ∧
        entry.key = .src
          (cids[j.1]'(((enumCtorTriplesOkB_lengths h).1.trans
            (enumCtorTriplesOkB_lengths h).2) ▸ j.2)) ∧
        nms[j.1] = Lower.ctorNameOf
          (idxs[j.1]'((enumCtorTriplesOkB_lengths h).1 ▸ j.2)) entry.key
  | [], [], [], _, j => absurd j.2 (by simp)
  | nm :: nms, idx :: idxs, cid :: cids, h, ⟨0, hj⟩ => by
    unfold enumCtorTriplesOkB at h
    simp only [Bool.and_eq_true] at h
    have hHead := h.1
    cases hGet : fir.ctors[idx]? with
    | none => rw [hGet] at hHead; cases hHead
    | some entry =>
      rw [hGet] at hHead
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHead
      exact ⟨entry, hGet, hHead.1, hHead.2⟩
  | nm :: nms, idx :: idxs, cid :: cids, h, ⟨k + 1, hj⟩ => by
    have hTail : enumCtorTriplesOkB fir nms idxs cids = true := by
      unfold enumCtorTriplesOkB at h
      exact (Bool.and_eq_true _ _).mp h |>.2
    have hk : k < nms.length := Nat.lt_of_succ_lt_succ hj
    simpa only [List.getElem_cons_succ] using enumCtorTriplesOkB_get hTail ⟨k, hk⟩
  | [], _ :: _, _, h, _ => by cases h
  | [], [], _ :: _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], h, _ => by cases h

/-- Certified constructor-order binding for a dedicated fieldless enumeration
`TypedRep.enumQName ind` emitted by `TypedLower`: ties every Aiur constructor name
`ctorNames[j]` to its exact FIR table index `ctorIndices[j]`, source constructor ID
`ctorCids[j]`, and canonical Ixon address `ctorAddrs[j]`. -/
structure EnumCtorBinding (fir : IxCC.Fir.Program) (ind : IxCC.Src.CId) where
  ctorNames : List String
  ctorIndices : List Nat
  ctorCids : List IxCC.Src.CId
  ctorAddrs : List IxCC.Ixon.Address
  hLenIdx : ctorNames.length = ctorIndices.length
  hLenCid : ctorIndices.length = ctorCids.length
  hLenAddr : ctorCids.length = ctorAddrs.length
  hNodup : ctorNames.Nodup
  hEntries : ∀ j : Fin ctorNames.length,
    ∃ entry : IxCC.Lam.CtorInfo,
      fir.ctors[ctorIndices[j.1]'(hLenIdx ▸ j.2)]? = some entry ∧
      entry.key = .src (ctorCids[j.1]'(hLenIdx.trans hLenCid ▸ j.2)) ∧
      ctorNames[j.1] = Lower.ctorNameOf (ctorIndices[j.1]'(hLenIdx ▸ j.2)) entry.key

namespace EnumCtorBinding

/-- FIR constructor table index of tag `j`. -/
def idxAt {fir : IxCC.Fir.Program} {ind : IxCC.Src.CId}
    (b : EnumCtorBinding fir ind) (j : Fin b.ctorNames.length) : Nat :=
  b.ctorIndices[j.1]'(b.hLenIdx ▸ j.2)

/-- Source constructor `CId` of tag `j`. -/
def cidAt {fir : IxCC.Fir.Program} {ind : IxCC.Src.CId}
    (b : EnumCtorBinding fir ind) (j : Fin b.ctorNames.length) : IxCC.Src.CId :=
  b.ctorCids[j.1]'(b.hLenIdx.trans b.hLenCid ▸ j.2)

/-- Canonical Ixon address of tag `j`. -/
def addrAt {fir : IxCC.Fir.Program} {ind : IxCC.Src.CId}
    (b : EnumCtorBinding fir ind) (j : Fin b.ctorNames.length) : IxCC.Ixon.Address :=
  b.ctorAddrs[j.1]'(b.hLenIdx.trans (b.hLenCid.trans b.hLenAddr) ▸ j.2)

/-- Direct FIR constructor-table witness for tag `j`, ready for
`GroundCompose.grounded_typed_accepted_enum_VSet`. -/
theorem entryAt {fir : IxCC.Fir.Program} {ind : IxCC.Src.CId}
    (b : EnumCtorBinding fir ind) (j : Fin b.ctorNames.length) :
    ∃ entry : IxCC.Lam.CtorInfo,
      fir.ctors[b.idxAt j]? = some entry ∧
      entry.key = .src (b.cidAt j) ∧
      b.ctorNames[j.1] = Lower.ctorNameOf (b.idxAt j) entry.key :=
  b.hEntries j

end EnumCtorBinding

/-- Construct a verified `EnumCtorBinding` for enumeration `ind` matching the constructor order
emitted by `TypedLower.enumDecls` from `shapeCert.enum? ind`. -/
def buildEnumCtorBinding (src : IxCC.Src.Program) (fir : IxCC.Fir.Program)
    (shapeCert : IxCC.Fir.Shape.ShapeCert) (ind : IxCC.Src.CId) :
    Except String { b : EnumCtorBinding fir ind // b.ctorAddrs = b.ctorCids.map src.addr } :=
  match shapeCert.enum? ind with
  | none => .error s!"buildEnumCtorBinding: enumeration {ind} missing from ShapeCert"
  | some ks =>
    let triples : List (String × Nat × IxCC.Src.CId) :=
      ks.filterMap fun k =>
        match Lower.ctorEntry? fir k with
        | some (idx, e) =>
          match e.key with
          | .src cid => some (Lower.ctorNameOf idx e.key, idx, cid)
          | _ => none
        | none => none
    let ctorNames := triples.map (·.1)
    let ctorIndices := triples.map (·.2.1)
    let ctorCids := triples.map (·.2.2)
    let ctorAddrs := ctorCids.map src.addr
    if ctorNames.isEmpty then
      .error s!"buildEnumCtorBinding: enumeration {ind} has no FIR source constructors"
    else if hOk : enumCtorTriplesOkB fir ctorNames ctorIndices ctorCids = true then
      if hDist : Lower.allDistinct ctorNames = true then
        have hLens := enumCtorTriplesOkB_lengths hOk
        .ok ⟨{
          ctorNames
          ctorIndices
          ctorCids
          ctorAddrs
          hLenIdx := hLens.1
          hLenCid := hLens.2
          hLenAddr := (List.length_map (f := src.addr)).symm
          hNodup := (Lower.allDistinct_iff_nodup ctorNames).mp hDist
          hEntries := fun j => enumCtorTriplesOkB_get hOk j
        }, rfl⟩
      else
        .error s!"buildEnumCtorBinding: duplicate constructor names for enumeration {ind}"
    else
      .error s!"buildEnumCtorBinding: FIR constructor table verification failed for enumeration {ind}"

/-! ## 2. ABI-Specialized Proof Witness (`ContractAbiWitness`) -/

/-- ABI-specialized proof witness tying the kernel-grounded `Correct.Abi`, source/FIR levels,
typed lowering return representation `retRep`, and runnable root-message check
(`KeyBridge.rootChecksScalarNatB` or `KeyBridge.rootChecksScalarEnumB`). -/
inductive ContractAbiWitness {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (lp : TypedLower.LoweredProgram)
    (retRep : TypedRep.Rep)
    {source : Aiur.Generic.Source Fp} {entryName : String}
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entryName id)
    (ex : Aiur.Execution.Export Fp)
    (entryIdx : Nat) where
  | nat
      (arity : Nat)
      (hArity : gf.correctAbi.arity = arity)
      (hAbiNat : gf.correctAbi.result = .nat)
      (hRetNat : retRep.isFieldNat = true)
      (hRootCheck : KeyBridge.rootChecksScalarNatB cert
        (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex))
        entryIdx arity = true)
  | enum
      (arity : Nat)
      (hArity : gf.correctAbi.arity = arity)
      (ind : IxCC.Src.CId)
      (hResEnum : IxCC.Correct.resTy gf.front.levels.src gf.rootCid = some (.enum ind))
      (hRetEnum : retRep = .enum ind)
      (ctors : EnumCtorBinding gf.front.levels.fir ind)
      (hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map gf.front.levels.src.addr)
      (hRootCheck : KeyBridge.rootChecksScalarEnumB cert
        (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex))
        entryIdx arity ind ctors.ctorNames = true)

namespace ContractAbiWitness

/-- Number of top-level `Nat` arguments expected by the witnessed contract entry point. -/
def arity {ixeBytes : ByteArray} {opts : CompileOptions}
    {gf : GroundedFrontResult ixeBytes opts} {lp : TypedLower.LoweredProgram}
    {retRep : TypedRep.Rep} {source : Aiur.Generic.Source Fp} {entryName : String}
    {id : String → Except String Nat}
    {cert : Ix.Cert.ProgramBridge.CompiledCertOf source entryName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    (w : ContractAbiWitness gf lp retRep cert ex entryIdx) : Nat :=
  match w with
  | .nat n _ _ _ _ => n
  | .enum n _ _ _ _ _ _ _ => n

/-- The witnessed arity equals `gf.correctAbi.arity`. -/
theorem arity_eq {ixeBytes : ByteArray} {opts : CompileOptions}
    {gf : GroundedFrontResult ixeBytes opts} {lp : TypedLower.LoweredProgram}
    {retRep : TypedRep.Rep} {source : Aiur.Generic.Source Fp} {entryName : String}
    {id : String → Except String Nat}
    {cert : Ix.Cert.ProgramBridge.CompiledCertOf source entryName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    (w : ContractAbiWitness gf lp retRep cert ex entryIdx) :
    gf.correctAbi.arity = w.arity := by
  cases w with
  | nat _ hArity _ _ _ => exact hArity
  | «enum» _ hArity _ _ _ _ _ _ => exact hArity

/-- Project the witness to its public `ContractAbi` descriptor. -/
def toContractAbi {ixeBytes : ByteArray} {opts : CompileOptions}
    {gf : GroundedFrontResult ixeBytes opts} {lp : TypedLower.LoweredProgram}
    {retRep : TypedRep.Rep} {source : Aiur.Generic.Source Fp} {entryName : String}
    {id : String → Except String Nat}
    {cert : Ix.Cert.ProgramBridge.CompiledCertOf source entryName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    (w : ContractAbiWitness gf lp retRep cert ex entryIdx) : ContractAbi :=
  match w with
  | .nat n _ _ _ _ => .nat n
  | .enum n _ ind _ _ ctors _ _ => .enum n ind ctors.ctorNames ctors.ctorAddrs

theorem toContractAbi_arity {ixeBytes : ByteArray} {opts : CompileOptions}
    {gf : GroundedFrontResult ixeBytes opts} {lp : TypedLower.LoweredProgram}
    {retRep : TypedRep.Rep} {source : Aiur.Generic.Source Fp} {entryName : String}
    {id : String → Except String Nat}
    {cert : Ix.Cert.ProgramBridge.CompiledCertOf source entryName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    (w : ContractAbiWitness gf lp retRep cert ex entryIdx) :
    w.toContractAbi.arity = w.arity := by
  cases w <;> rfl

end ContractAbiWitness

/-- Construct a `ContractAbiWitness` by dispatching on `gf.correctAbi.result` and verifying
the corresponding runnable root-message check (`rootChecksScalarNatB` / `rootChecksScalarEnumB`). -/
def buildContractAbiWitness {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (shapeCert : IxCC.Fir.Shape.ShapeCert)
    (lp : TypedLower.LoweredProgram)
    (retRep : TypedRep.Rep)
    {source : Aiur.Generic.Source Fp} {entryName : String}
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entryName id)
    (ex : Aiur.Execution.Export Fp)
    (entryIdx : Nat) :
    Except String (ContractAbiWitness gf lp retRep cert ex entryIdx) :=
  let arity := gf.correctAbi.arity
  let callableId := Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)
  match hAbiRes : gf.correctAbi.result with
  | .nat =>
    if hRetNat : retRep.isFieldNat = true then
      if hRootCheck : KeyBridge.rootChecksScalarNatB cert callableId entryIdx arity = true then
        .ok (.nat arity rfl hAbiRes hRetNat hRootCheck)
      else
        .error s!"buildContractAbiWitness: rootChecksScalarNatB failed (arity={arity}, entryIdx={entryIdx})"
    else
      .error s!"buildContractAbiWitness: Nat contract lowered to non-field return rep {repr retRep}"
  | .enum _ =>
    match hResEnum : IxCC.Correct.resTy gf.front.levels.src gf.rootCid with
    | some (.enum ind) =>
      if hRetEnum : retRep = .enum ind then
        match buildEnumCtorBinding gf.front.levels.src gf.front.levels.fir shapeCert ind with
        | .error e => .error e
        | .ok ⟨ctors, hCtorAddrs⟩ =>
          if hRootCheck : KeyBridge.rootChecksScalarEnumB cert callableId entryIdx arity ind
              ctors.ctorNames = true then
            .ok (.enum arity rfl ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
          else
            .error s!"buildContractAbiWitness: rootChecksScalarEnumB failed (ind={ind}, ctors={ctors.ctorNames})"
      else
        .error s!"buildContractAbiWitness: Enum contract (ind={ind}) lowered to return rep {repr retRep}"
    | _ =>
      .error "buildContractAbiWitness: enum Correct.Abi does not match Correct.resTy"
  | _ =>
    .error "buildContractAbiWitness: unsupported ABI result type (expected Nat or Enum)"

/-! ## 3. Canonical `.ixa` Plan Transport & Serialization Binding -/

/-- Transport `(specialized, compiled, prepared, plan)` of a single-entry `CompiledCertOf`
across `h : e₁ = [entry]` while keeping all dependent types and `checkDepthPlan` definitionally
aligned. -/
def transportCompiledCert {source : Aiur.Generic.Source Fp} {e₁ : List String} {entry : String}
    {id : String → Except String Nat}
    (h : e₁ = [entry])
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id) :
    Σ (s : Aiur.Generic.Specialized source e₁)
      (c : Aiur.Optimized.GenericArtifact s)
      (p : Aiur.Optimized.Physical.Prepared c.artifact),
      Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cert.cfg p.system) id := by
  subst h
  exact ⟨cert.specialized, cert.compiled, cert.prepared, cert.plan⟩

theorem transportCompiledCert_depthPlanOk {source : Aiur.Generic.Source Fp}
    {e₁ : List String} {entry : String} {id : String → Except String Nat}
    (h : e₁ = [entry])
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id) :
    let b := transportCompiledCert h cert
    b.2.2.1.checkDepthPlan b.2.1.inlined.program cert.cfg cert.measures b.2.2.2 = true := by
  subst h
  exact cert.depthPlanChecked

theorem transportCompiledCert_fst_eq_transportGenericArtifact {source : Aiur.Generic.Source Fp}
    {e₁ : List String} {entry : String} {id : String → Except String Nat}
    (h : e₁ = [entry])
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id) :
    let b := transportCompiledCert h cert
    (⟨b.1, b.2.1⟩ : Σ s : Aiur.Generic.Specialized source e₁, Aiur.Optimized.GenericArtifact s) =
      KeyBridge.transportGenericArtifact h.symm cert.specialized cert.compiled := by
  subst h
  rfl

/-- Canonical `.ixa` program package serialization (`CompiledCert.encodeCheckedPlan`) for a
single-entry `CompiledCertOf` over `prepared.environment.source` with `prepared.entries = [entry]`. -/
def encodeCheckedPlanOfCert {moduleProg : Aiur.Modules.Program Fp}
    (prepared : Aiur.Modules.Prepared moduleProg) {entry : String}
    {id : String → Except String Nat}
    (hEntries : prepared.entries = [entry])
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf prepared.environment.source entry id) :
    Except String ByteArray :=
  let b := transportCompiledCert hEntries cert
  CompiledCert.encodeCheckedPlan ⟨b.1, b.2.1⟩ b.2.2.1 cert.cfg cert.measures b.2.2.2

/-- Any bytes emitted by `encodeCheckedPlanOfCert` are literally the output of
`Aiur.Artifact.package` on the certificate's own checked plan. -/
theorem encodeCheckedPlanOfCert_eq_package {moduleProg : Aiur.Modules.Program Fp}
    {prepared : Aiur.Modules.Prepared moduleProg} {entry : String}
    {id : String → Except String Nat}
    {hEntries : prepared.entries = [entry]}
    {cert : Ix.Cert.ProgramBridge.CompiledCertOf prepared.environment.source entry id}
    {bytes : ByteArray}
    (h : encodeCheckedPlanOfCert prepared hEntries cert = .ok bytes) :
    ∃ (ex : Aiur.Execution.Export Fp) (trace : ByteArray),
      Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
        .ok bytes := by
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hpkg⟩ :=
    CompiledCert.encodeCheckedPlan_eq_package h
  exact ⟨{ raw with bytecode }, trace, hpkg⟩

/-! ## 4. Certified Contract Core & Full Source-to-VK Witnesses -/

/-- Link-mode witness distinguishing unlinked (`TypedLower.linkedProgram`) smart contracts from
BLAKE3 intrinsic-linked (`CompressionIntrinsics` + `BytesPrimLink`) smart contracts. -/
inductive ContractLinkEvidence
    (lpOrig : TypedLower.LoweredProgram)
    (moduleProg : Aiur.Modules.Program Fp)
    (prepared : Aiur.Modules.Prepared moduleProg) where
  | plain
      (hProg : moduleProg = TypedLower.linkedProgram Fp lpOrig)
      (hWorld : TypedWorld.checkTypedWorld prepared.environment.source lpOrig = true)
  | blake3
      (lpLinked : TypedLower.LoweredProgram)
      (boundFids : List (IxCC.Fir.FunId × String))
      (hTierEq : lpLinked.tier = lpOrig.tier)
      (hExportRepsEq : lpLinked.exportReps = lpOrig.exportReps)
      (hProg : moduleProg =
        BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true)
      (hTypedWorld : TypedWorld.checkTypedWorld prepared.environment.source lpLinked = true)
      (hBytesPrimLinked :
        BytesPrimLink.checkBytesPrimLinkedWorld prepared.environment.source lpLinked none = true)
      (hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld prepared.environment.source = true)
      (hBlake3World : Blake3Spec.checkBlake3World prepared.environment.source = true)
      (hRunSub : LinkPasses.checkRunSub lpOrig lpLinked (boundFids.map Prod.fst) = true)
      (hHelpersClosed : BoundLink.checkHelpersNoUserCalls prepared.environment.source = true)

namespace ContractLinkEvidence

/-- `true` iff `ev` witnesses an unlinked (`.plain`) contract. -/
def isPlain {lpOrig : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program Fp}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (ev : ContractLinkEvidence lpOrig moduleProg prepared) : Bool :=
  match ev with
  | .plain _ _ => true
  | .blake3 _ _ _ _ _ _ _ _ _ _ _ => false

/-- `true` iff `ev` witnesses a BLAKE3-linked (`.blake3`) contract. -/
def isBlake3 {lpOrig : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program Fp}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (ev : ContractLinkEvidence lpOrig moduleProg prepared) : Bool :=
  match ev with
  | .plain _ _ => false
  | .blake3 _ _ _ _ _ _ _ _ _ _ _ => true

/-- Extract `TypedWorld.checkTypedWorld` for any `.plain` link witness. -/
theorem worldOk_of_isPlain {lpOrig : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program Fp} {prepared : Aiur.Modules.Prepared moduleProg}
    (ev : ContractLinkEvidence lpOrig moduleProg prepared) (h : ev.isPlain = true) :
    TypedWorld.checkTypedWorld prepared.environment.source lpOrig = true := by
  cases ev with
  | plain _ hWorld => exact hWorld
  | blake3 _ _ _ _ _ _ _ _ _ _ _ => cases h

end ContractLinkEvidence

/-- Core Ixon-to-VK certified contract witness: connects raw role-bound `.ixe` bytes at
`targetAddr` through `GroundedFrontResult`, typed Formal Aiur lowering, `ContractLinkEvidence`
(either unlinked `.plain` or BLAKE3 intrinsic-linked `.blake3`), `CompiledCertOf`, CertiFRI
formal verifying key (`Key`, `vkBytes`, `vkDigest`), canonical `.ixa` package (`ixaBytes`,
`packageDigest`), and `ContractAbiWitness`. Reusable both from `.ix` source strings and
standalone `.ixe` files. -/
structure CertifiedContractCore (ixeBytes : ByteArray) (targetAddr : IxCC.Ixon.Address)
    (opts : CompileOptions) where
  gf : GroundedFrontResult ixeBytes opts
  hTarget : gf.targetAddr = targetAddr
  shapeCert : IxCC.Fir.Shape.ShapeCert
  lp : TypedLower.LoweredProgram
  hNatCore : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true
  hLower : TypedLower.lowerProgram gf.front.levels.fir shapeCert
    (Blake3Prelude.effectiveSchedule opts) = .ok lp
  gFun : IxCC.Fir.FunId
  hExport0 : gf.front.levels.fir.exports[0]? = some gFun
  retRep : TypedRep.Rep
  hRetRep : lp.exportReps[0]? = some retRep
  moduleProg : Aiur.Modules.Program Fp
  entryName : String
  hEntryStr : entryName = Lower.qualified (Lower.entryName 0)
  prepared : Aiur.Modules.Prepared moduleProg
  linkEvidence : ContractLinkEvidence lp moduleProg prepared
  hEntries : prepared.entries = [entryName]
  entrySel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  hSelected : prepared.find? entryName = some entrySel
  hEntryNameEq : entrySel.resolved.name = entryName
  id : String → Except String Nat
  cert : Ix.Cert.ProgramBridge.CompiledCertOf prepared.environment.source entryName id
  hBuild : Ix.Cert.ProgramBridge.buildExportedOf prepared.environment.source entryName
    opts.groups = .ok ⟨id, cert⟩
  ex : Aiur.Execution.Export Fp
  hEx : prepared.environment.source.exportExecution [entryName] = .ok ex
  entryIdx : Nat
  key : CertiFri.P3.Wire.Key
  hKey : KeyBridge.formalKeyOfCertOfAny cert ex entryIdx = .ok key
  sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
  hSys : key.toPinnedSystem = some sys
  hKeySafe : KeyBridge.contractKeySafetyOk key = true
  hNatRec : IxCC.Grounding.natRecBG gf.front.input.kernel.acc.env = true
  abiWitness : ContractAbiWitness gf lp retRep cert ex entryIdx
  vkBytes : ByteArray
  hVkBytes : vkBytes = CertiFri.P3.Wire.encodeKey key
  vkDigest : IxCC.Ixon.Address
  hVkDigest : vkDigest = blake3Addr vkBytes
  ixaBytes : ByteArray
  hIxaBytes : encodeCheckedPlanOfCert prepared hEntries cert = .ok ixaBytes
  packageDigest : IxCC.Ixon.Address
  hPkgDigest : packageDigest = blake3Addr ixaBytes

namespace CertifiedContractCore

/-- `true` iff `core` was compiled through the unlinked `.plain` path. -/
def isPlain {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts) : Bool :=
  core.linkEvidence.isPlain

/-- `true` iff `core` was compiled through the BLAKE3-linked `.blake3` path. -/
def isBlake3 {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts) : Bool :=
  core.linkEvidence.isBlake3

/-- Extract `TypedWorld.checkTypedWorld` for any unlinked `.plain` certified core. -/
theorem worldOk_of_isPlain {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (h : core.isPlain = true) :
    TypedWorld.checkTypedWorld core.prepared.environment.source core.lp = true :=
  core.linkEvidence.worldOk_of_isPlain h

/-- `decodeKey core.vkBytes = some core.key` holds unconditionally for every certified core. -/
theorem vk_decode_roundtrip {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts) :
    CertiFri.P3.Wire.decodeKey core.vkBytes = some core.key := by
  rw [core.hVkBytes]
  exact (KeyBridge.formalKeyOfCertOfAny_ok core.hKey core.hSys).2.2.2.2.1

/-- `core.prepared.entries = [core.entrySel.resolved.name]`, ready for
`KeyBridge.accepted_of_fieldPlainBase`. -/
theorem prepared_entries_eq_sel {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts) :
    core.prepared.entries = [core.entrySel.resolved.name] := by
  rw [core.hEntries, core.hEntryNameEq]

/-- `core.entrySel.resolved.name = Lower.qualified (Lower.entryName 0)`, ready for
`KeyBridge.accepted_of_fieldPlainBase`. -/
theorem entrySel_name_eq_main0 {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts) :
    core.entrySel.resolved.name = Lower.qualified (Lower.entryName 0) :=
  core.hEntryNameEq.trans core.hEntryStr

/-- Project an unlinked `.plain` `CertifiedContractCore` directly into a reusable `.program`
`CompiledCert.TypedCert` for export `0`. -/
def toTypedCert {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (hPlain : core.isPlain = true) :
    CompiledCert.TypedCert (P := core.gf.front.levels.fir) (shapeCert := core.shapeCert)
      (sched := Blake3Prelude.effectiveSchedule opts) (lp := core.lp) core.prepared 0 :=
  let b := transportCompiledCert core.hEntries core.cert
  { lowered := core.hLower
    natCoreOk := core.hNatCore
    worldOk := core.worldOk_of_isPlain hPlain
    id := core.id
    compiled := ⟨b.1, b.2.1⟩
    physical := b.2.2.1
    dcfg := core.cert.cfg
    measures := core.cert.measures
    plan := b.2.2.2
    depthPlanOk := transportCompiledCert_depthPlanOk core.hEntries core.cert
    external := core.entryName
    entry := core.entrySel
    selected := core.hSelected
    entryNameEq := core.entrySel_name_eq_main0
    artifactKind := .program
    artifactBytes := core.ixaBytes
    artifactBytesValid := core.hIxaBytes
    artifactDigest := core.packageDigest
    digestEq := core.hPkgDigest }

/-- Fixed-table source derived from the compiled bytecode of `core`. -/
def fixedSource {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts) :
    Ix.Cert.MultiStark.FixedTables.Source :=
  Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
    (Ix.Cert.ProgramBridge.certBytecodeOf core.cert core.ex)

/-- Project a `CertifiedContractCore` to its public `ContractBinding`, given source provenance. -/
def toBinding {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (sourceAddr syntaxAddr envRoot : IxCC.Ixon.Address) (targetName : String) :
    ContractBinding :=
  { sourceAddr
    syntaxAddr
    envRoot
    targetName
    targetAddr
    entryName := core.entryName
    entryIdx := core.entryIdx
    arity := core.abiWitness.arity
    abi := core.abiWitness.toContractAbi
    packageDigest := core.packageDigest
    vkDigest := core.vkDigest
    hasFixedTables := core.key.preprocessedCommit.isSome }

/-- Project a `CertifiedContractCore` to its public `ContractArtifact`, given source provenance. -/
def toArtifact {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (sourceAddr syntaxAddr envRoot : IxCC.Ixon.Address) (targetName : String) :
    ContractArtifact :=
  { binding := core.toBinding sourceAddr syntaxAddr envRoot targetName
    ixeBytes
    ixaBytes := core.ixaBytes
    vkBytes := core.vkBytes
    key := core.key
    fixedSource := core.fixedSource
    correctAbi := core.gf.correctAbi }

/-- Convenience `ContractBinding` projection when compiling directly from raw `.ixe` bytes
(uses `blake3Addr ixeBytes` for `sourceAddr`/`syntaxAddr` and `env.root` for `envRoot`). -/
def bindingFromIxe {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (targetName : String := toString targetAddr) : ContractBinding :=
  let ixeDigest := blake3Addr ixeBytes
  core.toBinding ixeDigest ixeDigest core.gf.front.input.env.root targetName

/-- Convenience `ContractArtifact` projection when compiling directly from raw `.ixe` bytes. -/
def artifactFromIxe {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (targetName : String := toString targetAddr) : ContractArtifact :=
  let ixeDigest := blake3Addr ixeBytes
  core.toArtifact ixeDigest ixeDigest core.gf.front.input.env.root targetName

end CertifiedContractCore

/-- Complete certified smart-contract witness going all the way from `.ix` source text `src`
and target declaration `declName` to a pinned CertiFRI Multi-STARK verifying key and `.ixa`
execution package. -/
structure CertifiedContract (src : String) (declName : String) (opts : CompileOptions) where
  fe : FrontendIxeResult
  hFe : compileStringToIxe src declName opts = .ok fe
  core : CertifiedContractCore fe.ixeBytes fe.targetAddr opts

namespace CertifiedContract

/-- Canonical cryptographic binding record of a certified smart contract. -/
def binding {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) : ContractBinding :=
  c.core.toBinding c.fe.sourceAddr c.fe.syntaxAddr c.fe.envRoot c.fe.targetName

/-- Complete compiled artifact (`ContractBinding` + `.ixe` + `.ixa` + `vkBytes` + `key` +
`fixedSource` + `correctAbi`) of a certified smart contract. -/
def artifact {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) : ContractArtifact :=
  c.core.toArtifact c.fe.sourceAddr c.fe.syntaxAddr c.fe.envRoot c.fe.targetName

theorem sourceAddr_eq {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    c.binding.sourceAddr = IxCC.Ixon.Address.blake3Pure src.toUTF8 :=
  compileStringToIxe_sourceAddr c.hFe

theorem syntaxAddr_eq {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    c.binding.syntaxAddr = hashSyntaxAddr c.fe.stx :=
  compileStringToIxe_syntaxAddr c.hFe

theorem vkDigest_eq {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    c.binding.vkDigest = blake3Addr c.core.vkBytes :=
  c.core.hVkDigest

theorem packageDigest_eq {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    c.binding.packageDigest = blake3Addr c.core.ixaBytes :=
  c.core.hPkgDigest

theorem vk_decode_roundtrip {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    CertiFri.P3.Wire.decodeKey c.artifact.vkBytes = some c.artifact.key :=
  c.core.vk_decode_roundtrip

end CertifiedContract

/-! ## 5. Pure Executable End-to-End Pipeline Functions -/

/-- Infer a checked `ShapeCert` for `(src, fir)`: prefers monovariant `IxCC.Fir.ShapeInfer.run`
(preserving every source inductive ID `ind` verbatim for `EnumCtorBinding`), falling back to
`TypedRep.inferCheckedShapes` when needed. -/
private def inferContractShapeCert (src : IxCC.Src.Program) (fir : IxCC.Fir.Program) :
    IxCC.Fir.Shape.ShapeCert :=
  let (monoCert, monoOk) := IxCC.Fir.ShapeInfer.run fir (TypedRep.shapeInferConfig src)
  if monoOk && TypedBackward.natCoreProgram fir monoCert then monoCert
  else (TypedRep.inferCheckedShapes src fir).1

/-- Finish building a `CertifiedContractCore` from a prepared Formal Aiur module and its
verified `ContractLinkEvidence` (shared between unlinked `.plain` and BLAKE3-linked `.blake3`). -/
private def finishCertifiedCoreFromPrepared {ixeBytes : ByteArray} {opts : CompileOptions}
    (gf : GroundedFrontResult ixeBytes opts)
    (shapeCert : IxCC.Fir.Shape.ShapeCert)
    (lp : TypedLower.LoweredProgram)
    (hNatCore : TypedBackward.natCoreProgram gf.front.levels.fir shapeCert = true)
    (hLower : TypedLower.lowerProgram gf.front.levels.fir shapeCert
      (Blake3Prelude.effectiveSchedule opts) = .ok lp)
    (gFun : IxCC.Fir.FunId)
    (hExport0 : gf.front.levels.fir.exports[0]? = some gFun)
    (retRep : TypedRep.Rep)
    (hRetRep : lp.exportReps[0]? = some retRep)
    (moduleProg : Aiur.Modules.Program Fp)
    (entryName : String)
    (hEntryStr : entryName = Lower.qualified (Lower.entryName 0))
    (prepared : Aiur.Modules.Prepared moduleProg)
    (linkEvidence : ContractLinkEvidence lp moduleProg prepared) :
    Except String (CertifiedContractCore ixeBytes gf.targetAddr opts) :=
  match hSels : prepared.selections with
  | [entrySel] =>
    if hExt : entrySel.external = entryName then
      if hEntryNameEq : entrySel.resolved.name = entryName then
        have hEntries : prepared.entries = [entryName] := by
          have ⟨he, _⟩ := KeyBridge.modules_entries_singleton hSels
          rw [he, hEntryNameEq]
        have hSelected : prepared.find? entryName = some entrySel := by
          have ⟨_, hs⟩ := KeyBridge.modules_entries_singleton hSels
          rwa [hExt] at hs
        match hEx : prepared.environment.source.exportExecution [entryName] with
        | .error e =>
          .error s!"compileGroundedToCertifiedCore: exportExecution failed: {e}"
        | .ok ex =>
          match hFrom : Ix.Cert.ProgramBridge.buildFromExport
              prepared.environment.source entryName opts.groups ex with
          | .error e =>
            .error s!"compileGroundedToCertifiedCore: buildFromExport failed: {e}"
          | .ok ⟨id, cert⟩ =>
            have hBuild : Ix.Cert.ProgramBridge.buildExportedOf
                prepared.environment.source entryName opts.groups = .ok ⟨id, cert⟩ := by
              unfold Ix.Cert.ProgramBridge.buildExportedOf
              simp [bind, Except.bind, hEx, hFrom]
            let bc := Ix.Cert.ProgramBridge.certBytecodeOf cert ex
            let entryIdx := Ix.Cert.IxVMBridge.callableIndexFast bc entryName
            match hKey : KeyBridge.formalKeyOfCertOfAny cert ex entryIdx with
            | .error e =>
              .error s!"compileGroundedToCertifiedCore: formalKeyOfCertOfAny failed: {e}"
            | .ok key =>
              match hSys : key.toPinnedSystem with
              | none =>
                .error "compileGroundedToCertifiedCore: key.toPinnedSystem returned none"
              | some sys =>
                if hKeySafe : KeyBridge.contractKeySafetyOk key = true then
                  if hNatRec : IxCC.Grounding.natRecBG
                      gf.front.input.kernel.acc.env = true then
                    match buildContractAbiWitness gf shapeCert lp retRep cert ex entryIdx with
                    | .error e => .error e
                    | .ok abiWitness =>
                      let vkBytes := CertiFri.P3.Wire.encodeKey key
                      let vkDigest := blake3Addr vkBytes
                      match hIxaBytes : encodeCheckedPlanOfCert prepared hEntries cert with
                      | .error e =>
                        .error s!"compileGroundedToCertifiedCore: encodeCheckedPlan failed: {e}"
                      | .ok ixaBytes =>
                        let packageDigest := blake3Addr ixaBytes
                        .ok {
                          gf
                          hTarget := rfl
                          shapeCert
                          lp
                          hNatCore
                          hLower
                          gFun
                          hExport0
                          retRep
                          hRetRep
                          moduleProg
                          entryName
                          hEntryStr
                          prepared
                          linkEvidence
                          hEntries
                          entrySel
                          hSelected
                          hEntryNameEq
                          id
                          cert
                          hBuild
                          ex
                          hEx
                          entryIdx
                          key
                          hKey
                          sys
                          hSys
                          hKeySafe
                          hNatRec
                          abiWitness
                          vkBytes
                          hVkBytes := rfl
                          vkDigest
                          hVkDigest := rfl
                          ixaBytes
                          hIxaBytes
                          packageDigest
                          hPkgDigest := rfl
                        }
                  else
                    .error "compileGroundedToCertifiedCore: Grounding.natRecBG failed on admitted kernel environment"
                else
                  .error "compileGroundedToCertifiedCore: KeyBridge.contractKeySafetyOk failed"
      else
        .error s!"compileGroundedToCertifiedCore: entry resolved to '{entrySel.resolved.name}', expected '{entryName}'"
    else
      .error s!"compileGroundedToCertifiedCore: entry external name '{entrySel.external}', expected '{entryName}'"
  | _ =>
    .error s!"compileGroundedToCertifiedCore: expected 1 prepared selection, got {prepared.selections.length}"

/-- Pure, proof-carrying backend compiler from a kernel-grounded `GroundedFrontResult` to a
`CertifiedContractCore` (including typed Aiur lowering, optional certified BLAKE3/BytesPrim
intrinsic linking for `PreludeMode.certifiedBlake3`, `TypedWorld` / `BytesPrimLink` world checks,
`CompiledCertOf`, CertiFRI formal verifying key, key-safety checks, ABI root checks, and `.ixa`
package bytes). -/
def compileGroundedToCertifiedCore (ixeBytes : ByteArray) (opts : CompileOptions)
    (gf : GroundedFrontResult ixeBytes opts) :
    Except String (CertifiedContractCore ixeBytes gf.targetAddr opts) :=
  let fir := gf.front.levels.fir
  let src := gf.front.levels.src
  let resolvedSched := Blake3Prelude.effectiveSchedule opts
  let shapeCert := inferContractShapeCert src fir
  if hNatCore : TypedBackward.natCoreProgram fir shapeCert = true then
    match hLower : TypedLower.lowerProgram fir shapeCert resolvedSched with
    | .error e => .error s!"compileGroundedToCertifiedCore: TypedLower.lowerProgram failed: {e}"
    | .ok lp =>
      match hExport0 : fir.exports[0]? with
      | none => .error "compileGroundedToCertifiedCore: FIR program has no export 0"
      | some gFun =>
        match hRetRep : lp.exportReps[0]? with
        | none => .error "compileGroundedToCertifiedCore: lowered program has no export 0 rep"
        | some retRep =>
          let entryName : String := Lower.qualified (Lower.entryName 0)
          let compBindings :=
            (CompressionIntrinsics.resolveCompressionBindings src fir resolvedSched
              lp.program.functions lp.program.enums).filter fun b =>
                match b.op with
                | .blake3 _ => true
                | _ => false
          let bytesBindings :=
            BytesPrimLink.resolveBytesPrimBindings src fir resolvedSched
              lp.program.functions lp.program.enums false
          if compBindings.isEmpty && bytesBindings.isEmpty then
            let moduleProg : Aiur.Modules.Program Fp := TypedLower.linkedProgram Fp lp
            match Aiur.Modules.prepareWithKey ZMod.val moduleProg [entryName] with
            | .error e =>
              .error s!"compileGroundedToCertifiedCore: Aiur.Modules.prepareWithKey failed: {e}"
            | .ok prepared =>
              if hWorld : TypedWorld.checkTypedWorld prepared.environment.source lp = true then
                finishCertifiedCoreFromPrepared gf shapeCert lp hNatCore hLower gFun hExport0
                  retRep hRetRep moduleProg entryName rfl prepared (.plain rfl hWorld)
              else
                .error "compileGroundedToCertifiedCore: TypedWorld.checkTypedWorld failed"
          else
            match CompressionIntrinsics.validateCompressionBindings src fir resolvedSched
                lp.program.functions lp.program.enums false true false with
            | .error e =>
              .error s!"compileGroundedToCertifiedCore: validateCompressionBindings failed: {e}"
            | .ok () =>
              match BytesPrimLink.validateBytesPrimBindings src fir resolvedSched
                  lp.program.functions lp.program.enums true true false false with
              | .error e =>
                .error s!"compileGroundedToCertifiedCore: validateBytesPrimBindings failed: {e}"
              | .ok () =>
                let fns1 :=
                  if compBindings.isEmpty then lp.program.functions
                  else CompressionIntrinsics.lowerCompressionOps
                    { bindings := compBindings
                      enums := lp.program.enums
                      enableField := false
                      enableGoldilocks := false
                      enableBlake3 := true
                      enableWitnessIO := false
                      inlineOps := false
                      pruneRoots := none } lp.program.functions
                let fns2 :=
                  if bytesBindings.isEmpty then fns1
                  else BytesPrimLink.lowerBytesPrimOps
                    { bindings := bytesBindings
                      enums := lp.program.enums
                      enableBytes := true
                      enableBlake3Fixed := true
                      inlineOps := false
                      pruneRoots := none
                      useIxvmStreamAdapters := false } fns1
                let lpLinked : TypedLower.LoweredProgram :=
                  { lp with program := { lp.program with functions := fns2 } }
                let boundFids : List (IxCC.Fir.FunId × String) :=
                  fir.funList.filterMap fun (fid, _) =>
                    let nm := Lower.funName fid
                    if compBindings.any (·.fnName == nm) || bytesBindings.any (·.fnName == nm) then
                      some (fid, Lower.qualified nm)
                    else
                      none
                if hRunSub : LinkPasses.checkRunSub lp lpLinked (boundFids.map Prod.fst) = true then
                  let moduleProg : Aiur.Modules.Program Fp :=
                    BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true
                  match Aiur.Modules.prepareWithKey ZMod.val moduleProg [entryName] with
                  | .error e =>
                    .error s!"compileGroundedToCertifiedCore (blake3): Aiur.Modules.prepareWithKey failed: {e}"
                  | .ok prepared =>
                    if hTypedWorld :
                        TypedWorld.checkTypedWorld prepared.environment.source lpLinked = true then
                      if hBytesPrimLinked :
                          BytesPrimLink.checkBytesPrimLinkedWorld prepared.environment.source
                            lpLinked none = true then
                        if hBytesPrimWorld :
                            BytesPrimSpec.checkBytesPrimWorld prepared.environment.source = true then
                          if hBlake3World :
                              Blake3Spec.checkBlake3World prepared.environment.source = true then
                            if hHelpersClosed :
                                BoundLink.checkHelpersNoUserCalls prepared.environment.source = true then
                              finishCertifiedCoreFromPrepared gf shapeCert lp hNatCore hLower
                                gFun hExport0 retRep hRetRep moduleProg entryName rfl prepared
                                (.blake3 lpLinked boundFids rfl rfl rfl hTypedWorld hBytesPrimLinked
                                  hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
                            else
                              .error "compileGroundedToCertifiedCore (blake3): checkHelpersNoUserCalls failed"
                          else
                            .error "compileGroundedToCertifiedCore (blake3): checkBlake3World failed"
                        else
                          .error "compileGroundedToCertifiedCore (blake3): checkBytesPrimWorld failed"
                      else
                        .error "compileGroundedToCertifiedCore (blake3): checkBytesPrimLinkedWorld failed"
                    else
                      .error "compileGroundedToCertifiedCore (blake3): TypedWorld.checkTypedWorld failed"
                else
                  let missing := LinkPasses.missingUnboundFns lp lpLinked (boundFids.map Prod.fst)
                  .error s!"compileGroundedToCertifiedCore (blake3): checkRunSub failed (missing: {missing})"
  else
    .error "compileGroundedToCertifiedCore: TypedBackward.natCoreProgram rejected inferred ShapeCert"

/-- Compile raw role-bound `.ixe` bytes at `targetAddr` all the way to a proof-carrying
`CertifiedContractCore`. -/
def compileIxeToCertifiedCore (ixeBytes : ByteArray) (targetAddr : IxCC.Ixon.Address)
    (opts : CompileOptions := {}) :
    Except String (CertifiedContractCore ixeBytes targetAddr opts) :=
  match ixeToGroundedFront ixeBytes targetAddr opts with
  | .error e => .error e
  | .ok gf =>
    if hEq : gf.targetAddr = targetAddr then
      match compileGroundedToCertifiedCore ixeBytes opts gf with
      | .error e => .error e
      | .ok core => .ok { core with hTarget := core.hTarget.trans hEq }
    else
      .error s!"compileIxeToCertifiedCore: grounded target address mismatch ({gf.targetAddr} ≠ {targetAddr})"

/-- Compile a `.ix` smart-contract source string and target declaration name (or 64-hex
address) all the way to a proof-carrying `CertifiedContract`. -/
def compileStringToCertifiedContract (src : String) (declName : String)
    (opts : CompileOptions := {}) :
    Except String (CertifiedContract src declName opts) :=
  match hFe : compileStringToIxe src declName opts with
  | .error e => .error e
  | .ok fe =>
    match compileIxeToCertifiedCore fe.ixeBytes fe.targetAddr opts with
    | .error e => .error e
    | .ok core => .ok { fe, hFe, core }

/-- Compile a `.ix` smart-contract source string and target declaration name directly to its
self-contained `ContractArtifact` (including `ContractBinding`, `.ixe`, `.ixa`, `vkBytes`,
`key`, `fixedSource`, and `correctAbi`). -/
def compileStringToVk (src : String) (declName : String)
    (opts : CompileOptions := {}) : Except String ContractArtifact :=
  (·.artifact) <$> compileStringToCertifiedContract src declName opts

/-- Resolve a declaration name (or 64-hex address) inside an already-compiled
`FrontendIxeResult` and its decoded `Ixon.V3.Env`. -/
private def resolveDeclInFrontendResult (fe : FrontendIxeResult)
    (decodedEnv : IxCC.Ixon.V3.Env) (declName : String) :
    Except String IxCC.Ixon.Address :=
  if declName == fe.targetName then
    .ok fe.targetAddr
  else
    match hexAddr? declName with
    | some addr =>
      if decodedEnv.consts.contains addr then .ok addr
      else .error s!"compileContractFunctionsFromString: address {declName} not present in shared .ixe"
    | none =>
      match fe.boundIxon.getAddr? (parseDeclName declName) with
      | none =>
        .error s!"compileContractFunctionsFromString: declaration '{declName}' not found in compiled contract"
      | some rawAddr =>
        match ofRootAddr? rawAddr with
        | none =>
          .error s!"compileContractFunctionsFromString: declaration '{declName}' has non-32-byte address"
        | some addr =>
          if decodedEnv.consts.contains addr then .ok addr
          else .error s!"compileContractFunctionsFromString: declaration '{declName}' ({addr}) absent from shared .ixe"

/-- Compile a multi-function `.ix` smart-contract source string once into a shared role-bound
`.ixe` (`FrontendIxeResult`) and produce a certified `ContractArtifact` (with its own `.ixa`
package and pinned Multi-STARK verifying key) for each public entry point in `declNames`. -/
def compileContractFunctionsFromString (src : String) (declNames : List String)
    (opts : CompileOptions := {}) :
    Except String (FrontendIxeResult × List ContractArtifact) := do
  match declNames with
  | [] => throw "compileContractFunctionsFromString: declNames must be non-empty"
  | first :: _ =>
    let fe ← compileStringToIxe src first opts
    let decodedEnv ←
      (IxCC.Ixon.V3.decodeAnonymousEnv fe.ixeBytes
        opts.frontOpts.maxIxeBytes opts.frontOpts.maxIxeEntries opts.frontOpts.maxObjectBytes).mapError
        fun e => s!"compileContractFunctionsFromString: decodeAnonymousEnv failed: {e}"
    let artifacts ← declNames.mapM fun declName => do
      let addr ← resolveDeclInFrontendResult fe decodedEnv declName
      let core ← compileIxeToCertifiedCore fe.ixeBytes addr opts
      return core.toArtifact fe.sourceAddr fe.syntaxAddr fe.envRoot declName
    return (fe, artifacts)

/-! ## Axiom Audit Fences -/

/-- info: 'IxCC.AiurBackend.SmartContract.enumCtorTriplesOkB_lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enumCtorTriplesOkB_lengths

/-- info: 'IxCC.AiurBackend.SmartContract.enumCtorTriplesOkB_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enumCtorTriplesOkB_get

/-- info: 'IxCC.AiurBackend.SmartContract.EnumCtorBinding.entryAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnumCtorBinding.entryAt

/-- info: 'IxCC.AiurBackend.SmartContract.ContractAbiWitness.arity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContractAbiWitness.arity_eq

/-- info: 'IxCC.AiurBackend.SmartContract.transportCompiledCert_depthPlanOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportCompiledCert_depthPlanOk

/-- info: 'IxCC.AiurBackend.SmartContract.encodeCheckedPlanOfCert_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeCheckedPlanOfCert_eq_package

/-- info: 'IxCC.AiurBackend.SmartContract.CertifiedContractCore.vk_decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedContractCore.vk_decode_roundtrip

/-- info: 'IxCC.AiurBackend.SmartContract.CertifiedContractCore.toTypedCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedContractCore.toTypedCert

/-- info: 'IxCC.AiurBackend.SmartContract.CertifiedContract.sourceAddr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedContract.sourceAddr_eq

/-- info: 'IxCC.AiurBackend.SmartContract.CertifiedContract.syntaxAddr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedContract.syntaxAddr_eq

/-- info: 'IxCC.AiurBackend.SmartContract.CertifiedContract.vk_decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedContract.vk_decode_roundtrip

end IxCC.AiurBackend.SmartContract
