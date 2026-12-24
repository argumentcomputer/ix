import IxCCAiur.SmartContract.Pipeline
import IxCCAiur.SmartContract.ProbSoundness
import IxCCAiur.SmartContract.Soundness
import IxCCAiur.BigNatChainBridge

set_option autoImplicit false

/-! # Certified Soundness for BLAKE3-Linked Smart Contracts (`IxCCAiur.SmartContract.Blake3Soundness`)

Extends the certified smart-contract soundness tower (`IxCCAiur.SmartContract.Soundness`) to
`PreludeMode.certifiedBlake3` contracts whose `ContractLinkEvidence` takes the `.blake3` branch
(linking `digestEq`, `hashLeaf33`, `hashNode65`, and `blake3Words` to Ix's certified
`Aiur.Library.Blake3` and `IxCCAiur.BytesPrimSpec` chips via `CompressionIntrinsics` and
`BytesPrimLink`):

1. **Certified Library Contract Extraction (`blake3Evidence_contracts`)**:
   Extracts `Blake3Spec.Blake3Contracts`, `BytesPrimSpec.BytesPrimContracts`, and
   `CompressionIntrinsics.checkCompressionWorld` directly from `ContractLinkEvidence.blake3`
   (`BytesPrimLink.checkBytesPrimLinkedWorld_sound`, `Blake3Spec.Blake3Contracts.ofCheckGoldilocks`,
   `BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks`).
2. **Bound Lowered World Construction (`boundLoweredWorld_of_blake3Evidence`)**:
   Assembles `BoundLink.BoundLoweredWorld` directly from `TypedWorld.checkTypedWorld`,
   `LinkPasses.checkRunSub`, and `BoundLink.checkHelpersNoUserCalls`.
3. **Deterministic Trace-to-Kernel Soundness (`blake3Contract_nat_trace_sound_*`,
   `blake3Contract_enum_trace_sound_*`)**:
   Lifts accepted base-field batch traces (`KeyBridge.accepted_of_fieldPlainBase`) through
   `BigNatChainBridge.typed_entry_backward_sound_bound` (parameterized by clean `BoundSound`
   hypotheses on the linked BLAKE3 prelude chips) to `GroundCompose.GroundedFrontWitness`,
   `StrongModelDenotesEq` / `StrongModelDenotesEqVSet`, and exact kernel `DefEq` equality
   for both `Nat^k → Nat` and `Nat^k → Enum` ABIs.
4. **Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness (`blake3Contract_nat_vk_soundness_*`,
   `blake3Contract_enum_vk_soundness_*`)**:
   Bundles `ContractBindingFacts`, `Blake3Spec.Blake3Contracts`, `BytesPrimSpec.BytesPrimContracts`,
   and CertiFRI's tight ~124-bit Byte-ROM soundness bounds (both fixed-table and table-free keys)
   in concrete `Ix.Kernel.VSet.{u}`.

Strictly 0/0 TCB-clean (zero direct or transitive `IxVM_A` imports under
`Scripts/CheckTcbDisjointness.lean` Fence 2c). Zero `sorry`, zero custom `axiom`,
zero `native_decide`, zero `bv_decide`. Every theorem depends strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace IxCC.AiurBackend.SmartContract.Blake3Soundness

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned Encoding
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge (certBytecodeOf)
open Ix.Cert.IxVMBridge (batchClaimsFp callableIndexFast callableIndexFast_eq)
open IxCC.AiurBackend.SmartContract
open IxCC.AiurBackend.SmartContract.KeyBridge
open IxCC.AiurBackend.SmartContract.ProbSoundness
open IxCC.AiurBackend.SmartContract.Soundness
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

universe u w

/-! ## 1. Certified BLAKE3 & BytesPrim Library Contracts + `BoundLoweredWorld` -/

/-- Convenience hypothesis predicate packaging the `BoundLink.BoundSound` obligations for every
linked `(fid, chip)` pair in `boundFids` over a prepared world. -/
def Blake3ChipsBoundSound (fir : IxCC.Fir.Program) (shapeCert : IxCC.Fir.Shape.ShapeCert)
    (world : World Fp) (boundFids : List (IxCC.Fir.FunId × String)) : Prop :=
  ∀ g chip, (g, chip) ∈ boundFids → BoundLink.BoundSound fir shapeCert world g chip

/-- Extract `Blake3Spec.Blake3Contracts`, `BytesPrimSpec.BytesPrimContracts`, and the
`BytesPrimLink.checkBytesPrimLinkedWorld_sound` bundle directly from `.blake3` link evidence. -/
theorem blake3Evidence_contracts
    {lpOrig lpLinked : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program Fp}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = lpOrig.tier}
    {hExportRepsEq : lpLinked.exportReps = lpOrig.exportReps}
    {hProg : moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub lpOrig lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls prepared.environment.source = true}
    (_hEv : ContractLinkEvidence.blake3 lpLinked boundFids hTierEq hExportRepsEq hProg
      hTypedWorld hBytesPrimLinked hBytesPrimWorld hBlake3World hRunSub hHelpersClosed =
      ContractLinkEvidence.blake3 lpLinked boundFids hTierEq hExportRepsEq hProg
      hTypedWorld hBytesPrimLinked hBytesPrimWorld hBlake3World hRunSub hHelpersClosed) :
    Blake3Spec.Blake3Contracts prepared.environment.source.world ∧
    BytesPrimSpec.BytesPrimContracts prepared.environment.source.world ∧
    CompressionIntrinsics.checkCompressionWorld prepared.environment.source lpLinked none = true := by
  have hLink := BytesPrimLink.checkBytesPrimLinkedWorld_sound
    TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible hBytesPrimLinked
  exact ⟨Blake3Spec.Blake3Contracts.ofCheckGoldilocks hBlake3World,
    BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks hBytesPrimWorld,
    hLink.1⟩

private theorem qualified_inj {a b : String} (h : Lower.qualified a = Lower.qualified b) :
    a = b := by
  unfold Lower.qualified at h
  have hList : (Lower.moduleName ++ "::" ++ a).toList = (Lower.moduleName ++ "::" ++ b).toList :=
    congrArg String.toList h
  simp only [String.toList_append] at hList
  have hTail := List.append_cancel_left hList
  exact String.ofList_toList (s := a) ▸ String.ofList_toList (s := b) ▸ congrArg String.ofList hTail

private theorem isUnboundFnName_of_isBoundFunQName_false {boundFids : List IxCC.Fir.FunId}
    {nm : String} (h : BoundLink.isBoundFunQName boundFids (Lower.qualified nm) = false) :
    BigNatWholeProof.isUnboundFnName boundFids nm := by
  intro fid hfid
  unfold BoundLink.isBoundFunQName at h
  simp only [List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at h
  have hpair := h fid hfid
  exact ⟨fun heq => hpair.1 (congrArg Lower.qualified heq),
    fun heq => hpair.2 (congrArg Lower.qualified heq)⟩

/-- Construct a `BoundLink.BoundLoweredWorld` for `lpOrig` over `prepared.environment.source.world`
directly from the executable checks recorded in `ContractLinkEvidence.blake3`. -/
theorem boundLoweredWorld_of_blake3Checks
    {fir : IxCC.Fir.Program} {shapeCert : IxCC.Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule}
    {lpOrig lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {s : Aiur.Generic.Source Fp}
    (hLower : TypedLower.lowerProgram fir shapeCert sched = .ok lpOrig)
    (hTierEq : lpLinked.tier = lpOrig.tier)
    (hTypedWorld : TypedWorld.checkTypedWorld s lpLinked = true)
    (hRunSub : LinkPasses.checkRunSub lpOrig lpLinked (boundFids.map Prod.fst) = true)
    (hHelpersClosed : BoundLink.checkHelpersNoUserCalls s = true) :
    BoundLink.BoundLoweredWorld fir shapeCert sched lpOrig boundFids s.world := by
  unfold TypedWorld.checkTypedWorld at hTypedWorld
  simp only [Bool.and_eq_true] at hTypedWorld
  obtain ⟨htables, hfuncs⟩ := hTypedWorld
  have hall : ∀ g ∈ lpLinked.program.functions, World.checkFunction s g = true :=
    List.all_eq_true.mp hfuncs
  have hSub := LinkPasses.runSub_of_checkRunSub hRunSub
  refine ⟨hLower, ?_, ?_, ?_, ?_, BoundLink.helpersClosed_of_check hHelpersClosed⟩
  · intro hne
    rw [hTierEq] at htables
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact TypedGadgets.byteCheckSpec_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact (TypedWorld.u32Contracts_of_check
        TypedGadgets.fieldCompatible64_goldilocks.toU32Compatible htables.1 htables.2).u8_from_fields
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (IxCC.AiurBackend.World.u64LibraryWorld_of_check s
          (IxCC.AiurBackend.World.u8TablesMatch_of_check htables.1.1) htables.2)
  · intro hu64
    rw [hTierEq, hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact IxCC.AiurBackend.Gadgets.U64Contracts.ofLibraryWorld
      (IxCC.AiurBackend.World.u64LibraryWorld_of_check s
        (IxCC.AiurBackend.World.u8TablesMatch_of_check htables.1.1) htables.2)
      TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
  · intro hu64
    rw [hTierEq, hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact TypedWorld.u32Contracts_of_check
      TypedGadgets.fieldCompatible64_goldilocks.toU32Compatible htables.1.1 htables.1.2
  · intro g hg hunb
    have hgLinked : g ∈ lpLinked.program.functions :=
      hSub g hg (isUnboundFnName_of_isBoundFunQName_false hunb)
    obtain ⟨f, hfind, htp, hparams, hbody⟩ :=
      IxCC.AiurBackend.World.checkFunction_sound (hall g hgLinked)
    have hnoDollar : (Lower.qualified g.name).toList.head? ≠ some '$' := by
      simp [Lower.qualified, Lower.moduleName]
    have hwf := IxCC.AiurBackend.Gadgets.worldHasFn_of_findFunction? s hnoDollar hfind htp
    rwa [hparams, hbody] at hwf

/-! ## 2. Bound-Chip `Claim.Accepted` → Kernel `SameDenotation` Bridges -/

private theorem bound_accepted_source_backward
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : TypedLower.LoweredProgram} {boundFids : List (IxCC.Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (blw : BoundLink.BoundLoweredWorld f.fir cert sched lpOrig boundFids prepared.environment.source.world)
    (hBound : Blake3ChipsBoundSound f.fir cert prepared.environment.source.world boundFids)
    (hnc : TypedBackward.natCoreProgram f.fir cert = true)
    {i : Nat} {g : IxCC.Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {args : List (SourceValue Fp)} {result : Aiur.Value Fp}
    (acc : Claim.Accepted prepared i args result) :
    ∃ (value : SourceValue Fp) (heap : Heap Fp) (rom : Aiur.ROM Fp) (ns : List Nat) (w : IxCC.Fir.Val),
      (∀ n ∈ ns, n < Lower.natLimit) ∧
      args = ns.map (fun n => .field (n : Fp)) ∧
      lpOrig.exportReps[i]? = some (TypedRep.repOf f.fir cert (TypedRep.scanFeatures f.fir) (cert.fn g).ret) ∧
      TypedBackward.TVR f.fir cert (TypedRep.scanFeatures f.fir) heap
        (TypedRep.repOf f.fir cert (TypedRep.scanFeatures f.fir) (cert.fn g).ret) w value ∧
      Aiur.Represents rom heap value result ∧
      (f.Covered c (i, ns) →
        (∃ k v, IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram) (i, ns) k = .ok v ∧
            IxCC.Sem.Lang.ObsEq (S := IxCC.Lam.Erase.Proof.CheckedProgram) (T := IxCC.Fir.Program) v w) ∨
          ∃ k, IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram) (i, ns) k = .stuck) := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound, checked,
    arguments, decoded⟩ := acc
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound compiled physical certified bits plan activated
      selected valid signed rooted outside bound Aiur.Optimized.Depth.goldilocks_characteristic
      checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  obtain ⟨ns, k, w, hns, hargs, hrun, hrepGet, htvr⟩ :=
    BigNatChainBridge.typed_entry_backward_sound_bound
      TypedGadgets.fieldCompatible64_goldilocks blw hBound hnc hexp hevalFn
  exact ⟨value, heap, _, ns, w, hns, hargs, hrepGet, htvr, hrep,
    fun hcov => Compose.source_of_fir_run hf hexp hrun hcov⟩

private theorem bound_accepted_nat_sameDenotation
    {k : IxCC.Src.KernelFront.Kernel}
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : TypedLower.LoweredProgram} {boundFids : List (IxCC.Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (blw : BoundLink.BoundLoweredWorld f.fir cert sched lpOrig boundFids prepared.environment.source.world)
    (hBound : Blake3ChipsBoundSound f.fir cert prepared.environment.source.world boundFids)
    (hnc : TypedBackward.natCoreProgram f.fir cert = true)
    {g : IxCC.Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : TypedRep.Rep} (hret : lpOrig.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {shapes : IxCC.SrcShape.Cert} {target : IxCC.Ixon.Address} {root : IxCC.Src.CId}
    {abi : IxCC.Correct.Abi}
    (hgs : GroundCompose.groundShapeCheckFir k f c shapes target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List Fp} {y : Fp} (hlen : as.length = abi.arity)
    (acc : Claim.Accepted prepared 0 (as.map Value.field) (.field y)) :
    IxCC.Correct.keyOf k.acc target = some (IxCC.Correct.keyMap k.rd root) ∧
    IxCC.Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE y.val) := by
  obtain ⟨hg, hshape0⟩ := GroundCompose.groundShapeCheckFir_nat_spec hgs hnat
  obtain ⟨root', res, hroot', hres, hkeyR, hparams, hG, -⟩ := GroundCompose.groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hshape : Progress.checkShapeCanonNat f.src shapes 0 as.length = true := by
    rwa [hlen]
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hnatOk := Progress.natRootOk_of_checkShapeCanonNat hshape
  unfold IxCC.SrcShape.natRootOk at hnatOk
  rw [hroot0] at hnatOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnatOk
  have hresNat : IxCC.Correct.resTy f.src root' = some .nat :=
    GroundCompose.resTy_nat_of_resultTy hnatOk.2
  rw [hresNat] at hres
  cases hres
  have harity : (as.map ZMod.val).length = IxCC.Correct.arityOf f.src root' := by
    rw [List.length_map, hlen]
    simp [IxCC.Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (GroundCompose.exactDeclared_of_arity hroot harity)
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    bound_accepted_source_backward hf prepared blw hBound hnc hexp acc
  have hretEq : TypedRep.repOf f.fir cert (TypedRep.scanFeatures f.fir) (cert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := Claim.vals_of_fields hns hargs
  rw [hvals] at hcov
  obtain ⟨n, hn, rfl, hy⟩ := TypedClaim.result_fieldNat hfn htvr hrep
  have hval : y.val = n := by rw [← hy]; exact Claim.val_natCast_lt hn
  have hNever : Compose.NeverStuck ⟨f.src, f.checked⟩ (0, ns) := by
    rw [← hvals]
    exact Progress.neverStuck_of_checkShape
      (by rw [List.length_map]; exact Progress.checkShape_of_checkShapeCanonNat hshape)
  have hRunObs : ∃ kSrc val,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram) (0, ns) kSrc = .ok val ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) val = some (.nat y.val) := by
    rcases hsrc hcov with ⟨kSrc, val, hrun, hobs⟩ | ⟨kStuck, hstuck⟩
    · exact ⟨kSrc, val, hrun, by rw [hval]; exact hobs.trans (Claim.obs_nat n)⟩
    · exact absurd hstuck (hNever kStuck)
  obtain ⟨kSrc, val, hrun, hobs⟩ := hRunObs
  rw [← hvals] at hrun
  obtain ⟨v, hsrcOk, rfl⟩ := IxCC.Correct.srcRun_ok hroot hrun
  obtain ⟨n', rfl⟩ := Progress.canonNat_of_checkShapeCanonNat hroot0
    (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrcOk
  have hlitObs : IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, IxCC.Src.Value.lit n') :
        IxCC.Sem.Lang.Val IxCC.Lam.Erase.Proof.CheckedProgram) = some (.nat n') := rfl
  rw [hlitObs, Option.some.injEq] at hobs
  have hnEq : n' = y.val := by cases hobs; rfl
  rw [hnEq] at hsrcOk
  rw [← harity] at hG
  refine ⟨hkeyR, fun V _ M φ ρ => ?_⟩
  exact hG.same M hsrcOk ⟨y.val, rfl⟩ φ ρ

private theorem bound_accepted_enum_sameDenotation
    {k : IxCC.Src.KernelFront.Kernel}
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : TypedLower.LoweredProgram} {boundFids : List (IxCC.Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared moduleProg)
    (blw : BoundLink.BoundLoweredWorld f.fir cert sched lpOrig boundFids prepared.environment.source.world)
    (hBound : Blake3ChipsBoundSound f.fir cert prepared.environment.source.world boundFids)
    (hnc : TypedBackward.natCoreProgram f.fir cert = true)
    {g : IxCC.Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {ind : IxCC.Src.CId} (hret : lpOrig.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : IxCC.Lam.CtorInfo} {cid : IxCC.Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {shapes : IxCC.SrcShape.Cert} {target : IxCC.Ixon.Address} {root D : IxCC.Src.CId}
    {abi : IxCC.Correct.Abi}
    (hgs : GroundCompose.groundShapeCheckFir k f c shapes target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hresD : IxCC.Correct.resTy f.src root = some (.enum D))
    {as : List Fp} (hlen : as.length = abi.arity)
    (acc : Claim.Accepted prepared 0 (as.map Value.field)
      (.construct (TypedRep.enumQName ind) (Lower.ctorNameOf idx entry.key) [])) :
    IxCC.Correct.keyOf k.acc target = some (IxCC.Correct.keyMap k.rd root) ∧
    IxCC.Correct.keyOf k.acc (f.src.addr cid) = some (IxCC.Correct.keyMap k.rd cid) ∧
    IxCC.Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
      (.const (IxCC.Correct.keyMap k.rd cid) []) := by
  obtain ⟨hg, hshape0, hnoa⟩ := GroundCompose.groundShapeCheckFir_enum_spec hgs hroot hresD
  obtain ⟨root', res, hroot', hres, hkeyR, hparams, hG, hRes⟩ := GroundCompose.groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hshape : Progress.checkShapeCanonEnum f.src shapes 0 as.length D = true := by
    rwa [hlen]
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  rw [hresD] at hres
  cases hres
  have harity : (as.map ZMod.val).length = IxCC.Correct.arityOf f.src root' := by
    rw [List.length_map, hlen]
    simp [IxCC.Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (GroundCompose.exactDeclared_of_arity hroot harity)
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    bound_accepted_source_backward hf prepared blw hBound hnc hexp acc
  have hretEq : TypedRep.repOf f.fir cert (TypedRep.scanFeatures f.fir) (cert.fn g).ret = .enum ind := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := Claim.vals_of_fields hns hargs
  rw [hvals] at hcov
  have hnd := blw.toMaskWorld.ctors_names_nodup
  obtain ⟨ctorVal, rfl, hCtorKey⟩ := TypedClaim.result_typed_enum hnd hget htvr hrep
  have hNever : Compose.NeverStuck ⟨f.src, f.checked⟩ (0, ns) := by
    rw [← hvals]
    exact Progress.neverStuck_of_checkShape
      (by rw [List.length_map]; exact Progress.checkShape_of_checkShapeCanonEnum hshape)
  have hObsFir : IxCC.Sem.Lang.obs (S := IxCC.Fir.Program) (IxCC.Fir.Val.ctor ctorVal []) =
      some (.ctor cid []) := by
    show IxCC.Fir.obsV (IxCC.Fir.Val.ctor ctorVal []) = some (.ctor cid [])
    simp [IxCC.Fir.obsV, IxCC.Fir.obsList, hCtorKey, hkey]
  have hRunObs : ∃ kSrc val,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram) (0, ns) kSrc = .ok val ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) val = some (.ctor cid []) := by
    rcases hsrc hcov with ⟨kSrc, val, hrun, hobs⟩ | ⟨kStuck, hstuck⟩
    · exact ⟨kSrc, val, hrun, hobs.trans hObsFir⟩
    · exact absurd hstuck (hNever kStuck)
  obtain ⟨kSrc, val, hrun, hobs⟩ := hRunObs
  rw [← hvals] at hrun
  obtain ⟨v, hsrcOk, rfl⟩ := IxCC.Correct.srcRun_ok hroot hrun
  obtain ⟨ctor, ls, s, lv, i', ty, rfl, hd⟩ :=
    Progress.canonEnum_of_checkShapeCanonEnum hroot0
      (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrcOk
  have hdI : (IxCC.Lam.Erase.Input.ofProgram f.src f.checked).decl? ctor =
      some (.ctor s lv D i' 0 0 ty) := hd
  have halias : (IxCC.Lam.Erase.Input.ofProgram f.src f.checked).alias ctor = cid :=
    GroundCompose.obsOf_con_nil_eq_ctor hdI hobs
  have hctorEq : ctor = cid := by
    rw [← halias]
    exact (GroundCompose.enumNoAliasB_sound hnoa hd).symm
  subst hctorEq
  obtain ⟨addrs, -, -, hall⟩ := hRes
  obtain ⟨-, t, -, -, hkCtor⟩ := hall ctor s lv i' ty hd
  rw [← harity] at hG
  refine ⟨hkeyR, hkCtor, fun V _ M φ ρ => ?_⟩
  exact hG.same M hsrcOk ⟨ctor, ls, [], s, lv, i', ty, rfl, hd⟩ φ ρ

private theorem natAbiWitness_extract_b3 {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (hNat : core.gf.correctAbi.result = .nat) :
    core.gf.correctAbi.arity = core.abiWitness.arity ∧
    core.retRep.isFieldNat = true ∧
    KeyBridge.rootChecksScalarNatB core.cert
      (FormalKey.callableIndexOf (certBytecodeOf core.cert core.ex))
      core.entryIdx core.abiWitness.arity = true := by
  cases hw : core.abiWitness with
  | nat arity hArity _ hRetNat hRootCheck =>
    rw [callableIndexFast_eq] at hRootCheck
    exact ⟨hArity, hRetNat, hRootCheck⟩
  | «enum» _ _ ind hResEnum _ _ _ _ =>
    exfalso
    obtain ⟨_, hshape⟩ := GroundCompose.groundShapeCheckFir_nat_spec core.gf.hGroundShape hNat
    have hnat := Progress.natRootOk_of_checkShapeCanonNat hshape
    unfold IxCC.SrcShape.natRootOk at hnat
    have hroot0 : core.gf.front.levels.src.roots[0]? =
        some (core.gf.targetAddr, core.gf.rootCid) := by
      rw [← List.head?_eq_getElem?]
      exact core.gf.hRootHead
    rw [hroot0] at hnat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
    have hresNat := GroundCompose.resTy_nat_of_resultTy hnat.2
    rw [hresNat] at hResEnum
    cases hResEnum

/-! ## 3. Deterministic Trace-to-Kernel Soundness for BLAKE3-Linked `CertifiedContract`s -/

section DeterministicBlake3

/-- **Deterministic trace-to-kernel soundness on a BLAKE3-linked `CertifiedContract`
(`Nat^k → Nat`, arbitrary set-theoretic model `V`)**: derives `GroundedFrontWitness`,
`Blake3Spec.Blake3Contracts`, `BytesPrimSpec.BytesPrimContracts`, and `StrongModelDenotesEq`
under `Blake3ChipsBoundSound` on the linked BLAKE3 prelude chips. -/
theorem blake3Contract_nat_trace_sound_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = c.core.lp.tier}
    {hExportRepsEq : lpLinked.exportReps = c.core.lp.exportReps}
    {hProg : c.core.moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld c.core.prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld c.core.prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World c.core.prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub c.core.lp lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls c.core.prepared.environment.source = true}
    (_hBlake3 : c.core.linkEvidence =
      .blake3 lpLinked boundFids hTierEq hExportRepsEq hProg hTypedWorld hBytesPrimLinked
        hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
    (hBound : Blake3ChipsBoundSound c.core.gf.front.levels.fir c.core.shapeCert
      c.core.prepared.environment.source.world boundFids)
    (hNat : c.core.gf.correctAbi.result = .nat)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = c.binding.arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf c.core.entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{w} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      Blake3Spec.Blake3Contracts c.core.prepared.environment.source.world ∧
      BytesPrimSpec.BytesPrimContracts c.core.prepared.environment.source.world ∧
      StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  clear _hBlake3
  have ⟨hArity, hRetNat, hRootCheck⟩ := natAbiWitness_extract_b3 c.core hNat
  have hB3C := Blake3Spec.Blake3Contracts.ofCheckGoldilocks hBlake3World
  have hBPC := BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks hBytesPrimWorld
  have blw := boundLoweredWorld_of_blake3Checks c.core.hLower hTierEq hTypedWorld hRunSub
    hHelpersClosed
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  obtain ⟨-, L, -⟩ :=
    contractProgramLink_of_formalKey hBuild hEx hKey hSys (rootFactsScalarNat_of_checks hRootCheck)
  have hacc : Claim.Accepted prepared 0 (p.1.1.map Value.field) (.field p.2) :=
    accepted_of_fieldPlainBase prepared hSelected hEntries hEntryStr L h hmsg hrows hheights htwo
      hlk hclaims
  obtain ⟨-, hsame⟩ := bound_accepted_nat_sameDenotation.{w} gf.hRunFir prepared blw hBound hNatCore
    hExport0 hRetRep hRetNat gf.hGroundShape hNat gf.hRootHead (p.1.2.trans hArity.symm) hacc
  obtain ⟨sm⟩ := GroundCompose.acceptedEnv_strongModel V gf.front.input.kernel.acc
  exact ⟨GroundCompose.groundedFrontWitness_of_checks.{w} gf.hAccept gf.hReading gf.hCanonRel
      gf.hRunFir,
    hB3C, hBPC, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `blake3Contract_nat_trace_sound_model`. -/
theorem blake3Contract_nat_trace_sound_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = c.core.lp.tier}
    {hExportRepsEq : lpLinked.exportReps = c.core.lp.exportReps}
    {hProg : c.core.moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld c.core.prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld c.core.prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World c.core.prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub c.core.lp lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls c.core.prepared.environment.source = true}
    (hBlake3 : c.core.linkEvidence =
      .blake3 lpLinked boundFids hTierEq hExportRepsEq hProg hTypedWorld hBytesPrimLinked
        hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
    (hBound : Blake3ChipsBoundSound c.core.gf.front.levels.fir c.core.shapeCert
      c.core.prepared.environment.source.world boundFids)
    (hNat : c.core.gf.correctAbi.result = .nat)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = c.binding.arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf c.core.entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{u + 1} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      Blake3Spec.Blake3Contracts c.core.prepared.environment.source.world ∧
      BytesPrimSpec.BytesPrimContracts c.core.prepared.environment.source.world ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact blake3Contract_nat_trace_sound_model Ix.Kernel.VSet.{u} c hBlake3 hBound hNat h hmsg
    hrows hheights htwo hlk hclaims

/-- **Deterministic trace-to-kernel soundness on a BLAKE3-linked `CertifiedContract`
(`Nat^k → Enum`, arbitrary set-theoretic model `V`)**. -/
theorem blake3Contract_enum_trace_sound_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = c.core.lp.tier}
    {hExportRepsEq : lpLinked.exportReps = c.core.lp.exportReps}
    {hProg : c.core.moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld c.core.prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld c.core.prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World c.core.prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub c.core.lp lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls c.core.prepared.environment.source = true}
    (_hBlake3 : c.core.linkEvidence =
      .blake3 lpLinked boundFids hTierEq hExportRepsEq hProg hTypedWorld hBytesPrimLinked
        hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
    (hBound : Blake3ChipsBoundSound c.core.gf.front.levels.fir c.core.shapeCert
      c.core.prepared.environment.source.world boundFids)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (_hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf c.core.entryIdx (p.1.1 ++ enumTagWords ctors.ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{w} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      Blake3Spec.Blake3Contracts c.core.prepared.environment.source.world ∧
      BytesPrimSpec.BytesPrimContracts c.core.prepared.environment.source.world ∧
      StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd (ctors.cidAt p.2)) []) := by
  clear _hBlake3 _hEnum
  rw [callableIndexFast_eq] at hRootCheck
  have hB3C := Blake3Spec.Blake3Contracts.ofCheckGoldilocks hBlake3World
  have hBPC := BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks hBytesPrimWorld
  have blw := boundLoweredWorld_of_blake3Checks c.core.hLower hTierEq hTypedWorld hRunSub
    hHelpersClosed
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  rw [hRetEnum] at hRetRep
  obtain ⟨-, L, -⟩ :=
    contractProgramLink_of_formalKey hBuild hEx hKey hSys (rootFactsScalarEnum_of_checks hRootCheck)
  have hacc : Claim.Accepted prepared 0 (p.1.1.map Value.field)
      (.construct (TypedRep.enumQName ind) ctors.ctorNames[p.2.1] []) :=
    accepted_of_fieldPlainBase prepared hSelected hEntries hEntryStr L h hmsg hrows hheights htwo
      hlk hclaims
  obtain ⟨idx, entry, hget, hkeyC, hnm⟩ := (EnumCtorBinding.toMapping ctors) p.2
  rw [hnm] at hacc
  obtain ⟨-, -, hsame⟩ := bound_accepted_enum_sameDenotation.{w} gf.hRunFir prepared blw hBound
    hNatCore hExport0 hRetRep hget hkeyC gf.hGroundShape gf.hRootHead hResEnum
    (p.1.2.trans hArity.symm) hacc
  obtain ⟨sm⟩ := GroundCompose.acceptedEnv_strongModel V gf.front.input.kernel.acc
  exact ⟨GroundCompose.groundedFrontWitness_of_checks.{w} gf.hAccept gf.hReading gf.hCanonRel
      gf.hRunFir,
    hB3C, hBPC, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `blake3Contract_enum_trace_sound_model`. -/
theorem blake3Contract_enum_trace_sound_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = c.core.lp.tier}
    {hExportRepsEq : lpLinked.exportReps = c.core.lp.exportReps}
    {hProg : c.core.moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld c.core.prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld c.core.prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World c.core.prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub c.core.lp lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls c.core.prepared.environment.source = true}
    (hBlake3 : c.core.linkEvidence =
      .blake3 lpLinked boundFids hTierEq hExportRepsEq hProg hTypedWorld hBytesPrimLinked
        hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
    (hBound : Blake3ChipsBoundSound c.core.gf.front.levels.fir c.core.shapeCert
      c.core.prepared.environment.source.world boundFids)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf c.core.entryIdx (p.1.1 ++ enumTagWords ctors.ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{u + 1} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      Blake3Spec.Blake3Contracts c.core.prepared.environment.source.world ∧
      BytesPrimSpec.BytesPrimContracts c.core.prepared.environment.source.world ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd (ctors.cidAt p.2)) []) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact blake3Contract_enum_trace_sound_model Ix.Kernel.VSet.{u} c hBlake3 hBound hEnum h hmsg
    hrows hheights htwo hlk hclaims

end DeterministicBlake3

/-! ## 4. Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness for BLAKE3-Linked Contracts -/

section ProbabilisticBlake3

/-- **Probabilistic ~124-bit CertiFRI Byte-ROM soundness for BLAKE3-linked `Nat^k → Nat`
`CertifiedContract`s (fixed-table keys, concrete `Ix.Kernel.VSet.{u}`)**: bundles
`ContractBindingFacts`, `Blake3Spec.Blake3Contracts`, `BytesPrimSpec.BytesPrimContracts`,
key verification equivalence, and CertiFRI's tight Byte-ROM soundness bound. -/
theorem blake3Contract_nat_vk_soundness_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = c.core.lp.tier}
    {hExportRepsEq : lpLinked.exportReps = c.core.lp.exportReps}
    {hProg : c.core.moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld c.core.prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld c.core.prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World c.core.prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub c.core.lp lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls c.core.prepared.environment.source = true}
    (hBlake3 : c.core.linkEvidence =
      .blake3 lpLinked boundFids hTierEq hExportRepsEq hProg hTypedWorld hBytesPrimLinked
        hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
    (hBound : Blake3ChipsBoundSound c.core.gf.front.levels.fir c.core.shapeCert
      c.core.prepared.environment.source.world boundFids)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (hfix : Pinned.noFixedOk c.core.key = false)
    (s₀ : Digest) :
    ContractBindingFacts.{u + 1} src declName opts c ∧
    Blake3Spec.Blake3Contracts c.core.prepared.environment.source.world ∧
    BytesPrimSpec.BytesPrimContracts c.core.prepared.environment.source.world ∧
    let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
          (encodeKey (keyWith c.core.key d)) claimsBytes
          (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor c.core.entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2])
                (output out.1.2).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1.2).2.val))
            (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  have hBind := certifiedContract_bindingFacts.{u + 1} c
  have hB3C := Blake3Spec.Blake3Contracts.ofCheckGoldilocks hBlake3World
  have hBPC := BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks hBytesPrimWorld
  obtain ⟨hkey, hbase, hplain, hbl, hqn, hqpow⟩ := contractKeySafetyOk_spec c.core.hKeySafe
  obtain ⟨-, -, -, hwire, hdec, _, -, -, -, hmode⟩ :=
    formalKeyOfCertOfAny_ok c.core.hKey c.core.hSys
  have hTeq : contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex) =
      FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables := by
    simp [contractFixedTrace, hfix, CertifiedContractCore.fixedSource]
  rcases hmode with ⟨-, hroot, hTok⟩ | ⟨hnf, -, -⟩
  · obtain ⟨hkd, -, -, -, verifyM, hcomp, hbound⟩ :=
      Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix
        c.core.hSys hTok hroot hbl hqn hqpow s₀
    have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith c.core.hSys hroot
    have hfam : Pinned.familySystem c.core.key = some (c.core.sys.withFixedCommit default) := by
      simp [Pinned.familySystem, hfix, Pinned.templateKey_eq, hsysT]
    have hbase' := hbase
    simp only [Pinned.keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase'
    obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase'
    have hdecK : ∀ d, decodeKey (encodeKey (keyWith c.core.key d)) = some (keyWith c.core.key d) :=
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hwire)
        (by simpa [Pinned.templateKey_eq] using hckT)
    have hfixed : c.core.sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
    refine ⟨hBind, hB3C, hBPC,
      fun d cbs pbs mld h =>
        verifyBatchBytes_policy_pinnedOf_keyWith hkey hbase hfix c.core.hSys hroot d cbs pbs mld h,
      by dsimp only [CertifiedContractCore.fixedSource]; rw [hkd, c.core.hVkBytes],
      verifyM, hcomp, fun A adv Q W hQ hW output pubOf => ?_⟩
    refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW output)
    obtain ⟨⟨G, hG, hacc⟩, hpol, hcl, hnot⟩ := hE
    refine ⟨⟨G, hG, hacc⟩, fun hStmt => ?_⟩
    obtain ⟨hmsg, hrows, hheights, htwo, hlk, hclaimsFn⟩ :=
      factsOf_accepted_fixed c.core.hSys hroot hdecK hfixed hacc hpol
    have hStmt' : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
        (contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
        Goldilocks.toZMod (Pinned.aiurProfile c.core.key).bounds
        (pinnedBatchOf (output out.1.2).2.2).batch.preamble := by
      dsimp only [CertifiedContractCore.fixedSource] at hTeq
      rwa [hTeq]
    exact hnot (blake3Contract_nat_trace_sound_VSet hΩ c hBlake3 hBound hNat hStmt' hmsg hrows
      hheights htwo hlk (hclaimsFn _ _ hcl)).2.2.2
  · rw [hnf] at hfix
    cases hfix

/-- **Probabilistic ~124-bit CertiFRI Byte-ROM soundness for BLAKE3-linked `Nat^k → Enum`
`CertifiedContract`s (fixed-table keys, concrete `Ix.Kernel.VSet.{u}`)**: bundles
`ContractBindingFacts`, `Blake3Spec.Blake3Contracts`, `BytesPrimSpec.BytesPrimContracts`,
key verification equivalence, and CertiFRI's tight Byte-ROM soundness bound. -/
theorem blake3Contract_enum_vk_soundness_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    {lpLinked : TypedLower.LoweredProgram}
    {boundFids : List (IxCC.Fir.FunId × String)}
    {hTierEq : lpLinked.tier = c.core.lp.tier}
    {hExportRepsEq : lpLinked.exportReps = c.core.lp.exportReps}
    {hProg : c.core.moduleProg =
      BytesPrimLink.linkedProgramWithBytesPrim Fp { linkBlake3 := true } lpLinked true}
    {hTypedWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source lpLinked = true}
    {hBytesPrimLinked :
      BytesPrimLink.checkBytesPrimLinkedWorld c.core.prepared.environment.source lpLinked none = true}
    {hBytesPrimWorld : BytesPrimSpec.checkBytesPrimWorld c.core.prepared.environment.source = true}
    {hBlake3World : Blake3Spec.checkBlake3World c.core.prepared.environment.source = true}
    {hRunSub : LinkPasses.checkRunSub c.core.lp lpLinked (boundFids.map Prod.fst) = true}
    {hHelpersClosed : BoundLink.checkHelpersNoUserCalls c.core.prepared.environment.source = true}
    (hBlake3 : c.core.linkEvidence =
      .blake3 lpLinked boundFids hTierEq hExportRepsEq hProg hTypedWorld hBytesPrimLinked
        hBytesPrimWorld hBlake3World hRunSub hHelpersClosed)
    (hBound : Blake3ChipsBoundSound c.core.gf.front.levels.fir c.core.shapeCert
      c.core.prepared.environment.source.world boundFids)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (hfix : Pinned.noFixedOk c.core.key = false)
    (s₀ : Digest) :
    ContractBindingFacts.{u + 1} src declName opts c ∧
    Blake3Spec.Blake3Contracts c.core.prepared.environment.source.world ∧
    BytesPrimSpec.BytesPrimContracts c.core.prepared.environment.source.world ∧
    let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
          (encodeKey (keyWith c.core.key d)) claimsBytes
          (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor c.core.entryIdx
                ((pubOf out.1.2).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1.2).2.1)
                (output out.1.2).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                      (ctors.cidAt (pubOf out.1.2).2))
                    []))
            (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  have hBind := certifiedContract_bindingFacts.{u + 1} c
  have hB3C := Blake3Spec.Blake3Contracts.ofCheckGoldilocks hBlake3World
  have hBPC := BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks hBytesPrimWorld
  obtain ⟨hkey, hbase, hplain, hbl, hqn, hqpow⟩ := contractKeySafetyOk_spec c.core.hKeySafe
  obtain ⟨-, -, -, hwire, hdec, _, -, -, -, hmode⟩ :=
    formalKeyOfCertOfAny_ok c.core.hKey c.core.hSys
  have hTeq : contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex) =
      FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables := by
    simp [contractFixedTrace, hfix, CertifiedContractCore.fixedSource]
  rcases hmode with ⟨-, hroot, hTok⟩ | ⟨hnf, -, -⟩
  · obtain ⟨hkd, -, -, -, verifyM, hcomp, hbound⟩ :=
      Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix
        c.core.hSys hTok hroot hbl hqn hqpow s₀
    have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith c.core.hSys hroot
    have hfam : Pinned.familySystem c.core.key = some (c.core.sys.withFixedCommit default) := by
      simp [Pinned.familySystem, hfix, Pinned.templateKey_eq, hsysT]
    have hbase' := hbase
    simp only [Pinned.keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase'
    obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase'
    have hdecK : ∀ d, decodeKey (encodeKey (keyWith c.core.key d)) = some (keyWith c.core.key d) :=
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hwire)
        (by simpa [Pinned.templateKey_eq] using hckT)
    have hfixed : c.core.sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
    refine ⟨hBind, hB3C, hBPC,
      fun d cbs pbs mld h =>
        verifyBatchBytes_policy_pinnedOf_keyWith hkey hbase hfix c.core.hSys hroot d cbs pbs mld h,
      by dsimp only [CertifiedContractCore.fixedSource]; rw [hkd, c.core.hVkBytes],
      verifyM, hcomp, fun A adv Q W hQ hW output pubOf => ?_⟩
    refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW output)
    obtain ⟨⟨G, hG, hacc⟩, hpol, hcl, hnot⟩ := hE
    refine ⟨⟨G, hG, hacc⟩, fun hStmt => ?_⟩
    obtain ⟨hmsg, hrows, hheights, htwo, hlk, hclaimsFn⟩ :=
      factsOf_accepted_fixed c.core.hSys hroot hdecK hfixed hacc hpol
    have hStmt' : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
        (contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
        Goldilocks.toZMod (Pinned.aiurProfile c.core.key).bounds
        (pinnedBatchOf (output out.1.2).2.2).batch.preamble := by
      dsimp only [CertifiedContractCore.fixedSource] at hTeq
      rwa [hTeq]
    exact hnot (blake3Contract_enum_trace_sound_VSet hΩ c hBlake3 hBound hEnum hStmt' hmsg hrows
      hheights htwo hlk (hclaimsFn _ _ hcl)).2.2.2
  · rw [hnf] at hfix
    cases hfix

end ProbabilisticBlake3

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Evidence_contracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Evidence_contracts

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.boundLoweredWorld_of_blake3Checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms boundLoweredWorld_of_blake3Checks

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Contract_nat_trace_sound_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Contract_nat_trace_sound_model

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Contract_nat_trace_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Contract_nat_trace_sound_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Contract_enum_trace_sound_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Contract_enum_trace_sound_model

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Contract_enum_trace_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Contract_enum_trace_sound_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Contract_nat_vk_soundness_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Contract_nat_vk_soundness_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Blake3Soundness.blake3Contract_enum_vk_soundness_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3Contract_enum_vk_soundness_VSet

end IxCC.AiurBackend.SmartContract.Blake3Soundness
