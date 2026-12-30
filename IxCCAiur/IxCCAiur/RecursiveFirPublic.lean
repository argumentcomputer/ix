import IxCCAiur.RecursiveFirLayout
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.KernelPrimSpec

/-! # Checked public entry of the recursive verifier over FIR inputs -/

namespace IxCC.AiurBackend.RecursiveFirInput

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVRs bigFast paramBigReps)
open Fir (Program)
open Fir.Shape (ShapeCert ValsOk)

variable {F : Type} [Field F] [DecidableEq F]

/-- The structured lowerer strips scalar exports from the internal FIR and attaches a
new witness-facing entry. Keep the root index in the original export table. -/
def AcceptedFirCall (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (program : Generic.Program Nat) (world : World F)
    (i : Nat) (sys claim : SourceValue F) (h h' : Heap F) : Prop :=
  let internal := StructuredEntry.functionsOnly P
  ∃ (root : Fir.FunId) (fd : Fir.Fun) (layout : RecursiveEntry.Layout) (slot : CtorSlot) (b : BytesLayout)
    (ns nc : List Nat) (k c p : List UInt8) (args : List (SourceValue F)) (mid : Heap F),
    P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
    (BigNatWholeProof.retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
    RecursiveEntry.layout program root = .ok layout ∧ resolveLayouts internal cert root layout = some (slot,b) ∧
    Heap.Extends h mid ∧ k.length < 2 ^ 32 ∧ c.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
    PublicWords sys ns ∧ PublicWords claim nc ∧
    BTVRs internal cert plan (bigFast internal cert) mid
      (paramBigReps cert plan (bigFast internal cert) root fd)
      (encodeArgs internal slot b ns nc k c p) args ∧
    ValsOk cert TypedBackward.dummyEnc (cert.fn root).params (encodeArgs internal slot b ns nc k c p) ∧
    EvalFn world (Lower.qualified (Lower.funName root)) args mid (.field 1) h'

/-- All checks specific to the witness wrapper, its public alias, and the selected FIR layouts. -/
def publicEntryOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (i : Nat)
    (program : Generic.Program Nat) (s : Generic.Source F) (spec : CompressionIntrinsics.AliasSpec) : Bool :=
  let internal := StructuredEntry.functionsOnly P
  match P.exports[i]? with
  | none => false
  | some root =>
    match RecursiveEntry.layout program root with
    | .error _ => false
    | .ok d =>
      match resolveLayouts internal cert root d with
      | none => false
      | some (slot, b) => inputsOk internal cert plan root d slot b &&
        decide (root < internal.size ∧ (BigNatWholeProof.retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
          Lower.hasDoubleColon d.digest.enumName.toList = false ∧
          Lower.hasDoubleColon d.bytes.enumName.toList = false ∧
          Lower.hasDoubleColon (WitnessIO.streamToDataByteListName d.bytes).toList = false ∧
          spec.hasWrapper = true ∧ spec.entry = "MultiStark::verify_multi_stark_proof" ∧
          spec.targetEntry = Lower.qualified (Lower.entryName i) ∧ spec.assertOk = false) &&
        WitnessIO.checkStarkIOFunctions s && World.checkFunction s ParamsEntry.checkU32Fn &&
        World.checkFunction s (RecursiveEntry.byteConverter d) && World.checkFunction s (RecursiveEntry.bridge d root) &&
        World.checkFunction s (RecursiveEntry.wrapper i) && CompressionIntrinsics.checkAliasEntry s spec

theorem publicEntryOk_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    (field : Gadgets.FieldCompatible F) (kernel : KernelPrimSpec.KernelPrimContracts s.world)
    (io : WitnessIO.IxVMIOWorld s.world)
    (checked : publicEntryOk P cert plan i program s spec = true)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    AcceptedFirCall P cert plan program s.world i sys claim h h' := by
  let I := StructuredEntry.functionsOnly P
  cases ex : P.exports[i]? with
  | none => simp [publicEntryOk, ex] at checked
  | some root =>
    cases lay : RecursiveEntry.layout program root with
    | error e => simp [publicEntryOk, ex, lay] at checked
    | ok d =>
      cases desc : resolveLayouts I cert root d with
      | none => simp [publicEntryOk, ex, lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc] at checked
      | some ds =>
        rcases ds with ⟨slot,b⟩
        unfold publicEntryOk at checked
        dsimp only at checked
        rw [ex] at checked
        simp only [lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc, Bool.and_eq_true,
          decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨⟨⟨⟨hc, names⟩, stark⟩, w⟩, bfn⟩, br⟩, en⟩, ac⟩ := checked
        obtain ⟨size,ret,dn,bn,hn,wrapped,an,target,pass⟩ := names
        rw [← an] at ev
        have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped ac ev
        simp only [pass, Bool.false_eq_true, ite_false, target] at inner
        obtain ⟨k,c,p,sd,cd,vk,vc,vp,mid,hk32,hc32,hp32,ext,hs,hc',hk,hcs,hp,call⟩ :=
          RecursiveEntry.entry_calls_selected d root dn bn hn field kernel io stark w bfn br en sys claim inner
        cases selected : I.fun? root with
        | none => simp [inputsOk, selected] at hc
        | some fd =>
          obtain ⟨ns,nc,pubS,pubC,reps,vals⟩ := inputs_sound selected hc hs hc' hk hcs hp
          exact ⟨root,fd,d,slot,b,ns,nc,k,c,p,_,mid,ex,selected,size,ret,lay,desc,ext,hk32,hc32,hp32,pubS,pubC,reps,vals,call⟩

/-- For Goldilocks all remaining library premises are checks on the same prepared source. -/
theorem publicEntryOk_goldilocks {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {i : Nat} {program : Generic.Program Nat} {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    {spec : CompressionIntrinsics.AliasSpec}
    (checked : publicEntryOk P cert plan i program s spec = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (blake : Blake3Spec.checkBlake3World s = true) (io : WitnessIO.checkIxvmIOFunctions s = true)
    {sys claim : SourceValue Aiur.Library.U32.Goldilocks.F} {h h' : Heap Aiur.Library.U32.Goldilocks.F}
    (ev : EvalFn s.world "MultiStark::verify_multi_stark_proof" [sys,claim] h (.tuple []) h') :
    AcceptedFirCall P cert plan program s.world i sys claim h h' :=
  publicEntryOk_sound TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io) checked ev

/-- info: 'IxCC.AiurBackend.RecursiveFirInput.publicEntryOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms publicEntryOk_goldilocks

end IxCC.AiurBackend.RecursiveFirInput
