import IxCCAiur.AggrEnvelopeFirInput
import IxCCAiur.RecursiveFirFront
import IxCCAiur.KernelPrimSpec

/-! # Checked public entry of the aggregation envelope over FIR inputs -/

set_option autoImplicit false

namespace IxCC.AiurBackend.AggrEnvelopeFirPublic

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVRs bigFast paramBigReps retBigRep)
open Fir (Program)
open Fir.Shape (ShapeCert ValsOk)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords SourceCtors
  sourceLayoutOk srcDigest srcBytes ctorMatchesStructured structuredVal_con_of_matches)
open AggrStreamABI (Entry layoutFor functions readSlot
  envelopeFirInputsOk encodeEnvelopeArgs CheckedEnvelopeIngress
  envelope_alias_calls_selected EnvelopeAcceptedCall)

variable {F : Type} [Field F] [DecidableEq F]

/-- The structured lowerer strips scalar exports from the internal FIR and attaches a
new witness-facing aggregation envelope entry. Keep the root index in the original export table. -/
def AcceptedFirCall (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (program : Generic.Program Nat) (world : World F)
    (i : Nat) (allowed claim : SourceValue F) (h h' : Heap F) : Prop :=
  let internal := StructuredEntry.functionsOnly P
  ∃ (root : Fir.FunId) (fd : Fir.Fun) (d : AggrStreamABI.Layout) (slot : CtorSlot) (b : BytesLayout)
    (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F)
    (args : List (SourceValue F)) (readHeap mid : Heap F),
    P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
    (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
    layoutFor program root Entry.envelope.slots.length = .ok d ∧
    RecursiveFirInput.resolveLayouts internal cert root d.core = some (slot, b) ∧
    EvalFn world (Lower.qualified readSlot.name) [.field 0, .field 0] h raw readHeap ∧
    Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧ Heap.Extends readHeap mid ∧
    PublicWords allowed ns ∧ PublicWords claim nc ∧
    BTVRs internal cert plan (bigFast internal cert) mid
      (paramBigReps cert plan (bigFast internal cert) root fd)
      (encodeEnvelopeArgs internal slot b ns nc bs) args ∧
    ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
      (encodeEnvelopeArgs internal slot b ns nc bs) ∧
    EvalFn world (Lower.qualified (Lower.funName root)) args mid (.field 1) h'

/-- All checks specific to the aggregation envelope witness wrapper, its public alias,
and the selected FIR layouts. -/
def publicEntryOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (i : Nat)
    (program : Generic.Program Nat) (s : Generic.Source F)
    (spec : CompressionIntrinsics.AliasSpec) : Bool :=
  let internal := StructuredEntry.functionsOnly P
  match P.exports[i]? with
  | none => false
  | some root =>
    match layoutFor program root Entry.envelope.slots.length with
    | .error _ => false
    | .ok d =>
      match RecursiveFirInput.resolveLayouts internal cert root d.core with
      | none => false
      | some (slot, b) =>
        envelopeFirInputsOk internal cert plan i root d slot b P.exports &&
        decide (root < internal.size ∧
          (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
          d.boxedTail = true ∧
          ':' ∉ d.core.digest.enumName.toList ∧
          ':' ∉ d.core.bytes.enumName.toList ∧
          spec.hasWrapper = true ∧
          spec.entry = Entry.envelope.publicName ∧
          spec.targetEntry = Lower.qualified (Lower.entryName i) ∧
          spec.assertOk = false) &&
        WitnessIO.checkStarkIOFunctions s &&
        (functions .envelope d root i).all (World.checkFunction s) &&
        CompressionIntrinsics.checkAliasEntry s spec

theorem publicEntryOk_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    (field : Gadgets.FieldCompatible F) (kernel : KernelPrimSpec.KernelPrimContracts s.world)
    (io : WitnessIO.IxVMIOWorld s.world)
    (checked : publicEntryOk P cert plan i program s spec = true)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    AcceptedFirCall P cert plan program s.world i allowed claim h h' := by
  let I := StructuredEntry.functionsOnly P
  cases ex : P.exports[i]? with
  | none => simp [publicEntryOk, ex] at checked
  | some root =>
    cases lay : layoutFor program root Entry.envelope.slots.length with
    | error e => simp [publicEntryOk, ex, lay] at checked
    | ok d =>
      cases desc : RecursiveFirInput.resolveLayouts I cert root d.core with
      | none =>
        simp [publicEntryOk, ex, lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc] at checked
      | some ds =>
        rcases ds with ⟨slot, b⟩
        unfold publicEntryOk at checked
        dsimp only at checked
        rw [ex] at checked
        simp only [lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc, Bool.and_eq_true,
          decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨hc, flags⟩, stark⟩, gen⟩, ac⟩ := checked
        obtain ⟨size, ret, boxed, dn, bn, wrapped, an, target, pass⟩ := flags
        have ingress : CheckedEnvelopeIngress program s d root i :=
          ⟨lay, boxed, dn, bn, stark, gen⟩
        have selected := envelope_alias_calls_selected ingress field kernel io wrapped ac an target pass ev
        obtain ⟨fd, ns, nc, bs, raw, args, readHeap, mid, hfun, _, read, ext1, stream, ext2,
          pubA, pubC, reps, vals, call⟩ := selected.firInputs hc
        exact ⟨root, fd, d, slot, b, ns, nc, bs, raw, args, readHeap, mid,
          ex, hfun, size, ret, lay, desc, read, ext1, stream, ext2, pubA, pubC, reps, vals, call⟩

/-- For Goldilocks all remaining library premises are checks on the same prepared source. -/
theorem publicEntryOk_goldilocks {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {i : Nat} {program : Generic.Program Nat} {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    {spec : CompressionIntrinsics.AliasSpec}
    (checked : publicEntryOk P cert plan i program s spec = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (blake : Blake3Spec.checkBlake3World s = true) (io : WitnessIO.checkIxvmIOFunctions s = true)
    {allowed claim : SourceValue Aiur.Library.U32.Goldilocks.F}
    {h h' : Heap Aiur.Library.U32.Goldilocks.F}
    (ev : EvalFn s.world Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    AcceptedFirCall P cert plan program s.world i allowed claim h h' :=
  publicEntryOk_sound TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io) checked ev

private theorem bytes_aligned {front : Recheck.FrontFir} {P : Fir.Program} {b : BytesLayout}
    {keys : SourceCtors}
    (n : ctorMatchesStructured front P keys.nil b.list.idxNil 0 = true)
    (c : ctorMatchesStructured front P keys.cons b.list.idxCons 2 = true) (bs : List UInt8) :
    Recheck.StructuredVal front (srcBytes keys bs) (StructuredEntry.encodeBytes P b.list bs) := by
  induction bs with
  | nil => exact structuredVal_con_of_matches n [] [] (.nil front) rfl
  | cons v bs ih =>
    exact structuredVal_con_of_matches c [] [] (.cons_nat v.toNat (.cons ih (.nil front))) rfl

private theorem digest_aligned {front : Recheck.FrontFir} {P : Fir.Program} {s : CtorSlot}
    {keys : SourceCtors}
    (c : ctorMatchesStructured front P keys.digest s.index 8 = true) {ns : List Nat}
    (len : ns.length = 8) :
    Recheck.StructuredVal front (srcDigest keys ns) (RecursiveFirInput.encodeDigest P s ns) :=
  structuredVal_con_of_matches c [] [] (.ofNats front ns) (by simpa using len)

/-- The front-end simulation receives the same literal words and envelope bytes established
by the aggregation envelope entry. -/
theorem structuredArgs_of_sourceLayoutOk {front : Recheck.FrontFir} {P : Fir.Program}
    {s : CtorSlot} {b : BytesLayout} {keys : SourceCtors}
    (ok : sourceLayoutOk front P s b keys = true) {allowed claim : List Nat}
    (ha : allowed.length = 8) (hc : claim.length = 8) (blob : List UInt8) :
    Recheck.StructuredArgs front
      [srcDigest keys allowed, srcDigest keys claim, srcBytes keys blob]
      (encodeEnvelopeArgs P s b allowed claim blob) := by
  simp only [sourceLayoutOk, Bool.and_eq_true] at ok
  obtain ⟨⟨dm, nm⟩, cm⟩ := ok
  exact .cons (digest_aligned dm ha)
    (.cons (digest_aligned dm hc) (.cons (bytes_aligned nm cm blob) (.nil front)))

/-- A successful lowered FIR call on the aggregation envelope arguments gives the same
observation at the source root, unless the source evaluation gets stuck. -/
theorem source_of_checked_fir_call {cfg : Recheck.Config} {src : Src.Program}
    {c : Recheck.Cert} {front : Recheck.FrontFir} (hf : Recheck.runFir cfg src c = .ok front)
    {P1 P2 P3 P4 : Fir.Program} {plan : FuelErase.FuelPlan} {fuel : Nat}
    {dead : Key.CtorKey → Nat → Bool} {orig : Array Fir.FunId}
    (passes : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan fuel dead orig)
    {i : Nat} {addr : Ixon.Address} {root : Src.CId} {f : Fir.FunId}
    (srcRoot : front.src.roots[i]? = some (addr, root)) (firRoot : front.fir.exports[i]? = some f)
    (retained : plan.get? f = none) (covered : front.CoveredFO cfg c i 3)
    {s : CtorSlot} {b : BytesLayout} {keys : SourceCtors}
    (ctors : sourceLayoutOk front (StructuredEntry.functionsOnly P4) s b keys = true)
    {allowed claim : List Nat} (ha : allowed.length = 8) (hc : claim.length = 8)
    {blob : List UInt8} {k : Nat} (bounded : k ≤ fuel)
    (run : Fir.run (StructuredEntry.functionsOnly P4) k f
      (encodeEnvelopeArgs (StructuredEntry.functionsOnly P4) s b allowed claim blob) =
        .ok (.lit (.nat 1))) :
    let args := [srcDigest keys allowed, srcDigest keys claim, srcBytes keys blob]
    (∃ k' v, Src.run front.src k' root args = .ok v ∧ front.srcObs v = some (.nat 1)) ∨
    ∃ k', Src.run front.src k' root args = .stuck := by
  have rr := run
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at rr
  have r0 := FirPassCompose.evalCall_firChain_lit passes bounded retained
    (List.mem_of_getElem? firRoot) rr
  exact Recheck.front_fir_structured_backward hf srcRoot firRoot
    (structuredArgs_of_sourceLayoutOk ctors ha hc blob) covered r0

end IxCC.AiurBackend.AggrEnvelopeFirPublic
