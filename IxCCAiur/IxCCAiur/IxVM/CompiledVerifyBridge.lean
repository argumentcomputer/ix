import IxCCAiur.IxVM.PinChecks
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.WireLift
import IxCCAiur.ParamsEntrySound
import IxCCAiur.BigNatBoundChain
import IxCCAiur.Driver
import IxCCAiur.Blake3Spec
import IxCCAiur.BoundHookBelow
import IxCCAiur.CertifiedBuild
import IxCCAiur.ConstFoldProof
import IxCCAiur.BigNatGlAddProof
import IxCC.Recheck.Proof.StructuredFront
import Ix.Cert.ProgramBridge.ModulesBridge

/-! # Compiler-to-PureVerify Bridge for Compiled IxVM (`IxCCAiur.IxVM.CompiledVerifyBridge`)

Bridges the IxCC-to-Aiur compiler backend (`ParamsEntrySound`, `BigNatBoundChain`,
`BoundHookBelow`, `CertifiedBuild`, `Driver`, `IxCC.Recheck.Proof.StructuredFront`) directly
to the pure certified IxVM verifier `IxCCAiur.IxVM.verify`:

1. **Parameter & Digest Bridges:**
   - `toPureVerifyParams`, `byteListOk_toPureVerifyParams_claim`, and
     `byteListOk_toPureVerifyParams_all` (certifying `WireLift.ByteListOk` on every channel of
     `toPureVerifyParams p`, matching `PartitionGlue.ParamsByteListOk` definitionally).
   - `addr64OfFields16` and `addr64_eq_of_addr64ToFields` (decoding 16 Goldilocks
     public input words into `Wire.Addr64`).
2. **`ParamsEntry` + `BigNatBoundChain` / `BoundHookBelow` + `FirChain` Backward Bridges:**
   - `paramsDataIds`, `dataIdsBigClean`, `paramsBigRepClean`, `btvr_of_tvr_closed`,
     `paramsAndDigest_to_btvrs_valsOk`, `paramsEntry_backward_big_bound_firChain`, and
     `paramsEntry_backward_big_bound_firChain_below` (accepting `BigBoundHookBelow ... maxDepth`,
     `CertifiedBindings23Cert`, and both empty/non-empty `BigNatPlan`).
3. **Static Trace-ROM Depth & `hfuel` Discharge (`staticRomValDepthBound`):**
   - `layoutInlineDepth`, `maxMemoryInlineDepth`, `staticRomValDepthBound`,
     `effectiveRomDepthBound`, and `romValDepthBound_traceROM_le` bound `romValDepthBound` on
     `cert.compiled.traceROM rom` purely from static circuit/declaration metadata and
     `rom.entries.length ≤ 2^39`.
   - `groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM` and
     `groupedClockBoundVal_le_of_checkStaticHfuel55_traceROM` discharge `hfuel` and `hDepth`
     automatically from `CertifiedBuild.checkStaticHfuelParametric` / `checkStaticHfuel55`.
4. **Whole-Entry Certified IxVM Pipelines (`CertifiedIxVMLinked` & `CertifiedIxVMLinkedBelow`):**
   - Preserves backward-compatible `CertifiedIxVMLinked.verify_eq_one_bounded`.
   - Adds `CertifiedIxVMLinkedBelow` supporting `BigBoundHookBelow` / `CertifiedBindings23Cert`
     and arbitrary digest ABI `argsOf`, with `verify_eq_one_of_evalFnBounded`,
     `verify_eq_one_of_checkStaticHfuelParametric`, and `verify_eq_one_of_checkStaticHfuel55`
     discharging `hDepth`, `Heap.Extends`, `valCap ≤ romValDepthBound`, and `hfuel` automatically
     with ZERO open `hDepth` hypothesis. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledVerifyBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program Fun FunId)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValsOk)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (qualified funName)
open IxCC.AiurBackend.TypedRep (Rep Features scanFeatures repOf dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedBackward (TVR TVRDataFields TVRs dummyEnc)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.Backward (EvalFnN)
open IxCC.AiurBackend.WitnessIO (IxVMIOWorld)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.BigNatBoundChain
open IxCC.AiurBackend.CodecBytesBoundSound (BigBoundHookBelow)
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.ParamsEntry
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire (Addr64 ByteList)

/-- Goldilocks base field shared definitionally with `Driver.F` and `Ix.Cert.MultiStark.Fp`. -/
abbrev Fp : Type := Aiur.Library.U32.Goldilocks.F

/-- Sixteen Goldilocks public digest words, definitionally equal to `Ix.Cert.IxVMBridge.Digest16`
and `IxVM.Refinement.Digest`. -/
abbrev Fields16 : Type := Fin 16 → Fp

/-! ## Section 1: Parameter, `ByteListOk`, and Goldilocks Digest Bridges -/

/-- Convert `IxCC.AiurBackend.ParamsEntry.VerifyParams` (`List UInt8` channels) to pure verifier
`VerifyParams` (`Wire.ByteList` channels via `Wire.byteListOfUInt8List`). -/
def toPureVerifyParams (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) :
    IxCCAiur.IxVM.VerifyParams where
  claim  := Wire.byteListOfUInt8List p.claim
  consts := p.consts.map fun (k, bs) => (k, Wire.byteListOfUInt8List bs)
  blobs  := p.blobs.map fun (k, bs) => (k, Wire.byteListOfUInt8List bs)
  roles  := p.roles.map fun (k, bs) => (k, Wire.byteListOfUInt8List bs)
  trees  := p.trees.map fun (k, bs) => (k, Wire.byteListOfUInt8List bs)
  hints  := p.hints
  advice := p.advice.map fun (k, bs) => (k, Wire.byteListOfUInt8List bs)

private theorem byteListOk_ofUInt8List :
    ∀ (bs : List UInt8), WireLift.ByteListOk (Wire.byteListOfUInt8List bs)
  | [] => trivial
  | b :: rest => ⟨b.toNat_lt, byteListOk_ofUInt8List rest⟩

theorem byteListOk_toPureVerifyParams_claim (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) :
    WireLift.ByteListOk (toPureVerifyParams p).claim :=
  byteListOk_ofUInt8List p.claim

/-- All six byte-list channels of `toPureVerifyParams p` satisfy `WireLift.ByteListOk`
(definitionally identical to `PartitionGlue.ParamsByteListOk (toPureVerifyParams p)`). -/
theorem byteListOk_toPureVerifyParams_all (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) :
    WireLift.ByteListOk (toPureVerifyParams p).claim ∧
    (∀ kv ∈ (toPureVerifyParams p).consts, WireLift.ByteListOk kv.2) ∧
    (∀ kv ∈ (toPureVerifyParams p).blobs,  WireLift.ByteListOk kv.2) ∧
    (∀ kv ∈ (toPureVerifyParams p).roles,  WireLift.ByteListOk kv.2) ∧
    (∀ kv ∈ (toPureVerifyParams p).trees,  WireLift.ByteListOk kv.2) ∧
    (∀ kv ∈ (toPureVerifyParams p).advice, WireLift.ByteListOk kv.2) := by
  refine ⟨byteListOk_ofUInt8List p.claim, ?_, ?_, ?_, ?_, ?_⟩
  · intro kv hmem
    obtain ⟨⟨_, ubs⟩, _, hEq⟩ := List.mem_map.mp hmem
    rw [← hEq]; exact byteListOk_ofUInt8List ubs
  · intro kv hmem
    obtain ⟨⟨_, ubs⟩, _, hEq⟩ := List.mem_map.mp hmem
    rw [← hEq]; exact byteListOk_ofUInt8List ubs
  · intro kv hmem
    obtain ⟨⟨_, ubs⟩, _, hEq⟩ := List.mem_map.mp hmem
    rw [← hEq]; exact byteListOk_ofUInt8List ubs
  · intro kv hmem
    obtain ⟨⟨_, ubs⟩, _, hEq⟩ := List.mem_map.mp hmem
    rw [← hEq]; exact byteListOk_ofUInt8List ubs
  · intro kv hmem
    obtain ⟨⟨_, ubs⟩, _, hEq⟩ := List.mem_map.mp hmem
    rw [← hEq]; exact byteListOk_ofUInt8List ubs

/-- Decode a 16-word Goldilocks public digest into `Wire.Addr64`. -/
def addr64OfFields16 (d : Fields16) : Addr64 :=
  { lo := ⟨(d 0).val, (d 1).val, (d 2).val, (d 3).val,
           (d 4).val, (d 5).val, (d 6).val, (d 7).val⟩
    hi := ⟨(d 8).val, (d 9).val, (d 10).val, (d 11).val,
           (d 12).val, (d 13).val, (d 14).val, (d 15).val⟩ }

private theorem zmod_val_natCast_of_lt32 {n : Nat} (h : n < 2 ^ 32) :
    ((n : Fp).val) = n := by
  have hlt : n < Aiur.Library.U32.Goldilocks.modulus :=
    Nat.lt_trans h (by decide)
  exact ZMod.val_natCast_of_lt hlt

/-- If `List.ofFn d16 = addr64ToFields (F := Fp) d` and every word of `d` is `< 2^32`, then
`d = addr64OfFields16 d16`. -/
theorem addr64_eq_of_addr64ToFields {d16 : Fields16} {d : Addr64}
    (hEq : List.ofFn d16 = addr64ToFields (F := Fp) d) (hdLt : addr64AllLt32 d) :
    d = addr64OfFields16 d16 := by
  cases d with
  | mk lo hi =>
    cases lo with
    | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
      cases hi with
      | mk w8 w9 w10 w11 w12 w13 w14 w15 =>
        obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩⟩ := hdLt
        have hget : ∀ i : Fin 16,
            d16 i = ((addr64ToNats ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩,
              ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩)[i.val]! : Fp) := by
          intro i
          have h1 := congrArg (fun l => l[i.val]?) hEq
          simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, addr64ToFields, List.getElem?_map] at h1
          have hlen : i.val < (addr64ToNats ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩,
              ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩).length := by
            simp [addr64ToNats]
          rw [List.getElem?_eq_getElem hlen] at h1
          simp only [Option.map_some, Option.some.injEq] at h1
          rw [getElem!_pos (addr64ToNats ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩,
              ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩) i.val hlen]
          exact h1
        unfold addr64OfFields16
        congr 1
        · congr 1
          · have e := hget 0; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h0).symm
          · have e := hget 1; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h1).symm
          · have e := hget 2; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h2).symm
          · have e := hget 3; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h3).symm
          · have e := hget 4; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h4).symm
          · have e := hget 5; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h5).symm
          · have e := hget 6; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h6).symm
          · have e := hget 7; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h7).symm
        · congr 1
          · have e := hget 8; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h8).symm
          · have e := hget 9; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h9).symm
          · have e := hget 10; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h10).symm
          · have e := hget 11; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h11).symm
          · have e := hget 12; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h12).symm
          · have e := hget 13; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h13).symm
          · have e := hget 14; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h14).symm
          · have e := hget 15; dsimp [addr64ToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h15).symm

/-! ## Section 2: `ParamsEntry` + `BigNatBoundChain` / `BoundHookBelow` + `FirChain` Bridges -/

/-- Closed list of the 7 `VerifyParams` data IDs in a `ParamsDesc`. -/
def paramsDataIds (desc : ParamsDesc) : List Nat :=
  [desc.bytes.dataId, desc.digest.dataId, desc.bytesPair.dataId,
   desc.bytesList.dataId, desc.tagsPair.dataId, desc.tagsList.dataId,
   desc.params.dataId]

/-- Decidable check that a closed set `dids` of data IDs is untouched by `BigNatPlan` upgrades
and agrees with `bigFast P cert` on boxing, field representations, and field pointer flags. -/
def dataIdsBigClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dids : List Nat) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dids.all fun d =>
    match cert.data? d with
    | none => false
    | some D =>
      (fast.isPtrData d == dataIsPtr P cert feat d) &&
      D.ctors.zipIdx.all fun ((_, fl), ci) =>
        fl.zipIdx.all fun (sh, fi) =>
          !(plan.isBigDataField d ci fi) &&
          (fast.repOf sh == repOf P cert feat sh) &&
          (fast.dataFieldNeedsPtr d (fast.repOf sh) ==
            dataFieldNeedsPtr P cert feat d (repOf P cert feat sh)) &&
          match repOf P cert feat sh with
          | .data d' => dids.any (· == d')
          | _ => true

/-- Decidable check that the 7 `VerifyParams` wrapper types, all parameters of `root`, and the
return value of `root` remain at their base representations under `(cert, plan)` even when
`plan` is non-empty on internal kernel arithmetic. -/
def paramsBigRepClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (desc : ParamsDesc) (root : FunId) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dataIdsBigClean P cert plan (paramsDataIds desc) &&
  match P.fun? root with
  | none => false
  | some fd =>
    (fd.params.map Prod.fst).all (fun p =>
      !(plan.isBigVar root p) &&
      (fast.repOf ((cert.fn root).var p) == repOf P cert feat ((cert.fn root).var p))) &&
    !(plan.isBigRet root) &&
    (fast.repOf (cert.fn root).ret == repOf P cert feat (cert.fn root).ret)

/-- Membership closure predicate for representations over a clean data-ID set `dids`. -/
def CleanRep (dids : List Nat) : Rep → Prop
  | .data d => d ∈ dids
  | _ => True

private theorem dataIdsBigClean_isPtr {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {dids : List Nat}
    (hclean : dataIdsBigClean P cert plan dids = true)
    {d : Nat} (hdMem : d ∈ dids) {D : DataDecl CtorKey} (hD : cert.data? d = some D) :
    (bigFast P cert).isPtrData d = dataIsPtr P cert (scanFeatures P) d := by
  unfold dataIdsBigClean at hclean
  have h1 := List.all_eq_true.mp hclean d hdMem
  rw [hD] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

private theorem dataIdsBigClean_field {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {dids : List Nat}
    (hclean : dataIdsBigClean P cert plan dids = true)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D)
    (hci : D.ctors[ci]? = some (k, fl)) (hfi : fl[fi]? = some sh) :
    plan.isBigDataField d ci fi = false ∧
    (bigFast P cert).repOf sh = repOf P cert (scanFeatures P) sh ∧
    (bigFast P cert).dataFieldNeedsPtr d ((bigFast P cert).repOf sh) =
      dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) ∧
    CleanRep dids (repOf P cert (scanFeatures P) sh) := by
  unfold dataIdsBigClean at hclean
  have h1 := List.all_eq_true.mp hclean d hdMem
  rw [hD] at h1
  simp only [Bool.and_eq_true] at h1
  have hciLt : ci < D.ctors.length := (List.getElem?_eq_some_iff.mp hci).1
  have hciGet := (List.getElem?_eq_some_iff.mp hci).2
  have hmemC : ((k, fl), ci) ∈ D.ctors.zipIdx := by
    have hz : (D.ctors.zipIdx)[ci]? = some ((k, fl), ci) := by simp [hciLt, hciGet]
    exact List.mem_of_getElem? hz
  have hfiLt : fi < fl.length := (List.getElem?_eq_some_iff.mp hfi).1
  have hfiGet := (List.getElem?_eq_some_iff.mp hfi).2
  have hmemF : (sh, fi) ∈ fl.zipIdx := by
    have hz : (fl.zipIdx)[fi]? = some (sh, fi) := by simp [hfiLt, hfiGet]
    exact List.mem_of_getElem? hz
  have h2 := List.all_eq_true.mp h1.2 ((k, fl), ci) hmemC
  have h3 := List.all_eq_true.mp h2 (sh, fi) hmemF
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
  refine ⟨h3.1.1.1, h3.1.1.2, h3.1.2, ?_⟩
  have hcl := h3.2
  cases hr : repOf P cert (scanFeatures P) sh with
  | data d' =>
    rw [hr] at hcl
    obtain ⟨x, hxMem, hxEq⟩ := List.any_eq_true.mp hcl
    have hEq : x = d' := beq_iff_eq.mp hxEq
    subst hEq
    exact hxMem
  | _ => trivial

section BigParamsBridge

variable {F : Type} [Field F]

mutual

/-- Lift `TVR` to `BTVR (.base r)` for any representation `r` closed over `dataIdsBigClean`. -/
theorem btvr_of_tvr_closed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : dataIdsBigClean P cert plan dids = true) :
    ∀ {r : Rep} {v : IxCC.Fir.Val} {w : SourceValue F},
      CleanRep dids r →
      TVR P cert (scanFeatures P) h r v w →
      BTVR P cert plan (bigFast P cert) h (.base r) v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal henum hmem hi hk ha => .enumVal henum hmem hi hk ha
  | .data d, _, _, hdMem, .dataVal hnp hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hnp' : (bigFast P cert).isPtrData d = false :=
      (dataIdsBigClean_isPtr hclean hdMem hD).trans hnp
    exact .dataVal hnp' hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | .data d, _, _, hdMem, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hp' : (bigFast P cert).isPtrData d = true :=
      (dataIdsBigClean_isPtr hclean hdMem hD).trans hp
    exact .dataPtrVal hp' hat hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | _, _, _, _, .obj hvr => .obj (BVR.ofVR hvr)

/-- Lift `TVRDataFields` to `BTVRDataFields` for a constructor in `dids`. -/
theorem btvrDataFields_of_tvr_closed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F} {d ci : Nat} {D : DataDecl CtorKey}
    {k : CtorKey} {flAll : List Shape}
    (hclean : dataIdsBigClean P cert plan dids = true)
    (hdMem : d ∈ dids) (hD : cert.data? d = some D)
    (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat},
      flAll.drop fi = fl →
      ∀ {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
        TVRDataFields P cert (scanFeatures P) h d fl vs ws →
        BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl vs ws
  | [], _, _, [], [], .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have h1 : flAll.drop (fi + 1) = (flAll.drop fi).drop 1 := by simp [List.drop_drop]
      rw [hdrop] at h1
      exact h1
    obtain ⟨hnotBig, hrepEq, hptrEq, hshClean⟩ :=
      dataIdsBigClean_field hclean hdMem hD hci hfi
    have hbigRep : bigDataFieldRep plan (bigFast P cert) d ci fi sh =
        .base (repOf P cert (scanFeatures P) sh) := by
      unfold bigDataFieldRep
      rw [hrepEq]
      cases repOf P cert (scanFeatures P) sh with
      | nat _ => simp [hnotBig]
      | _ => rfl
    have hneeds : bigDataFieldNeedsPtr (bigFast P cert) d
        (bigDataFieldRep plan (bigFast P cert) d ci fi sh) =
        dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) := by
      rw [hbigRep]
      simp only [bigDataFieldNeedsPtr]
      rw [← hptrEq, hrepEq]
    exact .consInline (hneeds.trans hnp)
      (hbigRep ▸ btvr_of_tvr_closed hclean hshClean hd)
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have h1 : flAll.drop (fi + 1) = (flAll.drop fi).drop 1 := by simp [List.drop_drop]
      rw [hdrop] at h1
      exact h1
    obtain ⟨hnotBig, hrepEq, hptrEq, hshClean⟩ :=
      dataIdsBigClean_field hclean hdMem hD hci hfi
    have hbigRep : bigDataFieldRep plan (bigFast P cert) d ci fi sh =
        .base (repOf P cert (scanFeatures P) sh) := by
      unfold bigDataFieldRep
      rw [hrepEq]
      cases repOf P cert (scanFeatures P) sh with
      | nat _ => simp [hnotBig]
      | _ => rfl
    have hneeds : bigDataFieldNeedsPtr (bigFast P cert) d
        (bigDataFieldRep plan (bigFast P cert) d ci fi sh) =
        dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) := by
      rw [hbigRep]
      simp only [bigDataFieldNeedsPtr]
      rw [← hptrEq, hrepEq]
    exact .consPtr (hneeds.trans hp) hat
      (hbigRep ▸ btvr_of_tvr_closed hclean hshClean hd)
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci hdrop' tl)

end

private theorem btvrs_of_tvrs_closed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : dataIdsBigClean P cert plan dids = true) :
    ∀ {rs : List Rep} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, CleanRep dids r) →
      TVRs P cert (scanFeatures P) h rs vs ws →
      BTVRs P cert plan (bigFast P cert) h (rs.map BigRep.base) vs ws
  | [], [], [], _, .nil => .nil
  | r :: _rs, _ :: _, _ :: _, hcl, .cons hd tl =>
    .cons (btvr_of_tvr_closed hclean (hcl r List.mem_cons_self) hd)
      (btvrs_of_tvrs_closed hclean (fun r' hr' => hcl r' (List.mem_cons_of_mem _ hr')) tl)

/-- Lift `paramsAndDigest_to_tvrs_valsOk` into `BTVRs` under `paramsBigRepClean = true`,
retaining the explicit `retBigRep = .base ...` equality alongside `isFieldNat = true`. -/
theorem paramsAndDigest_to_btvrs_valsOk_retEq {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd)
    {desc : ParamsDesc} (hdesc : desc.matches P cert root = true)
    (hclean : paramsBigRepClean P cert plan desc root = true)
    {h : Heap F} {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {vp : SourceValue F}
    {d : Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : IxCC.AiurBackend.ParamsEntry.ParamsRel desc h p vp) (hDig : addr64AllLt32 d) :
    BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) root fd)
      (firEncParams P desc p :: firEncAddr64Args d)
      (vp :: (addr64ToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncAddr64Args d) ∧
    retBigRep cert plan (bigFast P cert) root =
      .base (repOf P cert (scanFeatures P) (cert.fn root).ret) ∧
    (repOf P cert (scanFeatures P) (cert.fn root).ret).isFieldNat = true := by
  obtain ⟨htvrs, hvalsOk, hretFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hParams hDig
  unfold paramsBigRepClean at hclean
  dsimp only at hclean
  rw [hfun] at hclean
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hclean
  obtain ⟨hDidsClean, ⟨⟨hParamAll, hNotBigRet⟩, hRetRepEq⟩⟩ := hclean
  have hParamEq :
      paramBigReps cert plan (bigFast P cert) root fd =
        ((fd.params.map Prod.fst).map fun x =>
          repOf P cert (scanFeatures P) ((cert.fn root).var x)).map BigRep.base := by
    unfold paramBigReps
    simp only [List.map_map]
    apply List.map_congr_left
    intro pr hpr
    have hx : pr.1 ∈ fd.params.map Prod.fst := List.mem_map.mpr ⟨pr, hpr, rfl⟩
    have hxClean := List.all_eq_true.mp hParamAll pr.1 hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hxClean
    dsimp only [Function.comp]
    rw [hxClean.2]
    cases repOf P cert (scanFeatures P) ((cert.fn root).var pr.1) with
    | nat _ => simp [hxClean.1]
    | _ => rfl
  have hCleanParams :
      ∀ r ∈ (fd.params.map Prod.fst).map (fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x)),
        CleanRep (paramsDataIds desc) r := by
    unfold ParamsDesc.matches at hdesc
    dsimp only at hdesc
    rw [hfun] at hdesc
    simp only [Bool.and_eq_true, beq_iff_eq] at hdesc
    obtain ⟨_, ⟨hVarEq, _⟩, hMatch⟩ := hdesc
    have hMapEq : ((fd.params.map Prod.fst).map fun y =>
        repOf P cert (scanFeatures P) ((cert.fn root).var y)) =
        (cert.fn root).params.map (repOf P cert (scanFeatures P)) := by
      rw [← hVarEq]; simp only [List.map_map]; rfl
    rw [hMapEq]
    cases hps : (cert.fn root).params with
    | nil => rw [hps] at hMatch; cases hMatch
    | cons shP rest0 =>
      rw [hps] at hMatch
      rcases rest0 with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7,
        _ | ⟨s8, _ | ⟨s9, _ | ⟨s10, _ | ⟨s11, _ | ⟨s12, _ | ⟨s13, _ | ⟨s14, _ | ⟨s15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · simp only [Bool.and_eq_true] at hMatch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩,
          hs8⟩, hs9⟩, hs10⟩, hs11⟩, hs12⟩, hs13⟩, hs14⟩, hs15⟩ := hMatch
        have hU32Clean : ∀ s,
            IxCC.AiurBackend.ParamsEntry.u32ShapeOk P cert (scanFeatures P) s = true →
            CleanRep (paramsDataIds desc) (repOf P cert (scanFeatures P) s) := by
          intro s hs
          unfold IxCC.AiurBackend.ParamsEntry.u32ShapeOk at hs
          cases s with
          | nat =>
            have heq : repOf P cert (scanFeatures P) .nat = .nat IxCC.AiurBackend.Lower.natLimit :=
              of_decide_eq_true hs
            rw [heq]; trivial
          | natLt b =>
            have heq : repOf P cert (scanFeatures P) (.natLt b) = .nat b :=
              (of_decide_eq_true hs).2
            rw [heq]; trivial
          | _ => cases hs
        have hPRep : repOf P cert (scanFeatures P) shP = .data desc.params.dataId := by
          unfold IxCC.AiurBackend.ParamsEntry.dataShapeOk at hP
          exact (of_decide_eq_true hP).2
        intro r hr
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPRep]; simp [CleanRep, paramsDataIds]
        · exact hU32Clean _ hs0
        · exact hU32Clean _ hs1
        · exact hU32Clean _ hs2
        · exact hU32Clean _ hs3
        · exact hU32Clean _ hs4
        · exact hU32Clean _ hs5
        · exact hU32Clean _ hs6
        · exact hU32Clean _ hs7
        · exact hU32Clean _ hs8
        · exact hU32Clean _ hs9
        · exact hU32Clean _ hs10
        · exact hU32Clean _ hs11
        · exact hU32Clean _ hs12
        · exact hU32Clean _ hs13
        · exact hU32Clean _ hs14
        · exact hU32Clean _ hs15
      · cases hMatch
  have hRetEq : retBigRep cert plan (bigFast P cert) root =
      .base (repOf P cert (scanFeatures P) (cert.fn root).ret) := by
    unfold retBigRep
    rw [hRetRepEq]
    cases repOf P cert (scanFeatures P) (cert.fn root).ret with
    | nat _ => simp [hNotBigRet]
    | _ => rfl
  exact ⟨hParamEq ▸ btvrs_of_tvrs_closed hDidsClean hCleanParams htvrs, hvalsOk, hRetEq, hretFn⟩

/-- Lift `paramsAndDigest_to_tvrs_valsOk` into `BTVRs` under `paramsBigRepClean = true`. -/
theorem paramsAndDigest_to_btvrs_valsOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd)
    {desc : ParamsDesc} (hdesc : desc.matches P cert root = true)
    (hclean : paramsBigRepClean P cert plan desc root = true)
    {h : Heap F} {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {vp : SourceValue F}
    {d : Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : IxCC.AiurBackend.ParamsEntry.ParamsRel desc h p vp) (hDig : addr64AllLt32 d) :
    BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) root fd)
      (firEncParams P desc p :: firEncAddr64Args d)
      (vp :: (addr64ToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncAddr64Args d) ∧
    (retBigRep cert plan (bigFast P cert) root).isFieldNat = true := by
  obtain ⟨hbtvrs, hvalsOk, hRetEq, hretFn⟩ :=
    paramsAndDigest_to_btvrs_valsOk_retEq hfun hdesc hclean hKeys hHints hParams hDig
  exact ⟨hbtvrs, hvalsOk, by rw [hRetEq]; exact hretFn⟩

private theorem btvr_fieldNat_eq_one_cvb {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : IxCC.Fir.Val}
    (hfn : retR.isFieldNat = true)
    (hbtvr : BTVR P cert plan fast h (.base retR) v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  have h1Lt : 1 < IxCC.AiurBackend.Lower.natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  cases retR with
  | nat b =>
    generalize hbr : (BigRep.base (.nat b)) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | nat hsmall =>
      rename_i b' n
      cases hbr
      injection hw with hF
      have hnLt : n < IxCC.AiurBackend.Lower.natLimit :=
        Nat.lt_of_lt_of_le hsmall (Nat.min_le_right b IxCC.AiurBackend.Lower.natLimit)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | w8 =>
    generalize hbr : (BigRep.base .w8) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | w8 hsmall =>
      rename_i n
      injection hw with hF
      have hnLt : n < IxCC.AiurBackend.Lower.natLimit := Nat.lt_trans hsmall (by decide)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | w16 =>
    generalize hbr : (BigRep.base .w16) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | w16 hsmall =>
      rename_i n
      injection hw with hF
      have hnLt : n < IxCC.AiurBackend.Lower.natLimit := Nat.lt_trans hsmall (by decide)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | _ => cases hfn

private theorem tvr_fieldNat_eq_one_cvb {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : IxCC.Fir.Val}
    (hfn : retR.isFieldNat = true)
    (htvr : TVR P cert feat h retR v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  obtain ⟨n, _, hnLt, rfl, hEqF⟩ := htvr.fieldNat_inv hfn
  injection hEqF with hF
  have h1Lt : 1 < IxCC.AiurBackend.Lower.natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
  subst hn1
  rfl

/-- Compose `ParamsEntry.paramsEntry_eval_root_N`, `BigNatBoundChain`, and `FirChain`
into a single bounded backward theorem over `functionsOnly P4`. -/
theorem paramsEntry_backward_big_bound_firChain [DecidableEq F]
    {P0 P1 P2 P3 P4 : Program}
    {fplan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fplan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld (functionsOnly P4) cert sched lp bigPlan world
      (bindings.map Prod.fst))
    (hne : bigPlan.isEmpty = false)
    (hbc : bigCoreProgram (functionsOnly P4) cert bigPlan = true)
    (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun}
    (hfun : (functionsOnly P4).fun? root = some fd)
    (hsz : root < (functionsOnly P4).size)
    (hplan : fplan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc)
    (hdesc : desc.matches (functionsOnly P4) cert root = true)
    (hclean : paramsBigRepClean (functionsOnly P4) cert bigPlan desc root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (IxCC.AiurBackend.Lower.qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {ds : List F} {h' H : Heap F}
    (hBelow : Heap.Extends h' H)
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly P4) cert sched bigPlan
      ptrSlope ptrSlack)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (functionsOnly P4) cert bigPlan world g chip
        bindSlope bindSlack)
    (hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
      (bigFast (functionsOnly P4) cert).isPtrData dId = true →
      BTVR (functionsOnly P4) cert bigPlan
        (bigFast (functionsOnly P4) cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ minFuel ∧
      ds = addr64ToFields d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) =
        .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  obtain ⟨hbtvrs, hvalsOk, hRetFn⟩ :=
    paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
  have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
    Nat.mul_le_mul_left (bindSlope + 1) hlt
  have hfuel' :
      (bindSlope + 1) * (dRoot + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel :=
    Nat.le_trans (Nat.add_le_add_right hmul _) hfuel
  obtain ⟨k, hk, hrun0⟩ :=
    run_one_of_call_bound_firChain_relative hc fc lw hne hbc hbud hcap hBound hfuel'
      hexp0 hplan hfun hsz hRetFn hBelow hbtvrs hvalsOk evRoot
  exact ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun0⟩

/-- Depth-capped counterpart of `paramsEntry_backward_big_bound_firChain` accepting
`BigBoundHookBelow ... maxDepth` (including `CertifiedBindings23Cert`) and supporting both
non-empty and empty `BigNatPlan` with arbitrary `Heap.Extends h' H`. -/
theorem paramsEntry_backward_big_bound_firChain_below [DecidableEq F]
    {P0 P1 P2 P3 P4 : Program}
    {fplan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fplan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld (functionsOnly P4) cert sched lp bigPlan world boundFids)
    (hbc : bigCoreProgram (functionsOnly P4) cert bigPlan = true)
    (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun}
    (hfun : (functionsOnly P4).fun? root = some fd)
    (hsz : root < (functionsOnly P4).size)
    (hplan : fplan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc)
    (hdesc : desc.matches (functionsOnly P4) cert root = true)
    (hclean : paramsBigRepClean (functionsOnly P4) cert bigPlan desc root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (IxCC.AiurBackend.Lower.qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat} {ds : List F}
    {h' H : Heap F}
    (hBelow : Heap.Extends h' H)
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly P4) cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow (functionsOnly P4) cert bigPlan world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepthCap : depth ≤ maxDepth)
    (hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
      (bigFast (functionsOnly P4) cert).isPtrData dId = true →
      BTVR (functionsOnly P4) cert bigPlan (bigFast (functionsOnly P4) cert) H
        (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ minFuel ∧
      ds = addr64ToFields d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) =
        .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  have hStep : ∃ k : Nat,
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      IxCC.Fir.run (functionsOnly P4) k root
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk_retEq
          hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        IxCC.AiurBackend.BoundHookBelow.typed_backward_sound_big_bound_nonempty_relative_below
          fc lw hemp hbc hbud hcap (hBound hemp) (Nat.le_trans hlt hDepthCap)
          hfun hsz hBelow hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) :=
        btvr_fieldNat_eq_one_cvb fc hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by omega, hrun4⟩
    | true =>
      have hbindNil : boundFids = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
      have hcap' : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
          (bigFast (functionsOnly P4) cert).isPtrData dId = true →
          BTVR (functionsOnly P4) cert bigPlan (bigFast (functionsOnly P4) cert) h'
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap :=
        fun dId v w hptr hbtvr => hcap dId v w hptr (hbtvr.extend hBelow)
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        IxCC.AiurBackend.TypedBackward.typed_backward_sound_bounded fc
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (IxCC.AiurBackend.BigNatChainBridge.bigPtrEqClockBudgetRelative_to_ptrEqClockBudget
            hbc hemp hbud hcap')
          htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) :=
        tvr_fieldNat_eq_one_cvb fc hRetFn htvr
      subst hv1
      have hdLe : depth ≤ (bindSlope + 1) * depth :=
        Nat.le_mul_of_pos_left depth (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by omega, hrun4⟩
  obtain ⟨k, hk, hrun4⟩ := hStep
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : IxCC.Fir.evalCall P4 k root
      (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    rw [IxCC.AiurBackend.StructuredEntry.functionsOnly,
      IxCC.AiurBackend.StructuredEntry.run_withExports] at hrun4
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ :=
    IxCC.AiurBackend.FirPassCompose.evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := IxCC.AiurBackend.DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  exact ⟨p, d, k, hkMin, hds, hdLt, hKeys, hHints, by rw [IxCC.Fir.run_eq]; exact h0⟩

/-- Compose `ParamsEntry.paramsEntry_eval_root_N`, `BigNatBoundChain.run_one_of_call_bound_relative`,
`ConstFoldProof.ConstFoldStep`, and `FirPassCompose.FirChain` into a single bounded backward
theorem covering both `constFold = false` and certified `constFold = true`. -/
theorem paramsEntry_backward_big_bound_constFold_firChain [DecidableEq F]
    {P0 P1 P2 P3 PBase P4 : Program}
    {fplan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel firMinFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 PBase fplan firMinFuel isDead origOf)
    {cert : ShapeCert} {cf : Bool}
    (hcf : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 cert cf)
    (hslack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel)
    {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld (functionsOnly P4) cert sched lp bigPlan world
      (bindings.map Prod.fst))
    (hne : bigPlan.isEmpty = false)
    (hbc : bigCoreProgram (functionsOnly P4) cert bigPlan = true)
    (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun}
    (hfun : (functionsOnly P4).fun? root = some fd)
    (hsz : root < (functionsOnly P4).size)
    (hplan : fplan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc)
    (hdesc : desc.matches (functionsOnly P4) cert root = true)
    (hclean : paramsBigRepClean (functionsOnly P4) cert bigPlan desc root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (IxCC.AiurBackend.Lower.qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {ds : List F} {h' H : Heap F}
    (hBelow : Heap.Extends h' H)
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly P4) cert sched bigPlan
      ptrSlope ptrSlack)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (functionsOnly P4) cert bigPlan world g chip
        bindSlope bindSlack)
    (hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
      (bigFast (functionsOnly P4) cert).isPtrData dId = true →
      BTVR (functionsOnly P4) cert bigPlan
        (bigFast (functionsOnly P4) cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ firMinFuel ∧
      ds = addr64ToFields d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) =
        .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  obtain ⟨hbtvrs, hvalsOk, hRetFn⟩ :=
    paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
  have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
    Nat.mul_le_mul_left (bindSlope + 1) hlt
  have hfuel' :
      (bindSlope + 1) * (dRoot + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel :=
    Nat.le_trans (Nat.add_le_add_right hmul _) hfuel
  obtain ⟨k, hk, hrun4⟩ :=
    run_one_of_call_bound_relative fc lw hne hbc hbud hcap hBound hfun hsz hRetFn
      hBelow hbtvrs hvalsOk evRoot
  have hrunBase := hcf.run_backward hvalsOk hrun4
  rw [IxCC.AiurBackend.StructuredEntry.functionsOnly,
    IxCC.AiurBackend.StructuredEntry.run_withExports] at hrunBase
  have hkBase : k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hk hfuel') _) hslack
  have hrun0 := IxCC.AiurBackend.FirPassCompose.evalCall_firChain_lit hc hkBase hplan hexp0 hrunBase
  exact ⟨p, d, k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf, hkBase,
    hds, hdLt, hKeys, hHints, hrun0⟩

/-- Depth-capped counterpart of `paramsEntry_backward_big_bound_constFold_firChain`, accepting
`BigBoundHookBelow ... maxDepth` (including `CertifiedBindings23Cert`), both non-empty and empty
`BigNatPlan`, exact 0-slack `DeadJpStep`, and certified `ConstFoldStep` (`+1024` fuel slack when
`cf = true`, `0` when `false`). -/
theorem paramsEntry_backward_big_bound_constFold_firChain_below [DecidableEq F]
    {P0 P1 P2 P3 PSplit PBase P4 : Program}
    {fplan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel firMinFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 PSplit fplan firMinFuel isDead origOf)
    (hdj : IxCC.AiurBackend.FirPassCompose.DeadJpStep PSplit PBase)
    {cert : ShapeCert} {cf : Bool}
    (hcf : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 cert cf)
    (hslack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel)
    {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld (functionsOnly P4) cert sched lp bigPlan world boundFids)
    (hbc : bigCoreProgram (functionsOnly P4) cert bigPlan = true)
    (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun}
    (hfun : (functionsOnly P4).fun? root = some fd)
    (hsz : root < (functionsOnly P4).size)
    (hplan : fplan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc)
    (hdesc : desc.matches (functionsOnly P4) cert root = true)
    (hclean : paramsBigRepClean (functionsOnly P4) cert bigPlan desc root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (IxCC.AiurBackend.Lower.qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat} {ds : List F}
    {h' H : Heap F}
    (hBelow : Heap.Extends h' H)
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly P4) cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow (functionsOnly P4) cert bigPlan world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepthCap : depth ≤ maxDepth)
    (hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
      (bigFast (functionsOnly P4) cert).isPtrData dId = true →
      BTVR (functionsOnly P4) cert bigPlan (bigFast (functionsOnly P4) cert) H
        (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ firMinFuel ∧
      ds = addr64ToFields d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) =
        .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  have hStep : ∃ k : Nat,
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn root).params
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) ∧
      IxCC.Fir.run (functionsOnly P4) k root
        (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk_retEq
          hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        IxCC.AiurBackend.BoundHookBelow.typed_backward_sound_big_bound_nonempty_relative_below
          fc lw hemp hbc hbud hcap (hBound hemp) (Nat.le_trans hlt hDepthCap)
          hfun hsz hBelow hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) :=
        btvr_fieldNat_eq_one_cvb fc hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by omega, hvalsOk, hrun4⟩
    | true =>
      have hbindNil : boundFids = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
      have hcap' : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
          (bigFast (functionsOnly P4) cert).isPtrData dId = true →
          BTVR (functionsOnly P4) cert bigPlan (bigFast (functionsOnly P4) cert) h'
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap :=
        fun dId v w hptr hbtvr => hcap dId v w hptr (hbtvr.extend hBelow)
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        IxCC.AiurBackend.TypedBackward.typed_backward_sound_bounded fc
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (IxCC.AiurBackend.BigNatChainBridge.bigPtrEqClockBudgetRelative_to_ptrEqClockBudget
            hbc hemp hbud hcap')
          htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) :=
        tvr_fieldNat_eq_one_cvb fc hRetFn htvr
      subst hv1
      have hdLe : depth ≤ (bindSlope + 1) * depth :=
        Nat.le_mul_of_pos_left depth (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by omega, hvalsOk, hrun4⟩
  obtain ⟨k, hk, hvalsOk, hrun4⟩ := hStep
  have hrunBase := hcf.run_backward hvalsOk hrun4
  have hevalBase : IxCC.Fir.evalCall PBase
      (k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf) root
      (firEncParams (functionsOnly P4) desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    rw [IxCC.AiurBackend.StructuredEntry.functionsOnly,
      IxCC.AiurBackend.StructuredEntry.run_withExports] at hrunBase
    rwa [IxCC.Fir.run_eq] at hrunBase
  have hkBase : k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel :=
    Nat.le_trans (Nat.add_le_add_right (hk.trans hfuel) _) hslack
  have h0 := IxCC.AiurBackend.FirPassCompose.evalCall_firChain_deadJp_lit hc hdj hkBase hplan hexp0 hevalBase
  exact ⟨p, d, k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf, hkBase,
    hds, hdLt, hKeys, hHints, by rw [IxCC.Fir.run_eq]; exact h0⟩

end BigParamsBridge

/-! ## Section 2b: Static Trace-ROM Depth & `hfuel` Discharge -/

section StaticTraceROMBound

private theorem foldl_max_ge_init_cvb {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | _ :: xs, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init_cvb f xs _)

private theorem foldl_max_ge_mem_cvb {α : Type} (f : α → Nat) :
    ∀ {xs : List α} (init : Nat) {x : α}, x ∈ xs →
      f x ≤ xs.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, h => nomatch h
  | _ :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init_cvb f ys _)
    · exact foldl_max_ge_mem_cvb f _ hmem

private theorem foldl_max_le_cvb {α : Type} (f : α → Nat) {B : Nat} :
    ∀ {xs : List α} {init : Nat}, init ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldl (fun acc x => Nat.max acc (f x)) init ≤ B
  | [], _, hinit, _ => hinit
  | a :: xs, init, hinit, hall => by
    simp only [List.foldl_cons]
    exact foldl_max_le_cvb f (Nat.max_le.mpr ⟨hinit, hall a List.mem_cons_self⟩)
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem length_flatMap_le_mul_cvb {α β : Type} (f : α → List β) (k : Nat) :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k
  | [], _ => Nat.zero_le _
  | a :: xs, hall => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hall a List.mem_cons_self
    have hxs := length_flatMap_le_mul_cvb f k (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    omega

mutual

/-- Any `Aiur.Value F` decoded by `Aiur.Layout.decode layout words` has inline constructor depth
at most `layoutInlineDepth layout`. -/
theorem aiurValInlineDepth_le_layoutInlineDepth {F : Type} [NatCast F] [Zero F] [DecidableEq F] :
    ∀ (layout : Aiur.Layout) {words : List F} {v : Aiur.Value F},
      layout.decode words = some v →
      IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth v ≤ layoutInlineDepth layout
  | .field, words, v, h => by
    cases words with
    | nil => simp [Aiur.Layout.decode] at h
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [Aiur.Layout.decode, Option.some.injEq] at h
        subst h
        simp [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
      | cons _ _ => simp [Aiur.Layout.decode] at h
  | .ptr target, words, v, h => by
    cases words with
    | nil => simp [Aiur.Layout.decode] at h
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [Aiur.Layout.decode, Option.some.injEq] at h
        subst h
        simp [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
      | cons _ _ => simp [Aiur.Layout.decode] at h
  | .tuple ls, words, v, h => by
    simp only [Aiur.Layout.decode, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨vs, hdec, rfl⟩ := h
    simpa [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth] using
      aiurValListInlineDepth_le_layoutListInlineDepth ls hdec
  | .enum name ctors, words, v, h => by
    simp only [Aiur.Layout.decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tag, payload⟩, _, hite⟩ := h
    split at hite
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hite
      obtain ⟨⟨ctor, args⟩, hdec, rfl⟩ := hite
      have harg := aiurValListInlineDepth_le_layoutCtorListInlineDepth ctors hdec
      simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
      omega
    · cases hite
termination_by layout => sizeOf layout

theorem aiurValListInlineDepth_le_layoutListInlineDepth {F : Type} [NatCast F] [Zero F] [DecidableEq F] :
    ∀ (ls : List Aiur.Layout) {words : List F} {vs : List (Aiur.Value F)},
      Aiur.Layout.decodeList ls words = some vs →
      IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth vs ≤ layoutListInlineDepth ls
  | [], words, vs, h => by
    cases words with
    | nil =>
      simp only [Aiur.Layout.decodeList, Option.some.injEq] at h
      subst h
      simp [IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth, layoutListInlineDepth]
    | cons _ _ => simp [Aiur.Layout.decodeList] at h
  | l :: ls, words, vs, h => by
    simp only [Aiur.Layout.decodeList, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vt, hvt, rfl⟩ := h
    have h1 := aiurValInlineDepth_le_layoutInlineDepth l hv
    have h2 := aiurValListInlineDepth_le_layoutListInlineDepth ls hvt
    simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth, layoutListInlineDepth]
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
      Nat.le_trans h2 (Nat.le_max_right _ _)⟩
termination_by ls => sizeOf ls

theorem aiurValListInlineDepth_le_layoutCtorListInlineDepth {F : Type} [NatCast F] [Zero F] [DecidableEq F] :
    ∀ (ctors : List (String × Aiur.Layout)) {tag : F} {payload : List F} {idx : Nat}
      {ctor : String} {args : List (Aiur.Value F)},
      Aiur.Layout.decodeConstructor ctors tag payload idx = some (ctor, args) →
      IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth args ≤ layoutCtorListInlineDepth ctors
  | [], _, _, _, _, _, h => by simp [Aiur.Layout.decodeConstructor] at h
  | (nm, l) :: rest, tag, payload, idx, ctor, args, h => by
    simp only [Aiur.Layout.decodeConstructor] at h
    split at h
    · cases hdec : l.decode (payload.take l.width) with
      | none => rw [hdec] at h; cases h
      | some dv =>
        rw [hdec] at h
        cases dv with
        | tuple vs =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have h1 := aiurValInlineDepth_le_layoutInlineDepth l hdec
            simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth] at h1
            simp only [layoutCtorListInlineDepth]
            exact Nat.le_trans h1 (Nat.le_max_left _ _)
          · cases h
        | field _ => cases h
        | ptr _ _ => cases h
        | construct _ _ _ => cases h
    · have h2 := aiurValListInlineDepth_le_layoutCtorListInlineDepth rest h
      simp only [layoutCtorListInlineDepth]
      exact Nat.le_trans h2 (Nat.le_max_right _ _)
termination_by ctors => sizeOf ctors

end

/-- **Static Trace-ROM Depth Bound (`romValDepthBound_traceROM_le`):**
For any `WidthROM` with `rom.entries.length ≤ romCap`, the decoded trace ROM's
`romValDepthBound` is statically bounded by `staticRomValDepthBound sys decls romCap`,
eliminating all dependence of `hfuel` on proof-time `rom`. -/
theorem romValDepthBound_traceROM_le {F : Type} [Field F] [DecidableEq F]
    (sys : Aiur.Circuit.System F) (decls : Aiur.Declarations)
    {rom : Aiur.WidthROM F} {romCap : Nat} (hrom : rom.entries.length ≤ romCap) :
    IxCC.AiurBackend.BigNatChainBridge.romValDepthBound
      ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls) ≤
      staticRomValDepthBound sys decls romCap := by
  set typed := Aiur.Circuit.Erasure.typedROM sys rom
  set dec := typed.decode decls
  have hlenDec : dec.entries.length ≤ typed.entries.length := by
    simpa [dec, Aiur.WireROM.decode] using List.length_filterMap_le
      (fun cell : F × Aiur.WireValue F => (cell.2.decode decls).map (fun v => (cell.1, v)))
      typed.entries
  have hlenTyped : typed.entries.length ≤ romCap * (Aiur.Circuit.Erasure.memoryTypes sys).length := by
    have hfm : typed.entries.length ≤
        rom.entries.length * (Aiur.Circuit.Erasure.memoryTypes sys).length := by
      unfold typed Aiur.Circuit.Erasure.typedROM Aiur.WidthROM.toWireROM
      refine length_flatMap_le_mul_cvb _ _ fun entry _ => ?_
      rw [List.length_map]
      exact List.length_filter_le _ _
    exact hfm.trans (Nat.mul_le_mul_right _ hrom)
  have hlen : dec.entries.length ≤ romCap * (Aiur.Circuit.Erasure.memoryTypes sys).length :=
    hlenDec.trans hlenTyped
  have hdepth : IxCC.AiurBackend.BigNatChainBridge.romMaxInlineDepth dec ≤
      maxMemoryInlineDepth decls (Aiur.Circuit.Erasure.memoryTypes sys) := by
    unfold IxCC.AiurBackend.BigNatChainBridge.romMaxInlineDepth
    refine foldl_max_le_cvb (fun p : F × Aiur.Value F =>
      IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth p.2) (Nat.zero_le _) ?_
    intro ⟨addr, v⟩ hmem
    obtain ⟨wire, hwireMem, hwireDec⟩ := Aiur.WireROM.mem_decode.mp hmem
    obtain ⟨_, htyMem, _⟩ := Aiur.WidthROM.mem_toWireROM.mp hwireMem
    unfold Aiur.WireValue.decode at hwireDec
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hwireDec
    obtain ⟨layout, hlay, hrest⟩ := hwireDec
    obtain ⟨decoded, hdec, hite⟩ := hrest
    split at hite
    · simp only [Option.some.injEq] at hite
      subst hite
      have h1 := aiurValInlineDepth_le_layoutInlineDepth layout hdec
      have htyEq : tyInlineDepth decls wire.type = layoutInlineDepth layout := by
        unfold tyInlineDepth; rw [hlay]
      have h2 : tyInlineDepth decls wire.type ≤
          maxMemoryInlineDepth decls (Aiur.Circuit.Erasure.memoryTypes sys) :=
        foldl_max_ge_mem_cvb (tyInlineDepth decls) 0 htyMem
      dsimp only
      omega
    · cases hite
  exact Nat.mul_le_mul hlen hdepth

/-- `ptrSlope * romValDepthBound (cert.compiled.traceROM rom)` is always bounded by
`ptrSlope * effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope romCap`
whenever `rom.entries.length ≤ romCap`. -/
theorem ptrSlope_mul_romValDepthBound_traceROM_le
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id)
    {rom : Aiur.WidthROM Fp} {ptrSlope romCap : Nat} (hrom : rom.entries.length ≤ romCap) :
    ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) ≤
      ptrSlope * effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
        ptrSlope romCap := by
  cases ptrSlope with
  | zero => simp
  | succ s =>
    have hne : (s + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero s)
    simp only [effectiveRomDepthBound, hne, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_le_mul_left (s + 1)
      (romValDepthBound_traceROM_le cert.compiled.system cert.specialized.program.enums hrom)

/-- `ProgramBridge.depthCallBound cert numRows` is definitionally identical to
`BoundHookBelow.groupedCallDepth`. -/
theorem depthCallBound_eq_groupedCallDepth
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id) (numRows : Nat) :
    Ix.Cert.ProgramBridge.depthCallBound cert numRows =
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth numRows
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth :=
  rfl

/-- Monotonicity of `ProgramBridge.depthCallBound cert` in the row count. -/
theorem depthCallBound_le_groupedCallDepth
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id) {numRows rowCap : Nat}
    (hrows : numRows ≤ rowCap) :
    Ix.Cert.ProgramBridge.depthCallBound cert numRows ≤
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth := by
  rw [depthCallBound_eq_groupedCallDepth]
  unfold IxCC.AiurBackend.BoundHookBelow.groupedCallDepth
  have h1 : numRows * cert.compiled.inlined.program.functions.length ≤
      rowCap * cert.compiled.inlined.program.functions.length :=
    Nat.mul_le_mul_right _ hrows
  have h2 : (numRows * cert.compiled.inlined.program.functions.length) *
        (cert.compiled.inlined.maxExpandDepth + 1) ≤
      (rowCap * cert.compiled.inlined.program.functions.length) *
        (cert.compiled.inlined.maxExpandDepth + 1) :=
    Nat.mul_le_mul_right _ h1
  omega

/-- Automatic `depthCallBound cert numRows + 1 ≤ maxDepth` discharge from
`CertifiedBuild.checkStaticHfuel55 false ... = true`, `numRows ≤ 2^39`, and `2^55 + 1 ≤ maxDepth`. -/
theorem depthCallBound_add_one_le_of_checkStaticHfuel55
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id)
    {minFuel numRows bindSlope bindSlack ptrSlope ptrSlack romDepth maxDepth : Nat}
    (hchk : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55 false minFuel
      cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth 0 bindSlope bindSlack ptrSlope ptrSlack romDepth = true)
    (hrows : numRows ≤ 2 ^ 39)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth) :
    Ix.Cert.ProgramBridge.depthCallBound cert numRows + 1 ≤ maxDepth := by
  unfold IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55 at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨_, hSlopeCap⟩, hSlackCap⟩ := hchk
  unfold Ix.Cert.ProgramBridge.depthCallBound
  have hfn : cert.compiled.inlined.program.functions.length *
      (cert.compiled.inlined.maxExpandDepth + 1) ≤ 2 ^ 15 := by
    have hpos : 1 ≤ bindSlope + 1 := Nat.succ_pos bindSlope
    have hmul : 1 * cert.compiled.inlined.program.functions.length *
        (cert.compiled.inlined.maxExpandDepth + 1) ≤
        (bindSlope + 1) * cert.compiled.inlined.program.functions.length *
        (cert.compiled.inlined.maxExpandDepth + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
    simpa only [Nat.one_mul] using hmul.trans hSlopeCap
  have hlin : (numRows * cert.compiled.inlined.program.functions.length) *
      (cert.compiled.inlined.maxExpandDepth + 1) ≤ 2 ^ 39 * 2 ^ 15 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hrows hfn
  have hexp : cert.compiled.inlined.maxExpandDepth ≤ 2 ^ 54 := by
    have h1 : cert.compiled.inlined.maxExpandDepth ≤
        (bindSlope + 1) * cert.compiled.inlined.maxExpandDepth :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
    omega
  have h54 : 2 ^ 39 * 2 ^ 15 + 2 ^ 54 ≤ 2 ^ 55 := by decide
  omega

/-- Automatic `hfuel` discharge on `cert.compiled.traceROM rom` from
`CertifiedBuild.checkStaticHfuelParametric false rowCap ... = true`, `rom.entries.length ≤ romCap`,
and `numRows ≤ rowCap`. -/
theorem groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id)
    {rom : Aiur.WidthROM Fp} {romCap rowCap minFuel numRows bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hchk : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel
      cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack
      (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope romCap) 0 = true)
    (hrom : rom.entries.length ≤ romCap)
    (hrows : numRows ≤ rowCap) :
    (bindSlope + 1) * Ix.Cert.ProgramBridge.depthCallBound cert numRows +
      Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) ≤ minFuel := by
  have hstatic :=
    IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_grouped_sound hchk hrows
  unfold IxCC.AiurBackend.CertifiedBuild.groupedClockBoundVal at hstatic
  have hptr := ptrSlope_mul_romValDepthBound_traceROM_le cert (ptrSlope := ptrSlope) hrom
  have hmax : Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) ≤
      Nat.max bindSlack
        (ptrSlope * effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          ptrSlope romCap + ptrSlack) :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_right hptr ptrSlack) (Nat.le_max_right _ _)⟩
  exact Nat.le_trans (Nat.add_le_add_left hmax _) hstatic

/-- Automatic `hfuel` discharge on `cert.compiled.traceROM rom` from
`CertifiedBuild.checkStaticHfuel55 false ... = true`, `rom.entries.length ≤ romCap`, and
`numRows ≤ 2^39`. -/
theorem groupedClockBoundVal_le_of_checkStaticHfuel55_traceROM
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id)
    {rom : Aiur.WidthROM Fp} {romCap minFuel numRows bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hchk : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55 false minFuel
      cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth 0
      bindSlope bindSlack ptrSlope ptrSlack
      (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope romCap) = true)
    (hrom : rom.entries.length ≤ romCap)
    (hrows : numRows ≤ 2 ^ 39) :
    (bindSlope + 1) * Ix.Cert.ProgramBridge.depthCallBound cert numRows +
      Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) ≤ minFuel :=
  groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM cert
    (IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_implies_parametric hchk) hrom hrows

/-- Automatic `hfuel` discharge on `cert.compiled.traceROM rom` (unfused, with optional
certified `--const-fold` `+1024` fuel slack) from `checkStaticHfuelParametric false ... constFold = true`. -/
theorem groupedClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id)
    {constFold : Bool} {rom : Aiur.WidthROM Fp}
    {romCap rowCap firMinFuel numRows bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hchk : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap firMinFuel
      cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack
      (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope romCap)
      0 constFold = true)
    (hrom : rom.entries.length ≤ romCap)
    (hrows : numRows ≤ rowCap) :
    (bindSlope + 1) * Ix.Cert.ProgramBridge.depthCallBound cert numRows +
      Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) +
      IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFold ≤ firMinFuel := by
  have hstatic :=
    IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_grouped_sound_constFold hchk hrows
  unfold IxCC.AiurBackend.CertifiedBuild.groupedClockBoundVal at hstatic
  have hptr := ptrSlope_mul_romValDepthBound_traceROM_le cert (ptrSlope := ptrSlope) hrom
  have hmax : Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) ≤
      Nat.max bindSlack
        (ptrSlope * effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          ptrSlope romCap + ptrSlack) :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_right hptr ptrSlack) (Nat.le_max_right _ _)⟩
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hmax _) _) hstatic

/-- Automatic `hfuel` discharge on `cert.compiled.traceROM rom` (`InlineFuse`, with optional
certified `--const-fold` `+1024` fuel slack) from `checkStaticHfuelParametric true ... u32D constFold = true`. -/
theorem inlineFuseClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id)
    {constFold : Bool} {rom : Aiur.WidthROM Fp}
    {romCap rowCap firMinFuel numRows bindSlope bindSlack ptrSlope ptrSlack u32D : Nat}
    (hchk : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap firMinFuel
      cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack
      (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope romCap)
      u32D constFold = true)
    (hrom : rom.entries.length ≤ romCap)
    (hrows : numRows ≤ rowCap) :
    (bindSlope + 1) * (8 * Ix.Cert.ProgramBridge.depthCallBound cert numRows + (15 * u32D + 22)) +
      Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) +
      IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFold ≤ firMinFuel := by
  have hstatic :=
    IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_inlineFuse_sound_constFold hchk hrows
  unfold IxCC.AiurBackend.CertifiedBuild.inlineFuseClockBoundVal
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound at hstatic
  have hptr := ptrSlope_mul_romValDepthBound_traceROM_le cert (ptrSlope := ptrSlope) hrom
  have hmax : Nat.max bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack) ≤
      Nat.max bindSlack
        (ptrSlope * effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          ptrSlope romCap + ptrSlack) :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_right hptr ptrSlack) (Nat.le_max_right _ _)⟩
  have hassoc :
      8 * Ix.Cert.ProgramBridge.depthCallBound cert numRows + (15 * u32D + 22) =
      8 * ((numRows * cert.compiled.inlined.program.functions.length) *
        (cert.compiled.inlined.maxExpandDepth + 1) + cert.compiled.inlined.maxExpandDepth) +
        15 * u32D + 22 := by
    unfold Ix.Cert.ProgramBridge.depthCallBound
    omega
  rw [hassoc]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hmax _) _) hstatic

end StaticTraceROMBound

/-! ## Section 3: Translator Agreement (`FrontRootAgreement`) & Whole-Entry `CertifiedIxVMLinked` -/

/-- Translator agreement contract linking `IxCC.Recheck.FrontFir` back to the pure Lean
verifier `IxCCAiur.IxVM.verify`: for every well-formed `(p, d)`, there exist structured
`IxCC.Src` arguments aligned with `firEncParams P4 desc p :: firEncAddr64Args d` whose
`Src.run` terminates and reads back to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d.lo.w0..d.hi.w7`. -/
structure FrontRootAgreement
    (cfg : IxCC.Recheck.Config) (Psrc : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (front : IxCC.Recheck.FrontFir) (idx : Nat) (srcRoot : IxCC.Src.CId)
    (desc : ParamsDesc) (P4 : Program) : Prop where
  covered : front.CoveredFO cfg c idx 17
  agrees : ∀ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : Addr64),
    p.allKeysLt32 → p.allHintsLt56 → addr64AllLt32 d →
    ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs front srcArgs (firEncParams P4 desc p :: firEncAddr64Args d) ∧
      IxCC.Src.run front.src kSrc srcRoot srcArgs = .ok vSrc ∧
      IxCC.Src.readbackAll front.src vSrc =
        some (.nat (IxCCAiur.IxVM.verify (toPureVerifyParams p)
          d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7))

private theorem firEncBytes_withExports_cvb (P : Program) (es : List FunId)
    (desc : ParamsDesc) :
    ∀ bs, firEncBytes { P with exports := es } desc bs = firEncBytes P desc bs
  | [] => rfl
  | b :: rest => by
    change IxCC.Fir.Val.ctor (ctorInfoAt P desc.bytes.idxCons)
      [.lit (.nat b.toNat), firEncBytes { P with exports := es } desc rest] =
      IxCC.Fir.Val.ctor (ctorInfoAt P desc.bytes.idxCons)
      [.lit (.nat b.toNat), firEncBytes P desc rest]
    rw [firEncBytes_withExports_cvb P es desc rest]

private theorem firEncBytesList_withExports_cvb (P : Program) (es : List FunId)
    (desc : ParamsDesc) :
    ∀ xs, firEncBytesList { P with exports := es } desc xs = firEncBytesList P desc xs
  | [] => rfl
  | (k, bs) :: rest => by
    change IxCC.Fir.Val.ctor (ctorInfoAt P desc.bytesList.idxCons)
      [IxCC.Fir.Val.ctor (ctorInfoAt P desc.bytesPair.idxMk)
        [firEncDigestVal P desc k, firEncBytes { P with exports := es } desc bs],
       firEncBytesList { P with exports := es } desc rest] =
      IxCC.Fir.Val.ctor (ctorInfoAt P desc.bytesList.idxCons)
      [IxCC.Fir.Val.ctor (ctorInfoAt P desc.bytesPair.idxMk)
        [firEncDigestVal P desc k, firEncBytes P desc bs],
       firEncBytesList P desc rest]
    rw [firEncBytes_withExports_cvb, firEncBytesList_withExports_cvb]

private theorem firEncTagsList_withExports_cvb (P : Program) (es : List FunId)
    (desc : ParamsDesc) :
    ∀ xs, firEncTagsList { P with exports := es } desc xs = firEncTagsList P desc xs
  | [] => rfl
  | (k, t) :: rest => by
    change IxCC.Fir.Val.ctor (ctorInfoAt P desc.tagsList.idxCons)
      [IxCC.Fir.Val.ctor (ctorInfoAt P desc.tagsPair.idxMk)
        [firEncDigestVal P desc k, .lit (.nat t)],
       firEncTagsList { P with exports := es } desc rest] =
      IxCC.Fir.Val.ctor (ctorInfoAt P desc.tagsList.idxCons)
      [IxCC.Fir.Val.ctor (ctorInfoAt P desc.tagsPair.idxMk)
        [firEncDigestVal P desc k, .lit (.nat t)],
       firEncTagsList P desc rest]
    rw [firEncTagsList_withExports_cvb]

/-- `ParamsEntry.firEncParams` does not depend on `P.exports`. -/
theorem firEncParams_withExports (P : Program) (es : List FunId)
    (desc : ParamsDesc) (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) :
    firEncParams { P with exports := es } desc p = firEncParams P desc p := by
  change IxCC.Fir.Val.ctor (ctorInfoAt P desc.params.idxMk) _ =
    IxCC.Fir.Val.ctor (ctorInfoAt P desc.params.idxMk) _
  congr 1
  simp only [firEncBytes_withExports_cvb, firEncBytesList_withExports_cvb,
    firEncTagsList_withExports_cvb]

/-- Lift `FrontRootAgreement` on `P4` into `FrontRootAgreement` on `functionsOnly P4`. -/
theorem FrontRootAgreement.ofWithExports
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsDesc} {P4 : Program}
    (hAgree : FrontRootAgreement cfg Psrc c front idx srcRoot desc P4) :
    FrontRootAgreement cfg Psrc c front idx srcRoot desc (functionsOnly P4) where
  covered := hAgree.covered
  agrees := fun p d hKeys hHints hdLt => by
    obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hAgree.agrees p d hKeys hHints hdLt
    rw [← firEncParams_withExports P4 [] desc p] at hArgs
    exact ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩

/-- Bridge a terminating `Fir.run front.fir k root ... = .ok (.lit (.nat 1))` through
`IxCC.Recheck.verify_of_fir_run_one` and `FrontRootAgreement` to `IxCCAiur.IxVM.verify = 1`. -/
theorem verify_eq_one_of_fir_run_one
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : FunId} {desc : ParamsDesc} {P4 : Program}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hFrontAgree : FrontRootAgreement cfg Psrc c front idx srcRoot desc P4)
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d : Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : addr64AllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root (firEncParams P4 desc p :: firEncAddr64Args d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hFrontAgree.agrees p d hKeys hHints hdLt
  exact IxCC.Recheck.verify_of_fir_run_one hFront hsrc hexp hArgs hFrontAgree.covered
    ⟨kSrc, vSrc, hSrcRun, hRb⟩ hrun

/-- Build-option record audited by the compiled IxVM certified-build gate.
Explicitly tracks guarded fast paths (`fastGoldilocksAdd`, `fastGoldilocksLimbs`) and FIR
constant folding (`constFold`) alongside their verification flags so certified theorems
cannot cover an unchecked build configuration. -/
structure IxVMBuildOptions where
  compression : IxCC.AiurBackend.Driver.CompressionOptions
  constFold : Bool
  guardedGlMulChecked : Bool
  guardedGlAddChecked : Bool := false
  constFoldChecked : Bool := false
  deriving BEq, DecidableEq, Repr

/-- Decidable certified-build policy for compiled IxVM. -/
def IxVMBuildOptions.ok (opts : IxVMBuildOptions) : Bool :=
  opts.compression.bigNatProofFragment &&
  (!opts.compression.fastGoldilocksAdd || opts.guardedGlAddChecked) &&
  (!opts.compression.fastGoldilocksLimbs || opts.guardedGlMulChecked) &&
  (!opts.constFold || opts.constFoldChecked)

/-- Canonical certified production build options for compiled IxVM (all optional fast paths off). -/
def IxVMBuildOptions.productionCertified (entryName? : Option String := none) :
    IxVMBuildOptions :=
  { compression :=
      { entryName := entryName?
        assertOk := false
        emulateGoldilocks := false
        linkBlake3 := true
        witnessIO := true
        fastGoldilocksLimbs := false
        fastGoldilocksAdd := false
        bigNatProofFragment := true }
    constFold := false
    guardedGlMulChecked := false
    guardedGlAddChecked := false
    constFoldChecked := false }

/-- Optimized certified production build options for compiled IxVM: enables guarded Goldilocks
limb multiplication, guarded Goldilocks limb addition, and FIR constant folding with all
verification flags set. -/
def IxVMBuildOptions.productionOptimized (entryName? : Option String := none) :
    IxVMBuildOptions :=
  { compression :=
      { entryName := entryName?
        assertOk := false
        emulateGoldilocks := false
        linkBlake3 := true
        witnessIO := true
        fastGoldilocksLimbs := true
        fastGoldilocksAdd := true
        bigNatProofFragment := true }
    constFold := true
    guardedGlMulChecked := true
    guardedGlAddChecked := true
    constFoldChecked := true }

theorem IxVMBuildOptions.productionCertified_ok (entryName? : Option String) :
    (IxVMBuildOptions.productionCertified entryName?).ok = true := rfl

theorem IxVMBuildOptions.productionOptimized_ok (entryName? : Option String) :
    (IxVMBuildOptions.productionOptimized entryName?).ok = true := rfl

/-- Produce a `BigBoundSoundRelative ... 0 0` binding contract for a guarded Goldilocks
limb-addition function (`--goldilocks-limb-add`) directly usable in `CertifiedIxVMLinked.hBound`. -/
theorem guardedGlAdd_binding_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {g : FunId} {s : Aiur.Generic.Source Fp}
    (r : IxCC.AiurBackend.BigNatGlAdd.RetainedAdd P cert sched g) {fuel : Nat}
    (hchk : IxCC.AiurBackend.SelectedAddContract.checkGuardedAdd s r fuel = true) :
    BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0 :=
  IxCC.AiurBackend.SelectedAddContract.guardedAddRelative r hchk

/-- Decidable certified-build gate over a `Driver.TypedLinked` and its lowered internal FIR. -/
def checkIxVMCertifiedLinked (l : IxCC.AiurBackend.Driver.TypedLinked) (opts : IxVMBuildOptions)
    (PWorkLower : Program) (cert : ShapeCert) : Bool :=
  let s := l.prepared.environment.source
  opts.ok &&
  l.shapeAccepted &&
  !l.bigNatPlan.isEmpty &&
  bigCoreProgram PWorkLower cert l.bigNatPlan &&
  IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s &&
  IxCC.AiurBackend.Blake3Spec.checkBlake3World s &&
  IxCC.AiurBackend.WitnessIO.checkIxvmIOFunctions s

theorem checkIxVMCertifiedLinked_spec {l : IxCC.AiurBackend.Driver.TypedLinked}
    {opts : IxVMBuildOptions} {PWorkLower : Program} {cert : ShapeCert}
    (h : checkIxVMCertifiedLinked l opts PWorkLower cert = true) :
    opts.ok = true ∧
    l.shapeAccepted = true ∧
    l.bigNatPlan.isEmpty = false ∧
    bigCoreProgram PWorkLower cert l.bigNatPlan = true ∧
    IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true ∧
    IxCC.AiurBackend.Blake3Spec.checkBlake3World l.prepared.environment.source = true ∧
    IxCC.AiurBackend.WitnessIO.checkIxvmIOFunctions l.prepared.environment.source = true := by
  simp only [checkIxVMCertifiedLinked, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Whole-entry certified IxVM compiler certificate over a `Driver.TypedLinked` artifact. -/
structure CertifiedIxVMLinked (front : IxCC.AiurBackend.Driver.Front) (idx : Nat) where
  linked : IxCC.AiurBackend.Driver.TypedLinked
  opts : IxVMBuildOptions
  publicEntry : String
  paramsEntry : String
  levels : IxCC.Recheck.FrontFir
  hRunFir : IxCC.Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  rootAddr : IxCC.Ixon.Address
  srcRoot : IxCC.Src.CId
  root : FunId
  hSrcRoot : levels.src.roots[idx]? = some (rootAddr, srcRoot)
  hFirExport : levels.fir.exports[idx]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PBase : Program
  P4 : Program
  fplan : IxCC.AiurBackend.FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirChain levels.fir P1 P2 P3 PBase fplan firMinFuel isDead origOf
  hRetained : fplan.get? root = none
  shape : ShapeCert
  constFoldStep : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 shape opts.constFold
  hFuelSlack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack opts.constFold ≤ firMinFuel
  sched : CircuitSchedule
  lp : LoweredProgram
  bindings : List (FunId × String)
  wBig : World Fp
  bindSlope : Nat
  bindSlack : Nat
  hGate : checkIxVMCertifiedLinked linked opts (functionsOnly P4) shape = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan
    wBig (bindings.map Prod.fst)
  hBound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (functionsOnly P4) shape linked.bigNatPlan wBig
      g chip bindSlope bindSlack
  fd : Fun
  hFun : (functionsOnly P4).fun? root = some fd
  hSz : root < (functionsOnly P4).size
  desc : ParamsDesc
  hDesc : desc.matches (functionsOnly P4) shape root = true
  hClean : paramsBigRepClean (functionsOnly P4) shape linked.bigNatPlan desc root = true
  hIxIO : IxVMIOWorld wBig
  hReaders : ParamsReadersWorld wBig desc
  hParamsEntry : WorldHasFn wBig paramsEntry paramsEntryParamNames
    (IxCC.AiurBackend.Lower.qualifyExprF Fp (paramsEntryBody desc (funName root)))
  hEntryTransfer : ∀ (d : Fields16) (h' : Heap Fp),
    EvalFn linked.prepared.environment.source.world publicEntry
      [.tuple (List.ofFn fun i => .field (d i))] [] (.tuple []) h' →
    ∃ hBig', EvalFn wBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontRootAgreement front.cfg front.input.program front.cert levels idx srcRoot desc
    (functionsOnly P4)

/-- Extract `IxCCAiur.IxVM.verify = 1` (with all-channel `ByteListOk` and `< 2^32` / `< 2^56`
bounds) from any accepted `EvalFn` on `c.publicEntry [.tuple (List.ofFn fun i => .field (d16 i))]`
under a depth-bounded `ptrEq` clock budget. -/
theorem CertifiedIxVMLinked.verify_eq_one_bounded
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {d16 : Fields16} {h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      c.publicEntry [.tuple (List.ofFn fun i => .field (d16 i))] [] (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  obtain ⟨_, _, hne, hbc, _, _, _⟩ := checkIxVMCertifiedLinked_spec c.hGate
  obtain ⟨hBig', evBig⟩ := c.hEntryTransfer d16 h' ev
  obtain ⟨depth, H, hExt, hcap, hfuel, evN⟩ := hDepth d16 hBig' evBig
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_constFold_firChain c.firChain c.constFoldStep c.hFuelSlack
      fieldCompatible64_goldilocks c.hLow hne hbc c.hIxIO c.hFun c.hSz c.hRetained hexp0
      c.desc c.hDesc c.hClean c.hParamsEntry c.hReaders hExt hbud c.hBound hcap evN hfuel
  have hdEq : d = addr64OfFields16 d16 := addr64_eq_of_addr64ToFields hds hdLt
  subst hdEq
  have hv := verify_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

/-! ## Section 3b: Depth-Capped `CertifiedIxVMLinkedBelow` (Eliminates Open `hDepth`!) -/

/-- **Depth-Capped Whole-Entry Certified IxVM Certificate (`CertifiedIxVMLinkedBelow`):**
Generalizes `CertifiedIxVMLinked` to:
- accept `CodecBytesBoundSound.BigBoundHookBelow ... maxDepth` (including `CertifiedBindings23Cert`
  across all 23 certified bindings via `BoundHookBelow`),
- support both non-empty and empty `BigNatPlan`,
- support arbitrary public entry argument ABI `argsOf` (both the `[Field; 16]` tuple ABI and the
  16-scalar-field `--params-entry` ABI `fun d => (List.ofFn d).map .field`), and
- carry a depth- and heap-extension-preserving entry transfer `hEntryTransferN`, enabling automatic
  discharge of `hDepth`, `Heap.Extends`, `valCap ≤ romValDepthBound`, and `hfuel` from CertiFRI's
  bounded `EvalFnBounded` + `HeapInROM` extraction with ZERO open `hDepth` hypothesis! -/
structure CertifiedIxVMLinkedBelow (front : IxCC.AiurBackend.Driver.Front) (idx : Nat)
    (argsOf : Fields16 → List (SourceValue Fp))
    (entryDepthSlope : Nat := 1) (entryDepthSlack : Nat := 0) where
  linked : IxCC.AiurBackend.Driver.TypedLinked
  publicEntry : String
  paramsEntry : String
  levels : IxCC.Recheck.FrontFir
  hRunFir : IxCC.Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  rootAddr : IxCC.Ixon.Address
  srcRoot : IxCC.Src.CId
  root : FunId
  hSrcRoot : levels.src.roots[idx]? = some (rootAddr, srcRoot)
  hFirExport : levels.fir.exports[idx]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PSplit : Program
  PBase : Program
  P4 : Program
  fplan : IxCC.AiurBackend.FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirChain levels.fir P1 P2 P3 PSplit fplan firMinFuel isDead origOf
  deadJpStep : IxCC.AiurBackend.FirPassCompose.DeadJpStep PSplit PBase
  hRetained : fplan.get? root = none
  shape : ShapeCert
  constFoldFlag : Bool
  constFoldStep : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 shape constFoldFlag
  hFuelSlack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFoldFlag ≤ firMinFuel
  sched : CircuitSchedule
  lp : LoweredProgram
  boundFids : List FunId
  wBig : World Fp
  bindSlope : Nat
  bindSlack : Nat
  maxDepth : Nat
  hBigCore : bigCoreProgram (functionsOnly P4) shape linked.bigNatPlan = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan
    wBig boundFids
  hBound : linked.bigNatPlan.isEmpty = false →
    BigBoundHookBelow (functionsOnly P4) shape linked.bigNatPlan
      wBig boundFids (some (bindSlope, bindSlack)) maxDepth
  hEmpty : linked.bigNatPlan.isEmpty = true → boundFids = []
  fd : Fun
  hFun : (functionsOnly P4).fun? root = some fd
  hSz : root < (functionsOnly P4).size
  desc : ParamsDesc
  hDesc : desc.matches (functionsOnly P4) shape root = true
  hClean : paramsBigRepClean (functionsOnly P4) shape linked.bigNatPlan desc root = true
  hIxIO : IxVMIOWorld wBig
  hReaders : ParamsReadersWorld wBig desc
  hParamsEntry : WorldHasFn wBig paramsEntry paramsEntryParamNames
    (IxCC.AiurBackend.Lower.qualifyExprF Fp (paramsEntryBody desc (funName root)))
  hEntryTransferN : ∀ (depth : Nat) (d : Fields16) (h' : Heap Fp),
    EvalFnN linked.prepared.environment.source.world depth publicEntry
      (argsOf d) [] (.tuple []) h' →
    ∃ (dBig : Nat) (hBig' : Heap Fp),
      dBig ≤ entryDepthSlope * depth + entryDepthSlack ∧
      Heap.Extends hBig' h' ∧
      EvalFnN wBig dBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontRootAgreement front.cfg front.input.program front.cert levels idx srcRoot desc
    (functionsOnly P4)

/-- Lift any non-const-folded `CertifiedIxVMLinked` equipped with a depth- and
heap-extension-preserving entry transfer into `CertifiedIxVMLinkedBelow` at any `maxDepth`
(e.g. `natLimit = 2^56`). -/
def CertifiedIxVMLinked.toBelow
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx) (maxDepth : Nat)
    (hNoCF : c.opts.constFold = false)
    (hEntryTransferN : ∀ (depth : Nat) (d : Fields16) (h' : Heap Fp),
      EvalFnN c.linked.prepared.environment.source.world depth c.publicEntry
        [.tuple (List.ofFn fun i => .field (d i))] [] (.tuple []) h' →
      ∃ (dBig : Nat) (hBig' : Heap Fp),
        dBig ≤ depth ∧
        Heap.Extends hBig' h' ∧
        EvalFnN c.wBig dBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig') :
    CertifiedIxVMLinkedBelow front idx (fun d => [.tuple (List.ofFn fun i => .field (d i))]) where
  linked := c.linked
  publicEntry := c.publicEntry
  paramsEntry := c.paramsEntry
  levels := c.levels
  hRunFir := c.hRunFir
  rootAddr := c.rootAddr
  srcRoot := c.srcRoot
  root := c.root
  hSrcRoot := c.hSrcRoot
  hFirExport := c.hFirExport
  P1 := c.P1
  P2 := c.P2
  P3 := c.P3
  PSplit := c.PBase
  PBase := c.PBase
  P4 := c.P4
  fplan := c.fplan
  minFuel := c.firMinFuel
  firMinFuel := c.firMinFuel
  isDead := c.isDead
  origOf := c.origOf
  firChain := c.firChain
  deadJpStep := .refl c.PBase
  hRetained := c.hRetained
  shape := c.shape
  constFoldFlag := false
  constFoldStep := hNoCF ▸ c.constFoldStep
  hFuelSlack := Nat.le_refl c.firMinFuel
  sched := c.sched
  lp := c.lp
  boundFids := c.bindings.map Prod.fst
  wBig := c.wBig
  bindSlope := c.bindSlope
  bindSlack := c.bindSlack
  maxDepth := maxDepth
  hBigCore := (checkIxVMCertifiedLinked_spec c.hGate).2.2.2.1
  hLow := c.hLow
  hBound := fun _ =>
    IxCC.AiurBackend.BoundHookBelow.bigBoundHookBelow_of_bigBoundHookCap
      (IxCC.AiurBackend.BoundHookBelow.bigBoundHookCap_of_bigBoundHook maxDepth
        (bigBoundHook_of_relative (Nat.le_refl c.bindSlack) c.hBound))
  hEmpty := fun h => absurd h (by rw [(checkIxVMCertifiedLinked_spec c.hGate).2.2.1]; decide)
  fd := c.fd
  hFun := c.hFun
  hSz := c.hSz
  desc := c.desc
  hDesc := c.hDesc
  hClean := c.hClean
  hIxIO := c.hIxIO
  hReaders := c.hReaders
  hParamsEntry := c.hParamsEntry
  hEntryTransferN := fun depth d h' ev => by
    obtain ⟨dBig, hBig', hdBig, hExt, evBig⟩ := hEntryTransferN depth d h' ev
    exact ⟨dBig, hBig', by simpa only [Nat.one_mul, Nat.add_zero] using hdBig, hExt, evBig⟩
  hFrontAgree := c.hFrontAgree

/-- **Generalized Automatic `hDepth`-Free Compiler-to-PureVerify Bridge
(`verify_eq_one_of_evalFnBounded_opt`):**
Supports arbitrary entry depth amplification `(entryDepthSlope, entryDepthSlack)` (`(1, 0)` unfused,
`(8, 15 * u32D + 22)` fused), certified `DeadJpErase` (0 slack), and certified `--const-fold`
(`+1024` fuel slack when `constFoldFlag = true`). -/
theorem CertifiedIxVMLinkedBelow.verify_eq_one_of_evalFnBounded_opt
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    {entryDepthSlope entryDepthSlack : Nat}
    (c : CertifiedIxVMLinkedBelow front idx argsOf entryDepthSlope entryDepthSlack)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h')
    (hMaxDepth :
      entryDepthSlope * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
        entryDepthSlack ≤ c.maxDepth)
    (hFuel :
      (c.bindSlope + 1) *
          (entryDepthSlope * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
            entryDepthSlack) +
        Nat.max c.bindSlack
          (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
            ptrSlack) +
        IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack c.constFoldFlag ≤ c.firMinFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  have evN := EvalFnN.ofEvalFnBounded evB
  obtain ⟨dBig, hBig', hdBig, hExt, evBig⟩ := c.hEntryTransferN _ d16 h' evN
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
      (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
      BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
        (bigFast (functionsOnly c.P4) c.shape) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤
        IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) :=
    fun _ _ _ hptr hbtvr =>
      IxCC.AiurBackend.BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound
        hromValid hcells hptr hbtvr
  have hdBigCap : dBig ≤ c.maxDepth := hdBig.trans hMaxDepth
  let kBudget :=
    (c.bindSlope + 1) * dBig +
      Nat.max c.bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack)
  have hSlack : kBudget + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack c.constFoldFlag ≤
      c.firMinFuel := by
    have hmul : (c.bindSlope + 1) * dBig ≤
        (c.bindSlope + 1) *
          (entryDepthSlope * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
            entryDepthSlack) :=
      Nat.mul_le_mul_left (c.bindSlope + 1) hdBig
    dsimp only [kBudget]
    omega
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, _, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_constFold_firChain_below c.firChain c.deadJpStep
      c.constFoldStep hSlack fieldCompatible64_goldilocks c.hLow
      c.hBigCore c.hIxIO c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean
      c.hParamsEntry c.hReaders hExt hbud c.hBound c.hEmpty hdBigCap hcap evBig (Nat.le_refl kBudget)
  have hdEq : d = addr64OfFields16 d16 := addr64_eq_of_addr64ToFields hds hdLt
  subst hdEq
  have hv := verify_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

/-- **Automatic `hDepth`-Free Compiler-to-PureVerify Bridge (`verify_eq_one_of_evalFnBounded`):**
Directly lifts any CertiFRI/Aiur-extracted `EvalFnBounded` at `depthCallBound cert rows.length`
with `HeapInROM (cert.compiled.traceROM rom) h'` and `(cert.compiled.traceROM rom).Valid` to
`IxCCAiur.IxVM.verify = 1` with all-channel `ByteListOk`, discharging `Heap.Extends` and
`valCap ≤ romValDepthBound` automatically via `btvr_firValCtorDepth_le_romValDepthBound`. -/
theorem CertifiedIxVMLinkedBelow.verify_eq_one_of_evalFnBounded
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h')
    (hMaxDepth : Ix.Cert.ProgramBridge.depthCallBound cert rows.length ≤ c.maxDepth)
    (hFuel :
      (c.bindSlope + 1) * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
        Nat.max c.bindSlack
          (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
            ptrSlack) ≤ c.minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded_opt cert hbud hcells hromValid evB
    (by simpa only [Nat.one_mul, Nat.add_zero] using hMaxDepth)
    (by
      have h1 := Nat.add_le_add_right hFuel
        (IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack c.constFoldFlag)
      simpa only [Nat.one_mul, Nat.add_zero] using h1.trans c.hFuelSlack)

/-- **Static Parametric `hfuel` Discharge (`verify_eq_one_of_checkStaticHfuelParametric`):**
Discharges ALL depth, ROM-depth, and fuel hypotheses from two purely static checks:
- `groupedCallDepth (2^39) fnCount maxExpand ≤ c.maxDepth`, and
- `CertifiedBuild.checkStaticHfuelParametric false (2^39) c.minFuel fnCount maxExpand c.bindSlope c.bindSlack ptrSlope ptrSlack (effectiveRomDepthBound ...) 0 = true`.
Works for arbitrary `bindSlope` (including real `IxVM::verify` with `blake3.hash*` `bindSlope = 63`
at `c.minFuel = 2^61` and `c.maxDepth = natLimit = 2^56`). -/
theorem CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hromLen : rom.entries.length ≤ 2 ^ 39)
    (hrowsLen : rows.length ≤ 2 ^ 39)
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded cert hbud hcells hromValid evB
    ((depthCallBound_le_groupedCallDepth cert hrowsLen).trans hDepthCap)
    (groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM cert hHfuel hromLen hrowsLen)

/-- **Static Parametric `hfuel` Discharge (Unfused + Certified `DeadJpErase` + `--const-fold`):**
Discharges ALL depth, ROM-depth, and fuel (`+ constFoldFuelSlack c.constFoldFlag`) hypotheses
at `rowCap = 2^39` directly from `checkStaticHfuelParametric false (2^39) c.firMinFuel ... 0 c.constFoldFlag = true`,
supporting both `c.constFoldFlag = false` and `c.constFoldFlag = true` (Interface I2). -/
theorem CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric_constFold
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hromLen : rom.entries.length ≤ 2 ^ 39)
    (hrowsLen : rows.length ≤ 2 ^ 39)
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded_opt cert hbud hcells hromValid evB
    (by
      simpa only [Nat.one_mul, Nat.add_zero] using
        (depthCallBound_le_groupedCallDepth cert hrowsLen).trans hDepthCap)
    (by
      simpa only [Nat.one_mul, Nat.add_zero] using
        groupedClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM
          cert hHfuel hromLen hrowsLen)

/-- **Static Parametric `hfuel` Discharge (`InlineFuse` + optional `--const-fold`):**
Discharges ALL `8×`-amplified depth (`8 * d + 15 * u32D + 22 ≤ c.maxDepth`), ROM-depth, and
fuel (`+ constFoldFuelSlack c.constFoldFlag`) hypotheses from two purely static checks at
arbitrary verifier-enforced `rowCap` (e.g., `rowCap = 2^37`, `u32D = 16`, `firMinFuel = 2^61`):
- `inlineFuseDepthBound u32D (groupedCallDepth rowCap fnCount maxExpand) ≤ c.maxDepth`, and
- `checkStaticHfuelParametric true rowCap c.firMinFuel fnCount maxExpand c.bindSlope c.bindSlack ptrSlope ptrSlack (effectiveRomDepthBound ... rowCap) u32D c.constFoldFlag = true`. -/
theorem CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric_fused
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf 8 (15 * u32D + 22))
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hromLen : rom.entries.length ≤ rowCap)
    (hrowsLen : rows.length ≤ rowCap)
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded_opt cert hbud hcells hromValid evB
    (by
      have hd := depthCallBound_le_groupedCallDepth cert hrowsLen
      unfold IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound at hDepthCap
      omega)
    (inlineFuseClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM
      cert hHfuel hromLen hrowsLen)

/-- **Static `2^55` `hfuel` Discharge (`verify_eq_one_of_checkStaticHfuel55`):**
Specialized corollary discharging BOTH `hDepthCap` and `hHfuel` directly from
`CertifiedBuild.checkStaticHfuel55 false ... = true` and `2^55 + 1 ≤ c.maxDepth` (satisfied
immediately at `c.maxDepth = natLimit = 2^56`). -/
theorem CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuel55
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hMaxDepth : 2 ^ 55 + 1 ≤ c.maxDepth)
    (hHfuel55 :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55 false c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        = true)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hromLen : rom.entries.length ≤ 2 ^ 39)
    (hrowsLen : rows.length ≤ 2 ^ 39)
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded cert hbud hcells hromValid evB
    (Nat.le_of_succ_le (depthCallBound_add_one_le_of_checkStaticHfuel55 cert hHfuel55 hrowsLen hMaxDepth))
    (groupedClockBoundVal_le_of_checkStaticHfuel55_traceROM cert hHfuel55 hromLen hrowsLen)

/-! ## Section 4: Concrete Build-Gate Controls & Axiom Fences -/

-- Certified production build policy accepts canonical/optimized checked configs and rejects unchecked options.
#guard (IxVMBuildOptions.productionCertified (some "IxVM::verify_claim")).ok == true
#guard (IxVMBuildOptions.productionOptimized (some "IxVM::verify_claim")).ok == true
#guard ({ IxVMBuildOptions.productionCertified none with constFold := true }).ok == false
#guard ({ IxVMBuildOptions.productionCertified none with
          compression := { (IxVMBuildOptions.productionCertified none).compression with
            fastGoldilocksAdd := true } }).ok == false
#guard ({ IxVMBuildOptions.productionCertified none with
          compression := { (IxVMBuildOptions.productionCertified none).compression with
            fastGoldilocksLimbs := true } }).ok == false

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.paramsEntry_backward_big_bound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_firChain

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.paramsEntry_backward_big_bound_firChain_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_firChain_below

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.romValDepthBound_traceROM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms romValDepthBound_traceROM_le

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.paramsEntry_backward_big_bound_constFold_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_constFold_firChain

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.paramsEntry_backward_big_bound_constFold_firChain_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_constFold_firChain_below

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.guardedGlAdd_binding_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedGlAdd_binding_sound

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinked.verify_eq_one_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinked.verify_eq_one_bounded

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow.verify_eq_one_of_evalFnBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinkedBelow.verify_eq_one_of_evalFnBounded

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow.verify_eq_one_of_evalFnBounded_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinkedBelow.verify_eq_one_of_evalFnBounded_opt

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric_constFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric_constFold

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric_fused

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinkedBelow.verify_eq_one_of_checkStaticHfuel55

end IxCCAiur.IxVM.CompiledVerifyBridge
