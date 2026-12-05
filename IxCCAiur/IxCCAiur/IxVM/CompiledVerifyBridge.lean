import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.WireLift
import IxCCAiur.ParamsEntrySound
import IxCCAiur.BigNatBoundChain
import IxCCAiur.BigNatChainBridge
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxVMCertChain
import IxCCAiur.Driver
import IxCCAiur.Blake3Spec
import IxCC.Recheck.Proof.StructuredFront

/-! # Compiler-to-PureVerify Bridge for Compiled IxVM (`IxCCAiur.IxVM.CompiledVerifyBridge`)

Bridges the IxCC-to-Aiur compiler backend (`ParamsEntrySound`, `BigNatBoundChain`,
`BigNatChainBridge`, `CertifiedBuild`, `Driver`, `IxCC.Recheck.Proof.StructuredFront`) directly to
the pure certified IxVM verifier `IxCCAiur.IxVM.verify`:

1. **Parameter & Digest Bridges:**
   - `toPureVerifyParams`, `byteListOk_toPureVerifyParams_claim`, and
     `byteListOk_toPureVerifyParams_all` (certifying `WireLift.ByteListOk` on every channel of
     `toPureVerifyParams p`, matching `PartitionGlue.ParamsByteListOk` definitionally).
   - `digestWordsOfFields8` and `digestWords_eq_of_digestToFields` (decoding 8 Goldilocks
     public input words into `Wire.DigestWords`).
2. **`ParamsEntry` + `BigNatBoundChain` + `FirChain` Backward Bridge & Static ROM Depth Bound:**
   - `paramsDataIds`, `dataIdsBigClean`, `paramsBigRepClean`, `btvr_of_tvr_closed`,
     `paramsAndDigest_to_btvrs_valsOk`, and `paramsEntry_backward_big_bound_firChain`.
   - `staticRomValDepthBound` & `romValDepthBound_decodedTraceROM_le_static`: purely compile-time
     upper bound on `BigNatChainBridge.romValDepthBound` for any valid `WidthROM` of length
     `≤ romCap`, eliminating trace-dependent `rom` from fuel arithmetic.
3. **Whole-Entry Certified `--params-entry` IxVM Pipeline (`IxVMBuildOptions`, `FrontRootAgreement`,
   `CertifiedIxVMLinked`):**
   - `checkIxVMCertifiedLinked` enforces the certified-build policy (`bigNatProofFragment = true`,
     `fastGoldilocksAdd = false`, `constFold = false`, non-empty `BigNatPlan`, `bigCoreProgram = true`,
     and checked runtime worlds).
   - `CertifiedIxVMLinked` targets the real `--params-entry` 8-scalar-field ABI
     `((List.ofFn d8).map .field)` (either directly or through a thin passthrough alias such as
     `"IxVM::verify_claim"`), discharges `BigPtrEqClockBudgetRelative` automatically from
     `CertifiedBuild.checkActivePtrEqCtorBounded = true`, and lifts any trace-bounded
     `EvalFnBounded` + `HeapInROM` directly to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d = 1`
     with ZERO universal `hDepth` hypothesis and ZERO `hEntryTransfer`. -/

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
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.ParamsEntry
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire (DigestWords ByteList)

/-- Goldilocks base field shared definitionally with `Driver.F` and `Ix.Cert.MultiStark.Fp`. -/
abbrev Fp : Type := Aiur.Library.U32.Goldilocks.F

/-- Eight Goldilocks public digest words, definitionally equal to `Ix.Cert.IxVMBridge.Digest8`. -/
abbrev Fields8 : Type := Fin 8 → Fp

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

/-- Decode an 8-word Goldilocks public digest into `Wire.DigestWords`. -/
def digestWordsOfFields8 (d : Fields8) : DigestWords :=
  ⟨(d 0).val, (d 1).val, (d 2).val, (d 3).val,
   (d 4).val, (d 5).val, (d 6).val, (d 7).val⟩

private theorem zmod_val_natCast_of_lt32 {n : Nat} (h : n < 2 ^ 32) :
    ((n : Fp).val) = n := by
  have hlt : n < Aiur.Library.U32.Goldilocks.modulus :=
    Nat.lt_trans h (by decide)
  exact ZMod.val_natCast_of_lt hlt

/-- If `List.ofFn d8 = digestToFields (F := Fp) d` and every word of `d` is `< 2^32`, then
`d = digestWordsOfFields8 d8`. -/
theorem digestWords_eq_of_digestToFields {d8 : Fields8} {d : DigestWords}
    (hEq : List.ofFn d8 = digestToFields (F := Fp) d) (hdLt : digestAllLt32 d) :
    d = digestWordsOfFields8 d8 := by
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hdLt
    have hget : ∀ i : Fin 8,
        d8 i = ((digestToNats ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩)[i.val]! : Fp) := by
      intro i
      have h1 := congrArg (fun l => l[i.val]?) hEq
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, digestToFields, List.getElem?_map] at h1
      have hlen : i.val < (digestToNats ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩).length := by
        simp [digestToNats]
      rw [List.getElem?_eq_getElem hlen] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      rw [getElem!_pos (digestToNats ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩) i.val hlen]
      exact h1
    unfold digestWordsOfFields8
    congr 1
    · have e := hget 0; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h0).symm
    · have e := hget 1; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h1).symm
    · have e := hget 2; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h2).symm
    · have e := hget 3; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h3).symm
    · have e := hget 4; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h4).symm
    · have e := hget 5; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h5).symm
    · have e := hget 6; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h6).symm
    · have e := hget 7; dsimp [digestToNats] at e; rw [e]; exact (zmod_val_natCast_of_lt32 h7).symm

/-! ## Section 2: `ParamsEntry` + `BigNatBoundChain` + `FirChain` Bridge -/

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

/-- Lift `paramsAndDigest_to_tvrs_valsOk` into `BTVRs` under `paramsBigRepClean = true`. -/
theorem paramsAndDigest_to_btvrs_valsOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd)
    {desc : ParamsDesc} (hdesc : desc.matches P cert root = true)
    (hclean : paramsBigRepClean P cert plan desc root = true)
    {h : Heap F} {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {vp : SourceValue F}
    {d : DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : IxCC.AiurBackend.ParamsEntry.ParamsRel desc h p vp) (hDig : digestAllLt32 d) :
    BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) root fd)
      (firEncParams P desc p :: firEncDigestArgs d)
      (vp :: (digestToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncDigestArgs d) ∧
    (retBigRep cert plan (bigFast P cert) root).isFieldNat = true := by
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
    | cons shP r1 =>
      cases r1 with
      | nil => rw [hps] at hMatch; cases hMatch
      | cons s0 r2 =>
        cases r2 with
        | nil => rw [hps] at hMatch; cases hMatch
        | cons s1 r3 =>
          cases r3 with
          | nil => rw [hps] at hMatch; cases hMatch
          | cons s2 r4 =>
            cases r4 with
            | nil => rw [hps] at hMatch; cases hMatch
            | cons s3 r5 =>
              cases r5 with
              | nil => rw [hps] at hMatch; cases hMatch
              | cons s4 r6 =>
                cases r6 with
                | nil => rw [hps] at hMatch; cases hMatch
                | cons s5 r7 =>
                  cases r7 with
                  | nil => rw [hps] at hMatch; cases hMatch
                  | cons s6 r8 =>
                    cases r8 with
                    | nil => rw [hps] at hMatch; cases hMatch
                    | cons s7 r9 =>
                      cases r9 with
                      | cons _ _ => rw [hps] at hMatch; cases hMatch
                      | nil =>
                        rw [hps] at hMatch
                        simp only [Bool.and_eq_true] at hMatch
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hMatch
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
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · rw [hPRep]; simp [CleanRep, paramsDataIds]
                        · exact hU32Clean _ hs0
                        · exact hU32Clean _ hs1
                        · exact hU32Clean _ hs2
                        · exact hU32Clean _ hs3
                        · exact hU32Clean _ hs4
                        · exact hU32Clean _ hs5
                        · exact hU32Clean _ hs6
                        · exact hU32Clean _ hs7
  have hRetEq : retBigRep cert plan (bigFast P cert) root =
      .base (repOf P cert (scanFeatures P) (cert.fn root).ret) := by
    unfold retBigRep
    rw [hRetRepEq]
    cases repOf P cert (scanFeatures P) (cert.fn root).ret with
    | nat _ => simp [hNotBigRet]
    | _ => rfl
  refine ⟨hParamEq ▸ btvrs_of_tvrs_closed hDidsClean hCleanParams htvrs, hvalsOk, ?_⟩
  rw [hRetEq]
  exact hretFn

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
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ minFuel ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (firEncParams (functionsOnly P4) desc p :: firEncDigestArgs d) =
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

end BigParamsBridge

/-! ## Section 2b: Static Compile-Time ROM Pigeonhole Depth Bound -/

section StaticRomBound

mutual

/-- Maximum inline `.construct` nesting depth of any `Aiur.Value` decoded from `layout`. -/
def layoutInlineDepth : Aiur.Layout → Nat
  | .field => 0
  | .ptr _ => 0
  | .tuple ls => layoutListInlineDepth ls
  | .enum _ cs => 1 + layoutCtorsInlineDepth cs
termination_by layout => sizeOf layout

/-- Maximum inline constructor depth across a list of `Aiur.Layout`s. -/
def layoutListInlineDepth : List Aiur.Layout → Nat
  | [] => 0
  | l :: ls => Nat.max (layoutInlineDepth l) (layoutListInlineDepth ls)
termination_by ls => sizeOf ls

/-- Maximum inline constructor depth across the payloads of an enum's constructors. -/
def layoutCtorsInlineDepth : List (String × Aiur.Layout) → Nat
  | [] => 0
  | (_, l) :: rest => Nat.max (layoutInlineDepth l) (layoutCtorsInlineDepth rest)
termination_by cs => sizeOf cs

end

mutual

private theorem aiurValInlineDepth_le_layoutInlineDepth
    {F : Type} [NatCast F] [Zero F] [DecidableEq F] :
    ∀ (layout : Aiur.Layout) (ws : List F) (v : Aiur.Value F),
      layout.decode ws = some v →
      IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth v ≤ layoutInlineDepth layout
  | .field, ws, v, h => by
    cases ws with
    | nil => simp [Aiur.Layout.decode] at h
    | cons x rest =>
      cases rest with
      | nil =>
        simp [Aiur.Layout.decode] at h
        subst h
        simp [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
      | cons _ _ => simp [Aiur.Layout.decode] at h
  | .ptr target, ws, v, h => by
    cases ws with
    | nil => simp [Aiur.Layout.decode] at h
    | cons x rest =>
      cases rest with
      | nil =>
        simp [Aiur.Layout.decode] at h
        subst h
        simp [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
      | cons _ _ => simp [Aiur.Layout.decode] at h
  | .tuple ls, ws, v, h => by
    rw [Aiur.Layout.decode] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨vs, hdec, rfl⟩ := h
    simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
    exact aiurValListInlineDepth_le_layoutListInlineDepth ls ws vs hdec
  | .enum name cs, ws, v, h => by
    rw [Aiur.Layout.decode] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨⟨tag, payload⟩, _, hif⟩ := h
    split at hif
    · obtain ⟨⟨ctor, args⟩, hctor, hv⟩ := Option.bind_eq_some_iff.mp hif
      injection hv with hvEq
      subst hvEq
      simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth, layoutInlineDepth]
      exact Nat.add_le_add_left
        (aiurValListInlineDepth_le_decodeConstructor cs tag payload 0 ctor args hctor) 1
    · cases hif
termination_by layout _ _ _ => sizeOf layout

private theorem aiurValListInlineDepth_le_layoutListInlineDepth
    {F : Type} [NatCast F] [Zero F] [DecidableEq F] :
    ∀ (ls : List Aiur.Layout) (ws : List F) (vs : List (Aiur.Value F)),
      Aiur.Layout.decodeList ls ws = some vs →
      IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth vs ≤ layoutListInlineDepth ls
  | [], ws, vs, h => by
    cases ws with
    | nil =>
      simp [Aiur.Layout.decodeList] at h
      subst h
      simp [IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth, layoutListInlineDepth]
    | cons _ _ => simp [Aiur.Layout.decodeList] at h
  | l :: ls, ws, vs, h => by
    rw [Aiur.Layout.decodeList] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, rest, hrest, rfl⟩ := h
    simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth, layoutListInlineDepth]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (aiurValInlineDepth_le_layoutInlineDepth l _ v hv) (Nat.le_max_left _ _),
       Nat.le_trans (aiurValListInlineDepth_le_layoutListInlineDepth ls _ rest hrest)
         (Nat.le_max_right _ _)⟩
termination_by ls _ _ _ => sizeOf ls

private theorem aiurValListInlineDepth_le_decodeConstructor
    {F : Type} [NatCast F] [Zero F] [DecidableEq F] :
    ∀ (cs : List (String × Aiur.Layout)) (tag : F) (payload : List F) (idx : Nat)
      (ctor : String) (args : List (Aiur.Value F)),
      Aiur.Layout.decodeConstructor cs tag payload idx = some (ctor, args) →
      IxCC.AiurBackend.BigNatChainBridge.aiurValListInlineDepth args ≤ layoutCtorsInlineDepth cs
  | [], _, _, _, _, _, h => by simp [Aiur.Layout.decodeConstructor] at h
  | (cname, l) :: rest, tag, payload, idx, ctor, args, h => by
    rw [Aiur.Layout.decodeConstructor] at h
    split at h
    · cases hdec : l.decode (payload.take l.width) with
      | none => simp [hdec] at h
      | some v =>
        rw [hdec] at h
        cases v with
        | tuple args' =>
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          split at h
          · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have hle := aiurValInlineDepth_le_layoutInlineDepth l _ (.tuple args') hdec
            simp only [IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth] at hle
            simp only [layoutCtorsInlineDepth]
            exact Nat.le_trans hle (Nat.le_max_left _ _)
          · cases h
        | field _ | ptr _ _ | construct _ _ _ => simp [Option.bind_eq_bind] at h
    · simp only [layoutCtorsInlineDepth]
      exact Nat.le_trans
        (aiurValListInlineDepth_le_decodeConstructor rest tag payload (idx + 1) ctor args h)
        (Nat.le_max_right _ _)
termination_by cs _ _ _ _ _ _ => sizeOf cs

end

/-- Static inline constructor depth of an `Aiur.Ty` under `decls`. -/
def tyInlineDepth (decls : Aiur.Declarations) (t : Aiur.Ty) : Nat :=
  match (decls.layout t).toOption with
  | none => 0
  | some l => layoutInlineDepth l

/-- Static compile-time upper bound on `romMaxInlineDepth` across all memory types `types`. -/
def staticRomMaxInlineDepth (decls : Aiur.Declarations) (types : List Aiur.Ty) : Nat :=
  types.foldl (fun acc t => Nat.max acc (tyInlineDepth decls t)) 0

/-- Static compile-time upper bound on the number of entries in `types` sharing any single
wire width under `decls`. -/
def staticWidthMultiplicity (decls : Aiur.Declarations) (types : List Aiur.Ty) : Nat :=
  types.foldl (fun acc t =>
    match (decls.layout t).toOption with
    | none => acc
    | some l =>
      Nat.max acc
        (types.filter fun t' => (decls.layout t').toOption.map Aiur.Layout.width == some l.width).length) 0

/-- Purely static compile-time upper bound on `BigNatChainBridge.romValDepthBound` for any
valid `WidthROM` of at most `romCap` entries decoded under `(decls, sys)`. -/
def staticRomValDepthBound (decls : Aiur.Declarations) (sys : Aiur.Circuit.System Fp)
    (romCap : Nat) : Nat :=
  (romCap * staticWidthMultiplicity sys.enums (Aiur.Circuit.Erasure.memoryTypes sys)) *
    staticRomMaxInlineDepth decls (Aiur.Circuit.Erasure.memoryTypes sys)

private theorem foldl_max_le_bound {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldl (fun acc x => Nat.max acc (f x)) init ≤ B
  | [], _, hinit, _ => hinit
  | x :: xs, init, hinit, hall =>
    foldl_max_le_bound f B xs (Nat.max init (f x))
      (Nat.max_le.mpr ⟨hinit, hall x List.mem_cons_self⟩)
      (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem foldl_max_ge_init_s {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | _ :: xs, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init_s f xs _)

private theorem foldl_max_ge_mem_s {α : Type} (f : α → Nat) :
    ∀ {xs : List α} (init : Nat) {x : α}, x ∈ xs →
      f x ≤ xs.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, h => nomatch h
  | _ :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init_s f ys _)
    · exact foldl_max_ge_mem_s f _ hmem

private theorem foldl_widthMult_ge_init (decls : Aiur.Declarations) (types : List Aiur.Ty) :
    ∀ (xs : List Aiur.Ty) (init : Nat),
      init ≤ xs.foldl (fun acc t =>
        match (decls.layout t).toOption with
        | none => acc
        | some l =>
          Nat.max acc
            (types.filter fun t' => (decls.layout t').toOption.map Aiur.Layout.width == some l.width).length) init
  | [], _ => Nat.le_refl _
  | t :: xs, init => by
    simp only [List.foldl_cons]
    cases (decls.layout t).toOption with
    | none => exact foldl_widthMult_ge_init decls types xs init
    | some l =>
      exact Nat.le_trans (Nat.le_max_left _ _) (foldl_widthMult_ge_init decls types xs _)

private theorem foldl_widthMult_ge_mem (decls : Aiur.Declarations) (types : List Aiur.Ty) :
    ∀ {xs : List Aiur.Ty} (init : Nat) {t : Aiur.Ty} {l : Aiur.Layout},
      t ∈ xs → (decls.layout t).toOption = some l →
      (types.filter fun t' => (decls.layout t').toOption.map Aiur.Layout.width == some l.width).length ≤
        xs.foldl (fun acc t0 =>
          match (decls.layout t0).toOption with
          | none => acc
          | some l0 =>
            Nat.max acc
              (types.filter fun t' => (decls.layout t').toOption.map Aiur.Layout.width == some l0.width).length) init
  | [], _, _, _, h, _ => nomatch h
  | t0 :: ys, init, t, l, ht, hl => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · rw [hl]
      exact Nat.le_trans (Nat.le_max_right _ _) (foldl_widthMult_ge_init decls types ys _)
    · exact foldl_widthMult_ge_mem decls types _ hmem hl

private theorem length_flatMap_le_mul {α β : Type} (f : α → List β) (B : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ B) →
      (xs.flatMap f).length ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hall x List.mem_cons_self
    have hxs := length_flatMap_le_mul f B xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * B) B]
    exact Nat.add_le_add hx hxs

/-- **Static Trace-Independent ROM Depth Bound:**
for any `WidthROM` of at most `romCap` entries, `romValDepthBound` of its typed decoded ROM is
bounded unconditionally by the compile-time constant `staticRomValDepthBound decls sys romCap`. -/
theorem romValDepthBound_decodedTraceROM_le_static
    (decls : Aiur.Declarations) (sys : Aiur.Circuit.System Fp)
    {rom : Aiur.WidthROM Fp} {romCap : Nat}
    (hromLen : rom.entries.length ≤ romCap) :
    IxCC.AiurBackend.BigNatChainBridge.romValDepthBound
      ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls) ≤
      staticRomValDepthBound decls sys romCap := by
  unfold IxCC.AiurBackend.BigNatChainBridge.romValDepthBound staticRomValDepthBound
  set types := Aiur.Circuit.Erasure.memoryTypes sys
  have hlen1 : ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls).entries.length ≤
      (Aiur.Circuit.Erasure.typedROM sys rom).entries.length := by
    unfold Aiur.WireROM.decode
    exact List.length_filterMap_le _ _
  have hlen2 : (Aiur.Circuit.Erasure.typedROM sys rom).entries.length ≤
      rom.entries.length * staticWidthMultiplicity sys.enums types := by
    unfold Aiur.Circuit.Erasure.typedROM Aiur.WidthROM.toWireROM
    refine length_flatMap_le_mul _ _ rom.entries (fun p _ => ?_)
    rw [List.length_map]
    cases hfilt : types.filter (fun type => (sys.enums.layout type).toOption.map Aiur.Layout.width == some p.2.length) with
    | nil => exact Nat.zero_le _
    | cons t0 rest =>
      have ht0Mem : t0 ∈ types.filter (fun type =>
          (sys.enums.layout type).toOption.map Aiur.Layout.width == some p.2.length) := by
        rw [hfilt]; exact List.mem_cons_self
      obtain ⟨ht0Types, ht0Width⟩ := List.mem_filter.mp ht0Mem
      rw [beq_iff_eq] at ht0Width
      obtain ⟨l0, hl0, hl0w⟩ := Option.map_eq_some_iff.mp ht0Width
      rw [← hfilt, ← hl0w]
      exact foldl_widthMult_ge_mem sys.enums types 0 ht0Types hl0
  have hlen : ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls).entries.length ≤
      romCap * staticWidthMultiplicity sys.enums types :=
    Nat.le_trans hlen1 (Nat.le_trans hlen2 (Nat.mul_le_mul_right _ hromLen))
  have hdep : IxCC.AiurBackend.BigNatChainBridge.romMaxInlineDepth
      ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls) ≤
      staticRomMaxInlineDepth decls types := by
    unfold IxCC.AiurBackend.BigNatChainBridge.romMaxInlineDepth
    refine foldl_max_le_bound (fun p : Fp × Aiur.Value Fp =>
      IxCC.AiurBackend.BigNatChainBridge.aiurValInlineDepth p.2) _ _ 0 (Nat.zero_le _) ?_
    intro ⟨addr, v⟩ hmem
    obtain ⟨wire, hwireMem, hdec⟩ := Aiur.WireROM.mem_decode.mp hmem
    obtain ⟨_, htyMem, _⟩ := Aiur.WidthROM.mem_toWireROM.mp hwireMem
    unfold Aiur.WireValue.decode at hdec
    simp only [Option.bind_eq_bind] at hdec
    cases hlay : (decls.layout wire.type).toOption with
    | none => simp [hlay] at hdec
    | some layout =>
      rw [hlay] at hdec
      simp only [Option.bind_some] at hdec
      cases hld : layout.decode wire.words with
      | none => simp [hld] at hdec
      | some v' =>
        rw [hld] at hdec
        simp only [Option.bind_some] at hdec
        split at hdec
        · injection hdec with hvEq
          subst hvEq
          have h1 := aiurValInlineDepth_le_layoutInlineDepth layout wire.words v' hld
          have h2 : layoutInlineDepth layout = tyInlineDepth decls wire.type := by
            simp [tyInlineDepth, hlay]
          rw [h2] at h1
          exact Nat.le_trans h1 (foldl_max_ge_mem_s (tyInlineDepth decls) 0 htyMem)
        · cases hdec
  exact Nat.mul_le_mul hlen hdep

end StaticRomBound

/-! ## Section 3: Translator Agreement (`FrontRootAgreement`) & Whole-Entry `CertifiedIxVMLinked` -/

/-- Translator agreement contract linking `IxCC.Recheck.FrontFir` back to the pure Lean
verifier `IxCCAiur.IxVM.verify`: for every well-formed `(p, d)`, there exist structured
`IxCC.Src` arguments aligned with `firEncParams P4 desc p :: firEncDigestArgs d` whose
`Src.run` terminates and reads back to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0..d.w7`. -/
structure FrontRootAgreement
    (cfg : IxCC.Recheck.Config) (Psrc : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (front : IxCC.Recheck.FrontFir) (idx : Nat) (srcRoot : IxCC.Src.CId)
    (desc : ParamsDesc) (P4 : Program) : Prop where
  covered : front.CoveredFO cfg c idx 9
  agrees : ∀ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : DigestWords),
    p.allKeysLt32 → p.allHintsLt56 → digestAllLt32 d →
    ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs front srcArgs (firEncParams P4 desc p :: firEncDigestArgs d) ∧
      IxCC.Src.run front.src kSrc srcRoot srcArgs = .ok vSrc ∧
      IxCC.Src.readbackAll front.src vSrc =
        some (.nat (IxCCAiur.IxVM.verify (toPureVerifyParams p)
          d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7))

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
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d : DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : digestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root (firEncParams P4 desc p :: firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hFrontAgree.agrees p d hKeys hHints hdLt
  exact IxCC.Recheck.verify_of_fir_run_one hFront hsrc hexp hArgs hFrontAgree.covered
    ⟨kSrc, vSrc, hSrcRun, hRb⟩ hrun

/-- Build-option record audited by the compiled IxVM certified-build gate.
Explicitly tracks unproved lowering options (`fastGoldilocksAdd`, unguarded `fastGoldilocksLimbs`,
and `constFold`) so certified theorems cannot cover an unchecked build configuration. -/
structure IxVMBuildOptions where
  compression : IxCC.AiurBackend.Driver.CompressionOptions
  constFold : Bool
  guardedGlMulChecked : Bool
  deriving BEq, DecidableEq, Repr

/-- Decidable certified-build policy for compiled IxVM. -/
def IxVMBuildOptions.ok (opts : IxVMBuildOptions) : Bool :=
  opts.compression.bigNatProofFragment &&
  !opts.compression.fastGoldilocksAdd &&
  (!opts.compression.fastGoldilocksLimbs || opts.guardedGlMulChecked) &&
  !opts.constFold

/-- Canonical certified production build options for compiled IxVM. -/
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
    guardedGlMulChecked := false }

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

/-- Whole-entry certified `--params-entry` IxVM compiler certificate over a `Driver.TypedLinked`
artifact. Targets the real `--params-entry` 8-scalar-field ABI `(d0..d7 : Field) -> ()`
(either directly or through a thin passthrough alias such as `"IxVM::verify_claim"`), discharges
`BigPtrEqClockBudgetRelative` automatically from `CertifiedBuild.checkActivePtrEqCtorBounded`,
and lifts trace-bounded `EvalFnBounded` + `HeapInROM` with ZERO `hDepth` and ZERO `hEntryTransfer`. -/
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
  P4 : Program
  fplan : IxCC.AiurBackend.FuelErase.FuelPlan
  minFuel : Nat
  isDead : CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirChain levels.fir P1 P2 P3 P4 fplan minFuel isDead origOf
  hRetained : fplan.get? root = none
  shape : ShapeCert
  sched : CircuitSchedule
  lp : LoweredProgram
  bindings : List (FunId × String)
  bindSlope : Nat
  bindSlack : Nat
  hGate : checkIxVMCertifiedLinked linked opts (functionsOnly P4) shape = true
  hPtrEqCtorBounded : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (functionsOnly P4) shape sched linked.bigNatPlan = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan
    linked.prepared.environment.source.world (bindings.map Prod.fst)
  hBound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (functionsOnly P4) shape linked.bigNatPlan
      linked.prepared.environment.source.world g chip bindSlope bindSlack
  fd : Fun
  hFun : (functionsOnly P4).fun? root = some fd
  hSz : root < (functionsOnly P4).size
  desc : ParamsDesc
  hDesc : desc.matches (functionsOnly P4) shape root = true
  hClean : paramsBigRepClean (functionsOnly P4) shape linked.bigNatPlan desc root = true
  hIxIO : IxVMIOWorld linked.prepared.environment.source.world
  hReaders : ParamsReadersWorld linked.prepared.environment.source.world desc
  hParamsEntry : WorldHasFn linked.prepared.environment.source.world paramsEntry paramsEntryParamNames
    (IxCC.AiurBackend.Lower.qualifyExprF Fp (paramsEntryBody desc (funName root)))
  hPublicEntry :
    publicEntry = paramsEntry ∨
    WorldHasFn linked.prepared.environment.source.world publicEntry paramsEntryParamNames
      (.call paramsEntry (some []) (paramsEntryParamNames.map .var))
  hFrontAgree : FrontRootAgreement front.cfg front.input.program front.cert levels idx srcRoot desc
    (functionsOnly P4)

/-- Static `ptrSlope` discharged automatically from `c.hPtrEqCtorBounded`. -/
def CertifiedIxVMLinked.ptrSlope {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx) : Nat :=
  IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan

/-- Static `ptrSlack` discharged automatically from `c.hPtrEqCtorBounded`. -/
def CertifiedIxVMLinked.ptrSlack {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx) : Nat :=
  IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan

private theorem paramsEntryParamNames_nodup : paramsEntryParamNames.Nodup := by
  decide

/-- **Trace-Bounded `--params-entry` Soundness (ZERO `hDepth`, ZERO `hbud`, ZERO `hEntryTransfer`):**
lifts any trace-bounded `EvalFnBounded` on the real `--params-entry` 8-scalar-field ABI
`((List.ofFn d8).map .field)` together with its `HeapInROM` witness and purely static compile-time
fuel inequality (`staticRomValDepthBound`) directly to `IxCCAiur.IxVM.verify = 1` with all-channel
`ByteListOk`. -/
theorem CertifiedIxVMLinked.verify_eq_one_of_evalFnBounded_rom
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    {decls : Aiur.Declarations} {sys : Aiur.Circuit.System Fp}
    {rom : Aiur.WidthROM Fp} {romCap callDepth : Nat}
    (hromLen : rom.entries.length ≤ romCap)
    {d8 : Fields8} {h' : Heap Fp}
    (hromValid : ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls).Valid)
    (hcells : Aiur.HeapInROM ((Aiur.Circuit.Erasure.typedROM sys rom).decode decls) h')
    (ev : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      callDepth c.publicEntry ((List.ofFn d8).map .field) [] (.tuple []) h')
    (hfuelStatic :
      (c.bindSlope + 1) * callDepth +
        Nat.max c.bindSlack (c.ptrSlope * staticRomValDepthBound decls sys romCap + c.ptrSlack) ≤
      c.minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := digestWordsOfFields8 d8
      let p' := toPureVerifyParams p
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p' d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  obtain ⟨_, _, hne, hbc, _, _, _⟩ := checkIxVMCertifiedLinked_spec c.hGate
  have hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan
      c.ptrSlope c.ptrSlack :=
    IxCC.AiurBackend.CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
      (bigCoreProgram_checked hbc) c.hPtrEqCtorBounded
  have evN0 : EvalFnN c.linked.prepared.environment.source.world callDepth c.publicEntry
      ((List.ofFn d8).map .field) [] (.tuple []) h' :=
    EvalFnN.ofEvalFnBounded ev
  have hpeel : ∃ dP, dP ≤ callDepth ∧
      EvalFnN c.linked.prepared.environment.source.world dP c.paramsEntry
        ((List.ofFn d8).map .field) [] (.tuple []) h' := by
    rcases c.hPublicEntry with hEq | hAlias
    · exact ⟨callDepth, Nat.le_refl _, hEq ▸ evN0⟩
    · obtain ⟨d', hlt, ev'⟩ :=
        IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step paramsEntryParamNames_nodup hAlias evN0
      exact ⟨d', Nat.le_of_lt hlt, ev'⟩
  obtain ⟨dP, hdPle, evP⟩ := hpeel
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
      (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
      BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
        (bigFast (functionsOnly c.P4) c.shape) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ staticRomValDepthBound decls sys romCap := by
    intro dId v w hptr hbtvr
    exact Nat.le_trans
      (IxCC.AiurBackend.BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound
        hromValid hcells hptr hbtvr)
      (romValDepthBound_decodedTraceROM_le_static decls sys hromLen)
  have hfuel :
      (c.bindSlope + 1) * dP +
        Nat.max c.bindSlack (c.ptrSlope * staticRomValDepthBound decls sys romCap + c.ptrSlack) ≤
      c.minFuel :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdPle) _) hfuelStatic
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_firChain c.firChain fieldCompatible64_goldilocks c.hLow
      hne hbc c.hIxIO c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean
      c.hParamsEntry c.hReaders (Heap.Extends.refl h') hbud c.hBound hcap evP hfuel
  have hdEq : d = digestWordsOfFields8 d8 := digestWords_eq_of_digestToFields hds hdLt
  subst hdEq
  have hv := verify_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

/-! ## Section 4: Concrete Build-Gate Controls & Axiom Fences -/

-- Certified production build policy accepts the canonical configuration and rejects unproved options.
#guard (IxVMBuildOptions.productionCertified (some "IxVM::verify_claim")).ok == true
#guard ({ IxVMBuildOptions.productionCertified none with constFold := true }).ok == false
#guard ({ IxVMBuildOptions.productionCertified none with
          compression := { (IxVMBuildOptions.productionCertified none).compression with
            fastGoldilocksAdd := true } }).ok == false

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.romValDepthBound_decodedTraceROM_le_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms romValDepthBound_decodedTraceROM_le_static

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.paramsEntry_backward_big_bound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_firChain

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinked.verify_eq_one_of_evalFnBounded_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinked.verify_eq_one_of_evalFnBounded_rom

end IxCCAiur.IxVM.CompiledVerifyBridge
