import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.WireLift
import IxCCAiur.ParamsEntrySound
import IxCCAiur.BigNatBoundChain
import IxCCAiur.Driver
import IxCCAiur.Blake3Spec
import IxCCAiur.ConstFoldProof
import IxCCAiur.BigNatGlAddProof
import IxCC.Recheck.Proof.StructuredFront

/-! # Compiler-to-PureVerify Bridge for Compiled IxVM (`IxCCAiur.IxVM.CompiledVerifyBridge`)

Bridges the IxCC-to-Aiur compiler backend (`ParamsEntrySound`, `BigNatBoundChain`, `Driver`,
`IxCC.Recheck.Proof.StructuredFront`) directly to the pure certified IxVM verifier
`IxCCAiur.IxVM.verify`:

1. **Parameter & Digest Bridges:**
   - `toPureVerifyParams`, `byteListOk_toPureVerifyParams_claim`, and
     `byteListOk_toPureVerifyParams_all` (certifying `WireLift.ByteListOk` on every channel of
     `toPureVerifyParams p`, matching `AxiomsTreeSemantics.ParamsByteListOk` definitionally).
   - `digestWordsOfFields8` and `digestWords_eq_of_digestToFields` (decoding 8 Goldilocks
     public input words into `Wire.DigestWords`).
2. **`ParamsEntry` + `BigNatBoundChain` + `FirChain` Backward Bridge:**
   - `paramsDataIds`, `dataIdsBigClean`, `paramsBigRepClean`, `btvr_of_tvr_closed`,
     `paramsAndDigest_to_btvrs_valsOk`, and `paramsEntry_backward_big_bound_firChain`
     (discharging `FuelErase` from depth-bounded `EvalFnN` via `BigPtrEqClockBudgetRelative`
     and `BigBoundSoundRelative`, with zero unbounded clock hypotheses).
3. **Whole-Entry Certified IxVM Pipeline (`IxVMBuildOptions`, `FrontRootAgreement`, `CertifiedIxVMLinked`):**
   - `checkIxVMCertifiedLinked` enforces the certified-build policy (`bigNatProofFragment = true`,
     `fastGoldilocksAdd = false`, `constFold = false`, non-empty `BigNatPlan`, `bigCoreProgram = true`,
     and checked runtime worlds).
   - `CertifiedIxVMLinked.verify_eq_one_bounded` lifts any accepted `EvalFn` on the single-digest
     entry `[.tuple (List.ofFn fun i => .field (d8 i))]` (definitionally `[digest8Value d8]`)
     directly to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0..d.w7 = 1` with all-channel
     `ByteListOk`, ready to instantiate `CompiledChain.VerifiedIxVMProgram`. -/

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
(definitionally identical to `AxiomsTreeSemantics.ParamsByteListOk (toPureVerifyParams p)`). -/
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
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ firMinFuel ∧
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

end BigParamsBridge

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
  hEntryTransfer : ∀ (d : Fields8) (h' : Heap Fp),
    EvalFn linked.prepared.environment.source.world publicEntry
      [.tuple (List.ofFn fun i => .field (d i))] [] (.tuple []) h' →
    ∃ hBig', EvalFn wBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontRootAgreement front.cfg front.input.program front.cert levels idx srcRoot desc
    (functionsOnly P4)

/-- Extract `IxCCAiur.IxVM.verify = 1` (with all-channel `ByteListOk` and `< 2^32` / `< 2^56`
bounds) from any accepted `EvalFn` on `c.publicEntry [.tuple (List.ofFn fun i => .field (d8 i))]`
under a depth-bounded `ptrEq` clock budget. -/
theorem CertifiedIxVMLinked.verify_eq_one_bounded
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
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
    {d8 : Fields8} {h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      c.publicEntry [.tuple (List.ofFn fun i => .field (d8 i))] [] (.tuple []) h') :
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
  obtain ⟨hBig', evBig⟩ := c.hEntryTransfer d8 h' ev
  obtain ⟨depth, H, hExt, hcap, hfuel, evN⟩ := hDepth d8 hBig' evBig
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_constFold_firChain c.firChain c.constFoldStep c.hFuelSlack
      fieldCompatible64_goldilocks c.hLow hne hbc c.hIxIO c.hFun c.hSz c.hRetained hexp0
      c.desc c.hDesc c.hClean c.hParamsEntry c.hReaders hExt hbud c.hBound hcap evN hfuel
  have hdEq : d = digestWordsOfFields8 d8 := digestWords_eq_of_digestToFields hds hdLt
  subst hdEq
  have hv := verify_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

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

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.paramsEntry_backward_big_bound_constFold_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_constFold_firChain

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.guardedGlAdd_binding_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedGlAdd_binding_sound

/-- info: 'IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinked.verify_eq_one_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedIxVMLinked.verify_eq_one_bounded

end IxCCAiur.IxVM.CompiledVerifyBridge
