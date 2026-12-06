import IxCCAiur.RecursiveEntrySound
import IxCCAiur.BigNatBindingContracts
import IxCC.Fir.Proof.Shape

/-! # FIR values of the recursive verifier's structured inputs -/

set_option autoImplicit false

namespace IxCC.AiurBackend.RecursiveFirInput

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (BigRep BigNatPlan FastRepEnv)
open BigNatWholeProof (BTVR BTVRDataFields bigDataFieldRep bigDataFieldNeedsPtr)
open RecursiveEntry (Layout DigestField InputDigest InputBytes LimbBytes)
open KernelPrimSpec (RepLimbsC)
open StructuredEntry (ByteListLayout ctorInfoAt encodeBytes)
open Fir (Program Val)
open Fir.Shape (ShapeCert ValOk ValsOk)
open IxCC.Shape (Shape)
open TypedRep (dataQName dataName)
open TypedBackward (dummyEnc)

variable {F : Type} [Field F]

/-- Addresses of the same constructor in the program's constructor table and the shape certificate. -/
structure CtorSlot where
  dataId : Nat
  index : Nat
  caseIndex : Nat
  fields : List Shape
  deriving Inhabited

def CtorSlot.check (slot : CtorSlot) (P : Program) (cert : ShapeCert) (fast : FastRepEnv)
    (name : String) : Bool :=
  match P.ctors[slot.index]?, cert.data? slot.dataId with
  | some entry, some D => decide (D.ctors[slot.caseIndex]? = some (entry.key, slot.fields) ∧
      Lower.ctorNameOf slot.index entry.key = name ∧ entry.arity = slot.fields.length ∧
      fast.isPtrData slot.dataId = false)
  | _, _ => false

private theorem ctor_sound {P : Program} {cert : ShapeCert} {fast : FastRepEnv} {plan : BigNatPlan}
    {slot : CtorSlot} {name : String} (ok : slot.check P cert fast name = true)
    {h : Heap F} {vs : List Val} {ws : List (SourceValue F)} (len : vs.length = slot.fields.length)
    (fields : BTVRDataFields P cert plan fast h slot.dataId slot.caseIndex 0 slot.fields vs ws)
    (shapes : ValsOk cert dummyEnc slot.fields vs) :
    BTVR P cert plan fast h (.base (.data slot.dataId)) (.ctor (ctorInfoAt P slot.index) vs)
      (.construct (dataQName slot.dataId) name ws) ∧
    ValOk cert dummyEnc (.data slot.dataId) (.ctor (ctorInfoAt P slot.index) vs) := by
  cases he : P.ctors[slot.index]? with
  | none => simp [CtorSlot.check, he] at ok
  | some entry =>
    cases hd : cert.data? slot.dataId with
    | none => simp [CtorSlot.check, he, hd] at ok
    | some D =>
      simp only [CtorSlot.check, he, hd, decide_eq_true_eq] at ok
      obtain ⟨hc, hn, ha, noPtr⟩ := ok
      have hk : (ctorInfoAt P slot.index).key = entry.key := by simp [ctorInfoAt, he]
      have hc' : D.ctors[slot.caseIndex]? = some ((ctorInfoAt P slot.index).key, slot.fields) := by
        simpa only [hk] using hc
      rw [← hn, ← hk]
      exact ⟨.dataVal noPtr hd hc' he hk.symm (len.trans ha.symm) ha.symm fields,
        .data hd (List.mem_of_getElem? hc') shapes⟩

private def scalarRepOk (limit : Nat) (ty : Lower.Ty) : BigRep → Bool
  | .bigNat => ty == BigNatLower.limbsTy
  | .base .obj => ty == Lower.objTy
  | .base (.nat b) => decide (ty = .field ∧ limit ≤ min b Lower.natLimit)
  | .base .w8 => decide (ty = .field ∧ limit ≤ 256)
  | .base .w16 => decide (ty = .field ∧ limit ≤ 65536)
  | _ => false

private def ScalarAt (ty : Lower.Ty) (h : Heap F) (n : Nat) (v : SourceValue F) : Prop :=
  if ty == Lower.objTy then v = .construct Lower.objQName "N" [.field (n : F)]
  else if ty == BigNatLower.limbsTy then RepLimbsC h n v else v = .field (n : F)

private theorem limbs_not_obj : (BigNatLower.limbsTy == Lower.objTy) = false := by
  apply beq_false_of_ne
  intro eq
  have bad := (Generic.Ty.named.inj eq).2
  cases bad

private theorem field_not_obj : (Generic.Ty.field == Lower.objTy) = false :=
  beq_false_of_ne (fun h => by cases h)

private theorem field_not_limbs : (Generic.Ty.field == BigNatLower.limbsTy) = false :=
  beq_false_of_ne (fun h => by cases h)

private theorem scalar_sound {P : Program} {cert : ShapeCert} {fast : FastRepEnv} {plan : BigNatPlan}
    {ty : Lower.Ty} {r : BigRep} {n limit : Nat} (ok : scalarRepOk limit ty r = true)
    (hn : n < limit) (small : limit ≤ Lower.natLimit)
    {h : Heap F} {v : SourceValue F} (rep : ScalarAt ty h n v) :
    BTVR P cert plan fast h r (.lit (.nat n)) v := by
  cases r with
  | bigNat =>
    have ht : ty = BigNatLower.limbsTy := beq_iff_eq.mp ok
    subst ty
    have noObj := limbs_not_obj
    simp only [ScalarAt, noObj, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at rep
    exact .bigNat rep.toRepLimbs
  | base r =>
    cases r with
    | obj =>
      have ht : ty = Lower.objTy := beq_iff_eq.mp ok
      subst ty
      simp [ScalarAt] at rep
      exact rep ▸ .obj (.nat (hn.trans_le small))
    | nat b | w8 | w16 =>
      simp only [scalarRepOk, decide_eq_true_eq] at ok
      obtain ⟨rfl, bound⟩ := ok
      have fobj := field_not_obj
      have flimbs := field_not_limbs
      have heq : v = .field (n : F) := by simpa only [ScalarAt, fobj, flimbs, Bool.false_eq_true, ite_false] using rep
      subst v
      first | exact .nat (hn.trans_le bound) | exact .w8 (hn.trans_le bound) | exact .w16 (hn.trans_le bound)
    | irr | w32 | w64 | «enum» | data => simp [scalarRepOk] at ok

private def digestFieldsOk (plan : BigNatPlan) (fast : FastRepEnv) (s : CtorSlot)
    (fi : Nat) (specs : List (Lower.Ty × Nat)) (shapes : List Shape) : Bool :=
  match specs, shapes with
  | [], [] => true
  | (ty,_) :: ss, sh :: fl =>
    let r := bigDataFieldRep plan fast s.dataId s.caseIndex fi sh
    scalarRepOk (2^32) ty r && !(bigDataFieldNeedsPtr fast s.dataId r) &&
      (Shape.natLt (2^32)).le sh && digestFieldsOk plan fast s (fi+1) ss fl
  | _, _ => false

/-- Check both the digest's public eight-word layout and its lowered FIR constructor. -/
def digestOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (d : RecursiveEntry.Layout) (s : CtorSlot) : Bool :=
  decide (d.digest.enumName = dataName s.dataId ∧ d.wordTypes.length = 8) &&
  s.check P cert fast d.digest.mkCtor && digestFieldsOk plan fast s 0 d.wordTypes.zipIdx s.fields

def encodeDigest (P : Program) (s : CtorSlot) (ns : List Nat) : Val :=
  .ctor (ctorInfoAt P s.index) (ns.map fun n => .lit (.nat n))

/-- The exact public coordinates in digest order, with each word below 2^32. -/
def PublicWords (pub : SourceValue F) (ns : List Nat) : Prop :=
  List.Forall₂ (fun (i n : Nat) => n < 2^32 ∧ projectValue pub i = .ok (.field (n : F))) (List.range 8) ns

private theorem digest_fields_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {s : CtorSlot} {h : Heap F} {pub : SourceValue F}
    {specs : List (Lower.Ty × Nat)} {vs : List (SourceValue F)}
    (rel : List.Forall₂ (DigestField h pub) specs vs) {fi : Nat} {fl : List Shape}
    (ok : digestFieldsOk plan fast s fi specs fl = true) :
    ∃ ns : List Nat,
      List.Forall₂ (fun (i n : Nat) => n < 2^32 ∧ projectValue pub i = .ok (.field (n : F))) (specs.map Prod.snd) ns ∧
      ns.length = fl.length ∧
      BTVRDataFields P cert plan fast h s.dataId s.caseIndex fi fl (ns.map fun n => .lit (.nat n)) vs ∧
      ValsOk cert dummyEnc fl (ns.map fun n => .lit (.nat n)) := by
  induction rel generalizing fi fl with
  | nil =>
    cases fl with
    | nil => exact ⟨[], .nil, rfl, .nil, .nil⟩
    | cons => cases ok
  | @cons spec w specs vs head tail ih =>
    cases fl with
    | nil => cases ok
    | cons sh fl =>
      rcases spec with ⟨ty, i⟩
      simp only [digestFieldsOk, Bool.and_eq_true, Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨hr, hnptr⟩, hle⟩, hTail⟩ := ok
      obtain ⟨n, hn, hassoc, hword⟩ := head
      obtain ⟨ns, pvs, len, bt, vo⟩ := ih hTail
      exact ⟨n :: ns, .cons ⟨hn,hassoc⟩ pvs, by simp [len],
        .consInline hnptr (scalar_sound hr hn (by decide) hword) bt,
        .cons (Fir.Proof.Shape.leSound _ _ _ _ _ hle (.natLt hn)) vo⟩

theorem inputDigest_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : RecursiveEntry.Layout} {slot : CtorSlot} (ok : digestOk P cert plan fast d slot = true)
    {h : Heap F} {pub v : SourceValue F} (rep : InputDigest d h pub v) :
    ∃ ns : List Nat, PublicWords pub ns ∧
      BTVR P cert plan fast h (.base (.data slot.dataId)) (encodeDigest P slot ns) v ∧
      ValOk cert dummyEnc (.data slot.dataId) (encodeDigest P slot ns) := by
  simp only [digestOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn, he⟩, hc⟩, hf⟩ := ok
  obtain ⟨vs, rfl, r⟩ := rep
  obtain ⟨ns, hp, len, bt, vo⟩ := digest_fields_sound (P := P) (cert := cert) r hf
  have assoc : d.wordTypes.zipIdx.map Prod.snd = List.range 8 := by simp [he, List.range_eq_range']
  have qn : Lower.qualified d.digest.enumName = dataQName slot.dataId := by rw [hn]; rfl
  rw [qn]
  rw [assoc] at hp
  exact ⟨ns, hp, ctor_sound hc (by simpa using len) bt vo⟩


/-- The verified stream readers use a pointer for the tail in both head representations. -/
private inductive ByteCells (ty : Lower.Ty) (d : WitnessIO.DataByteListDesc) (h : Heap F) :
    List UInt8 → SourceValue F → Prop where
  | nil : ByteCells ty d h [] (.construct (Lower.qualified d.enumName) d.nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {word tail : SourceValue F} {addr : Nat}
      (head : ScalarAt ty h b.toNat word) (cell : h[addr]? = some tail)
      (rest : ByteCells ty d h bs tail) :
      ByteCells ty d h (b :: bs) (.construct (Lower.qualified d.enumName) d.consCtor
        [word, .ptr (.enum (Lower.qualified d.enumName)) addr])

private def headTy (d : RecursiveEntry.Layout) : Lower.Ty :=
  if d.byteIsLimbs then BigNatLower.limbsTy else .field

private theorem inputBytes_cells {d : RecursiveEntry.Layout} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} (r : InputBytes d h bs v) : ByteCells (headTy d) d.bytes h bs v := by
  cases hb : d.byteIsLimbs with
  | false =>
    simp only [InputBytes, hb, Bool.false_eq_true, ite_false] at r
    simp only [headTy, hb, Bool.false_eq_true, ite_false]
    have fobj := field_not_obj
    have flimbs := field_not_limbs
    induction r with
    | nil => exact .nil
    | cons addr _ ih =>
      exact .cons (by simp only [ScalarAt, fobj, flimbs, Bool.false_eq_true, ite_false]) addr ih
  | true =>
    simp only [InputBytes, hb, ite_true] at r
    simp only [headTy, hb, ite_true]
    have noObj := limbs_not_obj
    induction r with
    | nil => exact .nil
    | cons head cell _ ih =>
      exact .cons (by simpa only [ScalarAt, noObj, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] using head) cell ih

private theorem ByteCells.value_type {ty : Lower.Ty} {d : WitnessIO.DataByteListDesc} {h : Heap F}
    {bs : List UInt8} {v : SourceValue F} (r : ByteCells ty d h bs v) :
    v.type = .enum (Lower.qualified d.enumName) := by
  cases r <;> simp only [Value.type]

/-- FIR constructor cases and field shapes for a byte-list encoding. -/
structure BytesLayout where
  list : ByteListLayout
  nilCase : Nat
  consCase : Nat
  head : Shape
  tail : Shape
  deriving Inhabited

private def nilSlot (l : BytesLayout) : CtorSlot :=
  ⟨l.list.dataId, l.list.idxNil, l.nilCase, []⟩

private def consSlot (l : BytesLayout) : CtorSlot :=
  ⟨l.list.dataId, l.list.idxCons, l.consCase, [l.head, l.tail]⟩

def bytesOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (d : RecursiveEntry.Layout) (l : BytesLayout) : Bool :=
  let id := l.list.dataId
  let rh := bigDataFieldRep plan fast id l.consCase 0 l.head
  let rt := bigDataFieldRep plan fast id l.consCase 1 l.tail
  decide (d.bytes.enumName = dataName id ∧ d.bytes.nilCtor = l.list.nilCtor ∧ d.bytes.consCtor = l.list.consCtor ∧
    l.tail = .data id ∧ rt = .base (.data id) ∧ bigDataFieldNeedsPtr fast id rt = true ∧
    bigDataFieldNeedsPtr fast id rh = false) &&
    (nilSlot l).check P cert fast d.bytes.nilCtor && (consSlot l).check P cert fast d.bytes.consCtor &&
    scalarRepOk 256 (headTy d) rh && (Shape.natLt 256).le l.head

theorem inputBytes_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : RecursiveEntry.Layout} {l : BytesLayout} (ok : bytesOk P cert plan fast d l = true)
    {h : Heap F} {bs : List UInt8} {v : SourceValue F} (rep : InputBytes d h bs v) :
    BTVR P cert plan fast h (.base (.data l.list.dataId)) (encodeBytes P l.list bs) v ∧
    ValOk cert dummyEnc (.data l.list.dataId) (encodeBytes P l.list bs) := by
  simp only [bytesOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hn, _, _, htail, rt, pt, ph⟩, cn⟩, cc⟩, rh⟩, hs⟩ := ok
  have name : Lower.qualified d.bytes.enumName = dataQName l.list.dataId := by rw [hn]; rfl
  have cells := inputBytes_cells rep
  clear rep
  induction cells with
  | nil =>
    change BTVR _ _ _ _ _ _ (.ctor _ []) (.construct _ _ []) ∧ _
    rw [name]
    exact ctor_sound (slot := nilSlot l) cn rfl .nil .nil
  | @cons b bs word tail a head cell rest ih =>
    obtain ⟨bt, vt⟩ := ih
    have headBt := scalar_sound (P := P) (cert := cert) (plan := plan) (fast := fast)
      rh b.toNat_lt (by decide) head
    have headVo : ValOk cert dummyEnc l.head (.lit (.nat b.toNat)) :=
      Fir.Proof.Shape.leSound _ _ _ _ _ hs (.natLt b.toNat_lt)
    have tailTy : tail.type = .enum (dataQName l.list.dataId) := rest.value_type.trans (congrArg _ name)
    change BTVR _ _ _ _ _ _ (.ctor _ [_, _]) (.construct _ _ [word, .ptr (.enum _) a]) ∧ _
    rw [name, ← tailTy]
    apply ctor_sound (slot := consSlot l) cc rfl
    · exact .consInline ph headBt (.consPtr pt cell (rt ▸ bt) .nil)
    · exact .cons headVo (.cons (htail ▸ vt) .nil)


private def argShapes (digest : CtorSlot) (bytes : BytesLayout) : List Shape :=
  [.data digest.dataId, .data digest.dataId, .data bytes.list.dataId,
    .data bytes.list.dataId, .data bytes.list.dataId]

private def argReps (digest : CtorSlot) (bytes : BytesLayout) : List BigRep :=
  [.base (.data digest.dataId), .base (.data digest.dataId), .base (.data bytes.list.dataId),
    .base (.data bytes.list.dataId), .base (.data bytes.list.dataId)]

/-- Check the parameter representations against the same inferred plan as the recursive call. -/
def inputsOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (id : Fir.FunId)
    (d : RecursiveEntry.Layout) (digest : CtorSlot) (b : BytesLayout) : Bool :=
  let fast := BigNatWholeProof.bigFast P cert
  match P.fun? id with
  | none => false
  | some fd =>
    digestOk P cert plan fast d digest && bytesOk P cert plan fast d b &&
    decide (BigNatWholeProof.paramBigReps cert plan fast id fd = argReps digest b ∧
      (cert.fn id).params = argShapes digest b)

def encodeArgs (P : Program) (digest : CtorSlot) (b : BytesLayout)
    (sys claim : List Nat) (key claims proof : List UInt8) : List Val :=
  [encodeDigest P digest sys, encodeDigest P digest claim, encodeBytes P b.list key,
    encodeBytes P b.list claims, encodeBytes P b.list proof]

/-- The five reconstructed arguments satisfy the input hypotheses of the BigNat backward theorem.
Both public word lists correspond coordinate by coordinate to the public digests. -/
theorem inputs_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {id : Fir.FunId}
    {fd : Fir.Fun} {d : RecursiveEntry.Layout} {digest : CtorSlot} {b : BytesLayout}
    (selected : P.fun? id = some fd) (checked : inputsOk P cert plan id d digest b = true)
    {h : Heap F} {ds dc sd cd vk vc vp : SourceValue F} {k c p : List UInt8}
    (sys : InputDigest d h ds sd) (claim : InputDigest d h dc cd)
    (key : InputBytes d h k vk) (claims : InputBytes d h c vc) (proof : InputBytes d h p vp) :
    ∃ (ns nc : List Nat), PublicWords ds ns ∧ PublicWords dc nc ∧
      BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
        (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) id fd)
        (encodeArgs P digest b ns nc k c p) [sd, cd, vk, vc, vp] ∧
      ValsOk cert dummyEnc (cert.fn id).params (encodeArgs P digest b ns nc k c p) := by
  simp only [inputsOk, selected, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨dcOk, bcOk⟩, hr, hs⟩ := checked
  obtain ⟨ns, ps, d1, s1⟩ := inputDigest_sound dcOk sys
  obtain ⟨nc, pc, d2, s2⟩ := inputDigest_sound dcOk claim
  obtain ⟨b1, s3⟩ := inputBytes_sound bcOk key
  obtain ⟨b2, s4⟩ := inputBytes_sound bcOk claims
  obtain ⟨b3, s5⟩ := inputBytes_sound bcOk proof
  rw [hr, hs]
  exact ⟨ns, nc, ps, pc,
    .cons d1 (.cons d2 (.cons b1 (.cons b2 (.cons b3 .nil)))),
    .cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 .nil))))⟩

/-- An accepting checked entry calls the selected FIR function's lowered body on a heap
representing the two public digests and three witness streams in its actual parameter shapes. -/
theorem entry_calls_fir_inputs [DecidableEq F] {s : Generic.Source F} {i : Nat} {P : Program}
    {cert : ShapeCert} {plan : BigNatPlan} {d : RecursiveEntry.Layout} {id : Fir.FunId} {fd : Fir.Fun}
    {digest : CtorSlot} {b : BytesLayout} (selected : P.fun? id = some fd)
    (exported : P.exports[i]? = some id)
    (inputs : inputsOk P cert plan id d digest b = true)
    (digestLocal : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (WitnessIO.streamToDataByteListName d.bytes).toList = false)
    (field : Gadgets.FieldCompatible F) (ops : KernelPrimSpec.KernelPrimContracts s.world)
    (io : WitnessIO.IxVMIOWorld s.world) (stark : WitnessIO.checkStarkIOFunctions s = true)
    (wordFn : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (byteFn : World.checkFunction s (RecursiveEntry.byteConverter d) = true)
    (bridge : World.checkFunction s (RecursiveEntry.bridge d id) = true)
    (entry : World.checkFunction s (RecursiveEntry.wrapper i) = true)
    {ds dc : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (root : Fir.FunId) (ns nc : List Nat) (k c p : List UInt8) (args : List (SourceValue F)) (mid : Heap F),
      P.exports[i]? = some root ∧ Heap.Extends h mid ∧ PublicWords ds ns ∧ PublicWords dc nc ∧
      BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) mid
        (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) root fd)
        (encodeArgs P digest b ns nc k c p) args ∧
      ValsOk cert dummyEnc (cert.fn root).params (encodeArgs P digest b ns nc k c p) ∧
      EvalFn s.world (Lower.qualified (Lower.funName root)) args mid (.field 1) h' := by
  obtain ⟨k,c,p,sd,cd,vk,vc,vp,mid,_,_,_,ext,hs,hc,hk,hcs,hp,call⟩ :=
    RecursiveEntry.entry_calls_selected d id digestLocal enumLocal helperLocal field ops io
      stark wordFn byteFn bridge entry ds dc ev
  obtain ⟨ns,nc,pubS,pubC,reps,vals⟩ := inputs_sound selected inputs hs hc hk hcs hp
  exact ⟨id,ns,nc,k,c,p,_,mid,exported,ext,pubS,pubC,reps,vals,call⟩

/-- info: 'IxCC.AiurBackend.RecursiveFirInput.entry_calls_fir_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_calls_fir_inputs

end IxCC.AiurBackend.RecursiveFirInput
