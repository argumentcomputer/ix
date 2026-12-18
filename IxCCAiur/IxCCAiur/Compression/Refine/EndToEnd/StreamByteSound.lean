import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamWriterCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamByteCheck

/-! Derive both Core branches from the byte wrapper and representation checks. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.ByteCheck

open Aiur.Generic.SourceSemantics (World)
open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName qualified qualifyName qualifyExpr qualifyExprF hasDoubleColon natLimit)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open TypedRep (dataName dataQName enumName enumQName dataIsPtr scanFeatures repOf)
open CodecBytesBoundSound CodecCheck
open ScalarEncoder (index checkFn fn_of_check pins_of_check)
open InlineFuseDriverBridge (unfusedWorldExcept)

variable {F : Type} [Field F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
variable {skip : List String} {base : World F} {fns : List Fn} {hash : StreamHashCalls.Hash P}

theorem quad_of_check {d : Nat} (h : checkQuad P cert d = true) :
    ∃ e, Nonempty (QuadFieldLayout P cert d quad (index P quad) e 256) := by
  unfold checkQuad at h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, he, hk, ha⟩ := ctor_of_check h.1.2
    refine ⟨e, ⟨⟨D, List.replicate 4 (.natLt 256), hd, by simp [h.1.1], he, hk, ha,
      rfl, ?_, by decide⟩⟩⟩
    intro sh hm
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hm
    exact h.2

private theorem qualifyCrumbs (d : Nat) (x : String)
    (hn : hasDoubleColon (dataName d).toList = false) :
    qualifyExprF F (crumbsExpr P d x) =
      wrapQuadBody d (ctorName P quad) false
        (.call "BytesPrim::byte_crumbs4" (some []) [.var x]) := by
  simp [crumbsExpr, qualifyExprF, qualifyExpr, qualifyName, hn, Lower.qualifyPat,
    Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
  rfl

variable [DecidableEq F]

theorem crumbs_of_check (h : checkCrumbs P cert plan fns = true) :
    Core P cert plan hash (unfusedWorldExcept skip base fns) 217 := by
  unfold checkCrumbs at h
  split at h
  · rename_i fd d he hret
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    obtain ⟨hq, hbox, hn, hw, hps, heq, hslot, hr⟩ := h
    obtain ⟨entry, ⟨lay⟩⟩ := quad_of_check hq
    obtain ⟨r, hps⟩ := oneParam (fd := fd) hps
    refine .byteCrumbs4 (argNm := arg fns 217 0) (rIn := .nat 256) (r0 := r)
      rfl he hps (.inr (Driver.firCodeEq_eq heq)) (bigSlotBridge_of_check hslot)
      lay (.inr ⟨_, rfl⟩) ?_ ?_ hret
    · rw [hbox]
      have h := fn_of_check (base := base) (skip := skip) hw
      rw [qualifyCrumbs _ _ hn] at h
      exact h
    · intro f hf
      obtain rfl := Option.some.inj (hf.symm.trans he)
      exact hr
  · contradiction

set_option maxHeartbeats 1000000 in
theorem compare_of_check (h : checkCompare P cert plan fns = true) :
    Core P cert plan hash (unfusedWorldExcept skip base fns) 12 := by
  unfold checkCompare at h
  split at h
  · contradiction
  rename_i fd he
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hd, hb, hbox, hab, hfresh, hw, hps, heq, hslot, hr, hret⟩ := h
  obtain ⟨entry, ⟨lay⟩⟩ := digestIn_of_check hd
  simp only [checkBool, Bool.and_eq_true, beq_iff_eq, and_assoc] at hb
  obtain ⟨hp, hf, ht, hem⟩ := hb
  obtain ⟨ef, hef, hkf, haf⟩ := ctor_of_check hf
  obtain ⟨et, het, hkt, hat⟩ := ctor_of_check ht
  let L : BoolOutLayout P cert (.enum 9477) :=
    .ofEnum cf ct (index P cf) (index P ct) ef et hem (by simp) (by simp)
      hef het hkf hkt haf hat
  obtain ⟨r, s, hps⟩ := pairParams (fd := fd) hps
  refine .digestWordsEq (r0 := r) (r1 := s) (asFieldNat := false)
    (pins_of_check hp) he hps (.inr ⟨rfl, Driver.firCodeEq_eq heq⟩)
    (bigSlotBridge_of_check hslot) lay L ?_ hab hfresh ?_ ?_ hret
  · intro b
    cases b <;> rfl
  · rw [hbox]
    have hx := fn_of_check (base := base) (skip := skip) hw
    have eq : qualifyExprF F (compareExpr P (arg fns 12 0) (arg fns 12 1)) =
        bytesDigestWordsEqBody L 0 (ctorName P cd) false (arg fns 12 0) (arg fns 12 1) := by
      have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
      simp [hr, ctorName, compareExpr, unpack, bytesDigestWordsEqBody, unpackDigestWordsBody,
        L, BoolOutLayout.wrapExpr, qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
        Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
      rfl
    rw [eq] at hx
    exact hx
  · intro f hf
    obtain rfl := Option.some.inj (hf.symm.trans he)
    exact hr

theorem of_check {g : FunId} (h : check P cert plan fns g = true) :
    Core P cert plan hash (unfusedWorldExcept skip base fns) g := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact compare_of_check h
  · exact crumbs_of_check h

/-- info: 'IxCC.AiurBackend.StreamBindings.ByteCheck.of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_check

end IxCC.AiurBackend.StreamBindings.ByteCheck
