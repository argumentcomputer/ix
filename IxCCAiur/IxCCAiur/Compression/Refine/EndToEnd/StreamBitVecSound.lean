import IxCCAiur.Compression.Refine.EndToEnd.StreamBitVecCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamSliceCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound

/-! Interpret the bit-vector wrappers in the pre-fusion function overlay.
All operands and the natural result are limb lists. The comparison result
uses the two constructors of the certified Boolean enum. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.BitVecCheck

open Aiur.Generic.SourceSemantics (World)
open IxCC.Fir (Program)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn qualifyExprF qualifyExpr qualifyName qualifyPat)
open BigNatLower (BigNatPlan)
open CodecBytesBoundSound (BoolOutLayout LimbsBigInAdapter LimbsBigOutAdapter BoolBigOutAdapter)
open CodecCheck (cf ct ctorName checkBool ctor_of_check paramsTwo paramsCons)
open ScalarEncoder (index fn_of_check pins_of_check)
open InlineFuseDriverBridge (unfusedWorldExcept)

variable {F : Type} [Field F] [DecidableEq F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
variable {skip : List String} {base : World F} {fns : List Fn}

theorem core774 (hash : StreamHashCalls.Hash P) (h : check774 P cert plan fns = true) :
    Core P cert plan hash (unfusedWorldExcept skip base fns) 776 := by
  unfold check774 at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨ps, body, rp, rr, hw⟩ := h
    obtain ⟨r0, r1, hr⟩ := paramsTwo ps
    refine Core.bitVecToNat (wNm := "l96355") (nNm := "l96356") hf hr
      (Driver.firCodeEq_eq body) LimbsBigInAdapter.ofBigNat LimbsBigInAdapter.ofBigNat
      LimbsBigOutAdapter.ofBigNat (by decide) ?_ ?_ rr
    · have wf := fn_of_check (skip := skip) (base := base) hw
      simp only [expr774, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        List.map_cons, List.map_nil] at wf
      exact wf
    · intro fd' eq
      cases Option.some.inj (hf.symm.trans eq)
      exact rp

theorem core775 (hash : StreamHashCalls.Hash P) (h : check775 P cert plan fns = true) :
    Core P cert plan hash (unfusedWorldExcept skip base fns) 777 := by
  unfold check775 at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [checkBool, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨pins, hcf, hct, hem, ps, body, rp, rr, hw⟩ := h
    obtain ⟨ef, hef, hkf, haf⟩ := ctor_of_check hcf
    obtain ⟨et, het, hkt, hat⟩ := ctor_of_check hct
    obtain ⟨r0, _, h0, ps⟩ := paramsCons ps
    obtain ⟨r1, _, h1, ps⟩ := paramsCons ps
    obtain ⟨r2, _, h2, ps⟩ := paramsCons ps
    rw [h1, h2, List.map_eq_nil_iff.mp ps] at h0
    let L : BoolOutLayout P cert (.enum 9369) :=
      .ofEnum cf ct (index P cf) (index P ct) ef et hem (by simp) (by simp) hef het hkf hkt haf hat
    refine Core.bitVecUlt (wNm := "l96359") (lNm := "l96360") (rNm := "l96361")
      (asFieldNat := false) (pins_of_check pins) hf h0 (Driver.firCodeEq_eq body)
      LimbsBigInAdapter.ofBigNat LimbsBigInAdapter.ofBigNat LimbsBigInAdapter.ofBigNat
      (BoolBigOutAdapter.ofBoolOutLayout L) ?_ (by decide) (by decide) (by decide) ?_ ?_ rr
    · intro b
      cases b <;> rfl
    · have wf := fn_of_check (skip := skip) (base := base) hw
      simp [expr775, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map] at wf
      exact wf
    · intro fd' eq
      cases Option.some.inj (hf.symm.trans eq)
      exact rp

end IxCC.AiurBackend.StreamBindings.BitVecCheck
