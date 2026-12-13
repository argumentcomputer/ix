import IxCCAiur.Compression.Refine.EndToEnd.StreamGuarded
import IxCCAiur.Compression.Refine.EndToEnd.StreamStringAdapters
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarCheck

/-! A successful structural check supplies the complete scalar encoder binding.
The caller's Unicode range invariant is separate and is used by ScalarEncoder.sound. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.ScalarEncoder

open Aiur.Generic.SourceSemantics (World)
open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName qualified qualifyExprF qualifyExpr qualifyName hasDoubleColon)
open WitnessIO (DataByteListDesc dataByteListToStreamName dataByteListToStreamBody
  streamToDataByteListName streamToDataByteListBody IxVMIOWorld)
open BigNatLower (BigNatPlan)
open Gadgets (WorldHasFn FieldCompatible)
open CodecBytesBoundSound (DataByteListLayout DataIdsSlotClean)
open InlineFuseDriverBridge (unfusedWorldExcept)

variable {F : Type} [Field F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {l : Layout}
variable {skip : List String} {base : World F} {fns : List Fn} {g : FunId}

theorem fn_of_check {name : String} {ps : List String} {body : Expr}
    (h : checkFn fns name ps body = true) :
    WorldHasFn (unfusedWorldExcept skip base fns) (qualified name) ps (qualifyExprF F body) := by
  unfold checkFn at h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro args types locals body he
    simp only [unfusedWorldExcept, InlineFuseProof.overlayWorld, hf] at he
    split at he
    · rename_i hlen
      cases he
      exact ⟨rfl, by simpa using hlen, rfl, rfl⟩
    · contradiction
  · contradiction

theorem qualify_expr (d : DataByteListDesc) (cp tl : String)
    (ht : hasDoubleColon (dataByteListToStreamName d).toList = false)
    (hf : hasDoubleColon (streamToDataByteListName d).toList = false) :
    qualifyExprF F (expr d cp tl) =
      .call (qualified (streamToDataByteListName d)) (some [])
        [.call "KernelPrim::utf8_encode_prepend" (some [])
          [.var cp, .call (qualified (dataByteListToStreamName d)) (some []) [.var tl]]] := by
  simp [expr, qualifyExprF, qualifyExpr, qualifyName, ht, hf, Aiur.Generic.Expr.map]
  rfl

theorem ctor_inj (h : Lower.allDistinct (P.ctors.map (·.key)) = true)
    (i j : Nat) (e f : IxCC.Lam.CtorInfo) (he : P.ctors[i]? = some e)
    (hf : P.ctors[j]? = some f) (heq : e.key = f.key) : i = j := by
  have hd := (Lower.allDistinct_iff_nodup _).mp h
  have hi : i < (P.ctors.map (·.key)).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp he).choose
  apply (List.Nodup.getElem?_inj hi hd).mp
  simp [he, hf, heq]

theorem list_of_check {d b : Nat} {cn cc : CtorInfo} {sh : IxCC.Shape.Shape}
    (h : checkList P cert plan d cn cc sh b = true) :
    (∃ en ec, Nonempty (DataByteListLayout P cert d cn cc
      (index P cn) (index P cc) en ec)) ∧ DataIdsSlotClean P cert plan [d] := by
  simp only [checkList] at h
  split at h
  · rename_i D en ec hd hn hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', and_assoc] at h
    obtain ⟨hds, hp, ht, hk, hnm, hkn, hkc, han, hac, hrh, hrt, hb, hclean⟩ := h
    constructor
    · refine ⟨en, ec, ⟨⟨D, sh, .data d, hd, hp, ht, ?_, ?_, ?_, hk, hnm, hn, hc,
        hkn, hkc, han, hac, .inr ⟨b, of_decide_eq_true hb, hrh⟩, hrt⟩⟩⟩
      · simp [hds]
      · simp [hds]
      · intro k fl
        simp [hds]
    · exact dataIdsSlotClean_of_check hclean
  · contradiction

private theorem two_params (ps : List (Nat × IxCC.Fir.Rep)) (h : ps.map Prod.fst = [0, 1]) :
    ∃ r0 r1, ps = [(0, r0), (1, r1)] := by
  match ps with
  | [(x, r0), (y, r1)] =>
    simp at h
    exact ⟨r0, r1, by rw [h.1, h.2]⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at h

variable [DecidableEq F]

theorem of_check (fc : FieldCompatible F) (hix : IxVMIOWorld (unfusedWorldExcept skip base fns))
    (h : check P cert plan fns g l = true) :
    ScalarEncoder P cert plan (unfusedWorldExcept skip base fns) g := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hkeys, hl, hf, hw⟩ := h
  obtain ⟨⟨en, ec, ⟨L⟩⟩, hclean⟩ := list_of_check (show checkList P cert plan l.d l.cn l.cc (.natLt 256) 256 = true from hl)
  simp only [checkWrappers, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc] at hw
  obtain ⟨hne, hnt, hnf, hto, hfrom, hcall⟩ := hw
  have hfn := fn_of_check (skip := skip) (base := base) hcall
  rw [qualify_expr _ _ _ hnt hnf] at hfn
  unfold checkFir at hf
  split at hf
  · contradiction
  · rename_i fd hfd
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hf
    obtain ⟨hp, har, hps, hbody, hpr, hret⟩ := hf
    obtain ⟨r0, r1, hparams⟩ := two_params fd.params hps
    refine .mk (b := Lower.natLimit) (cpNm := l.cp) (tlNm := l.tl)
      (pins_of_check hp) har hfd hparams (Driver.firCodeEq_eq hbody) _
      (StreamStrings.Matches.ofWire fc hix L hclean (List.mem_singleton_self _)
        (ctor_inj hkeys) hnt hnf (fn_of_check hto) (fn_of_check hfrom))
      hne hfn ?_ hret
    intro fd' heq
    rw [hfd, Option.some.injEq] at heq
    subst fd'
    exact hpr

theorem of_base_check {s : Aiur.Generic.Source F}
    (fc : FieldCompatible F) (hix : IxVMIOWorld s.world)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hskip : (skip.all fun nm => !IxVMCertChain.isIxVMIOQName nm) = true)
    (h : check P cert plan fns g l = true) :
    ScalarEncoder P cert plan (unfusedWorldExcept skip s.world fns) g :=
  of_check fc (IxVMCertChain.ixvmIOWorld_unfusedWorldExcept fns hlib hskip hix) h

/-- Check the source library and the executable overlay together. -/
def checkSource (s : Aiur.Generic.Source F) (skip : List String) (P : Program)
    (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) (g : FunId) (l : Layout) : Bool :=
  check P cert plan fns g l &&
  InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s &&
  skip.all (fun nm => !IxVMCertChain.isIxVMIOQName nm) &&
  Blake3Spec.checkBlake3World s && WitnessIO.checkIxvmIOFunctions s

theorem of_source_check {s : Aiur.Generic.Source F} (fc : FieldCompatible F)
    (h : checkSource s skip P cert plan fns g l = true) :
    ScalarEncoder P cert plan (unfusedWorldExcept skip s.world fns) g := by
  simp only [checkSource, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hc, hlib, hskip, hb, hio⟩ := h
  exact of_base_check fc
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hb) hio)
    hlib hskip hc

end IxCC.AiurBackend.StreamBindings.ScalarEncoder
