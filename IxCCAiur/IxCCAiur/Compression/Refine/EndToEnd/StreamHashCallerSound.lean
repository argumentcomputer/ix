import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashCallerCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashBinding

/-! # Soundness of the domain-separated BLAKE3 callers

The two branches are specialized to the checked Stage A implementation.
The writer bodies are extracted from the same program as the domain calls.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.HashCallerCheck

open Aiur.Generic.SourceSemantics (World)
open IxCC.Fir (Program FunId Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn qualifyExpr qualifyExprF)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open TypedRep (Rep)
open ByteCheck (arg unpack)
open CodecBytesBoundSound CodecCheck
open ScalarEncoder (fn_of_check)
open InlineFuseDriverBridge (unfusedWorldExcept)

variable {F : Type} [Field F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
variable {skip : List String} {base : World F} {fns : List Fn} {g : FunId}

private theorem call_of_check {rs : List Rep} {body : Code}
    (h : checkCall P cert plan g rs body = true) :
    BigSlotBridge (F := F) P cert plan g ∧
    (∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rs) ∧
    funRetRep P cert g = .data 0 ∧
    ∃ fd, P.fun? g = some fd ∧ fd.params.map Prod.fst = List.range rs.length ∧ fd.body = body := by
  unfold checkCall at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨hs, ps, rp, rr, code⟩ := h
    refine ⟨bigSlotBridge_of_check hs, ?_, rr, fd, hf, ps, Driver.firCodeEq_eq code⟩
    intro f eq
    cases Option.some.inj (hf.symm.trans eq)
    exact rp

private theorem qualifyLeaf (d : String) :
    qualifyExprF F (leafExpr P d) =
      unpackDigestWordsBody 0 (ctorName P cd) false "d" (.var d) fun ed =>
        packDigestWordsBody 0 (ctorName P cd) false
          (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed]) := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
  simp [hr, leafExpr, unpack, pack, unpackDigestWordsBody, packDigestWordsBody,
    qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
  rfl

private theorem qualifyNode (l r : String) :
    qualifyExprF F (nodeExpr P l r) =
      unpackDigestWordsBody 0 (ctorName P cd) false "l" (.var l) fun el =>
      unpackDigestWordsBody 0 (ctorName P cd) false "r" (.var r) fun er =>
        packDigestWordsBody 0 (ctorName P cd) false
          (.call "BytesPrim::blake3_hash_node65" (some []) [el, er]) := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
  simp [hr, nodeExpr, unpack, pack, unpackDigestWordsBody, packDigestWordsBody,
    qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
  rfl

set_option maxHeartbeats 1000000 in
theorem of_check [DecidableEq F] {d : WitnessIO.DataByteListDesc}
    {spec : StreamElimBridge.F13StageASpec}
    (h : StreamHashWords.check P cert plan d spec 13 StreamHashWords.pinned = true)
    (hc : check P cert plan fns g = true) :
    Core P cert plan (checkedHash h) (unfusedWorldExcept skip base fns) g := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc] at hc
  obtain ⟨writers, cases⟩ := hc
  simp only [checkWriters, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at writers
  obtain ⟨_, hd, hbox, hw, hp, hs⟩ := writers
  obtain ⟨_, ⟨ld⟩⟩ := digestIn_of_check hd
  obtain ⟨_, ⟨lo⟩⟩ := digest_of_check hd
  obtain ⟨_, _, _, fw, ew, mw, bw⟩ := writer_of_check (F := F) hw
  obtain ⟨_, _, _, fp, ep, mp, bp⟩ := writer_of_check (F := F) hp
  obtain ⟨_, _, _, fs, es, ms, bs⟩ := writer_of_check (F := F) hs
  obtain ⟨rw0, rw1, aw⟩ := pairParams (fd := fw) mw
  obtain ⟨rp0, rp1, ap⟩ := pairParams (fd := fp) mp
  obtain ⟨rs0, as⟩ := oneParam (fd := fs) ms
  have prep : StreamWriterCalls.PrependBody P cd cc fp.body :=
    ⟨425, fw, rw0, rw1, bp, ew, aw, bw⟩
  have stream : StreamWriterCalls.StreamBody P cd cn cc fs.body :=
    ⟨246, fp, rp0, rp1, bs, ep, ap, prep⟩
  rcases cases with ⟨rfl, hcall, hf⟩ | ⟨rfl, hcall, hlr, fresh, hf⟩
  · obtain ⟨slot, params, ret, fd, he, hm, code⟩ := call_of_check (F := F) hcall
    obtain ⟨r, ps⟩ := oneParam (fd := fd) hm
    refine .hashLeaf33 (dNm := arg fns 123 0) slot ld lo ?_ params ret
      ⟨rfl, fd, r, 245, fs, rs0, he, ps, code, es, as, stream, rfl, rfl⟩
    rw [hbox]
    have hx := fn_of_check (base := base) (skip := skip) hf
    rw [qualifyLeaf] at hx
    exact hx
  · obtain ⟨slot, params, ret, fd, he, hm, code⟩ := call_of_check (F := F) hcall
    obtain ⟨r, s, ps⟩ := pairParams (fd := fd) hm
    refine .hashNode65 slot ld ld lo hlr fresh ?_ params ret
      ⟨rfl, fd, r, s, 245, fs, rs0, 246, fp, rp0, rp1, he, ps, code, es, as,
        stream, ep, ap, prep, rfl, rfl⟩
    rw [hbox]
    have hx := fn_of_check (base := base) (skip := skip) hf
    rw [qualifyNode] at hx
    exact hx

/-- info: 'IxCC.AiurBackend.StreamBindings.HashCallerCheck.of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_check

end IxCC.AiurBackend.StreamBindings.HashCallerCheck
