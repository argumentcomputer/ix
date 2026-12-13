import IxCCAiur.Compression.Refine.StarkVerifier.BoundsClosure
import IxCCAiur.Compression.Refine.Pcs.FriExt
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1

/-! # The closure messages' accumulator (`Refine.StarkVerifier.BoundsMsg`)

`StarkVerifier::messages_acc(acc, ms, β, γ)` adds `mult / (β + fingerprint_γ(args))` for every
closure message, where `fingerprint_vals` is the Horner evaluation of the message's arguments
at `γ`; against the mirror's `messagesAcc` and `fingerprintVals`. The extension arithmetic is
`Refine.Pcs`'s (`eg3_add_refines`, `eg3_mul_refines`, `eg3_inv_nonzero_refines`); the deployed
inverse fails at zero, which is the mirror's rejection. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (messagesL)

theorem base_extV (x : Nat) :
    (Value.tuple [natV x, .field 0, .field 0] : SourceValue F) = extV (extOfBase x) := by
  simp [extV, extOfBase, natV]

theorem extZero_V : (Value.tuple [.field 0, .field 0, .field 0] : SourceValue F) = extV extZero := by
  simp [extV, extZero, natV]

/-- **`StarkVerifier::fingerprint_vals(γ, vals)`** is `fingerprintVals γ vals`. -/
theorem fingerprint_vals_refines_b (vals : U64List) : ∀ {fch : ExtGl} {vv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, ExtOk fch → RepU64List h vals vv →
    ObsFn W "StarkVerifier::fingerprint_vals" [extV fch, vv] h r h' cs →
    h' = h ∧ r = extV (fingerprintVals fch vals) ∧ ExtOk (fingerprintVals fch vals) := by
  induction vals with
  | nil =>
    intro fch vv r h h' cs hf hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::fingerprint_vals».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [fingerprintVals, extZero_V], by
        simpa [fingerprintVals] using Refine.Pcs.extZero_ok⟩
    · obtain ⟨_, _, he, -⟩ := u64L_cons hl ld
      cases he
  | cons v0 rest0 ih =>
    intro fch vv r h h' cs hf hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::fingerprint_vals».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, glt, hglt, gv, rec, mul, add⟩
    · cases u64L_nil hl ld
    · obtain ⟨w, l', he, rfl, hw, hl'⟩ := u64L_cons hl ld
      cases he
      obtain ⟨rfl, hlt, -⟩ := lt_p_of_gl hw glt hglt
      obtain ⟨rfl, rfl⟩ := gl_val_nat hw gv
      obtain ⟨rfl, rfl, hok⟩ := ih hf hl' rec
      obtain ⟨rfl, hm⟩ := Refine.Pcs.eg3_mul_refines mul.erase
      rw [hm.1, base_extV] at add
      obtain ⟨rfl, ha⟩ := Refine.Pcs.eg3_add_refines add.erase
      refine ⟨rfl, ?_, ?_⟩
      · rw [ha.1]
        simp [fingerprintVals, glValBytes_of_lt hw hlt]
      · simpa [fingerprintVals, glValBytes_of_lt hw hlt] using ha.2

theorem extMul_base_eq_scale (a : ExtGl) (x : U64Bytes) :
    extMul a (extOfBase (u64Nat x)) = extScale a (glValBytes x) := by
  apply Refine.Pcs.ext_eq_of_toF3 (Refine.Pcs.extMul_ok _ _) (Refine.Pcs.extScale_ok _ _)
  rw [WireBridge.toF3_extMul, WireBridge.toF3_extScale, WireBridge.toF3_extOfBase,
    CompressWrapSpec.glValBytes_eq_mod, CompressWrapSpec.glPrime_eq_p3Order, u64BytesToNat_eq,
    ZMod.natCast_mod, mul_comm]

/-- **`StarkVerifier::messages_acc(acc, ms, β, γ)`** is `messagesAcc acc ms β γ`, which accepts. -/
theorem messages_acc_refines (ms : BatchMessageList) : ∀ {acc lch fch : ExtGl}
    {mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}, ExtOk acc → ExtOk lch →
    ExtOk fch → RepMessages h ms mv →
    ObsFn W "StarkVerifier::messages_acc" [extV acc, mv, extV lch, extV fch] h r h' cs →
    h' = h ∧ (messagesAcc acc ms lch fch).ok = 1 ∧ r = extV (messagesAcc acc ms lch fch).lastAcc ∧
      ExtOk (messagesAcc acc ms lch fch).lastAcc := by
  induction ms with
  | nil =>
    intro acc lch fch mv r h h' cs hacc hl hf hm ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::messages_acc».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [messagesAcc], by simp [messagesAcc], by simpa [messagesAcc] using hacc⟩
    · obtain ⟨_, _, he, -⟩ := msgL_cons hm ld
      cases he
  | cons m0 rest0 ih =>
    intro acc lch fch mv r h h' cs hacc hl hf hm ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::messages_acc».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, fp, add1, inv, gv,
        mul, add2, rec⟩
    · cases msgL_nil hm ld
    · obtain ⟨m, ms1, he, ⟨av, hmv, hargs, hmok⟩, hm1⟩ := msgL_cons hm ld
      cases he
      obtain ⟨rfl, rfl⟩ := obtain_mk hmv
      obtain ⟨rfl, rfl, hfpok⟩ := fingerprint_vals_refines_b _ hf hargs fp
      obtain ⟨rfl, ha1⟩ := Refine.Pcs.eg3_add_refines add1.erase
      rw [ha1.1] at inv
      obtain ⟨hnz, rfl, hi⟩ := Refine.Pcs.eg3_inv_nonzero_refines inv.erase
      obtain ⟨rfl, rfl⟩ := gl_val_nat hmok gv
      rw [hi.1, base_extV] at mul
      obtain ⟨rfl, hmu⟩ := Refine.Pcs.eg3_mul_refines mul.erase
      rw [hmu.1] at add2
      obtain ⟨rfl, ha2⟩ := Refine.Pcs.eg3_add_refines add2.erase
      rw [ha2.1] at rec
      have hterm := extMul_base_eq_scale
        (extInvDirect (extAdd lch (fingerprintVals fch m0.args))) m0.multiplicity
      rw [hterm] at rec
      obtain ⟨hh, hok, hr, hrok⟩ := ih (Refine.Pcs.extAdd_ok _ _) hl hf hm1 rec
      have hz : extIsZero (extAdd lch (fingerprintVals fch m0.args)) ≠ 1 := by omega
      refine ⟨hh, ?_, ?_, ?_⟩
      · simpa [messagesAcc, hz] using hok
      · simpa [messagesAcc, hz] using hr
      · simpa [messagesAcc, hz] using hrok

/-- **The messages-accumulator leaf** (`MessagesAccLeaf`). -/
theorem messagesAccLeaf : MessagesAccLeaf := by
  intro acc lch fch M av mv lv fv r h h' cs hacc hm _ hl hf ob _
  obtain ⟨rfl, ha⟩ := hacc
  obtain ⟨rfl, hlo⟩ := hl
  obtain ⟨rfl, hfo⟩ := hf
  obtain ⟨-, hok, hr, hrok⟩ := messages_acc_refines M ha hlo hfo hm ob
  exact ⟨ob.heap_extends, hok, hr, hrok⟩

end Refine.StarkVerifier
