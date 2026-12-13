import IxCCAiur.Compression.Refine.EndToEnd.StreamWriterCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamSliceCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamTagCheck

/-! All nine discovered Stage B specifications in the linked IxVM program.
The specification equality checks both the partition and the parameter names. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.CodecCheck

open Aiur
open IxCC.Fir (Program FunId)
open IxCC.Fir.Shape (ShapeCert)
open Lower (funName)
open BigNatLower (BigNatPlan)
open StreamElimStageB (StageBSpec)
open WitnessIO (DataByteListDesc)

def specs (P : Program) : List StageBSpec :=
  [addrSpec P "l3162", tag4Spec P "l5941", tag0Spec P "l15743",
   sliceSpec P "l17568" "l17569", skipSpec P "l36843" "l36844",
   streamSpec P, prependSpec P, tag2Spec P "l63137", wordSpec]

def checkAll (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (d : DataByteListDesc) (codecs : List StageBSpec) : Bool :=
  decide (d = bytes P) && decide (codecs = specs P) &&
  checkAddr32 P cert plan && checkTag4 P cert plan && checkTag0 P cert plan &&
  checkSlice P cert plan && checkSkip P cert plan && checkTag2 P cert plan &&
  checkWriters P cert plan

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {d : DataByteListDesc}
variable {F : Type} [Field F] [DecidableEq F]

private theorem atName {i g : FunId} {sp : StageBSpec} (impl : Codec P cert plan F d i sp)
    (name : funName i = sp.fnName) (eq : funName g = sp.fnName) : Codec P cert plan F d g sp := by
  rw [BigNatWholeProof.funName_inj_b (eq.trans name.symm)]
  exact impl

theorem all_of_check {codecs : List StageBSpec} (ids : List FunId)
    (h : checkAll P cert plan d codecs = true) :
    ∀ sp ∈ codecs, ∀ g ∈ ids, funName g = sp.fnName → Codec P cert plan F d g sp := by
  simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, rfl, addr, tag4, tag0, slice, skip, tag2, writers⟩ := h
  obtain ⟨word, prepend, stream⟩ := writers_of_check (F := F) writers
  intro sp mem g _ eq
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact atName (addr32_of_check "l3162" addr) rfl eq
  · exact atName (tag4_of_check "l5941" tag4) rfl eq
  · exact atName (tag0_of_check "l15743" tag0) rfl eq
  · exact atName (slice_of_check (nNm := "l17568") (sNm := "l17569") (by decide) slice) rfl eq
  · exact atName (skip_of_check (nNm := "l36843") (sNm := "l36844") (by decide) skip) rfl eq
  · exact atName stream rfl eq
  · exact atName prepend rfl eq
  · exact atName (tag2_of_check "l63137" tag2) rfl eq
  · exact atName word rfl eq

/-- info: 'IxCC.AiurBackend.StreamBindings.CodecCheck.all_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_of_check

end IxCC.AiurBackend.StreamBindings.CodecCheck
