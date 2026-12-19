import IxCCAiur.CodecBytesBoundSound

/-! Check all field slots on the finite set of data types reached from a binding.
The closure test rejects any reference outside that set and all boxed objects. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Aiur
open IxCC.Fir (Program FunId)
open IxCC.Fir.Shape (ShapeCert)
open TypedRep (Rep scanFeatures repOf dataIsPtr dataFieldNeedsPtr)
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (bigFast bigDataFieldRep paramBigReps retBigRep)
open BoundLink (funParamReps funRetRep)
open CodecBytesBoundSound

def checkCleanBase (dids : List Nat) : Rep → Bool
  | .obj => false
  | .data d => dids.contains d
  | _ => true

theorem cleanBase_of_check {dids : List Nat} {r : Rep} (h : checkCleanBase dids r = true) :
    CleanBaseRep dids r := by
  cases r <;> simp [checkCleanBase, CleanBaseRep] at h ⊢
  exact h

def checkDataIdsSlotClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dids : List Nat) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dids.all fun d => (cert.data? d).all fun D =>
    fast.isPtrData d == dataIsPtr P cert feat d &&
    D.ctors.zipIdx.all fun ((_, fl), ci) =>
      fl.zipIdx.all fun (sh, fi) =>
        let r := repOf P cert feat sh
        checkCleanBase dids r &&
        bigDataFieldRep plan fast d ci fi sh == .base r &&
        fast.dataFieldNeedsPtr d r == dataFieldNeedsPtr P cert feat d r

theorem dataIdsSlotClean_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} (h : checkDataIdsSlotClean P cert plan dids = true) :
    DataIdsSlotClean P cert plan dids := by
  intro d hd D hD
  have chk := (Option.all_eq_true _ _).mp (List.all_eq_true.mp h d hd) D hD
  rw [Bool.and_eq_true, beq_iff_eq] at chk
  refine ⟨chk.1, ?_⟩
  intro ci k fl hci fi sh hfi
  have fields := List.all_eq_true.mp chk.2 ((k, fl), ci) (List.mem_zipIdx_iff_getElem?.mpr hci)
  have eq := List.all_eq_true.mp fields (sh, fi) (List.mem_zipIdx_iff_getElem?.mpr hfi)
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  exact ⟨cleanBase_of_check eq.1.1, eq.1.2, eq.2⟩

def checkBigSlotBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dids : List Nat) (g : FunId) : Bool :=
  let fast := bigFast P cert
  let ret := funRetRep P cert g
  checkDataIdsSlotClean P cert plan dids &&
  retBigRep cert plan fast g == .base ret && checkCleanBase dids ret &&
  (P.fun? g).all fun fd =>
    let ps := funParamReps P cert g fd
    paramBigReps cert plan fast g fd == ps.map BigRep.base && ps.all (checkCleanBase dids)

theorem bigSlotBridge_of_check {F : Type} [Field F] {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {dids : List Nat} {g : FunId}
    (h : checkBigSlotBridge P cert plan dids g = true) :
    BigSlotBridge (F := F) P cert plan g := by
  simp only [checkBigSlotBridge, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true] at h
  refine BigSlotBridge.ofBaseClean (dataIdsSlotClean_of_check h.1.1.1) ?_
    ⟨h.1.1.2, cleanBase_of_check h.1.2⟩
  intro fd hf
  exact ⟨(h.2 fd hf).1, fun r hr =>
    cleanBase_of_check (List.all_eq_true.mp (h.2 fd hf).2 r hr)⟩

end IxCC.AiurBackend.StreamBindings
