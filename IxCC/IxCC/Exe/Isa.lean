import IxCC.Xv.Select.IsaTarget

/-! # The x86-64 tier an executable requires (`Exe.Cert.requiredIsaOf`)

The tier is read off the program the verifier's own replay produced, not off the trailer, and a
replayed program is the shipped one byte for byte. This module defines `RequiredIsa` /
`requiredIsaOf` and proves what an accepted tier means (`requiredIsaOf_within`).

No callee escapes the check: `IsaTarget.instrAllows` passes `call`, `callRuntime` and
`unwind` without a row check because a `call` targets a block of the same checked program,
an `unwind` executes `X86.unwindRow` (a base `mov`), and a `callRuntime` is an external
relocation, which the executable writer refuses (`X86.Exe.objectPartsFor`, `.relocations`),
so no executable links code from outside the program. -/

namespace IxCC.Exe.Cert

open IxCC.Xv.Select (IsaTarget)

/-- The weakest published x86-64 profile a typed program runs on (`x86_64-base`, `x86_64-modern`,
or `x86_64-avx512`). -/
inductive RequiredIsa where
  | base
  | modern
  | avx512
  deriving DecidableEq, Repr, Inhabited

def requiredIsaOf (p : X86.Program) : RequiredIsa :=
  if IsaTarget.base.programAllows p then .base
  else if IsaTarget.modern.programAllows p then .modern
  else .avx512

def RequiredIsa.render : RequiredIsa → String
  | .base => "x86_64-base"
  | .modern => "x86_64-modern"
  | .avx512 => "x86_64-avx512"

/-- Whether a processor matching profile `t` runs a program requiring `r`. -/
def RequiredIsa.within : RequiredIsa → IsaTarget → Bool
  | .base, _ => true
  | .modern, t => t == .modern || t == .avx512
  | .avx512, t => t == .avx512

private theorem allowsOp_of_base {t : IsaTarget} {o : X86.Op}
    (h : IsaTarget.base.allowsOp o = true) : t.allowsOp o = true := by
  unfold IsaTarget.allowsOp at h ⊢
  generalize o.isaTier = k at h ⊢
  cases t <;> cases k <;> simp_all [IsaTarget.allowsTier]

private theorem allowsOp_of_modern {t : IsaTarget} (ht : (t == .modern || t == .avx512) = true)
    {o : X86.Op} (h : IsaTarget.modern.allowsOp o = true) : t.allowsOp o = true := by
  unfold IsaTarget.allowsOp at h ⊢
  generalize o.isaTier = k at h ⊢
  cases t with
  | base => exact absurd ht (by decide)
  | modern => exact h
  | avx512 => cases k <;> rfl

private theorem allowsOp_avx512 (o : X86.Op) : IsaTarget.avx512.allowsOp o = true := by
  unfold IsaTarget.allowsOp
  cases o.isaTier <;> rfl

private theorem all_mono {α : Type} {l : List α} {f g : α → Bool}
    (hfg : ∀ a, f a = true → g a = true) (h : l.all f = true) : l.all g = true :=
  List.all_eq_true.mpr fun a ha => hfg a (List.all_eq_true.mp h a ha)

private theorem instrAllows_of_base {t : IsaTarget} {i : X86.Instr}
    (h : IsaTarget.base.instrAllows i = true) : t.instrAllows i = true := by
  cases i <;> simp only [IsaTarget.instrAllows, Bool.and_eq_true] at h ⊢
  · exact allowsOp_of_base h
  · exact ⟨allowsOp_of_base h.1, allowsOp_of_base h.2⟩
  · exact ⟨allowsOp_of_base h.1, all_mono (fun _ => allowsOp_of_base) h.2⟩

private theorem instrAllows_of_modern {t : IsaTarget} (ht : (t == .modern || t == .avx512) = true)
    {i : X86.Instr} (h : IsaTarget.modern.instrAllows i = true) : t.instrAllows i = true := by
  cases i <;> simp only [IsaTarget.instrAllows, Bool.and_eq_true] at h ⊢
  · exact allowsOp_of_modern ht h
  · exact ⟨allowsOp_of_modern ht h.1, allowsOp_of_modern ht h.2⟩
  · exact ⟨allowsOp_of_modern ht h.1, all_mono (fun _ => allowsOp_of_modern ht) h.2⟩

private theorem instrAllows_avx512 (i : X86.Instr) : IsaTarget.avx512.instrAllows i = true := by
  cases i <;> simp only [IsaTarget.instrAllows, Bool.and_eq_true]
  · exact allowsOp_avx512 _
  · exact ⟨allowsOp_avx512 _, allowsOp_avx512 _⟩
  · exact ⟨allowsOp_avx512 _, List.all_eq_true.mpr fun _ _ => allowsOp_avx512 _⟩

private theorem allowsFeatures_of_base {t : IsaTarget} {mask : UInt32}
    (h : IsaTarget.base.allowsFeatures mask = true) : t.allowsFeatures mask = true := by
  have hm : mask = 0 := by
    simp only [IsaTarget.allowsFeatures, IsaTarget.featureMask, beq_iff_eq] at h
    have hnot : (~~~(0 : UInt32)) = 0xFFFFFFFF := rfl
    rw [hnot] at h
    apply UInt32.eq_of_toBitVec_eq
    have hbv : mask.toBitVec &&& BitVec.allOnes 32 = 0#32 := by
      simpa [UInt32.toBitVec_and] using congrArg UInt32.toBitVec h
    rwa [BitVec.and_allOnes] at hbv
  subst hm
  exact IsaTarget.allowsFeatures_zero t

private theorem allowsFeatures_avx512 (b : X86.ExternBlob) :
    IsaTarget.avx512.allowsFeatures b.featureMask = true := by
  simp only [IsaTarget.allowsFeatures, IsaTarget.featureMask, X86.ExternBlob.featureMask,
    X86.ExternAbi.modeledFeatureMask32, beq_iff_eq]
  have hnot : (~~~(0x00FFFFFF : UInt32)) = 0xFF000000 := rfl
  rw [hnot]
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and, BitVec.and_assoc]
  have hzero : ((0x00FFFFFF : UInt32).toBitVec &&& (0xFF000000 : UInt32).toBitVec) = 0#32 := rfl
  rw [hzero, BitVec.and_zero]
  rfl

private theorem allowsFeatures_of_modern {t : IsaTarget} (ht : (t == .modern || t == .avx512) = true)
    {b : X86.ExternBlob} (h : IsaTarget.modern.allowsFeatures b.featureMask = true) :
    t.allowsFeatures b.featureMask = true := by
  cases t with
  | base => exact absurd ht (by decide)
  | modern => exact h
  | avx512 => exact allowsFeatures_avx512 b

private theorem programAllows_of_base {t : IsaTarget} {p : X86.Program}
    (h : IsaTarget.base.programAllows p = true) : t.programAllows p = true := by
  unfold IsaTarget.programAllows at h ⊢
  refine all_mono (fun b hb => ?_) h
  unfold IsaTarget.blockAllows at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  refine ⟨all_mono (fun _ => instrAllows_of_base) hb.1, ?_⟩
  revert hb
  cases b.terminator <;> simp only [and_imp] <;> intro _ h <;>
    first | exact h | exact allowsOp_of_base h | exact allowsFeatures_of_base h

private theorem programAllows_of_modern {t : IsaTarget} (ht : t == .modern || t == .avx512)
    {p : X86.Program} (h : IsaTarget.modern.programAllows p = true) : t.programAllows p = true := by
  unfold IsaTarget.programAllows at h ⊢
  refine all_mono (fun b hb => ?_) h
  unfold IsaTarget.blockAllows at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  refine ⟨all_mono (fun _ => instrAllows_of_modern ht) hb.1, ?_⟩
  revert hb
  cases b.terminator <;> simp only [and_imp] <;> intro _ h <;>
    first | exact h | exact allowsOp_of_modern ht h | exact allowsFeatures_of_modern ht h

private theorem programAllows_avx512 (p : X86.Program) :
    IsaTarget.avx512.programAllows p = true := by
  unfold IsaTarget.programAllows
  refine List.all_eq_true.mpr fun b _ => ?_
  unfold IsaTarget.blockAllows
  simp only [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun i _ => instrAllows_avx512 i, ?_⟩
  cases b.terminator <;> first | rfl | exact allowsOp_avx512 _ | exact allowsFeatures_avx512 _

/-- A program accepted as within profile `t` runs only rows `t` admits. -/
theorem requiredIsaOf_within {p : X86.Program} {t : IsaTarget}
    (h : (requiredIsaOf p).within t = true) : t.programAllows p = true := by
  unfold requiredIsaOf at h
  by_cases hb : IsaTarget.base.programAllows p = true
  · exact programAllows_of_base hb
  · by_cases hm : IsaTarget.modern.programAllows p = true
    · simp only [hb, hm, Bool.false_eq_true, ↓reduceIte, RequiredIsa.within] at h
      exact programAllows_of_modern h hm
    · simp only [hb, hm, Bool.false_eq_true, ↓reduceIte, RequiredIsa.within] at h
      cases t with
      | base | modern => exact absurd h (by decide)
      | avx512 => exact programAllows_avx512 p

end IxCC.Exe.Cert
