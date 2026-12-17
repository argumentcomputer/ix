import IxCC.Exe.Cert

/-! # The x86-64 tier an executable requires (`Exe.Cert.requiredIsaOf`)

The tier (`VerifiedExe.requiredIsa`, defined with `VerifiedExe` in `Exe/Cert.lean`) is read
off the program the verifier's own replay produced, not off the trailer, and a replayed
program is the shipped one byte for byte. This module proves what an accepted tier means
(`requiredIsaOf_within`). Every route
replays to a `Recheck.Artifact` whose `backend.program` is the typed x86 program the object
encodes, so the check covers the routes that never select for a target (plain RC and the
standard-input routes) as well as those that do.

No callee escapes the check: `IsaTarget.instrAllows` passes `call`, `callRuntime` and
`unwind` without a row check because a `call` targets a block of the same checked program,
an `unwind` executes `X86.unwindRow` (a base `mov`), and a `callRuntime` is an external
relocation, which the executable writer refuses (`X86.Exe.objectPartsFor`, `.relocations`),
so no executable links code from outside the program.

The executable's shell (startup, the standard-input reader, the machine driver) is emitted
outside the backend program and rebuilt byte for byte by `verify-exe`; that each shell uses
only base-tier rows, whatever it is built for, is proved: `X86.Exe.shell_allows_base`,
`X86.Exe.Bytes.shell_allows_base` and `X86.Exe.Machine.shell_allows_base`. -/

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert
open IxCC.Xv.Select (IsaTarget)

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
  | modern | avx512 => cases k <;> rfl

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

private theorem programAllows_of_base {t : IsaTarget} {p : X86.Program}
    (h : IsaTarget.base.programAllows p = true) : t.programAllows p = true := by
  unfold IsaTarget.programAllows at h ⊢
  refine all_mono (fun b hb => ?_) h
  unfold IsaTarget.blockAllows at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  refine ⟨all_mono (fun _ => instrAllows_of_base) hb.1, ?_⟩
  revert hb
  cases b.terminator <;> simp only [and_imp] <;> intro _ h <;> first | exact h | exact allowsOp_of_base h

private theorem programAllows_of_modern {t : IsaTarget} (ht : t == .modern || t == .avx512)
    {p : X86.Program} (h : IsaTarget.modern.programAllows p = true) : t.programAllows p = true := by
  unfold IsaTarget.programAllows at h ⊢
  refine all_mono (fun b hb => ?_) h
  unfold IsaTarget.blockAllows at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  refine ⟨all_mono (fun _ => instrAllows_of_modern ht) hb.1, ?_⟩
  revert hb
  cases b.terminator <;> simp only [and_imp] <;> intro _ h <;>
    first | exact h | exact allowsOp_of_modern ht h

private theorem programAllows_avx512 (p : X86.Program) :
    IsaTarget.avx512.programAllows p = true := by
  unfold IsaTarget.programAllows
  refine List.all_eq_true.mpr fun b _ => ?_
  unfold IsaTarget.blockAllows
  simp only [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun i _ => instrAllows_avx512 i, ?_⟩
  cases b.terminator <;> first | rfl | exact allowsOp_avx512 _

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
