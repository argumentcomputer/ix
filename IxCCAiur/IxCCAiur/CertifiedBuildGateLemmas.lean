import IxCCAiur.CertifiedBuild
import IxCCAiur.BoundHookBelow

/-! # From the driver's gate Booleans to the headline hypotheses

The pinned compiled-IxVM headlines
(`Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked`
and its two-run sibling) state two of their hypotheses in a form the driver does not evaluate
literally. This file proves that the driver's form implies the theorem's.

1. **`hStrict`.** The theorem takes `strictOk` of `evaluateCertifiedCutoverChecks` with no
   bindings allowlist and no explicit root address. `ixcc-aiur --certified-build` evaluates it
   with the parsed `--certified-bindings-allowlist` and, when `--expected-root-address` is
   given, with that address.
   - `checkTypedLinkedBindingsAllowlist_weaken_none`: the bindings check against an allowlist
     implies the check against none (the allowlist only adds conjuncts).
   - `evaluateCertifiedCutoverChecks_strictOk_weaken_allowlist`: the same for `strictOk`, every
     other argument unchanged.
   - `evaluateCertifiedCutoverChecks_rootAddr_canonical`: for the root `IxCCAiur.IxVM.verify`,
     naming `canonicalIxvmVerifyRootAddress` explicitly is the same report as naming none.
   - `strictOk_theoremForm_of_driverForm`: the two together.
2. **`hDepthCap`.** The parent headlines take
   `inlineFuseDepthBound u32SpecDepth (groupedCallDepth rowCap n e) ≤ maxDepth` with
   `maxDepth ≤ natLimit`; the driver evaluates `checkGroupedCallDepthCap rowCap n e true u32D`.
   `hDepthCap_of_checkGroupedCallDepthCap` is the implication at `u32D = u32SpecDepth`.

No statement of `CertifiedBuild.lean` changes. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBuild

/-! ## `hStrict`: the bindings allowlist -/

private theorem and_true_of_and {a b : Bool} (h : (a && b) = true) : (a && true) = true := by
  rw [Bool.and_eq_true] at h
  rw [h.1]
  rfl

/-- **The bindings allowlist only adds conjuncts.** A linked program that passes
`checkTypedLinkedBindingsAllowlist` against an allowlist passes it against none. -/
theorem checkTypedLinkedBindingsAllowlist_weaken_none {l : Driver.TypedLinked}
    {allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist}
    (h : checkTypedLinkedBindingsAllowlist l allowlist? = true) :
    checkTypedLinkedBindingsAllowlist l none = true := by
  unfold checkTypedLinkedBindingsAllowlist at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hOnly, hAddr⟩, hFun⟩, hLinked⟩ := h
  rw [List.all_eq_true] at hAddr hFun hLinked
  refine ⟨⟨⟨hOnly, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    rintro ⟨addr, fs⟩ hp
    have h1 := hAddr (addr, fs) hp
    revert h1
    dsimp only
    cases fs.intrinsic with
    | none => exact fun h1 => h1
    | some sym =>
      dsimp only
      cases CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
      | none => exact fun h1 => h1
      | some k => exact fun h1 => and_true_of_and h1
  · rw [List.all_eq_true]
    rintro ⟨fid, fs⟩ hp
    have h1 := hFun (fid, fs) hp
    revert h1
    dsimp only
    cases fs.intrinsic with
    | none => exact fun h1 => h1
    | some sym =>
      dsimp only
      cases CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
      | none => exact fun h1 => h1
      | some k => exact fun h1 => and_true_of_and h1
  · rw [List.all_eq_true]
    rintro ⟨nm, sym, flag⟩ hp
    have h1 := hLinked (nm, sym, flag) hp
    revert h1
    dsimp only
    cases CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
    | none => exact fun h1 => h1
    | some k => exact fun h1 => and_true_of_and h1

/-- `strictOk` reads the bindings-allowlist field as one positive conjunct: a report that passes
with that field replaced by `b` passes as it is, whenever `b = true` gives the field. -/
theorem CertifiedCutoverReport.strictOk_of_allowlistOk_imp {r : CertifiedCutoverReport} {b : Bool}
    (hb : b = true → r.certifiedBindingsAllowlistOk = true)
    (h : ({ r with certifiedBindingsAllowlistOk := b } : CertifiedCutoverReport).strictOk = true) :
    r.strictOk = true := by
  unfold CertifiedCutoverReport.strictOk CertifiedCutoverReport.mandatoryOk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.1.1, hb h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- The bindings allowlist enters `evaluateCertifiedCutoverChecks` in one field only. -/
theorem evaluateCertifiedCutoverChecks_allowlist_eq (l : Driver.TypedLinked) (fuelEraseMin : Nat)
    (inlineFuseEnabled : Bool) (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist) (expectedRootName : String)
    (constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse allowByteListElim : Bool)
    (expectedRootAddr? : Option IxCC.Ixon.Address) :
    evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? allowlist?
        expectedRootName constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse
        allowByteListElim expectedRootAddr? =
      { evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? none
          expectedRootName constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse
          allowByteListElim expectedRootAddr? with
        certifiedBindingsAllowlistOk := checkTypedLinkedBindingsAllowlist l allowlist? } :=
  rfl

/-- **`strictOk` with an allowlist implies `strictOk` without one**, every other argument of
`evaluateCertifiedCutoverChecks` unchanged. The headline theorems state `hStrict` without an
allowlist; `ixcc-aiur --certified-build --certified-bindings-allowlist FILE` evaluates it with
the parsed file. -/
theorem evaluateCertifiedCutoverChecks_strictOk_weaken_allowlist
    {l : Driver.TypedLinked} {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {front? : Option Driver.Front}
    {allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist}
    {expectedRootName : String}
    {constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse allowByteListElim : Bool}
    {expectedRootAddr? : Option IxCC.Ixon.Address}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?
      allowlist? expectedRootName constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse
      allowByteListElim expectedRootAddr?).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?
      none expectedRootName constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse
      allowByteListElim expectedRootAddr?).strictOk = true := by
  rw [evaluateCertifiedCutoverChecks_allowlist_eq] at h
  exact CertifiedCutoverReport.strictOk_of_allowlistOk_imp
    (fun hb => checkTypedLinkedBindingsAllowlist_weaken_none hb) h

/-! ## `hStrict`: the expected root address -/

/-- For the root `IxCCAiur.IxVM.verify`, an explicit `canonicalIxvmVerifyRootAddress` resolves to
what no explicit address resolves to. -/
theorem resolveExpectedCutoverRootAddress_canonical :
    resolveExpectedCutoverRootAddress expectedCertifiedRootName
        (some canonicalIxvmVerifyRootAddress) =
      resolveExpectedCutoverRootAddress expectedCertifiedRootName none := by
  simp [resolveExpectedCutoverRootAddress]

/-- The front root-identity check at the explicit canonical address is the check at none. -/
theorem checkFrontPureVerifyRootName_canonical (fr : Driver.Front) (rootIdx : Nat) :
    checkFrontPureVerifyRootName fr rootIdx expectedCertifiedRootName
        (some canonicalIxvmVerifyRootAddress) =
      checkFrontPureVerifyRootName fr rootIdx expectedCertifiedRootName none := by
  simp only [checkFrontPureVerifyRootName, checkSrcEnvRootIdentity,
    resolveExpectedCutoverRootAddress_canonical]

/-- **The explicit canonical root address is the default.** For the root
`IxCCAiur.IxVM.verify`, `evaluateCertifiedCutoverChecks` with
`expectedRootAddr? = some canonicalIxvmVerifyRootAddress` is the report with
`expectedRootAddr? = none`. An explicit address other than the canonical one is a different
check, which this lemma does not relate to the theorem's. -/
theorem evaluateCertifiedCutoverChecks_rootAddr_canonical (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    (constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse allowByteListElim : Bool) :
    evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? allowlist?
        expectedCertifiedRootName constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse
        allowByteListElim (some canonicalIxvmVerifyRootAddress) =
      evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? allowlist?
        expectedCertifiedRootName constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse
        allowByteListElim none := by
  simp only [evaluateCertifiedCutoverChecks, checkFrontPureVerifyRootName_canonical]

/-- **The driver's `strictOk` gives the theorem's `hStrict`.** `ixcc-aiur --certified-build`
with a bindings allowlist and `--expected-root-address` equal to the canonical address of
`IxCCAiur.IxVM.verify` evaluates the left-hand report; the pinned headlines take the
right-hand one (no allowlist, no explicit address). -/
theorem strictOk_theoremForm_of_driverForm
    {l : Driver.TypedLinked} {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {front? : Option Driver.Front}
    {allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist}
    {constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse allowByteListElim : Bool}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?
      allowlist? expectedCertifiedRootName constFoldEnabled deadJpEraseEnabled
      allowCertifiedInlineFuse allowByteListElim
      (some canonicalIxvmVerifyRootAddress)).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?
      none expectedCertifiedRootName constFoldEnabled deadJpEraseEnabled
      allowCertifiedInlineFuse allowByteListElim).strictOk = true := by
  rw [evaluateCertifiedCutoverChecks_rootAddr_canonical] at h
  exact evaluateCertifiedCutoverChecks_strictOk_weaken_allowlist h

/-! ## `hDepthCap`: the grouped call-depth cap -/

/-- **The driver's fused depth-cap check bounds the fused call depth by `natLimit`.**
`checkGroupedCallDepthCap rowCap n e true u32D` is the Boolean `ixcc-aiur` evaluates
(`h_depth_cap_ok` of `verify-ixvm-pin`, and the certified build's own gate). -/
theorem inlineFuseDepthBound_succ_le_natLimit_of_checkGroupedCallDepthCap
    {rowCap inlinedFnCount maxExpandDepth u32D : Nat}
    (h : checkGroupedCallDepthCap rowCap inlinedFnCount maxExpandDepth true u32D = true) :
    InlineFuseDriverBridge.u32SpecDepth ≤ u32D ∧
      InlineFuseDriverBridge.inlineFuseDepthBound u32D
          (BoundHookBelow.groupedCallDepth rowCap inlinedFnCount maxExpandDepth) + 1 ≤
        Lower.natLimit := by
  unfold checkGroupedCallDepthCap at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

/-- **`hDepthCap` from the driver's check**, in the shape the parent headlines take it
(`…_bits_124_of_checkLinked`, `…_bits_123_of_checkLinked`) at `maxDepth = natLimit`. -/
theorem hDepthCap_of_checkGroupedCallDepthCap {rowCap inlinedFnCount maxExpandDepth : Nat}
    (h : checkGroupedCallDepthCap rowCap inlinedFnCount maxExpandDepth true
      InlineFuseDriverBridge.u32SpecDepth = true) :
    InlineFuseDriverBridge.inlineFuseDepthBound InlineFuseDriverBridge.u32SpecDepth
        (BoundHookBelow.groupedCallDepth rowCap inlinedFnCount maxExpandDepth) ≤
      Lower.natLimit :=
  Nat.le_of_succ_le
    (inlineFuseDepthBound_succ_le_natLimit_of_checkGroupedCallDepthCap h).2

/-! ## Axiom fences -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkTypedLinkedBindingsAllowlist_weaken_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTypedLinkedBindingsAllowlist_weaken_none

/-- info: 'IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks_strictOk_weaken_allowlist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluateCertifiedCutoverChecks_strictOk_weaken_allowlist

/-- info: 'IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks_rootAddr_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluateCertifiedCutoverChecks_rootAddr_canonical

/-- info: 'IxCC.AiurBackend.CertifiedBuild.strictOk_theoremForm_of_driverForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictOk_theoremForm_of_driverForm

/-- info: 'IxCC.AiurBackend.CertifiedBuild.hDepthCap_of_checkGroupedCallDepthCap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms hDepthCap_of_checkGroupedCallDepthCap

end AxiomFences

end IxCC.AiurBackend.CertifiedBuild
