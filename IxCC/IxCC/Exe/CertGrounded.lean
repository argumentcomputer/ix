import IxCC.Exe.CertShaped

/-! # `verifyExeBytesCertified` at the grounded and shaped levels

What `verify-exe` and `compile --embed-cert` accept at the grounded level is what exactly one of
the three grounded verifiers accepts, the one the trailer's recorded route names:
`verifyExeBytesGrounded` (scalar shape) when the trailer records no trap-allowing route,
`verifyExeBytesGroundedT` (trap-allowing array shape) when it records one, and
`verifyExeBytesGroundedBytes` for a standard-input executable. Each of them has its
shipped-file theorem (`IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGrounded`,
`…A_of_verifyExeBytesGroundedT`, `…_of_verifyExeBytesGroundedBytes`). The shaped level is
the same with the shaped verifiers. -/

namespace IxCC.Exe.Cert

open IxCC.X86.Exe.Cert

/-- **The grounded acceptance, by the route the trailer records.** The trailer's trap-allowing
flag is the accepted record's `trapAllowed`; a standard-input file was accepted by
`verifyExeBytesGroundedBytes`, any other file by `verifyExeBytesGroundedT` when the flag is set
and by `verifyExeBytesGrounded` when it is not. -/
theorem verifyExeBytesCertified_grounded_route {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified .grounded exeBytes extEnv? extEq? limits bigNatTrust noTrap =
      .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      trailerTrapAllowed exeBytes = .ok vc.trapAllowed ∧
      (noTrap = true → vc.trapAllowed = false) ∧
      (isBytesExePayload exeBytes = true →
        verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) ∧
      (isBytesExePayload exeBytes = false → vc.trapAllowed = true →
        verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg) ∧
      (vc.trapAllowed = false →
        verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg) := by
  unfold verifyExeBytesCertified at h
  cases hl : trailerCertLevel exeBytes with
  | error e => rw [hl] at h; cases h
  | ok lvl =>
    rw [hl] at h
    cases lvl with
    | replayOnly => simp [bind, Except.bind, CertLevel.rank] at h
    | shaped => simp [bind, Except.bind, CertLevel.rank] at h
    | grounded =>
      simp only [bind, Except.bind, CertLevel.rank, Nat.lt_irrefl, ↓reduceIte] at h
      cases ht : trailerTrapAllowed exeBytes with
      | error e => rw [ht] at h; cases h
      | ok trap =>
        rw [ht] at h
        dsimp only at h
        cases trap <;> cases noTrap <;> cases hb : isBytesExePayload exeBytes <;>
          simp only [hb, Bool.and_true, Bool.and_false,
            Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h <;>
          first
          | (cases h; done)
          | (split at h
             · cases h
             · rename_i vg hv
               cases h
               refine ⟨vg, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all)

/-- An acceptance by `verifyExeBytesCertified` at the grounded level is one of the three
grounded verifiers', with the same verified record (`verifyExeBytesCertified_grounded_route`
says which). -/
theorem verifyExeBytesCertified_grounded {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified .grounded exeBytes extEnv? extEq? limits bigNatTrust noTrap =
      .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      (verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) := by
  obtain ⟨vg, hvg, -, -, hB, hT, hS⟩ := verifyExeBytesCertified_grounded_route h
  refine ⟨vg, hvg, ?_⟩
  cases hb : isBytesExePayload exeBytes
  · cases htr : vc.trapAllowed
    · exact .inl (hS htr)
    · exact .inr (.inl (hT hb htr))
  · exact .inr (.inr (hB hb))

/-- **The shaped acceptance, by the route the trailer records**: as
`verifyExeBytesCertified_grounded_route`, for a file whose trailer records the shaped level,
with the shaped verifiers. -/
theorem verifyExeBytesCertified_shaped_route {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust noTrap =
      .ok vc)
    (hl : trailerCertLevel exeBytes = .ok .shaped) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧
      trailerTrapAllowed exeBytes = .ok vc.trapAllowed ∧
      (noTrap = true → vc.trapAllowed = false) ∧
      (isBytesExePayload exeBytes = true →
        verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits = .ok vs) ∧
      (isBytesExePayload exeBytes = false → vc.trapAllowed = true →
        verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs) ∧
      (vc.trapAllowed = false →
        verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) := by
  unfold verifyExeBytesCertified at h
  rw [hl] at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · cases ht : trailerTrapAllowed exeBytes with
    | error e => rw [ht] at h; cases h
    | ok trap =>
      rw [ht] at h
      dsimp only at h
      cases trap <;> cases noTrap <;> cases hb : isBytesExePayload exeBytes <;>
        simp only [hb, Bool.and_true, Bool.and_false,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h <;>
        first
        | (cases h; done)
        | (split at h
           · cases h
           · rename_i vs hv
             cases h
             refine ⟨vs, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all)

/-- An acceptance by `verifyExeBytesCertified` of a file whose trailer records the shaped level
is one of the three shaped verifiers': `verifyExeBytesShaped` (scalar shape),
`verifyExeBytesShapedT` (trap-allowing array shape) or `verifyExeBytesShapedBytes` (standard
input), with the same verified record (`verifyExeBytesCertified_shaped_route` says which). -/
theorem verifyExeBytesCertified_shaped {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust noTrap =
      .ok vc)
    (hl : trailerCertLevel exeBytes = .ok .shaped) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧
      (verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs ∨
       verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs ∨
       verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits = .ok vs) := by
  obtain ⟨vs, hvs, -, -, hB, hT, hS⟩ := verifyExeBytesCertified_shaped_route h hl
  refine ⟨vs, hvs, ?_⟩
  cases hb : isBytesExePayload exeBytes
  · cases htr : vc.trapAllowed
    · exact .inl (hS htr)
    · exact .inr (.inl (hT hb htr))
  · exact .inr (.inr (hB hb))

end IxCC.Exe.Cert
