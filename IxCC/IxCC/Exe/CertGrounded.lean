import IxCC.Check

/-! # `verifyExeBytesCertified` at the grounded and shaped levels

What `verify-exe` and `compile --embed-cert` accept at the grounded level is what exactly one of
the three grounded verifiers accepts, the one the trailer's recorded route names:
`verifyExeBytesGrounded` (scalar shape) when the trailer records no trap-allowing route,
`verifyExeBytesGroundedAT` (trap-allowing array shape, trap-free array grounding) when it
records one, and `verifyExeBytesGroundedBytes` for a standard-input executable. Each of them has
its shipped-file theorem (`IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGrounded`,
`…A_of_verifyExeBytesGroundedT` through `verifyExeBytesGroundedAT_T`,
`…_of_verifyExeBytesGroundedBytes`), and none of them accepts a source that can trap. The shaped
level is the same with the shaped verifiers. -/

namespace IxCC.Exe.Cert

open IxCC.X86.Exe.Cert

/-- **The grounded acceptance, by the route the trailer records.** The trailer's trap-allowing
flag is the accepted record's `trapAllowed`; a standard-input file was accepted by
`verifyExeBytesGroundedBytes`, any other file by `verifyExeBytesGroundedAT` when the flag is set
and by `verifyExeBytesGrounded` when it is not. -/
theorem verifyExeBytesCertified_grounded_route {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified .grounded exeBytes extEnv? extEq? limits = .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      trailerTrapAllowed exeBytes = .ok vc.trapAllowed ∧
      (isBytesExePayload exeBytes = true →
        verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) ∧
      (isBytesExePayload exeBytes = false → vc.trapAllowed = true →
        verifyExeBytesGroundedAT IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm exeBytes
          extEnv? extEq? limits = .ok vg) ∧
      (vc.trapAllowed = false →
        verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg) := by
  obtain ⟨p, hp, hmin, hrun⟩ := verifyExeBytesCertified_run h
  obtain ⟨-, ht, hb⟩ := trailerParams_spec hp
  obtain ⟨level, trap, kind, isa⟩ := p
  cases level with
  | replayOnly => simp [CertLevel.rank] at hmin
  | shaped => simp [CertLevel.rank] at hmin
  | grounded =>
    obtain ⟨vg, hvg, -, htr, hB, hT, hS⟩ := Check.run_grounded hrun
    subst htr
    refine ⟨vg, hvg, ht, ?_, ?_, ?_⟩ <;> cases kind <;> simp_all [exeKind_beq_eq_decide]

/-- An acceptance by `verifyExeBytesCertified` at the grounded level is one of the three
grounded verifiers', with the same verified record (`verifyExeBytesCertified_grounded_route`
says which). -/
theorem verifyExeBytesCertified_grounded {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified .grounded exeBytes extEnv? extEq? limits = .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      (verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedAT IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm exeBytes
         extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) := by
  obtain ⟨vg, hvg, -, hB, hT, hS⟩ := verifyExeBytesCertified_grounded_route h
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
    {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits = .ok vc)
    (hl : trailerCertLevel exeBytes = .ok .shaped) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧
      trailerTrapAllowed exeBytes = .ok vc.trapAllowed ∧
      (isBytesExePayload exeBytes = true →
        verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits = .ok vs) ∧
      (isBytesExePayload exeBytes = false → vc.trapAllowed = true →
        verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs) ∧
      (vc.trapAllowed = false →
        verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) := by
  obtain ⟨p, hp, -, hrun⟩ := verifyExeBytesCertified_run h
  obtain ⟨hl', ht, hb⟩ := trailerParams_spec hp
  obtain ⟨level, trap, kind, isa⟩ := p
  have hlev : level = .shaped := Except.ok.inj (hl'.symm.trans hl)
  subst hlev
  obtain ⟨vs, hvs, -, htr, hk, hT, hS⟩ := Check.run_shaped hrun
  subst htr
  refine ⟨vs, hvs, ht, ?_, ?_, ?_⟩ <;> cases kind <;> simp_all [exeKind_beq_eq_decide]

/-- An acceptance by `verifyExeBytesCertified` at any minimum level that reports the grounded
level (`enforcedLevel`, which `verify-exe` prints) is one of the three grounded verifiers', with
the same verified record. -/
theorem verifyExeBytesCertified_enforced_grounded {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits = .ok vc)
    (he : vc.enforcedLevel = .grounded) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      (verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedAT IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm exeBytes
         extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) := by
  obtain ⟨p, -, -, hrun⟩ := verifyExeBytesCertified_run h
  have hlev : p.level = .grounded := (Check.run_enforced hrun).1.symm.trans he
  obtain ⟨level, trap, kind, isa⟩ := p
  dsimp only at hlev
  subst hlev
  obtain ⟨vg, hvg, -, -, hB, hT, hS⟩ := Check.run_grounded hrun
  refine ⟨vg, hvg, ?_⟩
  by_cases hk : kind = .bytes
  · exact .inr (.inr (hB hk))
  · cases trap
    · exact .inl (hS rfl)
    · exact .inr (.inl (hT hk rfl))

/-- A grounded acceptance by `verifyExeBytesCertified` whose trailer records no trap-allowing
route is the scalar grounded verifier's (`verifyExeBytesGrounded`), with the same verified
record. -/
theorem verifyExeBytesCertified_grounded_scalar {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits = .ok vc)
    (he : vc.enforcedLevel = .grounded) (ht : vc.trapAllowed = false) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg := by
  obtain ⟨p, -, -, hrun⟩ := verifyExeBytesCertified_run h
  obtain ⟨hel, htr⟩ := Check.run_enforced hrun
  obtain ⟨level, trap, kind, isa⟩ := p
  dsimp only at hel htr
  subst hel
  rw [he] at hrun
  obtain ⟨vg, hvg, -, -, -, -, hS⟩ := Check.run_grounded hrun
  exact ⟨vg, hvg, hS (htr.symm.trans ht)⟩

/-- An acceptance by `verifyExeBytesCertified` of a file whose trailer records the shaped level
is one of the three shaped verifiers': `verifyExeBytesShaped` (scalar shape),
`verifyExeBytesShapedT` (trap-allowing array shape) or `verifyExeBytesShapedBytes` (standard
input), with the same verified record (`verifyExeBytesCertified_shaped_route` says which). -/
theorem verifyExeBytesCertified_shaped {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits = .ok vc)
    (hl : trailerCertLevel exeBytes = .ok .shaped) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧
      (verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs ∨
       verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs ∨
       verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits = .ok vs) := by
  obtain ⟨vs, hvs, -, hB, hT, hS⟩ := verifyExeBytesCertified_shaped_route h hl
  refine ⟨vs, hvs, ?_⟩
  cases hb : isBytesExePayload exeBytes
  · cases htr : vc.trapAllowed
    · exact .inl (hS htr)
    · exact .inr (.inl (hT hb htr))
  · exact .inr (.inr (hB hb))

end IxCC.Exe.Cert
