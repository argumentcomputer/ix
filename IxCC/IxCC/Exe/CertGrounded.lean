import IxCC.Exe.CertShaped

/-! # `verifyExeBytesCertified` at the grounded level

What `verify-exe --grounded` and `compile --embed-cert` at the grounded level accept is exactly
what one of the three grounded verifiers accepts: `verifyExeBytesGrounded` (scalar shape),
`verifyExeBytesGroundedT` (trap-allowing array shape) or `verifyExeBytesGroundedBytes`
(standard input). Each of them has its shipped-file theorem
(`IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGrounded`,
`…A_of_verifyExeBytesGroundedT`, `…_of_verifyExeBytesGroundedBytes`). -/

namespace IxCC.Exe.Cert

open IxCC.X86.Exe.Cert

theorem verifyExeBytesCertified_grounded {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified .grounded exeBytes extEnv? extEq? limits bigNatTrust = .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      (verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) := by
  unfold verifyExeBytesCertified at h
  cases hl : trailerCertLevel exeBytes with
  | error e => rw [hl] at h; cases h
  | ok lvl =>
    rw [hl] at h
    cases lvl with
    | replayOnly => simp [bind, Except.bind, CertLevel.rank] at h
    | shaped => simp [bind, Except.bind, CertLevel.rank] at h
    | grounded =>
      simp only [bind, Except.bind, CertLevel.rank, Nat.lt_irrefl, ↓reduceIte, pure,
        Except.pure] at h
      split at h
      · cases hb : verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits with
        | error e => rw [hb] at h; cases h
        | ok vg =>
          rw [hb] at h
          cases h
          exact ⟨vg, rfl, .inr (.inr rfl)⟩
      · cases hg : verifyExeBytesGrounded exeBytes extEnv? extEq? limits with
        | ok vg =>
          rw [hg] at h
          cases h
          exact ⟨vg, rfl, .inl rfl⟩
        | error e =>
          rw [hg] at h
          dsimp only at h
          split at h
          · cases hT : verifyExeBytesGroundedT exeBytes extEnv? extEq? limits with
            | error eT => rw [hT] at h; cases h
            | ok vg =>
              rw [hT] at h
              cases h
              exact ⟨vg, rfl, .inr (.inl rfl)⟩
          · cases h

/-- An acceptance by `verifyExeBytesCertified` at any minimum level that reports the grounded
level (`enforcedLevel`, which `verify-exe` prints) is one of the three grounded verifiers', with
the same verified record. -/
theorem verifyExeBytesCertified_enforced_grounded {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust = .ok vc)
    (he : vc.enforcedLevel = .grounded) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      (verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg ∨
       verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) := by
  unfold verifyExeBytesCertified at h
  cases hl : trailerCertLevel exeBytes with
  | error e => rw [hl] at h; cases h
  | ok lvl =>
    rw [hl] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases lvl with
      | replayOnly =>
        dsimp only at h
        cases hv : verifyExeBytesAny exeBytes extEnv? extEq? limits bigNatTrust with
        | error e => rw [hv] at h; cases h
        | ok v => rw [hv] at h; cases h; simp at he
      | shaped =>
        dsimp only at h
        split at h
        · cases hb : verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits with
          | error e => rw [hb] at h; cases h
          | ok vs => rw [hb] at h; cases h; simp at he
        · cases hs : verifyExeBytesShaped exeBytes extEnv? extEq? limits with
          | ok vs => rw [hs] at h; cases h; simp at he
          | error e =>
            rw [hs] at h
            dsimp only at h
            split at h
            · cases hT : verifyExeBytesShapedT exeBytes extEnv? extEq? limits with
              | error eT => rw [hT] at h; cases h
              | ok vs => rw [hT] at h; cases h; simp at he
            · cases h
      | grounded =>
        dsimp only at h
        split at h
        · cases hb : verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits with
          | error e => rw [hb] at h; cases h
          | ok vg =>
            rw [hb] at h
            cases h
            exact ⟨vg, rfl, .inr (.inr rfl)⟩
        · cases hg : verifyExeBytesGrounded exeBytes extEnv? extEq? limits with
          | ok vg =>
            rw [hg] at h
            cases h
            exact ⟨vg, rfl, .inl rfl⟩
          | error e =>
            rw [hg] at h
            dsimp only at h
            split at h
            · cases hT : verifyExeBytesGroundedT exeBytes extEnv? extEq? limits with
              | error eT => rw [hT] at h; cases h
              | ok vg =>
                rw [hT] at h
                cases h
                exact ⟨vg, rfl, .inr (.inl rfl)⟩
            · cases h

/-- An acceptance by `verifyExeBytesCertified` of a file whose trailer records the shaped level
is one of the three shaped verifiers': `verifyExeBytesShaped` (scalar shape),
`verifyExeBytesShapedT` (trap-allowing array shape) or `verifyExeBytesShapedBytes` (standard
input), with the same verified record. -/
theorem verifyExeBytesCertified_shaped {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust = .ok vc)
    (hl : trailerCertLevel exeBytes = .ok .shaped) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧
      (verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs ∨
       verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs ∨
       verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits = .ok vs) := by
  unfold verifyExeBytesCertified at h
  rw [hl] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases hb : verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits with
      | error e => rw [hb] at h; cases h
      | ok vs =>
        rw [hb] at h
        cases h
        exact ⟨vs, rfl, .inr (.inr rfl)⟩
    · cases hs : verifyExeBytesShaped exeBytes extEnv? extEq? limits with
      | ok vs =>
        rw [hs] at h
        cases h
        exact ⟨vs, rfl, .inl rfl⟩
      | error e =>
        rw [hs] at h
        dsimp only at h
        split at h
        · cases hT : verifyExeBytesShapedT exeBytes extEnv? extEq? limits with
          | error eT => rw [hT] at h; cases h
          | ok vs =>
            rw [hT] at h
            cases h
            exact ⟨vs, rfl, .inr (.inl rfl)⟩
        · cases h

end IxCC.Exe.Cert
