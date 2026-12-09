import IxCC.Exe.CertShaped

/-! # The executable checker (`IxCC.Check.run`)

`Check.run p exeBytes` decides whether the `.ix.cert` executable `exeBytes` is certified at the
parameters `p`: certification level, trap-allowing route, executable kind and ISA tier. The
parameters are inputs, never discovered: the trailer records them, `run` refuses a trailer whose
record differs from `p`, and then runs the level's verifier once. A caller with a required minimum
(`verifyExeBytesCertified`) reads the recorded parameters with `trailerParams`, compares them with
its requirement, and calls `run` at the recorded ones, so a file is never checked below the level
it records.

Parameters with no shipped-file theorem are refused by name (`exe.cert.unproved`): the v3 ISA
tier, and the shaped level of a standard-input executable. -/

set_option autoImplicit false

namespace IxCC.Check

open IxCC.Recheck
open IxCC.Exe.Cert
open IxCC.X86.Exe.Cert

/-- The parameters a certified executable is checked at, as its trailer records them. -/
structure Params where
  level : CertLevel
  trapAllowed : Bool
  exeKind : ExeKind
  isa : Xv.Select.IsaTarget
  deriving DecidableEq, Repr

/-- The parameters an executable's trailer records. -/
def trailerParams (exeBytes : ByteArray) : Except Err Params := do
  let level ← trailerCertLevel exeBytes
  let payload ← trailerPayload exeBytes
  pure { level, trapAllowed := payload.trapAllowed, exeKind := payload.exeKind,
         isa := if payload.isaV3 then .v3 else .base }

/-- **The executable checker**: accepts `exeBytes` at exactly the parameters `p`, by the level
verifier `p` names (`verifyExeBytesGrounded`, `…GroundedT`, `…GroundedBytes`,
`verifyExeBytesShaped`, `…ShapedT`, or `verifyExeBytesAny` at the replay-only level). -/
def run (p : Params) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err VerifiedExeCertified := do
  let q ← trailerParams exeBytes
  let () ← requireBool (decide (q = p))
    (Exe.err "exe.cert.params"
      "the trailer records other certification parameters (level, trap-allowing route, \
        executable kind or ISA tier) than the ones checked")
  let () ← requireBool (p.isa == .base)
    (Exe.err "exe.cert.unproved"
      "the trailer records the x86-64-v3 ISA tier, which has no shipped-file theorem")
  let isBytes := p.exeKind == .bytes
  let () ← requireBool (!isBytes || p.trapAllowed)
    (Exe.err "exe.cert.trap"
      "a standard-input executable's trailer must record the trap-allowing route")
  match p.level with
  | .grounded =>
    if isBytes then
      let vg ← verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits
      pure { verified := vg.verified, enforcedLevel := .grounded,
             shapeCert? := some vg.shapeCert, abi? := some vg.abi, trapAllowed := true }
    else if p.trapAllowed then
      let vg ← verifyExeBytesGroundedT exeBytes extEnv? extEq? limits
      pure { verified := vg.verified, enforcedLevel := .grounded,
             shapeCert? := some vg.shapeCert, abi? := some vg.abi, trapAllowed := true }
    else
      let vg ← verifyExeBytesGrounded exeBytes extEnv? extEq? limits
      pure { verified := vg.verified, enforcedLevel := .grounded,
             shapeCert? := some vg.shapeCert, abi? := some vg.abi }
  | .shaped =>
    if isBytes then
      throw (Exe.err "exe.cert.unproved"
        "a standard-input executable at the shaped level has no shipped-file theorem \
          (compile it at the grounded level)")
    else if p.trapAllowed then
      let vs ← verifyExeBytesShapedT exeBytes extEnv? extEq? limits
      pure { verified := vs.verified, enforcedLevel := .shaped,
             shapeCert? := some vs.shapeCert, abi? := none, trapAllowed := true }
    else
      let vs ← verifyExeBytesShaped exeBytes extEnv? extEq? limits
      pure { verified := vs.verified, enforcedLevel := .shaped,
             shapeCert? := some vs.shapeCert, abi? := none }
  | .replayOnly =>
    let v ← verifyExeBytesAny exeBytes extEnv? extEq? limits bigNatTrust
    pure { verified := v, enforcedLevel := .replayOnly,
           shapeCert? := none, abi? := none, trapAllowed := p.trapAllowed }

end IxCC.Check

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-- **`ixcc verify-exe`'s verifier**: refuses an executable whose trailer records a level below
`minLevel`, or the trap-allowing route when `noTrap` is set, and otherwise checks it with
`Check.run` at the parameters its trailer records (never below them). -/
def verifyExeBytesCertified (minLevel : CertLevel) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) (noTrap : Bool := false) :
    Except Err VerifiedExeCertified := do
  let p ← Check.trailerParams exeBytes
  if p.level.rank < minLevel.rank then
    throw (Exe.err "exe.cert.level"
      s!"executable carries certification level {p.level.render}, below required {minLevel.render} \
        (pass --shape-only or --uncertified to accept a weaker level)")
  if noTrap && p.trapAllowed then
    throw (Exe.err "exe.cert.trap"
      "executable is certified on the trap-allowing route (its source may trap, and it reports \
        the trap), but a trap-free executable is required (drop --no-trap to accept it)")
  Check.run p exeBytes extEnv? extEq? limits bigNatTrust

theorem exeKind_beq_eq_decide (a b : ExeKind) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- A trailer's payload decides `isBytesExePayload`. -/
theorem isBytesExePayload_of_trailerPayload {exeBytes : ByteArray} {payload : Payload}
    (h : trailerPayload exeBytes = .ok payload) :
    isBytesExePayload exeBytes = (payload.exeKind == .bytes) := by
  unfold trailerPayload at h
  unfold isBytesExePayload
  cases hx : extractTrailer exeBytes with
  | error e => simp [hx, bind, Except.bind, Except.mapError] at h
  | ok cp =>
    obtain ⟨_, payloadBytes⟩ := cp
    simp only [hx, bind, Except.bind, Except.mapError] at h ⊢
    cases hm : payloadModeOf payloadBytes with
    | error e => simp [hm] at h
    | ok m =>
      simp only [hm] at h ⊢
      split at h
      · cases hd : Payload.decode payloadBytes with
        | error e => simp [hd] at h
        | ok pl =>
          simp only [hd, Except.ok.injEq] at h
          subst h
          simp_all
      · split at h
        · cases h2 : decodeMode02Payload payloadBytes with
          | error e => simp [h2] at h
          | ok m02 =>
            cases hd : Payload.decode m02.bundleBytes with
            | error e => simp [h2, hd] at h
            | ok pl =>
              simp only [h2, hd, Except.ok.injEq] at h
              subst h
              simp_all
        · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The recorded parameters are the trailer's level, trap-allowing flag and kind. -/
theorem trailerParams_spec {exeBytes : ByteArray} {p : Check.Params}
    (h : Check.trailerParams exeBytes = .ok p) :
    trailerCertLevel exeBytes = .ok p.level ∧ trailerTrapAllowed exeBytes = .ok p.trapAllowed ∧
      isBytesExePayload exeBytes = (p.exeKind == .bytes) := by
  unfold Check.trailerParams at h
  cases hl : trailerCertLevel exeBytes with
  | error e => simp [hl, bind, Except.bind] at h
  | ok l =>
    cases hp : trailerPayload exeBytes with
    | error e => simp [hl, hp, bind, Except.bind] at h
    | ok pl =>
      simp only [hl, hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, by simp [trailerTrapAllowed, hp, Except.map],
        isBytesExePayload_of_trailerPayload hp⟩

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem requireBool_ok {c : Bool} {e : Err} {u : Unit} (h : requireBool c e = .ok u) :
    c = true := by
  unfold requireBool at h
  cases c
  · cases h
  · rfl

/-- `Check.run` accepts only at the parameters the trailer records, at the base ISA tier, and
on the trap-allowing route for a standard-input executable. -/
theorem _root_.IxCC.Check.run_params {p : Check.Params} {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : Check.run p exeBytes extEnv? extEq? limits bigNatTrust = .ok vc) :
    Check.trailerParams exeBytes = .ok p ∧ p.isa = .base ∧
      (p.exeKind = .bytes → p.trapAllowed = true) := by
  unfold Check.run at h
  obtain ⟨q, hq, h⟩ := except_bind_ok h
  obtain ⟨_, hu, h⟩ := except_bind_ok h
  obtain ⟨_, hu2, h⟩ := except_bind_ok h
  obtain ⟨_, hu3, -⟩ := except_bind_ok h
  have hqp := of_decide_eq_true (requireBool_ok hu)
  subst hqp
  have hisa := requireBool_ok hu2
  have hbt := requireBool_ok hu3
  refine ⟨hq, ?_, ?_⟩
  · cases hi : q.isa
    · rfl
    · rw [hi] at hisa
      exact absurd hisa (by decide)
  · intro hk
    cases ht : q.trapAllowed
    · rw [hk, ht] at hbt
      exact absurd hbt (by decide)
    · rfl

/-- `Check.run`'s acceptance at the grounded level is the acceptance of the grounded verifier for
the recorded executable kind and route. -/
theorem _root_.IxCC.Check.run_grounded {trap : Bool} {kind : ExeKind} {isa : Xv.Select.IsaTarget}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : Check.run ⟨.grounded, trap, kind, isa⟩ exeBytes extEnv? extEq? limits bigNatTrust =
      .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧ vc.shapeCert? = some vg.shapeCert ∧
      vc.trapAllowed = trap ∧
      (kind = .bytes → verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) ∧
      (kind ≠ .bytes → trap = true →
        verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg) ∧
      (trap = false → verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg) := by
  have hbt := (Check.run_params h).2.2
  unfold Check.run at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases kind <;> cases trap <;> simp at hbt <;> simp at h <;>
    obtain ⟨vg, hv, h⟩ := except_bind_ok h <;> cases h <;>
    exact ⟨vg, rfl, rfl, rfl, by simp [hv], by simp [hv], by simp [hv]⟩

/-- `Check.run`'s acceptance at the shaped level is the acceptance of the shaped verifier for the
recorded route; a standard-input executable is refused at this level. -/
theorem _root_.IxCC.Check.run_shaped {trap : Bool} {kind : ExeKind} {isa : Xv.Select.IsaTarget}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : Check.run ⟨.shaped, trap, kind, isa⟩ exeBytes extEnv? extEq? limits bigNatTrust =
      .ok vc) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧ vc.shapeCert? = some vs.shapeCert ∧
      vc.trapAllowed = trap ∧ kind ≠ .bytes ∧
      (trap = true → verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs) ∧
      (trap = false → verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) := by
  unfold Check.run at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases kind <;> cases trap <;> simp at h <;>
    first
    | (cases h; done)
    | (obtain ⟨vs, hv, h⟩ := except_bind_ok h
       cases h
       exact ⟨vs, rfl, rfl, rfl, by simp, by simp [hv], by simp [hv]⟩)

/-- `Check.run`'s acceptance at the replay-only level is `verifyExeBytesAny`'s, with the
recorded trap-allowing flag. -/
theorem _root_.IxCC.Check.run_replayOnly {trap : Bool} {kind : ExeKind}
    {isa : Xv.Select.IsaTarget} {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : Check.run ⟨.replayOnly, trap, kind, isa⟩ exeBytes extEnv? extEq? limits bigNatTrust =
      .ok vc) :
    vc.trapAllowed = trap ∧
      verifyExeBytesAny exeBytes extEnv? extEq? limits bigNatTrust = .ok vc.verified := by
  unfold Check.run at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  simp only at h
  obtain ⟨v, hv, h⟩ := except_bind_ok h
  cases h
  exact ⟨rfl, hv⟩

/-- `Check.run` reports the level and trap-allowing route it checked at. -/
theorem _root_.IxCC.Check.run_enforced {p : Check.Params} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : Check.run p exeBytes extEnv? extEq? limits bigNatTrust = .ok vc) :
    vc.enforcedLevel = p.level ∧ vc.trapAllowed = p.trapAllowed := by
  obtain ⟨level, trap, kind, isa⟩ := p
  cases level with
  | replayOnly =>
    obtain ⟨ht, -⟩ := Check.run_replayOnly h
    refine ⟨?_, ht⟩
    unfold Check.run at h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    simp only at h
    obtain ⟨v, -, h⟩ := except_bind_ok h
    cases h
    rfl
  | shaped =>
    obtain ⟨_, -, -, ht, -⟩ := Check.run_shaped h
    refine ⟨?_, ht⟩
    unfold Check.run at h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    cases kind <;> cases trap <;> simp at h <;>
      first
      | (cases h; done)
      | (obtain ⟨_, -, h⟩ := except_bind_ok h
         cases h
         rfl)
  | grounded =>
    obtain ⟨_, -, -, ht, -⟩ := Check.run_grounded h
    refine ⟨?_, ht⟩
    unfold Check.run at h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    cases kind <;> cases trap <;> simp at h <;>
      first
      | (cases h; done)
      | (obtain ⟨_, -, h⟩ := except_bind_ok h
         cases h
         rfl)

/-- What `verifyExeBytesCertified` accepts is `Check.run`'s acceptance at the parameters the
trailer records, which are at least `minLevel` and not trap-allowing under `noTrap`. -/
theorem verifyExeBytesCertified_run {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust noTrap =
      .ok vc) :
    ∃ p : Check.Params, Check.trailerParams exeBytes = .ok p ∧
      minLevel.rank ≤ p.level.rank ∧ (noTrap = true → p.trapAllowed = false) ∧
      Check.run p exeBytes extEnv? extEq? limits bigNatTrust = .ok vc := by
  unfold verifyExeBytesCertified at h
  cases hp : Check.trailerParams exeBytes with
  | error e => simp [hp, bind, Except.bind] at h
  | ok p =>
    simp only [hp, bind, Except.bind] at h
    by_cases hl : p.level.rank < minLevel.rank
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at h
    · by_cases ht : noTrap = true ∧ p.trapAllowed = true
      · obtain ⟨h1, h2⟩ := ht
        simp [hl, h1, h2, throw, throwThe, MonadExceptOf.throw] at h
      · refine ⟨p, rfl, Nat.le_of_not_lt hl, ?_, ?_⟩
        · intro hn
          cases htr : p.trapAllowed
          · rfl
          · exact absurd ⟨hn, htr⟩ ht
        · have hnt : (noTrap && p.trapAllowed) = false := by
            cases noTrap <;> cases htr : p.trapAllowed <;> simp_all
          simpa [hl, hnt] using h

/-- `verifyExeBytesCertified` reports the level and route the trailer records, never below
`minLevel`. -/
theorem verifyExeBytesCertified_enforced {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust noTrap =
      .ok vc) :
    trailerCertLevel exeBytes = .ok vc.enforcedLevel ∧
      trailerTrapAllowed exeBytes = .ok vc.trapAllowed ∧
      minLevel.rank ≤ vc.enforcedLevel.rank ∧ (noTrap = true → vc.trapAllowed = false) := by
  obtain ⟨p, hp, hmin, hnt, hrun⟩ := verifyExeBytesCertified_run h
  obtain ⟨hl, ht, -⟩ := trailerParams_spec hp
  obtain ⟨he, htr⟩ := Check.run_enforced hrun
  rw [he, htr]
  exact ⟨hl, ht, hmin, hnt⟩

end IxCC.Exe.Cert
