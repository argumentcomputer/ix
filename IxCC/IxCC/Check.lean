import IxCC.Exe.CertShaped

/-! # The executable checker (`IxCC.Check.run`)

`Check.run p exeBytes` decides whether the `.ix.cert` executable `exeBytes` is certified at the
parameters `p`: certification level, trap-allowing route, executable kind and ISA tier. The
parameters are inputs, never discovered: the trailer records them, `run` refuses a trailer whose
record differs from `p`, and then runs the stages once (S0 envelope, S1–S6 by executable kind,
S7–S8 by level). A caller with a required minimum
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

/-- The shape decision (stage S7) of a non-standard-input executable on route `trap`. -/
def shapeFor (trap : Bool) :
    CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert :=
  match trap with
  | true => checkArtifactShapeT
  | false => checkArtifactShape

/-- The grounding decision (stage S8) of a non-standard-input executable on route `trap`. -/
def groundedFor (trap : Bool) (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (target : Ixon.Address) (kind : ExeKind) (rc : RouteCert)
    (a : Recheck.Artifact) (sc : SrcShape.Cert) : Except Err IxCC.Correct.Abi :=
  match trap with
  | true =>
    checkArtifactGroundedRc IxCC.Correct.groundShapeCheckA
      (fun inp c rc => IxCC.Correct.groundShapeCheckRcFrontA inp c rc.front)
      IxCC.Correct.groundShapeCheckRcFrontA cfg inp policy target kind rc a sc
  | false =>
    checkArtifactGroundedRc IxCC.Correct.groundShapeCheck IxCC.Correct.groundShapeCheckRc
      IxCC.Correct.groundShapeCheckRcFront cfg inp policy target kind rc a sc

/-- Stages S7–S8 after `core`, by the level `p` records: nothing more at the replay-only level,
the shape decision at the shaped level, the shape and grounding decisions at the grounded
level. -/
def stage (p : Params) (ev : Envelope) (rc : RouteCert) (o : CoreOut) :
    Except Err VerifiedExeCertified :=
  match p.level with
  | .replayOnly =>
    pure { verified := o.verified, enforcedLevel := .replayOnly,
           shapeCert? := none, abi? := none, trapAllowed := p.trapAllowed }
  | .shaped => do
    let sc ← shapeFor p.trapAllowed ev.claim.policy ev.payload.exeKind ev.claim.abiArity
      ev.payload.shapeBytes o.replay.toRecheckArtifact
    pure { verified := o.verified, enforcedLevel := .shaped,
           shapeCert? := some sc, abi? := none, trapAllowed := p.trapAllowed }
  | .grounded => do
    let sc ← shapeFor p.trapAllowed ev.claim.policy ev.payload.exeKind ev.claim.abiArity
      ev.payload.shapeBytes o.replay.toRecheckArtifact
    let cfg := Recheck.Config.forInput { names := ev.payload.rootNames } o.inp
    let abi ← groundedFor p.trapAllowed cfg o.inp ev.claim.policy ev.claim.target
      ev.payload.exeKind rc o.replay.toRecheckArtifact sc
    pure { verified := o.verified, enforcedLevel := .grounded,
           shapeCert? := some sc, abi? := some abi, trapAllowed := p.trapAllowed }

/-- Stages S7–S8 after `coreBytes`, by the level `p` records. `run` refuses the shaped level
for a standard-input executable before this stage (no shipped-file theorem). -/
def stageBytes (p : Params) (ev : Envelope) (rc : RouteCert) (o : CoreBytesOut) :
    Except Err VerifiedExeCertified :=
  match p.level with
  | .replayOnly =>
    pure { verified := o.verified, enforcedLevel := .replayOnly,
           shapeCert? := none, abi? := none, trapAllowed := p.trapAllowed }
  | .shaped =>
    throw (Exe.err "exe.cert.unproved"
      "a standard-input executable at the shaped level has no shipped-file theorem")
  | .grounded => do
    let sc ← checkArtifactShapeBytes ev.payload.shapeBytes o.art
    let abi ← checkArtifactGroundedBytesRc o.inp ev.claim.policy ev.claim.target rc o.art sc
    pure { verified := o.verified, enforcedLevel := .grounded,
           shapeCert? := some sc, abi? := some abi, trapAllowed := p.trapAllowed }

/-- **The executable checker**: accepts `exeBytes` at exactly the parameters `p`, in one pass:
the trailer records `p`; S0 `envelope`; the payload's inputs (`textInputs`); S1–S6 by
executable kind (`coreBytes` for a standard-input executable, `core` otherwise); S7–S8 by level
(`stageBytes`, `stage`). -/
def run (p : Params) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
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
  let () ← requireBool (!isBytes || p.level != .shaped)
    (Exe.err "exe.cert.unproved"
      "a standard-input executable at the shaped level has no shipped-file theorem \
        (compile it at the grounded level)")
  let ev ← envelope exeBytes
  let (envBytes, equations, rc) ← textInputs ev extEnv? extEq?
  if isBytes then
    let o ← coreBytes exeBytes ev envBytes equations rc limits
    stageBytes p ev rc o
  else
    let o ← core exeBytes ev envBytes equations rc limits
    stage p ev rc o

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
    (noTrap : Bool := false) :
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
  Check.run p exeBytes extEnv? extEq? limits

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

/-- **`Check.run`'s stages**: an accepted run had the trailer record `p` (base ISA tier; a
standard-input executable on the trap-allowing route and not at the shaped level), decoded the
envelope and inputs, and passed `coreBytes` then `stageBytes` for a standard-input executable,
`core` then `stage` otherwise. -/
theorem _root_.IxCC.Check.run_ok {p : Check.Params} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : Check.run p exeBytes extEnv? extEq? limits = .ok vc) :
    Check.trailerParams exeBytes = .ok p ∧ p.isa = .base ∧
      (p.exeKind = .bytes → p.trapAllowed = true) ∧ (p.exeKind = .bytes → p.level ≠ .shaped) ∧
      ∃ (ev : Check.Envelope) (envBytes : ByteArray) (equations : Lean.Json) (rc : RouteCert),
        Check.envelope exeBytes = .ok ev ∧
        Check.textInputs ev extEnv? extEq? = .ok (envBytes, equations, rc) ∧
        (p.exeKind = .bytes → ∃ o, Check.coreBytes exeBytes ev envBytes equations rc limits = .ok o ∧
          Check.stageBytes p ev rc o = .ok vc) ∧
        (p.exeKind ≠ .bytes → ∃ o, Check.core exeBytes ev envBytes equations rc limits = .ok o ∧
          Check.stage p ev rc o = .ok vc) := by
  unfold Check.run at h
  obtain ⟨q, hq, h⟩ := except_bind_ok h
  obtain ⟨_, hu, h⟩ := except_bind_ok h
  obtain ⟨_, hu2, h⟩ := except_bind_ok h
  obtain ⟨_, hu3, h⟩ := except_bind_ok h
  obtain ⟨_, hu4, h⟩ := except_bind_ok h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, equations, rc⟩, hti, h⟩ := except_bind_ok h
  have hqp := of_decide_eq_true (requireBool_ok hu)
  subst hqp
  have hisa := requireBool_ok hu2
  have hbt := requireBool_ok hu3
  have hbs := requireBool_ok hu4
  refine ⟨hq, ?_, ?_, ?_, ev, envBytes, equations, rc, hev, hti, ?_, ?_⟩
  · cases hi : q.isa
    · rfl
    · rw [hi] at hisa
      exact absurd hisa (by decide)
  · intro hk
    cases ht : q.trapAllowed
    · rw [hk, ht] at hbt
      exact absurd hbt (by decide)
    · rfl
  · intro hk hl
    rw [hk, hl] at hbs
    exact absurd hbs (by decide)
  · intro hk
    simp only [hk] at h
    exact except_bind_ok h
  · intro hk
    have hf : (q.exeKind == .bytes) = false := by
      cases hq' : q.exeKind
      · rfl
      · rfl
      · exact absurd hq' hk
    simp only [hf] at h
    exact except_bind_ok h

/-- `Check.run` accepts only at the parameters the trailer records, at the base ISA tier, and
on the trap-allowing route for a standard-input executable. -/
theorem _root_.IxCC.Check.run_params {p : Check.Params} {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vc : VerifiedExeCertified}
    (h : Check.run p exeBytes extEnv? extEq? limits = .ok vc) :
    Check.trailerParams exeBytes = .ok p ∧ p.isa = .base ∧
      (p.exeKind = .bytes → p.trapAllowed = true) := by
  obtain ⟨hq, hisa, hbt, -⟩ := Check.run_ok h
  exact ⟨hq, hisa, hbt⟩

/-- `Check.run`'s acceptance at the grounded level is the acceptance of the grounded verifier for
the recorded executable kind and route. -/
theorem _root_.IxCC.Check.run_grounded {trap : Bool} {kind : ExeKind} {isa : Xv.Select.IsaTarget}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vc : VerifiedExeCertified}
    (h : Check.run ⟨.grounded, trap, kind, isa⟩ exeBytes extEnv? extEq? limits =
      .ok vc) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧ vc.shapeCert? = some vg.shapeCert ∧
      vc.trapAllowed = trap ∧
      (kind = .bytes → verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) ∧
      (kind ≠ .bytes → trap = true →
        verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg) ∧
      (trap = false → verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg) := by
  obtain ⟨-, -, hbt, -, ev, envBytes, equations, rc, hev, hti, hB, hN⟩ := Check.run_ok h
  by_cases hk : kind = .bytes
  · subst hk
    have ht : trap = true := hbt rfl
    subst ht
    obtain ⟨o, ho, hs⟩ := hB rfl
    unfold Check.stageBytes at hs
    obtain ⟨sc, hsc, hs⟩ := except_bind_ok hs
    obtain ⟨abi, habi, hs⟩ := except_bind_ok hs
    cases hs
    refine ⟨{ verified := o.verified, shapeCert := sc, abi }, rfl, rfl, rfl, fun _ => ?_,
      fun hk => absurd rfl hk, fun hf => by cases hf⟩
    unfold verifyExeBytesGroundedBytes
    simp only [bind, Except.bind, pure, Except.pure, hev, hti, ho, hsc, habi]
  · obtain ⟨o, ho, hs⟩ := hN hk
    unfold Check.stage at hs
    obtain ⟨sc, hsc, hs⟩ := except_bind_ok hs
    obtain ⟨abi, habi, hs⟩ := except_bind_ok hs
    cases hs
    cases trap
    · simp only [Check.shapeFor, Check.groundedFor] at hsc habi
      refine ⟨{ verified := o.verified, shapeCert := sc, abi }, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro hk'
        exact absurd hk' hk
      · intro _ hf
        cases hf
      · intro _
        unfold verifyExeBytesGrounded verifyExeBytesGroundedWith
        simp only [bind, Except.bind, pure, Except.pure, hev, hti, ho, hsc, habi]
    · simp only [Check.shapeFor, Check.groundedFor] at hsc habi
      refine ⟨{ verified := o.verified, shapeCert := sc, abi }, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro hk'
        exact absurd hk' hk
      · intro _ _
        unfold verifyExeBytesGroundedT verifyExeBytesGroundedWith
        simp only [bind, Except.bind, pure, Except.pure, hev, hti, ho, hsc, habi]
      · intro hf
        cases hf

/-- `Check.run`'s acceptance at the shaped level is the acceptance of the shaped verifier for the
recorded route; a standard-input executable is refused at this level. -/
theorem _root_.IxCC.Check.run_shaped {trap : Bool} {kind : ExeKind} {isa : Xv.Select.IsaTarget}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vc : VerifiedExeCertified}
    (h : Check.run ⟨.shaped, trap, kind, isa⟩ exeBytes extEnv? extEq? limits =
      .ok vc) :
    ∃ vs : VerifiedExeShaped, vs.verified = vc.verified ∧ vc.shapeCert? = some vs.shapeCert ∧
      vc.trapAllowed = trap ∧ kind ≠ .bytes ∧
      (trap = true → verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs) ∧
      (trap = false → verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) := by
  obtain ⟨-, -, -, hbs, ev, envBytes, equations, rc, hev, hti, -, hN⟩ := Check.run_ok h
  have hk : kind ≠ .bytes := fun hk => hbs hk rfl
  obtain ⟨o, ho, hs⟩ := hN hk
  unfold Check.stage at hs
  obtain ⟨sc, hsc, hs⟩ := except_bind_ok hs
  cases hs
  cases trap
  · simp only [Check.shapeFor] at hsc
    refine ⟨{ verified := o.verified, shapeCert := sc }, rfl, rfl, rfl, hk, ?_, ?_⟩
    · intro hf
      cases hf
    · intro _
      unfold verifyExeBytesShaped verifyExeBytesShapedWith
      simp only [bind, Except.bind, pure, Except.pure, hev, hti, ho, hsc]
  · simp only [Check.shapeFor] at hsc
    refine ⟨{ verified := o.verified, shapeCert := sc }, rfl, rfl, rfl, hk, ?_, ?_⟩
    · intro _
      unfold verifyExeBytesShapedT verifyExeBytesShapedWith
      simp only [bind, Except.bind, pure, Except.pure, hev, hti, ho, hsc]
    · intro hf
      cases hf

/-- `Check.run`'s acceptance at the replay-only level is `verifyExeBytesAny`'s, with the
recorded trap-allowing flag. -/
theorem _root_.IxCC.Check.run_replayOnly {trap : Bool} {kind : ExeKind}
    {isa : Xv.Select.IsaTarget} {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vc : VerifiedExeCertified}
    (h : Check.run ⟨.replayOnly, trap, kind, isa⟩ exeBytes extEnv? extEq? limits =
      .ok vc) :
    vc.trapAllowed = trap ∧
      verifyExeBytesAny exeBytes extEnv? extEq? limits = .ok vc.verified := by
  obtain ⟨hq, -, -, -, ev, envBytes, equations, rc, hev, hti, hB, hN⟩ := Check.run_ok h
  have hkind := (trailerParams_spec hq).2.2
  unfold verifyExeBytesAny
  rw [hkind]
  by_cases hk : kind = .bytes
  · subst hk
    obtain ⟨o, ho, hs⟩ := hB rfl
    unfold Check.stageBytes at hs
    cases hs
    refine ⟨rfl, ?_⟩
    split
    · unfold verifyExeBytesStdin
      simp only [bind, Except.bind, pure, Except.pure, hev, hti, ho]
    · rename_i hne
      exact absurd rfl hne
  · obtain ⟨o, ho, hs⟩ := hN hk
    unfold Check.stage at hs
    cases hs
    refine ⟨rfl, ?_⟩
    have hf : (kind == .bytes) = false := by
      cases kind
      · rfl
      · rfl
      · exact absurd rfl hk
    unfold verifyExeBytes verifyExeBytesCore verifyExeBytesTyped
    simp only [hf, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, hev, hti, ho,
      Bool.false_eq_true, reduceIte]

/-- `Check.run` reports the level and trap-allowing route it checked at. -/
theorem _root_.IxCC.Check.run_enforced {p : Check.Params} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : VerifiedExeCertified}
    (h : Check.run p exeBytes extEnv? extEq? limits = .ok vc) :
    vc.enforcedLevel = p.level ∧ vc.trapAllowed = p.trapAllowed := by
  obtain ⟨-, -, -, -, ev, envBytes, equations, rc, -, -, hB, hN⟩ := Check.run_ok h
  obtain ⟨level, trap, kind, isa⟩ := p
  by_cases hk : kind = .bytes
  · obtain ⟨o, -, hs⟩ := hB hk
    unfold Check.stageBytes at hs
    cases level
    · cases hs
      exact ⟨rfl, rfl⟩
    · cases hs
    · obtain ⟨_, -, hs⟩ := except_bind_ok hs
      obtain ⟨_, -, hs⟩ := except_bind_ok hs
      cases hs
      exact ⟨rfl, rfl⟩
  · obtain ⟨o, -, hs⟩ := hN hk
    unfold Check.stage at hs
    cases level
    · cases hs
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, hs⟩ := except_bind_ok hs
      cases hs
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, hs⟩ := except_bind_ok hs
      obtain ⟨_, -, hs⟩ := except_bind_ok hs
      cases hs
      exact ⟨rfl, rfl⟩

/-- What `verifyExeBytesCertified` accepts is `Check.run`'s acceptance at the parameters the
trailer records, which are at least `minLevel` and not trap-allowing under `noTrap`. -/
theorem verifyExeBytesCertified_run {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits noTrap =
      .ok vc) :
    ∃ p : Check.Params, Check.trailerParams exeBytes = .ok p ∧
      minLevel.rank ≤ p.level.rank ∧ (noTrap = true → p.trapAllowed = false) ∧
      Check.run p exeBytes extEnv? extEq? limits = .ok vc := by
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
    {noTrap : Bool} {vc : VerifiedExeCertified}
    (h : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits noTrap =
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
