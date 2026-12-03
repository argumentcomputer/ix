import IxCC.Exe.Cert.Proof
import IxCC.Shape.Src.Hook
import IxCC.Shape.Src.Produce

/-! # HOOK (a) Shape Enforcement for `.ix.cert` Executables (`IxCC.Exe.CertShaped`)

Strengthens `IxCC.Exe.Cert.verifyExeBytes` with production HOOK (a) shape verification
(`checkArtifactShape`, `verifyExeBytesShaped`) without modifying `verifyExeBytes` or
introducing an import cycle with `IxCC.Shape.Progress`:

- `checkArtifactShape`: verifies the untrusted shape producer's certificate on the
  replayed `Recheck.Artifact` at the executable's parameter count via `SrcShape.certOk`
  and `SrcShape.rootOk` (zero-RC / immortal) or `SrcShape.natRootOk` (plain-RC).
- `verifyExeBytesShaped`: single-pass `.ix.cert` Mode `0x01` / `0x02` verifier used by
  `ixcc verify-exe --certified` (alias `--strict-shape`), failing closed on unproved
  `--bignat` (`BigNatTrust := {}`) and on any shape-check refusal.
- `verifyExeBytesShaped_refines`, `verifyExeBytesShaped_noBigNat`,
  `verifyExeBytesShaped_sound`: end-to-end soundness connecting `verifyExeBytesShaped`
  to `verifyExeBytes_sound` and `checkArtifactShape` on the exact replayed artifact. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-! ## Definitions -/

/-- **HOOK (a): production shape decision on a replayed `Recheck.Artifact`** at the
executable's parameter count (`arity` for `.plain`, `2` for `.machine`). Checks the
untrusted producer's shape certificate with `SrcShape.certOk` and `SrcShape.rootOk`
(zero-RC / immortal) or `SrcShape.natRootOk` (plain-RC), eliminating the
"source goes wrong" escape (`checkArtifactShape_immortal_notWrong`,
`checkArtifactShape_plainRc_checks`). -/
def checkArtifactShape (policy : CompilePolicy) (kind : ExeKind) (arity : Nat)
    (a : Recheck.Artifact) : Except Err SrcShape.Cert :=
  let n := match kind with | .plain => arity | .machine => 2
  let sc := SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))
  if 4000 < sc.insts.length then
    .error { stage := .cert, code := "shape.large",
             message := s!"the shape producer proposed {sc.insts.length} instances (at most 4000)" }
  else if SrcShape.certOk a.src sc then
    match policy with
    | .plainRc =>
      if SrcShape.natRootOk a.src sc 0 n then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat root of the plain-RC shape certificate at {n} parameters" }
    | .immortal | .zeroRc =>
      if SrcShape.rootOk a.front sc 0 n then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or enumeration root of the shape certificate at {n} parameters" }
  else
    .error { stage := .cert, code := "shape.cert",
             message := "the shape certificate does not check" }

/-- Summary of a certified executable that passed both full `.ix.cert` verification and
HOOK (a) (`checkArtifactShape`), eliminating the "source goes wrong" escape. -/
structure VerifiedExeShaped where
  verified : VerifiedExe
  shapeCert : SrcShape.Cert

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape enforcement**
(`ixcc verify-exe --certified` / `--strict-shape`). Runs the exact same Mode `0x01` /
`0x02` checks as `verifyExeBytes` (with empty `BigNatTrust := {}` so unproved `--bignat`
executables fail closed), then enforces `checkArtifactShape` on the replayed
`Recheck.Artifact` before accepting. -/
def verifyExeBytesShaped (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped := do
  let (coreSz, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let a ← verifyCertSinglePass cfg inp claim certText limits {}
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let sc ← checkArtifactShape claim.policy payload.exeKind claim.abiArity a
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeRecheck
        isBigNat := isBn
        bigNatLibDigest? := bnDig?
      }
      shapeCert := sc
    }
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (m02.certKind == .soundness)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 production certKind is not yet supported (fail closed)")
    let () ← requireBool m02.proofBytes.isEmpty
      (Exe.err "exe.cert.mode02"
        "mode 0x02 non-empty proofBytes rejected until cryptographic proof verification is wired in")
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert mode 0x02 bundle")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let roleTableAddr ← optionToExcept
      (Exe.err "exe.cert.env" "mode 0x02 claim must carry a roleTable address")
      claim.roleTable
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let a ← verifyCertSinglePass cfg inp claim certText limits {}
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let metrics := IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy)
    let () ← requireBool
      (IxCC.checkMode02Header m02 expectedCore claim.env roleTableAddr claim.target layout metrics)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 header (coreHash/claim/layout/metrics) does not match verified executable")
    let sc ← checkArtifactShape claim.policy payload.exeKind claim.abiArity a
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeSuccinct
        coreHash? := some m02.coreHash
        metrics? := some metrics
        mode02? := some m02
        isBigNat := isBn
        bigNatLibDigest? := bnDig?
      }
      shapeCert := sc
    }
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-! ## Proofs -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok a' => cases h; rfl

private theorem optionToExcept_ok {α : Type} {e : Err} {o : Option α} {a : α}
    (h : optionToExcept e o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some a' => cases h; rfl

private theorem requireBool_ok {c : Bool} {e : Err}
    (h : requireBool c e = .ok ()) : c = true := by
  cases c with
  | false => cases h
  | true => rfl

private theorem except_bind_eq {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α}
    (hx : x = .ok a) : (x >>= f) = f a := by
  rw [hx]; rfl

/-- What `checkArtifactShape` checked for `.immortal` / `.zeroRc`: `SrcShape.certOk` and
`SrcShape.rootOk` at the executable's parameter count. -/
theorem checkArtifactShape_immortal_checks {policy : CompilePolicy} {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (hpol : policy = .immortal ∨ policy = .zeroRc)
    (h : checkArtifactShape policy kind arity a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    SrcShape.rootOk a.front sc 0 (match kind with | .plain => arity | .machine => 2) = true := by
  cases kind with
  | plain =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        rcases hpol with rfl | rfl <;>
        · dsimp only at h
          cases hr : SrcShape.rootOk a.front (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 arity with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨hc, hr⟩
  | machine =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        rcases hpol with rfl | rfl <;>
        · dsimp only at h
          cases hr : SrcShape.rootOk a.front (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 2 with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨hc, hr⟩

/-- What `checkArtifactShape` checked for `.plainRc`: `SrcShape.certOk` and
`SrcShape.natRootOk` at the executable's parameter count. -/
theorem checkArtifactShape_plainRc_checks {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (h : checkArtifactShape .plainRc kind arity a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    SrcShape.natRootOk a.src sc 0 (match kind with | .plain => arity | .machine => 2) = true := by
  cases kind with
  | plain =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases hr : SrcShape.natRootOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 arity with
        | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨hc, hr⟩
  | machine =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases hr : SrcShape.natRootOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 2 with
        | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨hc, hr⟩

/-- **No input of the executable's arity goes wrong** (immortal / zero-RC): acceptance by
`checkArtifactShape` empties `a.front.GoesWrong` at root 0. -/
theorem checkArtifactShape_immortal_notWrong {policy : CompilePolicy} {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (hpol : policy = .immortal ∨ policy = .zeroRc)
    (h : checkArtifactShape policy kind arity a = .ok sc)
    (ns : List Nat) (hns : ns.length = match kind with | .plain => arity | .machine => 2) :
    ¬ a.front.GoesWrong (0, ns) := by
  obtain ⟨hc, hr⟩ := checkArtifactShape_immortal_checks hpol h
  rw [← hns] at hr
  apply IxCC.Progress.not_goesWrong_iff.2
  unfold SrcShape.rootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.neverWrong_of_check (f := a.front) hc ns hn
  · exact SrcShape.neverWrong_of_enumRoot (f := a.front) hc ns hn

private theorem checkImmortalClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.Artifact} (h : checkImmortalClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkImmortalClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkOptImmortalClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.OptArtifact} (h : checkOptImmortalClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkOptImmortalClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkPlainRcClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.RcReplay.Artifact} (h : checkPlainRcClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkPlainRcClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkRcOptClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.RcOptArtifact} (h : checkRcOptClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkRcOptClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkBigNatClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : BigNatReplay.BigNatArtifact} (h : checkBigNatClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkBigNatClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem rcToRecheck_roots {rc : Recheck.RcReplay.Artifact}
    {c : Recheck.RcReplay.Cert} {a : Recheck.Artifact}
    (hto : rc.toRecheckArtifact c = .ok a) : a.roots = rc.roots := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.select rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      rfl

/-- Every artifact accepted by `verifyCertSinglePass` has root 0's parameter count
equal to `claim.abiArity`. -/
theorem verifyCertSinglePass_arity {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact}
    (h : verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok a) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold verifyCertSinglePass at h
  cases hpol : claim.policy with
  | immortal =>
    simp only [hpol] at h
    split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨bnArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkBigNatClaimFields_arity (requireBool_ok hcl)
    · split at h
      · obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨optArt, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, hcl, h⟩ := except_bind_ok h
        cases h
        exact checkOptImmortalClaimFields_arity (requireBool_ok hcl)
      · obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨a', -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, hcl, h⟩ := except_bind_ok h
        cases h
        exact checkImmortalClaimFields_arity (requireBool_ok hcl)
  | zeroRc =>
    simp only [hpol] at h
    split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨optArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkOptImmortalClaimFields_arity (requireBool_ok hcl)
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨a', -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkImmortalClaimFields_arity (requireBool_ok hcl)
  | plainRc =>
    simp only [hpol] at h
    split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨rcOptArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkRcOptClaimFields_arity (requireBool_ok hcl)
    · obtain ⟨cert, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨rcArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨a', hto, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      rw [rcToRecheck_roots hto]
      exact checkPlainRcClaimFields_arity (requireBool_ok hcl)

/-- **`verifyExeBytesShaped` refines `verifyExeBytes`**: it only refuses more (adding
HOOK (a) shape enforcement and failing closed on `--bignat`). -/
theorem verifyExeBytesShaped_refines {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) :
    verifyExeBytes exeBytes extEnv? extEq? limits {} = .ok vs.verified := by
  unfold verifyExeBytesShaped at h
  unfold verifyExeBytes
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  rw [except_bind_eq hextM]
  dsimp only at h ⊢
  obtain ⟨mode, hmodeM, h⟩ := except_bind_ok h
  rw [except_bind_eq hmodeM]
  cases hm1 : (mode == modeRecheck) with
  | true =>
    simp only [hm1, ↓reduceIte] at h ⊢
    obtain ⟨payload, h1, h⟩ := except_bind_ok h
    obtain ⟨claim, h2, h⟩ := except_bind_ok h
    obtain ⟨envBytes, h3, h⟩ := except_bind_ok h
    obtain ⟨eqRaw, h4, h⟩ := except_bind_ok h
    obtain ⟨certText, h5, h⟩ := except_bind_ok h
    obtain ⟨equations, h6, h⟩ := except_bind_ok h
    obtain ⟨inp, h7, h⟩ := except_bind_ok h
    obtain ⟨_, h8, h⟩ := except_bind_ok h
    obtain ⟨a, h9, h⟩ := except_bind_ok h
    obtain ⟨expectedCore, h10, h⟩ := except_bind_ok h
    obtain ⟨_, h11, h⟩ := except_bind_ok h
    obtain ⟨sc, -, h⟩ := except_bind_ok h
    cases h
    simp only [bind, Except.bind, pure, Except.pure,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  | false =>
    simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hm2 : (mode == modeSuccinct) with
    | true =>
      simp only [hm2, ↓reduceIte] at h ⊢
      obtain ⟨m02, h1, h⟩ := except_bind_ok h
      obtain ⟨_, h2, h⟩ := except_bind_ok h
      obtain ⟨_, h3, h⟩ := except_bind_ok h
      obtain ⟨payload, h4, h⟩ := except_bind_ok h
      obtain ⟨claim, h5, h⟩ := except_bind_ok h
      obtain ⟨roleTableAddr, h6, h⟩ := except_bind_ok h
      obtain ⟨envBytes, h7, h⟩ := except_bind_ok h
      obtain ⟨eqRaw, h8, h⟩ := except_bind_ok h
      obtain ⟨certText, h9, h⟩ := except_bind_ok h
      obtain ⟨equations, h10, h⟩ := except_bind_ok h
      obtain ⟨inp, h11, h⟩ := except_bind_ok h
      obtain ⟨_, h12, h⟩ := except_bind_ok h
      obtain ⟨a, h13, h⟩ := except_bind_ok h
      obtain ⟨expectedCore, h14, h⟩ := except_bind_ok h
      obtain ⟨_, h15, h⟩ := except_bind_ok h
      obtain ⟨_, h16, h⟩ := except_bind_ok h
      obtain ⟨sc, -, h⟩ := except_bind_ok h
      cases h
      simp only [bind, Except.bind, pure, Except.pure,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
      rfl
    | false =>
      simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- `verifyExeBytesShaped` fails closed on every `--bignat` executable. -/
theorem verifyExeBytesShaped_noBigNat {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok vs) :
    vs.verified.isBigNat = false :=
  verifyExeBytes_default_noBigNat (verifyExeBytesShaped_refines h)

/-- **End-to-end soundness of `verifyExeBytesShaped`**: gives every guarantee of
`verifyExeBytes_sound` PLUS `vs.verified.isBigNat = false`, exact root-0 arity
equality, and `checkArtifactShape` acceptance on the exact replayed artifact `a`. -/
theorem verifyExeBytesShaped_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok vs) :
    vs.verified.isBigNat = false ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      ((v.certMode = modeRecheck ∧ Payload.decode payloadBytes = .ok payload) ∨
       (v.certMode = modeSuccinct ∧ ∃ m02,
          decodeMode02Payload payloadBytes = .ok m02 ∧
          m02.certKind = .soundness ∧
          m02.proofBytes.isEmpty = true ∧
          Payload.decode m02.bundleBytes = .ok payload ∧
          v.mode02? = some m02 ∧
          v.coreHash? = some m02.coreHash ∧
          v.metrics? = some m02.metrics ∧
          v.claim.roleTable = some m02.roleTableAddr ∧
          IxCC.checkMode02Header m02 expectedCore v.claim.env m02.roleTableAddr v.claim.target v.layout
            (IxCC.computeQualityMetrics a expectedCore (policyTierOf v.claim.policy)) = true)) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText {} = true ∧
      verifyProgramAny cfg inp.program v.claim certText {} = true ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy v.exeKind v.claim.abiArity a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  have hnoBn := verifyExeBytesShaped_noBigNat h
  refine ⟨hnoBn, ?_⟩
  unfold verifyExeBytesShaped at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨mode, hmodeM, h⟩ := except_bind_ok h
  split at h
  · -- Mode 0x01 (`modeRecheck`)
    obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
    have hdec := except_mapError_ok hdecM
    obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
    have hclm := optionToExcept_ok hclmE
    obtain ⟨envBytes, -, h⟩ := except_bind_ok h
    obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
    obtain ⟨certText, -, h⟩ := except_bind_ok h
    obtain ⟨equations, -, h⟩ := except_bind_ok h
    obtain ⟨inp, hing, h⟩ := except_bind_ok h
    obtain ⟨_, hIdU, h⟩ := except_bind_ok h
    have hIdCheck := requireBool_ok hIdU
    simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
    obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
    obtain ⟨a, hsingle, h⟩ := except_bind_ok h
    obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
    obtain ⟨_, htrU, h⟩ := except_bind_ok h
    have htr := requireBool_ok htrU
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    obtain ⟨hcoreEq, hchk⟩ := htr
    obtain ⟨sc, hshape, h⟩ := except_bind_ok h
    cases h
    have har := verifyCertSinglePass_arity hsingle
    obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, -, hRcRun, hPlain, hMachine⟩ :=
      verifyExePayload_body_sound hsingle hcore
    rw [hcoreEq] at hext
    exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
      hext, .inl ⟨rfl, hdec⟩, hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
      hrel, hass, hvp, hchk, hshape, har, hImmRun hnoBn, hRcRun, hPlain, hMachine⟩
  · split at h
    · -- Mode 0x02 (`modeSuccinct`)
      obtain ⟨m02, hm02M, h⟩ := except_bind_ok h
      have hm02 := except_mapError_ok hm02M
      obtain ⟨_, hkindU, h⟩ := except_bind_ok h
      have hkindEq : m02.certKind = .soundness := by
        have hk := requireBool_ok hkindU
        cases hm : m02.certKind with
        | soundness => rfl
        | production => rw [hm] at hk; cases hk
      obtain ⟨_, hproofU, h⟩ := except_bind_ok h
      have hproofEmpty : m02.proofBytes.isEmpty = true := requireBool_ok hproofU
      obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
      have hdec := except_mapError_ok hdecM
      obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
      have hclm := optionToExcept_ok hclmE
      obtain ⟨roleTableAddr, hroleE, h⟩ := except_bind_ok h
      have hroleSome := optionToExcept_ok hroleE
      obtain ⟨envBytes, -, h⟩ := except_bind_ok h
      obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
      obtain ⟨certText, -, h⟩ := except_bind_ok h
      obtain ⟨equations, -, h⟩ := except_bind_ok h
      obtain ⟨inp, hing, h⟩ := except_bind_ok h
      obtain ⟨_, hIdU, h⟩ := except_bind_ok h
      have hIdCheck := requireBool_ok hIdU
      simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
      obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
      obtain ⟨a, hsingle, h⟩ := except_bind_ok h
      obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
      obtain ⟨_, htrU, h⟩ := except_bind_ok h
      have htr := requireBool_ok htrU
      simp only [Bool.and_eq_true, beq_iff_eq] at htr
      obtain ⟨hcoreEq, hchk⟩ := htr
      obtain ⟨_, hm02HdrU, h⟩ := except_bind_ok h
      have hm02Hdr := requireBool_ok hm02HdrU
      have hm02Parts := IxCC.checkMode02Header_ok hm02Hdr
      obtain ⟨sc, hshape, h⟩ := except_bind_ok h
      cases h
      have har := verifyCertSinglePass_arity hsingle
      obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, -, hRcRun, hPlain, hMachine⟩ :=
        verifyExePayload_body_sound hsingle hcore
      rw [hcoreEq] at hext
      have hmetEq : m02.metrics =
          IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy) := hm02Parts.2.2.2.2.2
      have hroleEq : roleTableAddr = m02.roleTableAddr := hm02Parts.2.2.1.symm
      rw [hroleEq] at hroleSome hm02Hdr
      exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
        hext,
        .inr ⟨rfl, m02, hm02, hkindEq, hproofEmpty, hdec, rfl, rfl, congrArg some hmetEq.symm, hroleSome, hm02Hdr⟩,
        hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
        hrel, hass, hvp, hchk, hshape, har, hImmRun hnoBn, hRcRun, hPlain, hMachine⟩
    · cases h

end IxCC.Exe.Cert
