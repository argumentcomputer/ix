import IxCC.Exe.Cert
import IxCC.CompileClaim.Proof
import IxCC.Recheck.OptReplay
import IxCC.Recheck.BigNatReplay

/-! # End-to-End Soundness of `IxCC.Exe.Cert.verifyExeBytes`

Connects `.ix.cert` v1 byte verification (`verifyExeBytes`) end-to-end to:
1. Full `Recheck.ingressHints`, `KF-4` pure logical seed-closure kernel acceptance
   (`Ix.Kernel.Admission.checkBytes` under committed `preludeFor` and committed
   `defaultBinding`, `tableRestrictsDefault`, and `N5` `checkClosureModes`),
   canonical relevance (`Stage A`), `Definition.asserts` (`EM-0`), and the replay of the
   typed certificate with its claim fields (`replayRouteCert`, `RouteReplayValid`, over the
   plain, RC and certified `--opt` routes).
2. Deterministic re-assembly of `expectedCore` via `Exe.build` (plain `--exe`)
   or `Exe.buildMachine` (`--exe --machine`), carrying `X86.Exe.Certified` /
   `X86.Exe.Machine.Certified` (`Shell.check` + `X86.Exe.checkFor`).
3. Hardened `.ix.cert` v1 ELF64 trailer invariants (`X86.Exe.Cert.checkTrailer`):
   exact core byte equality under `zeroShdr`, strict `0xCC` (`int3`) RX
   page-tail sled in `[coreSz .. alignUp coreSz 4096)`, page-aligned non-alloc
   `.ix.cert` payload, and flush 3-entry section header table at EOF. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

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

/-- **Fail-closed default**: with empty `BigNatTrust` (`expectedDigest? = none`,
`trustedLib? = none`), `resolveBigNatLib` rejects EVERY BigNat certificate. -/
theorem resolveBigNatLib_empty_error (cert : BigNatReplay.BigNatReplayCert) :
    ∃ e, resolveBigNatLib {} cert = .error e :=
  ⟨_, rfl⟩

/-- **No self-authentication**: whenever `resolveBigNatLib trust cert = .ok lib`,
the verifier supplied a non-empty trust anchor (`trust.expectedDigest?` or
`trust.trustedLib?`), pinning `cert.bigNatLibDigest` to the verifier's anchor. -/
theorem resolveBigNatLib_pinned {trust : BigNatTrust} {cert : BigNatReplay.BigNatReplayCert}
    {lib : Rt.BigNat.CompiledBigNatLib}
    (h : resolveBigNatLib trust cert = .ok lib) :
    (∃ expectedDig, trust.expectedDigest? = some expectedDig ∧
      cert.bigNatLibDigest = expectedDig) ∨
    (∃ extLib, trust.trustedLib? = some extLib ∧ lib = extLib ∧
      cert.bigNatLibDigest = BigNatReplay.bigNatLibDigest extLib) := by
  unfold resolveBigNatLib at h
  cases htl : trust.trustedLib? with
  | none =>
    cases hed : trust.expectedDigest? with
    | none => simp [htl, hed] at h
    | some expectedDig =>
      simp only [htl, hed] at h
      split at h
      · cases h
      · rename_i hne
        have heq : cert.bigNatLibDigest = expectedDig := by
          cases hb : (cert.bigNatLibDigest == expectedDig) with
          | true => exact beq_iff_eq.mp hb
          | false => simp [bne, hb] at hne
        exact .inl ⟨expectedDig, rfl, heq⟩
  | some extLib =>
    cases hed : trust.expectedDigest? with
    | none =>
      simp only [htl, hed] at h
      split at h
      · cases h
      · rename_i hne
        have heq : cert.bigNatLibDigest = BigNatReplay.bigNatLibDigest extLib := by
          cases hb : (cert.bigNatLibDigest == BigNatReplay.bigNatLibDigest extLib) with
          | true => exact beq_iff_eq.mp hb
          | false => simp [bne, hb] at hne
        cases hcl : cert.lib with
        | none =>
          simp only [hcl, Except.ok.injEq] at h
          exact .inr ⟨extLib, rfl, h.symm, heq⟩
        | some embLib =>
          simp only [hcl] at h
          split at h
          · simp only [Except.ok.injEq] at h
            exact .inr ⟨extLib, rfl, h.symm, heq⟩
          · cases h
    | some expectedDig =>
      simp only [htl, hed] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i _ hne
          have heq : cert.bigNatLibDigest = expectedDig := by
            cases hb : (cert.bigNatLibDigest == expectedDig) with
            | true => exact beq_iff_eq.mp hb
            | false => simp [bne, hb] at hne
          exact .inl ⟨expectedDig, rfl, heq⟩


private theorem roots_head_params_of_checkImmortal {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.Artifact} (h : checkImmortalClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkImmortalClaimFields at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  cases hp : prog.roots.head? with
  | none => simp [hp] at h2
  | some p =>
    simp only [hp] at h2
    split at h2
    · cases hr : a.roots.head? with
      | none => simp [hr] at h2
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨r, rfl, h2.1.2⟩
    · cases h2

private theorem roots_head_params_of_checkOptImmortal {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.OptArtifact} (h : checkOptImmortalClaimFields prog claim a = true) :
    ∃ r, a.toRecheckArtifact.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkOptImmortalClaimFields at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  cases hp : prog.roots.head? with
  | none => simp [hp] at h2
  | some p =>
    simp only [hp] at h2
    split at h2
    · cases hr : a.roots.head? with
      | none => simp [hr] at h2
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨r, hr, h2.1.2⟩
    · cases h2

private theorem roots_head_params_of_checkPlainRc {prog : Src.Program} {claim : CompileClaim}
    {c : Recheck.RcReplay.Cert} {rcArt : Recheck.RcReplay.Artifact} {a : Recheck.Artifact}
    (h : checkPlainRcClaimFields prog claim rcArt = true)
    (hto : rcArt.toRecheckArtifact c = .ok a) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  have hroots : a.roots = rcArt.roots := by
    unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
    simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hto
    cases hsel : Xv.Select.select rcArt.front.lowered.program with
    | error e => simp [hsel] at hto
    | ok xv =>
      simp only [hsel] at hto
      cases happ : Xv.Alloc.applyProgram xv c.base.alloc with
      | error e => simp [happ] at hto
      | ok xl =>
        simp only [happ, Except.ok.injEq] at hto
        subst hto; rfl
  unfold checkPlainRcClaimFields at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  cases hp : prog.roots.head? with
  | none => simp [hp] at h2
  | some p =>
    simp only [hp] at h2
    split at h2
    · cases hr : rcArt.roots.head? with
      | none => simp [hr] at h2
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨r, by rw [hroots, hr], h2.1.2⟩
    · cases h2

private theorem roots_head_params_of_checkRcOpt {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.RcOptArtifact} (h : checkRcOptClaimFields prog claim a = true) :
    ∃ r, a.toRecheckArtifact.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkRcOptClaimFields at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  cases hp : prog.roots.head? with
  | none => simp [hp] at h2
  | some p =>
    simp only [hp] at h2
    split at h2
    · cases hr : a.roots.head? with
      | none => simp [hr] at h2
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨r, hr, h2.1.2⟩
    · cases h2

/-- What `replayRouteCert` checked of a typed replay certificate, per returned constructor: the
certificate's route, the certified replayer's run (under contracts and the zero-RC selection for
`zeroRc`), the `Definition.asserts` / ownership-contract check and the claim fields. -/
def RouteReplayValid (cfg : Recheck.Config) (inp : Recheck.Input) (claim : CompileClaim)
    (rc : Recheck.RouteCert) : VerifiedReplay → Prop
  | .zero cert a =>
      rc = .plain cert ∧
      (claim.policy = .immortal ∧ Recheck.run cfg inp.program cert = .ok a ∨
       claim.policy = .zeroRc ∧ Recheck.runWithContracts cfg inp.program cert = .ok a ∧
         (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc) = true) ∧
      (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk = true ∧
      checkImmortalClaimFields inp.program claim a = true
  | .opt cert optArt =>
      rc = .opt cert ∧
      (claim.policy = .immortal ∧ OptReplay.runOpt cfg inp.program cert = .ok optArt ∨
       claim.policy = .zeroRc ∧ OptReplay.runOptWithContracts cfg inp.program cert = .ok optArt ∧
         (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc) = true) ∧
      (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk = true ∧
      checkOptImmortalClaimFields inp.program claim optArt = true
  | .plainRc cert rcArt a =>
      rc = .rc cert ∧ claim.policy = .plainRc ∧
      Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
      (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk = true ∧
      rcArt.toRecheckArtifact cert = .ok a ∧
      checkPlainRcClaimFields inp.program claim rcArt = true
  | .rcOpt cert rcOptArt =>
      rc = .rcOpt cert ∧ claim.policy = .plainRc ∧
      OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
      (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk = true ∧
      checkRcOptClaimFields inp.program claim rcOptArt = true

/-- Soundness of `replayRouteCert` over a typed replay certificate: the seed closure of the
certificate's table was accepted, its relevance annotation is canonical, `RouteReplayValid`
holds for the returned replay, and root 0's arity is the claim's. -/
theorem replayRouteCert_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {rc : Recheck.RouteCert}
    {limits : Ix.Kernel.Admission.Limits} {rep : VerifiedReplay}
    (h : replayRouteCert cfg inp claim rc limits = .ok rep) :
    (∃ cl, CompileClaim.checkSeedClosure inp claim.target rc.table limits = .ok cl) ∧
    Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
    RouteReplayValid cfg inp claim rc rep ∧
    (∃ r, rep.toRecheckArtifact.roots.head? = some r ∧ r.params = claim.abiArity) := by
  unfold replayRouteCert at h
  cases hpol : claim.policy with
  | immortal =>
    rw [hpol] at h
    cases rc with
    | opt cert =>
      simp only [] at h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨optArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      exact ⟨⟨cl, except_mapError_ok hclM⟩, requireBool_ok hrelU,
        ⟨rfl, .inl ⟨hpol, hrun⟩, requireBool_ok hassU, requireBool_ok hfldU⟩,
        roots_head_params_of_checkOptImmortal (requireBool_ok hfldU)⟩
    | plain cert =>
      simp only [] at h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨a, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      exact ⟨⟨cl, except_mapError_ok hclM⟩, requireBool_ok hrelU,
        ⟨rfl, .inl ⟨hpol, hrun⟩, requireBool_ok hassU, requireBool_ok hfldU⟩,
        roots_head_params_of_checkImmortal (requireBool_ok hfldU)⟩
    | rc _ => cases h
    | rcOpt _ => cases h
  | zeroRc =>
    rw [hpol] at h
    cases rc with
    | opt cert =>
      simp only [] at h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨optArt, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      exact ⟨⟨cl, except_mapError_ok hclM⟩, requireBool_ok hrelU,
        ⟨rfl, .inr ⟨hpol, hrunW, requireBool_ok hselU⟩, requireBool_ok hassU,
          requireBool_ok hfldU⟩,
        roots_head_params_of_checkOptImmortal (requireBool_ok hfldU)⟩
    | plain cert =>
      simp only [] at h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨a, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      exact ⟨⟨cl, except_mapError_ok hclM⟩, requireBool_ok hrelU,
        ⟨rfl, .inr ⟨hpol, hrunW, requireBool_ok hselU⟩, requireBool_ok hassU,
          requireBool_ok hfldU⟩,
        roots_head_params_of_checkImmortal (requireBool_ok hfldU)⟩
    | rc _ => cases h
    | rcOpt _ => cases h
  | plainRc =>
    rw [hpol] at h
    cases rc with
    | rcOpt cert =>
      simp only [] at h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨rcOptArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      exact ⟨⟨cl, except_mapError_ok hclM⟩, requireBool_ok hrelU,
        ⟨rfl, hpol, hrun, requireBool_ok hassU, requireBool_ok hfldU⟩,
        roots_head_params_of_checkRcOpt (requireBool_ok hfldU)⟩
    | rc cert =>
      simp only [] at h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨rcArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨a, hto, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      exact ⟨⟨cl, except_mapError_ok hclM⟩, requireBool_ok hrelU,
        ⟨rfl, hpol, hrun, requireBool_ok hassU, hto, requireBool_ok hfldU⟩,
        roots_head_params_of_checkPlainRc (requireBool_ok hfldU) hto⟩
    | plain _ => cases h
    | opt _ => cases h

/-- What stage S0 (`Check.envelope`) established: the trailer split, the claim decoded from the
payload, and either a Mode `0x01` payload or a Mode `0x02` header of the `soundness` kind with
empty proof bytes, the payload as its inner bundle and the claim's role-table address. -/
theorem _root_.IxCC.Check.envelope_spec {exeBytes : ByteArray} {ev : Check.Envelope}
    (h : Check.envelope exeBytes = .ok ev) :
    extractTrailer exeBytes = .ok (ev.coreSize, ev.payloadBytes) ∧
    CompileClaim.ofClaimBytes ev.payload.claimBytes = some ev.claim ∧
    ((ev.mode02? = none ∧ Payload.decode ev.payloadBytes = .ok ev.payload) ∨
     (∃ m02 rt, ev.mode02? = some (m02, rt) ∧ decodeMode02Payload ev.payloadBytes = .ok m02 ∧
        m02.certKind = .soundness ∧ m02.proofBytes.isEmpty = true ∧
        Payload.decode m02.bundleBytes = .ok ev.payload ∧ ev.claim.roleTable = some rt)) := by
  unfold Check.envelope at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨mode, -, h⟩ := except_bind_ok h
  split at h
  · obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
    obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
    cases h
    exact ⟨hext, optionToExcept_ok hclmE, .inl ⟨rfl, except_mapError_ok hdecM⟩⟩
  · split at h
    · obtain ⟨m02, hm02M, h⟩ := except_bind_ok h
      obtain ⟨_, hkindU, h⟩ := except_bind_ok h
      have hkindEq : m02.certKind = .soundness := by
        have hk := requireBool_ok hkindU
        cases hm : m02.certKind with
        | soundness => rfl
        | production => rw [hm] at hk; cases hk
      obtain ⟨_, hproofU, h⟩ := except_bind_ok h
      obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
      obtain ⟨rt, hroleE, h⟩ := except_bind_ok h
      cases h
      exact ⟨hext, optionToExcept_ok hclmE, .inr ⟨m02, rt, rfl, except_mapError_ok hm02M, hkindEq,
        requireBool_ok hproofU, except_mapError_ok hdecM, optionToExcept_ok hroleE⟩⟩
    · cases h

/-- `trailerCertLevel` reads the level of the payload `Check.envelope` decoded. -/
theorem _root_.IxCC.Check.envelope_certLevel {exeBytes : ByteArray} {ev : Check.Envelope}
    (h : Check.envelope exeBytes = .ok ev) :
    trailerCertLevel exeBytes = .ok ev.payload.certLevel := by
  unfold Check.envelope at h
  unfold trailerCertLevel
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  obtain ⟨mode, hmodeM, h⟩ := except_bind_ok h
  rw [except_bind_eq hextM]; dsimp only; rw [except_bind_eq hmodeM]
  split at h
  · rename_i hm1
    simp only [hm1, ↓reduceIte]
    obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    cases h
    rw [except_bind_eq hdecM]; rfl
  · rename_i hm1
    simp only [hm1]
    split at h
    · rename_i hm2
      simp only [hm2, ↓reduceIte]
      obtain ⟨m02, hm02M, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
      obtain ⟨_, hlvU, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      cases h
      rw [except_bind_eq hm02M, except_bind_eq hdecM, except_bind_eq hlvU]; rfl
    · cases h


/-- The replay facts `RouteReplayValid` records, read per route: the certificate `rc` carries
replays (zero-RC through its contract-checking replay) to the artifact the replay projects to. -/
theorem routeReplayValid_parts {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {rc : Recheck.RouteCert} {rep : VerifiedReplay}
    (h : RouteReplayValid cfg inp claim rc rep) :
    (∀ cert, rc = .plain cert → Recheck.run cfg inp.program cert = .ok rep.toRecheckArtifact) ∧
    (∀ cert, rc = .opt cert → ∃ optArt, OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
      optArt.toRecheckArtifact = rep.toRecheckArtifact) ∧
    (∀ cert, rc = .rc cert → ∃ rcArt, Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
      rcArt.toRecheckArtifact cert = .ok rep.toRecheckArtifact) ∧
    (∀ cert, rc = .rcOpt cert → ∃ optArt, OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
      optArt.toRecheckArtifact = rep.toRecheckArtifact) := by
  cases rep with
  | zero c a =>
    obtain ⟨rfl, hrun, -⟩ := h
    refine ⟨fun cert hc => ?_, (fun _ hc => by cases hc), (fun _ hc => by cases hc),
      (fun _ hc => by cases hc)⟩
    cases hc
    rcases hrun with ⟨-, hrun⟩ | ⟨-, hrunW, -⟩
    · exact hrun
    · exact (Recheck.runWithContracts_parts hrunW).1
  | opt c optArt =>
    obtain ⟨rfl, hrun, -⟩ := h
    refine ⟨(fun _ hc => by cases hc), fun cert hc => ?_, (fun _ hc => by cases hc),
      (fun _ hc => by cases hc)⟩
    cases hc
    rcases hrun with ⟨-, hrun⟩ | ⟨-, hrunW, -⟩
    · exact ⟨optArt, hrun, rfl⟩
    · exact ⟨optArt, (OptReplay.runOptWithContracts_parts hrunW).1, rfl⟩
  | plainRc c rcArt a =>
    obtain ⟨rfl, -, hrun, -, hto, -⟩ := h
    refine ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), fun cert hc => ?_,
      (fun _ hc => by cases hc)⟩
    cases hc
    exact ⟨rcArt, hrun, hto⟩
  | rcOpt c optArt =>
    obtain ⟨rfl, -, hrun, -⟩ := h
    refine ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc),
      fun cert hc => ?_⟩
    cases hc
    exact ⟨optArt, hrun, rfl⟩

/-- `RouteReplayValid` read by the claim's policy: an immortal or zero-RC claim replayed a plain
or `--opt` certificate, a plain-RC claim an RC or RC `--opt` one, each to the artifact the replay
projects to. -/
theorem routeReplayValid_runs {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {rc : Recheck.RouteCert} {rep : VerifiedReplay}
    (h : RouteReplayValid cfg inp claim rc rep) :
    ((claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok rep.toRecheckArtifact) ∨
      (∃ cert optArt, rc = .opt cert ∧ OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
        optArt.toRecheckArtifact = rep.toRecheckArtifact)) ∧
    (claim.policy = .plainRc →
      (∃ cert rcArt, rc = .rc cert ∧ Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
        rcArt.toRecheckArtifact cert = .ok rep.toRecheckArtifact) ∨
      (∃ cert rcOptArt, rc = .rcOpt cert ∧ OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
        rcOptArt.toRecheckArtifact = rep.toRecheckArtifact)) := by
  obtain ⟨hPl, hOp, hRc, hRcO⟩ := routeReplayValid_parts h
  cases rep with
  | zero c a =>
    obtain ⟨rfl, hrun, -⟩ := h
    refine ⟨fun _ => .inl ⟨c, rfl, hPl c rfl⟩, fun hp => ?_⟩
    rcases hrun with ⟨hp', -⟩ | ⟨hp', -⟩ <;> rw [hp] at hp' <;> cases hp'
  | opt c optArt =>
    obtain ⟨rfl, hrun, -⟩ := h
    refine ⟨fun _ => ?_, fun hp => ?_⟩
    · obtain ⟨o, h1, h2⟩ := hOp c rfl
      exact .inr ⟨c, o, rfl, h1, h2⟩
    · rcases hrun with ⟨hp', -⟩ | ⟨hp', -⟩ <;> rw [hp] at hp' <;> cases hp'
  | plainRc c rcArt a =>
    obtain ⟨rfl, hp, -⟩ := h
    refine ⟨fun hp' => ?_, fun _ => ?_⟩
    · rcases hp' with h' | h' <;> rw [hp] at h' <;> cases h'
    · obtain ⟨r, h1, h2⟩ := hRc c rfl
      exact .inl ⟨c, r, rfl, h1, h2⟩
  | rcOpt c optArt =>
    obtain ⟨rfl, hp, -⟩ := h
    refine ⟨fun hp' => ?_, fun _ => ?_⟩
    · rcases hp' with h' | h' <;> rw [hp] at h' <;> cases h'
    · obtain ⟨o, h1, h2⟩ := hRcO c rfl
      exact .inr ⟨c, o, rfl, h1, h2⟩

private theorem target_of_checkImmortal {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.Artifact} (h : checkImmortalClaimFields prog claim a = true) :
    ∃ rootId, prog.roots.head? = some (claim.target, rootId) := by
  unfold checkImmortalClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hhead : prog.roots.head? with
  | none => simp [hhead] at h
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead] at h
    by_cases ht : (rootAddr == claim.target) = true
    · exact ⟨rootId, by rw [eq_of_beq ht]⟩
    · simp [ht] at h

private theorem target_of_checkOptImmortal {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.OptArtifact} (h : checkOptImmortalClaimFields prog claim a = true) :
    ∃ rootId, prog.roots.head? = some (claim.target, rootId) := by
  unfold checkOptImmortalClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hhead : prog.roots.head? with
  | none => simp [hhead] at h
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead] at h
    by_cases ht : (rootAddr == claim.target) = true
    · exact ⟨rootId, by rw [eq_of_beq ht]⟩
    · simp [ht] at h

private theorem target_of_checkPlainRc {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.RcReplay.Artifact} (h : checkPlainRcClaimFields prog claim a = true) :
    ∃ rootId, prog.roots.head? = some (claim.target, rootId) := by
  unfold checkPlainRcClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hhead : prog.roots.head? with
  | none => simp [hhead] at h
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead] at h
    by_cases ht : (rootAddr == claim.target) = true
    · exact ⟨rootId, by rw [eq_of_beq ht]⟩
    · simp [ht] at h

private theorem target_of_checkRcOpt {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.RcOptArtifact} (h : checkRcOptClaimFields prog claim a = true) :
    ∃ rootId, prog.roots.head? = some (claim.target, rootId) := by
  unfold checkRcOptClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hhead : prog.roots.head? with
  | none => simp [hhead] at h
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead] at h
    by_cases ht : (rootAddr == claim.target) = true
    · exact ⟨rootId, by rw [eq_of_beq ht]⟩
    · simp [ht] at h

/-- The claim's target is root 0 of the program a `RouteReplayValid` replay was checked against
(its claim-fields check). -/
theorem routeReplayValid_target {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {rc : Recheck.RouteCert} {rep : VerifiedReplay}
    (h : RouteReplayValid cfg inp claim rc rep) :
    ∃ rootId, inp.program.roots.head? = some (claim.target, rootId) := by
  cases rep with
  | zero _ _ => exact target_of_checkImmortal h.2.2.2
  | opt _ _ => exact target_of_checkOptImmortal h.2.2.2
  | plainRc _ _ _ => exact target_of_checkPlainRc h.2.2.2.2.2
  | rcOpt _ _ => exact target_of_checkRcOpt h.2.2.2.2

/-- What `replayRouteCert` and the core rebuild establish, per conjunct: the seed closure of the
certificate's table and the closure's kernel, table and mode facts, canonical relevance,
`RouteReplayValid`, the claim's target as root 0, the replay of the certificate by the policy's
route to the returned artifact, and the core the executable kind builds. -/
theorem replayRouteCert_body_sound
    {payload : Payload} {claim : CompileClaim} {inp : Recheck.Input}
    {rc : Recheck.RouteCert} {limits : Ix.Kernel.Admission.Limits}
    {rep : VerifiedReplay} {expectedCore : ByteArray}
    (hrep : replayRouteCert (Recheck.Config.forInput { names := payload.rootNames } inp)
      inp claim rc limits = .ok rep)
    (hcore : rebuildExpectedCore rep.toRecheckArtifact payload.exeKind
      { stack := payload.stack, region := payload.region } = .ok expectedCore) :
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
    let a := rep.toRecheckArtifact
    ∃ (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target tc limits),
      (rc.table = tc ∧ CompileClaim.checkSeedClosure inp claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      RouteReplayValid cfg inp claim rc rep ∧
      (∃ rootId, inp.program.roots.head? = some (claim.target, rootId)) ∧
      ((claim.policy = .immortal ∨ claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (payload.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a { stack := payload.stack, region := payload.region } = .ok ⟨i, ce⟩ ∧
          ce.bytes = expectedCore) ∧
      (payload.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := payload.stack, region := payload.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  obtain ⟨⟨cl, hcl⟩, hrel, hvalid, -⟩ := replayRouteCert_sound hrep
  obtain ⟨hImmRun, hRcRun⟩ := routeReplayValid_runs hvalid
  have hPlain : payload.exeKind = .plain →
      ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build rep.toRecheckArtifact { stack := payload.stack, region := payload.region } =
          .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore := by
    intro hk
    unfold rebuildExpectedCore at hcore
    rw [hk] at hcore
    obtain ⟨⟨i, ce⟩, hb, hpure⟩ := except_bind_ok hcore
    cases hpure
    exact ⟨i, ce, hb, rfl⟩
  have hMachine : payload.exeKind = .machine →
      let L : X86.Exe.Machine.Layout := { stack := payload.stack, region := payload.region }
      ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol
          rep.toRecheckArtifact.object),
        Exe.buildMachine rep.toRecheckArtifact L = .ok ⟨root, ce⟩ ∧
          ce.checked.bytes = expectedCore := by
    intro hk
    unfold rebuildExpectedCore at hcore
    rw [hk] at hcore
    obtain ⟨⟨root, ce⟩, hb, hpure⟩ := except_bind_ok hcore
    cases hpure
    exact ⟨root, ce, hb, rfl⟩
  exact ⟨rc.table, cl, ⟨rfl, hcl⟩, cl.accepted, cl.tableRestricted, cl.modesOk, hrel, hvalid,
    routeReplayValid_target hvalid, hImmRun, hRcRun, hPlain, hMachine⟩
/-- What the text readers of `Check.textInputs` produced: the certificate text is the payload's
UTF-8 bytes, and the typed certificate is what that text reads as under the payload's route. -/
theorem _root_.IxCC.Check.textInputs_spec {ev : Check.Envelope} {extEnv? extEq? : Option ByteArray}
    {envBytes : ByteArray} {hints : Src.Hints} {rc : RouteCert}
    (h : Check.textInputs ev extEnv? extEq? = .ok (envBytes, hints, rc)) :
    ∃ certText, String.fromUTF8? ev.payload.certBytes = some certText ∧
      RouteCert.decodeText ev.payload.route certText = .ok rc := by
  unfold Check.textInputs at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨certText, hutf, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨rc', hdec, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases h
  exact ⟨certText, optionToExcept_ok hutf, hdec⟩

/-- The `VerifiedExe` a Mode `0x01` envelope's checks return. -/
def _root_.IxCC.Check.Envelope.verified01 (ev : Check.Envelope) (a : Recheck.Artifact)
    (expectedCore : ByteArray) : VerifiedExe :=
  { claim := ev.claim
    exeKind := ev.payload.exeKind
    layout := { stack := ev.payload.stack, region := ev.payload.region }
    rootNames := ev.payload.rootNames
    coreSize := expectedCore.size
    payloadSize := ev.payloadBytes.size
    objectSize := a.object.size
    requiredIsa := requiredIsaOf a.backend.program
    certMode := modeRecheck
    certLevel := ev.payload.certLevel }

/-- **Soundness of stages S1–S6** (`Check.core`), over typed inputs: the certificate's route is
the trailer's, the closure was admitted and binds the claim's environment and role table, the
typed replay certificate was replayed (`replayRouteCert`, with its seed closure, canonical
relevance and `RouteReplayValid`), root 0 has the claim's arity, the core was rebuilt from the
replayed artifact and the whole image is that core followed by the payload; the summary is the
one of the envelope's mode, and a Mode `0x02` header binds the rebuilt core. -/
theorem _root_.IxCC.Check.core_sound {exeBytes : ByteArray} {ev : Check.Envelope}
    {envBytes : ByteArray} {hints : Src.Hints} {rc : RouteCert}
    {limits : Ix.Kernel.Admission.Limits} {o : Check.CoreOut}
    (h : Check.core exeBytes ev envBytes hints rc limits = .ok o) :
    let selCfg : Recheck.Config := { names := ev.payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg o.inp
    let a := o.replay.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := ev.payload.stack, region := ev.payload.region }
    rc.route = ev.payload.route ∧
    Recheck.ingressHints envBytes hints
      (CompileClaim.selectTargetRootsH selCfg hints ev.claim.target) limits = .ok o.inp ∧
    o.inp.env.root = ev.claim.env ∧
    o.inp.env.bindingAddress = ev.claim.roleTable ∧
    replayRouteCert cfg o.inp ev.claim rc limits = .ok o.replay ∧
    (∃ cl, CompileClaim.checkSeedClosure o.inp ev.claim.target rc.table limits = .ok cl) ∧
    Recheck.checkCanonicalRelevance cfg o.inp rc.table rc.relevance = true ∧
    RouteReplayValid cfg o.inp ev.claim rc o.replay ∧
    (∃ r, a.roots.head? = some r ∧ r.params = ev.claim.abiArity) ∧
    rebuildExpectedCore a ev.payload.exeKind layout = .ok o.expectedCore ∧
    ev.coreSize = o.expectedCore.size ∧
    checkTrailer o.expectedCore ev.payloadBytes exeBytes = true ∧
    (ev.mode02? = none → o.verified = ev.verified01 a o.expectedCore) ∧
    (∀ m02 rt, ev.mode02? = some (m02, rt) →
      let metrics := IxCC.computeQualityMetrics a o.expectedCore (policyTierOf ev.claim.policy)
      o.verified = { ev.verified01 a o.expectedCore with
        certMode := modeSuccinct, coreHash? := some m02.coreHash, metrics? := some metrics,
        mode02? := some m02 } ∧
      IxCC.checkMode02Header m02 o.expectedCore ev.claim.env rt ev.claim.target layout
        metrics = true) := by
  unfold Check.core at h
  obtain ⟨_, hrtU, h⟩ := except_bind_ok h
  have hrt : rc.route = ev.payload.route := of_decide_eq_true (requireBool_ok hrtU)
  obtain ⟨inp, hing, h⟩ := except_bind_ok h
  obtain ⟨_, hIdU, h⟩ := except_bind_ok h
  have hIdCheck := requireBool_ok hIdU
  simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
  obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
  obtain ⟨rep, hrep, h⟩ := except_bind_ok h
  obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
  obtain ⟨_, htrU, h⟩ := except_bind_ok h
  have htr := requireBool_ok htrU
  simp only [Bool.and_eq_true, beq_iff_eq] at htr
  obtain ⟨hcoreEq, hchk⟩ := htr
  obtain ⟨hseed, hrel, hvalid, hparams⟩ := replayRouteCert_sound hrep
  cases hm : ev.mode02? with
  | none =>
    rw [hm] at h
    cases h
    exact ⟨hrt, hing, henvRoot, hroleAddr, hrep, hseed, hrel, hvalid, hparams, hcore, hcoreEq,
      hchk, fun _ => rfl, fun _ _ hs => by cases hs⟩
  | some p =>
    obtain ⟨m02, rt⟩ := p
    rw [hm] at h
    obtain ⟨_, hhdrU, h⟩ := except_bind_ok h
    cases h
    refine ⟨hrt, hing, henvRoot, hroleAddr, hrep, hseed, hrel, hvalid, hparams, hcore, hcoreEq,
      hchk, ?_, ?_⟩
    · intro hn
      cases hn
    intro m02' rt' hs
    cases hs
    exact ⟨rfl, requireBool_ok hhdrU⟩

/-- Exact decomposition of `verifyExeBytesTyped`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned typed replay `rep` — including
`RouteReplayValid` (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact`) and exact root-0 `abiArity` match.
Stated at any kernel `limits`. -/
theorem verifyExeBytesTyped_sound_at {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe} {rep : VerifiedReplay}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? limits =
      .ok (v, rep)) :
    let a := rep.toRecheckArtifact
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc limits)
      (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      RouteReplayValid cfg inp v.claim rc rep ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      rc.route = payload.route ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.isBigNat = false → (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      v.isBigNat = false ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  unfold verifyExeBytesTyped at h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨⟨verified, rep', inp, expectedCore⟩, ho, h⟩ := except_bind_ok h
  cases h
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨hass, hing, henvRoot, hroleAddr, hrep, -, -, htyped, hparams, hcore, hcoreEq, hchk, hv01,
    hv02⟩ := Check.core_sound ho
  obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, -, hvp, hImmRun, hRcRun, hPlain, hMachine⟩ :=
    replayRouteCert_body_sound hrep hcore
  rw [hcoreEq] at hext
  rcases hmodes with ⟨hm, hdecP⟩ | ⟨m02, rt, hm, hm02, hkindEq, hproofEmpty, hdecP, hroleSome⟩
  · have hv := hv01 hm
    simp only at hv
    subst hv
    exact ⟨ev.payloadBytes, ev.payload, envBytes, hints, rc, inp, tc, cl, expectedCore,
      htyped, hparams, hext, .inl ⟨rfl, hdecP⟩, hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest,
      hmod, hrel, hass, hvp, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
      fun _ => hImmRun, rfl, hRcRun, hPlain, hMachine⟩
  · obtain ⟨hv, hm02Hdr⟩ := hv02 m02 rt hm
    simp only at hv hm02Hdr
    subst hv
    have hm02Parts := IxCC.checkMode02Header_ok hm02Hdr
    have hmetEq : m02.metrics =
        IxCC.computeQualityMetrics rep'.toRecheckArtifact expectedCore
          (policyTierOf ev.claim.policy) :=
      hm02Parts.2.2.2.2.2
    have hroleEq : rt = m02.roleTableAddr := hm02Parts.2.2.1.symm
    rw [hroleEq] at hroleSome hm02Hdr
    exact ⟨ev.payloadBytes, ev.payload, envBytes, hints, rc, inp, tc, cl, expectedCore,
      htyped, hparams, hext,
      .inr ⟨rfl, m02, hm02, hkindEq, hproofEmpty, hdecP, rfl, rfl, congrArg some hmetEq.symm,
        hroleSome, hm02Hdr⟩,
      hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
      hrel, hass, hvp, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
      fun _ => hImmRun, rfl, hRcRun, hPlain, hMachine⟩

/-- Exact decomposition of `verifyExeBytesTyped`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned typed replay `rep` — including
`RouteReplayValid` (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact`) and exact root-0 `abiArity` match.
The `defaultLimits` instance of `verifyExeBytesTyped_sound_at`. -/
theorem verifyExeBytesTyped_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe} {rep : VerifiedReplay}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits =
      .ok (v, rep)) :
    let a := rep.toRecheckArtifact
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      RouteReplayValid cfg inp v.claim rc rep ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc Src.KernelFront.defaultLimits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      rc.route = payload.route ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.isBigNat = false → (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      v.isBigNat = false ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytesTyped_sound_at h

/-- Exact decomposition of `verifyExeBytesCore`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned artifact `a`.
Stated at any kernel `limits`. -/
theorem verifyExeBytesCore_sound_at {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe} {a : Recheck.Artifact}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytesCore exeBytes extEnv? extEq? limits = .ok (v, a)) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc limits)
      (expectedCore : ByteArray),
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      rc.route = payload.route ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.isBigNat = false → (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      v.isBigNat = false ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  unfold verifyExeBytesCore at h
  cases ht : verifyExeBytesTyped exeBytes extEnv? extEq? limits with
  | error e => simp [ht, Functor.map, Except.map] at h
  | ok vr =>
    obtain ⟨v', rep⟩ := vr
    simp only [ht, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pb, pl, eb, eqs, ct, inp, tc, cl, ec, -, -, hrest⟩ := verifyExeBytesTyped_sound_at ht
    exact ⟨pb, pl, eb, eqs, ct, inp, tc, cl, ec, hrest⟩

/-- Exact decomposition of `verifyExeBytesCore`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned artifact `a`.
The `defaultLimits` instance of `verifyExeBytesCore_sound_at`. -/
theorem verifyExeBytesCore_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe} {a : Recheck.Artifact}
    (h : verifyExeBytesCore exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok (v, a)) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (expectedCore : ByteArray),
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc Src.KernelFront.defaultLimits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      rc.route = payload.route ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.isBigNat = false → (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      v.isBigNat = false ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytesCore_sound_at h

/-- **End-to-end soundness of `verifyExeBytes`** (covering BOTH `.ix.cert` Mode `0x01`
replay payloads and Mode `0x02` succinct envelopes): any certified executable
accepted by `verifyExeBytes` at default kernel limits deterministically
re-assembles its checked core `expectedCore` from a `KF-4` + `SP-0` + `N5`
logically-accepted `CompileClaim` (either standard or certified `--opt`),
matches `expectedCore` byte-for-byte after zeroing only the 12 ELF64 shdr
pointer bytes, fills the entire RX page tail `[coreSize .. alignUp coreSize 4096)`
strictly with `0xCC` (`int3`), places `.ix.cert` page-aligned at `pageEnd`,
and ends flush at EOF. In Mode `0x02`, additionally binds `decodeMode02Payload`,
`coreHash`, `claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`, and exact
static `QualityMetrics`.
Stated at any kernel `limits`. -/
theorem verifyExeBytes_sound_at {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      rc.route = payload.route ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.isBigNat = false → (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      v.isBigNat = false ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  unfold verifyExeBytes at h
  cases hc : verifyExeBytesCore exeBytes extEnv? extEq? limits with
  | error e => simp [hc, Functor.map, Except.map] at h
  | ok va =>
    obtain ⟨v', a⟩ := va
    simp only [hc, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨pb, pl, eb, eqs, ct, inp, tc, cl, ec, hrest⟩ := verifyExeBytesCore_sound_at hc
    exact ⟨pb, pl, eb, eqs, ct, inp, tc, cl, a, ec, hrest⟩

/-- **End-to-end soundness of `verifyExeBytes`** (covering BOTH `.ix.cert` Mode `0x01`
replay payloads and Mode `0x02` succinct envelopes): any certified executable
accepted by `verifyExeBytes` at default kernel limits deterministically
re-assembles its checked core `expectedCore` from a `KF-4` + `SP-0` + `N5`
logically-accepted `CompileClaim` (either standard or certified `--opt`),
matches `expectedCore` byte-for-byte after zeroing only the 12 ELF64 shdr
pointer bytes, fills the entire RX page tail `[coreSize .. alignUp coreSize 4096)`
strictly with `0xCC` (`int3`), places `.ix.cert` page-aligned at `pageEnd`,
and ends flush at EOF. In Mode `0x02`, additionally binds `decodeMode02Payload`,
`coreHash`, `claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`, and exact
static `QualityMetrics`.
The `defaultLimits` instance of `verifyExeBytes_sound_at`. -/
theorem verifyExeBytes_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc Src.KernelFront.defaultLimits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      rc.route = payload.route ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.isBigNat = false → (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      v.isBigNat = false ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytes_sound_at h

/-- **No BigNat executable**: `verifyExeBytes` never accepts a BigNat executable
(`v.isBigNat = false`); no certificate route names the BigNat replay.
Stated at any kernel `limits`. -/
theorem verifyExeBytes_default_noBigNat_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {v : VerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits = .ok v) :
    v.isBigNat = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hnoBn, -, -, -⟩ := verifyExeBytes_sound_at h
  exact hnoBn

/-- **No BigNat executable**: `verifyExeBytes` never accepts a BigNat executable
(`v.isBigNat = false`).
The `defaultLimits` instance of `verifyExeBytes_default_noBigNat_at`. -/
theorem verifyExeBytes_default_noBigNat {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    v.isBigNat = false :=
  verifyExeBytes_default_noBigNat_at h

/-- **Mode `0x02` soundness corollary of `verifyExeBytes`**: when `verifyExeBytes`
accepts a Mode `0x02` executable (`v.certMode = modeSuccinct`), the decoded
`CertMode02Payload` enforces `m02.certKind = .soundness`, `m02.proofBytes.isEmpty = true`
(fail closed until cryptographic proof verification is wired in), and binds
`coreHash`, `claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`, and exact
static `QualityMetrics` (`MetricsMatch`). -/
theorem verifyExeBytes_mode02_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v)
    (hmode : v.certMode = modeSuccinct) :
    ∃ (payloadBytes : ByteArray) (m02 : CertMode02Payload) (a : Recheck.Artifact)
      (expectedCore : ByteArray),
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      decodeMode02Payload payloadBytes = .ok m02 ∧
      m02.certKind = .soundness ∧
      m02.proofBytes.isEmpty = true ∧
      v.mode02? = some m02 ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      m02.coreHash = Ixon.Address.blake3Pure (zeroShdr expectedCore) ∧
      m02.claimEnvAddr = v.claim.env ∧
      v.claim.roleTable = some m02.roleTableAddr ∧
      m02.targetAddr = v.claim.target ∧
      m02.layout = v.layout ∧
      m02.metrics = IxCC.computeQualityMetrics a expectedCore (policyTierOf v.claim.policy) ∧
      IxCC.MetricsMatch a expectedCore m02.metrics := by
  obtain ⟨payloadBytes, _, _, _, _, _, _, _, a, expectedCore,
    hext, hmodes, -, -, -, -, -, -, -, -, -, -, -, hchk, -, -, -, -, -, -, -, -, -⟩ :=
    verifyExeBytes_sound h
  rcases hmodes with ⟨h01, _⟩ | ⟨_, m02, hdec, hkind, hproof, -, hm02, -, -, hrole, hhdr⟩
  · rw [hmode] at h01; cases h01
  · obtain ⟨hcoreH, henv, -, htgt, hlay, hmet⟩ := IxCC.checkMode02Header_ok hhdr
    have htier : policyTierOf v.claim.policy = 0 ∨ policyTierOf v.claim.policy = 1 := by
      cases v.claim.policy <;> simp [policyTierOf]
    exact ⟨payloadBytes, m02, a, expectedCore, hext, hdec, hkind, hproof, hm02, hchk,
      hcoreH, henv, hrole, htgt, hlay, hmet, ⟨policyTierOf v.claim.policy, htier, hmet⟩⟩

/-- `trailerCertLevel` agrees with the `VerifiedExe.certLevel` returned by
`verifyExeBytesTyped` (for both Mode `0x01` and Mode `0x02`, across arbitrary kernel limits). -/
theorem verifyExeBytesTyped_certLevel {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits}
    {v : VerifiedExe} {rep : VerifiedReplay}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? limits = .ok (v, rep)) :
    trailerCertLevel exeBytes = .ok v.certLevel := by
  unfold verifyExeBytesTyped at h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  cases h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hv01, hv02⟩ := Check.core_sound ho
  rw [Check.envelope_certLevel hev]
  rcases (Check.envelope_spec hev).2.2 with ⟨hm, -⟩ | ⟨m02, rt, hm, -⟩
  · rw [hv01 hm]; rfl
  · rw [(hv02 m02 rt hm).1]; rfl

/-- `trailerCertLevel` agrees with `VerifiedExe.certLevel` returned by `verifyExeBytes`. -/
theorem verifyExeBytes_certLevel {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits = .ok v) :
    trailerCertLevel exeBytes = .ok v.certLevel := by
  unfold verifyExeBytes verifyExeBytesCore at h
  cases ht : verifyExeBytesTyped exeBytes extEnv? extEq? limits with
  | error e => simp [ht, Functor.map, Except.map] at h
  | ok vr =>
    obtain ⟨v', rep⟩ := vr
    simp only [ht, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact verifyExeBytesTyped_certLevel ht

/-- `Recheck.runWithContractsBytes` unpacks to `Recheck.runBytes`. -/
theorem runWithContractsBytes_run {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {params : Nat} {a : Recheck.Artifact}
    (h : Recheck.runWithContractsBytes cfg P c params = .ok a) :
    Recheck.runBytes cfg P c = .ok a := by
  unfold Recheck.runWithContractsBytes at h
  obtain ⟨a', hrun, h⟩ := except_bind_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  split at h
  · cases h; exact hrun
  · cases h

private theorem runOptWithContractsBytes_runOptBytes {cfg : Recheck.Config} {P : Src.Program}
    {cert : OptReplay.OptReplayCert} {params : Nat} {a : OptReplay.OptArtifact}
    (h : OptReplay.runOptWithContractsBytes cfg P cert params = .ok a) :
    OptReplay.runOptBytes cfg P cert = .ok a := by
  unfold OptReplay.runOptWithContractsBytes at h
  obtain ⟨a', hrun, h⟩ := except_bind_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  split at h
  · cases h; exact hrun
  · cases h

/-- Which certified `--stdin` replay path verified the embedded certificate:
immortal/zero-RC (`Recheck.runBytes`), plain-RC (`RcReplay.runUnifiedBytes`),
zero-RC `--opt` (`OptReplay.runOptBytes`), or plain-RC `--opt` (`OptReplay.runOptRcBytes`). -/
inductive StdinReplayAccepted (cfg : Recheck.Config) (inp : Recheck.Input)
    (claim : CompileClaim) (rc : Recheck.RouteCert) (a : Recheck.Artifact)
    (limits : Ix.Kernel.Admission.Limits) : Prop where
  | immortalZero (cert : Recheck.Cert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.table limits) :
      (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      rc = .plain cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true →
      Recheck.runBytes cfg inp.program cert = .ok a →
      checkBytesClaimFields inp.program claim a.src a.roots a.object = true →
      StdinReplayAccepted cfg inp claim rc a limits
  | plainRc (cert : Recheck.RcReplay.Cert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.base.table limits)
      (rcArt : Recheck.RcReplay.Artifact) :
      claim.policy = .plainRc →
      rc = .rc cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true →
      Recheck.RcReplay.runUnifiedBytes cfg inp.program cert = .ok rcArt →
      rcArt.toRecheckArtifactBytes cert = .ok a →
      checkBytesClaimFields inp.program claim rcArt.front.src rcArt.roots rcArt.backend.object = true →
      StdinReplayAccepted cfg inp claim rc a limits
  | zeroOpt (cert : Recheck.OptReplay.OptReplayCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.base.table limits)
      (optArt : Recheck.OptReplay.OptArtifact) :
      (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      rc = .opt cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true →
      Recheck.OptReplay.runOptBytes cfg inp.program cert = .ok optArt →
      a = optArt.toRecheckArtifact →
      checkBytesClaimFields inp.program claim optArt.front.src optArt.roots optArt.backend.object = true →
      StdinReplayAccepted cfg inp claim rc a limits
  | plainRcOpt (cert : Recheck.OptReplay.RcOptReplayCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.rc.base.table limits)
      (rcOptArt : Recheck.OptReplay.RcOptArtifact) :
      claim.policy = .plainRc →
      rc = .rcOpt cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance = true →
      Recheck.OptReplay.runOptRcBytes cfg inp.program cert = .ok rcOptArt →
      a = rcOptArt.toRecheckArtifact →
      checkBytesClaimFields inp.program claim rcOptArt.front.src rcOptArt.roots rcOptArt.backend.object = true →
      StdinReplayAccepted cfg inp claim rc a limits

/-- Soundness of `replayRouteCertBytes` over a typed replay certificate: which certified
`--stdin` replay path accepted `rc`, with its seed closure, relevance and claim-field checks. -/
theorem replayRouteCertBytes_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {rc : Recheck.RouteCert} {a : Recheck.Artifact}
    {limits : Ix.Kernel.Admission.Limits}
    (hsingle : replayRouteCertBytes cfg inp claim rc limits = .ok a) :
    StdinReplayAccepted cfg inp claim rc a limits := by
  unfold replayRouteCertBytes at hsingle
  cases hpol : claim.policy with
  | immortal =>
    simp only [hpol] at hsingle
    cases rc with
    | opt cert =>
      simp only [] at hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨optArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .zeroOpt cert cl optArt (.inl hpol) rfl
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun rfl
        (requireBool_ok hfldU)
    | plain cert =>
      simp only [] at hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .immortalZero cert cl (.inl hpol) rfl
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun
        (requireBool_ok hfldU)
    | rc _ => cases hsingle
    | rcOpt _ => cases hsingle
  | zeroRc =>
    simp only [hpol] at hsingle
    cases rc with
    | opt cert =>
      simp only [] at hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨optArt, hrunW, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .zeroOpt cert cl optArt (.inr hpol) rfl
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU)
        (runOptWithContractsBytes_runOptBytes hrunW) rfl (requireBool_ok hfldU)
    | plain cert =>
      simp only [] at hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hrunW, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .immortalZero cert cl (.inr hpol) rfl
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU)
        (runWithContractsBytes_run hrunW) (requireBool_ok hfldU)
    | rc _ => cases hsingle
    | rcOpt _ => cases hsingle
  | plainRc =>
    simp only [hpol] at hsingle
    cases rc with
    | rcOpt cert =>
      simp only [] at hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨rcOptArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .plainRcOpt cert cl rcOptArt hpol rfl
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun rfl
        (requireBool_ok hfldU)
    | rc cert =>
      simp only [] at hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨rcArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hto, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .plainRc cert cl rcArt hpol rfl
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun hto
        (requireBool_ok hfldU)
    | plain _ => cases hsingle
    | opt _ => cases hsingle

/-- **Soundness of stages S1–S6 for a standard-input executable** (`Check.coreBytes`), over typed
inputs: the payload's kind is `bytes`, the certificate's route is the trailer's, the closure was
admitted and binds the claim's environment and role table, the typed replay certificate was
replayed (`replayRouteCertBytes`), the core was rebuilt by `Exe.buildBytesFor` from the replayed
artifact and the whole image is that core followed by the payload; the summary is the one of
the envelope's mode, and a Mode `0x02` header binds the rebuilt core. -/
theorem _root_.IxCC.Check.coreBytes_sound {exeBytes : ByteArray} {ev : Check.Envelope}
    {envBytes : ByteArray} {hints : Src.Hints} {rc : RouteCert}
    {limits : Ix.Kernel.Admission.Limits} {o : Check.CoreBytesOut}
    (h : Check.coreBytes exeBytes ev envBytes hints rc limits = .ok o) :
    let selCfg : Recheck.Config := { names := ev.payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg o.inp
    let layout : X86.Exe.Layout := { stack := ev.payload.stack, region := ev.payload.region }
    let core := o.exe.2.checked.bytes
    ev.payload.exeKind = .bytes ∧
    rc.route = ev.payload.route ∧
    Recheck.ingressHints envBytes hints
      (CompileClaim.selectTargetRootsH selCfg hints ev.claim.target) limits = .ok o.inp ∧
    o.inp.env.root = ev.claim.env ∧
    o.inp.env.bindingAddress = ev.claim.roleTable ∧
    replayRouteCertBytes cfg o.inp ev.claim rc limits = .ok o.art ∧
    Exe.buildBytesFor o.art layout (allowArr := ev.claim.policy == .plainRc) = .ok o.exe ∧
    ev.coreSize = core.size ∧
    checkTrailer core ev.payloadBytes exeBytes = true ∧
    (ev.mode02? = none → o.verified = ev.verified01 o.art core) ∧
    (∀ m02 rt, ev.mode02? = some (m02, rt) →
      let metrics := IxCC.computeQualityMetrics o.art core (policyTierOf ev.claim.policy)
      o.verified = { ev.verified01 o.art core with
        certMode := modeSuccinct, coreHash? := some m02.coreHash, metrics? := some metrics,
        mode02? := some m02 } ∧
      IxCC.checkMode02Header m02 core ev.claim.env rt ev.claim.target layout metrics = true) := by
  unfold Check.coreBytes at h
  obtain ⟨_, hkindU, h⟩ := except_bind_ok h
  have hkind : ev.payload.exeKind = .bytes := by
    have hk := requireBool_ok hkindU
    cases hk' : ev.payload.exeKind with
    | bytes => rfl
    | plain => rw [hk'] at hk; cases hk
    | machine => rw [hk'] at hk; cases hk
  obtain ⟨_, hrtU, h⟩ := except_bind_ok h
  have hrt : rc.route = ev.payload.route := of_decide_eq_true (requireBool_ok hrtU)
  obtain ⟨inp, hing, h⟩ := except_bind_ok h
  obtain ⟨_, hIdU, h⟩ := except_bind_ok h
  have hIdCheck := requireBool_ok hIdU
  simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
  obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
  obtain ⟨a, hrep, h⟩ := except_bind_ok h
  obtain ⟨built, hbuild, h⟩ := except_bind_ok h
  obtain ⟨_, htrU, h⟩ := except_bind_ok h
  have htr := requireBool_ok htrU
  simp only [Bool.and_eq_true, beq_iff_eq] at htr
  obtain ⟨hcoreEq, hchk⟩ := htr
  cases hm : ev.mode02? with
  | none =>
    rw [hm] at h
    cases h
    exact ⟨hkind, hrt, hing, henvRoot, hroleAddr, hrep, hbuild, hcoreEq, hchk, fun _ => rfl,
      fun _ _ hs => by cases hs⟩
  | some p =>
    obtain ⟨m02, rt⟩ := p
    rw [hm] at h
    obtain ⟨_, hhdrU, h⟩ := except_bind_ok h
    cases h
    refine ⟨hkind, hrt, hing, henvRoot, hroleAddr, hrep, hbuild, hcoreEq, hchk, ?_, ?_⟩
    · intro hn
      cases hn
    intro m02' rt' hs
    cases hs
    exact ⟨rfl, requireBool_ok hhdrU⟩

/-- **End-to-end soundness of `verifyExeBytesStdin`** (Mode `0x01` replay OR Mode `0x02`
envelope, across ALL four certified `--stdin` replay paths: zero-RC/immortal, plain-RC,
zero-RC `--opt`, and plain-RC `--opt`). -/
theorem verifyExeBytesStdin_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    (h : verifyExeBytesStdin exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : Recheck.RouteCert) (inp : Recheck.Input)
      (a : Recheck.Artifact) (inpExe : X86.Exe.Input)
      (ce : X86.Exe.Bytes.Certified inpExe),
      let selCfg : Recheck.Config := { names := payload.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      v.exeKind = .bytes ∧
      extractTrailer exeBytes = .ok (ce.checked.bytes.size, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      StdinReplayAccepted cfg inp v.claim rc a Src.KernelFront.defaultLimits ∧
      Exe.buildBytesFor a v.layout (allowArr := v.claim.policy == .plainRc) = .ok ⟨inpExe, ce⟩ ∧
      checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 ce.checked.bytes.size) = ce.checked.bytes ∧
      (∀ i, ce.checked.bytes.size ≤ i → i < X86.Exe.alignUp ce.checked.bytes.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp ce.checked.bytes.size certPageSize)
        (X86.Exe.alignUp ce.checked.bytes.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp ce.checked.bytes.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize := by
  unfold verifyExeBytesStdin at h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, -, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  cases h
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨hkind, -, hing, henvRoot, hroleAddr, hrep, hbuild, hcoreEq, hchk, hv01, hv02⟩ :=
    Check.coreBytes_sound ho
  have hvf : o.verified.claim = ev.claim ∧ o.verified.exeKind = ev.payload.exeKind ∧
      o.verified.layout = { stack := ev.payload.stack, region := ev.payload.region } := by
    rcases hmodes with ⟨hm, -⟩ | ⟨m02, rt, hm, -⟩
    · rw [hv01 hm]; exact ⟨rfl, rfl, rfl⟩
    · rw [(hv02 m02 rt hm).1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hvc, hvk, hvl⟩ := hvf
  rw [hcoreEq] at hext
  rw [hvc, hvk, hvl]
  exact ⟨ev.payloadBytes, ev.payload, envBytes, hints, rc, o.inp, o.art, o.exe.1, o.exe.2,
    hkind, hext, hclm, hing, henvRoot, hroleAddr,
    replayRouteCertBytes_sound hrep, hbuild, hchk,
    checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
    (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk⟩

end IxCC.Exe.Cert
