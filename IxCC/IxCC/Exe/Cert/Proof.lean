import IxCC.Exe.Cert
import IxCC.CompileClaim.Proof

/-! # End-to-End Soundness of `IxCC.Exe.Cert.verifyExeBytes`

Connects `.ix.cert` v1 byte verification (`verifyExeBytes`) end-to-end to:
1. Full `Recheck.ingress`, `KF-4` pure logical seed-closure kernel acceptance
   (`Ix.Kernel.Admission.checkBytes` under committed `preludeFor` and committed
   `defaultBinding`, `tableRestrictsDefault`, and `N5` `checkClosureModes`),
   canonical relevance (`Stage A`), `Definition.asserts` (`EM-0`), and
   `CompileClaim.verifyProgram` (all `verifyProgram_*_sound` refinement guarantees).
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

private theorem except_mapError_eq {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (hx : x = .ok a) : x.mapError f = .ok a := by
  rw [hx]; rfl

private theorem requireBool_eq {c : Bool} {e : Err} (hc : c = true) :
    requireBool c e = .ok () := by
  rw [hc]; rfl

private theorem verifyCertSinglePass_immortal_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {a : Recheck.Artifact} (hpol : claim.policy = .immortal) :
    verifyCertSinglePass cfg inp claim certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits = .ok a := by
  constructor
  · intro h
    unfold verifyCertSinglePass at h
    unfold verifyCertMultiPass
    rw [hpol] at h ⊢
    obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
    have hcert := except_mapError_ok hcertM
    obtain ⟨cl, hclM, h⟩ := except_bind_ok h
    have hcl := except_mapError_ok hclM
    obtain ⟨_, hrelU, h⟩ := except_bind_ok h
    have hrel := requireBool_ok hrelU
    obtain ⟨a', hrun, h⟩ := except_bind_ok h
    obtain ⟨_, hassU, h⟩ := except_bind_ok h
    have hass := requireBool_ok hassU
    obtain ⟨_, hfldU, h⟩ := except_bind_ok h
    have hfld := requireBool_ok hfldU
    cases h
    have hkf4 : CompileClaim.checkCertSeedClosure inp claim.target .immortal certText limits =
        .ok ⟨cert.table, cl⟩ := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText
      rw [hcert, except_bind_eq rfl, except_bind_eq hcl]; rfl
    have hrel' : CompileClaim.checkCertCanonicalRelevance cfg inp .immortal certText = true := by
      unfold CompileClaim.checkCertCanonicalRelevance; rw [hcert]; exact hrel
    have hass' : CompileClaim.checkCertDefAsserts cfg inp .immortal certText = true := by
      unfold CompileClaim.checkCertDefAsserts
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => rfl
      | false =>
        simp only [he, Bool.false_or] at hass
        simp only [Bool.false_eq_true, ↓reduceIte, hcert, hrun]
        exact hass
    have hrep : replayArtifact cfg inp.program .immortal certText = .ok a := by
      unfold replayArtifact; rw [except_bind_eq hcert]; exact hrun
    have hvp : CompileClaim.verifyProgram cfg inp.program claim certText = true := by
      unfold CompileClaim.verifyProgram
      unfold checkImmortalClaimFields at hfld
      rw [hpol]
      cases hw : claim.checkWellFormed with
      | false => simp [hw] at hfld
      | true =>
        simp only [hw, Bool.true_and] at hfld ⊢
        cases hpr : inp.program.roots.head? with
        | none => simp [hpr] at hfld
        | some p =>
          rcases p with ⟨rootAddr, _⟩
          simp only [hpr] at hfld ⊢
          cases ht : (rootAddr == claim.target) with
          | false => simp [ht] at hfld
          | true =>
            simp only [ht, ↓reduceIte, hcert, hrun] at hfld ⊢
            exact hfld
    rw [except_bind_eq (except_mapError_eq hkf4),
      except_bind_eq (requireBool_eq hrel'),
      except_bind_eq (requireBool_eq hass'),
      except_bind_eq hrep,
      except_bind_eq (requireBool_eq hvp)]
    rfl
  · intro h
    unfold verifyCertMultiPass at h
    unfold verifyCertSinglePass
    rw [hpol] at h ⊢
    obtain ⟨⟨tc, cl⟩, hkf4M, h⟩ := except_bind_ok h
    have hkf4 := except_mapError_ok hkf4M
    obtain ⟨_, hrelU, h⟩ := except_bind_ok h
    have hrel := requireBool_ok hrelU
    obtain ⟨_, hassU, h⟩ := except_bind_ok h
    have hass := requireBool_ok hassU
    obtain ⟨a', hrep, h⟩ := except_bind_ok h
    obtain ⟨_, hvpU, h⟩ := except_bind_ok h
    have hvp := requireBool_ok hvpU
    cases h
    unfold replayArtifact at hrep
    obtain ⟨cert, hcert, hrun⟩ := except_bind_ok hrep
    have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.table limits = .ok cl' := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText at hkf4
      simp only [hcert] at hkf4
      obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
      cases h1
      obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
      exact ⟨cl', hcl'⟩
    obtain ⟨cl', hcl⟩ := hclEx
    have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true := by
      unfold CompileClaim.checkCertCanonicalRelevance at hrel
      rw [hcert] at hrel; exact hrel
    have hass' : ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk) = true := by
      unfold CompileClaim.checkCertDefAsserts at hass
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => simp
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte, hcert, hrun] at hass
        simp [hass]
    have hfld : checkImmortalClaimFields inp.program claim a = true := by
      unfold CompileClaim.verifyProgram at hvp
      rw [hpol] at hvp
      unfold checkImmortalClaimFields
      cases hw : claim.checkWellFormed with
      | false => simp [hw] at hvp
      | true =>
        simp only [hw, Bool.true_and] at hvp ⊢
        cases hpr : inp.program.roots.head? with
        | none => simp [hpr] at hvp
        | some p =>
          rcases p with ⟨rootAddr, _⟩
          simp only [hpr] at hvp ⊢
          cases ht : (rootAddr == claim.target) with
          | false => simp [ht] at hvp
          | true =>
            simp only [ht, ↓reduceIte, hcert, hrun] at hvp ⊢
            exact hvp
    rw [except_bind_eq (except_mapError_eq hcert),
      except_bind_eq (except_mapError_eq hcl),
      except_bind_eq (requireBool_eq hrel'),
      except_bind_eq hrun,
      except_bind_eq (requireBool_eq hass'),
      except_bind_eq (requireBool_eq hfld)]
    rfl

private theorem verifyCertSinglePass_zeroRc_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {a : Recheck.Artifact} (hpol : claim.policy = .zeroRc) :
    verifyCertSinglePass cfg inp claim certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits = .ok a := by
  constructor
  · intro h
    unfold verifyCertSinglePass at h
    unfold verifyCertMultiPass
    rw [hpol] at h ⊢
    obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
    have hcert := except_mapError_ok hcertM
    obtain ⟨cl, hclM, h⟩ := except_bind_ok h
    have hcl := except_mapError_ok hclM
    obtain ⟨_, hrelU, h⟩ := except_bind_ok h
    have hrel := requireBool_ok hrelU
    obtain ⟨a', hrunW, h⟩ := except_bind_ok h
    obtain ⟨_, hassU, h⟩ := except_bind_ok h
    have hass := requireBool_ok hassU
    obtain ⟨_, hselU, h⟩ := except_bind_ok h
    have hsel := requireBool_ok hselU
    obtain ⟨_, hfldU, h⟩ := except_bind_ok h
    have hfld := requireBool_ok hfldU
    cases h
    have hrun := (Recheck.runWithContracts_parts hrunW).1
    have hkf4 : CompileClaim.checkCertSeedClosure inp claim.target .zeroRc certText limits =
        .ok ⟨cert.table, cl⟩ := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText
      rw [hcert, except_bind_eq rfl, except_bind_eq hcl]; rfl
    have hrel' : CompileClaim.checkCertCanonicalRelevance cfg inp .zeroRc certText = true := by
      unfold CompileClaim.checkCertCanonicalRelevance; rw [hcert]; exact hrel
    have hass' : CompileClaim.checkCertDefAsserts cfg inp .zeroRc certText = true := by
      unfold CompileClaim.checkCertDefAsserts
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => rfl
      | false =>
        simp only [he, Bool.false_or] at hass
        simp only [Bool.false_eq_true, ↓reduceIte, hcert, hrun]
        exact hass
    have hrep : replayArtifact cfg inp.program .zeroRc certText = .ok a := by
      unfold replayArtifact
      dsimp only
      rw [except_bind_eq hcert, except_bind_eq hrunW]
      simp only [hsel, ↓reduceIte]; rfl
    have hvp : CompileClaim.verifyProgram cfg inp.program claim certText = true := by
      unfold CompileClaim.verifyProgram
      unfold checkImmortalClaimFields at hfld
      rw [hpol]
      cases hw : claim.checkWellFormed with
      | false => simp [hw] at hfld
      | true =>
        simp only [hw, Bool.true_and] at hfld ⊢
        cases hpr : inp.program.roots.head? with
        | none => simp [hpr] at hfld
        | some p =>
          rcases p with ⟨rootAddr, _⟩
          simp only [hpr] at hfld ⊢
          cases ht : (rootAddr == claim.target) with
          | false => simp [ht] at hfld
          | true =>
            simp only [ht, ↓reduceIte, hcert, hrunW] at hfld ⊢
            cases hr : a.roots.head? with
            | none => simp [hr] at hfld
            | some root =>
              simp only [hr, Bool.and_eq_true] at hfld ⊢
              exact ⟨⟨⟨hfld.1.1, hsel⟩, hfld.1.2⟩, hfld.2⟩
    rw [except_bind_eq (except_mapError_eq hkf4),
      except_bind_eq (requireBool_eq hrel'),
      except_bind_eq (requireBool_eq hass'),
      except_bind_eq hrep,
      except_bind_eq (requireBool_eq hvp)]
    rfl
  · intro h
    unfold verifyCertMultiPass at h
    unfold verifyCertSinglePass
    rw [hpol] at h ⊢
    obtain ⟨⟨tc, cl⟩, hkf4M, h⟩ := except_bind_ok h
    have hkf4 := except_mapError_ok hkf4M
    obtain ⟨_, hrelU, h⟩ := except_bind_ok h
    have hrel := requireBool_ok hrelU
    obtain ⟨_, hassU, h⟩ := except_bind_ok h
    have hass := requireBool_ok hassU
    obtain ⟨a', hrep, h⟩ := except_bind_ok h
    obtain ⟨_, hvpU, h⟩ := except_bind_ok h
    have hvp := requireBool_ok hvpU
    cases h
    unfold replayArtifact at hrep
    obtain ⟨cert, hcert, hrep'⟩ := except_bind_ok hrep
    obtain ⟨art, hrunW, hrep''⟩ := except_bind_ok hrep'
    cases hsel : (Own.Plain.selectRcPolicyForSrc art.src art.front.fir == .zeroRc) with
    | false =>
      simp only [hsel, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrep''
      cases hrep''
    | true =>
      simp only [hsel, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrep''
      subst hrep''
      have hrun := (Recheck.runWithContracts_parts hrunW).1
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.table limits = .ok cl' := by
        unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText at hkf4
        simp only [hcert] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true := by
        unfold CompileClaim.checkCertCanonicalRelevance at hrel
        rw [hcert] at hrel; exact hrel
      have hass' : ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (Recheck.DefAsserts.checkWithReading inp.kernel.rd art cert).isOk) = true := by
        unfold CompileClaim.checkCertDefAsserts at hass
        cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
        | true => simp
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte, hcert, hrun] at hass
          simp [hass]
      have hfld : checkImmortalClaimFields inp.program claim art = true := by
        unfold CompileClaim.verifyProgram at hvp
        rw [hpol] at hvp
        unfold checkImmortalClaimFields
        cases hw : claim.checkWellFormed with
        | false => simp [hw] at hvp
        | true =>
          simp only [hw, Bool.true_and] at hvp ⊢
          cases hpr : inp.program.roots.head? with
          | none => simp [hpr] at hvp
          | some p =>
            rcases p with ⟨rootAddr, _⟩
            simp only [hpr] at hvp ⊢
            cases ht : (rootAddr == claim.target) with
            | false => simp [ht] at hvp
            | true =>
              simp only [ht, ↓reduceIte, hcert, hrunW] at hvp ⊢
              cases hr : art.roots.head? with
              | none => simp [hr] at hvp
              | some root =>
                simp only [hr, Bool.and_eq_true] at hvp ⊢
                exact ⟨⟨hvp.1.1.1, hvp.1.2⟩, hvp.2⟩
      dsimp only
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrunW,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq (requireBool_eq hsel),
        except_bind_eq (requireBool_eq hfld)]
      rfl

private theorem verifyCertSinglePass_plainRc_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {a : Recheck.Artifact} (hpol : claim.policy = .plainRc) :
    verifyCertSinglePass cfg inp claim certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits = .ok a := by
  constructor
  · intro h
    unfold verifyCertSinglePass at h
    unfold verifyCertMultiPass
    rw [hpol] at h ⊢
    obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
    have hcert := except_mapError_ok hcertM
    obtain ⟨cl, hclM, h⟩ := except_bind_ok h
    have hcl := except_mapError_ok hclM
    obtain ⟨_, hrelU, h⟩ := except_bind_ok h
    have hrel := requireBool_ok hrelU
    obtain ⟨rcArt, hrunR, h⟩ := except_bind_ok h
    obtain ⟨_, hassU, h⟩ := except_bind_ok h
    have hass := requireBool_ok hassU
    obtain ⟨a', hto, h⟩ := except_bind_ok h
    obtain ⟨_, hfldU, h⟩ := except_bind_ok h
    have hfld := requireBool_ok hfldU
    cases h
    have hkf4 : CompileClaim.checkCertSeedClosure inp claim.target .plainRc certText limits =
        .ok ⟨cert.base.table, cl⟩ := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText
      rw [hcert, except_bind_eq rfl, except_bind_eq hcl]; rfl
    have hrel' : CompileClaim.checkCertCanonicalRelevance cfg inp .plainRc certText = true := by
      unfold CompileClaim.checkCertCanonicalRelevance; rw [hcert]; exact hrel
    have hass' : CompileClaim.checkCertDefAsserts cfg inp .plainRc certText = true := by
      unfold CompileClaim.checkCertDefAsserts
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => rfl
      | false =>
        simp only [he, Bool.false_or] at hass
        simp only [Bool.false_eq_true, ↓reduceIte, hcert, hrunR]
        exact hass
    have hrep : replayArtifact cfg inp.program .plainRc certText = .ok a := by
      unfold replayArtifact
      rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunR]; exact hto
    have hvp : CompileClaim.verifyProgram cfg inp.program claim certText = true := by
      unfold CompileClaim.verifyProgram
      unfold checkPlainRcClaimFields at hfld
      rw [hpol]
      cases hw : claim.checkWellFormed with
      | false => simp [hw] at hfld
      | true =>
        simp only [hw, Bool.true_and] at hfld ⊢
        cases hpr : inp.program.roots.head? with
        | none => simp [hpr] at hfld
        | some p =>
          rcases p with ⟨rootAddr, _⟩
          simp only [hpr] at hfld ⊢
          cases ht : (rootAddr == claim.target) with
          | false => simp [ht] at hfld
          | true =>
            simp only [ht, ↓reduceIte, hcert, hrunR] at hfld ⊢
            exact hfld
    rw [except_bind_eq (except_mapError_eq hkf4),
      except_bind_eq (requireBool_eq hrel'),
      except_bind_eq (requireBool_eq hass'),
      except_bind_eq hrep,
      except_bind_eq (requireBool_eq hvp)]
    rfl
  · intro h
    unfold verifyCertMultiPass at h
    unfold verifyCertSinglePass
    rw [hpol] at h ⊢
    obtain ⟨⟨tc, cl⟩, hkf4M, h⟩ := except_bind_ok h
    have hkf4 := except_mapError_ok hkf4M
    obtain ⟨_, hrelU, h⟩ := except_bind_ok h
    have hrel := requireBool_ok hrelU
    obtain ⟨_, hassU, h⟩ := except_bind_ok h
    have hass := requireBool_ok hassU
    obtain ⟨a', hrep, h⟩ := except_bind_ok h
    obtain ⟨_, hvpU, h⟩ := except_bind_ok h
    have hvp := requireBool_ok hvpU
    cases h
    unfold replayArtifact at hrep
    obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
    have hcert := except_mapError_ok hcertM
    obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok hrep'
    have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText at hkf4
      simp only [hcert] at hkf4
      obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
      cases h1
      obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
      exact ⟨cl', hcl'⟩
    obtain ⟨cl', hcl⟩ := hclEx
    have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
      unfold CompileClaim.checkCertCanonicalRelevance at hrel
      rw [hcert] at hrel; exact hrel
    have hass' : ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
        (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk) = true := by
      unfold CompileClaim.checkCertDefAsserts at hass
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => simp
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte, hcert, hrunR] at hass
        simp [hass]
    have hfld : checkPlainRcClaimFields inp.program claim rcArt = true := by
      unfold CompileClaim.verifyProgram at hvp
      rw [hpol] at hvp
      unfold checkPlainRcClaimFields
      cases hw : claim.checkWellFormed with
      | false => simp [hw] at hvp
      | true =>
        simp only [hw, Bool.true_and] at hvp ⊢
        cases hpr : inp.program.roots.head? with
        | none => simp [hpr] at hvp
        | some p =>
          rcases p with ⟨rootAddr, _⟩
          simp only [hpr] at hvp ⊢
          cases ht : (rootAddr == claim.target) with
          | false => simp [ht] at hvp
          | true =>
            simp only [ht, ↓reduceIte, hcert, hrunR] at hvp ⊢
            exact hvp
    dsimp only
    rw [except_bind_eq (except_mapError_eq hcert),
      except_bind_eq (except_mapError_eq hcl),
      except_bind_eq (requireBool_eq hrel'),
      except_bind_eq hrunR,
      except_bind_eq (requireBool_eq hass'),
      except_bind_eq hto,
      except_bind_eq (requireBool_eq hfld)]
    rfl

/-- Exact acceptance equivalence between single-pass certificate verification
(`verifyCertSinglePass`, 1 parse + 1 replay) and the reference five-pass check
(`verifyCertMultiPass`). -/
theorem verifyCertSinglePass_ok_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {a : Recheck.Artifact} :
    verifyCertSinglePass cfg inp claim certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits = .ok a := by
  cases hpol : claim.policy with
  | immortal => exact verifyCertSinglePass_immortal_iff hpol
  | zeroRc => exact verifyCertSinglePass_zeroRc_iff hpol
  | plainRc => exact verifyCertSinglePass_plainRc_iff hpol

/-- **End-to-end soundness of `verifyExeBytes`**: any certified executable
accepted by `verifyExeBytes` at default kernel limits deterministically
re-assembles its checked core `expectedCore` from a `KF-4` + `SP-0` + `N5`
logically-accepted `CompileClaim`, matches `expectedCore` byte-for-byte after
zeroing only the 12 ELF64 shdr pointer bytes, fills the entire RX page tail
`[coreSize .. alignUp coreSize 4096)` strictly with `0xCC` (`int3`), places
`.ix.cert` page-aligned at `pageEnd`, and ends flush at EOF. -/
theorem verifyExeBytes_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      Payload.decode payloadBytes = .ok payload ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      CompileClaim.checkCertSeedClosure inp v.claim.target v.claim.policy certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      CompileClaim.checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      CompileClaim.checkCertDefAsserts cfg inp v.claim.policy certText = true ∧
      CompileClaim.verifyProgram cfg inp.program v.claim certText = true ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp expectedCore.size certPageSize)
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp expectedCore.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc →
        ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∧
      (v.claim.policy = .plainRc →
        ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.run cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  unfold verifyExeBytes at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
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
  have hmulti := verifyCertSinglePass_ok_iff.mp hsingle
  unfold verifyCertMultiPass at hmulti
  obtain ⟨⟨tc, cl⟩, hkf4M, hmulti⟩ := except_bind_ok hmulti
  have hkf4 := except_mapError_ok hkf4M
  obtain ⟨_, hrelU, hmulti⟩ := except_bind_ok hmulti
  have hrel := requireBool_ok hrelU
  obtain ⟨_, hassU, hmulti⟩ := except_bind_ok hmulti
  have hass := requireBool_ok hassU
  obtain ⟨a', ha, hmulti⟩ := except_bind_ok hmulti
  obtain ⟨_, hvpU, hmulti⟩ := except_bind_ok hmulti
  have hvp := requireBool_ok hvpU
  cases hmulti
  obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
  obtain ⟨_, htrU, h⟩ := except_bind_ok h
  have htr := requireBool_ok htrU
  simp only [Bool.and_eq_true, beq_iff_eq] at htr
  obtain ⟨hcoreEq, hchk⟩ := htr
  cases h
  have hImmRun : claim.policy = .immortal ∨ claim.policy = .zeroRc →
      ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok a := by
    intro hpol
    unfold replayArtifact at ha
    rcases hpol with hp | hp
    · rw [hp] at ha
      obtain ⟨cert, hcert, hrun⟩ := except_bind_ok ha
      exact ⟨cert, hcert, hrun⟩
    · rw [hp] at ha
      obtain ⟨cert, hcert, ha'⟩ := except_bind_ok ha
      obtain ⟨art, hrunW, ha''⟩ := except_bind_ok ha'
      cases hz : (Own.Plain.selectRcPolicyForSrc art.src art.front.fir == .zeroRc) with
      | false =>
        simp only [hz, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ha''
        cases ha''
      | true =>
        simp only [hz, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ha''
        subst ha''
        exact ⟨cert, hcert, (Recheck.runWithContracts_parts hrunW).1⟩
  have hRcRun : claim.policy = .plainRc →
      ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
        Recheck.RcReplay.run (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok rcArt ∧
        rcArt.toRecheckArtifact cert = .ok a := by
    intro hp
    unfold replayArtifact at ha
    rw [hp] at ha
    obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
    obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok ha'
    exact ⟨cert, rcArt, except_mapError_ok hcertM, hrunR, hto⟩
  have hPlain : payload.exeKind = .plain →
      ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a { stack := payload.stack, region := payload.region } = .ok ⟨i, ce⟩ ∧
        ce.bytes = expectedCore := by
    intro hk
    unfold rebuildExpectedCore at hcore
    rw [hk] at hcore
    obtain ⟨⟨i, ce⟩, hb, hpure⟩ := except_bind_ok hcore
    cases hpure
    exact ⟨i, ce, hb, rfl⟩
  have hMachine : payload.exeKind = .machine →
      let L : X86.Exe.Machine.Layout := { stack := payload.stack, region := payload.region }
      ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
        Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore := by
    intro hk
    unfold rebuildExpectedCore at hcore
    rw [hk] at hcore
    obtain ⟨⟨root, ce⟩, hb, hpure⟩ := except_bind_ok hcore
    cases hpure
    exact ⟨root, ce, hb, rfl⟩
  rw [hcoreEq] at hext
  exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a,
    expectedCore, hext, hdec, hclm, hing, henvRoot, hroleAddr, hkf4, cl.accepted,
    cl.tableRestricted, cl.modesOk, hrel, hass, hvp, hchk,
    checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
    (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
    hImmRun, hRcRun, hPlain, hMachine⟩

/-- **End-to-end soundness of `verifyExeBytesStdin`**: mirrors `verifyExeBytes_sound` for
standard-input executables (`v.exeKind = .bytes`), connecting `.ix.cert` verification to
`KF-4` + `SP-0` + `N5` seed-closure admission, canonical relevance, `Definition.asserts`,
`checkBytesClaimFields`, deterministic re-assembly via `Exe.buildBytes`, and the hardened
`.ix.cert` ELF64 trailer invariants. -/
theorem verifyExeBytesStdin_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    (h : verifyExeBytesStdin exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (inpExe : X86.Exe.Input) (ce : X86.Exe.Bytes.Certified inpExe),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      v.exeKind = .bytes ∧
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      Payload.decode payloadBytes = .ok payload ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      CompileClaim.checkCertSeedClosure inp v.claim.target v.claim.policy certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      CompileClaim.checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      CompileClaim.checkCertDefAsserts cfg inp v.claim.policy certText = true ∧
      Exe.buildBytes a v.layout = .ok ⟨inpExe, ce⟩ ∧
      checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 ce.checked.bytes.size) = ce.checked.bytes ∧
      (∀ i, ce.checked.bytes.size ≤ i → i < X86.Exe.alignUp ce.checked.bytes.size certPageSize →
        exeBytes.data[i]? = some trapByte) ∧
      exeBytes.extract (X86.Exe.alignUp ce.checked.bytes.size certPageSize)
        (X86.Exe.alignUp ce.checked.bytes.size certPageSize + payloadBytes.size) = payloadBytes ∧
      exeBytes.size = X86.Exe.alignUp
        (X86.Exe.alignUp ce.checked.bytes.size certPageSize + payloadBytes.size + shstrtabBytes.size) 8 +
        shdrTableSize ∧
      (v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc →
        ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a ∧
          checkBytesClaimFields inp.program v.claim a.src a.roots a.object = true) ∧
      (v.claim.policy = .plainRc →
        ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.run cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a ∧
          checkBytesClaimFields inp.program v.claim rcArt.front.src rcArt.roots rcArt.backend.object = true) := by
  unfold verifyExeBytesStdin at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
  have hdec := except_mapError_ok hdecM
  obtain ⟨_, hkindU, h⟩ := except_bind_ok h
  have hkind : payload.exeKind = .bytes := by
    have hk := requireBool_ok hkindU
    cases hk' : payload.exeKind with
    | bytes => rfl
    | plain => rw [hk'] at hk; cases hk
    | machine => rw [hk'] at hk; cases hk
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
  obtain ⟨⟨inpExe, ce⟩, hbuild, h⟩ := except_bind_ok h
  obtain ⟨_, htrU, h⟩ := except_bind_ok h
  have htr := requireBool_ok htrU
  simp only [Bool.and_eq_true, beq_iff_eq] at htr
  obtain ⟨hcoreEq, hchk⟩ := htr
  cases h
  rw [hcoreEq] at hext
  let selCfg : Recheck.Config := { names := payload.rootNames }
  let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
  cases hpol : claim.policy with
  | immortal =>
    unfold verifyCertSinglePassBytes at hsingle
    rw [hpol] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    have hcert := except_mapError_ok hcertM
    obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
    have hcl := except_mapError_ok hclM
    obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
    have hrel := requireBool_ok hrelU
    obtain ⟨a', hrun, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, hassU, hsingle⟩ := except_bind_ok hsingle
    have hass := requireBool_ok hassU
    obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
    have hfld := requireBool_ok hfldU
    cases hsingle
    have hkf4 : CompileClaim.checkCertSeedClosure inp claim.target .immortal certText
        Src.KernelFront.defaultLimits = .ok ⟨cert.table, cl⟩ := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText
      rw [hcert, except_bind_eq rfl, except_bind_eq hcl]; rfl
    have hrel' : CompileClaim.checkCertCanonicalRelevance cfg inp .immortal certText = true := by
      unfold CompileClaim.checkCertCanonicalRelevance; rw [hcert]; exact hrel
    have hass' : CompileClaim.checkCertDefAsserts cfg inp .immortal certText = true := by
      unfold CompileClaim.checkCertDefAsserts
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => rfl
      | false =>
        simp only [he, Bool.false_or] at hass
        have hrun' : Recheck.run cfg inp.program cert = .ok a := hrun
        simp only [Bool.false_eq_true, ↓reduceIte, hcert, hrun']
        exact hass
    exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, cert.table, cl, a, inpExe, ce,
      hkind, hext, hdec, hclm, hing, henvRoot, hroleAddr, hkf4, cl.accepted,
      cl.tableRestricted, cl.modesOk, hrel', hass', hbuild, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
      fun _ => ⟨cert, hcert, hrun, hfld⟩, fun hp => by cases hp⟩
  | zeroRc =>
    unfold verifyCertSinglePassBytes at hsingle
    rw [hpol] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    have hcert := except_mapError_ok hcertM
    obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
    have hcl := except_mapError_ok hclM
    obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
    have hrel := requireBool_ok hrelU
    obtain ⟨a', hrunW, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, hassU, hsingle⟩ := except_bind_ok hsingle
    have hass := requireBool_ok hassU
    obtain ⟨_, hselU, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
    have hfld := requireBool_ok hfldU
    cases hsingle
    have hrun := (Recheck.runWithContracts_parts hrunW).1
    have hkf4 : CompileClaim.checkCertSeedClosure inp claim.target .zeroRc certText
        Src.KernelFront.defaultLimits = .ok ⟨cert.table, cl⟩ := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText
      rw [hcert, except_bind_eq rfl, except_bind_eq hcl]; rfl
    have hrel' : CompileClaim.checkCertCanonicalRelevance cfg inp .zeroRc certText = true := by
      unfold CompileClaim.checkCertCanonicalRelevance; rw [hcert]; exact hrel
    have hass' : CompileClaim.checkCertDefAsserts cfg inp .zeroRc certText = true := by
      unfold CompileClaim.checkCertDefAsserts
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => rfl
      | false =>
        simp only [he, Bool.false_or] at hass
        have hrun' : Recheck.run cfg inp.program cert = .ok a := hrun
        simp only [Bool.false_eq_true, ↓reduceIte, hcert, hrun']
        exact hass
    exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, cert.table, cl, a, inpExe, ce,
      hkind, hext, hdec, hclm, hing, henvRoot, hroleAddr, hkf4, cl.accepted,
      cl.tableRestricted, cl.modesOk, hrel', hass', hbuild, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
      fun _ => ⟨cert, hcert, hrun, hfld⟩, fun hp => by cases hp⟩
  | plainRc =>
    unfold verifyCertSinglePassBytes at hsingle
    rw [hpol] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    have hcert := except_mapError_ok hcertM
    obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
    have hcl := except_mapError_ok hclM
    obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
    have hrel := requireBool_ok hrelU
    obtain ⟨rcArt, hrunR, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, hassU, hsingle⟩ := except_bind_ok hsingle
    have hass := requireBool_ok hassU
    obtain ⟨a', hto, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
    have hfld := requireBool_ok hfldU
    cases hsingle
    have hkf4 : CompileClaim.checkCertSeedClosure inp claim.target .plainRc certText
        Src.KernelFront.defaultLimits = .ok ⟨cert.base.table, cl⟩ := by
      unfold CompileClaim.checkCertSeedClosure CompileClaim.tableCertOfText
      rw [hcert, except_bind_eq rfl, except_bind_eq hcl]; rfl
    have hrel' : CompileClaim.checkCertCanonicalRelevance cfg inp .plainRc certText = true := by
      unfold CompileClaim.checkCertCanonicalRelevance; rw [hcert]; exact hrel
    have hass' : CompileClaim.checkCertDefAsserts cfg inp .plainRc certText = true := by
      unfold CompileClaim.checkCertDefAsserts
      cases he : (inp.kernel.rd.assertsMap inp.program).toList.isEmpty with
      | true => rfl
      | false =>
        simp only [he, Bool.false_or] at hass
        have hrunR' : Recheck.RcReplay.run cfg inp.program cert = .ok rcArt := hrunR
        simp only [Bool.false_eq_true, ↓reduceIte, hcert, hrunR']
        exact hass
    exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, cert.base.table, cl, a, inpExe, ce,
      hkind, hext, hdec, hclm, hing, henvRoot, hroleAddr, hkf4, cl.accepted,
      cl.tableRestricted, cl.modesOk, hrel', hass', hbuild, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
      (fun hp => by rcases hp with h1 | h1 <;> cases h1),
      fun _ => ⟨cert, rcArt, hcert, hrunR, hto, hfld⟩⟩

end IxCC.Exe.Cert
