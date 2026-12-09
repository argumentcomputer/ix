import IxCC.Exe.Cert
import IxCC.CompileClaim.Proof
import IxCC.Recheck.OptReplay
import IxCC.Recheck.BigNatReplay

/-! # End-to-End Soundness of `IxCC.Exe.Cert.verifyExeBytes`

Connects `.ix.cert` v1 byte verification (`verifyExeBytes`) end-to-end to:
1. Full `Recheck.ingress`, `KF-4` pure logical seed-closure kernel acceptance
   (`Ix.Kernel.Admission.checkBytes` under committed `preludeFor` and committed
   `defaultBinding`, `tableRestrictsDefault`, and `N5` `checkClosureModes`),
   canonical relevance (`Stage A`), `Definition.asserts` (`EM-0`), and
   `verifyProgramAny` (covering both standard `"ixcc/cert/1"` / `"ixcc/rc-cert/2"`
   and certified `--opt` `"ixcc/opt-cert/1"` / `"ixcc/rc-opt-cert/1"` certificates).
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

private theorem optionToExcept_eq {α : Type} {e : Err} {o : Option α} {a : α} (ho : o = some a) :
    optionToExcept e o = .ok a := by
  rw [ho]; rfl

private theorem requireBool_eq {c : Bool} {e : Err} (hc : c = true) :
    requireBool c e = .ok () := by
  rw [hc]; rfl

theorem verifyProgramAny_target {cfg : Recheck.Config} {P : Src.Program} {c : CompileClaim}
    {certText : String} {bigNatTrust : BigNatTrust}
    (h : verifyProgramAny cfg P c certText bigNatTrust = true) :
    ∃ rootId, P.roots.head? = some (c.target, rootId) := by
  unfold verifyProgramAny at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hhead : P.roots.head? with
  | none => simp [hhead] at h
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead] at h
    by_cases ht : (rootAddr == c.target) = true
    · exact ⟨rootId, by rw [eq_of_beq ht]⟩
    · simp [ht] at h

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

private theorem verifyCertSinglePass_immortal_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact} (hpol : claim.policy = .immortal) :
    verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits bigNatTrust = .ok a := by
  cases hbn : BigNatReplay.isBigNatCertText certText with
  | true =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [hbn, ↓reduceIte] at h
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      have hcert := except_mapError_ok hcertM
      obtain ⟨lib, hlib, h⟩ := except_bind_ok h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      have hcl := except_mapError_ok hclM
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      have hrel := requireBool_ok hrelU
      obtain ⟨bnArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      have hass := requireBool_ok hassU
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      have hfld := requireBool_ok hfldU
      cases h
      have hkf4 : checkCertSeedClosure inp claim.target .immortal certText limits =
          .ok ⟨cert.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText
        simp only [hbn, ↓reduceIte, hcert, Functor.map, Except.map]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .immortal certText = true := by
        unfold checkCertCanonicalRelevance; simp only [hbn, ↓reduceIte, hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .immortal certText bigNatTrust = true := by
        unfold checkCertDefAsserts
        simp only [hbn, ↓reduceIte, hcert, hlib, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .immortal certText bigNatTrust = .ok bnArt.toRecheckArtifact := by
        unfold replayArtifact; simp only [hbn, ↓reduceIte]
        rw [except_bind_eq (except_mapError_eq hcert),
          except_bind_eq hlib,
          except_bind_eq hrun]; rfl
      have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
        unfold verifyProgramAny
        unfold checkBigNatClaimFields at hfld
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
              simp only [ht, ↓reduceIte, hbn, hcert, hlib, hrun] at hfld ⊢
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
      simp only [hbn, ↓reduceIte]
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
      simp only [hbn, ↓reduceIte] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨lib, hlib, hrep''⟩ := except_bind_ok hrep'
      obtain ⟨bnArt, hrun, hpure⟩ := except_bind_ok hrep''
      cases hpure
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText at hkf4
        simp only [hbn, ↓reduceIte, hcert, Functor.map, Except.map] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
        unfold checkCertCanonicalRelevance at hrel
        simp only [hbn, ↓reduceIte, hcert] at hrel; exact hrel
      have hass' : (BigNatReplay.checkBigNatWithReading inp.kernel.rd bnArt cert).isOk = true := by
        unfold checkCertDefAsserts at hass
        simp only [hbn, ↓reduceIte, hcert, hlib, hrun] at hass
        exact hass
      have hfld : checkBigNatClaimFields inp.program claim bnArt = true := by
        unfold verifyProgramAny at hvp
        rw [hpol] at hvp
        unfold checkBigNatClaimFields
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
              simp only [ht, ↓reduceIte, hbn, hcert, hlib, hrun] at hvp ⊢
              exact hvp
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq hlib,
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrun,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq (requireBool_eq hfld)]
      rfl
  | false =>
    cases hopt : OptReplay.isOptCertText certText with
    | true =>
      constructor
      · intro h
        unfold verifyCertSinglePass at h
        unfold verifyCertMultiPass
        rw [hpol] at h ⊢
        simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt] at h
        obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
        have hcert := except_mapError_ok hcertM
        obtain ⟨cl, hclM, h⟩ := except_bind_ok h
        have hcl := except_mapError_ok hclM
        obtain ⟨_, hrelU, h⟩ := except_bind_ok h
        have hrel := requireBool_ok hrelU
        obtain ⟨optArt, hrun, h⟩ := except_bind_ok h
        obtain ⟨_, hassU, h⟩ := except_bind_ok h
        have hass := requireBool_ok hassU
        obtain ⟨_, hfldU, h⟩ := except_bind_ok h
        have hfld := requireBool_ok hfldU
        cases h
        have hkf4 : checkCertSeedClosure inp claim.target .immortal certText limits =
            .ok ⟨cert.base.table, cl⟩ := by
          unfold checkCertSeedClosure tableCertOfText
          simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt, hcert, Functor.map, Except.map]
          rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
        have hrel' : checkCertCanonicalRelevance cfg inp .immortal certText = true := by
          unfold checkCertCanonicalRelevance
          simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt, hcert]; exact hrel
        have hass' : checkCertDefAsserts cfg inp .immortal certText bigNatTrust = true := by
          unfold checkCertDefAsserts
          simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt, hcert, hrun]
          exact hass
        have hrep : replayArtifact cfg inp.program .immortal certText bigNatTrust = .ok optArt.toRecheckArtifact := by
          unfold replayArtifact; simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt]
          rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrun]; rfl
        have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
          unfold verifyProgramAny
          unfold checkOptImmortalClaimFields at hfld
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
                simp only [ht, ↓reduceIte, hbn, Bool.false_eq_true, hopt, hcert, hrun] at hfld ⊢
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
        simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt]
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
        simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt] at hrep
        obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
        have hcert := except_mapError_ok hcertM
        obtain ⟨optArt, hrun, hpure⟩ := except_bind_ok hrep'
        cases hpure
        have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
          unfold checkCertSeedClosure tableCertOfText at hkf4
          simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt, hcert, Functor.map, Except.map] at hkf4
          obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
          cases h1
          obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
          exact ⟨cl', hcl'⟩
        obtain ⟨cl', hcl⟩ := hclEx
        have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
          unfold checkCertCanonicalRelevance at hrel
          simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt, hcert] at hrel; exact hrel
        have hass' : (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk = true := by
          unfold checkCertDefAsserts at hass
          simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt, hcert, hrun] at hass
          exact hass
        have hfld : checkOptImmortalClaimFields inp.program claim optArt = true := by
          unfold verifyProgramAny at hvp
          rw [hpol] at hvp
          unfold checkOptImmortalClaimFields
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
                simp only [ht, ↓reduceIte, hbn, Bool.false_eq_true, hopt, hcert, hrun] at hvp ⊢
                exact hvp
        rw [except_bind_eq (except_mapError_eq hcert),
          except_bind_eq (except_mapError_eq hcl),
          except_bind_eq (requireBool_eq hrel'),
          except_bind_eq hrun,
          except_bind_eq (requireBool_eq hass'),
          except_bind_eq (requireBool_eq hfld)]
        rfl
    | false =>
      constructor
      · intro h
        unfold verifyCertSinglePass at h
        unfold verifyCertMultiPass
        rw [hpol] at h ⊢
        simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte] at h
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
        have hkf4 : checkCertSeedClosure inp claim.target .immortal certText limits =
            .ok ⟨cert.table, cl⟩ := by
          unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
          simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte, hcert]
          rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
        have hrel' : checkCertCanonicalRelevance cfg inp .immortal certText = true := by
          unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
          simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte, hcert]; exact hrel
        have hass' : checkCertDefAsserts cfg inp .immortal certText bigNatTrust = true := by
          unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
          simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte, hcert, hrun]
          exact hass
        have hrep : replayArtifact cfg inp.program .immortal certText bigNatTrust = .ok a := by
          unfold replayArtifact; simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte]
          rw [except_bind_eq hcert]; exact hrun
        have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
          unfold verifyProgramAny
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
                simp only [ht, ↓reduceIte, hbn, hopt, Bool.false_eq_true, hcert, hrun] at hfld ⊢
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
        simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte]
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
        simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte] at hrep
        obtain ⟨cert, hcert, hrun⟩ := except_bind_ok hrep
        have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.table limits = .ok cl' := by
          unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
          simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte, hcert] at hkf4
          obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
          cases h1
          obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
          exact ⟨cl', hcl'⟩
        obtain ⟨cl', hcl⟩ := hclEx
        have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true := by
          unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
          simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte, hcert] at hrel; exact hrel
        have hass' : (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk = true := by
          unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
          simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte, hcert, hrun] at hass
          exact hass
        have hfld : checkImmortalClaimFields inp.program claim a = true := by
          unfold verifyProgramAny at hvp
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
                simp only [ht, ↓reduceIte, hbn, hopt, Bool.false_eq_true, hcert, hrun] at hvp ⊢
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
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact} (hpol : claim.policy = .zeroRc) :
    verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits bigNatTrust = .ok a := by
  cases hopt : OptReplay.isOptCertText certText with
  | true =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [hopt, ↓reduceIte] at h
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      have hcert := except_mapError_ok hcertM
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      have hcl := except_mapError_ok hclM
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      have hrel := requireBool_ok hrelU
      obtain ⟨optArt, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      have hass := requireBool_ok hassU
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      have hsel := requireBool_ok hselU
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      have hfld := requireBool_ok hfldU
      cases h
      have hrun := (OptReplay.runOptWithContracts_parts hrunW).1
      have hkf4 : checkCertSeedClosure inp claim.target .zeroRc certText limits =
          .ok ⟨cert.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText
        simp only [hopt, ↓reduceIte, hcert, Functor.map, Except.map]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .zeroRc certText = true := by
        unfold checkCertCanonicalRelevance; simp only [hopt, ↓reduceIte, hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .zeroRc certText bigNatTrust = true := by
        unfold checkCertDefAsserts
        simp only [hopt, ↓reduceIte, hcert, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .zeroRc certText bigNatTrust = .ok optArt.toRecheckArtifact := by
        unfold replayArtifact
        simp only [hopt, ↓reduceIte]
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunW]
        simp only [hsel, ↓reduceIte]; rfl
      have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
        unfold verifyProgramAny
        unfold checkOptImmortalClaimFields at hfld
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
              simp only [ht, ↓reduceIte, hopt, hcert, hrunW] at hfld ⊢
              cases hr : optArt.roots.head? with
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
      simp only [hopt, ↓reduceIte]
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
      simp only [hopt, ↓reduceIte] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨optArt, hrunW, hrep''⟩ := except_bind_ok hrep'
      cases hsel : (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc) with
      | false =>
        simp only [hsel, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrep''
        cases hrep''
      | true =>
        simp only [hsel, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrep''
        subst hrep''
        have hrun := (OptReplay.runOptWithContracts_parts hrunW).1
        have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
          unfold checkCertSeedClosure tableCertOfText at hkf4
          simp only [hopt, ↓reduceIte, hcert, Functor.map, Except.map] at hkf4
          obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
          cases h1
          obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
          exact ⟨cl', hcl'⟩
        obtain ⟨cl', hcl⟩ := hclEx
        have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
          unfold checkCertCanonicalRelevance at hrel
          simp only [hopt, ↓reduceIte, hcert] at hrel; exact hrel
        have hass' : (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk = true := by
          unfold checkCertDefAsserts at hass
          simp only [hopt, ↓reduceIte, hcert, hrun] at hass
          exact hass
        have hfld : checkOptImmortalClaimFields inp.program claim optArt = true := by
          unfold verifyProgramAny at hvp
          rw [hpol] at hvp
          unfold checkOptImmortalClaimFields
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
                simp only [ht, ↓reduceIte, hopt, hcert, hrunW] at hvp ⊢
                cases hr : optArt.roots.head? with
                | none => simp [hr] at hvp
                | some root =>
                  simp only [hr, Bool.and_eq_true] at hvp ⊢
                  exact ⟨⟨hvp.1.1.1, hvp.1.2⟩, hvp.2⟩
        rw [except_bind_eq (except_mapError_eq hcert),
          except_bind_eq (except_mapError_eq hcl),
          except_bind_eq (requireBool_eq hrel'),
          except_bind_eq hrunW,
          except_bind_eq (requireBool_eq hass'),
          except_bind_eq (requireBool_eq hsel),
          except_bind_eq (requireBool_eq hfld)]
        rfl
  | false =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .zeroRc certText limits =
          .ok ⟨cert.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .zeroRc certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .zeroRc certText bigNatTrust = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .zeroRc certText bigNatTrust = .ok a := by
        unfold replayArtifact
        simp only [hopt, Bool.false_eq_true, ↓reduceIte]
        rw [except_bind_eq hcert, except_bind_eq hrunW]
        simp only [hsel, ↓reduceIte]; rfl
      have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
        unfold verifyProgramAny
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
              simp only [ht, ↓reduceIte, hopt, Bool.false_eq_true, hcert, hrunW] at hfld ⊢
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
      simp only [hopt, Bool.false_eq_true, ↓reduceIte]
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
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at hrep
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
          unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
          simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert] at hkf4
          obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
          cases h1
          obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
          exact ⟨cl', hcl'⟩
        obtain ⟨cl', hcl⟩ := hclEx
        have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true := by
          unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
          simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert] at hrel; exact hrel
        have hass' : (Recheck.DefAsserts.checkWithReading inp.kernel.rd art cert).isOk = true := by
          unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
          simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert, hrun] at hass
          exact hass
        have hfld : checkImmortalClaimFields inp.program claim art = true := by
          unfold verifyProgramAny at hvp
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
                simp only [ht, ↓reduceIte, hopt, Bool.false_eq_true, hcert, hrunW] at hvp ⊢
                cases hr : art.roots.head? with
                | none => simp [hr] at hvp
                | some root =>
                  simp only [hr, Bool.and_eq_true] at hvp ⊢
                  exact ⟨⟨hvp.1.1.1, hvp.1.2⟩, hvp.2⟩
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
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact} (hpol : claim.policy = .plainRc) :
    verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits bigNatTrust = .ok a := by
  cases hopt : OptReplay.isRcOptCertText certText with
  | true =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [hopt, ↓reduceIte] at h
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      have hcert := except_mapError_ok hcertM
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      have hcl := except_mapError_ok hclM
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      have hrel := requireBool_ok hrelU
      obtain ⟨rcOptArt, hrunR, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      have hass := requireBool_ok hassU
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      have hfld := requireBool_ok hfldU
      cases h
      have hkf4 : checkCertSeedClosure inp claim.target .plainRc certText limits =
          .ok ⟨cert.rc.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText
        simp only [hopt, ↓reduceIte, hcert, Functor.map, Except.map]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .plainRc certText = true := by
        unfold checkCertCanonicalRelevance; simp only [hopt, ↓reduceIte, hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .plainRc certText bigNatTrust = true := by
        unfold checkCertDefAsserts
        simp only [hopt, ↓reduceIte, hcert, hrunR]
        exact hass
      have hrep : replayArtifact cfg inp.program .plainRc certText bigNatTrust = .ok rcOptArt.toRecheckArtifact := by
        unfold replayArtifact; simp only [hopt, ↓reduceIte]
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunR]; rfl
      have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
        unfold verifyProgramAny
        unfold checkRcOptClaimFields at hfld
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
              simp only [ht, ↓reduceIte, hopt, hcert, hrunR] at hfld ⊢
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
      simp only [hopt, ↓reduceIte]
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
      simp only [hopt, ↓reduceIte] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨rcOptArt, hrunR, hpure⟩ := except_bind_ok hrep'
      cases hpure
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.rc.base.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText at hkf4
        simp only [hopt, ↓reduceIte, hcert, Functor.map, Except.map] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance = true := by
        unfold checkCertCanonicalRelevance at hrel
        simp only [hopt, ↓reduceIte, hcert] at hrel; exact hrel
      have hass' : (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk = true := by
        unfold checkCertDefAsserts at hass
        simp only [hopt, ↓reduceIte, hcert, hrunR] at hass
        exact hass
      have hfld : checkRcOptClaimFields inp.program claim rcOptArt = true := by
        unfold verifyProgramAny at hvp
        rw [hpol] at hvp
        unfold checkRcOptClaimFields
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
              simp only [ht, ↓reduceIte, hopt, hcert, hrunR] at hvp ⊢
              exact hvp
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrunR,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq (requireBool_eq hfld)]
      rfl
  | false =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .plainRc certText limits =
          .ok ⟨cert.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .plainRc certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .plainRc certText bigNatTrust = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert, hrunR]
        exact hass
      have hrep : replayArtifact cfg inp.program .plainRc certText bigNatTrust = .ok a := by
        unfold replayArtifact; simp only [hopt, Bool.false_eq_true, ↓reduceIte]
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunR]; exact hto
      have hvp : verifyProgramAny cfg inp.program claim certText bigNatTrust = true := by
        unfold verifyProgramAny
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
              simp only [ht, ↓reduceIte, hopt, Bool.false_eq_true, hcert, hrunR] at hfld ⊢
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
      simp only [hopt, Bool.false_eq_true, ↓reduceIte]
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
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok hrep'
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert] at hrel; exact hrel
      have hass' : (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, hcert, hrunR] at hass
        exact hass
      have hfld : checkPlainRcClaimFields inp.program claim rcArt = true := by
        unfold verifyProgramAny at hvp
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
              simp only [ht, ↓reduceIte, hopt, Bool.false_eq_true, hcert, hrunR] at hvp ⊢
              exact hvp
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
(`verifyCertMultiPass`), across both standard and certified `--opt` certificates. -/
theorem verifyCertSinglePass_ok_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact} :
    verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok a ↔
      verifyCertMultiPass cfg inp claim certText limits bigNatTrust = .ok a := by
  cases hpol : claim.policy with
  | immortal => exact verifyCertSinglePass_immortal_iff hpol
  | zeroRc => exact verifyCertSinglePass_zeroRc_iff hpol
  | plainRc => exact verifyCertSinglePass_plainRc_iff hpol

theorem verifyExePayload_body_sound_at
    {payload : Payload} {claim : CompileClaim} {inp : Recheck.Input}
    {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact}
    {expectedCore : ByteArray}
    (hsingle : verifyCertSinglePass (Recheck.Config.forInput { names := payload.rootNames } inp)
      inp claim certText limits bigNatTrust = .ok a)
    (hcore : rebuildExpectedCore a payload.exeKind { stack := payload.stack, region := payload.region } =
      .ok expectedCore) :
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
    ∃ (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target tc limits),
      checkCertSeedClosure inp claim.target claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp claim.policy certText = true ∧
      checkCertDefAsserts cfg inp claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program claim certText bigNatTrust = true ∧
      (((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false →
        (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = true →
        claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
      (claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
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
  have hImmRun : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false →
      (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok a) ∨
      (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        OptReplay.runOpt (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok optArt ∧
        optArt.toRecheckArtifact = a) := by
    intro hnoBn hpol
    unfold replayArtifact at ha
    rcases hpol with hp | hp
    · rw [hp] at ha hnoBn
      have hbeq : (CompilePolicy.immortal == CompilePolicy.immortal) = true := rfl
      rw [hbeq, Bool.true_and] at hnoBn
      simp only [hnoBn, Bool.false_eq_true, ↓reduceIte] at ha
      cases hopt : OptReplay.isOptCertText certText with
      | true =>
        simp only [hopt, ↓reduceIte] at ha
        obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
        obtain ⟨optArt, hrun, hpure⟩ := except_bind_ok ha'
        cases hpure
        exact .inr ⟨cert, optArt, except_mapError_ok hcertM, hrun, rfl⟩
      | false =>
        simp only [hopt, Bool.false_eq_true, ↓reduceIte] at ha
        obtain ⟨cert, hcert, hrun⟩ := except_bind_ok ha
        exact .inl ⟨cert, hcert, hrun⟩
    · rw [hp] at ha
      cases hopt : OptReplay.isOptCertText certText with
      | true =>
        simp only [hopt, ↓reduceIte] at ha
        obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
        obtain ⟨optArt, hrunW, ha''⟩ := except_bind_ok ha'
        cases hz : (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc) with
        | false =>
          simp only [hz, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ha''
          cases ha''
        | true =>
          simp only [hz, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ha''
          subst ha''
          exact .inr ⟨cert, optArt, except_mapError_ok hcertM,
            (OptReplay.runOptWithContracts_parts hrunW).1, rfl⟩
      | false =>
        simp only [hopt, Bool.false_eq_true, ↓reduceIte] at ha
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
          exact .inl ⟨cert, hcert, (Recheck.runWithContracts_parts hrunW).1⟩
  have hBigNatRun : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = true →
      claim.policy = .immortal ∧
      ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
        resolveBigNatLib bigNatTrust cert = .ok lib ∧
        BigNatReplay.run (Recheck.Config.forInput { names := payload.rootNames } inp) lib inp.program cert = .ok bnArt ∧
        bnArt.toRecheckArtifact = a := by
    intro hbn
    simp only [Bool.and_eq_true] at hbn
    obtain ⟨hpB, hbn⟩ := hbn
    have hp : claim.policy = .immortal := by
      cases hpc : claim.policy with
      | immortal => rfl
      | zeroRc => rw [hpc] at hpB; cases hpB
      | plainRc => rw [hpc] at hpB; cases hpB
    unfold replayArtifact at ha
    rw [hp] at ha
    simp only [hbn, ↓reduceIte] at ha
    obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
    obtain ⟨lib, hlib, ha''⟩ := except_bind_ok ha'
    obtain ⟨bnArt, hrun, hpure⟩ := except_bind_ok ha''
    cases hpure
    exact ⟨hp, cert, lib, bnArt, except_mapError_ok hcertM, hlib, hrun, rfl⟩
  have hRcRun : claim.policy = .plainRc →
      (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
        Recheck.RcReplay.runUnified (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok rcArt ∧
        rcArt.toRecheckArtifact cert = .ok a) ∨
      (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
        OptReplay.runOptRc (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok rcOptArt ∧
        rcOptArt.toRecheckArtifact = a) := by
    intro hp
    unfold replayArtifact at ha
    rw [hp] at ha
    cases hopt : OptReplay.isRcOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at ha
      obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
      obtain ⟨rcOptArt, hrunR, hpure⟩ := except_bind_ok ha'
      cases hpure
      exact .inr ⟨cert, rcOptArt, except_mapError_ok hcertM, hrunR, rfl⟩
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
      obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok ha'
      exact .inl ⟨cert, rcArt, except_mapError_ok hcertM, hrunR, hto⟩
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
  exact ⟨tc, cl, hkf4, cl.accepted, cl.tableRestricted, cl.modesOk, hrel, hass, hvp,
    hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩


private theorem verifyExePayload_body_sound
    {payload : Payload} {claim : CompileClaim} {inp : Recheck.Input}
    {certText : String} {bigNatTrust : BigNatTrust} {a : Recheck.Artifact}
    {expectedCore : ByteArray}
    (hsingle : verifyCertSinglePass (Recheck.Config.forInput { names := payload.rootNames } inp)
      inp claim certText Src.KernelFront.defaultLimits bigNatTrust = .ok a)
    (hcore : rebuildExpectedCore a payload.exeKind { stack := payload.stack, region := payload.region } =
      .ok expectedCore) :
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
    ∃ (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target tc Src.KernelFront.defaultLimits),
      checkCertSeedClosure inp claim.target claim.policy certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp claim.policy certText = true ∧
      checkCertDefAsserts cfg inp claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program claim certText bigNatTrust = true ∧
      (((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false →
        (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = true →
        claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
      (claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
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
  have hImmRun : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false →
      (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok a) ∨
      (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        OptReplay.runOpt (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok optArt ∧
        optArt.toRecheckArtifact = a) := by
    intro hnoBn hpol
    unfold replayArtifact at ha
    rcases hpol with hp | hp
    · rw [hp] at ha hnoBn
      have hbeq : (CompilePolicy.immortal == CompilePolicy.immortal) = true := rfl
      rw [hbeq, Bool.true_and] at hnoBn
      simp only [hnoBn, Bool.false_eq_true, ↓reduceIte] at ha
      cases hopt : OptReplay.isOptCertText certText with
      | true =>
        simp only [hopt, ↓reduceIte] at ha
        obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
        obtain ⟨optArt, hrun, hpure⟩ := except_bind_ok ha'
        cases hpure
        exact .inr ⟨cert, optArt, except_mapError_ok hcertM, hrun, rfl⟩
      | false =>
        simp only [hopt, Bool.false_eq_true, ↓reduceIte] at ha
        obtain ⟨cert, hcert, hrun⟩ := except_bind_ok ha
        exact .inl ⟨cert, hcert, hrun⟩
    · rw [hp] at ha
      cases hopt : OptReplay.isOptCertText certText with
      | true =>
        simp only [hopt, ↓reduceIte] at ha
        obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
        obtain ⟨optArt, hrunW, ha''⟩ := except_bind_ok ha'
        cases hz : (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc) with
        | false =>
          simp only [hz, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ha''
          cases ha''
        | true =>
          simp only [hz, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ha''
          subst ha''
          exact .inr ⟨cert, optArt, except_mapError_ok hcertM,
            (OptReplay.runOptWithContracts_parts hrunW).1, rfl⟩
      | false =>
        simp only [hopt, Bool.false_eq_true, ↓reduceIte] at ha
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
          exact .inl ⟨cert, hcert, (Recheck.runWithContracts_parts hrunW).1⟩
  have hBigNatRun : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = true →
      claim.policy = .immortal ∧
      ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
        resolveBigNatLib bigNatTrust cert = .ok lib ∧
        BigNatReplay.run (Recheck.Config.forInput { names := payload.rootNames } inp) lib inp.program cert = .ok bnArt ∧
        bnArt.toRecheckArtifact = a := by
    intro hbn
    simp only [Bool.and_eq_true] at hbn
    obtain ⟨hpB, hbn⟩ := hbn
    have hp : claim.policy = .immortal := by
      cases hpc : claim.policy with
      | immortal => rfl
      | zeroRc => rw [hpc] at hpB; cases hpB
      | plainRc => rw [hpc] at hpB; cases hpB
    unfold replayArtifact at ha
    rw [hp] at ha
    simp only [hbn, ↓reduceIte] at ha
    obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
    obtain ⟨lib, hlib, ha''⟩ := except_bind_ok ha'
    obtain ⟨bnArt, hrun, hpure⟩ := except_bind_ok ha''
    cases hpure
    exact ⟨hp, cert, lib, bnArt, except_mapError_ok hcertM, hlib, hrun, rfl⟩
  have hRcRun : claim.policy = .plainRc →
      (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
        Recheck.RcReplay.runUnified (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok rcArt ∧
        rcArt.toRecheckArtifact cert = .ok a) ∨
      (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
        OptReplay.runOptRc (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok rcOptArt ∧
        rcOptArt.toRecheckArtifact = a) := by
    intro hp
    unfold replayArtifact at ha
    rw [hp] at ha
    cases hopt : OptReplay.isRcOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at ha
      obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
      obtain ⟨rcOptArt, hrunR, hpure⟩ := except_bind_ok ha'
      cases hpure
      exact .inr ⟨cert, rcOptArt, except_mapError_ok hcertM, hrunR, rfl⟩
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
      obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok ha'
      exact .inl ⟨cert, rcArt, except_mapError_ok hcertM, hrunR, hto⟩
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
  exact ⟨tc, cl, hkf4, cl.accepted, cl.tableRestricted, cl.modesOk, hrel, hass, hvp,
    hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩

/-- Exact replay validity witness for each constructor of `VerifiedReplay`: binds the
returned route-specific artifact directly to its certified replayer without losing
`Recheck.RcReplay.Front`, `OptArtifact`, or `RcOptArtifact`. -/
def TypedReplayValid (cfg : Recheck.Config) (P : Src.Program) (policy : CompilePolicy)
    (certText : String) (bigNatTrust : BigNatTrust) : VerifiedReplay → Prop
  | .zero cert a =>
      (policy = .immortal ∨ policy = .zeroRc) ∧
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a
  | .opt cert optArt =>
      (policy = .immortal ∨ policy = .zeroRc) ∧
      OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      OptReplay.runOpt cfg P cert = .ok optArt
  | .plainRc cert rcArt a =>
      policy = .plainRc ∧
      Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok rcArt ∧
      rcArt.toRecheckArtifact cert = .ok a
  | .rcOpt cert rcOptArt =>
      policy = .plainRc ∧
      OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
      OptReplay.runOptRc cfg P cert = .ok rcOptArt
  | .bigNat cert lib bnArt =>
      policy = .immortal ∧
      BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
      resolveBigNatLib bigNatTrust cert = .ok lib ∧
      BigNatReplay.run cfg lib P cert = .ok bnArt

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

private theorem roots_head_params_of_checkBigNat {prog : Src.Program} {claim : CompileClaim}
    {a : BigNatReplay.BigNatArtifact} (h : checkBigNatClaimFields prog claim a = true) :
    ∃ r, a.toRecheckArtifact.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkBigNatClaimFields at h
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

/-- Soundness of `verifyCertSinglePassTyped`: implies `verifyCertSinglePass` on the
projected artifact, exact `TypedReplayValid`, and exact root-0 `abiArity` match. -/
theorem verifyCertSinglePassTyped_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {rep : VerifiedReplay}
    (h : verifyCertSinglePassTyped cfg inp claim certText limits bigNatTrust = .ok rep) :
    verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok rep.toRecheckArtifact ∧
    TypedReplayValid cfg inp.program claim.policy certText bigNatTrust rep ∧
    (∃ r, rep.toRecheckArtifact.roots.head? = some r ∧ r.params = claim.abiArity) := by
  unfold verifyCertSinglePassTyped at h
  unfold verifyCertSinglePass
  cases hpol : claim.policy with
  | immortal =>
    rw [hpol] at h
    cases hbn : BigNatReplay.isBigNatCertText certText with
    | true =>
      simp only [hbn, ↓reduceIte] at h ⊢
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      obtain ⟨lib, hlib, h⟩ := except_bind_ok h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨bnArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨rfl, except_mapError_ok hcertM, hlib, hrun⟩,
        roots_head_params_of_checkBigNat (requireBool_ok hfldU)⟩
      rw [except_bind_eq hcertM, except_bind_eq hlib, except_bind_eq hclM,
        except_bind_eq hrelU, except_bind_eq hrun, except_bind_eq hassU,
        except_bind_eq hfldU]; rfl
    | false =>
      cases hopt : OptReplay.isOptCertText certText with
      | true =>
        simp only [hbn, Bool.false_eq_true, ↓reduceIte, hopt] at h ⊢
        obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
        obtain ⟨cl, hclM, h⟩ := except_bind_ok h
        obtain ⟨_, hrelU, h⟩ := except_bind_ok h
        obtain ⟨optArt, hrun, h⟩ := except_bind_ok h
        obtain ⟨_, hassU, h⟩ := except_bind_ok h
        obtain ⟨_, hfldU, h⟩ := except_bind_ok h
        cases h
        refine ⟨?_, ⟨.inl rfl, except_mapError_ok hcertM, hrun⟩,
          roots_head_params_of_checkOptImmortal (requireBool_ok hfldU)⟩
        rw [except_bind_eq hcertM, except_bind_eq hclM, except_bind_eq hrelU,
          except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hfldU]; rfl
      | false =>
        simp only [hbn, hopt, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
        obtain ⟨cl, hclM, h⟩ := except_bind_ok h
        obtain ⟨_, hrelU, h⟩ := except_bind_ok h
        obtain ⟨a, hrun, h⟩ := except_bind_ok h
        obtain ⟨_, hassU, h⟩ := except_bind_ok h
        obtain ⟨_, hfldU, h⟩ := except_bind_ok h
        cases h
        refine ⟨?_, ⟨.inl rfl, except_mapError_ok hcertM, hrun⟩,
          roots_head_params_of_checkImmortal (requireBool_ok hfldU)⟩
        rw [except_bind_eq hcertM, except_bind_eq hclM, except_bind_eq hrelU,
          except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hfldU]; rfl
  | zeroRc =>
    rw [hpol] at h
    cases hopt : OptReplay.isOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at h ⊢
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨optArt, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨.inr rfl, except_mapError_ok hcertM, (OptReplay.runOptWithContracts_parts hrunW).1⟩,
        roots_head_params_of_checkOptImmortal (requireBool_ok hfldU)⟩
      rw [except_bind_eq hcertM, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrunW, except_bind_eq hassU, except_bind_eq hselU,
        except_bind_eq hfldU]; rfl
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨a, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨.inr rfl, except_mapError_ok hcertM, (Recheck.runWithContracts_parts hrunW).1⟩,
        roots_head_params_of_checkImmortal (requireBool_ok hfldU)⟩
      rw [except_bind_eq hcertM, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrunW, except_bind_eq hassU, except_bind_eq hselU,
        except_bind_eq hfldU]; rfl
  | plainRc =>
    rw [hpol] at h
    cases hopt : OptReplay.isRcOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at h ⊢
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨rcOptArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨rfl, except_mapError_ok hcertM, hrun⟩,
        roots_head_params_of_checkRcOpt (requireBool_ok hfldU)⟩
      rw [except_bind_eq hcertM, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hfldU]; rfl
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨cert, hcertM, h⟩ := except_bind_ok h
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨rcArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨a, hto, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨rfl, except_mapError_ok hcertM, hrun, hto⟩,
        roots_head_params_of_checkPlainRc (requireBool_ok hfldU) hto⟩
      rw [except_bind_eq hcertM, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hto,
        except_bind_eq hfldU]; rfl

/-- Exact decomposition of `verifyExeBytesTyped`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned typed replay `rep` — including
`TypedReplayValid` (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact`) and exact root-0 `abiArity` match.
Stated at any kernel `limits`. -/
theorem verifyExeBytesTyped_sound_at {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {bigNatTrust : BigNatTrust} {v : VerifiedExe} {rep : VerifiedReplay}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? limits bigNatTrust =
      .ok (v, rep)) :
    let a := rep.toRecheckArtifact
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc limits)
      (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      TypedReplayValid cfg inp.program v.claim.policy certText bigNatTrust rep ∧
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
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program v.claim certText bigNatTrust = true ∧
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
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.isBigNat = true →
        v.claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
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
  unfold verifyExeBytesTyped at h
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
    obtain ⟨rep', hsingleT, h⟩ := except_bind_ok h
    obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
    obtain ⟨_, htrU, h⟩ := except_bind_ok h
    have htr := requireBool_ok htrU
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    obtain ⟨hcoreEq, hchk⟩ := htr
    cases h
    obtain ⟨hsingle, htyped, hparams⟩ := verifyCertSinglePassTyped_sound hsingleT
    obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩ :=
      verifyExePayload_body_sound_at hsingle hcore
    rw [hcoreEq] at hext
    exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, expectedCore,
      htyped, hparams, hext, .inl ⟨rfl, hdec⟩, hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
      hrel, hass, hvp, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
      hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩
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
      obtain ⟨_, hlvU, h⟩ := except_bind_ok h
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
      obtain ⟨rep', hsingleT, h⟩ := except_bind_ok h
      obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
      obtain ⟨_, htrU, h⟩ := except_bind_ok h
      have htr := requireBool_ok htrU
      simp only [Bool.and_eq_true, beq_iff_eq] at htr
      obtain ⟨hcoreEq, hchk⟩ := htr
      obtain ⟨_, hm02HdrU, h⟩ := except_bind_ok h
      have hm02Hdr := requireBool_ok hm02HdrU
      have hm02Parts := IxCC.checkMode02Header_ok hm02Hdr
      cases h
      obtain ⟨hsingle, htyped, hparams⟩ := verifyCertSinglePassTyped_sound hsingleT
      obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩ :=
        verifyExePayload_body_sound_at hsingle hcore
      rw [hcoreEq] at hext
      have hmetEq : m02.metrics =
          IxCC.computeQualityMetrics rep.toRecheckArtifact expectedCore (policyTierOf claim.policy) :=
        hm02Parts.2.2.2.2.2
      have hroleEq : roleTableAddr = m02.roleTableAddr := hm02Parts.2.2.1.symm
      rw [hroleEq] at hroleSome hm02Hdr
      exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, expectedCore,
        htyped, hparams, hext,
        .inr ⟨rfl, m02, hm02, hkindEq, hproofEmpty, hdec, rfl, rfl, congrArg some hmetEq.symm, hroleSome, hm02Hdr⟩,
        hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
        hrel, hass, hvp, hchk,
        checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
        (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk,
        hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩
    · cases h

/-- Exact decomposition of `verifyExeBytesTyped`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned typed replay `rep` — including
`TypedReplayValid` (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact`) and exact root-0 `abiArity` match.
The `defaultLimits` instance of `verifyExeBytesTyped_sound_at`. -/
theorem verifyExeBytesTyped_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {bigNatTrust : BigNatTrust} {v : VerifiedExe} {rep : VerifiedReplay}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits bigNatTrust =
      .ok (v, rep)) :
    let a := rep.toRecheckArtifact
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      TypedReplayValid cfg inp.program v.claim.policy certText bigNatTrust rep ∧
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
      checkCertDefAsserts cfg inp v.claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program v.claim certText bigNatTrust = true ∧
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
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.isBigNat = true →
        v.claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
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
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytesTyped_sound_at h

/-- Exact decomposition of `verifyExeBytesCore`: establishes every guarantee of
`verifyExeBytes_sound` for the EXACT returned artifact `a`.
Stated at any kernel `limits`. -/
theorem verifyExeBytesCore_sound_at {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {bigNatTrust : BigNatTrust} {v : VerifiedExe} {a : Recheck.Artifact}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytesCore exeBytes extEnv? extEq? limits bigNatTrust = .ok (v, a)) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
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
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program v.claim certText bigNatTrust = true ∧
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
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.isBigNat = true →
        v.claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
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
  unfold verifyExeBytesCore at h
  cases ht : verifyExeBytesTyped exeBytes extEnv? extEq? limits bigNatTrust with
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
    {bigNatTrust : BigNatTrust} {v : VerifiedExe} {a : Recheck.Artifact}
    (h : verifyExeBytesCore exeBytes extEnv? extEq? Src.KernelFront.defaultLimits bigNatTrust = .ok (v, a)) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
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
      checkCertDefAsserts cfg inp v.claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program v.claim certText bigNatTrust = true ∧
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
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.isBigNat = true →
        v.claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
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
    {bigNatTrust : BigNatTrust} {v : VerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits bigNatTrust = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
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
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program v.claim certText bigNatTrust = true ∧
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
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.isBigNat = true →
        v.claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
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
  unfold verifyExeBytes at h
  cases hc : verifyExeBytesCore exeBytes extEnv? extEq? limits bigNatTrust with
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
    {bigNatTrust : BigNatTrust} {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits bigNatTrust = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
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
      checkCertDefAsserts cfg inp v.claim.policy certText bigNatTrust = true ∧
      verifyProgramAny cfg inp.program v.claim certText bigNatTrust = true ∧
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
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.isBigNat = true →
        v.claim.policy = .immortal ∧
        ∃ cert lib bnArt, BigNatReplay.BigNatReplayCert.ofText certText = .ok cert ∧
          resolveBigNatLib bigNatTrust cert = .ok lib ∧
          BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
          bnArt.toRecheckArtifact = a) ∧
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
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytes_sound_at h

/-- **Fail-closed default**: with default empty `bigNatTrust := {}`, `verifyExeBytes`
NEVER accepts a BigNat executable (`v.isBigNat = false`).
Stated at any kernel `limits`. -/
theorem verifyExeBytes_default_noBigNat_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {v : VerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits = .ok v) :
    v.isBigNat = false := by
  cases hbn : v.isBigNat with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, hBigNatRun, -, -, -⟩ := verifyExeBytes_sound_at h
    obtain ⟨_, cert, lib, _, _, hres, -, -⟩ := hBigNatRun hbn
    obtain ⟨e, herr⟩ := resolveBigNatLib_empty_error cert
    rw [herr] at hres
    cases hres

/-- **Fail-closed default**: with default empty `bigNatTrust := {}`, `verifyExeBytes`
NEVER accepts a BigNat executable (`v.isBigNat = false`).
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
    {bigNatTrust : BigNatTrust} {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits bigNatTrust = .ok v)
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

/-- **`--bignat` partial-replay executable soundness corollary of `verifyExeBytes`**:
when `verifyExeBytes` accepts a `--bignat` executable (`v.isBigNat = true`,
Mode `0x01` or `0x02`) under verifier-supplied `bigNatTrust`, composes
`verifyExeBytes_sound` with `resolveBigNatLib_pinned` and `BigNatReplay.run_sound`,
establishing:
1. `KF-4` + `SP-0` + `N5` kernel acceptance;
2. **Verifier-pinned BigNat library authentication** (`resolveBigNatLib bigNatTrust cert = .ok lib`,
   so `bigNatTrust` MUST have supplied a matching `expectedDigest?` or `trustedLib?`);
3. **Honest partial-replay provenance** (`Recheck.provenanceCovered = false`, `uncertifiedPolicyBit`
   set until `Fir/Cfg → Lir` semantic refinement through `Rt.BigNat.lowerRepBig` is proved);
4. `Src → Fir` refinement and `Fir.Rep` soundness (when `cert.rep.hasArrays = false`);
5. **Unconditional zero-`natOverflow`** (no unchecked `LirFuncNoOvf` hypothesis on `lib.funcs`);
6. Hardened `.ix.cert` trailer invariants. -/
theorem verifyExeBytes_bignat_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {bigNatTrust : BigNatTrust} {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits bigNatTrust = .ok v)
    (hbn : v.isBigNat = true) :
    v.claim.policy = .immortal ∧
    ∃ (payloadBytes : ByteArray) (inp : Recheck.Input) (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (cert : BigNatReplay.BigNatReplayCert) (lib : Rt.BigNat.CompiledBigNatLib)
      (bnArt : BigNatReplay.BigNatArtifact) (expectedCore : ByteArray),
      let cfg : Recheck.Config := Recheck.Config.forInput { names := v.rootNames } inp
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      resolveBigNatLib bigNatTrust cert = .ok lib ∧
      ((∃ expectedDig, bigNatTrust.expectedDigest? = some expectedDig ∧
          cert.bigNatLibDigest = expectedDig) ∨
       (∃ extLib, bigNatTrust.trustedLib? = some extLib ∧ lib = extLib ∧
          cert.bigNatLibDigest = BigNatReplay.bigNatLibDigest extLib)) ∧
      BigNatReplay.run cfg lib inp.program cert = .ok bnArt ∧
      BigNatReplay.bigNatLibDigest lib = cert.bigNatLibDigest ∧
      Recheck.provenanceCovered (BigNatReplay.bigNatProvenance cfg bnArt.front cert.optLir.isSome) = false ∧
      (cert.rep.hasArrays = false →
        Sem.RefinesOn (bnArt.front.Covered cert.base)
          (⟨bnArt.front.src, bnArt.front.checked⟩ : Lam.Erase.Proof.CheckedProgram) bnArt.front.fir ∧
        Fir.Rep.check bnArt.front.fir cert.rep = true) ∧
      bnArt.front.lowered.program.wellFormed = true ∧
      (Rt.BigNat.LirProgramNoOvf bnArt.front.lowered.program ∧
        (∀ g k args mem ctx,
          Lir.eval { bnArt.front.lowered.program with main := g } k args mem ctx ≠ .resource .natOverflow) ∧
        Rt.BigNat.LirProgramNoOvf bnArt.finalLir ∧
        (∀ g k args mem ctx,
          Lir.eval { bnArt.finalLir with main := g } k args mem ctx ≠ .resource .natOverflow)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      zeroShdr (exeBytes.extract 0 expectedCore.size) = expectedCore ∧
      (∀ i, expectedCore.size ≤ i → i < X86.Exe.alignUp expectedCore.size certPageSize →
        exeBytes.data[i]? = some trapByte) := by
  obtain ⟨payloadBytes, _, _, _, _, inp, tc, cl, a, expectedCore,
    -, -, -, -, -, -, -, hacc, hrest, hmod, -, -, -, hchk, hcore, hsled, -, -,
    -, hBigNatRun, -, -, -⟩ := verifyExeBytes_sound h
  obtain ⟨hpol, cert, lib, bnArt, -, hlib, hrun, -⟩ := hBigNatRun hbn
  obtain ⟨hdig, hprov, -, hfir, hwf, hnoOvf, -⟩ := BigNatReplay.run_sound hrun
  have hpin := resolveBigNatLib_pinned hlib
  have hprovNone : (Recheck.Config.forInput { names := v.rootNames } inp).provenance = none := by
    unfold Recheck.Config.forInput
    split <;> rfl
  exact ⟨hpol, payloadBytes, inp, tc, cl, cert, lib, bnArt, expectedCore,
    hacc, hrest, hmod, hlib, hpin, hrun, hdig, hprov hprovNone, hfir, hwf, hnoOvf, hchk, hcore, hsled⟩

/-- `trailerCertLevel` agrees with the `VerifiedExe.certLevel` returned by
`verifyExeBytesTyped` (for both Mode `0x01` and Mode `0x02`, across arbitrary kernel limits). -/
theorem verifyExeBytesTyped_certLevel {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {bigNatTrust : BigNatTrust}
    {v : VerifiedExe} {rep : VerifiedReplay}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? limits bigNatTrust = .ok (v, rep)) :
    trailerCertLevel exeBytes = .ok v.certLevel := by
  unfold verifyExeBytesTyped at h
  unfold trailerCertLevel
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  obtain ⟨mode, hmodeM, h⟩ := except_bind_ok h
  rw [except_bind_eq hextM]; dsimp only; rw [except_bind_eq hmodeM]
  split at h
  · rename_i hm1
    simp only [hm1, ↓reduceIte]
    obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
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
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      cases h
      rw [except_bind_eq hm02M, except_bind_eq hdecM, except_bind_eq hlvU]; rfl
    · cases h

/-- `trailerCertLevel` agrees with `VerifiedExe.certLevel` returned by `verifyExeBytes`. -/
theorem verifyExeBytes_certLevel {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {bigNatTrust : BigNatTrust} {v : VerifiedExe}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits bigNatTrust = .ok v) :
    trailerCertLevel exeBytes = .ok v.certLevel := by
  unfold verifyExeBytes verifyExeBytesCore at h
  cases ht : verifyExeBytesTyped exeBytes extEnv? extEq? limits bigNatTrust with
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
    (claim : CompileClaim) (certText : String) (a : Recheck.Artifact)
    (limits : Ix.Kernel.Admission.Limits) : Prop where
  | immortalZero (cert : Recheck.Cert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.table limits) :
      (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      Recheck.Cert.ofText certText = .ok cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true →
      Recheck.runBytes cfg inp.program cert = .ok a →
      checkBytesClaimFields inp.program claim a.src a.roots a.object = true →
      StdinReplayAccepted cfg inp claim certText a limits
  | plainRc (cert : Recheck.RcReplay.Cert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.base.table limits)
      (rcArt : Recheck.RcReplay.Artifact) :
      claim.policy = .plainRc →
      Recheck.RcReplay.Cert.ofText certText = .ok cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true →
      Recheck.RcReplay.runUnifiedBytes cfg inp.program cert = .ok rcArt →
      rcArt.toRecheckArtifactBytes cert = .ok a →
      checkBytesClaimFields inp.program claim rcArt.front.src rcArt.roots rcArt.backend.object = true →
      StdinReplayAccepted cfg inp claim certText a limits
  | zeroOpt (cert : Recheck.OptReplay.OptReplayCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.base.table limits)
      (optArt : Recheck.OptReplay.OptArtifact) :
      (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true →
      Recheck.OptReplay.runOptBytes cfg inp.program cert = .ok optArt →
      a = optArt.toRecheckArtifact →
      checkBytesClaimFields inp.program claim optArt.front.src optArt.roots optArt.backend.object = true →
      StdinReplayAccepted cfg inp claim certText a limits
  | plainRcOpt (cert : Recheck.OptReplay.RcOptReplayCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target cert.rc.base.table limits)
      (rcOptArt : Recheck.OptReplay.RcOptArtifact) :
      claim.policy = .plainRc →
      Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert →
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding limits
        cl.records cl.blobs cl.hints.lookup = .ok cl.env →
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true →
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () →
      Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance = true →
      Recheck.OptReplay.runOptRcBytes cfg inp.program cert = .ok rcOptArt →
      a = rcOptArt.toRecheckArtifact →
      checkBytesClaimFields inp.program claim rcOptArt.front.src rcOptArt.roots rcOptArt.backend.object = true →
      StdinReplayAccepted cfg inp claim certText a limits

theorem verifyCertSinglePassBytes_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {a : Recheck.Artifact}
    {limits : Ix.Kernel.Admission.Limits}
    (hsingle : verifyCertSinglePassBytes cfg inp claim certText limits = .ok a) :
    StdinReplayAccepted cfg inp claim certText a limits := by
  unfold verifyCertSinglePassBytes at hsingle
  cases hpol : claim.policy with
  | immortal =>
    simp only [hpol] at hsingle
    cases hopt : OptReplay.isOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at hsingle
      obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨optArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .zeroOpt cert cl optArt (.inl hpol) (except_mapError_ok hcertM)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun rfl
        (requireBool_ok hfldU)
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at hsingle
      obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .immortalZero cert cl (.inl hpol) (except_mapError_ok hcertM)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun
        (requireBool_ok hfldU)
  | zeroRc =>
    simp only [hpol] at hsingle
    cases hopt : OptReplay.isOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at hsingle
      obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨optArt, hrunW, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .zeroOpt cert cl optArt (.inr hpol) (except_mapError_ok hcertM)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU)
        (runOptWithContractsBytes_runOptBytes hrunW) rfl (requireBool_ok hfldU)
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at hsingle
      obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hrunW, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .immortalZero cert cl (.inr hpol) (except_mapError_ok hcertM)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU)
        (runWithContractsBytes_run hrunW) (requireBool_ok hfldU)
  | plainRc =>
    simp only [hpol] at hsingle
    cases hopt : OptReplay.isRcOptCertText certText with
    | true =>
      simp only [hopt, ↓reduceIte] at hsingle
      obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨rcOptArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .plainRcOpt cert cl rcOptArt hpol (except_mapError_ok hcertM)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun rfl
        (requireBool_ok hfldU)
    | false =>
      simp only [hopt, Bool.false_eq_true, ↓reduceIte] at hsingle
      obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨rcArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hto, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .plainRc cert cl rcArt hpol (except_mapError_ok hcertM)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun hto
        (requireBool_ok hfldU)

/-- **End-to-end soundness of `verifyExeBytesStdin`** (Mode `0x01` replay OR Mode `0x02`
envelope, across ALL four certified `--stdin` replay paths: zero-RC/immortal, plain-RC,
zero-RC `--opt`, and plain-RC `--opt`). -/
theorem verifyExeBytesStdin_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe}
    (h : verifyExeBytesStdin exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (a : Recheck.Artifact) (inpExe : X86.Exe.Input)
      (ce : X86.Exe.Bytes.Certified inpExe),
      let selCfg : Recheck.Config := { names := payload.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      v.exeKind = .bytes ∧
      extractTrailer exeBytes = .ok (ce.checked.bytes.size, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      StdinReplayAccepted cfg inp v.claim certText a Src.KernelFront.defaultLimits ∧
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
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨mode, _, h⟩ := except_bind_ok h
  cases hm1 : (mode == modeRecheck) with
  | true =>
    simp only [hm1, ↓reduceIte] at h
    obtain ⟨payload, _, h⟩ := except_bind_ok h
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
    exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, a, inpExe, ce,
      hkind, hext, hclm, hing, henvRoot, hroleAddr,
      verifyCertSinglePassBytes_sound hsingle, hbuild, hchk,
      checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
      (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk⟩
  | false =>
    simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
    cases hm2 : (mode == modeSuccinct) with
    | true =>
      simp only [hm2, ↓reduceIte] at h
      obtain ⟨m02, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨payload, _, h⟩ := except_bind_ok h
      obtain ⟨_, hkindU, h⟩ := except_bind_ok h
      have hkind : payload.exeKind = .bytes := by
        have hk := requireBool_ok hkindU
        cases hk' : payload.exeKind with
        | bytes => rfl
        | plain => rw [hk'] at hk; cases hk
        | machine => rw [hk'] at hk; cases hk
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
      have hclm := optionToExcept_ok hclmE
      obtain ⟨_, _, h⟩ := except_bind_ok h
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
      obtain ⟨_, _, h⟩ := except_bind_ok h
      cases h
      rw [hcoreEq] at hext
      exact ⟨payloadBytes, payload, envBytes, equations, certText, inp, a, inpExe, ce,
        hkind, hext, hclm, hing, henvRoot, hroleAddr,
        verifyCertSinglePassBytes_sound hsingle, hbuild, hchk,
        checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
        (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk⟩
    | false =>
      simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h
      cases h

end IxCC.Exe.Cert
