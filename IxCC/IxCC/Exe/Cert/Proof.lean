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

private theorem except_bind_mapError_eq {ε₁ ε₂ α β : Type} {f : ε₁ → ε₂} {x : Except ε₁ α}
    {g : α → Except ε₂ β} {a : α} (hx : x = .ok a) : (x.mapError f >>= g) = g a := by
  subst hx; rfl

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
    {route : Route} {certText : String}
    (h : verifyProgramAny cfg P c route certText = true) :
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
    {route : Route} {a : Recheck.Artifact} (hpol : claim.policy = .immortal) :
    verifyCertSinglePass cfg inp claim route certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim route certText limits = .ok a := by
  cases route with
  | opt =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .immortal .opt certText limits =
          .ok ⟨cert.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hcert, Functor.map, Except.map]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .immortal .opt certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
        simp only [hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .immortal .opt certText = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hcert, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .immortal .opt certText = .ok optArt.toRecheckArtifact := by
        unfold replayArtifact; simp only []
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrun]; rfl
      have hvp : verifyProgramAny cfg inp.program claim .opt certText = true := by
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
      simp only []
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
      simp only [] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨optArt, hrun, hpure⟩ := except_bind_ok hrep'
      cases hpure
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
        simp only [hcert, Functor.map, Except.map] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
        simp only [hcert] at hrel; exact hrel
      have hass' : (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
        simp only [hcert, hrun] at hass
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
              simp only [ht, ↓reduceIte, hcert, hrun] at hvp ⊢
              exact hvp
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrun,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq (requireBool_eq hfld)]
      rfl
  | plain =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .immortal .plain certText limits =
          .ok ⟨cert.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hcert]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .immortal .plain certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
        simp only [hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .immortal .plain certText = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hcert, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .immortal .plain certText = .ok a := by
        unfold replayArtifact; simp only []
        rw [except_bind_eq hcert]; exact hrun
      have hvp : verifyProgramAny cfg inp.program claim .plain certText = true := by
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
      simp only []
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
      simp only [] at hrep
      obtain ⟨cert, hcert, hrun⟩ := except_bind_ok hrep
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
        simp only [hcert] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
        simp only [hcert] at hrel; exact hrel
      have hass' : (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
        simp only [hcert, hrun] at hass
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
              simp only [ht, ↓reduceIte, hcert, hrun] at hvp ⊢
              exact hvp
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrun,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq (requireBool_eq hfld)]
      rfl
  | rc =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      rw [hpol] at h
      cases h
    · intro h
      unfold verifyCertMultiPass at h
      rw [hpol] at h
      cases h
  | rcOpt =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      rw [hpol] at h
      cases h
    · intro h
      unfold verifyCertMultiPass at h
      rw [hpol] at h
      cases h

private theorem verifyCertSinglePass_zeroRc_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {route : Route} {a : Recheck.Artifact} (hpol : claim.policy = .zeroRc) :
    verifyCertSinglePass cfg inp claim route certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim route certText limits = .ok a := by
  cases route with
  | opt =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .zeroRc .opt certText limits =
          .ok ⟨cert.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hcert, Functor.map, Except.map]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .zeroRc .opt certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance; simp only [hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .zeroRc .opt certText = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hcert, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .zeroRc .opt certText = .ok optArt.toRecheckArtifact := by
        unfold replayArtifact
        simp only []
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunW]
        simp only [hsel, ↓reduceIte]; rfl
      have hvp : verifyProgramAny cfg inp.program claim .opt certText = true := by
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
              simp only [ht, ↓reduceIte, hcert, hrunW] at hfld ⊢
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
      simp only []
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
      simp only [] at hrep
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
          unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
          simp only [hcert, Functor.map, Except.map] at hkf4
          obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
          cases h1
          obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
          exact ⟨cl', hcl'⟩
        obtain ⟨cl', hcl⟩ := hclEx
        have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
          unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
          simp only [hcert] at hrel; exact hrel
        have hass' : (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk = true := by
          unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
          simp only [hcert, hrun] at hass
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
                simp only [ht, ↓reduceIte, hcert, hrunW] at hvp ⊢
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
  | plain =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .zeroRc .plain certText limits =
          .ok ⟨cert.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hcert]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .zeroRc .plain certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
        simp only [hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .zeroRc .plain certText = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hcert, hrun]
        exact hass
      have hrep : replayArtifact cfg inp.program .zeroRc .plain certText = .ok a := by
        unfold replayArtifact
        simp only []
        rw [except_bind_eq hcert, except_bind_eq hrunW]
        simp only [hsel, ↓reduceIte]; rfl
      have hvp : verifyProgramAny cfg inp.program claim .plain certText = true := by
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
      simp only []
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
      simp only [] at hrep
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
          simp only [hcert] at hkf4
          obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
          cases h1
          obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
          exact ⟨cl', hcl'⟩
        obtain ⟨cl', hcl⟩ := hclEx
        have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance = true := by
          unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
          simp only [hcert] at hrel; exact hrel
        have hass' : (Recheck.DefAsserts.checkWithReading inp.kernel.rd art cert).isOk = true := by
          unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
          simp only [hcert, hrun] at hass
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
                simp only [ht, ↓reduceIte, hcert, hrunW] at hvp ⊢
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
  | rc =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      rw [hpol] at h
      cases h
    · intro h
      unfold verifyCertMultiPass at h
      rw [hpol] at h
      cases h
  | rcOpt =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      rw [hpol] at h
      cases h
    · intro h
      unfold verifyCertMultiPass at h
      rw [hpol] at h
      cases h

private theorem verifyCertSinglePass_plainRc_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {route : Route} {a : Recheck.Artifact} (hpol : claim.policy = .plainRc) :
    verifyCertSinglePass cfg inp claim route certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim route certText limits = .ok a := by
  cases route with
  | rcOpt =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .plainRc .rcOpt certText limits =
          .ok ⟨cert.rc.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hcert, Functor.map, Except.map]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .plainRc .rcOpt certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance; simp only [hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .plainRc .rcOpt certText = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hcert, hrunR]
        exact hass
      have hrep : replayArtifact cfg inp.program .plainRc .rcOpt certText = .ok rcOptArt.toRecheckArtifact := by
        unfold replayArtifact; simp only []
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunR]; rfl
      have hvp : verifyProgramAny cfg inp.program claim .rcOpt certText = true := by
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
      simp only []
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
      simp only [] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨rcOptArt, hrunR, hpure⟩ := except_bind_ok hrep'
      cases hpure
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.rc.base.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
        simp only [hcert, Functor.map, Except.map] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
        simp only [hcert] at hrel; exact hrel
      have hass' : (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
        simp only [hcert, hrunR] at hass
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
              simp only [ht, ↓reduceIte, hcert, hrunR] at hvp ⊢
              exact hvp
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrunR,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq (requireBool_eq hfld)]
      rfl
  | rc =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      unfold verifyCertMultiPass
      rw [hpol] at h ⊢
      simp only [] at h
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
      have hkf4 : checkCertSeedClosure inp claim.target .plainRc .rc certText limits =
          .ok ⟨cert.base.table, cl⟩ := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText
        simp only [hcert]
        rw [except_bind_eq rfl, except_bind_eq hcl]; rfl
      have hrel' : checkCertCanonicalRelevance cfg inp .plainRc .rc certText = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance
        simp only [hcert]; exact hrel
      have hass' : checkCertDefAsserts cfg inp .plainRc .rc certText = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts
        simp only [hcert, hrunR]
        exact hass
      have hrep : replayArtifact cfg inp.program .plainRc .rc certText = .ok a := by
        unfold replayArtifact; simp only []
        rw [except_bind_eq (except_mapError_eq hcert), except_bind_eq hrunR]; exact hto
      have hvp : verifyProgramAny cfg inp.program claim .rc certText = true := by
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
      simp only []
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
      simp only [] at hrep
      obtain ⟨cert, hcertM, hrep'⟩ := except_bind_ok hrep
      have hcert := except_mapError_ok hcertM
      obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok hrep'
      have hclEx : ∃ cl', CompileClaim.checkSeedClosure inp claim.target cert.base.table limits = .ok cl' := by
        unfold checkCertSeedClosure tableCertOfText CompileClaim.tableCertOfText at hkf4
        simp only [hcert] at hkf4
        obtain ⟨_, h1, h2⟩ := except_bind_ok hkf4
        cases h1
        obtain ⟨cl', hcl', _⟩ := except_bind_ok h2
        exact ⟨cl', hcl'⟩
      obtain ⟨cl', hcl⟩ := hclEx
      have hrel' : Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance = true := by
        unfold checkCertCanonicalRelevance CompileClaim.checkCertCanonicalRelevance at hrel
        simp only [hcert] at hrel; exact hrel
      have hass' : (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk = true := by
        unfold checkCertDefAsserts CompileClaim.checkCertDefAsserts at hass
        simp only [hcert, hrunR] at hass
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
              simp only [ht, ↓reduceIte, hcert, hrunR] at hvp ⊢
              exact hvp
      rw [except_bind_eq (except_mapError_eq hcert),
        except_bind_eq (except_mapError_eq hcl),
        except_bind_eq (requireBool_eq hrel'),
        except_bind_eq hrunR,
        except_bind_eq (requireBool_eq hass'),
        except_bind_eq hto,
        except_bind_eq (requireBool_eq hfld)]
      rfl
  | plain =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      rw [hpol] at h
      cases h
    · intro h
      unfold verifyCertMultiPass at h
      rw [hpol] at h
      cases h
  | opt =>
    constructor
    · intro h
      unfold verifyCertSinglePass at h
      rw [hpol] at h
      cases h
    · intro h
      unfold verifyCertMultiPass at h
      rw [hpol] at h
      cases h

/-- Exact acceptance equivalence between single-pass certificate verification
(`verifyCertSinglePass`, 1 parse + 1 replay) and the reference five-pass check
(`verifyCertMultiPass`), across both standard and certified `--opt` certificates. -/
theorem verifyCertSinglePass_ok_iff {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {route : Route} {a : Recheck.Artifact} :
    verifyCertSinglePass cfg inp claim route certText limits = .ok a ↔
      verifyCertMultiPass cfg inp claim route certText limits = .ok a := by
  cases hpol : claim.policy with
  | immortal => exact verifyCertSinglePass_immortal_iff hpol
  | zeroRc => exact verifyCertSinglePass_zeroRc_iff hpol
  | plainRc => exact verifyCertSinglePass_plainRc_iff hpol

theorem verifyExePayload_body_sound_at
    {payload : Payload} {claim : CompileClaim} {inp : Recheck.Input}
    {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {a : Recheck.Artifact}
    {expectedCore : ByteArray}
    (hsingle : verifyCertSinglePass (Recheck.Config.forInput { names := payload.rootNames } inp)
      inp claim payload.route certText limits = .ok a)
    (hcore : rebuildExpectedCore a payload.exeKind { stack := payload.stack, region := payload.region } =
      .ok expectedCore) :
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
    ∃ (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp claim.target tc limits),
      checkCertSeedClosure inp claim.target claim.policy payload.route certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program claim payload.route certText = true ∧
      ((claim.policy = .immortal ∨ claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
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
  have hImmRun : (claim.policy = .immortal ∨ claim.policy = .zeroRc) →
      (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok a) ∨
      (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        OptReplay.runOpt (Recheck.Config.forInput { names := payload.rootNames } inp) inp.program cert = .ok optArt ∧
        optArt.toRecheckArtifact = a) := by
    intro hpol
    unfold replayArtifact at ha
    rcases hpol with hp | hp
    · rw [hp] at ha
      cases hr : payload.route with
      | opt =>
        simp only [hr] at ha
        obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
        obtain ⟨optArt, hrun, hpure⟩ := except_bind_ok ha'
        cases hpure
        exact .inr ⟨cert, optArt, except_mapError_ok hcertM, hrun, rfl⟩
      | plain =>
        simp only [hr] at ha
        obtain ⟨cert, hcert, hrun⟩ := except_bind_ok ha
        exact .inl ⟨cert, hcert, hrun⟩
      | rc => simp only [hr] at ha; cases ha
      | rcOpt => simp only [hr] at ha; cases ha
    · rw [hp] at ha
      cases hr : payload.route with
      | opt =>
        simp only [hr] at ha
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
      | plain =>
        simp only [hr] at ha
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
      | rc => simp only [hr] at ha; cases ha
      | rcOpt => simp only [hr] at ha; cases ha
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
    cases hr : payload.route with
    | rcOpt =>
      simp only [hr] at ha
      obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
      obtain ⟨rcOptArt, hrunR, hpure⟩ := except_bind_ok ha'
      cases hpure
      exact .inr ⟨cert, rcOptArt, except_mapError_ok hcertM, hrunR, rfl⟩
    | rc =>
      simp only [hr] at ha
      obtain ⟨cert, hcertM, ha'⟩ := except_bind_ok ha
      obtain ⟨rcArt, hrunR, hto⟩ := except_bind_ok ha'
      exact .inl ⟨cert, rcArt, except_mapError_ok hcertM, hrunR, hto⟩
    | plain => simp only [hr] at ha; cases ha
    | opt => simp only [hr] at ha; cases ha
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
    hImmRun, hRcRun, hPlain, hMachine⟩

/-- Exact replay validity witness for each constructor of `VerifiedReplay`: binds the
returned route-specific artifact directly to its certified replayer without losing
`Recheck.RcReplay.Front`, `OptArtifact`, or `RcOptArtifact`. -/
def TypedReplayValid (cfg : Recheck.Config) (P : Src.Program) (policy : CompilePolicy)
    (route : Route) (certText : String) : VerifiedReplay → Prop
  | .zero cert a =>
      (policy = .immortal ∨ policy = .zeroRc) ∧
      route = .plain ∧
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a
  | .opt cert optArt =>
      (policy = .immortal ∨ policy = .zeroRc) ∧
      route = .opt ∧
      OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      OptReplay.runOpt cfg P cert = .ok optArt
  | .plainRc cert rcArt a =>
      policy = .plainRc ∧
      route = .rc ∧
      Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok rcArt ∧
      rcArt.toRecheckArtifact cert = .ok a
  | .rcOpt cert rcOptArt =>
      policy = .plainRc ∧
      route = .rcOpt ∧
      OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
      OptReplay.runOptRc cfg P cert = .ok rcOptArt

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

/-- Soundness of `verifyCertSinglePassTyped`: implies `verifyCertSinglePass` on the
projected artifact, exact `TypedReplayValid` (including the route the replay ran), and exact
root-0 `abiArity` match. -/
theorem verifyCertSinglePassTyped_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {route : Route} {certText : String}
    {limits : Ix.Kernel.Admission.Limits} {rep : VerifiedReplay}
    (h : verifyCertSinglePassTyped cfg inp claim route certText limits = .ok rep) :
    verifyCertSinglePass cfg inp claim route certText limits = .ok rep.toRecheckArtifact ∧
    TypedReplayValid cfg inp.program claim.policy route certText rep ∧
    (∃ r, rep.toRecheckArtifact.roots.head? = some r ∧ r.params = claim.abiArity) := by
  unfold verifyCertSinglePassTyped at h
  obtain ⟨rc, hdec, hrep⟩ := except_bind_ok h
  clear h
  obtain ⟨hroute, hread⟩ := Recheck.RouteCert.decodeText_ok hdec
  subst hroute
  clear hdec
  have h := hrep
  clear hrep
  unfold replayRouteCert at h
  unfold verifyCertSinglePass
  cases hpol : claim.policy with
  | immortal =>
    rw [hpol] at h
    cases rc with
    | opt cert =>
      simp only [Recheck.RouteCert.route] at h ⊢
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨optArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨.inl rfl, rfl, hread, hrun⟩,
        roots_head_params_of_checkOptImmortal (requireBool_ok hfldU)⟩
      rw [except_bind_mapError_eq hread, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hfldU]; rfl
    | plain cert =>
      simp only [Recheck.RouteCert.route] at h ⊢
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨a, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨.inl rfl, rfl, hread, hrun⟩,
        roots_head_params_of_checkImmortal (requireBool_ok hfldU)⟩
      rw [except_bind_mapError_eq hread, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hfldU]; rfl
    | rc _ => cases h
    | rcOpt _ => cases h
  | zeroRc =>
    rw [hpol] at h
    cases rc with
    | opt cert =>
      simp only [Recheck.RouteCert.route] at h ⊢
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨optArt, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨.inr rfl, rfl, hread,
        (OptReplay.runOptWithContracts_parts hrunW).1⟩,
        roots_head_params_of_checkOptImmortal (requireBool_ok hfldU)⟩
      rw [except_bind_mapError_eq hread, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrunW, except_bind_eq hassU, except_bind_eq hselU,
        except_bind_eq hfldU]; rfl
    | plain cert =>
      simp only [Recheck.RouteCert.route] at h ⊢
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨a, hrunW, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hselU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨.inr rfl, rfl, hread,
        (Recheck.runWithContracts_parts hrunW).1⟩,
        roots_head_params_of_checkImmortal (requireBool_ok hfldU)⟩
      rw [except_bind_mapError_eq hread, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrunW, except_bind_eq hassU, except_bind_eq hselU,
        except_bind_eq hfldU]; rfl
    | rc _ => cases h
    | rcOpt _ => cases h
  | plainRc =>
    rw [hpol] at h
    cases rc with
    | rcOpt cert =>
      simp only [Recheck.RouteCert.route] at h ⊢
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨rcOptArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨rfl, rfl, hread, hrun⟩,
        roots_head_params_of_checkRcOpt (requireBool_ok hfldU)⟩
      rw [except_bind_mapError_eq hread, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hfldU]; rfl
    | rc cert =>
      simp only [Recheck.RouteCert.route] at h ⊢
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, h⟩ := except_bind_ok h
      obtain ⟨_, hrelU, h⟩ := except_bind_ok h
      obtain ⟨rcArt, hrun, h⟩ := except_bind_ok h
      obtain ⟨_, hassU, h⟩ := except_bind_ok h
      obtain ⟨a, hto, h⟩ := except_bind_ok h
      obtain ⟨_, hfldU, h⟩ := except_bind_ok h
      cases h
      refine ⟨?_, ⟨rfl, rfl, hread, hrun, hto⟩,
        roots_head_params_of_checkPlainRc (requireBool_ok hfldU) hto⟩
      rw [except_bind_mapError_eq hread, except_bind_eq hclM, except_bind_eq hrelU,
        except_bind_eq hrun, except_bind_eq hassU, except_bind_eq hto,
        except_bind_eq hfldU]; rfl
    | plain _ => cases h
    | opt _ => cases h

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

/-- What the text readers of `Check.textInputs` produced: the certificate text is the payload's
UTF-8 bytes, and the typed certificate is what that text reads as under the payload's route. -/
theorem _root_.IxCC.Check.textInputs_spec {ev : Check.Envelope} {extEnv? extEq? : Option ByteArray}
    {envBytes : ByteArray} {equations : Lean.Json} {rc : RouteCert}
    (h : Check.textInputs ev extEnv? extEq? = .ok (envBytes, equations, rc)) :
    ∃ certText, String.fromUTF8? ev.payload.certBytes = some certText ∧
      RouteCert.decodeText ev.payload.route certText = .ok rc := by
  unfold Check.textInputs at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨certText, hutf, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨rc', hdec, h⟩ := except_bind_ok h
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
    {envBytes : ByteArray} {equations : Lean.Json} {rc : RouteCert}
    {limits : Ix.Kernel.Admission.Limits} {o : Check.CoreOut}
    (h : Check.core exeBytes ev envBytes equations rc limits = .ok o) :
    let selCfg : Recheck.Config := { names := ev.payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg o.inp
    let a := o.replay.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := ev.payload.stack, region := ev.payload.region }
    rc.route = ev.payload.route ∧
    Recheck.ingress envBytes equations
      (CompileClaim.selectTargetRoots selCfg equations ev.claim.target) limits = .ok o.inp ∧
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
`TypedReplayValid` (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact`) and exact root-0 `abiArity` match.
Stated at any kernel `limits`. -/
theorem verifyExeBytesTyped_sound_at {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe} {rep : VerifiedReplay}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? limits =
      .ok (v, rep)) :
    let a := rep.toRecheckArtifact
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc limits)
      (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      TypedReplayValid cfg inp.program v.claim.policy payload.route certText rep ∧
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
      checkCertSeedClosure inp v.claim.target v.claim.policy payload.route certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program v.claim payload.route certText = true ∧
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
      v.isBigNat = false ∧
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
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, equations, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨⟨verified, rep', inp, expectedCore⟩, ho, h⟩ := except_bind_ok h
  cases h
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨certText, -, hdec⟩ := Check.textInputs_spec hin
  obtain ⟨-, hing, henvRoot, hroleAddr, hrep, -, -, -, -, hcore, hcoreEq, hchk, hv01, hv02⟩ :=
    Check.core_sound ho
  have hsingleT : verifyCertSinglePassTyped
      (Recheck.Config.forInput { names := ev.payload.rootNames } inp)
      inp ev.claim ev.payload.route certText limits = .ok rep' := by
    unfold verifyCertSinglePassTyped; rw [hdec]; exact hrep
  obtain ⟨hsingle, htyped, hparams⟩ := verifyCertSinglePassTyped_sound hsingleT
  obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, hRcRun, hPlain, hMachine⟩ :=
    verifyExePayload_body_sound_at hsingle hcore
  rw [hcoreEq] at hext
  rcases hmodes with ⟨hm, hdecP⟩ | ⟨m02, rt, hm, hm02, hkindEq, hproofEmpty, hdecP, hroleSome⟩
  · have hv := hv01 hm
    simp only at hv
    subst hv
    exact ⟨ev.payloadBytes, ev.payload, envBytes, equations, certText, inp, tc, cl, expectedCore,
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
    exact ⟨ev.payloadBytes, ev.payload, envBytes, equations, certText, inp, tc, cl, expectedCore,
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
`TypedReplayValid` (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact`) and exact root-0 `abiArity` match.
The `defaultLimits` instance of `verifyExeBytesTyped_sound_at`. -/
theorem verifyExeBytesTyped_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : VerifiedExe} {rep : VerifiedReplay}
    (h : verifyExeBytesTyped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits =
      .ok (v, rep)) :
    let a := rep.toRecheckArtifact
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (expectedCore : ByteArray),
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      TypedReplayValid cfg inp.program v.claim.policy payload.route certText rep ∧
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
      checkCertSeedClosure inp v.claim.target v.claim.policy payload.route certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program v.claim payload.route certText = true ∧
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
      v.isBigNat = false ∧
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
    {v : VerifiedExe} {a : Recheck.Artifact}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytesCore exeBytes extEnv? extEq? limits = .ok (v, a)) :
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
      checkCertSeedClosure inp v.claim.target v.claim.policy payload.route certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program v.claim payload.route certText = true ∧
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
      v.isBigNat = false ∧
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
      checkCertSeedClosure inp v.claim.target v.claim.policy payload.route certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program v.claim payload.route certText = true ∧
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
      v.isBigNat = false ∧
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
    {v : VerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : verifyExeBytes exeBytes extEnv? extEq? limits = .ok v) :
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
      checkCertSeedClosure inp v.claim.target v.claim.policy payload.route certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program v.claim payload.route certText = true ∧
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
      v.isBigNat = false ∧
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
      checkCertSeedClosure inp v.claim.target v.claim.policy payload.route certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy payload.route certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy payload.route certText = true ∧
      verifyProgramAny cfg inp.program v.claim payload.route certText = true ∧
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
      v.isBigNat = false ∧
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
    {claim : CompileClaim} {route : Route} {certText : String} {a : Recheck.Artifact}
    {limits : Ix.Kernel.Admission.Limits}
    (hsingle : verifyCertSinglePassBytes cfg inp claim route certText limits = .ok a) :
    StdinReplayAccepted cfg inp claim certText a limits := by
  unfold verifyCertSinglePassBytes at hsingle
  obtain ⟨rc, hdec, hrep⟩ := except_bind_ok hsingle
  clear hsingle
  obtain ⟨hroute, hread⟩ := Recheck.RouteCert.decodeText_ok hdec
  subst hroute
  clear hdec
  have hsingle := hrep
  clear hrep
  unfold replayRouteCertBytes at hsingle
  cases hpol : claim.policy with
  | immortal =>
    simp only [hpol] at hsingle
    cases rc with
    | opt cert =>
      simp only [] at hsingle
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨optArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .zeroOpt cert cl optArt (.inl hpol) (hread)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun rfl
        (requireBool_ok hfldU)
    | plain cert =>
      simp only [] at hsingle
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .immortalZero cert cl (.inl hpol) (hread)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun
        (requireBool_ok hfldU)
    | rc _ => cases hsingle
    | rcOpt _ => cases hsingle
  | zeroRc =>
    simp only [hpol] at hsingle
    cases rc with
    | opt cert =>
      simp only [] at hsingle
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨optArt, hrunW, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .zeroOpt cert cl optArt (.inr hpol) (hread)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU)
        (runOptWithContractsBytes_runOptBytes hrunW) rfl (requireBool_ok hfldU)
    | plain cert =>
      simp only [] at hsingle
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hrunW, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .immortalZero cert cl (.inr hpol) (hread)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU)
        (runWithContractsBytes_run hrunW) (requireBool_ok hfldU)
    | rc _ => cases hsingle
    | rcOpt _ => cases hsingle
  | plainRc =>
    simp only [hpol] at hsingle
    cases rc with
    | rcOpt cert =>
      simp only [] at hsingle
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨rcOptArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .plainRcOpt cert cl rcOptArt hpol (hread)
        cl.accepted cl.tableRestricted cl.modesOk (requireBool_ok hrelU) hrun rfl
        (requireBool_ok hfldU)
    | rc cert =>
      simp only [] at hsingle
      simp only [Recheck.RouteCert.ReadsText] at hread
      obtain ⟨cl, hclM, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hrelU, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨rcArt, hrun, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, _, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨a', hto, hsingle⟩ := except_bind_ok hsingle
      obtain ⟨_, hfldU, hsingle⟩ := except_bind_ok hsingle
      cases hsingle
      exact .plainRc cert cl rcArt hpol (hread)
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
    {envBytes : ByteArray} {equations : Lean.Json} {rc : RouteCert}
    {limits : Ix.Kernel.Admission.Limits} {o : Check.CoreBytesOut}
    (h : Check.coreBytes exeBytes ev envBytes equations rc limits = .ok o) :
    let selCfg : Recheck.Config := { names := ev.payload.rootNames }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg o.inp
    let layout : X86.Exe.Layout := { stack := ev.payload.stack, region := ev.payload.region }
    let core := o.exe.2.checked.bytes
    ev.payload.exeKind = .bytes ∧
    rc.route = ev.payload.route ∧
    Recheck.ingress envBytes equations
      (CompileClaim.selectTargetRoots selCfg equations ev.claim.target) limits = .ok o.inp ∧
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
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, equations, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  cases h
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨certText, -, hdec⟩ := Check.textInputs_spec hin
  obtain ⟨hkind, -, hing, henvRoot, hroleAddr, hrep, hbuild, hcoreEq, hchk, hv01, hv02⟩ :=
    Check.coreBytes_sound ho
  have hsingle : verifyCertSinglePassBytes
      (Recheck.Config.forInput { names := ev.payload.rootNames } o.inp)
      o.inp ev.claim ev.payload.route certText Src.KernelFront.defaultLimits = .ok o.art := by
    unfold verifyCertSinglePassBytes; rw [hdec]; exact hrep
  have hvf : o.verified.claim = ev.claim ∧ o.verified.exeKind = ev.payload.exeKind ∧
      o.verified.layout = { stack := ev.payload.stack, region := ev.payload.region } := by
    rcases hmodes with ⟨hm, -⟩ | ⟨m02, rt, hm, -⟩
    · rw [hv01 hm]; exact ⟨rfl, rfl, rfl⟩
    · rw [(hv02 m02 rt hm).1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hvc, hvk, hvl⟩ := hvf
  rw [hcoreEq] at hext
  rw [hvc, hvk, hvl]
  exact ⟨ev.payloadBytes, ev.payload, envBytes, equations, certText, o.inp, o.art, o.exe.1, o.exe.2,
    hkind, hext, hclm, hing, henvRoot, hroleAddr,
    verifyCertSinglePassBytes_sound hsingle, hbuild, hchk,
    checkTrailer_core_eq hchk, checkTrailer_sled_int3 hchk,
    (checkTrailer_payload_eq hchk).2.2, checkTrailer_flush_eof hchk⟩

end IxCC.Exe.Cert
