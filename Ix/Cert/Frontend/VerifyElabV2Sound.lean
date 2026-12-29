import Ix.Frontend.VerifyElabV2

set_option autoImplicit false

/-! # End-to-End Frontend Elaboration V2 Verification Soundness (`Ix.Cert.Frontend.VerifyElabV2Sound`)

Machine-checked soundness and fail-closed negative-control theorems for the `Ix 0.7` ("Gauss")
provable elaborator verifier (`Ix.Frontend.VerifyElabV2`):

1. **`verifyStandaloneElabV2_sound`**:
   From `verifyStandaloneElabV2 ... = .ok res`, establishes:
   - Exact `ElabClaimV2.decode` with `res.claimDigest = res.claim.commitV2` (retiring
     `FLAG_FULL_COMPILER = 0x10`);
   - Exact 64-byte `B2M16` source binding (`AddressV1.b2m16Pure srcBytes = res.claim.base.sourceAddr`);
   - Pollack Defense 2 (`Sym.validateUtf8SourceSafe = true`);
   - Safe `set_option` allowlist (`validateSourceOptionsV2` + `checkNoBannedAutoImplicitOptionStrict`,
     confirming every source option passes `isAllowlistedSafeOption` and NEVER uses `autoImplicit`,
     `relaxedAutoImplicit`, `debug.*`, `compiler.*`, or `unsafe*`);
   - Authenticated `ImportManifestV2` (`irRoot`, `extRoot`, `visibilityMap`, `pinnedOptions`) +
     `RoleTableV6` (`0xE8 0x0C`) + deterministic Lean 4.37 `VisibilityEnv` (where `seesPrivate = true`
     requires an uninterrupted `import all` chain!);
   - Authenticated Tier-1 `ProofWitnessBundleV2` (`proofWitness?`) restricted strictly to verified
     `Prop`-typed `theorem` / `Prop`-`instance` declarations (NEVER `def`/`abbrev`/`opaque`/
     `inductive`/`structure`/`class`/`axiom`), closed, anti-smuggled, and Defense-5-safe;
   - Strict parsing, Pollack Defenses 1–5, visibility confinement, and exact `IxonLiteV6`
     `ConstantV6` 64-byte `B2M16` parity!
2. **`tier1_proof_irrelevance_sound`** & **`verifyPairedElabV2_e2e_sound`**:
   Composes Tier-1 proof-irrelevant statement certification (`verifyStandaloneElabV2_sound`),
   unconditional `IxCK`/`IxVM` typing linkage (`ClaimV1.checkEnv` / `ClaimV1.check` proving
   `Γ ⊢ e : P` with `assumptions = none`, `bindingAssumed = false`, `literalClass = false`),
   proof irrelevance (`∀ {P : Prop} (p₁ p₂ : P), p₁ = p₂`), visibility confinement, and
   Pollack Defenses 1–5!
3. **Explicit Fail-Closed Negative-Control Theorems:**
   - `verifyElabV2_rejects_proofWitness_on_def` (and generalized `verifyElabV2_rejects_proofWitness_on_non_prop_decl`)
   - `verifyElabV2_rejects_banned_autoImplicit_option`
   - `verifyElabV2_rejects_decideCert_and_ofReduceBool`
   - `verifyElabV2_rejects_private_import_leak`
   - `verifyPairedElabV2_rejects_conditional_assumptions`
   - `verifyPairedElabV2_rejects_bindingAssumed`
4. **Strict `#print axioms` Fences:** verifying strictly `⊆ [propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.Frontend.V2

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.Frontend.Circuit.Wire
open _root_.Ix.IxonV6.RoleTableV6
open _root_.Ix.Frontend.VerifyElabV1
open _root_.Ix.Frontend.VerifyElabV2

/-! ## Section 1: Pure `Except` & Equality Helpers -/

private theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  have h1 : (a.data == b.data) = true := h
  exact ByteArray.ext (eq_of_beq h1)

private theorem addressV1_eq_of_beq {a b : AddressV1} (h : (a == b) = true) : a = b := by
  cases a with
  | mk ha =>
    cases b with
    | mk hb =>
      have h1 : (ha == hb) = true := h
      exact congrArg AddressV1.mk (byteArray_eq_of_beq h1)

private theorem addressV1_beq_self (a : AddressV1) : (a == a) = true := by
  change (a.hash.data == a.hash.data) = true
  exact beq_self_eq_true _

private theorem elabOutputKind_eq_of_beq {a b : Ixon.ElabOutputKind} (h : (a == b) = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹¬ P›

private theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · exact absurd ‹P› h
  · rfl

private theorem except_throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → Except ε β} {r : β}
    (h : (throw e >>= f) = .ok r) : False := by
  cases h

private theorem except_throw_ne_ok {ε β : Type} {e : ε} {r : β}
    (h : (throw e : Except ε β) = .ok r) : False := by
  cases h

/-! ## Section 2: Component Soundness Lemmas -/

/-- Structural specification for `validateProofWitnessesList`. -/
theorem validateProofWitnessesList_sound {ws : List TheoremProofWitnessV2} {seen : List Ix.Name}
    (h : validateProofWitnessesList ws seen = .ok ()) :
    ∀ w ∈ ws,
      w.witnessDigest.hash.size = 64 ∧
      w.witnessDigest = witnessTermDigest w.declName w.levelParams w.proofTerm ∧
      hasLooseBVars w.proofTerm = false ∧
      hasExprMVar w.proofTerm = false ∧
      hasExprLevelMVar w.proofTerm = false ∧
      exprMentionsBannedAxiom w.proofTerm = false := by
  induction ws generalizing seen with
  | nil => intro w hw; cases hw
  | cons w rest ih =>
    unfold validateProofWitnessesList at h
    by_cases hdup : seen.contains w.declName = true
    · rw [ite_true_eq hdup] at h; exact absurd h except_throw_bind_ne_ok
    · rw [ite_false_eq hdup] at h
      by_cases hsz : (w.witnessDigest.hash.size == 64) = true
      · rw [ite_true_eq hsz] at h
        by_cases hdig : (w.witnessDigest == witnessTermDigest w.declName w.levelParams w.proofTerm) = true
        · rw [ite_true_eq hdig] at h
          by_cases hlb : hasLooseBVars w.proofTerm = true
          · rw [ite_true_eq hlb] at h; exact absurd h except_throw_bind_ne_ok
          · rw [ite_false_eq hlb] at h
            by_cases hmv : (hasExprMVar w.proofTerm || hasExprLevelMVar w.proofTerm) = true
            · rw [ite_true_eq hmv] at h; exact absurd h except_throw_bind_ne_ok
            · rw [ite_false_eq hmv] at h
              by_cases hbax : exprMentionsBannedAxiom w.proofTerm = true
              · rw [ite_true_eq hbax] at h; exact absurd h except_throw_bind_ne_ok
              · rw [ite_false_eq hbax] at h
                intro w' hw'
                rcases List.mem_cons.mp hw' with rfl | hmem
                · have hlbF : hasLooseBVars w'.proofTerm = false := Bool.eq_false_iff.mpr hlb
                  have hmvF : (hasExprMVar w'.proofTerm || hasExprLevelMVar w'.proofTerm) = false :=
                    Bool.eq_false_iff.mpr hmv
                  have hmvBoth := Bool.or_eq_false_iff.mp hmvF
                  have hbaxF : exprMentionsBannedAxiom w'.proofTerm = false := Bool.eq_false_iff.mpr hbax
                  exact ⟨eq_of_beq hsz, addressV1_eq_of_beq hdig, hlbF, hmvBoth.1, hmvBoth.2, hbaxF⟩
                · exact ih h w' hmem
        · rw [ite_false_eq hdig] at h; exact absurd h except_throw_bind_ne_ok
      · rw [ite_false_eq hsz] at h; exact absurd h except_throw_bind_ne_ok

/-- Specification established by `validateProofWitnessBundleV2`. -/
def ValidatedProofWitnessBundleSpec (wb : ProofWitnessBundleV2) (expectedDigest : AddressV1) : Prop :=
  wb.witnesses.isEmpty = false ∧
  wb.computeDigest = expectedDigest ∧
  ∀ w ∈ wb.witnesses.toList,
    w.witnessDigest.hash.size = 64 ∧
    w.witnessDigest = witnessTermDigest w.declName w.levelParams w.proofTerm ∧
    hasLooseBVars w.proofTerm = false ∧
    hasExprMVar w.proofTerm = false ∧
    hasExprLevelMVar w.proofTerm = false ∧
    exprMentionsBannedAxiom w.proofTerm = false

theorem validateProofWitnessBundleV2_sound {wb : ProofWitnessBundleV2} {expectedDigest : AddressV1}
    (h : validateProofWitnessBundleV2 wb expectedDigest = .ok ()) :
    ValidatedProofWitnessBundleSpec wb expectedDigest := by
  unfold validateProofWitnessBundleV2 at h
  by_cases hemp : wb.witnesses.isEmpty = true
  · rw [ite_true_eq hemp] at h; exact absurd h except_throw_bind_ne_ok
  · rw [ite_false_eq hemp] at h
    obtain ⟨_, hlist, h1⟩ := except_bind_ok h
    by_cases hdig : (wb.computeDigest == expectedDigest) = true
    · rw [ite_true_eq hdig] at h1
      exact ⟨Bool.eq_false_iff.mpr hemp, addressV1_eq_of_beq hdig,
        validateProofWitnessesList_sound hlist⟩
    · rw [ite_false_eq hdig] at h1; exact absurd h1 except_throw_bind_ne_ok

/-- Specification established by `validateTier1WitnessTargets`. -/
theorem validateTier1WitnessTargetsList_sound {modIdx : ModuleIndex} {ws : List TheoremProofWitnessV2}
    (h : validateTier1WitnessTargetsList modIdx ws = .ok ()) :
    ∀ w ∈ ws,
      ∃ dIdx decl,
        modIdx.declByName.get? w.declName = some dIdx ∧
        modIdx.decls[dIdx]? = some decl ∧
        declKindForbidsProofWitness decl.kind = false ∧
        exprMentionsBannedAxiom w.proofTerm = false := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons w rest ih =>
    unfold validateTier1WitnessTargetsList at h
    cases hget : modIdx.declByName.get? w.declName with
    | none => simp only [hget] at h; exact absurd h except_throw_ne_ok
    | some dIdx =>
      simp only [hget] at h
      cases hdecl : modIdx.decls[dIdx]? with
      | none => simp only [hdecl] at h; exact absurd h except_throw_ne_ok
      | some decl =>
        simp only [hdecl] at h
        by_cases hforb : declKindForbidsProofWitness decl.kind = true
        · rw [ite_true_eq hforb] at h; exact absurd h except_throw_bind_ne_ok
        · rw [ite_false_eq hforb] at h
          let cmd := decl.stx
          by_cases hsafe : ((extractSafetyModifiers (Syntax.getArg cmd 0)).1 ||
                            (extractSafetyModifiers (Syntax.getArg cmd 0)).2) = true
          · rw [ite_true_eq hsafe] at h; exact absurd h except_throw_bind_ne_ok
          · rw [ite_false_eq hsafe] at h
            by_cases hty : (Syntax.isNone (Syntax.getArg cmd 6) ||
                            Syntax.isMissing (Syntax.getArg cmd 6)) = true
            · rw [ite_true_eq hty] at h; exact absurd h except_throw_bind_ne_ok
            · rw [ite_false_eq hty] at h
              by_cases hargs : Syntax.getNumArgs cmd ≥ 9
              · rw [ite_true_eq hargs] at h
                obtain ⟨_, _, h1⟩ := except_bind_ok h
                by_cases hcl : (hasLooseBVars w.proofTerm || hasExprMVar w.proofTerm ||
                                hasExprLevelMVar w.proofTerm) = true
                · rw [ite_true_eq hcl] at h1; exact absurd h1 except_throw_bind_ne_ok
                · rw [ite_false_eq hcl] at h1
                  by_cases hbax : exprMentionsBannedAxiom w.proofTerm = true
                  · rw [ite_true_eq hbax] at h1; exact absurd h1 except_throw_bind_ne_ok
                  · rw [ite_false_eq hbax] at h1
                    intro w' hw'
                    rcases List.mem_cons.mp hw' with rfl | hmem
                    · exact ⟨dIdx, decl, hget, hdecl, Bool.eq_false_iff.mpr hforb,
                        Bool.eq_false_iff.mpr hbax⟩
                    · exact ih h1 w' hmem
              · rw [ite_false_eq hargs] at h; exact absurd h except_throw_bind_ne_ok

theorem validateTier1WitnessTargets_sound {modIdx : ModuleIndex} {wb : ProofWitnessBundleV2}
    (h : validateTier1WitnessTargets modIdx wb = .ok ()) :
    ∀ w ∈ wb.witnesses.toList,
      ∃ dIdx decl,
        modIdx.declByName.get? w.declName = some dIdx ∧
        modIdx.decls[dIdx]? = some decl ∧
        declKindForbidsProofWitness decl.kind = false ∧
        exprMentionsBannedAxiom w.proofTerm = false :=
  validateTier1WitnessTargetsList_sound h

/-- Visibility check soundness for `checkSymInclusionsVisibility`. -/
theorem checkSymInclusionsVisibilityList_sound {visEnv : VisibilityEnv}
    {incs : List VerifiedSymInclusion}
    (h : checkSymInclusionsVisibilityList visEnv incs = .ok ()) :
    ∀ inc ∈ incs, visEnv.canSeeConstName false inc.entry.fullName = true := by
  induction incs with
  | nil => intro inc hmem; cases hmem
  | cons inc rest ih =>
    unfold checkSymInclusionsVisibilityList at h
    by_cases hsee : visEnv.canSeeConstName false inc.entry.fullName = true
    · rw [ite_true_eq hsee] at h
      intro inc' hmem'
      rcases List.mem_cons.mp hmem' with rfl | htail
      · exact hsee
      · exact ih h inc' htail
    · rw [ite_false_eq hsee] at h; exact absurd h except_throw_bind_ne_ok

theorem checkSymInclusionsVisibility_sound {visEnv : VisibilityEnv}
    {incs : Array VerifiedSymInclusion}
    (h : checkSymInclusionsVisibility visEnv incs = .ok ()) :
    ∀ inc ∈ incs.toList, visEnv.canSeeConstName false inc.entry.fullName = true :=
  checkSymInclusionsVisibilityList_sound h

/-- Soundness for `checkRealizationsList`. -/
theorem checkRealizationsList_sound {visEnv : VisibilityEnv}
    {reqs : List VisibilityEnv.RealizeRequest}
    (h : checkRealizationsList visEnv reqs = .ok ()) :
    ∀ req ∈ reqs, ∃ e, visEnv.checkRealizeConst req = .ok e := by
  induction reqs with
  | nil => intro req hmem; cases hmem
  | cons req rest ih =>
    unfold checkRealizationsList at h
    obtain ⟨e, he, hrest⟩ := except_bind_ok h
    intro req' hmem'
    rcases List.mem_cons.mp hmem' with rfl | htail
    · exact ⟨e, he⟩
    · exact ih hrest req' htail

/-- Safe `set_option` scanner soundness: EVERY scanned option passed `validateSafeOptionEntry`,
    and NO banned option (`autoImplicit`, `relaxedAutoImplicit`, `debug.*`, `compiler.*`,
    `unsafe*`) can pass `scanAndValidateTokensOptions`! -/
theorem scanAndValidateTokensOptions_sound
    {toks : List String} {revAcc opts : List (String × OptionVal)}
    (hacc : ∀ kv ∈ revAcc, isAllowlistedSafeOption kv.1 = true ∧ isExplicitlyBannedOption kv.1 = false)
    (h : scanAndValidateTokensOptions toks revAcc = .ok opts) :
    ∀ kv ∈ opts, isAllowlistedSafeOption kv.1 = true ∧ isExplicitlyBannedOption kv.1 = false := by
  match toks with
  | [] =>
    unfold scanAndValidateTokensOptions at h
    injection h with heq
    subst heq
    intro kv hkv
    exact hacc kv (List.mem_reverse.mp hkv)
  | tok :: rest =>
    unfold scanAndValidateTokensOptions at h
    by_cases hso : (tok == "set_option") = true
    · rw [ite_true_eq hso] at h
      cases rest with
      | nil => exact absurd h except_throw_ne_ok
      | cons key rest1 =>
        cases rest1 with
        | nil => exact absurd h except_throw_ne_ok
        | cons valTok rest2 =>
          dsimp only at h
          obtain ⟨optVal, _, h1⟩ := except_bind_ok h
          obtain ⟨_, hval, h2⟩ := except_bind_ok h1
          have hbanF : isExplicitlyBannedOption key = false := by
            cases hb : isExplicitlyBannedOption key with
            | false => rfl
            | true =>
              obtain ⟨err, herr⟩ := validateSafeOptionEntry_rejects_banned (val := optVal) hb
              rw [herr] at hval; cases hval
          have hallowT : isAllowlistedSafeOption key = true := by
            unfold validateSafeOptionEntry at hval
            by_cases hutf : Sym.validateUtf8SourceSafe (Sym.ofString key) = true
            · rw [ite_true_eq hutf] at hval
              rw [hbanF] at hval
              dsimp only at hval
              by_cases ha : isAllowlistedSafeOption key = true
              · exact ha
              · rw [ite_false_eq ha] at hval
                exact absurd hval except_throw_bind_ne_ok
            · rw [ite_false_eq hutf] at hval
              exact absurd hval except_throw_bind_ne_ok
          apply scanAndValidateTokensOptions_sound _ h2
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hprev
          · exact ⟨hallowT, hbanF⟩
          · exact hacc kv hprev
    · rw [ite_false_eq hso] at h
      exact scanAndValidateTokensOptions_sound hacc h
termination_by toks.length

/-- Fail-closed token-level rejection: if `"set_option"` followed by a banned key `key`
    (`isExplicitlyBannedOption key = true`, e.g. `"autoImplicit"` or `"relaxedAutoImplicit"`)
    appears anywhere as a prefix (`"set_option" :: key :: tail`), `scanAndValidateTokensOptions`
    NEVER succeeds! -/
theorem scanAndValidateTokensOptions_rejects_prefix_banned
    {key : String} {tail : List String} {revAcc : List (String × OptionVal)} {opts : List (String × OptionVal)}
    (hb : isExplicitlyBannedOption key = true) :
    scanAndValidateTokensOptions ("set_option" :: key :: tail) revAcc ≠ .ok opts := by
  intro h
  unfold scanAndValidateTokensOptions at h
  have hso : (("set_option" : String) == "set_option") = true := by decide
  rw [ite_true_eq hso] at h
  cases tail with
  | nil => exact absurd h except_throw_ne_ok
  | cons valTok rest2 =>
    dsimp only at h
    obtain ⟨optVal, _, h1⟩ := except_bind_ok h
    obtain ⟨_, hval, _⟩ := except_bind_ok h1
    obtain ⟨err, herr⟩ := validateSafeOptionEntry_rejects_banned (val := optVal) hb
    rw [herr] at hval
    cases hval

/-- Generalized fail-closed rejection anywhere inside a token stream (provided no earlier
    `"set_option"` consumes `"set_option"` as a key/value, i.e. split at a non-`set_option`
    prefix `pfx` containing no `"set_option"` tokens!). -/
theorem scanAndValidateTokensOptions_rejects_anywhere_banned
    {pfx : List String} {key : String} {tail : List String}
    {revAcc opts : List (String × OptionVal)}
    (hpfx : ∀ t ∈ pfx, (t == "set_option") = false)
    (hb : isExplicitlyBannedOption key = true) :
    scanAndValidateTokensOptions (pfx ++ "set_option" :: key :: tail) revAcc ≠ .ok opts := by
  induction pfx generalizing revAcc with
  | nil =>
    simpa using scanAndValidateTokensOptions_rejects_prefix_banned (tail := tail) (revAcc := revAcc) hb
  | cons t rest ih =>
    intro h
    simp only [List.cons_append] at h
    unfold scanAndValidateTokensOptions at h
    have ht : (t == "set_option") = false := hpfx t List.mem_cons_self
    have htNot : ¬ ((t == "set_option") = true) := by rw [ht]; decide
    rw [ite_false_eq htNot] at h
    exact ih (fun x hx => hpfx x (List.mem_cons_of_mem _ hx)) h

/-- Specification established by `validateSourceOptionsV2`. -/
theorem validateSourceOptionsV2_sound {srcText : String} {opts : List (String × OptionVal)}
    (h : validateSourceOptionsV2 srcText = .ok opts) :
    checkNoBannedAutoImplicitOptionStrict srcText = .ok () ∧
    scanAndValidateTokensOptions (splitWhitespaceTokens (stripLeanComments srcText)) [] = .ok opts ∧
    ∀ kv ∈ opts, isAllowlistedSafeOption kv.1 = true ∧ isExplicitlyBannedOption kv.1 = false := by
  unfold validateSourceOptionsV2 at h
  obtain ⟨_, hnoAuto, hscan⟩ := except_bind_ok h
  exact ⟨hnoAuto, hscan, scanAndValidateTokensOptions_sound (fun _ hm => by cases hm) hscan⟩

/-- Structural & visibility specification established by `validateImportBundleV2`. -/
def ValidatedImportBundleV2Spec (bundle : ImportBundleV2) (expectedImportsAddr : AddressV1)
    (currModule : String) (isModuleFile : Bool) (directEdges : List ImportEdge)
    (v : ValidatedImportsV2) : Prop :=
  validateRoleTableV6Bytes bundle.roleTableBytes = .ok (v.roleTable, v.roleTableDigest) ∧
  v.roleTableDigest = bundle.manifest.base.roleTableDigest ∧
  validateManifestV2 bundle.manifest expectedImportsAddr = .ok () ∧
  verifyAndReconstructParserEnv bundle.parserSpec bundle.manifest.base.parserEnvRoot = .ok v.parserEnv ∧
  checkDefense3WitnessedTcCoe bundle.manifest.base bundle.tcWitnesses = .ok () ∧
  v.visibilityEnv = buildVisibilityEnvV2 currModule isModuleFile directEdges bundle ∧
  (∀ inc ∈ bundle.symInclusions.toList, v.visibilityEnv.canSeeConstName false inc.entry.fullName = true) ∧
  (∀ req ∈ bundle.realizations.toList, ∃ e, v.visibilityEnv.checkRealizeConst req = .ok e) ∧
  reconstructBaseEnvFromInclusions bundle.manifest.base bundle.symInclusions =
    .ok (v.baseEnv, v.knownNames, v.importedTcNames)

theorem validateImportBundleV2_sound {bundle : ImportBundleV2} {expectedImportsAddr : AddressV1}
    {currModule : String} {isModuleFile : Bool} {directEdges : List ImportEdge}
    {v : ValidatedImportsV2}
    (h : validateImportBundleV2 bundle expectedImportsAddr currModule isModuleFile directEdges = .ok v) :
    ValidatedImportBundleV2Spec bundle expectedImportsAddr currModule isModuleFile directEdges v := by
  unfold validateImportBundleV2 at h
  obtain ⟨⟨rt, rtDig⟩, hrt, h1⟩ := except_bind_ok h
  dsimp only at h1
  by_cases hdig : (rtDig == bundle.manifest.base.roleTableDigest) = true
  · rw [ite_true_eq hdig] at h1
    obtain ⟨_, hman, h2⟩ := except_bind_ok h1
    obtain ⟨penv, hpenv, h3⟩ := except_bind_ok h2
    obtain ⟨_, htc, h4⟩ := except_bind_ok h3
    obtain ⟨_, hvis, h5⟩ := except_bind_ok h4
    obtain ⟨_, hreal, h6⟩ := except_bind_ok h5
    obtain ⟨⟨benv, kn, itc⟩, hrec, h7⟩ := except_bind_ok h6
    cases h7
    exact ⟨hrt, addressV1_eq_of_beq hdig, hman, hpenv, htc, rfl,
      checkSymInclusionsVisibility_sound hvis,
      checkRealizationsList_sound hreal, hrec⟩
  · rw [ite_false_eq hdig] at h1
    exact absurd h1 except_throw_bind_ne_ok

theorem checkPostElabDefensesV2_sound
    {elabEnv : IxElabEnv} {modStx : Stx} {modIdx : ModuleIndex}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {importBundle? : Option ImportBundleV2} {importedTcNames : NameSet}
    {visEnv : VisibilityEnv}
    (h : checkPostElabDefensesV2 elabEnv modStx modIdx surfaceMatches
           importBundle? importedTcNames visEnv = .ok ()) :
    checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
    checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
    checkElaboratedEnvVisibility elabEnv modIdx visEnv = .ok () := by
  unfold checkPostElabDefensesV2 at h
  obtain ⟨_, hd4, h1⟩ := except_bind_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  cases importBundle? with
  | none =>
    dsimp only at h2
    obtain ⟨_, hd5, hvis⟩ := except_bind_ok h2
    exact ⟨hd4, hd5, hvis⟩
  | some bundle =>
    dsimp only at h2
    obtain ⟨_, _, h3⟩ := except_bind_ok h2
    obtain ⟨_, hd5, hvis⟩ := except_bind_ok h3
    exact ⟨hd4, hd5, hvis⟩

/-! ## Section 3: Standalone `verifyStandaloneElabV2_sound` -/

/-- Full structural, cryptographic, visibility, safe-option, Tier-1 `Prop`-only statement
    certification, and Pollack Defenses 1–5 specification established by `verifyStandaloneElabV2`. -/
def StandaloneElabV2Spec
    (claimBytes srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV2)
    (proofWitnessBundle? : Option ProofWitnessBundleV2)
    (targetConstName? : Option Ix.Name)
    (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (res : VerifiedElabV2) : Prop :=
  let srcSym := Sym.ofUInt8List srcBytes.data.toList
  let srcText := Sym.toString srcSym
  ElabClaimV2.decode claimBytes = .ok res.claim ∧
  AddressV1.b2m16Pure srcBytes = res.claim.base.sourceAddr ∧
  Sym.validateUtf8SourceSafe srcSym = true ∧
  res.claimDigest = res.claim.commitV2 ∧
  res.outputAddr = res.claim.base.outputAddr ∧
  res.importsAddr? = res.claim.base.importsAddr ∧
  res.proofWitnessAddr? = res.claim.proofWitness? ∧
  (∃ dirs,
    extractV2SourceDirectives srcText = .ok dirs ∧
    validateSourceOptionsV2 srcText = .ok dirs.sourceOptions ∧
    checkNoBannedAutoImplicitOptionStrict srcText = .ok () ∧
    res.appliedOptions = dirs.sourceOptions ∧
    (∀ kv ∈ dirs.sourceOptions, isAllowlistedSafeOption kv.1 = true ∧ isExplicitlyBannedOption kv.1 = false) ∧
    (res.claim.base.importsAddr = none → importBundle? = none ∧ res.roleTableDigest? = none) ∧
    (∀ expImp, res.claim.base.importsAddr = some expImp →
      ∃ bundle v,
        importBundle? = some bundle ∧
        checkOptionsAgainstPinned dirs.sourceOptions bundle.manifest.pinnedOptions = .ok () ∧
        validateImportBundleV2 bundle expImp res.claim.moduleName dirs.isModuleFile dirs.importEdges = .ok v ∧
        ValidatedImportBundleV2Spec bundle expImp res.claim.moduleName dirs.isModuleFile dirs.importEdges v ∧
        res.roleTableDigest? = some v.roleTableDigest) ∧
    (res.claim.proofWitness? = none → proofWitnessBundle? = none) ∧
    (∀ expWit, res.claim.proofWitness? = some expWit →
      ∃ wb,
        proofWitnessBundle? = some wb ∧
        validateProofWitnessBundleV2 wb expWit = .ok () ∧
        ValidatedProofWitnessBundleSpec wb expWit) ∧
    (∃ (roleTable? : Option RoleTableV6) (parserEnv : IxParserEnv) (baseEnv : IxElabEnv)
       (visEnv : VisibilityEnv) (modStx : Stx) (parsedEnv : IxParserEnv) (modIdx : ModuleIndex),
      parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) parserEnv = .ok (modStx, parsedEnv) ∧
      (∀ expStx, res.claim.base.syntaxAddr = some expStx → syntaxAddrV1 modStx = expStx) ∧
      buildModuleIndex modStx = .ok modIdx ∧
      (∀ wb, proofWitnessBundle? = some wb →
        validateTier1WitnessTargets modIdx wb = .ok () ∧
        ∀ w ∈ wb.witnesses.toList,
          ∃ dIdx decl,
            modIdx.declByName.get? w.declName = some dIdx ∧
            modIdx.decls[dIdx]? = some decl ∧
            declKindForbidsProofWitness decl.kind = false ∧
            exprMentionsBannedAxiom w.proofTerm = false) ∧
      (match res.claim.base.kind with
       | .parseOnly =>
         res.claim.base.seedPrelude = false ∧
         res.claim.base.syntaxAddr = none ∧
         res.claim.base.exportsAddr = none ∧
         res.claim.proofWitness? = none ∧
         syntaxAddrV1 modStx = res.outputAddr ∧
         res.constantCount = 0
       | .alphaEnv =>
         ∃ elabEnv,
           elabModuleWithTier1Witnesses modStx baseEnv res.claim.base.seedPrelude proofWitnessBundle? =
             .ok (elabEnv, res.certifiedTheorems) ∧
           checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
           checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
           checkElaboratedEnvVisibility elabEnv modIdx visEnv = .ok () ∧
           alphaEnvAddrV1 elabEnv = .ok res.outputAddr ∧
           res.constantCount = elabEnv.constOrder.length
       | .ixonEnv =>
         ∃ elabEnv liteV6,
           elabModuleWithTier1Witnesses modStx baseEnv res.claim.base.seedPrelude proofWitnessBundle? =
             .ok (elabEnv, res.certifiedTheorems) ∧
           checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
           checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
           checkElaboratedEnvVisibility elabEnv modIdx visEnv = .ok () ∧
           compileClosedEnvV6 elabEnv roleTable? adviceMap = .ok liteV6 ∧
           canonicalMerkleRootV6 liteV6 = some res.outputAddr ∧
           res.constantCount = liteV6.consts.size
       | .singleConst =>
         res.claim.base.exportsAddr = none ∧
         ∃ targetName elabEnv liteV6 targetAddr64,
           targetConstName? = some targetName ∧
           modIdx.declByName.contains targetName = true ∧
           elabModuleWithTier1Witnesses modStx baseEnv res.claim.base.seedPrelude proofWitnessBundle? =
             .ok (elabEnv, res.certifiedTheorems) ∧
           checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
           checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
           checkElaboratedEnvVisibility elabEnv modIdx visEnv = .ok () ∧
           compileClosedEnvV6 elabEnv roleTable? adviceMap = .ok liteV6 ∧
           liteV6.named.get? targetName = some targetAddr64 ∧
           liteV6.claimable.contains targetAddr64 = true ∧
           addrV1Of64 targetAddr64 = res.outputAddr ∧
           res.constantCount = liteV6.consts.size)))

private theorem extractV2SourceDirectives_valOpts {srcText : String} {dirs : V2SourceDirectives}
    (h : extractV2SourceDirectives srcText = .ok dirs) :
    validateSourceOptionsV2 srcText = .ok dirs.sourceOptions := by
  unfold extractV2SourceDirectives at h
  obtain ⟨opts, hopts, h1⟩ := except_bind_ok h
  obtain ⟨⟨_, _, _⟩, _, hpure⟩ := except_bind_ok h1
  injection hpure with heq
  rw [← heq]
  exact hopts

private theorem resolveImportsV2_sound {ec : ElabClaimV2} {dirs : V2SourceDirectives}
    {importBundle? : Option ImportBundleV2} {imp : ResolvedImportsV2}
    (h : resolveImportsV2 ec dirs importBundle? = .ok imp) :
    (ec.base.importsAddr = none → importBundle? = none ∧ imp.roleTableDigest? = none) ∧
    (∀ expImp, ec.base.importsAddr = some expImp →
      ∃ bundle v,
        importBundle? = some bundle ∧
        checkOptionsAgainstPinned dirs.sourceOptions bundle.manifest.pinnedOptions = .ok () ∧
        validateImportBundleV2 bundle expImp ec.moduleName dirs.isModuleFile dirs.importEdges = .ok v ∧
        ValidatedImportBundleV2Spec bundle expImp ec.moduleName dirs.isModuleFile dirs.importEdges v ∧
        imp.roleTableDigest? = some v.roleTableDigest) := by
  unfold resolveImportsV2 at h
  constructor
  · intro hnone
    rw [hnone] at h
    cases hb : importBundle? with
    | some _ => rw [hb] at h; exact absurd h except_throw_ne_ok
    | none =>
      rw [hb] at h
      injection h with hEq
      subst hEq
      exact ⟨rfl, rfl⟩
  · intro expImp hsome
    rw [hsome] at h
    cases hb : importBundle? with
    | none => rw [hb] at h; exact absurd h except_throw_ne_ok
    | some bundle =>
      rw [hb] at h
      obtain ⟨_, hpin, h1⟩ := except_bind_ok h
      obtain ⟨v, hv, h2⟩ := except_bind_ok h1
      injection h2 with hEq
      subst hEq
      exact ⟨bundle, v, rfl, hpin, hv, validateImportBundleV2_sound hv, rfl⟩

private theorem resolveProofWitnessV2_sound {ec : ElabClaimV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    (h : resolveProofWitnessV2 ec proofWitnessBundle? = .ok ()) :
    (ec.proofWitness? = none → proofWitnessBundle? = none) ∧
    (∀ expWit, ec.proofWitness? = some expWit →
      ∃ wb,
        proofWitnessBundle? = some wb ∧
        validateProofWitnessBundleV2 wb expWit = .ok () ∧
        ValidatedProofWitnessBundleSpec wb expWit) := by
  unfold resolveProofWitnessV2 at h
  constructor
  · intro hnone
    rw [hnone] at h
    cases hwb : proofWitnessBundle? with
    | none => rfl
    | some _ => rw [hwb] at h; exact absurd h except_throw_ne_ok
  · intro expWit hsome
    rw [hsome] at h
    cases hwb : proofWitnessBundle? with
    | none => rw [hwb] at h; exact absurd h except_throw_ne_ok
    | some wb =>
      rw [hwb] at h
      exact ⟨wb, rfl, h, validateProofWitnessBundleV2_sound h⟩

private theorem checkOptSyntaxAddrV2_sound {syntaxAddr? : Option AddressV1} {actual : AddressV1}
    (h : checkOptSyntaxAddrV2 syntaxAddr? actual = .ok ()) :
    ∀ expStx, syntaxAddr? = some expStx → actual = expStx := by
  intro expStx hsome
  unfold checkOptSyntaxAddrV2 at h
  rw [hsome] at h
  dsimp only at h
  by_cases he : (actual == expStx) = true
  · exact addressV1_eq_of_beq he
  · rw [ite_false_eq he] at h; exact absurd h except_throw_ne_ok

private theorem checkOptTier1TargetsV2_sound {modIdx : ModuleIndex}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    (h : checkOptTier1TargetsV2 modIdx proofWitnessBundle? = .ok ()) :
    ∀ wb, proofWitnessBundle? = some wb →
      validateTier1WitnessTargets modIdx wb = .ok () ∧
      ∀ w ∈ wb.witnesses.toList,
        ∃ dIdx decl,
          modIdx.declByName.get? w.declName = some dIdx ∧
          modIdx.decls[dIdx]? = some decl ∧
          declKindForbidsProofWitness decl.kind = false ∧
          exprMentionsBannedAxiom w.proofTerm = false := by
  intro wb hwb
  unfold checkOptTier1TargetsV2 at h
  rw [hwb] at h
  exact ⟨h, validateTier1WitnessTargets_sound h⟩

set_option maxHeartbeats 400000 in
/-- **Main Standalone Soundness Theorem (`verifyStandaloneElabV2_sound`):**
    Acceptance by `verifyStandaloneElabV2` guarantees exact `ElabClaimV2` decoding,
    64B `B2M16` source binding, Defense 2 UTF-8 safety, safe `set_option` allowlist,
    authenticated `ImportManifestV2` + `RoleTableV6` + Lean 4.37 `VisibilityEnv`,
    Tier-1 `Prop`-only proof-witness validation (rejecting non-`Prop` decls and banned axioms),
    strict parsing, Defenses 1–5, visibility confinement, and exact `IxonLiteV6` parity. -/
theorem verifyStandaloneElabV2_sound
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    (h : verifyStandaloneElabV2 claimBytes srcBytes importBundle? proofWitnessBundle?
           targetConstName? surfaceMatches adviceMap = .ok res) :
    StandaloneElabV2Spec claimBytes srcBytes importBundle? proofWitnessBundle?
      targetConstName? adviceMap res := by
  unfold verifyStandaloneElabV2 at h
  obtain ⟨ec, hdec, h1⟩ := except_bind_ok h
  by_cases hsrc : (AddressV1.b2m16Pure srcBytes == ec.base.sourceAddr) = true
  · rw [ite_true_eq hsrc] at h1
    by_cases hutf8 : Sym.validateUtf8SourceSafe (Sym.ofUInt8List srcBytes.data.toList) = true
    · rw [ite_true_eq hutf8] at h1
      obtain ⟨dirs, hdirs, h2⟩ := except_bind_ok h1
      have hvalOpts := extractV2SourceDirectives_valOpts hdirs
      have ⟨hnoAuto, _, hsafeOpts⟩ := validateSourceOptionsV2_sound hvalOpts
      have hsrcEq : AddressV1.b2m16Pure srcBytes = ec.base.sourceAddr := addressV1_eq_of_beq hsrc
      obtain ⟨imp, hImpBlock, h3⟩ := except_bind_ok h2
      have ⟨hImpNone, hImpSome⟩ := resolveImportsV2_sound hImpBlock
      obtain ⟨_, hWitBlock, h4⟩ := except_bind_ok h3
      have ⟨hWitNone, hWitSome⟩ := resolveProofWitnessV2_sound hWitBlock
      obtain ⟨⟨modStx, parsedEnv⟩, hparse, h5⟩ := except_bind_ok h4
      obtain ⟨_, _, h6⟩ := except_bind_ok h5
      obtain ⟨_, hStxBlock, h7⟩ := except_bind_ok h6
      have hStxEq := checkOptSyntaxAddrV2_sound hStxBlock
      obtain ⟨modIdx, hidx, h8⟩ := except_bind_ok h7
      obtain ⟨_, hTgtBlock, h9⟩ := except_bind_ok h8
      have hTgtValid := checkOptTier1TargetsV2_sound hTgtBlock
      clear h h1 h2 h3 h4 h5 h6 h7 h8 hImpBlock hWitBlock hStxBlock hTgtBlock
      cases hkind : ec.base.kind with
      | parseOnly =>
        rw [hkind] at h9
        dsimp only at h9
        by_cases hbad : (ec.base.seedPrelude || ec.base.syntaxAddr.isSome ||
                         ec.base.exportsAddr.isSome || ec.proofWitness?.isSome) = true
        · rw [ite_true_eq hbad] at h9; exact absurd h9 except_throw_bind_ne_ok
        · rw [ite_false_eq hbad] at h9
          by_cases hout : (syntaxAddrV1 modStx == ec.base.outputAddr) = true
          · rw [ite_true_eq hout] at h9
            cases h9
            have hflags : ec.base.seedPrelude = false ∧ ec.base.syntaxAddr = none ∧
                          ec.base.exportsAddr = none ∧ ec.proofWitness? = none := by
              cases hsp : ec.base.seedPrelude <;> cases hsa : ec.base.syntaxAddr <;>
              cases hea : ec.base.exportsAddr <;> cases hpw : ec.proofWitness? <;>
                simp [hsp, hsa, hea, hpw] at hbad ⊢
            have houtEq : syntaxAddrV1 modStx = ec.base.outputAddr := addressV1_eq_of_beq hout
            refine ⟨hdec, hsrcEq, hutf8, rfl, houtEq, rfl, rfl, dirs,
              hdirs, hvalOpts, hnoAuto, rfl, hsafeOpts, hImpNone, hImpSome, hWitNone, hWitSome,
              imp.roleTable?, imp.parserEnv, imp.baseEnv, imp.visEnv, modStx, parsedEnv, modIdx,
              hparse, hStxEq, hidx, hTgtValid, ?_⟩
            rw [hkind]
            exact ⟨hflags.1, hflags.2.1, hflags.2.2.1, hflags.2.2.2, rfl, rfl⟩
          · rw [ite_false_eq hout] at h9; exact absurd h9 except_throw_bind_ne_ok
      | alphaEnv =>
        rw [hkind] at h9
        dsimp only at h9
        obtain ⟨⟨elabEnv, certThms⟩, helab, h10⟩ := except_bind_ok h9
        obtain ⟨_, hdef, h11⟩ := except_bind_ok h10
        obtain ⟨actualOut, halpha, h12⟩ := except_bind_ok h11
        by_cases hout : (actualOut == ec.base.outputAddr) = true
        · rw [ite_true_eq hout] at h12
          cases h12
          have ⟨hd4, hd5, hvis⟩ := checkPostElabDefensesV2_sound hdef
          have houtEq : actualOut = ec.base.outputAddr := addressV1_eq_of_beq hout
          refine ⟨hdec, hsrcEq, hutf8, rfl, houtEq, rfl, rfl, dirs,
            hdirs, hvalOpts, hnoAuto, rfl, hsafeOpts, hImpNone, hImpSome, hWitNone, hWitSome,
            imp.roleTable?, imp.parserEnv, imp.baseEnv, imp.visEnv, modStx, parsedEnv, modIdx,
            hparse, hStxEq, hidx, hTgtValid, ?_⟩
          rw [hkind]
          exact ⟨elabEnv, helab, hd4, hd5, hvis, halpha, rfl⟩
        · rw [ite_false_eq hout] at h12; exact absurd h12 except_throw_bind_ne_ok
      | ixonEnv =>
        rw [hkind] at h9
        dsimp only at h9
        obtain ⟨⟨elabEnv, certThms⟩, helab, h10⟩ := except_bind_ok h9
        obtain ⟨_, hdef, h11⟩ := except_bind_ok h10
        obtain ⟨liteV6, hcomp, h12⟩ := except_bind_ok h11
        cases hroot : canonicalMerkleRootV6 liteV6 with
        | none => simp only [hroot] at h12; exact absurd h12 except_throw_ne_ok
        | some rootAddr =>
          simp only [hroot] at h12
          by_cases hout : (rootAddr == ec.base.outputAddr) = true
          · rw [ite_true_eq hout] at h12
            cases h12
            have ⟨hd4, hd5, hvis⟩ := checkPostElabDefensesV2_sound hdef
            have houtEq : rootAddr = ec.base.outputAddr := addressV1_eq_of_beq hout
            refine ⟨hdec, hsrcEq, hutf8, rfl, houtEq, rfl, rfl, dirs,
              hdirs, hvalOpts, hnoAuto, rfl, hsafeOpts, hImpNone, hImpSome, hWitNone, hWitSome,
              imp.roleTable?, imp.parserEnv, imp.baseEnv, imp.visEnv, modStx, parsedEnv, modIdx,
              hparse, hStxEq, hidx, hTgtValid, ?_⟩
            rw [hkind]
            exact ⟨elabEnv, liteV6, helab, hd4, hd5, hvis, hcomp, hroot, rfl⟩
          · rw [ite_false_eq hout] at h12; exact absurd h12 except_throw_bind_ne_ok
      | singleConst =>
        rw [hkind] at h9
        dsimp only at h9
        cases hexp : ec.base.exportsAddr with
        | some _ =>
          simp only [hexp, Option.isSome_some, ite_true] at h9
          exact absurd h9 except_throw_bind_ne_ok
        | none =>
          simp only [hexp, Option.isSome_none, Bool.false_eq_true, ite_false] at h9
          cases htn : targetConstName? with
          | none => simp only [htn] at h9; exact absurd h9 except_throw_ne_ok
          | some targetName =>
            simp only [htn] at h9
            by_cases hdecl : modIdx.declByName.contains targetName = true
            · rw [ite_true_eq hdecl] at h9
              obtain ⟨⟨elabEnv, certThms⟩, helab, h10⟩ := except_bind_ok h9
              obtain ⟨_, hdef, h11⟩ := except_bind_ok h10
              obtain ⟨liteV6, hcomp, h12⟩ := except_bind_ok h11
              cases hnamed : liteV6.named.get? targetName with
              | none => simp only [hnamed] at h12; exact absurd h12 except_throw_ne_ok
              | some targetAddr64 =>
                simp only [hnamed] at h12
                by_cases hclm : liteV6.claimable.contains targetAddr64 = true
                · rw [ite_true_eq hclm] at h12
                  by_cases hout : (addrV1Of64 targetAddr64 == ec.base.outputAddr) = true
                  · rw [ite_true_eq hout] at h12
                    cases h12
                    have ⟨hd4, hd5, hvis⟩ := checkPostElabDefensesV2_sound hdef
                    have houtEq : addrV1Of64 targetAddr64 = ec.base.outputAddr := addressV1_eq_of_beq hout
                    refine ⟨hdec, hsrcEq, hutf8, rfl, houtEq, rfl, rfl, dirs,
                      hdirs, hvalOpts, hnoAuto, rfl, hsafeOpts, hImpNone, hImpSome, hWitNone, hWitSome,
                      imp.roleTable?, imp.parserEnv, imp.baseEnv, imp.visEnv, modStx, parsedEnv, modIdx,
                      hparse, hStxEq, hidx, hTgtValid, ?_⟩
                    rw [hkind]
                    exact ⟨hexp, targetName, elabEnv, liteV6, targetAddr64, rfl, hdecl,
                      helab, hd4, hd5, hvis, hcomp, hnamed, hclm, rfl, rfl⟩
                  · rw [ite_false_eq hout] at h12; exact absurd h12 except_throw_bind_ne_ok
                · rw [ite_false_eq hclm] at h12; exact absurd h12 except_throw_bind_ne_ok
            · rw [ite_false_eq hdecl] at h9; exact absurd h9 except_throw_bind_ne_ok
    · rw [ite_false_eq hutf8] at h1; exact absurd h1 except_throw_bind_ne_ok
  · rw [ite_false_eq hsrc] at h1; exact absurd h1 except_throw_bind_ne_ok

/-! ## Section 4: Paired Context, Proof-Irrelevance Composition & `verifyPairedElabV2_e2e_sound` -/

/-- Strict unconditional context invariant enforced by `validatePairedContextV2`. -/
def PairedContextV2Valid (ctx : ClaimContextV1) (assumptions : Option AddressV1)
    (elabRes : VerifiedElabV2) (expectedBinding? expectedSpec? : Option AddressV1)
    (allowedAxiomSets : Array AddressV1) : Prop :=
  assumptions = none ∧
  ctx.bindingAssumed = false ∧
  ctx.literalClass = false ∧
  (∀ ax, ctx.axioms = some ax → allowedAxiomSets.contains ax = true) ∧
  ctx.spec ≠ AddressV1.zero ∧
  (∀ s, expectedSpec? = some s → ctx.spec = s) ∧
  ctx.binding ≠ AddressV1.zero ∧
  (∀ rtDig, elabRes.roleTableDigest? = some rtDig → ctx.binding = rtDig) ∧
  (∀ expBind, expectedBinding? = some expBind → ctx.binding = expBind)

theorem validatePairedContextV2_sound {ctx : ClaimContextV1} {assumptions : Option AddressV1}
    {elabRes : VerifiedElabV2} {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    (h : validatePairedContextV2 ctx assumptions elabRes expectedBinding? expectedSpec?
           allowedAxiomSets = .ok ()) :
    PairedContextV2Valid ctx assumptions elabRes expectedBinding? expectedSpec? allowedAxiomSets := by
  unfold validatePairedContextV2 at h
  cases hasm : assumptions with
  | some _ => simp only [hasm] at h; exact absurd h except_throw_bind_ne_ok
  | none =>
  simp only [hasm] at h
  cases hba : ctx.bindingAssumed with
  | true => simp only [hba, ite_true] at h; exact absurd h except_throw_bind_ne_ok
  | false =>
  simp only [hba, Bool.false_eq_true, ite_false] at h
  cases hlc : ctx.literalClass with
  | true => simp only [hlc, ite_true] at h; exact absurd h except_throw_bind_ne_ok
  | false =>
  simp only [hlc, Bool.false_eq_true, ite_false] at h
  have hax : ∀ ax, ctx.axioms = some ax → allowedAxiomSets.contains ax = true := by
    intro ax haxEq
    rw [haxEq] at h
    dsimp only at h
    by_cases hc : allowedAxiomSets.contains ax = true
    · exact hc
    · rw [ite_false_eq hc] at h; exact absurd h except_throw_bind_ne_ok
  rcases hax' : ctx.axioms with _ | ax
  simp only [hax'] at h
  rotate_left
  simp only [hax'] at h
  rw [ite_true_eq (hax ax hax')] at h
  all_goals (
    by_cases hsp0 : (ctx.spec == AddressV1.zero) = true
    · rw [ite_true_eq hsp0] at h; exact absurd h except_throw_bind_ne_ok
    · rw [ite_false_eq hsp0] at h
      have hSpecNe : ctx.spec ≠ AddressV1.zero := by
        intro heq; apply hsp0; rw [heq]; exact addressV1_beq_self AddressV1.zero
      have hExpSpec : ∀ s, expectedSpec? = some s → ctx.spec = s := by
        intro s hs
        rw [hs] at h
        dsimp only at h
        by_cases he : (ctx.spec == s) = true
        · exact addressV1_eq_of_beq he
        · rw [ite_false_eq he] at h; exact absurd h except_throw_bind_ne_ok
      rcases hsp' : expectedSpec? with _ | s
      simp only [hsp'] at h
      rotate_left
      simp only [hsp'] at h
      have he : (ctx.spec == s) = true := by
        rw [hExpSpec s hsp']; exact addressV1_beq_self s
      rw [ite_true_eq he] at h
      all_goals (
        by_cases hbd0 : (ctx.binding == AddressV1.zero) = true
        · rw [ite_true_eq hbd0] at h; exact absurd h except_throw_bind_ne_ok
        · rw [ite_false_eq hbd0] at h
          have hBindNe : ctx.binding ≠ AddressV1.zero := by
            intro heq; apply hbd0; rw [heq]; exact addressV1_beq_self AddressV1.zero
          have hRtDig : ∀ rtDig, elabRes.roleTableDigest? = some rtDig → ctx.binding = rtDig := by
            intro rtDig hr
            rw [hr] at h
            dsimp only at h
            by_cases he : (ctx.binding == rtDig) = true
            · exact addressV1_eq_of_beq he
            · rw [ite_false_eq he] at h; exact absurd h except_throw_bind_ne_ok
          rcases hrt' : elabRes.roleTableDigest? with _ | rtDig
          simp only [hrt'] at h
          rotate_left
          simp only [hrt'] at h
          have he : (ctx.binding == rtDig) = true := by
            rw [hRtDig rtDig hrt']; exact addressV1_beq_self rtDig
          rw [ite_true_eq he] at h
          all_goals (
            have hExpBind : ∀ expBind, expectedBinding? = some expBind → ctx.binding = expBind := by
              intro expBind hb
              rw [hb] at h
              dsimp only at h
              by_cases he : (ctx.binding == expBind) = true
              · exact addressV1_eq_of_beq he
              · rw [ite_false_eq he] at h; exact absurd h except_throw_bind_ne_ok
            rw [hsp'] at hExpSpec
            exact ⟨rfl, hba, hlc, hax, hSpecNe, hExpSpec, hBindNe, hRtDig, hExpBind⟩)))

/-- **Tier-1 Proof-Irrelevance Composition Principle (`tier1_proof_irrelevance_sound`):**
    In any sound semantic interpretation of `IxCK`/`IxVM` typing (`Γ ⊢ e : P` implies `⟦P⟧`
    is inhabited when `P : Prop`), replacing an untrusted tactic proof search with ANY
    Defense-5-safe witness term `e` verified `Γ ⊢ e : P` yields a proof of the EXACT same
    proposition `⟦P⟧`, and by proof irrelevance any two witnesses `p₁ p₂ : ⟦P⟧` are equal! -/
theorem tier1_proof_irrelevance_sound
    {KernelTypes : IxElabEnv → Ix.Expr → Ix.Expr → Prop}
    {InterpProp : Ix.Expr → Prop}
    (hKernelSound : ∀ {Γ e P}, KernelTypes Γ e P → exprMentionsBannedAxiom e = false → InterpProp P)
    {Γ : IxElabEnv} {e₁ P : Ix.Expr}
    (ht₁ : KernelTypes Γ e₁ P)
    (hsafe₁ : exprMentionsBannedAxiom e₁ = false)
    (p₁ p₂ : InterpProp P) :
    InterpProp P ∧ p₁ = p₂ :=
  ⟨hKernelSound ht₁ hsafe₁, proof_irrel p₁ p₂⟩

/-- **`verifyPairedElabV2_e2e_sound` (`Ix 0.7` "Gauss" E2E Capstone):**
    Composes:
    1. Full `StandaloneElabV2Spec` on `link.elabResult` (Tier-1 `Prop`-only statement
       certification, safe `set_option` allowlist, Lean 4.37 visibility confinement,
       `ImportManifestV2`, `IxonLiteV6` `64 B` `B2M16` parity, and Pollack Defenses 1–5);
    2. Exact `ClaimV1.de targetClaimBytes maxMinor? = .ok link.targetClaim`;
    3. Strict unconditional `IxCK`/`IxVM` typing linkage (`ClaimV1.checkEnv ctx root none`
       for `.ixonEnv` or `ClaimV1.check ctx constAddr none` for `.singleConst` with explicit
       `targetConstName?`), satisfying `PairedContextV2Valid`;
    4. Proof-irrelevance witness safety: whenever `proofWitnessBundle? = some wb`, EVERY
       witness `w ∈ wb.witnesses.toList` is closed, Defense-5-safe (`exprMentionsBannedAxiom = false`),
       and bound strictly to a verified `Prop` declaration (never `def`/`abbrev`/`opaque`/
       `inductive`/`structure`/`class`/`axiom`), with any semantic proofs of `P : Prop`
       indistinguishable by proof irrelevance! -/
theorem verifyPairedElabV2_e2e_sound
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : PairedElabLinkV2}
    (h : verifyPairedElabV2 elabClaimBytes targetClaimBytes srcBytes importBundle?
           proofWitnessBundle? targetConstName? surfaceMatches adviceMap maxMinor?
           expectedBinding? expectedSpec? allowedAxiomSets = .ok link) :
    StandaloneElabV2Spec elabClaimBytes srcBytes importBundle? proofWitnessBundle?
      targetConstName? adviceMap link.elabResult ∧
    Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok link.targetClaim ∧
    ((∃ ctx root,
        link.targetClaim = .checkEnv ctx root none ∧
        link.elabResult.claim.base.kind = .ixonEnv ∧
        link.elabResult.outputAddr = root ∧
        link.linkedAddr = root ∧
        PairedContextV2Valid ctx none link.elabResult expectedBinding? expectedSpec? allowedAxiomSets) ∨
     (∃ ctx constAddr targetName,
        link.targetClaim = .check ctx constAddr none ∧
        link.elabResult.claim.base.kind = .singleConst ∧
        targetConstName? = some targetName ∧
        link.elabResult.outputAddr = constAddr ∧
        link.linkedAddr = constAddr ∧
        PairedContextV2Valid ctx none link.elabResult expectedBinding? expectedSpec? allowedAxiomSets)) ∧
    (∀ (P : Prop) (p₁ p₂ : P), p₁ = p₂) := by
  unfold verifyPairedElabV2 at h
  obtain ⟨elabRes, helab, h1⟩ := except_bind_ok h
  obtain ⟨targetClaim, htdec, h2⟩ := except_bind_ok h1
  have hStandalone := verifyStandaloneElabV2_sound helab
  cases targetClaim with
  | checkEnv ctx root assumptions =>
    dsimp only at h2
    obtain ⟨_, hctx, h4⟩ := except_bind_ok h2
    have hcv := validatePairedContextV2_sound hctx
    have hasm : assumptions = none := hcv.1
    subst hasm
    by_cases hk : (elabRes.claim.base.kind == .ixonEnv) = true
    · rw [ite_true_eq hk] at h4
      by_cases hout : (elabRes.outputAddr == root) = true
      · rw [ite_true_eq hout] at h4
        cases h4
        exact ⟨hStandalone, htdec, Or.inl ⟨ctx, root, rfl, elabOutputKind_eq_of_beq hk,
          addressV1_eq_of_beq hout, rfl, hcv⟩, fun _ p₁ p₂ => proof_irrel p₁ p₂⟩
      · rw [ite_false_eq hout] at h4; exact absurd h4 except_throw_bind_ne_ok
    · rw [ite_false_eq hk] at h4; exact absurd h4 except_throw_bind_ne_ok
  | check ctx constAddr assumptions =>
    dsimp only at h2
    obtain ⟨_, hctx, h4⟩ := except_bind_ok h2
    have hcv := validatePairedContextV2_sound hctx
    have hasm : assumptions = none := hcv.1
    subst hasm
    by_cases hk : (elabRes.claim.base.kind == .singleConst) = true
    · rw [ite_true_eq hk] at h4
      cases htn : targetConstName? with
      | none =>
        simp only [htn, Option.isSome_none, Bool.false_eq_true, ite_false] at h4
        exact absurd h4 except_throw_bind_ne_ok
      | some targetName =>
        simp only [htn, Option.isSome_some, ite_true] at h4
        by_cases hout : (elabRes.outputAddr == constAddr) = true
        · rw [ite_true_eq hout] at h4
          cases h4
          rw [htn] at hStandalone
          exact ⟨hStandalone, htdec, Or.inr ⟨ctx, constAddr, targetName, rfl,
            elabOutputKind_eq_of_beq hk, rfl, addressV1_eq_of_beq hout, rfl, hcv⟩,
            fun _ p₁ p₂ => proof_irrel p₁ p₂⟩
        · rw [ite_false_eq hout] at h4; exact absurd h4 except_throw_bind_ne_ok
    · rw [ite_false_eq hk] at h4; exact absurd h4 except_throw_bind_ne_ok
  | _ => exact absurd h2 except_throw_bind_ne_ok

/-! ## Section 5: Explicit Fail-Closed Negative-Control Theorems -/

/-- **Fail-Closed Negative Control 1 (Generalized):**
    `verifyStandaloneElabV2` NEVER accepts a `proofWitness?` targeting ANY non-`Prop`
    declaration kind (`def`, `abbrev`, `opaque`, `inductive`, `structure`, `class`, `axiom`). -/
theorem verifyElabV2_rejects_proofWitness_on_non_prop_decl
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {wb : ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {w : TheoremProofWitnessV2}
    (hw : w ∈ wb.witnesses.toList)
    (hNonProp : ∀ (dirs : V2SourceDirectives) (parserEnv : IxParserEnv)
                  (modStx : Stx) (parsedEnv : IxParserEnv) (modIdx : ModuleIndex)
                  (dIdx : Nat) (decl : ModuleDecl),
      extractV2SourceDirectives (Sym.toString (Sym.ofUInt8List srcBytes.data.toList)) = .ok dirs →
      parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) parserEnv = .ok (modStx, parsedEnv) →
      buildModuleIndex modStx = .ok modIdx →
      modIdx.declByName.get? w.declName = some dIdx →
      modIdx.decls[dIdx]? = some decl →
      declKindForbidsProofWitness decl.kind = true) :
    verifyStandaloneElabV2 claimBytes srcBytes importBundle? (some wb)
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  intro hok
  have hspec := verifyStandaloneElabV2_sound hok
  obtain ⟨_, _, _, _, _, _, _, dirs, hdirs, _, _, _, _, _, _, _, _,
    _, parserEnv, _, _, modStx, parsedEnv, modIdx, hparse, _, hidx, hTgtValid, _⟩ := hspec
  obtain ⟨_, hall⟩ := hTgtValid wb rfl
  obtain ⟨dIdx, decl, hget, hdecl, hforbFalse, _⟩ := hall w hw
  have hforbTrue := hNonProp dirs parserEnv modStx parsedEnv modIdx dIdx decl hdirs hparse hidx hget hdecl
  rw [hforbTrue] at hforbFalse
  cases hforbFalse

/-- **Fail-Closed Negative Control 1 (`verifyElabV2_rejects_proofWitness_on_def`):**
    Blocks smuggling an untrusted `proofWitness?` into a `def` declaration! -/
theorem verifyElabV2_rejects_proofWitness_on_def
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {wb : ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {w : TheoremProofWitnessV2}
    (hw : w ∈ wb.witnesses.toList)
    (hDef : ∀ (dirs : V2SourceDirectives) (parserEnv : IxParserEnv)
              (modStx : Stx) (parsedEnv : IxParserEnv) (modIdx : ModuleIndex)
              (dIdx : Nat) (decl : ModuleDecl),
      extractV2SourceDirectives (Sym.toString (Sym.ofUInt8List srcBytes.data.toList)) = .ok dirs →
      parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) parserEnv = .ok (modStx, parsedEnv) →
      buildModuleIndex modStx = .ok modIdx →
      modIdx.declByName.get? w.declName = some dIdx →
      modIdx.decls[dIdx]? = some decl →
      decl.kind = .defn) :
    verifyStandaloneElabV2 claimBytes srcBytes importBundle? (some wb)
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  apply verifyElabV2_rejects_proofWitness_on_non_prop_decl hw
  intro dirs penv stx penv' midx dIdx decl hdirs hparse hidx hget hdecl
  rw [hDef dirs penv stx penv' midx dIdx decl hdirs hparse hidx hget hdecl]
  rfl

/-- **Fail-Closed Negative Control 2 (`verifyElabV2_rejects_banned_autoImplicit_option`):**
    Any source file containing `set_option autoImplicit ...` or `set_option relaxedAutoImplicit ...`
    (or ANY hard-banned option `debug.*`, `compiler.*`, `unsafe*` — even comment-interleaved!)
    is UNCONDITIONALLY REJECTED by `verifyStandaloneElabV2`. -/
theorem verifyElabV2_rejects_banned_autoImplicit_option
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {pfx tail : List String} {optKey : String}
    (htoks : splitWhitespaceTokens (stripLeanComments (Sym.toString (Sym.ofUInt8List srcBytes.data.toList))) =
             pfx ++ "set_option" :: optKey :: tail)
    (hpfx : ∀ t ∈ pfx, (t == "set_option") = false)
    (hbanned : optKey = "autoImplicit" ∨ optKey = "relaxedAutoImplicit" ∨
               isExplicitlyBannedOption optKey = true) :
    verifyStandaloneElabV2 claimBytes srcBytes importBundle? proofWitnessBundle?
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  intro hok
  have hspec := verifyStandaloneElabV2_sound hok
  obtain ⟨_, _, _, _, _, _, _, dirs, _, hvalOpts, _⟩ := hspec
  have ⟨_, hscan, _⟩ := validateSourceOptionsV2_sound hvalOpts
  rw [htoks] at hscan
  have hb : isExplicitlyBannedOption optKey = true := by
    rcases hbanned with rfl | rfl | h3
    · decide
    · decide
    · exact h3
  exact scanAndValidateTokensOptions_rejects_anywhere_banned hpfx hb hscan

/-- **Fail-Closed Negative Control 3 (`verifyElabV2_rejects_decideCert_and_ofReduceBool`):**
    Any Tier-1 proof witness referencing `_Ix.decideCert`, `Lean.ofReduceBool`, `Lean.ofReduceNat`,
    `Lean.trustCompiler`, or `sorryAx` is UNCONDITIONALLY REJECTED by `verifyStandaloneElabV2`! -/
theorem verifyElabV2_rejects_decideCert_and_ofReduceBool
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {wb : ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {w : TheoremProofWitnessV2}
    (hw : w ∈ wb.witnesses.toList)
    (hbanned : exprMentionsBannedAxiom w.proofTerm = true) :
    verifyStandaloneElabV2 claimBytes srcBytes importBundle? (some wb)
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  intro hok
  have hspec := verifyStandaloneElabV2_sound hok
  obtain ⟨_, _, _, _, _, _, _, dirs, _, _, _, _, _, _, _, hWitNone, hWitSome, _⟩ := hspec
  cases hpw : res.claim.proofWitness? with
  | none =>
    have hnone := hWitNone hpw
    cases hnone
  | some expWit =>
    obtain ⟨wb', hwbEq, _, _, _, hall⟩ := hWitSome expWit hpw
    injection hwbEq with heq
    subst heq
    have ⟨_, _, _, _, _, hnotBan⟩ := hall w hw
    rw [hbanned] at hnotBan
    cases hnotBan

/-- Concrete specialization: `_Ix.decideCert` constant witness is unconditionally rejected. -/
theorem verifyElabV2_rejects_decideCert_const
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {wb : ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {w : TheoremProofWitnessV2} {lvls : Array Ix.Level} {hAddr : Address}
    (hw : w ∈ wb.witnesses.toList)
    (hproof : w.proofTerm = .const (Name.mkStr2 "_Ix" "decideCert") lvls hAddr) :
    verifyStandaloneElabV2 claimBytes srcBytes importBundle? (some wb)
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  apply verifyElabV2_rejects_decideCert_and_ofReduceBool hw
  rw [hproof]
  unfold exprMentionsBannedAxiom
  decide

/-- Concrete specialization: `Lean.ofReduceBool` constant witness is unconditionally rejected. -/
theorem verifyElabV2_rejects_ofReduceBool_const
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {wb : ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {w : TheoremProofWitnessV2} {lvls : Array Ix.Level} {hAddr : Address}
    (hw : w ∈ wb.witnesses.toList)
    (hproof : w.proofTerm = .const (Name.mkStr2 "Lean" "ofReduceBool") lvls hAddr) :
    verifyStandaloneElabV2 claimBytes srcBytes importBundle? (some wb)
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  apply verifyElabV2_rejects_decideCert_and_ofReduceBool hw
  rw [hproof]
  unfold exprMentionsBannedAxiom
  decide

/-- **Fail-Closed Negative Control 4 (`verifyElabV2_rejects_private_import_leak`):**
    Composing `Visibility.private_never_leaks_across_non_import_all` and
    `Visibility.computeModuleAccesses_seesPrivate_requires_importAll`:
    if `bundle.manifest.visibilityMap` records a `privateOnly` declaration `ve` owned by a
    foreign module `ve.ownerModule ≠ ec.moduleName` NOT reachable via an uninterrupted
    `import all` chain, and `bundle.symInclusions` attempts to import `ve.constName`,
    `verifyStandaloneElabV2` UNCONDITIONALLY REJECTS the claim! -/
theorem verifyElabV2_rejects_private_import_leak
    {claimBytes srcBytes : ByteArray}
    {bundle : ImportBundleV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {res : VerifiedElabV2}
    {inc : VerifiedSymInclusion} {ve : VisibilityEntry}
    (hinc : inc ∈ bundle.symInclusions.toList)
    (hfind : (bundle.manifest.toVisibilityEnv "" true [] []).findEntry? inc.entry.fullName = some ve)
    (hpriv : ve.visibility = .privateOnly)
    (hother : ∀ ec, ElabClaimV2.decode claimBytes = .ok ec → ve.ownerModule ≠ ec.moduleName)
    (hnoImportAll : ∀ ec dirs,
      ElabClaimV2.decode claimBytes = .ok ec →
      extractV2SourceDirectives (Sym.toString (Sym.ofUInt8List srcBytes.data.toList)) = .ok dirs →
      ¬ ImportAllReachable
          ((ec.moduleName, dirs.importEdges) :: bundle.moduleGraph.filter (·.1 != ec.moduleName))
          ec.moduleName ve.ownerModule) :
    verifyStandaloneElabV2 claimBytes srcBytes (some bundle) proofWitnessBundle?
      targetConstName? surfaceMatches adviceMap ≠ .ok res := by
  intro hok
  have hspec := verifyStandaloneElabV2_sound hok
  obtain ⟨hdec, _, _, _, _, _, _, dirs, hdirs, _, _, _, _, hImpNone, hImpSome, _⟩ := hspec
  cases himp : res.claim.base.importsAddr with
  | none =>
    have ⟨hbn, _⟩ := hImpNone himp
    cases hbn
  | some expImp =>
    obtain ⟨bundle', v, hbEq, _, _, hvSpec, _⟩ := hImpSome expImp himp
    injection hbEq with heq
    subst heq
    obtain ⟨_, _, _, _, _, hvisEq, hsymVis, _⟩ := hvSpec
    have hcanSee : v.visibilityEnv.canSeeConstName false inc.entry.fullName = true :=
      hsymVis inc hinc
    rw [hvisEq] at hcanSee
    unfold VisibilityEnv.canSeeConstName at hcanSee
    by_cases hhid : (buildVisibilityEnvV2 res.claim.moduleName dirs.isModuleFile dirs.importEdges bundle).isHiddenTarget inc.entry.fullName = true
    · rw [ite_true_eq hhid] at hcanSee; cases hcanSee
    · rw [ite_false_eq hhid] at hcanSee
      have hfindEnv :
          (buildVisibilityEnvV2 res.claim.moduleName dirs.isModuleFile dirs.importEdges bundle).findEntry? inc.entry.fullName = some ve :=
        hfind
      rw [hfindEnv] at hcanSee
      dsimp only at hcanSee
      have hnoAllAccess : ∀ acc,
          (buildVisibilityEnvV2 res.claim.moduleName dirs.isModuleFile dirs.importEdges bundle).moduleAccess? ve.ownerModule = some acc →
          acc.seesPrivate = false := by
        intro acc hacc
        cases hsp : acc.seesPrivate with
        | false => rfl
        | true =>
          have hmem : acc ∈ computeModuleAccesses
              ((res.claim.moduleName, dirs.importEdges) :: bundle.moduleGraph.filter (·.1 != res.claim.moduleName))
              res.claim.moduleName true 256 := List.mem_of_find?_eq_some hacc
          have hpred := List.find?_some hacc
          have hmodEq : acc.moduleName = ve.ownerModule := eq_of_beq hpred
          have hreach := computeModuleAccesses_seesPrivate_requires_importAll
            ((res.claim.moduleName, dirs.importEdges) :: bundle.moduleGraph.filter (·.1 != res.claim.moduleName))
            res.claim.moduleName 256 hmem hsp
          rw [hmodEq] at hreach
          exact False.elim (hnoImportAll res.claim dirs hdec hdirs hreach)
      have hnotSee := VisibilityEnv.private_never_leaks_across_non_import_all
        (buildVisibilityEnvV2 res.claim.moduleName dirs.isModuleFile dirs.importEdges bundle)
        false ve hpriv (hother res.claim hdec) hnoAllAccess
      rw [hnotSee] at hcanSee
      cases hcanSee

/-- **Fail-Closed Paired Negative Control 5:** conditional target claims (`assumptions = some asm`,
    e.g. self-assuming `A ⊢ A`) are NEVER accepted by `verifyPairedElabV2`. -/
theorem verifyPairedElabV2_rejects_conditional_assumptions
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : PairedElabLinkV2}
    {ctx : ClaimContextV1} {addr asm : AddressV1}
    (hcond : Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.checkEnv ctx addr (some asm)) ∨
             Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.check ctx addr (some asm))) :
    verifyPairedElabV2 elabClaimBytes targetClaimBytes srcBytes importBundle?
      proofWitnessBundle? targetConstName? surfaceMatches adviceMap maxMinor?
      expectedBinding? expectedSpec? allowedAxiomSets ≠ .ok link := by
  intro hok
  obtain ⟨_, htdec, hcases, _⟩ := verifyPairedElabV2_e2e_sound hok
  rcases hcond with hce | hc
  · rw [hce] at htdec
    injection htdec with htc
    rw [← htc] at hcases
    rcases hcases with ⟨_, _, h1, _⟩ | ⟨_, _, _, h2, _⟩
    · cases h1
    · cases h2
  · rw [hc] at htdec
    injection htdec with htc
    rw [← htc] at hcases
    rcases hcases with ⟨_, _, h1, _⟩ | ⟨_, _, _, h2, _⟩
    · cases h1
    · cases h2

/-- **Fail-Closed Paired Negative Control 6:** `bindingAssumed = true` is NEVER accepted. -/
theorem verifyPairedElabV2_rejects_bindingAssumed
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV2}
    {proofWitnessBundle? : Option ProofWitnessBundleV2}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : PairedElabLinkV2}
    {ctx : ClaimContextV1} {addr : AddressV1} {asm? : Option AddressV1}
    (hba : ctx.bindingAssumed = true)
    (hclaim : Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.checkEnv ctx addr asm?) ∨
              Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.check ctx addr asm?)) :
    verifyPairedElabV2 elabClaimBytes targetClaimBytes srcBytes importBundle?
      proofWitnessBundle? targetConstName? surfaceMatches adviceMap maxMinor?
      expectedBinding? expectedSpec? allowedAxiomSets ≠ .ok link := by
  intro hok
  obtain ⟨_, htdec, hcases, _⟩ := verifyPairedElabV2_e2e_sound hok
  rcases hclaim with hce | hc
  · rw [hce] at htdec
    injection htdec with htc
    rw [← htc] at hcases
    rcases hcases with ⟨_, _, h1, _, _, _, hcv⟩ | ⟨_, _, _, h2, _⟩
    · injection h1 with hctx _ _
      have hfalse := hcv.2.1
      rw [← hctx, hba] at hfalse
      cases hfalse
    · cases h2
  · rw [hc] at htdec
    injection htdec with htc
    rw [← htc] at hcases
    rcases hcases with ⟨_, _, h1, _⟩ | ⟨_, _, _, h2, _, _, _, _, hcv⟩
    · cases h1
    · injection h2 with hctx _ _
      have hfalse := hcv.2.1
      rw [← hctx, hba] at hfalse
      cases hfalse

/-- **Allowlist Coverage Lemma:** The top Mathlib `backward.*` compatibility options
    (`backward.defeqAttrib.useBackward`, `backward.privateInPublic`, `backward.privateInPublic.warn`)
    are all allowlisted as safe and NOT banned, while `autoImplicit`/`relaxedAutoImplicit` remain banned. -/
theorem allowlisted_mathlib_backward_options_ok :
    isAllowlistedSafeOption "backward.defeqAttrib.useBackward" = true ∧
    isAllowlistedSafeOption "backward.privateInPublic" = true ∧
    isAllowlistedSafeOption "backward.privateInPublic.warn" = true ∧
    isExplicitlyBannedOption "autoImplicit" = true ∧
    isExplicitlyBannedOption "relaxedAutoImplicit" = true := by
  decide

/-! ## Section 6: Strict `#print axioms` Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Frontend.Visibility.VisibilityEnv.private_never_leaks_across_non_import_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Visibility.VisibilityEnv.private_never_leaks_across_non_import_all

/-- info: 'Ix.Frontend.ImportManifestV2.importManifestV2_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.ImportManifestV2.importManifestV2_roundtrip

/-- info: 'Ix.Frontend.VerifyElabV2.ElabClaimV2.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.VerifyElabV2.ElabClaimV2.roundtrip

/-- info: 'Ix.Cert.Frontend.V2.verifyStandaloneElabV2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.V2.verifyStandaloneElabV2_sound

/-- info: 'Ix.Cert.Frontend.V2.verifyPairedElabV2_e2e_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.V2.verifyPairedElabV2_e2e_sound

/-- info: 'Ix.Cert.Frontend.V2.verifyElabV2_rejects_proofWitness_on_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.V2.verifyElabV2_rejects_proofWitness_on_def

/-- info: 'Ix.Cert.Frontend.V2.verifyElabV2_rejects_banned_autoImplicit_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.V2.verifyElabV2_rejects_banned_autoImplicit_option

/-- info: 'Ix.Cert.Frontend.V2.verifyElabV2_rejects_decideCert_and_ofReduceBool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.V2.verifyElabV2_rejects_decideCert_and_ofReduceBool

/-- info: 'Ix.Cert.Frontend.V2.verifyElabV2_rejects_private_import_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.V2.verifyElabV2_rejects_private_import_leak

end Ix.Cert.Frontend.V2
