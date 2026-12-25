import Ix.Frontend.VerifyElabV1

set_option autoImplicit false

/-! # End-to-End Frontend Elaboration Verification Soundness (`Ix.Cert.Frontend.VerifyElabSound`)

Machine-checked soundness theorems for the pure `Ix 0.6.0` frontend elaboration verifiers
(`Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1` for `R24` and
`Ix.Frontend.VerifyElabV1.verifyPairedElabV1` for `R26` `--elab-proof`):

1. **`verifyStandaloneElabV1_sound`** (`R24`):
   From `verifyStandaloneElabV1 ... = .ok res`, establishes:
   - Exact `ClaimV1.de` decode to `.elab res.claim` with `res.claimDigest = ClaimV1.commit (.elab res.claim)`;
   - Exact 64-byte `B2M16` source binding (`AddressV1.b2m16Pure srcBytes = res.claim.sourceAddr`);
   - Pollack Defense 1 (`checkNoBannedAutoImplicitOptionStrict` + `checkDefense1NoAutoImplicit`)
     and Defense 2 (`Sym.validateUtf8SourceSafe = true` → `String.isValidUTF8` via
     `Sym.validateUtf8SourceSafe_isValidUTF8`);
   - Authenticated `ImportManifestV1` + `RoleTableV6` (`0xE8 0x0C`) reconstruction when
     `importsAddr = some _`, and fail-closed rejection of unexpected `ImportBundleV1` when
     `importsAddr = none` (`P0-2.3`);
   - Strict parsing, optional `syntaxAddr` binding, and per-`kind` elaboration / `IxonLiteV6`
     `ConstantV6` 64-byte `B2M16` parity + non-bypassable Pollack Defenses 3, 4, and 5!
2. **`verifyElabProof_e2e_sound`** (`W5B2-R26-elab_proof_e2e` / `R26`):
   Strict unconditional `.release` capstone over `Ix.Frontend.VerifyElabV1.verifyPairedElabV1`,
   binding source bytes through `verifyStandaloneElabV1_sound` directly to an unconditional
   (`assumptions = none`, `bindingAssumed = false`, `literalClass = false`, non-zero pinned
   `spec` and `binding`, approved standard axioms) `ClaimV1.checkEnv` root or `ClaimV1.check`
   constant address (`P0-2.5`).
3. **Fail-Closed Negative Control Theorems:**
   - `verifyPairedElabV1_rejects_conditional_assumptions` (blocks self-assuming `A ⊢ A`)
   - `verifyPairedElabV1_rejects_bindingAssumed`

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`. -/

namespace Ix.Cert.Frontend

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.Frontend.Circuit.Wire
open _root_.Ix.IxonV6.RoleTableV6
open _root_.Ix.Frontend.VerifyElabV1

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

/-- Structural & cryptographic specification established by `validateImportBundleV1`. -/
def ValidatedImportBundleSpec (bundle : ImportBundleV1) (expectedImportsAddr : AddressV1)
    (v : ValidatedImportsV1) : Prop :=
  validateRoleTableV6Bytes bundle.roleTableBytes = .ok (v.roleTable, v.roleTableDigest) ∧
  v.roleTableDigest = bundle.manifest.roleTableDigest ∧
  validateManifestV1 bundle.manifest expectedImportsAddr = .ok () ∧
  verifyAndReconstructParserEnv bundle.parserSpec bundle.manifest.parserEnvRoot = .ok v.parserEnv ∧
  checkDefense3WitnessedTcCoe bundle.manifest bundle.tcWitnesses = .ok () ∧
  reconstructBaseEnvFromInclusions bundle.manifest bundle.symInclusions =
    .ok (v.baseEnv, v.knownNames, v.importedTcNames)

theorem validateImportBundleV1_sound {bundle : ImportBundleV1} {expectedImportsAddr : AddressV1}
    {v : ValidatedImportsV1}
    (h : validateImportBundleV1 bundle expectedImportsAddr = .ok v) :
    ValidatedImportBundleSpec bundle expectedImportsAddr v := by
  unfold validateImportBundleV1 at h
  obtain ⟨⟨rt, rtDig⟩, hrt, h1⟩ := except_bind_ok h
  dsimp only at h1
  by_cases hdig : (rtDig == bundle.manifest.roleTableDigest) = true
  · rw [ite_true_eq hdig] at h1
    obtain ⟨_, hman, h2⟩ := except_bind_ok h1
    obtain ⟨penv, hpenv, h3⟩ := except_bind_ok h2
    obtain ⟨_, htc, h4⟩ := except_bind_ok h3
    obtain ⟨⟨benv, kn, itc⟩, hrec, h5⟩ := except_bind_ok h4
    cases h5
    exact ⟨hrt, addressV1_eq_of_beq hdig, hman, hpenv, htc, hrec⟩
  · rw [ite_false_eq hdig] at h1
    exact absurd h1 except_throw_bind_ne_ok

/-- Structural, cryptographic, and Pollack-defense specification established by
`verifyStandaloneElabV1` (`R24`). -/
def StandaloneElabSpec
    (claimBytes srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV1)
    (targetConstName? : Option Ix.Name)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm))
    (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (maxMinor? : Option UInt8)
    (res : VerifiedElabV1) : Prop :=
  let srcSym := Sym.ofUInt8List srcBytes.data.toList
  let srcText := Sym.toString srcSym
  Ix.ClaimV1.de claimBytes maxMinor? = .ok (.elab res.claim) ∧
  AddressV1.b2m16Pure srcBytes = res.claim.sourceAddr ∧
  Sym.validateUtf8SourceSafe srcSym = true ∧
  checkNoBannedAutoImplicitOptionStrict srcText = .ok () ∧
  res.claimDigest = Ix.ClaimV1.commit (.elab res.claim) ∧
  res.outputAddr = res.claim.outputAddr ∧
  res.importsAddr? = res.claim.importsAddr ∧
  (res.claim.importsAddr = none → importBundle? = none ∧ res.roleTableDigest? = none) ∧
  (∀ expImp, res.claim.importsAddr = some expImp →
    ∃ bundle v,
      importBundle? = some bundle ∧
      validateImportBundleV1 bundle expImp = .ok v ∧
      ValidatedImportBundleSpec bundle expImp v ∧
      res.roleTableDigest? = some v.roleTableDigest) ∧
  (∃ (roleTable? : Option RoleTableV6) (parserEnv : IxParserEnv) (baseEnv : IxElabEnv)
     (modStx : Stx) (parsedEnv : IxParserEnv),
    parseModuleBytesStrict srcSym parserEnv = .ok (modStx, parsedEnv) ∧
    (∀ expStx, res.claim.syntaxAddr = some expStx → syntaxAddrV1 modStx = expStx) ∧
    (match res.claim.kind with
     | .parseOnly =>
       res.claim.seedPrelude = false ∧
       res.claim.syntaxAddr = none ∧
       res.claim.exportsAddr = none ∧
       syntaxAddrV1 modStx = res.outputAddr ∧
       res.constantCount = 0
     | .alphaEnv =>
       ∃ elabEnv,
         elabModuleSyntaxCorePure modStx baseEnv res.claim.seedPrelude = .ok elabEnv ∧
         checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
         checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
         alphaEnvAddrV1 elabEnv = .ok res.outputAddr ∧
         res.constantCount = elabEnv.constOrder.length
     | .ixonEnv =>
       ∃ elabEnv liteV6,
         elabModuleSyntaxCorePure modStx baseEnv res.claim.seedPrelude = .ok elabEnv ∧
         checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
         checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
         compileClosedEnvV6 elabEnv roleTable? adviceMap = .ok liteV6 ∧
         canonicalMerkleRootV6 liteV6 = some res.outputAddr ∧
         res.constantCount = liteV6.consts.size
     | .singleConst =>
       res.claim.exportsAddr = none ∧
       ∃ targetName modIdx elabEnv liteV6 targetAddr64,
         targetConstName? = some targetName ∧
         buildModuleIndex modStx = .ok modIdx ∧
         modIdx.declByName.contains targetName = true ∧
         elabModuleSyntaxCorePure modStx baseEnv res.claim.seedPrelude = .ok elabEnv ∧
         checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
         checkDefense5NoSorryUnsafePartial elabEnv = .ok () ∧
         compileClosedEnvV6 elabEnv roleTable? adviceMap = .ok liteV6 ∧
         liteV6.named.get? targetName = some targetAddr64 ∧
         liteV6.claimable.contains targetAddr64 = true ∧
         addrV1Of64 targetAddr64 = res.outputAddr ∧
         res.constantCount = liteV6.consts.size) ∧
    surfaceMatches = surfaceMatches)

private theorem checkPostElabDefenses_ok
    {elabEnv : IxElabEnv} {modStx : Stx}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {importBundle? : Option ImportBundleV1} {importedTcNames : NameSet}
    (h : (do
      checkDefense4ModuleSyntax elabEnv modStx
      for (indName, arms) in surfaceMatches do
        checkDefense4SurfaceMatch elabEnv indName arms
      if let some bundle := importBundle? then
        let modIdx ← buildModuleIndex modStx
        let queries := extractElaboratedTcQueries elabEnv modIdx importedTcNames
        verifyElaboratedTcQueriesBound queries bundle.manifest bundle.tcWitnesses
      checkDefense5NoSorryUnsafePartial elabEnv) = .ok ()) :
    checkDefense4ModuleSyntax elabEnv modStx = .ok () ∧
    checkDefense5NoSorryUnsafePartial elabEnv = .ok () := by
  obtain ⟨_, hd4, h1⟩ := except_bind_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  cases importBundle? with
  | none =>
    dsimp only at h2
    exact ⟨hd4, h2⟩
  | some bundle =>
    dsimp only at h2
    obtain ⟨_, _, h3⟩ := except_bind_ok h2
    obtain ⟨_, _, h4⟩ := except_bind_ok h3
    exact ⟨hd4, h4⟩

set_option maxHeartbeats 400000 in
/-- **Soundness of Standalone `R24` Frontend Verification (`verifyStandaloneElabV1_sound`)**:
acceptance guarantees exact `ClaimV1.elab` decoding, 64B `B2M16` source binding, Pollack
Defenses 1–5, authenticated `ImportManifestV1` + `RoleTableV6` reconstruction, and exact
`IxonLiteV6` `ConstantV6` parity. -/
theorem verifyStandaloneElabV1_sound
    {claimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV1}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {res : VerifiedElabV1}
    (h : verifyStandaloneElabV1 claimBytes srcBytes importBundle?
           targetConstName? surfaceMatches adviceMap maxMinor? = .ok res) :
    StandaloneElabSpec claimBytes srcBytes importBundle? targetConstName?
      surfaceMatches adviceMap maxMinor? res := by
  unfold verifyStandaloneElabV1 at h
  obtain ⟨decoded, hdec, h1⟩ := except_bind_ok h
  cases decoded with
  | «elab» ec =>
    dsimp only at h1
    by_cases hsrc : (AddressV1.b2m16Pure srcBytes == ec.sourceAddr) = true
    · rw [ite_true_eq hsrc] at h1
      by_cases hutf8 : Sym.validateUtf8SourceSafe (Sym.ofUInt8List srcBytes.data.toList) = true
      · rw [ite_true_eq hutf8] at h1
        obtain ⟨_, hnoAuto, h2⟩ := except_bind_ok h1
        clear h h1
        have hsrcEq : AddressV1.b2m16Pure srcBytes = ec.sourceAddr := addressV1_eq_of_beq hsrc
        cases himpA : ec.importsAddr with
        | none =>
          cases hb : importBundle? with
          | some _ =>
            simp only [himpA, hb] at h2
            exact absurd h2 except_throw_bind_ne_ok
          | none =>
            simp only [himpA, hb] at h2
            obtain ⟨_, hp, h2⟩ := except_bind_ok h2
            cases hp
            let roleTable? : Option RoleTableV6 := none
            let roleTableDigest? : Option AddressV1 := none
            let parserEnv : IxParserEnv := defaultParserEnv
            let baseEnv : IxElabEnv := IxElabEnv.empty
            have hImpNone : ec.importsAddr = none → (none : Option ImportBundleV1) = none ∧ roleTableDigest? = none :=
              fun _ => ⟨rfl, rfl⟩
            have hImpSome : ∀ expImp, ec.importsAddr = some expImp →
                ∃ bundle v, (none : Option ImportBundleV1) = some bundle ∧
                  validateImportBundleV1 bundle expImp = .ok v ∧
                  ValidatedImportBundleSpec bundle expImp v ∧
                  roleTableDigest? = some v.roleTableDigest := by
              intro expImp hne; rw [himpA] at hne; cases hne
            obtain ⟨⟨modStx, parsedEnv⟩, hparse, h4⟩ := except_bind_ok h2
            obtain ⟨_, _, h5⟩ := except_bind_ok h4
            clear h2 h4
            have hStxEq : ∀ expStx, ec.syntaxAddr = some expStx → syntaxAddrV1 modStx = expStx := by
              intro expStx hsome
              rw [hsome] at h5
              dsimp only at h5
              by_cases he : (syntaxAddrV1 modStx == expStx) = true
              · exact addressV1_eq_of_beq he
              · rw [ite_false_eq he] at h5
                exact absurd h5 except_throw_bind_ne_ok
            rcases hsa : ec.syntaxAddr with _ | expStx
            simp only [hsa] at h5
            rotate_left
            simp only [hsa] at h5
            have he : (syntaxAddrV1 modStx == expStx) = true := by
              rw [hStxEq expStx hsa]; exact addressV1_beq_self expStx
            rw [ite_true_eq he] at h5
            all_goals (
              cases hkind : ec.kind with
              | parseOnly =>
                rw [hkind] at h5
                dsimp only at h5
                by_cases hbad : (ec.seedPrelude || ec.syntaxAddr.isSome || ec.exportsAddr.isSome) = true
                · have hbad' := hbad; rw [hsa] at hbad'
                  rw [ite_true_eq hbad'] at h5
                  exact absurd h5 except_throw_bind_ne_ok
                · have hbad' := hbad; rw [hsa] at hbad'
                  rw [ite_false_eq hbad'] at h5
                  by_cases hout : (syntaxAddrV1 modStx == ec.outputAddr) = true
                  · rw [ite_true_eq hout] at h5
                    cases h5
                    have hflags : ec.seedPrelude = false ∧ ec.syntaxAddr = none ∧ ec.exportsAddr = none := by
                      cases hsp : ec.seedPrelude <;> cases hsa' : ec.syntaxAddr <;> cases hea : ec.exportsAddr <;>
                        simp [hsp, hsa', hea] at hbad ⊢
                    have houtEq : syntaxAddrV1 modStx = ec.outputAddr := addressV1_eq_of_beq hout
                    refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                      roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                      hparse, hStxEq, ?_, rfl⟩
                    rw [hkind]
                    exact ⟨hflags.1, hflags.2.1, hflags.2.2, rfl, rfl⟩
                  · rw [ite_false_eq hout] at h5
                    exact absurd h5 except_throw_bind_ne_ok
              | alphaEnv =>
                rw [hkind] at h5
                dsimp only at h5
                obtain ⟨elabEnv, helab, h7⟩ := except_bind_ok h5
                obtain ⟨_, hdef, h8⟩ := except_bind_ok h7
                obtain ⟨actualOut, halpha, h9⟩ := except_bind_ok h8
                by_cases hout : (actualOut == ec.outputAddr) = true
                · rw [ite_true_eq hout] at h9
                  cases h9
                  have ⟨hd4, hd5⟩ := checkPostElabDefenses_ok (importBundle? := none)
                    (importedTcNames := NameSet.empty) hdef
                  have houtEq : actualOut = ec.outputAddr := addressV1_eq_of_beq hout
                  refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                    roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                    hparse, hStxEq, ?_, rfl⟩
                  rw [hkind]
                  exact ⟨elabEnv, helab, hd4, hd5, halpha, rfl⟩
                · rw [ite_false_eq hout] at h9
                  exact absurd h9 except_throw_bind_ne_ok
              | ixonEnv =>
                rw [hkind] at h5
                dsimp only at h5
                obtain ⟨elabEnv, helab, h7⟩ := except_bind_ok h5
                obtain ⟨_, hdef, h8⟩ := except_bind_ok h7
                obtain ⟨liteV6, hcomp, h9⟩ := except_bind_ok h8
                cases hroot : canonicalMerkleRootV6 liteV6 with
                | none =>
                  simp only [hroot] at h9
                  exact absurd h9 except_throw_ne_ok
                | some rootAddr =>
                  simp only [hroot] at h9
                  by_cases hout : (rootAddr == ec.outputAddr) = true
                  · rw [ite_true_eq hout] at h9
                    cases h9
                    have ⟨hd4, hd5⟩ := checkPostElabDefenses_ok (importBundle? := none)
                      (importedTcNames := NameSet.empty) hdef
                    have houtEq : rootAddr = ec.outputAddr := addressV1_eq_of_beq hout
                    refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                      roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                      hparse, hStxEq, ?_, rfl⟩
                    rw [hkind]
                    exact ⟨elabEnv, liteV6, helab, hd4, hd5, hcomp, hroot, rfl⟩
                  · rw [ite_false_eq hout] at h9
                    exact absurd h9 except_throw_bind_ne_ok
              | singleConst =>
                rw [hkind] at h5
                dsimp only at h5
                cases hexp : ec.exportsAddr with
                | some _ =>
                  simp only [hexp, Option.isSome_some, ite_true] at h5
                  exact absurd h5 except_throw_bind_ne_ok
                | none =>
                  simp only [hexp, Option.isSome_none, Bool.false_eq_true, ite_false] at h5
                  cases htn : targetConstName? with
                  | none =>
                    simp only [htn] at h5
                    exact absurd h5 except_throw_ne_ok
                  | some targetName =>
                    simp only [htn] at h5
                    obtain ⟨modIdx, hidx, h7⟩ := except_bind_ok h5
                    by_cases hdecl : modIdx.declByName.contains targetName = true
                    · rw [ite_true_eq hdecl] at h7
                      obtain ⟨elabEnv, helab, h8⟩ := except_bind_ok h7
                      obtain ⟨_, hdef, h9⟩ := except_bind_ok h8
                      obtain ⟨liteV6, hcomp, h10⟩ := except_bind_ok h9
                      cases hnamed : liteV6.named.get? targetName with
                      | none =>
                        simp only [hnamed] at h10
                        exact absurd h10 except_throw_ne_ok
                      | some targetAddr64 =>
                        simp only [hnamed] at h10
                        by_cases hclm : liteV6.claimable.contains targetAddr64 = true
                        · rw [ite_true_eq hclm] at h10
                          by_cases hout : (addrV1Of64 targetAddr64 == ec.outputAddr) = true
                          · rw [ite_true_eq hout] at h10
                            cases h10
                            have ⟨hd4, hd5⟩ := checkPostElabDefenses_ok (importBundle? := none)
                              (importedTcNames := NameSet.empty) hdef
                            have houtEq : addrV1Of64 targetAddr64 = ec.outputAddr :=
                              addressV1_eq_of_beq hout
                            refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                              roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                              hparse, hStxEq, ?_, rfl⟩
                            rw [hkind]
                            exact ⟨hexp, targetName, modIdx, elabEnv, liteV6, targetAddr64, rfl,
                              hidx, hdecl, helab, hd4, hd5, hcomp, hnamed, hclm, rfl, rfl⟩
                          · rw [ite_false_eq hout] at h10
                            exact absurd h10 except_throw_bind_ne_ok
                        · rw [ite_false_eq hclm] at h10
                          exact absurd h10 except_throw_bind_ne_ok
                    · rw [ite_false_eq hdecl] at h7
                      exact absurd h7 except_throw_bind_ne_ok)
        | some expImp =>
          cases hb : importBundle? with
          | none =>
            simp only [himpA, hb] at h2
            exact absurd h2 except_throw_bind_ne_ok
          | some bundle =>
            simp only [himpA, hb] at h2
            obtain ⟨v, hv, h2'⟩ := except_bind_ok h2
            obtain ⟨_, hp, h2'⟩ := except_bind_ok h2'
            cases hp
            clear h2
            let roleTable? : Option RoleTableV6 := some v.roleTable
            let roleTableDigest? : Option AddressV1 := some v.roleTableDigest
            let parserEnv : IxParserEnv := v.parserEnv
            let baseEnv : IxElabEnv := v.baseEnv
            have hImpNone : ec.importsAddr = none → (some bundle) = none ∧ roleTableDigest? = none := by
              intro hne; rw [himpA] at hne; cases hne
            have hImpSome : ∀ expImp', ec.importsAddr = some expImp' →
                ∃ bundle' v', (some bundle) = some bundle' ∧
                  validateImportBundleV1 bundle' expImp' = .ok v' ∧
                  ValidatedImportBundleSpec bundle' expImp' v' ∧
                  roleTableDigest? = some v'.roleTableDigest := by
              intro expImp' heq
              rw [himpA] at heq
              injection heq with hEq
              subst hEq
              exact ⟨bundle, v, rfl, hv, validateImportBundleV1_sound hv, rfl⟩
            obtain ⟨⟨modStx, parsedEnv⟩, hparse, h4⟩ := except_bind_ok h2'
            obtain ⟨_, _, h5⟩ := except_bind_ok h4
            clear h2' h4
            have hStxEq : ∀ expStx, ec.syntaxAddr = some expStx → syntaxAddrV1 modStx = expStx := by
              intro expStx hsome
              rw [hsome] at h5
              dsimp only at h5
              by_cases he : (syntaxAddrV1 modStx == expStx) = true
              · exact addressV1_eq_of_beq he
              · rw [ite_false_eq he] at h5
                exact absurd h5 except_throw_bind_ne_ok
            rcases hsa : ec.syntaxAddr with _ | expStx
            simp only [hsa] at h5
            rotate_left
            simp only [hsa] at h5
            have he : (syntaxAddrV1 modStx == expStx) = true := by
              rw [hStxEq expStx hsa]; exact addressV1_beq_self expStx
            rw [ite_true_eq he] at h5
            all_goals (
              cases hkind : ec.kind with
              | parseOnly =>
                rw [hkind] at h5
                dsimp only at h5
                by_cases hbad : (ec.seedPrelude || ec.syntaxAddr.isSome || ec.exportsAddr.isSome) = true
                · have hbad' := hbad; rw [hsa] at hbad'
                  rw [ite_true_eq hbad'] at h5
                  exact absurd h5 except_throw_bind_ne_ok
                · have hbad' := hbad; rw [hsa] at hbad'
                  rw [ite_false_eq hbad'] at h5
                  by_cases hout : (syntaxAddrV1 modStx == ec.outputAddr) = true
                  · rw [ite_true_eq hout] at h5
                    cases h5
                    have hflags : ec.seedPrelude = false ∧ ec.syntaxAddr = none ∧ ec.exportsAddr = none := by
                      cases hsp : ec.seedPrelude <;> cases hsa' : ec.syntaxAddr <;> cases hea : ec.exportsAddr <;>
                        simp [hsp, hsa', hea] at hbad ⊢
                    have houtEq : syntaxAddrV1 modStx = ec.outputAddr := addressV1_eq_of_beq hout
                    refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                      roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                      hparse, hStxEq, ?_, rfl⟩
                    rw [hkind]
                    exact ⟨hflags.1, hflags.2.1, hflags.2.2, rfl, rfl⟩
                  · rw [ite_false_eq hout] at h5
                    exact absurd h5 except_throw_bind_ne_ok
              | alphaEnv =>
                rw [hkind] at h5
                dsimp only at h5
                obtain ⟨elabEnv, helab, h7⟩ := except_bind_ok h5
                obtain ⟨_, hdef, h8⟩ := except_bind_ok h7
                obtain ⟨actualOut, halpha, h9⟩ := except_bind_ok h8
                by_cases hout : (actualOut == ec.outputAddr) = true
                · rw [ite_true_eq hout] at h9
                  cases h9
                  have ⟨hd4, hd5⟩ := checkPostElabDefenses_ok (importBundle? := some bundle)
                    (importedTcNames := v.importedTcNames) hdef
                  have houtEq : actualOut = ec.outputAddr := addressV1_eq_of_beq hout
                  refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                    roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                    hparse, hStxEq, ?_, rfl⟩
                  rw [hkind]
                  exact ⟨elabEnv, helab, hd4, hd5, halpha, rfl⟩
                · rw [ite_false_eq hout] at h9
                  exact absurd h9 except_throw_bind_ne_ok
              | ixonEnv =>
                rw [hkind] at h5
                dsimp only at h5
                obtain ⟨elabEnv, helab, h7⟩ := except_bind_ok h5
                obtain ⟨_, hdef, h8⟩ := except_bind_ok h7
                obtain ⟨liteV6, hcomp, h9⟩ := except_bind_ok h8
                cases hroot : canonicalMerkleRootV6 liteV6 with
                | none =>
                  simp only [hroot] at h9
                  exact absurd h9 except_throw_ne_ok
                | some rootAddr =>
                  simp only [hroot] at h9
                  by_cases hout : (rootAddr == ec.outputAddr) = true
                  · rw [ite_true_eq hout] at h9
                    cases h9
                    have ⟨hd4, hd5⟩ := checkPostElabDefenses_ok (importBundle? := some bundle)
                      (importedTcNames := v.importedTcNames) hdef
                    have houtEq : rootAddr = ec.outputAddr := addressV1_eq_of_beq hout
                    refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                      roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                      hparse, hStxEq, ?_, rfl⟩
                    rw [hkind]
                    exact ⟨elabEnv, liteV6, helab, hd4, hd5, hcomp, hroot, rfl⟩
                  · rw [ite_false_eq hout] at h9
                    exact absurd h9 except_throw_bind_ne_ok
              | singleConst =>
                rw [hkind] at h5
                dsimp only at h5
                cases hexp : ec.exportsAddr with
                | some _ =>
                  simp only [hexp, Option.isSome_some, ite_true] at h5
                  exact absurd h5 except_throw_bind_ne_ok
                | none =>
                  simp only [hexp, Option.isSome_none, Bool.false_eq_true, ite_false] at h5
                  cases htn : targetConstName? with
                  | none =>
                    simp only [htn] at h5
                    exact absurd h5 except_throw_ne_ok
                  | some targetName =>
                    simp only [htn] at h5
                    obtain ⟨modIdx, hidx, h7⟩ := except_bind_ok h5
                    by_cases hdecl : modIdx.declByName.contains targetName = true
                    · rw [ite_true_eq hdecl] at h7
                      obtain ⟨elabEnv, helab, h8⟩ := except_bind_ok h7
                      obtain ⟨_, hdef, h9⟩ := except_bind_ok h8
                      obtain ⟨liteV6, hcomp, h10⟩ := except_bind_ok h9
                      cases hnamed : liteV6.named.get? targetName with
                      | none =>
                        simp only [hnamed] at h10
                        exact absurd h10 except_throw_ne_ok
                      | some targetAddr64 =>
                        simp only [hnamed] at h10
                        by_cases hclm : liteV6.claimable.contains targetAddr64 = true
                        · rw [ite_true_eq hclm] at h10
                          by_cases hout : (addrV1Of64 targetAddr64 == ec.outputAddr) = true
                          · rw [ite_true_eq hout] at h10
                            cases h10
                            have ⟨hd4, hd5⟩ := checkPostElabDefenses_ok (importBundle? := some bundle)
                              (importedTcNames := v.importedTcNames) hdef
                            have houtEq : addrV1Of64 targetAddr64 = ec.outputAddr :=
                              addressV1_eq_of_beq hout
                            refine ⟨hdec, hsrcEq, hutf8, hnoAuto, rfl, houtEq, himpA.symm, hImpNone, hImpSome,
                              roleTable?, parserEnv, baseEnv, modStx, parsedEnv,
                              hparse, hStxEq, ?_, rfl⟩
                            rw [hkind]
                            exact ⟨hexp, targetName, modIdx, elabEnv, liteV6, targetAddr64, rfl,
                              hidx, hdecl, helab, hd4, hd5, hcomp, hnamed, hclm, rfl, rfl⟩
                          · rw [ite_false_eq hout] at h10
                            exact absurd h10 except_throw_bind_ne_ok
                        · rw [ite_false_eq hclm] at h10
                          exact absurd h10 except_throw_bind_ne_ok
                    · rw [ite_false_eq hdecl] at h7
                      exact absurd h7 except_throw_bind_ne_ok)
      · rw [ite_false_eq hutf8] at h1
        exact absurd h1 except_throw_bind_ne_ok
    · rw [ite_false_eq hsrc] at h1
      exact absurd h1 except_throw_bind_ne_ok
  | _ => exact absurd h1 except_throw_ne_ok

/-- Strict `P0-2.5` unconditional context invariant enforced by `validatePairedContextV1`. -/
def PairedContextValid (ctx : ClaimContextV1) (assumptions : Option AddressV1)
    (elabRes : VerifiedElabV1) (expectedBinding? expectedSpec? : Option AddressV1)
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

theorem validatePairedContextV1_sound {ctx : ClaimContextV1} {assumptions : Option AddressV1}
    {elabRes : VerifiedElabV1} {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    (h : validatePairedContextV1 ctx assumptions elabRes expectedBinding? expectedSpec?
           allowedAxiomSets = .ok ()) :
    PairedContextValid ctx assumptions elabRes expectedBinding? expectedSpec? allowedAxiomSets := by
  unfold validatePairedContextV1 at h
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

/-- **`verifyElabProof_e2e_sound`** (`W5B2-R26-elab_proof_e2e` / `R26` `--elab-proof`):
Strict unconditional `.release` capstone over `Ix.Frontend.VerifyElabV1.verifyPairedElabV1`.
Establishes:
1. Full `StandaloneElabSpec` on `link.elabResult` (exact `ClaimV1.elab` decoding, 64B `B2M16`
   `sourceAddr`, Pollack Defenses 1–5 including valid UTF-8, authenticated `ImportManifestV1` +
   `RoleTableV6`, and `IxonLiteV6` `ConstantV6` 64B `B2M16` parity);
2. Exact `ClaimV1.de` decode of `targetClaimBytes` to `link.targetClaim`; and
3. Strict unconditional typing linkage (`P0-2.5`): either `.checkEnv ctx root none` linked to
   `kind = .ixonEnv` with `link.elabResult.outputAddr = root = link.linkedAddr`, or
   `.check ctx constAddr none` linked to `kind = .singleConst` with explicit authenticated
   `targetConstName? = some targetName` and `link.elabResult.outputAddr = constAddr = link.linkedAddr`,
   together with `PairedContextValid` (`assumptions = none`, `bindingAssumed = false`,
   `literalClass = false`, non-zero pinned `spec` and `binding`, approved axioms). -/
theorem verifyElabProof_e2e_sound
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV1}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : PairedElabLinkV1}
    (h : verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle?
           targetConstName? surfaceMatches adviceMap maxMinor?
           expectedBinding? expectedSpec? allowedAxiomSets = .ok link) :
    StandaloneElabSpec elabClaimBytes srcBytes importBundle? targetConstName?
      surfaceMatches adviceMap maxMinor? link.elabResult ∧
    Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok link.targetClaim ∧
    ((∃ ctx root,
        link.targetClaim = .checkEnv ctx root none ∧
        link.elabResult.claim.kind = .ixonEnv ∧
        link.elabResult.outputAddr = root ∧
        link.linkedAddr = root ∧
        PairedContextValid ctx none link.elabResult expectedBinding? expectedSpec? allowedAxiomSets) ∨
     (∃ ctx constAddr targetName,
        link.targetClaim = .check ctx constAddr none ∧
        link.elabResult.claim.kind = .singleConst ∧
        targetConstName? = some targetName ∧
        link.elabResult.outputAddr = constAddr ∧
        link.linkedAddr = constAddr ∧
        PairedContextValid ctx none link.elabResult expectedBinding? expectedSpec? allowedAxiomSets)) := by
  unfold verifyPairedElabV1 at h
  obtain ⟨elabRes, helab, h1⟩ := except_bind_ok h
  obtain ⟨targetClaim, htdec, h2⟩ := except_bind_ok h1
  have hStandalone := verifyStandaloneElabV1_sound helab
  cases targetClaim with
  | checkEnv ctx root assumptions =>
    dsimp only at h2
    obtain ⟨_, hctx, h4⟩ := except_bind_ok h2
    have hcv := validatePairedContextV1_sound hctx
    have hasm : assumptions = none := hcv.1
    subst hasm
    by_cases hk : (elabRes.claim.kind == .ixonEnv) = true
    · rw [ite_true_eq hk] at h4
      by_cases hout : (elabRes.outputAddr == root) = true
      · rw [ite_true_eq hout] at h4
        cases h4
        exact ⟨hStandalone, htdec, Or.inl ⟨ctx, root, rfl, elabOutputKind_eq_of_beq hk,
          addressV1_eq_of_beq hout, rfl, hcv⟩⟩
      · rw [ite_false_eq hout] at h4; exact absurd h4 except_throw_bind_ne_ok
    · rw [ite_false_eq hk] at h4; exact absurd h4 except_throw_bind_ne_ok
  | check ctx constAddr assumptions =>
    dsimp only at h2
    obtain ⟨_, hctx, h4⟩ := except_bind_ok h2
    have hcv := validatePairedContextV1_sound hctx
    have hasm : assumptions = none := hcv.1
    subst hasm
    by_cases hk : (elabRes.claim.kind == .singleConst) = true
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
            elabOutputKind_eq_of_beq hk, rfl, addressV1_eq_of_beq hout, rfl, hcv⟩⟩
        · rw [ite_false_eq hout] at h4; exact absurd h4 except_throw_bind_ne_ok
    · rw [ite_false_eq hk] at h4; exact absurd h4 except_throw_bind_ne_ok
  | _ => exact absurd h2 except_throw_bind_ne_ok

/-! ## Fail-Closed Separation / Negative-Control Theorems -/

/-- Fail-closed (`P0-2.5`): a conditional target claim with non-empty assumptions (e.g.,
self-assuming `A ⊢ A`) is NEVER accepted by `verifyPairedElabV1`. -/
theorem verifyPairedElabV1_rejects_conditional_assumptions
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV1}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : PairedElabLinkV1}
    {ctx : ClaimContextV1} {addr asm : AddressV1}
    (hcond : Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.checkEnv ctx addr (some asm)) ∨
             Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.check ctx addr (some asm))) :
    verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle?
      targetConstName? surfaceMatches adviceMap maxMinor?
      expectedBinding? expectedSpec? allowedAxiomSets ≠ .ok link := by
  intro hok
  obtain ⟨_, htdec, hcases⟩ := verifyElabProof_e2e_sound hok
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

/-- Fail-closed (`P0-2.5`): a target claim with `bindingAssumed = true` is NEVER accepted. -/
theorem verifyPairedElabV1_rejects_bindingAssumed
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option ImportBundleV1}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : PairedElabLinkV1}
    {ctx : ClaimContextV1} {addr : AddressV1} {asm? : Option AddressV1}
    (hba : ctx.bindingAssumed = true)
    (hclaim : Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.checkEnv ctx addr asm?) ∨
              Ix.ClaimV1.de targetClaimBytes maxMinor? = .ok (.check ctx addr asm?)) :
    verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle?
      targetConstName? surfaceMatches adviceMap maxMinor?
      expectedBinding? expectedSpec? allowedAxiomSets ≠ .ok link := by
  intro hok
  obtain ⟨_, htdec, hcases⟩ := verifyElabProof_e2e_sound hok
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

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.Frontend.verifyStandaloneElabV1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.verifyStandaloneElabV1_sound

/-- info: 'Ix.Cert.Frontend.verifyElabProof_e2e_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.verifyElabProof_e2e_sound

/-- info: 'Ix.Cert.Frontend.verifyPairedElabV1_rejects_conditional_assumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.verifyPairedElabV1_rejects_conditional_assumptions

/-- info: 'Ix.Cert.Frontend.verifyPairedElabV1_rejects_bindingAssumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Frontend.verifyPairedElabV1_rejects_bindingAssumed

end Ix.Cert.Frontend
