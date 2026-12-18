import Ix.Cli.ClaimPolicy
import IxCK.Kernel.Admission.Theorems

/-! # Soundness and completeness of `Ix.Cli.ClaimPolicy.admitPure`

Machine-checked specification of the pure claim-admission decision
`Ix.Cli.ClaimPolicy.admitPure` (which `Ix.Cli.ClaimPolicy.admit` invokes directly):

* `admitPure_sound`: every accepted context satisfies `PolicyAdmits` (matching build
  specification digest, permitted claim kind, permitted axioms, assumptions, assumed-binding,
  and custom-binding settings, pinned literal-support and trust-anchor roles verified on every
  non-default concrete role table, and `--require-theorem` honored), and
  `adm.theoremApplies = true` implies `ctx.verifierMode = .lean`.
* `admitPure_complete` and `admitPure_iff`: every context satisfying `PolicyAdmits` is
  accepted by `admitPure`.
* `admitPure_rejects_r23b`: when `customLiteralSupport = true` and `roleTableBytes? = none`
  on a non-default concrete role table, `admitPure` fails closed with an error.
* `admitPure_customBinding_no_pin_bypass` and `admitPure_trustAnchors_always_pinned`:
  `--allow-custom-binding` never bypasses `admitBinding` or `admitPinnedRoles`, and `True` /
  `True.intro` (`Ix.Kernel.Role.trustAnchorsPinned`) remain pinned to the committed default
  role table whether or not `customLiteralSupport` or `customBinding` is enabled.
* `admitPure_tableAdmitted_irrelevant`: diagnostic kernel table admission (`tableAdmitted`)
  never changes whether `admitPure` accepts.
* `theoremLine_nonLean`, `theoremLine_direct_discharged_startsWith_none`,
  `theoremLine_direct_checkEnv_discharged_startsWith_none`, `theoremApplies_imp_lean`, and
  `theoremApplies_eq_false`: non-`.lean` verifier modes (including `.internal`) always report
  `nonLeanVerifierTheoremLine`, and `theoremLine` begins with `"theorem: none"` on the
  handwritten direct route even when paired with a binding proof.
* `refusalDynamicLinkStatement_rejects_custom_codec`: bridged Tier-1 dynamic-link statements
  with `.custom` codec tags are refused fail-closed. -/

namespace Ix.Cert.Cli.ClaimPolicySound

open Ix.Cli Ix.Cli.ClaimPolicy

/-- Policy `pol` permits the syntactic kind of `claim`. -/
def KindPermitted (pol : Policy) : Ix.Claim → Prop
  | .check .. | .checkEnv .. => True
  | .eval .. => pol.eval = true
  | .reveal .. => pol.reveal = true
  | .contains .. => pol.contains = true
  | .binding .. => pol.binding = true
  | .catalog .. => False
  | .compile .. => False
  | .elab ec => ec.fullCompiler = false ∧ pol.elabClaim = true

/-- Pinned-role admission requirement for a typing claim's context `cctx` relative to
`defaultTable`. Concrete non-default role tables must supply role-table bytes passing
`admitBinding` and `admitPinnedRoles` (at `.trustAnchors` when `pol.customLiteralSupport`
is enabled, otherwise `.committed`). `pol.customBinding` does not relax this requirement. -/
def PinnedRolesPermitted (pol : Policy) (defaultTable : Address) (cctx : Ix.ClaimContext)
    (bytes? : Option ByteArray) : Prop :=
  cctx.literalClass = false → cctx.binding ≠ defaultTable →
    ∃ bytes table,
      bytes? = some bytes ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨cctx.binding, bytes⟩ = .ok table ∧
      (if pol.customLiteralSupport then
        Ix.Kernel.Admission.admitPinnedRoles .trustAnchors table = .ok ()
      else
        Ix.Kernel.Admission.admitPinnedRoles .committed table = .ok ())

/-- Context-level policy requirements for a typing claim carrying `cctx`. -/
def ContextPermitted (ctx : AdmitCtx) (defaultTable : Address) (cctx : Ix.ClaimContext) : Prop :=
  let bd := isBindingDischarged ctx.claim ctx.bindingProof
  (cctx.literalClass = true → ctx.policy.customBinding = true) ∧
  (cctx.binding ≠ defaultTable →
    ctx.policy.customBinding = true ∨ (bd = true ∧ cctx.literalClass = false)) ∧
  (∀ ax, cctx.axioms = some ax → ctx.policy.axioms = true) ∧
  (cctx.bindingAssumed = true →
    ctx.policy.assumedBinding = true ∨ (bd = true ∧ cctx.literalClass = false)) ∧
  (∀ root, assumptionsOf ctx.claim = some root →
    ctx.policy.assumptions = true ∨ ctx.assumptionsDischarged = true) ∧
  PinnedRolesPermitted ctx.policy defaultTable cctx ctx.roleTableBytes?

/-- Declarative specification of when `admitPure ctx` accepts. `ctx.tableAdmitted`
(diagnostic kernel table admission) does not appear: it never relaxes admission. -/
def PolicyAdmits (ctx : AdmitCtx) : Prop :=
  ∃ spec defaultTable,
    Ix.SpecDigest.specDigest = .ok spec ∧
    Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable ∧
    (∀ named, specOf? ctx.claim = some named → named = spec) ∧
    KindPermitted ctx.policy ctx.claim ∧
    (∀ cctx, Ix.Claim.context? ctx.claim = some cctx →
      ContextPermitted ctx defaultTable cctx) ∧
    (ctx.requireTheorem = true →
      theoremApplies ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
        ctx.route ctx.verifierMode = true)

/-- `isLeanVerifier` holds exclusively for `BatchVerifier.Mode.lean` (rejecting both `.rust`
and `.internal`). -/
theorem isLeanVerifier_eq_true_iff (m : BatchVerifier.Mode) :
    isLeanVerifier m = true ↔ m = .lean := by
  cases m <;> simp [isLeanVerifier]

/-- `isBindingDischarged` holds iff `claim` is a typing claim with a non-literal-class binding
matching `bindingProof`. -/
theorem isBindingDischarged_eq_true_iff (claim : Ix.Claim) (bindingProof : Option Address) :
    isBindingDischarged claim bindingProof = true ↔
      ∃ cctx, Ix.Claim.context? claim = some cctx ∧
        cctx.literalClass = false ∧ bindingProof = some cctx.binding := by
  unfold isBindingDischarged
  cases Ix.Claim.context? claim with
  | none => cases bindingProof <;> simp
  | some cctx =>
    cases bindingProof with
    | none => simp
    | some tbl =>
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
        Option.some.injEq, exists_eq_left']
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

private theorem kindRefusal_eq_none_iff (pol : Policy) (claim : Ix.Claim)
    (hnone : Ix.Claim.context? claim = none) :
    kindRefusal pol claim = none ↔ KindPermitted pol claim := by
  cases claim with
  | eval _ _ _ _ | check _ _ _ | checkEnv _ _ _ =>
    cases hnone
  | reveal _ _ _ =>
    cases h : pol.reveal <;> simp [kindRefusal, kindFlagged, KindPermitted, h]
  | contains _ _ =>
    cases h : pol.contains <;> simp [kindRefusal, kindFlagged, KindPermitted, h]
  | binding _ _ =>
    cases h : pol.binding <;> simp [kindRefusal, kindFlagged, KindPermitted, h]
  | catalog _ =>
    simp [kindRefusal, KindPermitted]
  | compile _ =>
    simp [kindRefusal, KindPermitted]
  | «elab» ec =>
    cases h1 : ec.fullCompiler <;> cases h2 : pol.elabClaim <;>
      simp [kindRefusal, kindFlagged, KindPermitted, h1, h2]

private theorem checkPinnedRolesResult_ok_iff (customLit : Bool) (binding defaultTable : Address)
    (res : Except Ix.Kernel.Admission.Error Unit) :
    (∃ ws, checkPinnedRolesResult customLit binding defaultTable res = .ok ws) ↔ res = .ok () := by
  cases res with
  | error _ =>
    cases customLit <;> exact Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun h => nomatch h)
  | ok u =>
    cases u
    cases customLit <;> exact Iff.intro (fun _ => rfl) (fun _ => ⟨_, rfl⟩)

private theorem checkPinnedBindingResult_ok_iff (customLit : Bool) (binding defaultTable : Address)
    (res : Except Ix.Kernel.Admission.BindingError Ix.Kernel.RoleTable) :
    (∃ ws, checkPinnedBindingResult customLit binding defaultTable res = .ok ws) ↔
      ∃ table, res = .ok table ∧
        Ix.Kernel.Admission.admitPinnedRoles
          (if customLit then .trustAnchors else .committed) table = .ok () := by
  cases res with
  | error _ => exact Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | ok table =>
    refine Iff.trans (checkPinnedRolesResult_ok_iff customLit binding defaultTable _) ?_
    exact Iff.intro (fun h => ⟨table, rfl, h⟩) (fun ⟨_, ht, h⟩ => by cases ht; exact h)

/-- `checkPinnedLiteralRolesPure` succeeds iff `PinnedRolesPermitted` holds. -/
theorem checkPinnedLiteralRolesPure_ok_iff (pol : Policy) (defaultTable : Address)
    (cctx : Ix.ClaimContext) (bytes? : Option ByteArray) :
    (∃ ws, checkPinnedLiteralRolesPure pol defaultTable cctx bytes? = .ok ws) ↔
      PinnedRolesPermitted pol defaultTable cctx bytes? := by
  unfold checkPinnedLiteralRolesPure PinnedRolesPermitted
  cases hlit : cctx.literalClass with
  | true =>
    simp only [Bool.true_or, ↓reduceIte, Bool.true_eq_false, false_implies, iff_true]
    exact ⟨[], rfl⟩
  | false =>
    by_cases hdef : cctx.binding = defaultTable
    · simp only [Bool.false_or, hdef, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
        false_implies, implies_true, iff_true]
      exact ⟨[], rfl⟩
    · simp only [Bool.false_or, beq_false_of_ne hdef, Bool.false_eq_true, ↓reduceIte,
        ne_eq, hdef, not_false_eq_true, forall_const]
      cases bytes? with
      | none =>
        cases pol.customLiteralSupport <;>
          exact Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun ⟨_, _, h, _⟩ => nomatch h)
      | some bytes =>
        refine Iff.trans
          (checkPinnedBindingResult_ok_iff pol.customLiteralSupport cctx.binding defaultTable _) ?_
        cases pol.customLiteralSupport <;>
          exact Iff.intro
            (fun ⟨t, hb, hp⟩ => ⟨bytes, t, rfl, hb, hp⟩)
            (fun ⟨_, t, hs, hb, hp⟩ => by cases hs; exact ⟨t, hb, hp⟩)

/-- `checkPinnedLiteralRolesPure` fails closed whenever a non-default concrete role table has
no role-table bytes, regardless of `customBinding` and `customLiteralSupport`. -/
theorem checkPinnedLiteralRolesPure_rejects_missing (pol : Policy) (defaultTable : Address)
    (cctx : Ix.ClaimContext) (hnlit : cctx.literalClass = false)
    (hne : cctx.binding ≠ defaultTable) :
    ∃ err, checkPinnedLiteralRolesPure pol defaultTable cctx none = .error err := by
  cases h : checkPinnedLiteralRolesPure pol defaultTable cctx none with
  | error e => exact ⟨e, rfl⟩
  | ok ws =>
    obtain ⟨_, _, hsome, _, _⟩ :=
      (checkPinnedLiteralRolesPure_ok_iff pol defaultTable cctx none).mp ⟨ws, h⟩ hnlit hne
    cases hsome

private theorem bool_cond_binding (cb bd lit : Bool) (b d : Address) :
    (!cb && !(bd && !lit) && (lit || b != d)) = false ↔
      (lit = true → cb = true) ∧ (b ≠ d → cb = true ∨ (bd = true ∧ lit = false)) := by
  cases cb <;> cases bd <;> cases lit <;> by_cases h : b = d <;> simp [h]

private theorem bool_cond_assumed (ab ba bd lit : Bool) :
    (!ab && ba && !(bd && !lit)) = false ↔
      (ba = true → ab = true ∨ (bd = true ∧ lit = false)) := by
  cases ab <;> cases ba <;> cases bd <;> cases lit <;> simp

private theorem refusal_ctx_checks_iff (cb bd lit pa ab ba pas ad : Bool) (b d : Address)
    (ax asm : Option Address) (m1 m2 m3 m4 m5 : String) :
    ((if (!cb && !(bd && !lit) && (lit || b != d)) = true then
        if lit = true then Except.ok (some m1) else Except.ok (some m2)
      else if (!pa) = true ∧ ax.isSome = true then Except.ok (some m3)
      else if (!ab && ba && !(bd && !lit)) = true then Except.ok (some m4)
      else if (!pas && !ad) = true ∧ asm.isSome = true then Except.ok (some m5)
      else Except.ok none) : Except String (Option String)) = Except.ok none ↔
      (lit = true → cb = true) ∧
      (b ≠ d → cb = true ∨ (bd = true ∧ lit = false)) ∧
      (∀ x, ax = some x → pa = true) ∧
      (ba = true → ab = true ∨ (bd = true ∧ lit = false)) ∧
      (∀ r, asm = some r → pas = true ∨ ad = true) := by
  cases h1 : (!cb && !(bd && !lit) && (lit || b != d)) with
  | true =>
    simp only [↓reduceIte]
    have hneg : ¬((lit = true → cb = true) ∧ (b ≠ d → cb = true ∨ (bd = true ∧ lit = false))) := by
      intro h
      have hf := (bool_cond_binding cb bd lit b d).mpr h
      rw [h1] at hf; cases hf
    cases lit <;> exact Iff.intro (fun h => nomatch h) (fun ⟨ha, hb, _⟩ => absurd ⟨ha, hb⟩ hneg)
  | false =>
    obtain ⟨hb1, hb2⟩ := (bool_cond_binding cb bd lit b d).mp h1
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Iff.trans ?_
      (Iff.intro (fun h => ⟨hb1, hb2, h⟩) (fun ⟨_, _, h⟩ => h))
    cases pa <;> cases ax <;> simp only [Bool.not_true, Bool.not_false,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, and_false, and_true,
      ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, Option.some.injEq]
    · cases h2 : (!ab && ba && !(bd && !lit)) with
      | true =>
        simp only [↓reduceIte, Except.ok.injEq, reduceCtorEq, false_iff]
        intro ⟨hba, _⟩
        have hf := (bool_cond_assumed ab ba bd lit).mpr hba
        rw [h2] at hf; cases hf
      | false =>
        have hab := (bool_cond_assumed ab ba bd lit).mp h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Iff.trans ?_ (Iff.intro (fun h => ⟨hab, h⟩) (fun ⟨_, h⟩ => h))
        cases pas <;> cases ad <;> cases asm <;> simp
    · exact Iff.intro (fun h => nomatch h) (fun ⟨hf, _⟩ => (hf _ rfl).elim)
    · cases h2 : (!ab && ba && !(bd && !lit)) with
      | true =>
        simp only [↓reduceIte, Except.ok.injEq, reduceCtorEq, false_iff]
        intro ⟨hba, _⟩
        have hf := (bool_cond_assumed ab ba bd lit).mpr hba
        rw [h2] at hf; cases hf
      | false =>
        have hab := (bool_cond_assumed ab ba bd lit).mp h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Iff.trans ?_ ⟨fun h => ⟨hab, h⟩, fun ⟨_, h⟩ => h⟩
        cases pas <;> cases ad <;> cases asm <;> simp
    · cases h2 : (!ab && ba && !(bd && !lit)) with
      | true =>
        simp only [↓reduceIte, Except.ok.injEq, reduceCtorEq, false_iff]
        intro ⟨hba, _⟩
        have hf := (bool_cond_assumed ab ba bd lit).mpr hba
        rw [h2] at hf; cases hf
      | false =>
        have hab := (bool_cond_assumed ab ba bd lit).mp h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Iff.trans ?_ ⟨fun h => ⟨hab, h⟩, fun ⟨_, h⟩ => h⟩
        cases pas <;> cases ad <;> cases asm <;> simp

private theorem refusal_ok_none_iff (pol : Policy) (claim : Ix.Claim)
    (bd ad ta : Bool) :
    refusal pol claim bd ad ta = .ok none ↔
      ∃ spec, Ix.SpecDigest.specDigest = .ok spec ∧
        (∀ named, specOf? claim = some named → named = spec) ∧
        KindPermitted pol claim ∧
        (∀ cctx, Ix.Claim.context? claim = some cctx →
          ∃ defaultTable, Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable ∧
            (cctx.literalClass = true → pol.customBinding = true) ∧
            (cctx.binding ≠ defaultTable →
              pol.customBinding = true ∨ (bd = true ∧ cctx.literalClass = false)) ∧
            (∀ ax, cctx.axioms = some ax → pol.axioms = true) ∧
            (cctx.bindingAssumed = true →
              pol.assumedBinding = true ∨ (bd = true ∧ cctx.literalClass = false)) ∧
            (∀ root, assumptionsOf claim = some root →
              pol.assumptions = true ∨ ad = true)) := by
  cases hspec : Ix.SpecDigest.specDigest with
  | error _ =>
    unfold refusal
    rw [hspec]
    exact Iff.intro (fun h => nomatch h) (fun ⟨_, hs, _⟩ => nomatch hs)
  | ok spec =>
    refine Iff.trans ?_ (Iff.intro (fun h => ⟨spec, rfl, h⟩) (fun ⟨_, hs, h⟩ => by cases hs; exact h))
    have checkCase : ∀ (c : Ix.ClaimContext) (x : Address) (a : Option Address),
        refusal pol (.check c x a) bd ad ta = .ok none ↔
          c.spec = spec ∧
          ∃ defaultTable, Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable ∧
            (c.literalClass = true → pol.customBinding = true) ∧
            (c.binding ≠ defaultTable →
              pol.customBinding = true ∨ (bd = true ∧ c.literalClass = false)) ∧
            (∀ ax, c.axioms = some ax → pol.axioms = true) ∧
            (c.bindingAssumed = true →
              pol.assumedBinding = true ∨ (bd = true ∧ c.literalClass = false)) ∧
            (∀ root, a = some root → pol.assumptions = true ∨ ad = true) := by
      intro c x a
      unfold refusal; rw [hspec]
      dsimp only [specOf?, Ix.Claim.context?, Option.map_some, bind, Except.bind]
      by_cases hns : c.spec = spec
      · have hbne : (c.spec != spec) = false := bne_eq_false_iff_eq.mpr hns
        simp only [hbne, Bool.false_eq_true, ↓reduceIte, assumptionsOf]
        refine Iff.trans ?_ (Iff.intro (fun h => ⟨hns, h⟩) (fun ⟨_, h⟩ => h))
        cases hdef : Ix.Kernel.Reader.defaultTableAddress with
        | error _ => exact Iff.intro (fun h => nomatch h) (fun ⟨_, hd, _⟩ => nomatch hd)
        | ok defTbl =>
          refine Iff.trans ?_
            (Iff.intro (fun h => ⟨defTbl, rfl, h⟩) (fun ⟨_, hd, h⟩ => by cases hd; exact h))
          dsimp only [pure, Except.pure]
          refine Iff.trans ?_ (refusal_ctx_checks_iff pol.customBinding bd c.literalClass pol.axioms
            pol.assumedBinding c.bindingAssumed pol.assumptions ad c.binding defTbl c.axioms a
            "" "" "" "" "")
          have hafter :
              ((if (!pol.assumedBinding && c.bindingAssumed && !(bd && !c.literalClass)) = true then
                Except.ok (some s!"the claim assumes its role binding {c.binding} meets the specifications; verify a binding proof with it, or pass --allow-assumed-binding to accept it")
              else if (!pol.assumptions && !ad) = true then
                match a with
                | some root => Except.ok (some s!"the claim is conditional on the typing assumptions {root}; pass --allow-assumptions to accept it")
                | _ => Except.ok none
              else Except.ok none) : Except String (Option String)) = Except.ok none ↔
              ((if (!pol.assumedBinding && c.bindingAssumed && !(bd && !c.literalClass)) = true then
                Except.ok (some "")
              else if (!pol.assumptions && !ad) = true ∧ a.isSome = true then Except.ok (some "")
              else Except.ok none) : Except String (Option String)) = Except.ok none := by
            cases (!pol.assumedBinding && c.bindingAssumed && !(bd && !c.literalClass))
            · cases (!pol.assumptions && !ad) <;> cases a <;>
                simp only [Bool.false_eq_true, Option.isSome_none, Option.isSome_some,
                  and_false, and_true, ↓reduceIte, Except.ok.injEq, reduceCtorEq, iff_self]
            · simp only [↓reduceIte, Except.ok.injEq, reduceCtorEq]
          cases (!pol.customBinding && !(bd && !c.literalClass) &&
              (c.literalClass || c.binding != defTbl)) with
          | true =>
            cases c.literalClass <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, reduceCtorEq]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases pol.axioms with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte]
              exact hafter
            | false =>
              cases c.axioms with
              | some _ =>
                simp only [Bool.not_false, Option.isSome_some, and_true, ↓reduceIte,
                  Except.ok.injEq, reduceCtorEq]
              | none =>
                simp only [Bool.not_false, Option.isSome_none, ↓reduceIte]
                exact hafter
      · have hbne : (c.spec != spec) = true := bne_iff_ne.mpr hns
        simp only [hbne, ↓reduceIte]
        exact Iff.intro (fun h => nomatch h) (fun ⟨hs, _⟩ => absurd hs hns)
    cases claim with
    | eval c i o a =>
      cases hpe : pol.eval with
      | false =>
        unfold refusal
        rw [hspec]
        simp only [specOf?, Ix.Claim.context?, Option.map_some, KindPermitted, hpe,
          Bool.false_eq_true, false_and, and_false, iff_false, bind, Except.bind]
        by_cases hns : (c.spec != spec) = true
        · simp [hns, pure, Except.pure]
        · simp [hns, pure, Except.pure]
      | true =>
        have heq : refusal pol (.eval c i o a) bd ad ta = refusal pol (.check c i a) bd ad ta := by
          unfold refusal; rw [hspec]
          simp only [specOf?, Ix.Claim.context?, Option.map_some, bind, Except.bind,
            hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, assumptionsOf]
        rw [heq]
        refine Iff.trans (checkCase c i a) ?_
        exact Iff.intro
          (fun ⟨hns, h⟩ => ⟨fun _ hn => (by cases hn; exact hns), hpe, fun _ hc => (by cases hc; exact h)⟩)
          (fun ⟨hn, _, hc⟩ => ⟨hn c.spec rfl, hc c rfl⟩)
    | check c x a =>
      refine Iff.trans (checkCase c x a) ?_
      exact Iff.intro
        (fun ⟨hns, h⟩ => ⟨fun _ hn => (by cases hn; exact hns), trivial, fun _ hc => (by cases hc; exact h)⟩)
        (fun ⟨hn, _, hc⟩ => ⟨hn c.spec rfl, hc c rfl⟩)
    | checkEnv c x a =>
      have heq : refusal pol (.checkEnv c x a) bd ad ta = refusal pol (.check c x a) bd ad ta := by
        unfold refusal; rw [hspec]
        simp only [specOf?, Ix.Claim.context?, Option.map_some, bind, Except.bind, assumptionsOf]
      rw [heq]
      refine Iff.trans (checkCase c x a) ?_
      exact Iff.intro
        (fun ⟨hns, h⟩ => ⟨fun _ hn => (by cases hn; exact hns), trivial, fun _ hc => (by cases hc; exact h)⟩)
        (fun ⟨hn, _, hc⟩ => ⟨hn c.spec rfl, hc c rfl⟩)
    | binding named _ =>
      unfold refusal
      rw [hspec]
      dsimp only [specOf?, Ix.Claim.context?, bind, Except.bind]
      by_cases hns : named = spec
      · have hbne : (named != spec) = false := bne_eq_false_iff_eq.mpr hns
        simp only [hbne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        constructor
        · intro h
          refine ⟨fun n hn => (by cases hn; exact hns),
            (kindRefusal_eq_none_iff pol _ rfl).mp (by
              simp only [Except.ok.injEq] at h; exact h),
            fun _ hc => nomatch hc⟩
        · intro ⟨_, hk, _⟩
          have := (kindRefusal_eq_none_iff pol _ rfl).mpr hk
          rw [this]
      · have hbne : (named != spec) = true := bne_iff_ne.mpr hns
        simp only [hbne, ↓reduceIte]
        exact Iff.intro (fun h => nomatch h) (fun ⟨hn, _⟩ => absurd (hn named rfl) hns)
    | reveal _ _ _ =>
      unfold refusal; rw [hspec]
      exact Iff.intro
        (fun h => ⟨fun _ hn => (by cases hn),
          (kindRefusal_eq_none_iff pol _ rfl).mp (by
            simpa [specOf?, Ix.Claim.context?, bind, Except.bind, pure, Except.pure] using h),
          fun _ hc => (by cases hc)⟩)
        (fun ⟨_, hk, _⟩ => by
          simpa [specOf?, Ix.Claim.context?, bind, Except.bind, pure, Except.pure] using
            (kindRefusal_eq_none_iff pol _ rfl).mpr hk)
    | contains _ _ =>
      unfold refusal; rw [hspec]
      exact Iff.intro
        (fun h => ⟨fun _ hn => (by cases hn),
          (kindRefusal_eq_none_iff pol _ rfl).mp (by
            simpa [specOf?, Ix.Claim.context?, bind, Except.bind, pure, Except.pure] using h),
          fun _ hc => (by cases hc)⟩)
        (fun ⟨_, hk, _⟩ => by
          simpa [specOf?, Ix.Claim.context?, bind, Except.bind, pure, Except.pure] using
            (kindRefusal_eq_none_iff pol _ rfl).mpr hk)
    | catalog _ =>
      unfold refusal; rw [hspec]
      exact Iff.intro (fun h => nomatch h) (fun ⟨_, hk, _⟩ => hk.elim)
    | compile _ =>
      unfold refusal; rw [hspec]
      exact Iff.intro (fun h => nomatch h) (fun ⟨_, hk, _⟩ => hk.elim)
    | «elab» _ =>
      unfold refusal; rw [hspec]
      exact Iff.intro
        (fun h => ⟨fun _ hn => (by cases hn),
          (kindRefusal_eq_none_iff pol _ rfl).mp (by
            simpa [specOf?, Ix.Claim.context?, bind, Except.bind, pure, Except.pure] using h),
          fun _ hc => (by cases hc)⟩)
        (fun ⟨_, hk, _⟩ => by
          simpa [specOf?, Ix.Claim.context?, bind, Except.bind, pure, Except.pure] using
            (kindRefusal_eq_none_iff pol _ rfl).mpr hk)

private theorem statement_ok_exists (claim : Ix.Claim) (bd ad ta : Bool) (route : Route)
    (unest? : Option String) (mode : BatchVerifier.Mode) (spec defaultTable : Address)
    (hspec : Ix.SpecDigest.specDigest = .ok spec)
    (hdef : Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable) :
    ∃ s, statement claim bd ad ta route unest? mode = .ok s := by
  unfold statement
  rw [hspec, hdef]
  exact ⟨_, rfl⟩

/-- `theoremApplies` only returns `true` for `BatchVerifier.Mode.lean` (never for `.rust` or
`.internal`). -/
theorem theoremApplies_imp_lean (claim : Ix.Claim) (bindingDischarged : Bool) (route : Route)
    (verifierMode : BatchVerifier.Mode)
    (h : theoremApplies claim bindingDischarged route verifierMode = true) :
    verifierMode = .lean := by
  unfold theoremApplies at h
  cases verifierMode <;> simp [isLeanVerifier] at h

/-- Currently `theoremApplies` returns `false` on every route, including handwritten direct
(`.direct`) paired with a binding proof, because `IxVM.Refinement.Endpoint.circuitComposed`
does not yet link STARK acceptance to circuit runs. -/
theorem theoremApplies_eq_false (claim : Ix.Claim) (bindingDischarged : Bool) (route : Route)
    (verifierMode : BatchVerifier.Mode) :
    theoremApplies claim bindingDischarged route verifierMode = false := by
  unfold theoremApplies
  cases isLeanVerifier verifierMode <;> rfl

/-- `BatchVerifier.Mode.internal` is treated as non-`.lean` and never satisfies
`theoremApplies`. -/
theorem theoremApplies_internal_false (claim : Ix.Claim) (bindingDischarged : Bool)
    (route : Route) :
    theoremApplies claim bindingDischarged route .internal = false :=
  theoremApplies_eq_false claim bindingDischarged route .internal

/-- The handwritten direct route (`.direct`) paired with a binding proof returns
`theoremApplies = false`. -/
theorem theoremApplies_direct_discharged_false (claim : Ix.Claim)
    (verifierMode : BatchVerifier.Mode) :
    theoremApplies claim true .direct verifierMode = false :=
  theoremApplies_eq_false claim true .direct verifierMode

/-- Every non-`.lean` verifier mode (both `.rust` and `.internal`) yields the Rust-only theorem
line without falling through to any `.lean` branch. -/
theorem theoremLine_nonLean (claim : Ix.Claim) (bindingDischarged tableAdmitted : Bool)
    (route : Route) (verifierMode : BatchVerifier.Mode) (defaultTable? : Option Address)
    (hne : verifierMode ≠ .lean) :
    theoremLine claim bindingDischarged tableAdmitted route verifierMode defaultTable? =
      some nonLeanVerifierTheoremLine := by
  cases verifierMode with
  | lean => exact absurd rfl hne
  | rust | internal => rfl

private theorem startsWith_append_self (rest : String) :
    ("theorem: none" ++ rest).startsWith "theorem: none" = true :=
  String.startsWith_string_iff.mpr <| by
    rw [String.toList_append]
    exact List.prefix_append _ _

/-- `nonLeanVerifierTheoremLine` starts with `"theorem: none"`. -/
theorem nonLeanVerifierTheoremLine_startsWith_none :
    nonLeanVerifierTheoremLine.startsWith "theorem: none" = true :=
  startsWith_append_self _

/-- `theoremLine` on the handwritten direct route paired with a binding proof starts with
`"theorem: none"` (never `"theorem: IxVM.Refinement.Endpoint.circuitComposed"`), for `.check`. -/
theorem theoremLine_direct_discharged_startsWith_none (cctx : Ix.ClaimContext)
    (target : Address) (asm : Option Address) (tableAdmitted : Bool)
    (verifierMode : BatchVerifier.Mode) (defaultTable? : Option Address) :
    ∃ line, theoremLine (.check cctx target asm) true tableAdmitted .direct verifierMode
        defaultTable? = some line ∧ line.startsWith "theorem: none" = true := by
  cases verifierMode with
  | rust =>
    exact ⟨nonLeanVerifierTheoremLine, theoremLine_nonLean _ _ _ _ _ _ (fun h => nomatch h),
      nonLeanVerifierTheoremLine_startsWith_none⟩
  | internal =>
    exact ⟨nonLeanVerifierTheoremLine, theoremLine_nonLean _ _ _ _ _ _ (fun h => nomatch h),
      nonLeanVerifierTheoremLine_startsWith_none⟩
  | lean =>
    refine ⟨_, rfl, ?_⟩
    dsimp only [theoremLine, isLeanVerifier, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (cctx.axioms.isSome || asm.isSome || cctx.literalClass) = true
    · simp only [hc, ↓reduceIte]
      exact startsWith_append_self _
    · simp only [hc, ↓reduceIte]
      exact startsWith_append_self _

/-- `theoremLine` for `.checkEnv` on `.direct` paired with a binding proof also starts with
`"theorem: none"`. -/
theorem theoremLine_direct_checkEnv_discharged_startsWith_none (cctx : Ix.ClaimContext)
    (root : Address) (asm : Option Address) (tableAdmitted : Bool)
    (verifierMode : BatchVerifier.Mode) (defaultTable? : Option Address) :
    ∃ line, theoremLine (.checkEnv cctx root asm) true tableAdmitted .direct verifierMode
        defaultTable? = some line ∧ line.startsWith "theorem: none" = true :=
  theoremLine_direct_discharged_startsWith_none cctx root asm tableAdmitted verifierMode
    defaultTable?

/-- **Soundness of `admitPure`**: whenever `admitPure ctx = .ok adm`, `PolicyAdmits ctx` holds,
`adm` records `isBindingDischarged`, `theoremApplies`, and the `statement` output, and
`adm.theoremApplies = true` implies `ctx.verifierMode = .lean`. -/
theorem admitPure_sound {ctx : AdmitCtx} {adm : Admitted}
    (h : admitPure ctx = .ok adm) :
    PolicyAdmits ctx ∧
    adm.bindingDischarged = isBindingDischarged ctx.claim ctx.bindingProof ∧
    adm.theoremApplies =
      theoremApplies ctx.claim adm.bindingDischarged ctx.route ctx.verifierMode ∧
    statement ctx.claim adm.bindingDischarged ctx.assumptionsDischarged ctx.tableAdmitted
      ctx.route ctx.unestablished? ctx.verifierMode = .ok adm.statement ∧
    (adm.theoremApplies = true → ctx.verifierMode = .lean) := by
  unfold admitPure at h
  dsimp only [bind, Except.bind] at h
  cases href : refusal ctx.policy ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
      ctx.assumptionsDischarged ctx.tableAdmitted with
  | error e => rw [href] at h; cases h
  | ok ref? =>
    rw [href] at h
    cases ref? with
    | some _ => cases h
    | none =>
      cases hdef : Ix.Kernel.Reader.defaultTableAddress with
      | error _ => rw [hdef] at h; cases h
      | ok defaultTable =>
        rw [hdef] at h
        obtain ⟨spec, hspec, hnamed, hkind, hctxs⟩ := (refusal_ok_none_iff _ _ _ _ _).mp href
        have finish (ws : List String)
            (hpin : ∀ cctx, Ix.Claim.context? ctx.claim = some cctx →
              PinnedRolesPermitted ctx.policy defaultTable cctx ctx.roleTableBytes?)
            (h' : Except.bind
              (statement ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
                ctx.assumptionsDischarged ctx.tableAdmitted ctx.route ctx.unestablished?
                ctx.verifierMode)
              (fun stmt =>
                let covered := theoremApplies ctx.claim
                  (isBindingDischarged ctx.claim ctx.bindingProof) ctx.route ctx.verifierMode
                if (ctx.requireTheorem && !covered) = true then
                  Except.error "refused: --require-theorem requires a proved soundness theorem covering this verification route"
                else
                  Except.ok (Admitted.mk stmt (isBindingDischarged ctx.claim ctx.bindingProof)
                    covered ws)) = Except.ok adm) :
            PolicyAdmits ctx ∧
            adm.bindingDischarged = isBindingDischarged ctx.claim ctx.bindingProof ∧
            adm.theoremApplies =
              theoremApplies ctx.claim adm.bindingDischarged ctx.route ctx.verifierMode ∧
            statement ctx.claim adm.bindingDischarged ctx.assumptionsDischarged ctx.tableAdmitted
              ctx.route ctx.unestablished? ctx.verifierMode = .ok adm.statement ∧
            (adm.theoremApplies = true → ctx.verifierMode = .lean) := by
          cases hstmt : statement ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
              ctx.assumptionsDischarged ctx.tableAdmitted ctx.route ctx.unestablished?
              ctx.verifierMode with
          | error _ => rw [hstmt] at h'; cases h'
          | ok stmt =>
            rw [hstmt] at h'
            dsimp only [Except.bind] at h'
            cases hreq : (ctx.requireTheorem &&
                !theoremApplies ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
                  ctx.route ctx.verifierMode) with
            | true => simp only [hreq, ↓reduceIte] at h'; cases h'
            | false =>
              simp only [hreq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h'
              subst h'
              refine ⟨⟨spec, defaultTable, hspec, hdef, hnamed, hkind, ?_, ?_⟩,
                rfl, rfl, hstmt,
                theoremApplies_imp_lean ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
                  ctx.route ctx.verifierMode⟩
              · intro cctx hcctx
                obtain ⟨d', hd', h1, h2, h3, h4, h5⟩ := hctxs cctx hcctx
                rw [hdef] at hd'; cases hd'
                exact ⟨h1, h2, h3, h4, h5, hpin cctx hcctx⟩
              · intro hrt
                cases hta : theoremApplies ctx.claim
                    (isBindingDischarged ctx.claim ctx.bindingProof) ctx.route ctx.verifierMode
                · simp [hrt, hta] at hreq
                · rfl
        cases hcctx : Ix.Claim.context? ctx.claim with
        | none =>
          simp only [hcctx] at h
          exact finish [] (fun _ hc => by rw [hcctx] at hc; cases hc) h
        | some cctx =>
          simp only [hcctx] at h
          cases hck : checkPinnedLiteralRolesPure ctx.policy defaultTable cctx ctx.roleTableBytes? with
          | error _ =>
            simp only [hck, throw, throwThe, MonadExceptOf.throw] at h
            cases h
          | ok ws =>
            simp only [hck, pure, Except.pure] at h
            refine finish ws (fun c' hc' => ?_) h
            rw [hcctx] at hc'; cases hc'
            exact (checkPinnedLiteralRolesPure_ok_iff _ _ _ _).mp ⟨ws, hck⟩

/-- **Completeness of `admitPure`**: every context satisfying `PolicyAdmits` is accepted by
`admitPure`. -/
theorem admitPure_complete {ctx : AdmitCtx} (h : PolicyAdmits ctx) :
    ∃ adm, admitPure ctx = .ok adm := by
  obtain ⟨spec, defaultTable, hspec, hdef, hnamed, hkind, hctxs, hreq⟩ := h
  have href : refusal ctx.policy ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
      ctx.assumptionsDischarged ctx.tableAdmitted = .ok none := by
    refine (refusal_ok_none_iff _ _ _ _ _).mpr ⟨spec, hspec, hnamed, hkind, ?_⟩
    intro cctx hcctx
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hctxs cctx hcctx
    exact ⟨defaultTable, hdef, h1, h2, h3, h4, h5⟩
  obtain ⟨stmt, hstmt⟩ := statement_ok_exists ctx.claim
    (isBindingDischarged ctx.claim ctx.bindingProof) ctx.assumptionsDischarged ctx.tableAdmitted
    ctx.route ctx.unestablished? ctx.verifierMode spec defaultTable hspec hdef
  have hnotreq : (ctx.requireTheorem &&
      !theoremApplies ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
        ctx.route ctx.verifierMode) = false := by
    cases hrt : ctx.requireTheorem
    · rfl
    · simp [hreq hrt]
  cases hcctx : Ix.Claim.context? ctx.claim with
  | none =>
    refine ⟨⟨stmt, isBindingDischarged ctx.claim ctx.bindingProof,
      theoremApplies ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
        ctx.route ctx.verifierMode, []⟩, ?_⟩
    unfold admitPure
    simp only [href, hdef, hcctx, hstmt, hnotreq, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
  | some cctx =>
    obtain ⟨_, _, _, _, _, hpin⟩ := hctxs cctx hcctx
    obtain ⟨ws, hck⟩ := (checkPinnedLiteralRolesPure_ok_iff _ _ _ _).mpr hpin
    refine ⟨⟨stmt, isBindingDischarged ctx.claim ctx.bindingProof,
      theoremApplies ctx.claim (isBindingDischarged ctx.claim ctx.bindingProof)
        ctx.route ctx.verifierMode, ws⟩, ?_⟩
    unfold admitPure
    simp only [href, hdef, hcctx, hck, hstmt, hnotreq, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]

/-- Equivalence between `admitPure` acceptance and `PolicyAdmits`. -/
theorem admitPure_iff (ctx : AdmitCtx) :
    (∃ adm, admitPure ctx = .ok adm) ↔ PolicyAdmits ctx :=
  ⟨fun ⟨_, h⟩ => (admitPure_sound h).1, admitPure_complete⟩

/-- `admitPure` fails closed on `R23b`: when `customLiteralSupport = true` and
`roleTableBytes? = none` on a non-default concrete role table, trust anchors
(`True`/`True.intro`) cannot be verified, so `admitPure` returns an error (regardless of
`customBinding` or `bindingProof`). -/
theorem admitPure_rejects_r23b (ctx : AdmitCtx) (cctx : Ix.ClaimContext)
    (defaultTable : Address)
    (hdef : Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable)
    (hctx : Ix.Claim.context? ctx.claim = some cctx)
    (hnlit : cctx.literalClass = false)
    (hne : cctx.binding ≠ defaultTable)
    (hcl : ctx.policy.customLiteralSupport = true)
    (hnone : ctx.roleTableBytes? = none) :
    ∃ err, admitPure ctx = .error err := by
  let _ := hcl
  cases hadm : admitPure ctx with
  | error err => exact ⟨err, rfl⟩
  | ok adm =>
    obtain ⟨_, d', _, hd', _, _, hctxs, _⟩ := (admitPure_sound hadm).1
    rw [hdef] at hd'; cases hd'
    obtain ⟨_, _, hsome, _, _⟩ := (hctxs cctx hctx).2.2.2.2.2 hnlit hne
    rw [hnone] at hsome; cases hsome

/-- `--allow-custom-binding` never bypasses pinned-role verification for a non-default concrete
role table. -/
theorem admitPure_customBinding_no_pin_bypass {ctx : AdmitCtx} {adm : Admitted}
    {cctx : Ix.ClaimContext} {defaultTable : Address}
    (hcb : ctx.policy.customBinding = true)
    (hadm : admitPure ctx = .ok adm)
    (hdef : Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable)
    (hctx : Ix.Claim.context? ctx.claim = some cctx)
    (hnlit : cctx.literalClass = false)
    (hne : cctx.binding ≠ defaultTable) :
    ∃ bytes table,
      ctx.roleTableBytes? = some bytes ∧
      Ix.Kernel.Admission.admitBinding Address.blake3Pure ⟨cctx.binding, bytes⟩ = .ok table ∧
      (if ctx.policy.customLiteralSupport then
        Ix.Kernel.Admission.admitPinnedRoles .trustAnchors table = .ok ()
      else
        Ix.Kernel.Admission.admitPinnedRoles .committed table = .ok ()) := by
  let _ := hcb
  obtain ⟨_, d', _, hd', _, _, hctxs, _⟩ := (admitPure_sound hadm).1
  rw [hdef] at hd'; cases hd'
  obtain ⟨bytes, table, hbytes, hbind, hpin⟩ := (hctxs cctx hctx).2.2.2.2.2 hnlit hne
  rw [Address.admissionHash_eq] at hbind
  exact ⟨bytes, table, hbytes, hbind, hpin⟩

/-- Whenever `admitPure` accepts a claim under a non-default concrete role table, its bytes are
authenticated under pure BLAKE3 (`BindingAdmitted`) and the trust-anchor roles `True` and
`True.intro` (`Role.trustAnchorsPinned`) remain pinned to the committed default role table,
regardless of `customLiteralSupport` and `customBinding`. -/
theorem admitPure_trustAnchors_always_pinned {ctx : AdmitCtx} {adm : Admitted}
    {cctx : Ix.ClaimContext} {defaultTable : Address}
    (hadm : admitPure ctx = .ok adm)
    (hdef : Ix.Kernel.Reader.defaultTableAddress = .ok defaultTable)
    (hctx : Ix.Claim.context? ctx.claim = some cctx)
    (hnlit : cctx.literalClass = false)
    (hne : cctx.binding ≠ defaultTable) :
    ∃ bytes table d,
      ctx.roleTableBytes? = some bytes ∧
      Ix.Kernel.Admission.BindingAdmitted Address.blake3Pure ⟨cctx.binding, bytes⟩ table ∧
      Ix.Kernel.Reader.defaultTable = .ok d ∧
      table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d := by
  obtain ⟨_, d', _, hd', _, _, hctxs, _⟩ := (admitPure_sound hadm).1
  rw [hdef] at hd'; cases hd'
  obtain ⟨bytes, table, hbytes, hbind, hpin⟩ := (hctxs cctx hctx).2.2.2.2.2 hnlit hne
  rw [Address.admissionHash_eq] at hbind
  have hba := (Ix.Kernel.Admission.admitBinding_ok_iff Address.blake3Pure _ table).mp hbind
  cases hcl : ctx.policy.customLiteralSupport with
  | true =>
    simp only [hcl, ↓reduceIte] at hpin
    obtain ⟨d, hd, hta⟩ := Ix.Kernel.Admission.admitPinnedRoles_trustAnchors hpin
    exact ⟨bytes, table, d, hbytes, hba, hd, hta⟩
  | false =>
    simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hpin
    obtain ⟨d, hd, hpc⟩ := Ix.Kernel.Admission.admitPinnedRoles_committed hpin
    refine ⟨bytes, table, d, hbytes, hba, hd, fun r hr => ?_⟩
    exact hpc r (List.mem_append_right Ix.Kernel.Role.literalSupportPinned hr)

/-- Diagnostic `tableAdmitted` never changes whether `admitPure` accepts. -/
theorem admitPure_tableAdmitted_irrelevant (ctx : AdmitCtx) (ta : Bool) :
    (admitPure { ctx with tableAdmitted := ta }).isOk = (admitPure ctx).isOk := by
  cases h1 : admitPure { ctx with tableAdmitted := ta } with
  | ok _ =>
    obtain ⟨_, h2⟩ := admitPure_complete (ctx := ctx) (admitPure_sound h1).1
    rw [h2]; rfl
  | error _ =>
    cases h2 : admitPure ctx with
    | error _ => rfl
    | ok _ =>
      have hp : PolicyAdmits { ctx with tableAdmitted := ta } := (admitPure_sound h2).1
      obtain ⟨_, h1'⟩ := admitPure_complete hp
      rw [h1] at h1'; cases h1'

/-- Bridged Tier-1 `DynamicLinkStatement`s carrying an unrecognized `.custom` codec tag are
refused fail-closed by `refusalDynamicLinkStatement`. -/
theorem refusalDynamicLinkStatement_rejects_custom_codec (pol : Policy)
    (stmt : Ix.DynamicLink.DynamicLinkStatement) (b : Ix.DynamicLink.BridgeBinding)
    (id : UInt64) (hid : 3 ≤ id.toNat) (ta bd : Bool) (vks : Option (Array Address))
    (hb : stmt.bridge? = some b) (hc : b.codec = .custom id hid) :
    refusalDynamicLinkStatement pol stmt ta vks bd ≠ .ok none := by
  intro h
  unfold refusalDynamicLinkStatement at h
  rw [hb] at h
  dsimp only [bind, Except.bind] at h
  cases hspec : Ix.SpecDigest.specDigest with
  | error _ => rw [hspec] at h; cases h
  | ok spec =>
    rw [hspec] at h
    dsimp only [Except.bind] at h
    cases hns : (b.spec != spec) with
    | true =>
      rw [hns] at h
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h
    | false =>
      rw [hns] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hdef : Ix.Kernel.Reader.defaultTableAddress with
      | error _ => rw [hdef] at h; cases h
      | ok defTbl =>
        rw [hdef] at h
        dsimp only [Except.bind] at h
        cases hcb : (!pol.customBinding && !bd && (b.binding != defTbl)) with
        | true =>
          rw [hcb] at h
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h
        | false =>
          rw [hcb, hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq, reduceCtorEq] at h

end Ix.Cert.Cli.ClaimPolicySound
