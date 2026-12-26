import IxE2EAudit.Core
import IxE2EAudit.E2EStatementLock
import IxE2EAudit.AuditEnv
import IxCC.Src.AutoHints
import IxCC.Recheck.Rc.CellsProduce
import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.ProduceT

set_option autoImplicit false

/-! # Adversarial Negative-Control & Positive-Control Test Suite (`IxE2EAudit.Tests`)

Constructs synthetic planted bad theorems AND clean positive controls, mechanically
verifying (both at compile time via `run_cmd` and at runtime via `e2e-statement-lock`)
that `E2EStatementLock`:

**STRICTLY REJECTS EVERY ADVERSARIAL NEGATIVE CONTROL:**
1. Vacuous `∀ (h : False), verify x = .ok c → Sound c` (`unwhitelistedPropHyp`)
2. Hidden hypothesis behind `abbrev` + `letE` + `optParam` (`unwhitelistedPropHyp`)
3. Hidden `False` hypothesis behind `abbrev` + `letE` + `autoParam` (`unwhitelistedPropHyp`)
4. Hidden `False → ...` telescope wrapped inside a non-`abbrev` `Prop` `def` (`unwhitelistedPropHyp`)
5. Polymorphic unpinned VK `∀ (vk : ByteArray), verify vk x = .ok c → Sound c` (`unpinnedVerifyArg`)
6. Wrong closed VK `verify wrongMockVk x = .ok c → Sound c` (`unpinnedVerifyArg`)
7. Unused ghost data binder breaking `dataFVars == seenInputs ∪ outSet` (`dataBijectionMismatch`)
8. Unwhitelisted opaque hypothesis struct / `Type` binder (`forbiddenDataBinder` / `forbiddenTypeCarrier`)
9. Banned symbol (`ChildKnowledgeAfter`) directly inside a hypothesis (`bannedSymbol`)
10. Banned symbol (`ChildKnowledgeAfter`) hidden transitively inside a helper `def` (`bannedSymbol`)
11. Hard-banned `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` injected in kernel `Expr` (`bannedSymbol`)
12. Missing companion `requireNonVac` witness (`missingNonVacWitness`)
13. Vacuous `False → ...` companion `requireNonVac` witness (`invalidNonVacWitness`)
14. Wrong-verifier companion `requireNonVac` witness (`invalidNonVacWitness`)
15. Vacuous `∨ False` conclusion (`vacuousConclusion`)
16. Unused output fvar in conclusion (`unusedOutputInConclusion`)
17. Inverted verifier equation `(verify ... == .error ...) = true` (`invalidVerifyEq`)
18. Tampered `ClosureManifest.sha256Hex` spec-hash pin (`specHashMismatch`)

**AND STRICTLY ACCEPTS POSITIVE CONTROLS:**
1. Clean mock capstone `good_mock_capstone` with pinned VK + constructive positive-accept
   companion non-vacuity witness `good_mock_nonvac` (in BOTH `baseline` AND `strictRelease`).
2. Real `.release` `.proved` capstones (`cellsGrounded_shipped_sound_unconditional`,
   `correctCellsGroundedShippedStdin_unconditional`, `verifyV10ExeArgumentBundle_ok_spec`,
   `Ix.Kernel.model_exists`, etc.).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace IxE2EAudit.Tests

open Lean Meta Elab Command
open Ix.Audit.E2ELock

/-! ## Synthetic Mock Verifier & Claim Fixtures -/

/-- Mock claim record returned by `mockVerify`. -/
structure MockClaim where
  tag : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pinned verifying key bytes (`"IX-PIN-VK"`). -/
def pinnedMockVk : ByteArray := ByteArray.mk #[0x49, 0x58, 0x2D, 0x56, 0x4B]

/-- Distinct unpinned / attacker verifying key bytes. -/
def wrongMockVk : ByteArray := ByteArray.mk #[0xBA, 0xAD, 0xF0, 0x0D]

/-- Pure mock verifier checking `vk == pinnedMockVk` and non-empty payload `x`. -/
def mockVerify (vk : ByteArray) (x : ByteArray) : Except String MockClaim :=
  if vk == pinnedMockVk && x.size > 0 then
    .ok ⟨x.size⟩
  else
    .error "rejected"

/-- A second distinct mock verifier (used to test wrong-verifier non-vacuity witnesses). -/
def otherMockVerify (_vk : ByteArray) (x : ByteArray) : Except String MockClaim :=
  .ok ⟨x.size⟩

/-- Pure `Bool`-returning mock verifier (exercises `VerifyReturnShape.boolTrue`). -/
def mockVerifyBool (vk : ByteArray) (x : ByteArray) : Bool :=
  vk == pinnedMockVk && x.size > 0

/-- Pure `Except String (Sigma ...)` mock verifier (exercises `VerifyReturnShape.exceptOkSigma2`). -/
def mockVerifySigma2 (vk : ByteArray) (x : ByteArray) :
    Except String (Σ _ : MockClaim, MockClaim) :=
  if vk == pinnedMockVk && x.size > 0 then
    .ok ⟨⟨x.size⟩, ⟨x.size + 1⟩⟩
  else
    .error "rejected"

/-- Pure `IO (Except String (MockClaim × Ix.CompileM.Finalization))` mock verifier
(exercises `VerifyReturnShape.ioExceptOkProdDone`). -/
def mockVerifyIoProdDone (vk : ByteArray) (x : ByteArray) :
    IO (Except String (MockClaim × Ix.CompileM.Finalization)) :=
  fun rw =>
    if vk == pinnedMockVk && x.size > 0 then
      EST.Out.ok (.ok (⟨x.size⟩, .done ({} : Ixon.Env) x)) rw
    else
      EST.Out.ok (.error "rejected") rw

/-- Soundness predicate for `MockClaim`. -/
def MockSound (c : MockClaim) : Prop :=
  c.tag > 0

/-! ## Positive Control Mock Capstones & Constructive Non-Vacuity Witnesses -/

theorem good_mock_bool_nonvac :
    ∃ (x : ByteArray), mockVerifyBool pinnedMockVk x = true :=
  ⟨ByteArray.mk #[0x49], rfl⟩

theorem good_mock_bool_capstone (x : ByteArray)
    (h : mockVerifyBool pinnedMockVk x = true) : x.size > 0 := by
  unfold mockVerifyBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem good_mock_sigma2_nonvac :
    ∃ (x : ByteArray) (c1 c2 : MockClaim), mockVerifySigma2 pinnedMockVk x = .ok ⟨c1, c2⟩ :=
  ⟨ByteArray.mk #[0x49], ⟨1⟩, ⟨2⟩, rfl⟩

theorem good_mock_sigma2_capstone (x : ByteArray) (c1 c2 : MockClaim)
    (h : mockVerifySigma2 pinnedMockVk x = .ok ⟨c1, c2⟩) : MockSound c1 ∧ MockSound c2 := by
  unfold mockVerifySigma2 at h
  split at h
  · rename_i hcond
    simp only [Except.ok.injEq, Sigma.mk.injEq] at h
    rcases h with ⟨rfl, h2⟩
    cases eq_of_heq h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.2, Nat.succ_pos _⟩
  · cases h

theorem good_mock_io_done_nonvac (rw : ST.Internal.Void IO.RealWorld) :
    ∃ (x : ByteArray) (rw' : ST.Internal.Void IO.RealWorld)
      (c : MockClaim) (art : Ixon.Env) (bs : ByteArray),
      mockVerifyIoProdDone pinnedMockVk x rw = EST.Out.ok (.ok (c, .done art bs)) rw' :=
  ⟨ByteArray.mk #[0x49], rw, ⟨1⟩, ({} : Ixon.Env), ByteArray.mk #[0x49], rfl⟩

theorem good_mock_io_done_capstone (x : ByteArray) (rw rw' : ST.Internal.Void IO.RealWorld)
    (c : MockClaim) (art : Ixon.Env) (bs : ByteArray)
    (h : mockVerifyIoProdDone pinnedMockVk x rw = EST.Out.ok (.ok (c, .done art bs)) rw') :
    MockSound c ∧ art = ({} : Ixon.Env) ∧ bs.size > 0 := by
  unfold mockVerifyIoProdDone at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.2, rfl, hcond.2⟩
  · cases h

-- Bad 18: `ioExceptOkProdDone` capstone ignoring payload output `bs` in conclusion
theorem bad_io_done_unused_bytes (x : ByteArray) (rw rw' : ST.Internal.Void IO.RealWorld)
    (c : MockClaim) (art : Ixon.Env) (bs : ByteArray)
    (h : mockVerifyIoProdDone pinnedMockVk x rw = EST.Out.ok (.ok (c, .done art bs)) rw') :
    MockSound c ∧ art = ({} : Ixon.Env) :=
  let hg := good_mock_io_done_capstone x rw rw' c art bs h
  ⟨hg.1, hg.2.1⟩

/-- Constructive positive-accept companion non-vacuity witness: proves `mockVerify pinnedMockVk`
genuinely accepts concrete input `#[0x49, 0x78]` with claim `⟨2⟩`. -/
theorem good_mock_nonvac :
    ∃ (x : ByteArray) (c : MockClaim), mockVerify pinnedMockVk x = .ok c :=
  ⟨ByteArray.mk #[0x49, 0x78], ⟨2⟩, rfl⟩

/-- Clean positive-control mock capstone satisfying EVERY `E2EStatementLock` invariant. -/
theorem good_mock_capstone (x : ByteArray) (c : MockClaim)
    (h : mockVerify pinnedMockVk x = .ok c) : MockSound c := by
  unfold mockVerify at h
  split at h
  · rename_i hcond
    simp only [Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond.2
  · cases h

/-! ## Adversarial Synthetic Planted Bad Theorems (ALL MUST BE REJECTED!) -/

/-- Unwhitelisted hidden hypothesis definition. -/
def MyHiddenHyp : Prop := 0 = 0

/-- Abbreviation hiding `MyHiddenHyp`. -/
abbrev HiddenHypAlias : Prop := MyHiddenHyp

/-- Default witness for `optParam` smuggling. -/
theorem hiddenHypDefault : HiddenHypAlias := rfl

/-- Abbreviation hiding `False`. -/
abbrev HiddenFalseAlias : Prop := False

/-- Non-`abbrev` wrapper hiding a vacuous arrow `HiddenFalseAlias → ...` inside a `def`. -/
def SecretHypWrapper (x : ByteArray) (c : MockClaim) : Prop :=
  HiddenFalseAlias → mockVerify pinnedMockVk x = .ok c → MockSound c

/-- Unwhitelisted opaque hypothesis structure (simulating `DeployedTiling2MidHops : Type`). -/
structure UnconstructedLinkStruct where
  witness : Nat

/-- Synthetic sentinel banned symbol (matching `ChildKnowledgeAfter` sentinel). -/
def ChildKnowledgeAfter (n : Nat) : Prop := n = n

/-- Helper definition hiding `ChildKnowledgeAfter` behind an innocent-looking name. -/
def InnocentLookingWrapper : Prop := ChildKnowledgeAfter 42

-- Bad 1: Direct vacuous `∀ (h : False), ...`
theorem bad_vacuous_false (x : ByteArray) (c : MockClaim) (_h : False)
    (_hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  False.elim _h

-- Bad 2: Hidden hypothesis behind `optParam` + `letE` + `abbrev`
theorem bad_hidden_opt_let_abbrev (x : ByteArray) (c : MockClaim)
    (_h : optParam (let H := HiddenHypAlias; H) hiddenHypDefault)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 3: Hidden `False` behind `autoParam` + `letE` + `abbrev`
theorem bad_hidden_auto_let_abbrev (x : ByteArray) (c : MockClaim)
    (_h : autoParam (let H := HiddenFalseAlias; H) (Lean.mkIdent `mockTactic))
    (_hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  False.elim _h

-- Bad 4: Hidden `False → ...` telescope wrapped in a non-`abbrev` `def`
theorem bad_hidden_def_wrapper (x : ByteArray) (c : MockClaim) :
    SecretHypWrapper x c :=
  fun hf _ => False.elim hf

-- Bad 5: Polymorphic unpinned VK (`∀ vk : ByteArray, ...`)
theorem bad_polymorphic_vk (vk : ByteArray) (x : ByteArray) (c : MockClaim)
    (hv : mockVerify vk x = .ok c) : MockSound c := by
  unfold mockVerify at hv
  split at hv
  · rename_i hcond
    simp only [Except.ok.injEq] at hv
    subst hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond.2
  · cases hv

-- Bad 6: Wrong closed VK (`wrongMockVk` instead of `pinnedMockVk`)
theorem bad_wrong_vk (x : ByteArray) (c : MockClaim)
    (hv : mockVerify wrongMockVk x = .ok c) : MockSound c := by
  unfold mockVerify at hv
  have hneq : (wrongMockVk == pinnedMockVk) = false := by decide
  simp [hneq] at hv

-- Bad 7: Unused ghost data binder (`ghost : Nat`) breaking `dataFVars == seenInputs ∪ outSet`
theorem bad_unused_ghost_binder (_ghost : Nat) (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 8: Unwhitelisted opaque hypothesis struct binder (`UnconstructedLinkStruct`)
theorem bad_unwhitelisted_struct_binder (_link : UnconstructedLinkStruct)
    (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 9: Extra arbitrary `Type` quantifier (`allowTypeCarrier = false`)
theorem bad_opaque_type_quantifier (_T : Type) (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 10: Banned symbol (`ChildKnowledgeAfter`) directly in hypothesis
theorem bad_banned_child_knowledge_direct (x : ByteArray) (c : MockClaim)
    (_hck : ChildKnowledgeAfter 0)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 11: Banned symbol (`ChildKnowledgeAfter`) hidden transitively inside a helper `def`
theorem bad_banned_child_knowledge_indirect (x : ByteArray) (c : MockClaim)
    (_hw : InnocentLookingWrapper)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 12: Vacuous `∨ False` conclusion (anti-F48)
theorem bad_vacuous_or_false_concl (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c ∨ False :=
  Or.inl (good_mock_capstone x c hv)

-- Bad 13: Unused output fvar `c` in conclusion (`MockClaim` ignored!)
theorem bad_unused_output_in_concl (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) : 0 = 0 :=
  rfl

/-- Helper checking error branch (used to craft an inverted verifier equation). -/
def isMockErr : Except String MockClaim → Bool
  | .error _ => true
  | .ok _ => false

-- Bad 14: Inverted verifier equation `isMockErr (mockVerify ...) = true`
theorem bad_inverted_verify_eq (x : ByteArray) (c : MockClaim)
    (_hv : isMockErr (mockVerify pinnedMockVk x) = true) : MockSound c ∨ True :=
  Or.inr trivial

-- Bad 15: Duplicate output fvar inside `Except.ok ⟨c, c⟩` (Sigma2 bijection break)
theorem bad_sigma2_duplicate_output (x : ByteArray) (c : MockClaim)
    (hv : mockVerifySigma2 pinnedMockVk x = .ok ⟨c, c⟩) : MockSound c := by
  have h := good_mock_sigma2_capstone x c c hv
  exact h.1

/-- Synthetic sentinel banned symbol matching `V7DbExtractionWitness`. -/
def V7DbExtractionWitness : Prop := 0 = 0

-- Bad 16: Banned `V7DbExtractionWitness` extraction-struct hypothesis
theorem bad_banned_v7_db_extraction (x : ByteArray) (c : MockClaim)
    (_hw : V7DbExtractionWitness)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 17: Banned real `IxCC.Argument.V10.V7KnowledgeSound128` release-banned symbol
theorem bad_banned_v7_knowledge_sound_128
    (x : ByteArray) (c : MockClaim)
    (_hks : ∀ (q : IxCC.Argument.V10.Qrom128HashOnly)
              (b : IxCC.Argument.V10.VerifiedV10Bundle)
              (coreExe : ByteArray) (extEnv? extEq? : Option ByteArray)
              (limits : Ix.Kernel.Admission.Limits) (ll : IxCC.Rt.Rc.Array.ListLayout),
              IxCC.Argument.V10.V7KnowledgeSound128 q b coreExe extEnv? extEq? limits ll)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad non-vacuity witnesses:
theorem bad_nonvac_vacuous (_hf : False) :
    ∃ (x : ByteArray) (c : MockClaim), mockVerify pinnedMockVk x = .ok c :=
  False.elim _hf

theorem bad_nonvac_wrong_fn :
    ∃ (x : ByteArray) (c : MockClaim), otherMockVerify pinnedMockVk x = .ok c :=
  ⟨ByteArray.empty, ⟨0⟩, rfl⟩

/-! ## `P0-2` & `P1-3` Adversarial Bypass Controls (Conjunction-Conclusion & Companion Non-Vacuity) -/

/-- Anchor predicate used to test outer-variable binding (`P0-2` `checkRequiredAnchors`). -/
def MockAnchor (c : MockClaim) : Prop := c.tag > 0

/-- Sneaky non-`abbrev` wrapper hiding `False → MockSound c` inside a conclusion conjunct. -/
def SneakyFalseConjunct (c : MockClaim) : Prop := False → MockSound c

-- Bad 26 (P0-2 exact Carbon `strict_lock_bypass`): `BasicHeaderFact c ∧ (False → FullSoundness)`
theorem strict_lock_bypass (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (False → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, False.elim⟩

-- Bad 27 (P0-2): Conjunction-conclusion bypass smuggling an unwhitelisted `Prop` premise
theorem bad_conj_bypass_unwhitelisted_prop (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (MyHiddenHyp → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun _ => good_mock_capstone x c hv⟩

-- Bad 28 (P0-2): Conjunction-conclusion bypass smuggling a forbidden `Type` carrier
theorem bad_conj_bypass_forbidden_type (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (∀ (T : Type), T → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun _ _ => good_mock_capstone x c hv⟩

-- Bad 29 (P0-2): Conjunction-conclusion bypass behind a sneaky `def` hiding `False → ...`
theorem bad_conj_bypass_sneaky_def (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ SneakyFalseConjunct c :=
  ⟨good_mock_capstone x c hv, False.elim⟩

-- Bad 30 (P0-2): Disconnected universally quantified conjunct containing required anchor
-- without binding any outer telescope variable (mirroring `V7OuterQromCapstone` Conjunct 3!)
theorem bad_conj_disconnected_anchor (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (∀ (d : MockClaim), d.tag > 0 → MockAnchor d) :=
  ⟨good_mock_capstone x c hv, fun _ hd => hd⟩

-- Bad 31 (P0-2): Closed ground contradiction guard `0 = 1 → ...` inside conclusion
theorem bad_conj_closed_eq_guard (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ ((0 : Nat) = 1 → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun h => absurd h (by decide)⟩

-- Bad 32 (P1-3): Conditional `companionTheorem` taking `verifyFn ... = .ok c` as premise
theorem bad_companion_conditional_verify (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) : MockSound c :=
  good_mock_capstone x c hv

-- Bad 33 (P1-3): Negative-only rejection `companionTheorem` proving `verifyFn ... = false`
theorem bad_companion_negative_only :
    mockVerifyBool pinnedMockVk ByteArray.empty = false := rfl

-- Bad 35 (P0-2): Trivial `¬ False` conjunct inside conclusion
theorem bad_conj_not_false (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ ¬ False :=
  ⟨good_mock_capstone x c hv, id⟩

-- Bad 36 (P0-2): Vacuous `< 0` Nat guard referencing outer variable `c` in body
theorem bad_conj_lt_zero_guard (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (∀ (n : Nat), n < 0 → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-! ## Pass-4 `P1-1` Adversarial Conclusion-Lock Bypass Controls (Vectors 1–4) -/

/-- Unconstructed mock extractor returning `.error` (tests equational extractor smuggling). -/
def mockUnconstructedExtractor (_x : ByteArray) : Except String Nat := .error "unconstructed"

/-- Vector 3 sneaky `def` hiding a closed equational contradiction `(0 = 1 → MockAnchor c)`. -/
def SneakyEqGuard (c : MockClaim) : Prop := ((0 : Nat) = 1 → MockAnchor c)

/-- Vector 3 sneaky `def` hiding a conjunction with `False → MockAnchor c`. -/
def SneakyConjFalse (c : MockClaim) : Prop := c.tag = c.tag ∧ (False → MockAnchor c)

/-- Vector 3 sneaky `def` hiding a `match` branch with `False → MockAnchor c`. -/
def SneakyMatchWrapper (c : MockClaim) : Prop :=
  match c.tag with
  | 0 => False → MockAnchor c
  | _ => MockAnchor c

/-- Vector 3 sneaky 1-constructor `Prop` structure hiding `False → MockAnchor c`. -/
structure SneakyPropStruct (c : MockClaim) : Prop where
  pf : False → MockAnchor c

-- Bad 37 (Pass-4 Vector 1): FVar-tainted `c ≠ c → MockAnchor c`
theorem bad_pass4_v1_ne_self (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (c ≠ c → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun h => absurd rfl h⟩

-- Bad 38 (Pass-4 Vector 1): FVar-tainted `c.tag < c.tag → MockAnchor c`
theorem bad_pass4_v1_lt_self (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (c.tag < c.tag → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun h => absurd h (Nat.lt_irrefl _)⟩

-- Bad 39 (Pass-4 Vector 1): FVar-tainted `c ∈ [] → MockAnchor c`
theorem bad_pass4_v1_mem_nil (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (c ∈ ([] : List MockClaim) → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun h => nomatch h⟩

-- Bad 40 (Pass-4 Vector 1): Unconstructed equational extractor smuggling
theorem bad_pass4_v1_unconstructed_extractor (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (∀ (w : Nat), mockUnconstructedExtractor x = .ok w → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun _ h => by cases h⟩

-- Bad 41 (Pass-4 Vector 1): Arithmetic vacuous guard `∀ n, 1 ≤ 0 * n → MockAnchor c`
theorem bad_pass4_v1_mul_zero_le (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∧ (∀ (n : Nat), 1 ≤ 0 * n → MockAnchor c) :=
  ⟨good_mock_capstone x c hv, fun _ h => by simp at h⟩

-- Bad 42 (Pass-4 Vector 2): Vacuous `Or` with trivially-true reflexive disjunct `c.tag = c.tag ∨ MockAnchor c`
theorem bad_pass4_v2_or_refl (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    c.tag = c.tag ∨ MockAnchor c :=
  Or.inl rfl

-- Bad 43 (Pass-4 Vector 2): `Or` where left disjunct fails to establish required `MockAnchor`
theorem bad_pass4_v2_or_dead_anchor (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    MockSound c ∨ MockAnchor c :=
  Or.inl (good_mock_capstone x c hv)

-- Bad 44 (Pass-4 Vector 3): Non-`abbrev` `def` wrapper hiding `(0 = 1 → MockAnchor c)` (even if in `requiredAnchors`!)
theorem bad_pass4_v3_sneaky_eq_def (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    SneakyEqGuard c :=
  fun h => absurd h (by decide)

-- Bad 45 (Pass-4 Vector 3): Non-`abbrev` `def` wrapper hiding `c.tag = c.tag ∧ (False → MockAnchor c)` (even if in `requiredAnchors`!)
theorem bad_pass4_v3_sneaky_conj_false_def (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    SneakyConjFalse c :=
  ⟨rfl, False.elim⟩

-- Bad 46 (Pass-4 Vector 3): Non-`abbrev` `match` wrapper hiding `False → MockAnchor c`
theorem bad_pass4_v3_sneaky_match_def (x : ByteArray) (c : MockClaim)
    (hv : mockVerify pinnedMockVk x = .ok c) :
    SneakyMatchWrapper c := by
  unfold SneakyMatchWrapper
  cases htag : c.tag with
  | zero => exact False.elim
  | succ _ => exact good_mock_capstone x c hv

-- Bad 47 (Pass-4 Vector 3): 1-constructor `Prop` structure hiding `False → MockAnchor c`
theorem bad_pass4_v3_sneaky_prop_struct (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    SneakyPropStruct c :=
  ⟨False.elim⟩

-- Bad 48 (Pass-4 Vector 4): Nested existential vacuous guard `∃ n, (n < n → MockAnchor c)`
theorem bad_pass4_v4_exists_lt_self (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    ∃ (n : Nat), (n < n → MockAnchor c) :=
  ⟨0, fun h => absurd h (Nat.lt_irrefl 0)⟩

-- Bad 49 (Pass-4 Vector 4): Nested existential prover-chosen falsifiable guard `∃ n, (n < 1 → MockAnchor c)`
theorem bad_pass4_v4_exists_chosen_guard (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    ∃ (n : Nat), (n < 1 → MockAnchor c) :=
  ⟨1, fun h => absurd h (by decide)⟩

-- Bad 50 (Pass-4 Vector 4): Unconstrained existential empty-list universal `∃ xs, ∀ a ∈ xs, MockAnchor c`
theorem bad_pass4_v4_exists_empty_list_forall (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    ∃ (xs : List Nat), (∀ a ∈ xs, MockAnchor c) :=
  ⟨[], fun _ h => nomatch h⟩

/-- Vector 3 sneaky `@[irreducible]` `def` hiding `False → MockAnchor c`. -/
@[irreducible] def SneakyIrredWrapper (c : MockClaim) : Prop := False → MockAnchor c

-- Bad 51 (Pass-4 Vector 3): `@[irreducible]` `def` wrapper hiding `False → MockAnchor c`
theorem bad_pass4_v3_sneaky_irred_def (x : ByteArray) (c : MockClaim)
    (_hv : mockVerify pinnedMockVk x = .ok c) :
    SneakyIrredWrapper c := by
  unfold SneakyIrredWrapper
  exact False.elim

-- Positive Control 7 (P1-3): Tightened `companionTheorem` with genuine acceptance conclusion
theorem good_companion_accept_witness :
    ∃ (x : ByteArray) (c : MockClaim), mockVerify pinnedMockVk x = .ok c ∧ MockSound c :=
  ⟨ByteArray.mk #[0x49, 0x78], ⟨2⟩, rfl, Nat.succ_pos 1⟩

/-! ## Base Policy Template & Self-Test Runner -/

/-- Strict baseline policy for the mock capstone family. -/
def baseMockPolicy (id : String) (thmName : Name)
    (requireNonVac : Name := `IxE2EAudit.Tests.good_mock_nonvac)
    (specHashPins : Array SpecHashPin := #[]) : PremisePolicy := {
  id := id
  thmName := thmName
  verifyFn := `IxE2EAudit.Tests.mockVerify
  returnShape := .exceptOk
  pinnedArgs := #[
    { argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }
  ]
  allowTypeCarrier := false
  allowedDataTypes := #[`ByteArray, `Nat, `IxE2EAudit.Tests.MockClaim]
  allowedInsts := #[]
  allowedHyps := #[]
  requireNonVac := requireNonVac
  nonVacKind := .positiveAccept
  specHashPins := specHashPins
  phase := .strictProved
}

/-- Specification of one negative control case: name, policy, and required rejection kind. -/
structure NegativeControlCase where
  label : String
  policy : PremisePolicy
  expectedKind : AuditIssueKind
  deriving Repr

def negativeControlCases : Array NegativeControlCase := #[
  { label := "NC01-vacuous-False-premise"
    policy := baseMockPolicy "NC01" `IxE2EAudit.Tests.bad_vacuous_false
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC02-hidden-optParam-letE-abbrev"
    policy := baseMockPolicy "NC02" `IxE2EAudit.Tests.bad_hidden_opt_let_abbrev
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC03-hidden-autoParam-letE-abbrev"
    policy := baseMockPolicy "NC03" `IxE2EAudit.Tests.bad_hidden_auto_let_abbrev
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC04-hidden-def-wrapper-telescope"
    policy := baseMockPolicy "NC04" `IxE2EAudit.Tests.bad_hidden_def_wrapper
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC05-polymorphic-unpinned-VK"
    policy := baseMockPolicy "NC05" `IxE2EAudit.Tests.bad_polymorphic_vk
    expectedKind := .unpinnedVerifyArg },
  { label := "NC06-wrong-closed-VK"
    policy := baseMockPolicy "NC06" `IxE2EAudit.Tests.bad_wrong_vk
    expectedKind := .unpinnedVerifyArg },
  { label := "NC07-unused-ghost-data-binder"
    policy := baseMockPolicy "NC07" `IxE2EAudit.Tests.bad_unused_ghost_binder
    expectedKind := .dataBijectionMismatch },
  { label := "NC08-unwhitelisted-struct-binder"
    policy := baseMockPolicy "NC08" `IxE2EAudit.Tests.bad_unwhitelisted_struct_binder
    expectedKind := .forbiddenDataBinder },
  { label := "NC09-opaque-Type-quantifier"
    policy := baseMockPolicy "NC09" `IxE2EAudit.Tests.bad_opaque_type_quantifier
    expectedKind := .forbiddenTypeCarrier },
  { label := "NC10-banned-ChildKnowledgeAfter-direct"
    policy := baseMockPolicy "NC10" `IxE2EAudit.Tests.bad_banned_child_knowledge_direct
    expectedKind := .bannedSymbol },
  { label := "NC11-banned-ChildKnowledgeAfter-transitive"
    policy := baseMockPolicy "NC11" `IxE2EAudit.Tests.bad_banned_child_knowledge_indirect
    expectedKind := .bannedSymbol },
  { label := "NC12-missing-requireNonVac-witness"
    policy := baseMockPolicy "NC12" `IxE2EAudit.Tests.good_mock_capstone
      (requireNonVac := `IxE2EAudit.Tests.nonexistent_nonvac_witness)
    expectedKind := .missingNonVacWitness },
  { label := "NC13-vacuous-requireNonVac-witness"
    policy := baseMockPolicy "NC13" `IxE2EAudit.Tests.good_mock_capstone
      (requireNonVac := `IxE2EAudit.Tests.bad_nonvac_vacuous)
    expectedKind := .invalidNonVacWitness },
  { label := "NC14-wrong-fn-requireNonVac-witness"
    policy := baseMockPolicy "NC14" `IxE2EAudit.Tests.good_mock_capstone
      (requireNonVac := `IxE2EAudit.Tests.bad_nonvac_wrong_fn)
    expectedKind := .invalidNonVacWitness },
  { label := "NC15-vacuous-or-False-conclusion"
    policy := baseMockPolicy "NC15" `IxE2EAudit.Tests.bad_vacuous_or_false_concl
    expectedKind := .vacuousConclusion },
  { label := "NC16-unused-output-in-conclusion"
    policy := baseMockPolicy "NC16" `IxE2EAudit.Tests.bad_unused_output_in_concl
    expectedKind := .unusedOutputInConclusion },
  { label := "NC17-inverted-verify-equation"
    policy := baseMockPolicy "NC17" `IxE2EAudit.Tests.bad_inverted_verify_eq
    expectedKind := .invalidVerifyEq },
  { label := "NC18-tampered-spec-hash-pin"
    policy := baseMockPolicy "NC18" `IxE2EAudit.Tests.good_mock_capstone
      (specHashPins := #[{
        declName := `IxE2EAudit.Tests.MockSound
        expectedSha256 := "0000000000000000000000000000000000000000000000000000000000000000"
      }])
    expectedKind := .specHashMismatch },
  { label := "NC23-sigma2-duplicate-output"
    policy := {
      id := "NC23"
      thmName := `IxE2EAudit.Tests.bad_sigma2_duplicate_output
      verifyFn := `IxE2EAudit.Tests.mockVerifySigma2
      returnShape := .exceptOkSigma2
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray, `Nat, `IxE2EAudit.Tests.MockClaim]
      requireNonVac := `IxE2EAudit.Tests.good_mock_sigma2_nonvac
      nonVacKind := .positiveAccept
      phase := .strictProved
    }
    expectedKind := .dataBijectionMismatch },
  { label := "NC24-banned-V7DbExtractionWitness"
    policy := baseMockPolicy "NC24" `IxE2EAudit.Tests.bad_banned_v7_db_extraction
    expectedKind := .bannedSymbol },
  { label := "NC25-ioExceptOkProdDone-unused-bytes"
    policy := {
      id := "NC25"
      thmName := `IxE2EAudit.Tests.bad_io_done_unused_bytes
      verifyFn := `IxE2EAudit.Tests.mockVerifyIoProdDone
      returnShape := .ioExceptOkProdDone
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray, `ST.Internal.Void, `IO.RealWorld, `IxE2EAudit.Tests.MockClaim, `Ixon.Env]
      requireNonVac := `IxE2EAudit.Tests.good_mock_io_done_nonvac
      nonVacKind := .positiveAccept
      phase := .strictProved
    }
    expectedKind := .unusedOutputInConclusion },
  { label := "NC26-P0-2-strict-lock-bypass-False-imp"
    policy := baseMockPolicy "NC26" `IxE2EAudit.Tests.strict_lock_bypass
    expectedKind := .vacuousConclusion },
  { label := "NC27-P0-2-conj-bypass-unwhitelisted-prop"
    policy := baseMockPolicy "NC27" `IxE2EAudit.Tests.bad_conj_bypass_unwhitelisted_prop
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC28-P0-2-conj-bypass-forbidden-Type"
    policy := baseMockPolicy "NC28" `IxE2EAudit.Tests.bad_conj_bypass_forbidden_type
    expectedKind := .forbiddenTypeCarrier },
  { label := "NC29-P0-2-conj-bypass-sneaky-def"
    policy := baseMockPolicy "NC29" `IxE2EAudit.Tests.bad_conj_bypass_sneaky_def
    expectedKind := .vacuousConclusion },
  { label := "NC30-P0-2-disconnected-forall-unanchored"
    policy := { baseMockPolicy "NC30" `IxE2EAudit.Tests.bad_conj_disconnected_anchor with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unanchoredConclusion },
  { label := "NC31-P0-2-closed-ground-eq-guard"
    policy := baseMockPolicy "NC31" `IxE2EAudit.Tests.bad_conj_closed_eq_guard
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC32-P1-3-companion-conditional-verify-premise"
    policy := { baseMockPolicy "NC32" `IxE2EAudit.Tests.good_mock_capstone
      (requireNonVac := `IxE2EAudit.Tests.bad_companion_conditional_verify) with
      nonVacKind := .companionTheorem }
    expectedKind := .invalidNonVacWitness },
  { label := "NC33-P1-3-companion-negative-only-false"
    policy := {
      id := "NC33"
      thmName := `IxE2EAudit.Tests.good_mock_bool_capstone
      verifyFn := `IxE2EAudit.Tests.mockVerifyBool
      returnShape := .boolTrue
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray]
      requireNonVac := `IxE2EAudit.Tests.bad_companion_negative_only
      nonVacKind := .companionTheorem
      phase := .strictProved
    }
    expectedKind := .invalidNonVacWitness },
  { label := "NC35-P0-2-conj-trivial-not-false"
    policy := baseMockPolicy "NC35" `IxE2EAudit.Tests.bad_conj_not_false
    expectedKind := .vacuousConclusion },
  { label := "NC36-P0-2-conj-vacuous-lt-zero-guard"
    policy := baseMockPolicy "NC36" `IxE2EAudit.Tests.bad_conj_lt_zero_guard
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC37-Pass4-V1-ne-self-guard"
    policy := { baseMockPolicy "NC37" `IxE2EAudit.Tests.bad_pass4_v1_ne_self with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC38-Pass4-V1-lt-self-guard"
    policy := { baseMockPolicy "NC38" `IxE2EAudit.Tests.bad_pass4_v1_lt_self with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC39-Pass4-V1-mem-nil-guard"
    policy := { baseMockPolicy "NC39" `IxE2EAudit.Tests.bad_pass4_v1_mem_nil with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC40-Pass4-V1-unconstructed-extractor-eq"
    policy := { baseMockPolicy "NC40" `IxE2EAudit.Tests.bad_pass4_v1_unconstructed_extractor with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC41-Pass4-V1-mul-zero-le-guard"
    policy := { baseMockPolicy "NC41" `IxE2EAudit.Tests.bad_pass4_v1_mul_zero_le with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC42-Pass4-V2-or-refl-vacuous"
    policy := { baseMockPolicy "NC42" `IxE2EAudit.Tests.bad_pass4_v2_or_refl with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .vacuousConclusion },
  { label := "NC43-Pass4-V2-or-dead-anchor"
    policy := { baseMockPolicy "NC43" `IxE2EAudit.Tests.bad_pass4_v2_or_dead_anchor with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unanchoredConclusion },
  { label := "NC44-Pass4-V3-sneaky-eq-def-stopConsts"
    policy := { baseMockPolicy "NC44" `IxE2EAudit.Tests.bad_pass4_v3_sneaky_eq_def with
      requiredAnchors := #[`IxE2EAudit.Tests.SneakyEqGuard] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC45-Pass4-V3-sneaky-conj-false-def-stopConsts"
    policy := { baseMockPolicy "NC45" `IxE2EAudit.Tests.bad_pass4_v3_sneaky_conj_false_def with
      requiredAnchors := #[`IxE2EAudit.Tests.SneakyConjFalse] }
    expectedKind := .vacuousConclusion },
  { label := "NC46-Pass4-V3-sneaky-match-def-stopConsts"
    policy := { baseMockPolicy "NC46" `IxE2EAudit.Tests.bad_pass4_v3_sneaky_match_def with
      requiredAnchors := #[`IxE2EAudit.Tests.SneakyMatchWrapper] }
    expectedKind := .vacuousConclusion },
  { label := "NC47-Pass4-V3-sneaky-prop-struct-stopConsts"
    policy := { baseMockPolicy "NC47" `IxE2EAudit.Tests.bad_pass4_v3_sneaky_prop_struct with
      requiredAnchors := #[`IxE2EAudit.Tests.SneakyPropStruct] }
    expectedKind := .vacuousConclusion },
  { label := "NC48-Pass4-V4-exists-lt-self"
    policy := { baseMockPolicy "NC48" `IxE2EAudit.Tests.bad_pass4_v4_exists_lt_self with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC49-Pass4-V4-exists-chosen-guard"
    policy := { baseMockPolicy "NC49" `IxE2EAudit.Tests.bad_pass4_v4_exists_chosen_guard with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC50-Pass4-V4-exists-empty-list-forall"
    policy := { baseMockPolicy "NC50" `IxE2EAudit.Tests.bad_pass4_v4_exists_empty_list_forall with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor] }
    expectedKind := .unwhitelistedPropHyp },
  { label := "NC51-Pass4-V3-sneaky-irreducible-def"
    policy := { baseMockPolicy "NC51" `IxE2EAudit.Tests.bad_pass4_v3_sneaky_irred_def with
      requiredAnchors := #[`IxE2EAudit.Tests.SneakyIrredWrapper] }
    expectedKind := .vacuousConclusion }
]

/-- Result of running the full positive + adversarial negative control self-test suite. -/
structure SelfTestResult where
  passedCount : Nat
  failedMessages : Array String
  logLines : Array String
  deriving Repr

/-- Execute all positive controls + all 18 declaration-level negative controls + 3
programmatic kernel-`Expr` negative controls (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`)
+ baseline vs strict-release check on `v10_exe_argument_capstone`. -/
def runSelfTests : MetaM SelfTestResult := do
  let env ← getEnv
  let mut passed : Nat := 0
  let mut fails : Array String := #[]
  let mut logs : Array String := #[]
  let mut cache : Ix.Kernel.Audit.Cache := {}

  -- Positive Control 1: clean mock capstone with dynamically verified `ClosureManifest.sha256Hex` pin.
  let mockSoundPin ← match computeDeclSpecSha256 env `IxE2EAudit.Tests.MockSound with
    | .ok h => pure h
    | .error e =>
      fails := fails.push s!"PC01: failed to hash MockSound: {e}"
      pure ""
  let posMockPol := baseMockPolicy "PC01-good-mock-capstone" `IxE2EAudit.Tests.good_mock_capstone
    (specHashPins := #[{ declName := `IxE2EAudit.Tests.MockSound, expectedSha256 := mockSoundPin }])
  for mode in #[AuditMode.baseline, AuditMode.strictRelease] do
    let (rep, cache') ← auditCapstone mode posMockPol cache
    cache := cache'
    if rep.status == .passedStrict then
      passed := passed + 1
      logs := logs.push s!"  [OK] PC01 ({repr mode}): good_mock_capstone passed strict lock"
    else
      fails := fails.push s!"PC01 ({repr mode}) unexpectedly failed:\n{rep.render true}"

  -- Positive Control 2: real `.release` `.proved` capstone (`verifyV10ExeArgumentBundle_ok_spec`).
  match IxE2EAudit.Registry.releasePolicies.find? (·.id == "V10ExeArgument-BundleSpec") with
  | none => fails := fails.push "PC02: missing V10ExeArgument-BundleSpec policy"
  | some pol =>
    let (rep, cache') ← auditCapstone .strictRelease pol cache
    cache := cache'
    if rep.status == .passedStrict then
      passed := passed + 1
      logs := logs.push s!"  [OK] PC02 (strictRelease): real `.release` capstone `{pol.thmName}` passed"
    else
      fails := fails.push s!"PC02 unexpectedly failed:\n{rep.render true}"

  -- Positive Control 3: `.boolTrue` mock capstone with pinned VK + positive accept witness.
  let posBoolPol : PremisePolicy := {
    id := "PC03-good-boolTrue"
    thmName := `IxE2EAudit.Tests.good_mock_bool_capstone
    verifyFn := `IxE2EAudit.Tests.mockVerifyBool
    returnShape := .boolTrue
    pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
    allowTypeCarrier := false
    allowedDataTypes := #[`ByteArray]
    requireNonVac := `IxE2EAudit.Tests.good_mock_bool_nonvac
    nonVacKind := .positiveAccept
    phase := .strictProved
  }
  let (repBool, cache') ← auditCapstone .strictRelease posBoolPol cache
  cache := cache'
  if repBool.status == .passedStrict then
    passed := passed + 1
    logs := logs.push "  [OK] PC03 (strictRelease): `.boolTrue` mock capstone passed"
  else
    fails := fails.push s!"PC03 unexpectedly failed:\n{repBool.render true}"

  -- Positive Control 4: `.exceptOkSigma2` mock capstone with pinned VK + positive accept witness.
  let posSigPol : PremisePolicy := {
    id := "PC04-good-sigma2"
    thmName := `IxE2EAudit.Tests.good_mock_sigma2_capstone
    verifyFn := `IxE2EAudit.Tests.mockVerifySigma2
    returnShape := .exceptOkSigma2
    pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
    allowTypeCarrier := false
    allowedDataTypes := #[`ByteArray, `IxE2EAudit.Tests.MockClaim]
    requireNonVac := `IxE2EAudit.Tests.good_mock_sigma2_nonvac
    nonVacKind := .positiveAccept
    phase := .strictProved
  }
  let (repSig, cache') ← auditCapstone .strictRelease posSigPol cache
  cache := cache'
  if repSig.status == .passedStrict then
    passed := passed + 1
    logs := logs.push "  [OK] PC04 (strictRelease): `.exceptOkSigma2` mock capstone passed"
  else
    fails := fails.push s!"PC04 unexpectedly failed:\n{repSig.render true}"

  -- Positive Control 5: `.ioExceptOkProdDone` mock capstone with pinned VK + positive accept witness.
  let posIoPol : PremisePolicy := {
    id := "PC05-good-ioExceptOkProdDone"
    thmName := `IxE2EAudit.Tests.good_mock_io_done_capstone
    verifyFn := `IxE2EAudit.Tests.mockVerifyIoProdDone
    returnShape := .ioExceptOkProdDone
    pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
    allowTypeCarrier := false
    allowedDataTypes := #[`ByteArray, `ST.Internal.Void, `IO.RealWorld, `IxE2EAudit.Tests.MockClaim, `Ixon.Env]
    requireNonVac := `IxE2EAudit.Tests.good_mock_io_done_nonvac
    nonVacKind := .companionTheorem
    phase := .strictProved
  }
  let (repIo, cache') ← auditCapstone .strictRelease posIoPol cache
  cache := cache'
  if repIo.status == .passedStrict then
    passed := passed + 1
    logs := logs.push "  [OK] PC05 (strictRelease): `.ioExceptOkProdDone` mock capstone passed"
  else
    fails := fails.push s!"PC05 unexpectedly failed:\n{repIo.render true}"

  -- Negative Controls 1..18 (real compiled bad theorems).
  for nc in negativeControlCases do
    let (rep, cache') ← auditCapstone .strictRelease nc.policy cache
    cache := cache'
    if !rep.ok && rep.issues.any (·.kind == nc.expectedKind) then
      passed := passed + 1
      logs := logs.push s!"  [CAUGHT] {nc.label} -> {nc.expectedKind.tag}"
    else
      fails := fails.push s!"{nc.label}: expected rejection `{nc.expectedKind.tag}`, got:\n{rep.render true}"

  -- Negative Controls 19..21: programmatic kernel-`Expr` injection of `sorryAx`,
  -- `Lean.ofReduceBool`, and `Lean.trustCompiler` (zero `sorry`/`native_decide` in source!).
  let some (.thmInfo goodInfo) := env.find? `IxE2EAudit.Tests.good_mock_capstone
    | return { passedCount := passed, failedMessages := fails.push "missing good_mock_capstone", logLines := logs }
  let injCases : Array (String × Name × Array Name × Array Name) := #[
    ("NC19-hard-banned-sorryAx-in-proof", `sorryAx, #[``sorryAx], #[`IxE2EAudit.Tests.good_mock_capstone]),
    ("NC20-hard-banned-ofReduceBool-in-proof", `Lean.ofReduceBool, #[`Lean.ofReduceBool], #[]),
    ("NC21-hard-banned-trustCompiler-in-proof", `Lean.trustCompiler, #[`Lean.trustCompiler], #[])
  ]
  for (label, badSym, fakeAxs, fakeOrigins) in injCases do
    let injPol := baseMockPolicy label `IxE2EAudit.Tests.good_mock_capstone
    -- Also test injecting `badSym` directly into a well-typed synthetic hypothesis `Expr`!
    let badDom : Expr :=
      if badSym == ``sorryAx then
        mkApp2 (Expr.const ``sorryAx [Level.succ Level.zero])
          (Expr.sort Level.zero) (Expr.const ``Bool.false [])
      else
        mkApp3 (Expr.const ``Eq [Level.succ Level.zero])
          (Expr.const ``Bool []) (Expr.const badSym []) (Expr.const ``Bool.true [])
    let injectedType := Expr.forallE `hBad badDom goodInfo.type .default
    let (repExpr, cache') ← auditExprWithPolicy .baseline injPol injectedType
      Ix.Kernel.Audit.logicalAxioms #[badSym] #[] cache false
    cache := cache'
    let (repAx, cache'') ← auditExprWithPolicy .baseline injPol goodInfo.type
      (Ix.Kernel.Audit.logicalAxioms ++ fakeAxs) #[badSym] fakeOrigins cache' false
    cache := cache''
    let caughtExpr := !repExpr.ok && repExpr.issues.any (fun i => i.kind == .bannedSymbol)
    let caughtAx := !repAx.ok && repAx.issues.any (fun i => i.kind == .bannedSymbol || i.kind == .nonStandardAxiom)
    if caughtExpr && caughtAx then
      passed := passed + 1
      logs := logs.push s!"  [CAUGHT] {label} -> bannedSymbol & nonStandardAxiom (in baseline & strictRelease)"
    else
      fails := fails.push s!"{label}: failed to catch `{badSym}` (expr={caughtExpr}, ax={caughtAx})"

  -- Negative Control 22: `strictRelease` MUST reject banned `IxCC.Argument.V10.V7KnowledgeSound128`.
  let nc22Pol := baseMockPolicy "NC22-banned-V7KnowledgeSound128"
    `IxE2EAudit.Tests.bad_banned_v7_knowledge_sound_128
  let (rep22, cache') ← auditCapstone .strictRelease nc22Pol cache
  cache := cache'
  if !rep22.ok && rep22.issues.any (fun i => i.kind == .bannedSymbol && i.symbol? == some `IxCC.Argument.V10.V7KnowledgeSound128) then
    passed := passed + 1
    logs := logs.push "  [CAUGHT] NC22-strict-release-rejects-V7KnowledgeSound128 -> bannedSymbol"
  else
    fails := fails.push s!"NC22: strictRelease failed to reject V7KnowledgeSound128:\n{rep22.render true}"

  -- Positive Control 7 (`P1-3`): tightened `.companionTheorem` with genuine acceptance witness
  let posCompPol : PremisePolicy := {
    baseMockPolicy "PC07-good-companion-accept" `IxE2EAudit.Tests.good_mock_capstone
      (requireNonVac := `IxE2EAudit.Tests.good_companion_accept_witness) with
    nonVacKind := .companionTheorem
  }
  let (repComp, cache') ← auditCapstone .strictRelease posCompPol cache
  cache := cache'
  if repComp.status == .passedStrict then
    passed := passed + 1
    logs := logs.push "  [OK] PC07 (strictRelease): tightened `.companionTheorem` positive accept witness passed"
  else
    fails := fails.push s!"PC07 unexpectedly failed:\n{repComp.render true}"

  -- Negative Control 34 (`P1-3`): fail-closed budget truncation on `scanBannedInExpr` & `normalizePremise`
  let scanTrunc := scanBannedInExpr env #[] goodInfo.type 1
  let normTrunc ← normalizePremise #[] {} goodInfo.type false true 0
  if scanTrunc.truncated && normTrunc.truncated then
    passed := passed + 1
    logs := logs.push "  [CAUGHT] NC34-P1-3-budget-truncation -> fail-closed truncated=true (scanBannedInExpr & normalizePremise)"
  else
    fails := fails.push s!"NC34: expected truncated=true for both scanBannedInExpr (got {scanTrunc.truncated}) and normalizePremise (got {normTrunc.truncated})"

  return { passedCount := passed, failedMessages := fails, logLines := logs }

/-- Construct a minimal `Init.Prelude` kernel environment extended with `e909WitnessEntry : Nat → Nat := fun n => n`
for fast (<5 s) live `Lean → 64B B2M16 .ixe → Mode 0x03 → E9 09` compilation without scanning Mathlib. -/
private def mkE909WitnessEnv : IO (Lean.Environment × List (Lean.Name × Lean.ConstantInfo)) := do
  let baseEnv ← Lean.importModules #[{ module := `Init }] {}
  let natExpr := Lean.Expr.const `Nat []
  let decl : Lean.Declaration := .defnDecl {
    name := `IxE2EAudit.Tests.e909WitnessEntry
    levelParams := []
    type := Lean.Expr.forallE `n natExpr natExpr .default
    value := Lean.Expr.lam `n natExpr (.bvar 0) .default
    hints := .abbrev
    safety := .safe
  }
  let kenv ← match baseEnv.toKernelEnv.addDecl {} decl with
    | .ok e => pure e
    | .error _ => throw (IO.userError "PC06: kernel rejected e909WitnessEntry")
  let env := Lean.Environment.ofKernelEnv kenv
  let consts := Ix.EnvScope.collectSelectedDeps env [`IxE2EAudit.Tests.e909WitnessEntry]
  return (env, consts)

/-- Live compiled-binary non-vacuity regression for conjunct `(3)` of `v10_exe_argument_capstone`
(`#581`): compiles `e909WitnessEntry : Nat → Nat` live via `Ix.CompileM.compileAndFinalize` into
a 64-byte `B2M16` `.ixe` artifact, compiles that artifact into a real Mode-`0x03` grounded x86-64
ELF64 executable, strips its Mode-`0x03` trailer, re-wraps its canonical core into a real `E9 09`
executable via `mkConcreteE909CertForCore` + `attachTrailer`, and verifies live that:
1. `verifyUnifiedCertAgainstElfV1` accepts the real `E9 09` binary,
2. old `verifyCellsExeBytesGrounded` on the stripped `E9 09` core FAILS (confirming Carbon's
   adversarial vacuity finding `#581`),
3. new `verifyCellsCoreGrounded` on the stripped `E9 09` core + Mode-`0x03` payload SUCCEEDS
   (proving conjunct `(3)` is concretely inhabited on a real compiled `E9 09` binary!), and
4. `b2m16Pure (zeroShdr e909Core) == verCert.payload.coreB2m16Root`. -/
def verifyConcreteE909Conjunct3NonVacuity : IO (Except String String) := do
  let (leanEnv, consts) ← mkE909WitnessEnv
  let envBytes ← match ← Ix.CompileM.compileAndFinalize leanEnv consts 2 false
      (defaultRoles := true) (binderData := .inline) (allowedAliases := none) with
    | .ok (_, .done _ bs) => pure bs
    | .ok (_, .failed e) => return .error s!"compileAndFinalize failed: {e}"
    | .ok (_, .refused) => return .error "compileAndFinalize refused"
    | .error e => return .error s!"compileAndFinalize error: {e}"
  let limits := IxCC.Src.KernelFront.defaultLimits
  return (do
    let env ← IxCC.Recheck.decodeEnvAt envBytes limits
    let chosen ← IxCC.Src.AutoHints.resolveRoots env ["IxE2EAudit.Tests.e909WitnessEntry"]
    let acc ← (IxCC.Src.KernelFront.accept env limits).mapError (·.report)
    let pins := IxCC.Src.KernelFront.pinsOfTable acc.table
    let proposals := IxCC.Src.AutoHints.discover env pins
    let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
    let hints : IxCC.Src.Hints := { roots := namedRoots, proposals }
    let eqBytes := hints.encode
    let inp ← (IxCC.Recheck.ingressHints envBytes hints [] limits).mapError (·.render)
    let cfg := { IxCC.Recheck.Config.forInput {} inp with isa := some .base }
    let (lib, cert, art) ← (IxCC.Recheck.RcReplay.produceOptCellsPrepared cfg inp).mapError (·.render)
    let certBytes := IxCC.Recheck.RcReplay.encodeCellsOpt cert
    let scScalar := IxCC.SrcShape.Produce.produceAll art.src (art.src.roots.map (·.2))
    let rootOkScalar :=
      match art.src.roots.head? with
      | some (_, rootCId) =>
        match IxCC.Correct.resTy art.src rootCId with
        | some res =>
          IxCC.Correct.shapeRootB art.src scScalar rootCId
            (IxCC.Correct.arityOf art.src rootCId) res
        | none => false
      | none => false
    let sc :=
      if IxCC.SrcShape.certOk art.src scScalar &&
          rootOkScalar &&
          IxCC.Exe.Cert.cellsExtraUserRootsOkB art.src scScalar lib.nUser &&
          IxCC.Exe.Cert.cellsBoolEnumOkB art.src scScalar &&
          IxCC.Exe.Cert.cellsEntriesShapeOkB art.src scScalar lib.entries then
        scScalar
      else
        IxCC.SrcShape.Produce.produceAllT art.src (art.src.roots.map (·.2))
    let shapeBytes := IxCC.Shape.Codec.encode sc
    let (shipped, _) ← (IxCC.Exe.Cert.buildCellsGroundedExe inp [] true false certBytes art {}
      envBytes eqBytes shapeBytes).mapError (·.render)
    let _ ← (IxCC.Exe.Cert.verifyCellsExeBytesGrounded shipped none none limits {}).mapError (·.render)
    let (coreSz, payloadBytes) ← (IxCC.Exe.Cert.extractTrailerStrict shipped).mapError (·.render)
    let core := IxCC.X86.Exe.Cert.zeroShdr (shipped.extract 0 coreSz)
    let e909Cert := IxCC.Argument.V10.mkConcreteE909CertForCore core
    let e909CertBytes := IxCC.Recheck.BinaryCert.encodeUnifiedV1 e909Cert
    let e909Image ← (IxCC.X86.Exe.Cert.attachTrailer core e909CertBytes).mapError (·.render)
    let e909Core := e909Image.extract 0 core.size
    let verCert ← IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1 e909Image core.size e909CertBytes
    match IxCC.Exe.Cert.verifyCellsExeBytesGrounded e909Core none none limits {} with
    | .ok _ => throw "old verifyCellsExeBytesGrounded unexpectedly accepted stripped E9 09 core"
    | .error _ => pure ()
    let vgCore ← (IxCC.Argument.V10.verifyCellsCoreGrounded e909Core payloadBytes none none limits {}).mapError
      (·.render)
    let actualRoot := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr e909Core)
    if actualRoot != verCert.payload.coreB2m16Root then
      throw "B2M16(zeroShdr(e909Core)) mismatch against verified E9 09 cert"
    pure s!"e909WitnessEntry real E9 09 binary verified (ixe={envBytes.size}B, core={core.size}B, e909={e909Image.size}B, payload={payloadBytes.size}B, target={vgCore.claim.target})")

-- Compile-time `#guard`-equivalent enforcement: elaboration of `IxE2EAudit.Tests` FAILS
-- unless EVERY positive control passes AND EVERY adversarial negative control is caught!
set_option maxHeartbeats 0 in
run_cmd do
  let res ← liftTermElabM runSelfTests
  unless res.failedMessages.isEmpty do
    throwError m!"IxE2EAudit.Tests self-test failures ({res.failedMessages.size}):\n{"\n".intercalate res.failedMessages.toList}"
  unless res.passedCount ≥ 54 do
    throwError m!"IxE2EAudit.Tests expected at least 54 verified controls, got {res.passedCount}"
  match ← verifyConcreteE909Conjunct3NonVacuity with
  | .ok _ => pure ()
  | .error err =>
    throwError m!"IxE2EAudit.Tests PC06 live E9 09 conjunct-(3) non-vacuity regression failed: {err}"

end IxE2EAudit.Tests
