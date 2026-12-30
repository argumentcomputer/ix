import Ix.CompileCertified
import Ix.Cert.CompileCorrect
import Ix.Cert.CompileCorrectProof
import IxCK.Ixon.Verify.Framing
import IxCK.Ixon.Verify.ConstantTables

/-! # Certified written artifacts and §7 circuit-metadata validation

This module proves the soundness foundation for the output produced by
`Ix.CompileM.compileAndFinalize`, including optional Ixon §7 circuit metadata:

1. **§7 circuit-metadata validation (`validateCircuitMeta_ok`,
   `checkCircuitMetaAnon_ok`, `validateFinalized_ok`).** Every address in
   `byAddress` and `guesses` (`subject`, `checker`, `theoremAddr`, and optional
   `compAddr`) is 32 bytes and present in `artifact.consts`; `CircuitMeta`
   round-trips canonically through `Ixon.CircuitMeta.serSection` and
   `Ixon.runGetExact Ixon.CircuitMeta.getSection` with exact EOF; and
   `checkCircuitMetaAnon` forbids diagnostic guess names when `artifact.named`
   is empty.
2. **Serialization framing (`serEnvWithCircuitMeta_none`,
   `serEnvWithCircuitMeta_some_eq_append`, `serEnvWithCircuitMeta_some_iff`).**
   With `none`, `Ixon.serEnvWithCircuitMeta` equals `Ixon.serEnv`. With
   `some cm`, it equals `Ixon.serEnv` followed by
   `Ixon.appendCircuitMetaSection`, succeeding with `bytes` if and only if
   `Ixon.serEnv env = .ok envBytes`, `Ixon.CircuitMeta.serSection cm = .ok sec`,
   and `bytes = envBytes ++ sec`.
3. **Finalization extension (`finalizedExtendsAnon_sound`,
   `finalizedExtends_sound`).** `finalizedExtendsAnon` guarantees `artifact`
   preserves every constant of `ixe` (same address, `rawBytes`, and decoded
   `get?`), every blob, every anonymous reducibility hint, `main`, exact
   `assumptions` membership, and any pre-existing `roleBinding` (valid after
   both `finalize` and `--anon` stripping). `finalizedExtends` additionally
   guarantees every published `(name, named)` entry of `ixe.named` survives in
   `artifact.named` with the exact same structural key and address.
4. **Compiler-correctness transfer (`compileCorrect_transfer_anon`,
   `compileCorrect_transfer`, `compileCorrect_transfer_checked`).**
   Instantiating `Ix.Cert.ReaderStreamsTrace.compileCorrect`, when
   `compileReport env = .ok (ixe, failures)` satisfies `CompileCorrect`'s
   premises and `finalizedExtends` (or `finalizedExtendsAnon`) holds for
   `artifact`, every published constant of `sub`, every record in the accepted
   closure `order` (with literal equality `recordsOf artifact order = recordsOf
   ixe order`), every referenced blob, every reducibility hint, and every
   reading in `ReadingCovers` survives in `artifact` at the identical address
   with identical `rawBytes`, decoded `Ixon.Constant` (`recordAt`), and
   `Address.blake3Pure` authenticity. For unstripped artifacts
   (`finalizedExtends`), `Published artifact sub` and exact published address
   preservation hold as well.
5. **Link to `compileAndFinalize` (`compileAndFinalize_done`,
   `WrittenBytesSpecAt`, `WrittenBytesSpec`, `EnvWireEq`, `envWireEqB_sound`,
   `compileWritten_sound_anon`, `compileWritten_sound`,
   `compileWritten_sound_checked`, `compileWritten_sound_live`).** Unfolds
   `compileAndFinalize` directly on the `.done artifact bytes` outcome,
   extracting the `compileReport` witness from `Ix.Compile.ReadyCompile.reportIO`,
   all live R56 checks (`defaultTable`, `roleEvidenceCheck`, `artifactCheck`,
   `checkSourceCollapsedBundledAt`, optional `aliasFiberAuditCheck`,
   `finalizeExtendsCheck`, `finalizedExtends`), post-`strip`
   `finalizedExtendsAnon`, `validateFinalized`, `checkCircuitMetaAnon`,
   `Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes` (with the canonical §7
   suffix decomposition and post-`strip` `CircuitMetaValid artifact cm` when
   `cm? = some cm`), and live decoded round-trip equality unpacked by
   `envWireEqB_sound` into structural `EnvWireEq artifact decoded`. In
   `compileWritten_sound_live`, a single existential `(t, envQ, preStrip, cm?,
   decoded)` ties every post-compile, post-`strip` (`PreservesPublishedClosure`
   on both `preStrip` and `artifact`, closing the `--anon` gap), serialization
   (`WrittenBytesSpecAt`), and wire-decoding (`EnvWireEq`) conclusion together.

## Remaining gaps

- **CLI pre-stage and non-default modes.** CLI seed selection, equation
  closure, role-support pre-closure, atomic file publication (`writeAtomic`),
  and non-default `compileAndFinalize` configurations (`allowPartial = true`,
  `defaultRoles = false`, `binderData = .off` / `.post`) are outside
  `compileWritten_sound_live` (which covers `allowPartial = false`,
  `defaultRoles = true`, `binderData = .inline`).
- **`prepareCertified` and `canonInput` front-end translation.**
  `compileWritten_sound_live` records `prepareCertified source constants = .ok
  (out.prepared, out.annotated)` and anchors `sub := closure (canonInput
  out.prepared.toArray workers) (logicalRoots out.prepared)`, without proving
  semantic refinement of Lean's kernel `Environment` through `prepareCertified`
  or `canonInput`.
- **`partial`/`unsafe` exclusion from `logicalRoots`.**
  `Ix.CompileM.LiveChecks.logicalRoots` restricts `sub` to safe logical roots,
  so `partial` and `unsafe` declarations outside `sub` are excluded from
  `checkSourceCollapsedBundledAt` and `IxonCommutesCovering`.
- **Existential admission fuel and `out.env` anchoring.** `IxonAcceptsRef`
  carries an existential admission-limits witness `limits'`. While
  `IxonCommutesCovering` and `Published` hold directly on `preStrip`,
  `PreservesPublishedClosure` anchors `IxonAcceptsRef`, `admissionContext`, and
  `readingAt` at `out.env` while transferring exact `recordsOf`, `rawBytes`,
  `recordAt`, `Address.blake3Pure` authenticity, blobs, and hints to both
  `preStrip` and post-`strip` `artifact` (even under `--anon`), and `EnvWireEq`
  transfers them identically to wire-decoded `decoded`.
- **Post-hoc wire round-trip rather than universal §1–§6 codec inversion.**
  `Ix.Cert` does not prove universal `deEnvWithCircuitMeta
  (serEnvWithCircuitMeta artifact cm?) = .ok (artifact, cm?)` for arbitrary
  inputs (sections §1–§6 use `Address.blake3` FFI and `partial` helpers);
  instead `compileAndFinalize` validates the actual serialized `bytes` live via
  `checkDecodedRoundTrip`, and `envWireEqB_sound` unpacks acceptance into
  structural `EnvWireEq artifact decoded` and exact `cm?' = cm?`.
-/

namespace Ix.Cert

open Ix.Kernel (SetTheory)

universe w

/-! ## Local lawfulness of derived `BEq` instances -/

section LocalLawfulBEq

private local instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h :=
    congrArg Address.hash (Address.beq_iff_eq.mp (show (Address.mk a == Address.mk b) = true from h))
  rfl {a} := show (Address.mk a == Address.mk a) = true from Address.beq_iff_eq.mpr rfl

private local instance : LawfulBEq Ixon.CircuitInlinePolicy where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance : LawfulBEq Ixon.CircuitRangeCheckMode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance : LawfulBEq Ixon.CircuitRepr where
  eq_of_beq {a b} h := by
    cases a with
    | limbs c1 b1 =>
      cases b <;> try cases h
      change ((c1 == _) && (b1 == _)) = true at h; simp_all
    | flatArray n1 =>
      cases b <;> try cases h
      change (n1 == _) = true at h; simp_all
    | _ => cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a with
    | limbs c b => change ((c == c) && (b == b)) = true; simp
    | flatArray n => change (n == n) = true; simp
    | _ => rfl

private local instance : LawfulBEq Ixon.CircuitFnSchedule where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitFnSchedule.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitFnSchedule.beq]; simp

private local instance : LawfulBEq Ixon.CircuitBudget where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitBudget.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitBudget.beq]; simp

private local instance : LawfulBEq Ixon.CircuitAiurConfig where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitAiurConfig.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitAiurConfig.beq]; simp

private local instance : LawfulBEq Ixon.CircuitGuessMeta where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitGuessMeta.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitGuessMeta.beq]; simp

private theorem circuitMeta_eq_of_beq {a b : Ixon.CircuitMeta} (h : (a == b) = true) : a = b := by
  cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitMeta.beq] at h; simp_all

private local instance : LawfulBEq Lean.ReducibilityHints where
  eq_of_beq {a b} h := by
    cases a with
    | regular n1 =>
      cases b <;> try cases h
      change (n1 == _) = true at h; simp_all
    | _ => cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a with
    | regular n => change (n == n) = true; simp
    | _ => rfl

private local instance : LawfulBEq Ixon.RoleBinding where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRoleBinding.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRoleBinding.beq]; simp

private local instance : LawfulBEq Ix.DefKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance : LawfulBEq Ix.DefinitionSafety where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance : LawfulBEq Ix.QuotKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem univ_eq_of_beq : ∀ {a b : Ixon.Univ}, (a == b) = true → a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> first | rfl | cases h
  | succ x ih =>
    intro b h; cases b <;> try cases h
    exact congrArg _ (ih (show (x == _) = true from h))
  | max x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | max y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | imax x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | imax y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | var x =>
    intro b h; cases b <;> try cases h
    exact congrArg _ (beq_iff_eq.mp (show (x == _) = true from h))

private theorem univ_beq_refl : ∀ a : Ixon.Univ, (a == a) = true := by
  intro a
  induction a with
  | zero => rfl
  | succ _ ih => exact ih
  | max x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | imax x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | var x => exact beq_self_eq_true x

private local instance : LawfulBEq Ixon.Univ where
  eq_of_beq := univ_eq_of_beq
  rfl := univ_beq_refl _

private theorem expr_eq_of_beq : ∀ {a b : Ixon.Expr}, (a == b) = true → a = b := by
  intro a
  induction a with
  | sort x => intro b h; cases b with | sort y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | var x => intro b h; cases b with | var y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | ref x1 x2 =>
    intro b h; cases b with
    | ref y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | recur x1 x2 =>
    intro b h; cases b with
    | recur y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | prj x1 x2 x3 ih =>
    intro b h; cases b with
    | prj y1 y2 y3 =>
      have h' : ((x1 == y1) && ((x2 == y2) && (x3 == y3))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2.1, ih h'.2.2]
    | _ => cases h
  | str x => intro b h; cases b with | str y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | nat x => intro b h; cases b with | nat y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | app x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | app y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | lam x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | lam y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | all x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | all y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    intro b h; cases b with
    | letE y1 y2 y3 y4 y5 =>
      have h' : ((x1 == y1) && ((x2 == y2) && ((x3 == y3) && ((x4 == y4) && (x5 == y5))))) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases h' with ⟨e1, e2, e3, e4, e5⟩
      rw [beq_iff_eq.mp e1, beq_iff_eq.mp e2, ih1 e3, ih2 e4, ih3 e5]
    | _ => cases h
  | share x => intro b h; cases b with | share y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h

private theorem expr_beq_refl : ∀ a : Ixon.Expr, (a == a) = true := by
  intro a
  induction a with
  | sort x | var x | str x | nat x | share x => exact beq_self_eq_true x
  | ref x1 x2 | recur x1 x2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [beq_self_eq_true, beq_self_eq_true]; rfl
  | prj x1 x2 x3 ih =>
    show ((x1 == x1) && ((x2 == x2) && (x3 == x3))) = true
    rw [beq_self_eq_true, beq_self_eq_true, ih]; rfl
  | app x1 x2 ih1 ih2 | lam x1 x2 ih1 ih2 | all x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    show ((x1 == x1) && ((x2 == x2) && ((x3 == x3) && ((x4 == x4) && (x5 == x5))))) = true
    rw [beq_self_eq_true, beq_self_eq_true, ih1, ih2, ih3]; rfl

private local instance : LawfulBEq Ixon.Expr where
  eq_of_beq := expr_eq_of_beq
  rfl := expr_beq_refl _

private local instance : LawfulBEq Ixon.Definition where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqDefinition.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqDefinition.beq]; simp

private local instance : LawfulBEq Ixon.RecursorRule where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRecursorRule.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRecursorRule.beq]; simp

private local instance : LawfulBEq Ixon.Recursor where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRecursor.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRecursor.beq]; simp

private local instance : LawfulBEq Ixon.Axiom where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqAxiom.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqAxiom.beq]; simp

private local instance : LawfulBEq Ixon.Quotient where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqQuotient.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqQuotient.beq]; simp

private theorem fieldModes_toArray_inj {n : Nat} {a b : Ixon.FieldModes n}
    (h : a.toArray = b.toArray) : a = b := by
  cases a with
  | inherited =>
    cases b with
    | inherited => rfl
    | listed modes hs =>
      simp only [Ixon.FieldModes.toArray] at h
      rw [← h] at hs
      simp at hs
  | listed modes hs =>
    cases b with
    | inherited =>
      simp only [Ixon.FieldModes.toArray] at h
      rw [h] at hs
      simp at hs
    | listed modes' _ =>
      simp only [Ixon.FieldModes.toArray] at h
      cases modes; cases modes'
      simp only at h
      subst h
      rfl

private local instance : LawfulBEq Ixon.Constructor where
  eq_of_beq {a b} h := by
    cases a with
    | mk u1 l1 c1 p1 f1 fm1 t1 =>
      cases b with
      | mk u2 l2 c2 p2 f2 fm2 t2 =>
        have h' : (((((((u1 == u2) && (l1 == l2)) && (c1 == c2)) && (p1 == p2)) && (f1 == f2)) &&
            (fm1.toArray == fm2.toArray)) && (t1 == t2)) = true := h
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rcases h' with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hfm⟩, rfl⟩
        rw [fieldModes_toArray_inj hfm]
  rfl {a} := by
    cases a with
    | mk u l c p f fm t =>
      show (((((((u == u) && (l == l)) && (c == c)) && (p == p)) && (f == f)) &&
        (fm.toArray == fm.toArray)) && (t == t)) = true
      simp

private local instance : LawfulBEq Ixon.Inductive where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqInductive.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqInductive.beq]; simp

private local instance : LawfulBEq Ixon.InductiveProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqInductiveProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqInductiveProj.beq]; simp

private local instance : LawfulBEq Ixon.ConstructorProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstructorProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqConstructorProj.beq]; simp

private local instance : LawfulBEq Ixon.RecursorProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRecursorProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRecursorProj.beq]; simp

private local instance : LawfulBEq Ixon.DefinitionProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqDefinitionProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqDefinitionProj.beq]; simp

private local instance : LawfulBEq Ixon.MutConst where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by cases a <;> (rename_i x; exact beq_self_eq_true x)

private local instance : LawfulBEq Ixon.ConstantInfo where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by cases a <;> (rename_i x; exact beq_self_eq_true x)

private local instance : LawfulBEq Ixon.BinderNode where
  eq_of_beq {a b} h := by
    cases a with
    | ifAllZero ps1 m1 =>
      cases b with
      | ifAllZero ps2 m2 =>
        have h' : ((ps1 == ps2) && (m1 == m2)) = true := h
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]
      | _ => cases h
    | _ => cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by
    cases a with
    | ifAllZero ps m =>
      show ((ps == ps) && (m == m)) = true
      rw [beq_self_eq_true, beq_self_eq_true]; rfl
    | _ => rename_i x; exact beq_self_eq_true x

private local instance : LawfulBEq Ixon.BinderBlock where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqBinderBlock.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqBinderBlock.beq]; simp

private local instance : LawfulBEq Ixon.Constant where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstant.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqConstant.beq]; simp

private theorem const_eq_of_beq {a b : Ixon.Constant} (h : (a == b) = true) : a = b :=
  eq_of_beq h

private theorem const_beq_refl (a : Ixon.Constant) : (a == a) = true :=
  beq_self_eq_true a

private theorem hint_eq_of_beq {a b : Lean.ReducibilityHints} (h : (a == b) = true) : a = b :=
  eq_of_beq h

private theorem hint_beq_refl (a : Lean.ReducibilityHints) : (a == a) = true :=
  beq_self_eq_true a

private theorem opt_const_eq_of_beq {x y : Option Ixon.Constant} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h | (exact congrArg some (const_eq_of_beq h))

private theorem opt_const_beq_refl (x : Option Ixon.Constant) : (x == x) = true := by
  cases x <;> first | rfl | exact const_beq_refl _

private theorem opt_hint_eq_of_beq {x y : Option Lean.ReducibilityHints} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h | (exact congrArg some (hint_eq_of_beq h))

/-! ## §7 circuit-metadata validation soundness -/

/-- Validated §7 circuit metadata against `artifact`: every referenced address
is 32 bytes and present in `artifact.consts`, and `Ixon.CircuitMeta.serSection`
round-trips canonically through `Ixon.CircuitMeta.getSection` with exact EOF. -/
structure CircuitMetaValid (artifact : Ixon.Env) (cm : Ixon.CircuitMeta) : Prop where
  byAddress : ∀ p ∈ cm.byAddress, p.1.hash.size = 64 ∧ artifact.consts.contains p.1 = true
  guesses : ∀ g ∈ cm.guesses,
    g.subject.hash.size = 64 ∧ artifact.consts.contains g.subject = true ∧
    g.checker.hash.size = 64 ∧ artifact.consts.contains g.checker = true ∧
    g.theoremAddr.hash.size = 64 ∧ artifact.consts.contains g.theoremAddr = true ∧
    ∀ ca, g.compAddr = some ca → ca.hash.size = 64 ∧ artifact.consts.contains ca = true
  roundTrip : ∃ sec : ByteArray,
    Ixon.CircuitMeta.serSection cm = .ok sec ∧
    Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
    ∃ st, Ixon.CircuitMeta.getSection.run { idx := 0, bytes := sec } = .ok cm st ∧
      st.idx = sec.size

/-- `CircuitMetaValid` is monotone under preserving constant membership (for
instance across `--anon` stripping that leaves `consts` intact). -/
theorem CircuitMetaValid.mono {a₁ a₂ : Ixon.Env} {cm : Ixon.CircuitMeta}
    (hsub : ∀ addr, a₁.consts.contains addr = true → a₂.consts.contains addr = true)
    (h : CircuitMetaValid a₁ cm) : CircuitMetaValid a₂ cm where
  byAddress p hp := let ⟨hsz, hm⟩ := h.byAddress p hp; ⟨hsz, hsub _ hm⟩
  guesses g hg := by
    obtain ⟨s1, s2, c1, c2, t1, t2, hcomp⟩ := h.guesses g hg
    refine ⟨s1, hsub _ s2, c1, hsub _ c2, t1, hsub _ t2, fun ca hca => ?_⟩
    obtain ⟨k1, k2⟩ := hcomp ca hca
    exact ⟨k1, hsub _ k2⟩
  roundTrip := h.roundTrip

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem checkCircuitMetaAddr_ok {artifact : Ixon.Env} {ctx : String} {addr : Address}
    (h : Ix.CompileM.checkCircuitMetaAddr artifact ctx addr = .ok ()) :
    addr.hash.size = 64 ∧ artifact.consts.contains addr = true := by
  unfold Ix.CompileM.checkCircuitMetaAddr at h
  by_cases hsz : addr.hash.size = 64
  · by_cases hmem : artifact.consts.contains addr = true
    · exact ⟨hsz, hmem⟩
    · simp [hsz, hmem, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem list_forIn_except_unit_ok {α : Type} {f : α → Except String Unit} :
    ∀ (l : List α),
      (forIn (m := Except String) l PUnit.unit fun x _ => f x >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
        .ok PUnit.unit →
      ∀ x ∈ l, f x = .ok ()
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
    rw [List.forIn_cons] at h
    cases ha : f a with
    | error _ => simp [ha, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [ha, bind, Except.bind, pure, Except.pure] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact list_forIn_except_unit_ok l h x hx

private theorem array_forIn_except_unit_ok {α : Type} {f : α → Except String Unit}
    {xs : Array α}
    (h : (forIn (m := Except String) xs PUnit.unit fun x _ => f x >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
      .ok PUnit.unit) :
    ∀ x ∈ xs, f x = .ok () := by
  rw [← Array.forIn_toList] at h
  intro x hx
  exact list_forIn_except_unit_ok xs.toList h x hx.val

/-- **Soundness of `validateCircuitMeta`**: success yields address width and
membership for every `byAddress` and `guesses` entry plus exact-EOF canonical
§7 round-trip back to the exact same `CircuitMeta`. -/
theorem validateCircuitMeta_ok {artifact : Ixon.Env} {cm : Ixon.CircuitMeta}
    (h : Ix.CompileM.validateCircuitMeta artifact cm = .ok ()) :
    CircuitMetaValid artifact cm := by
  unfold Ix.CompileM.validateCircuitMeta at h
  obtain ⟨u₁, hByAddr, h⟩ := except_bind_ok h
  cases u₁
  obtain ⟨u₂, hGuesses, h⟩ := except_bind_ok h
  cases u₂
  obtain ⟨sec, hSer, h⟩ := except_bind_ok h
  obtain ⟨cm', hGet, h⟩ := except_bind_ok h
  dsimp only at h
  have hcm : cm' = cm := by
    by_cases hbeq : (cm' == cm) = true
    · exact circuitMeta_eq_of_beq hbeq
    · simp [hbeq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  subst hcm
  have hByAddr' : ∀ p ∈ cm'.byAddress, p.1.hash.size = 64 ∧ artifact.consts.contains p.1 = true := by
    have hall := array_forIn_except_unit_ok
      (f := fun p : Address × Ixon.CircuitFnSchedule =>
        Ix.CompileM.checkCircuitMetaAddr artifact "byAddress" p.1)
      hByAddr
    intro p hp
    exact checkCircuitMetaAddr_ok (hall p hp)
  have hGuesses' : ∀ g ∈ cm'.guesses,
      g.subject.hash.size = 64 ∧ artifact.consts.contains g.subject = true ∧
      g.checker.hash.size = 64 ∧ artifact.consts.contains g.checker = true ∧
      g.theoremAddr.hash.size = 64 ∧ artifact.consts.contains g.theoremAddr = true ∧
      ∀ ca, g.compAddr = some ca → ca.hash.size = 64 ∧ artifact.consts.contains ca = true := by
    let checkG : Ixon.CircuitGuessMeta → Except String Unit := fun g =>
      Ix.CompileM.checkCircuitMetaAddr artifact "guess.subject" g.subject >>= fun _ =>
      Ix.CompileM.checkCircuitMetaAddr artifact "guess.checker" g.checker >>= fun _ =>
      Ix.CompileM.checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr >>= fun _ =>
      match g.compAddr with
      | some ca => Ix.CompileM.checkCircuitMetaAddr artifact "guess.comp" ca
      | none => pure ()
    have hGuesses' : forIn (m := Except String) cm'.guesses PUnit.unit
        (fun g _ => checkG g >>= fun _ => pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
      have hf : (fun (g : Ixon.CircuitGuessMeta) (_ : PUnit) =>
          checkG g >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
          (fun (g : Ixon.CircuitGuessMeta) (_ : PUnit) =>
            Ix.CompileM.checkCircuitMetaAddr artifact "guess.subject" g.subject >>= fun _ =>
            Ix.CompileM.checkCircuitMetaAddr artifact "guess.checker" g.checker >>= fun _ =>
            Ix.CompileM.checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr >>= fun _ =>
            match g.compAddr with
            | some ca =>
              Ix.CompileM.checkCircuitMetaAddr artifact "guess.comp" ca >>= fun _ =>
              pure (ForInStep.yield PUnit.unit)
            | _ => pure (ForInStep.yield PUnit.unit)) := by
        funext g _
        dsimp only [checkG]
        cases Ix.CompileM.checkCircuitMetaAddr artifact "guess.subject" g.subject with
        | error _ => rfl
        | ok _ =>
          cases Ix.CompileM.checkCircuitMetaAddr artifact "guess.checker" g.checker with
          | error _ => rfl
          | ok _ =>
            cases Ix.CompileM.checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr with
            | error _ => rfl
            | ok _ => cases g.compAddr <;> rfl
      rw [← hGuesses]
      exact congrArg (forIn (m := Except String) cm'.guesses PUnit.unit) hf
    have hall := array_forIn_except_unit_ok (f := checkG) hGuesses'
    intro g hg
    have hgOk := hall g hg
    dsimp only [checkG] at hgOk
    obtain ⟨_, hs, hgOk⟩ := except_bind_ok hgOk
    obtain ⟨_, hc, hgOk⟩ := except_bind_ok hgOk
    obtain ⟨_, ht, hgOk⟩ := except_bind_ok hgOk
    obtain ⟨s1, s2⟩ := checkCircuitMetaAddr_ok hs
    obtain ⟨c1, c2⟩ := checkCircuitMetaAddr_ok hc
    obtain ⟨t1, t2⟩ := checkCircuitMetaAddr_ok ht
    refine ⟨s1, s2, c1, c2, t1, t2, fun ca hca => ?_⟩
    rw [hca] at hgOk
    exact checkCircuitMetaAddr_ok hgOk
  obtain ⟨st, hrun, hidx⟩ := Ixon.Verify.runGetExact_complete hGet
  exact ⟨hByAddr', hGuesses', sec, hSer, hGet, st, hrun, hidx⟩

/-- **Soundness of `checkCircuitMetaAnon`**: when `artifact.named` is empty, no
guess entry carries a diagnostic name. -/
theorem checkCircuitMetaAnon_ok {artifact : Ixon.Env} {cm : Ixon.CircuitMeta}
    (h : Ix.CompileM.checkCircuitMetaAnon artifact (some cm) = .ok ())
    (hempty : artifact.named.isEmpty = true) :
    ∀ g ∈ cm.guesses, g.name = none := by
  unfold Ix.CompileM.checkCircuitMetaAnon at h
  simp only [hempty, Bool.true_and] at h
  cases hany : cm.guesses.any (·.name.isSome) with
  | true => simp [hany] at h
  | false =>
    intro g hg
    have hnone := Array.any_eq_false.mp hany
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hg
    cases hn : cm.guesses[i].name with
    | none => rfl
    | some _ =>
      have := hnone i hi
      simp [hn] at this

/-- **Soundness of `validateFinalized`**: success guarantees mode-check
acceptance whenever `annotated = true`, and `CircuitMetaValid artifact cm`
whenever `circuitMeta? = some cm` (regardless of `annotated`). -/
theorem validateFinalized_ok {annotated : Bool} {modeCheck : Ix.CompileM.ModeChecker}
    {artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta}
    (h : Ix.CompileM.validateFinalized annotated modeCheck artifact cm? = .ok ()) :
    (annotated = true → ∃ msg, modeCheck artifact = .ok msg) ∧
    (∀ cm, cm? = some cm → CircuitMetaValid artifact cm) := by
  unfold Ix.CompileM.validateFinalized at h
  dsimp only at h
  cases annotated with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(fun ha => nomatch ha), fun cm hcm => validateCircuitMeta_ok (by rwa [hcm] at h)⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨msg, hmsg, hMeta⟩ := except_bind_ok h
    exact ⟨fun _ => ⟨msg, hmsg⟩, fun cm hcm => validateCircuitMeta_ok (by rwa [hcm] at hMeta)⟩

/-! ## §7 framing of `Ixon.serEnvWithCircuitMeta` -/

/-- With `none`, `Ixon.serEnvWithCircuitMeta` is definitionally `Ixon.serEnv`. -/
theorem serEnvWithCircuitMeta_none (env : Ixon.Env) :
    Ixon.serEnvWithCircuitMeta env none = Ixon.serEnv env := rfl

private theorem putSection_run (cm : Ixon.CircuitMeta) (before : ByteArray) :
    ((Ixon.CircuitMeta.putSection cm).run).run before =
      match Ixon.CircuitMeta.serSection cm with
      | .ok sec => (.ok (), before ++ sec)
      | .error e => (.error e, before) := by
  cases hp : Ixon.CircuitMeta.serPayload cm with
  | error e =>
    have h0 : ∀ buf, ((Ixon.CircuitMeta.putSection cm).run).run buf = (.error e, buf) := by
      intro buf
      unfold Ixon.CircuitMeta.putSection
      simp only [hp]
      rfl
    unfold Ixon.CircuitMeta.serSection
    rw [h0 ByteArray.empty, h0 before]
  | ok payload =>
    have hw :=
      (Ixon.Verify.Codec.putTagN_writes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT).bind
        ((Ixon.Verify.Codec.putTagN_writes 0 0 payload.size.toUInt64).bind
          (Ixon.Verify.Codec.ConstantTables.putBytes_writes payload))
    let sec :=
      Ixon.Verify.Codec.tagNBytes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT ++
        (Ixon.Verify.Codec.tagNBytes 0 0 payload.size.toUInt64 ++ payload)
    have hstep : ∀ buf : ByteArray,
        ((Ixon.CircuitMeta.putSection cm).run).run buf = (.ok (), buf ++ sec) := by
      intro buf
      have hwb := hw buf
      unfold Ixon.CircuitMeta.putSection
      simp only [hp]
      show (Except.ok (),
        ((Ixon.putTagN 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT >>= fun _ =>
          Ixon.putTagN 0 0 payload.size.toUInt64 >>= fun _ =>
          Ixon.putBytes payload).run buf).2) = (Except.ok (), buf ++ sec)
      rw [hwb]
    have hser : Ixon.CircuitMeta.serSection cm = .ok sec := by
      unfold Ixon.CircuitMeta.serSection
      rw [hstep ByteArray.empty, ByteArray.empty_append]
    rw [hstep before, hser]

/-- With `some cm`, `Ixon.serEnvWithCircuitMeta` equals `Ixon.serEnv` followed
by `Ixon.appendCircuitMetaSection`. -/
theorem serEnvWithCircuitMeta_some_eq_append (env : Ixon.Env) (cm : Ixon.CircuitMeta) :
    Ixon.serEnvWithCircuitMeta env (some cm) =
      (Ixon.serEnv env >>= fun envBytes => Ixon.appendCircuitMetaSection envBytes cm) := by
  let runTail : ByteArray → ExceptT String Ixon.PutM Unit → Except String ByteArray := fun init m =>
    match StateT.run m.run init with
    | (.ok _, bytes) => .ok bytes
    | (.error e, _) => .error e
  have hbind : ∀ (init : ByteArray) (m : ExceptT String Ixon.PutM Unit),
      runTail init (m >>= fun _ => Ixon.CircuitMeta.putSection cm) =
        (runTail init m >>= fun envBytes => Ixon.appendCircuitMetaSection envBytes cm) := by
    intro init m
    dsimp only [runTail]
    have hstep : StateT.run (m >>= fun _ => Ixon.CircuitMeta.putSection cm).run init =
        match StateT.run m.run init with
        | (.ok _, envBytes) => StateT.run (Ixon.CircuitMeta.putSection cm).run envBytes
        | (.error e, envBytes) => (.error e, envBytes) := by
      change (match m.run init with
        | (r, s) => ExceptT.bindCont (fun _ => Ixon.CircuitMeta.putSection cm) r s) = _
      cases hm : StateT.run m.run init with
      | mk r b =>
        have hm' : m.run init = (r, b) := hm
        rw [hm']
        cases r <;> rfl
    rw [hstep]
    cases hm : StateT.run m.run init with
    | mk res envBytes =>
      cases res with
      | error e => rfl
      | ok _ =>
        dsimp only
        rw [putSection_run cm envBytes]
        cases hs : Ixon.CircuitMeta.serSection cm <;>
          simp [Ixon.appendCircuitMetaSection, hs, bind, Except.bind, pure, Except.pure]
  have hthrow : ∀ (e : String) (k : Unit → ExceptT String Ixon.PutM Unit),
      ((throw e : ExceptT String Ixon.PutM Unit) >>= k) = throw e := fun _ _ => rfl
  have hput : ∀ (tasks : Ixon.Env.PutTasks),
      Ixon.Env.putEnv env (some tasks) (some cm) =
        (Ixon.Env.putEnv env (some tasks) none >>= fun _ => Ixon.CircuitMeta.putSection cm) := by
    intro tasks
    unfold Ixon.Env.putEnv
    dsimp only
    cases env.roleBinding <;> dsimp only
    · cases env.main <;> simp only [bind_assoc, pure_bind]
    · rename_i rb
      cases Ixon.Env.checkBinding rb with
      | error _ => simp only [hthrow]
      | ok _ => cases env.main <;> simp only [bind_assoc, pure_bind]
  unfold Ixon.serEnv Ixon.serEnvWithCircuitMeta
  dsimp only
  let tasks := Ixon.Env.spawnPutTasks env
  let init := ByteArray.emptyWithCapacity
    (env.consts.fold (fun acc _ lc => acc + 37 + lc.len)
      (env.blobs.fold (fun acc _ b => acc + 37 + b.size)
        (env.named.size * 64 + env.names.size * 48 +
          env.anonHints.size * 8 + env.comms.size * 97 + 128)))
  change runTail init (Ixon.Env.putEnv env (some tasks) (some cm)) =
    (runTail init (Ixon.Env.putEnv env (some tasks) none) >>= fun envBytes =>
      Ixon.appendCircuitMetaSection envBytes cm)
  rw [hput tasks, hbind init (Ixon.Env.putEnv env (some tasks) none)]

/-- `Ixon.serEnvWithCircuitMeta env (some cm)` returns `.ok bytes` iff
`Ixon.serEnv env = .ok envBytes`, `Ixon.CircuitMeta.serSection cm = .ok sec`,
and `bytes = envBytes ++ sec`. -/
theorem serEnvWithCircuitMeta_some_iff (env : Ixon.Env) (cm : Ixon.CircuitMeta)
    (bytes : ByteArray) :
    Ixon.serEnvWithCircuitMeta env (some cm) = .ok bytes ↔
      ∃ envBytes sec, Ixon.serEnv env = .ok envBytes ∧
        Ixon.CircuitMeta.serSection cm = .ok sec ∧ bytes = envBytes ++ sec := by
  rw [serEnvWithCircuitMeta_some_eq_append]
  constructor
  · intro h
    obtain ⟨envBytes, hEnv, hApp⟩ := except_bind_ok h
    unfold Ixon.appendCircuitMetaSection at hApp
    obtain ⟨sec, hSec, hEq⟩ := except_bind_ok hApp
    cases hEq
    exact ⟨envBytes, sec, hEnv, hSec, rfl⟩
  · rintro ⟨envBytes, sec, hEnv, hSec, rfl⟩
    simp [hEnv, Ixon.appendCircuitMetaSection, hSec, bind, Except.bind, pure, Except.pure]

/-! ## `finalizedExtendsAnon` and `finalizedExtends` soundness -/

/-- `lazyConstantPreserved` is reflexive on every `Ixon.LazyConstant`. -/
theorem lazyConstantPreserved_refl (lc : Ixon.LazyConstant) :
    Ix.CompileM.lazyConstantPreserved lc lc = true := by
  unfold Ix.CompileM.lazyConstantPreserved
  split <;> simp

/-- If `lazyConstantPreserved lc lc' = true`, then `lc'` has the exact same
`rawBytes` and decoded `get?` as `lc`. -/
theorem lazyConstantPreserved_sound {lc lc' : Ixon.LazyConstant}
    (h : Ix.CompileM.lazyConstantPreserved lc lc' = true) :
    lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get? := by
  unfold Ix.CompileM.lazyConstantPreserved at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hfast
    rcases hfast with ⟨⟨⟨⟨hoff, hlen⟩, hc⟩, hc'⟩, hbuf⟩
    cases lc; cases lc'
    simp only at hoff hlen hc hc' hbuf
    subst hoff hlen hc hc' hbuf
    exact ⟨rfl, rfl⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- Anonymous extension relation: `artifact` preserves every constant (address,
`rawBytes`, and decoded `get?`), blob, reducibility hint, `main`, `assumptions`
membership, and pre-existing `roleBinding` of `ixe`. -/
structure ExtendsAnon (ixe artifact : Ixon.Env) : Prop where
  consts : ∀ a lc, ixe.consts.get? a = some lc →
    ∃ lc', artifact.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get?
  blobs : ∀ a b, ixe.blobs.get? a = some b → artifact.blobs.get? a = some b
  anonHints : ∀ a h, ixe.anonHints.get? a = some h → artifact.anonHints.get? a = some h
  main : artifact.main = ixe.main
  assumptions : ∀ a, artifact.assumptions.contains a = ixe.assumptions.contains a
  roleBinding : ∀ b, ixe.roleBinding = some b → artifact.roleBinding = some b

/-- Named extension relation: `ExtendsAnon` plus exact preservation of every
published `(name, named)` entry's structural key and address in `named`. -/
structure Extends (ixe artifact : Ixon.Env) : Prop extends ExtendsAnon ixe artifact where
  namedMem : ∀ n d, (n, d) ∈ ixe.named.toList →
    ∃ d', (n, d') ∈ artifact.named.toList ∧ d'.addr = d.addr
  namedGet : ∀ n d, ixe.named.get? n = some d →
    ∃ d', artifact.named.get? n = some d' ∧ d'.addr = d.addr

theorem ExtendsAnon.trans {a b c : Ixon.Env}
    (hab : ExtendsAnon a b) (hbc : ExtendsAnon b c) : ExtendsAnon a c where
  consts addr lc h := by
    obtain ⟨lc', hb, hr, hg⟩ := hab.consts addr lc h
    obtain ⟨lc'', hc, hr', hg'⟩ := hbc.consts addr lc' hb
    exact ⟨lc'', hc, hr'.trans hr, hg'.trans hg⟩
  blobs addr bytes h := hbc.blobs addr bytes (hab.blobs addr bytes h)
  anonHints addr hint h := hbc.anonHints addr hint (hab.anonHints addr hint h)
  main := hbc.main.trans hab.main
  assumptions addr := (hbc.assumptions addr).trans (hab.assumptions addr)
  roleBinding rb h := hbc.roleBinding rb (hab.roleBinding rb h)

theorem ExtendsAnon.contains_const {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {a : Address} (hc : ixe.consts.contains a = true) : artifact.consts.contains a = true := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc ⊢
  obtain ⟨lc, hlc⟩ := hc
  obtain ⟨lc', hlc', -, -⟩ := h.consts a lc (by rwa [Std.HashMap.get?_eq_getElem?])
  rw [Std.HashMap.get?_eq_getElem?] at hlc'
  exact ⟨lc', hlc'⟩

theorem ExtendsAnon.recordAt_eq {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {a : Address} {lc : Ixon.LazyConstant} (hlc : ixe.consts.get? a = some lc) :
    recordAt artifact a = recordAt ixe a := by
  obtain ⟨lc', hlc', -, hget⟩ := h.consts a lc hlc
  unfold recordAt
  rw [hlc, hlc']
  exact hget

theorem ExtendsAnon.recordsOf_eq {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {order : List Address} (hdom : ∀ a ∈ order, ixe.consts.contains a = true) :
    recordsOf artifact order = recordsOf ixe order := by
  unfold recordsOf
  induction order with
  | nil => rfl
  | cons a rest ih =>
    have ha := hdom a List.mem_cons_self
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
    obtain ⟨lc, hlc⟩ := ha
    have hlc' : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
    obtain ⟨lcA, hlcA, hraw, -⟩ := h.consts a lc hlc'
    simp only [List.filterMap_cons, hlc', hlcA, hraw, Option.map_some]
    exact congrArg _ (ih fun x hx => hdom x (List.mem_cons_of_mem _ hx))

private theorem usedBlobs_foldl_eq {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact) :
    ∀ (order : List Address) (s : Std.HashSet Address),
      (∀ a ∈ order, ixe.consts.contains a = true) →
      order.foldl (fun s a => match recordAt artifact a with
        | some c => c.refs.foldl (fun acc x => acc.insert x) s | none => s) s =
      order.foldl (fun s a => match recordAt ixe a with
        | some c => c.refs.foldl (fun acc x => acc.insert x) s | none => s) s
  | [], _, _ => rfl
  | a :: rest, s, hdom => by
    have ha := hdom a List.mem_cons_self
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
    obtain ⟨lc, hlc⟩ := ha
    rw [List.foldl_cons, List.foldl_cons,
      h.recordAt_eq (by rwa [Std.HashMap.get?_eq_getElem?] : ixe.consts.get? a = some lc)]
    exact usedBlobs_foldl_eq h rest _ fun x hx => hdom x (List.mem_cons_of_mem _ hx)

theorem ExtendsAnon.blobsOf_subset {ixe artifact : Ixon.Env} (h : ExtendsAnon ixe artifact)
    {order : List Address} (hdom : ∀ a ∈ order, ixe.consts.contains a = true)
    {a : Address} {b : ByteArray} (hm : (a, b) ∈ blobsOf ixe order) :
    artifact.blobs.get? a = some b ∧ (a, b) ∈ blobsOf artifact order := by
  unfold blobsOf at hm ⊢
  rw [List.mem_filter] at hm ⊢
  have hget : ixe.blobs.get? a = some b := by
    rw [Std.HashMap.get?_eq_getElem?]
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm.1
  have hgetA := h.blobs a b hget
  refine ⟨hgetA, ?_, ?_⟩
  · apply Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
    rwa [← Std.HashMap.get?_eq_getElem?]
  · exact (congrArg (fun s => s.contains a) (usedBlobs_foldl_eq h order ∅ hdom)).trans hm.2

theorem Extends.published {ixe artifact : Ixon.Env} {sub : Ix.Environment}
    (h : Extends ixe artifact) (hp : Published ixe sub) : Published artifact sub := by
  intro n ci hn
  obtain ⟨d, hd⟩ := hp n ci hn
  obtain ⟨d', hd', -⟩ := h.namedGet n d hd
  exact ⟨d', hd'⟩

theorem Extends.seed_subset {ixe artifact : Ixon.Env} {sub : Ix.Environment}
    (h : Extends ixe artifact) {a : Address} (hs : Seed ixe sub a) : Seed artifact sub a := by
  obtain ⟨n, ci, d, hci, hd, rfl⟩ := hs
  obtain ⟨d', hd', haddr⟩ := h.namedGet n d hd
  exact ⟨n, ci, d', hci, hd', haddr⟩

/-- **Soundness of `finalizedExtendsAnon`**. -/
theorem finalizedExtendsAnon_sound {ixe artifact : Ixon.Env}
    (h : Ix.CompileM.finalizedExtendsAnon ixe artifact = true) :
    ExtendsAnon ixe artifact := by
  unfold Ix.CompileM.finalizedExtendsAnon at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hConsts, hBlobs⟩, hHints⟩, hMain⟩, hAss1⟩, hAss2⟩, hRB⟩
  refine ⟨?_, ?_, ?_, beq_iff_eq.mp hMain, ?_, ?_⟩
  · intro a lc hlc
    have hmem : (a, lc) ∈ ixe.consts.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hc := hConsts (a, lc) hmem
    rw [Std.HashMap.get?_eq_getElem?] at hc
    cases hA : artifact.consts[a]? with
    | none => rw [hA] at hc; cases hc
    | some lc' =>
      rw [hA] at hc
      exact ⟨lc', by rwa [Std.HashMap.get?_eq_getElem?], lazyConstantPreserved_sound hc⟩
  · intro a b hb
    have hmem : (a, b) ∈ ixe.blobs.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    exact beq_iff_eq.mp (hBlobs (a, b) hmem)
  · intro a hint hh
    have hmem : (a, hint) ∈ ixe.anonHints.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    exact beq_iff_eq.mp (hHints (a, hint) hmem)
  · intro a
    cases ha : ixe.assumptions.contains a with
    | true =>
      exact hAss1 a (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr ha))
    | false =>
      cases hb : artifact.assumptions.contains a with
      | false => rfl
      | true =>
        have hmem := hAss2 a (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hb))
        rw [hmem] at ha
        cases ha
  · intro b hb
    rw [hb] at hRB
    exact beq_iff_eq.mp hRB

/-- **Soundness of `finalizedExtends`**. -/
theorem finalizedExtends_sound {ixe artifact : Ixon.Env}
    (h : Ix.CompileM.finalizedExtends ixe artifact = true) :
    Extends ixe artifact := by
  unfold Ix.CompileM.finalizedExtends at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hAnon, hNamed⟩ := h
  have hMem : ∀ n d, (n, d) ∈ ixe.named.toList →
      ∃ d', (n, d') ∈ artifact.named.toList ∧ d'.addr = d.addr := by
    intro n d hnd
    have hc := hNamed (n, d) hnd
    rw [Std.HashMap.get?_eq_getElem?] at hc
    cases hk : artifact.named.getKey? n with
    | none => rw [hk] at hc; cases hc
    | some k =>
      cases hd : artifact.named[n]? with
      | none => rw [hk, hd] at hc; cases hc
      | some d' =>
        rw [hk, hd] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hkn : k = n := Ix.Name.beqRaw_iff.mp hc.1
        subst hkn
        exact ⟨d', Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mpr ⟨hk, hd⟩, hc.2⟩
  refine { toExtendsAnon := finalizedExtendsAnon_sound hAnon, namedMem := hMem, namedGet := ?_ }
  intro n d hnd
  obtain ⟨k, hnk, hmem⟩ :=
    Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?] : ixe.named[n]? = some d)
  obtain ⟨d', hmem', haddr⟩ := hMem k d hmem
  have hget : artifact.named[n]? = some d' :=
    Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr ⟨k, hnk, hmem'⟩
  rw [Std.HashMap.get?_eq_getElem?]
  exact ⟨d', hget, haddr⟩

/-- `finalizedExtendsAnon` is transitive. -/
theorem finalizedExtendsAnon_trans {a b c : Ixon.Env}
    (hab : Ix.CompileM.finalizedExtendsAnon a b = true)
    (hbc : Ix.CompileM.finalizedExtendsAnon b c = true) :
    Ix.CompileM.finalizedExtendsAnon a c = true := by
  have h12 := (finalizedExtendsAnon_sound hab).trans (finalizedExtendsAnon_sound hbc)
  unfold Ix.CompileM.finalizedExtendsAnon
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, beq_iff_eq.mpr h12.main⟩, ?_⟩, ?_⟩, ?_⟩
  · intro ⟨addr, lc⟩ hmem
    have hget : a.consts.get? addr = some lc := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    obtain ⟨lc'', hget'', hraw, hdec⟩ := h12.consts addr lc hget
    dsimp only
    rw [hget'']
    dsimp only
    unfold Ix.CompileM.lazyConstantPreserved
    split
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hraw.symm, hdec.symm⟩
  · intro ⟨addr, bs⟩ hmem
    have hget : a.blobs.get? addr = some bs := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    exact beq_iff_eq.mpr (h12.blobs addr bs hget)
  · intro ⟨addr, hint⟩ hmem
    have hget : a.anonHints.get? addr = some hint := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    exact beq_iff_eq.mpr (h12.anonHints addr hint hget)
  · intro addr hmem
    have ha : a.assumptions.contains addr = true :=
      Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hmem)
    rw [h12.assumptions addr, ha]
  · intro addr hmem
    have hc : c.assumptions.contains addr = true :=
      Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hmem)
    rw [← h12.assumptions addr, hc]
  · cases hrb : a.roleBinding with
    | none => rfl
    | some rb => exact beq_iff_eq.mpr (h12.roleBinding rb hrb)

/-! ## `envWireEqB` soundness (`EnvWireEq`) -/

private local instance : LawfulBEq Ixon.Comm where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqComm.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqComm.beq]; simp

private local instance : LawfulBEq Ixon.DataValue where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by cases a <;> (rename_i x; exact beq_self_eq_true x)

private local instance : LawfulBEq Lean.BinderInfo where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance : LawfulBEq Ixon.ExprMetaData where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | cases h
      | (dsimp only [BEq.beq] at h; rw [Ixon.instBEqExprMetaData.beq] at h; simp_all)
  rfl {a} := by
    cases a <;> first | rfl | (dsimp only [BEq.beq]; rw [Ixon.instBEqExprMetaData.beq]; simp)

private local instance : LawfulBEq Ixon.ExprMetaArena where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqExprMetaArena.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqExprMetaArena.beq]; simp

private local instance : LawfulBEq Ixon.AuxLayout where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqAuxLayout.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqAuxLayout.beq]; simp

private local instance : LawfulBEq Ixon.ConstantMetaInfo where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | cases h
      | (dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstantMetaInfo.beq] at h; simp_all)
  rfl {a} := by
    cases a <;> first | rfl | (dsimp only [BEq.beq]; rw [Ixon.instBEqConstantMetaInfo.beq]; simp)

private local instance : LawfulBEq Ixon.UnivPatch where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqUnivPatch.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqUnivPatch.beq]; simp

private local instance : LawfulBEq Ixon.ConstantMeta where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstantMeta.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqConstantMeta.beq]; simp

private local instance : LawfulBEq Ixon.Named where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqNamed.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqNamed.beq]; simp

private theorem nodup_subset_perm_of_eq_length {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length → l₁.Perm l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen
    cases l₂ with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro l₂ hnd hsub hlen
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub x List.mem_cons_self)
    have hsub' : ∀ z ∈ xs, z ∈ pre ++ post := by
      intro z hz
      have hmem := hsub z (List.mem_cons_of_mem _ hz)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with hp | rfl | hq
      · exact .inl hp
      · exact absurd hz hxnot
      · exact .inr hq
    have hlen' : xs.length = (pre ++ post).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    exact (List.Perm.cons x (ih hxs hsub' hlen')).trans List.perm_middle.symm

private theorem pairwise_bne_nodup {α : Type} [BEq α] [ReflBEq α] {l : List α}
    (hp : l.Pairwise (fun a b => (a == b) = false)) : l.Nodup := by
  induction hp with
  | nil => exact .nil
  | @cons a l hrel _ ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have hne := hrel a hmem
    rw [beq_self_eq_true] at hne
    cases hne

private theorem pairwise_fst_bne_nodup {K V : Type} [BEq K] [ReflBEq K] {l : List (K × V)}
    (hp : l.Pairwise (fun a b => (a.1 == b.1) = false)) : l.Nodup := by
  induction hp with
  | nil => exact .nil
  | @cons a l hrel _ ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have hne := hrel a hmem
    rw [beq_self_eq_true] at hne
    cases hne

private theorem hashMap_toList_nodup {K V : Type} [BEq K] [Hashable K] [EquivBEq K]
    [LawfulHashable K] (m : Std.HashMap K V) : m.toList.Nodup :=
  pairwise_fst_bne_nodup (by simpa [bne] using m.distinct_keys_toList)

private theorem hashMap_addr_ext {V : Type} {m₁ m₂ : Std.HashMap Address V}
    (hsize : m₁.size = m₂.size)
    (hsub : ∀ k v, (k, v) ∈ m₁.toList → m₂.get? k = some v) :
    ∀ k, m₂.get? k = m₁.get? k := by
  have hmem : ∀ p ∈ m₁.toList, p ∈ m₂.toList := by
    intro ⟨k, v⟩ hp
    have hget := hsub k v hp
    rw [Std.HashMap.get?_eq_getElem?] at hget
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
  have hlen : m₁.toList.length = m₂.toList.length := by
    rw [Std.HashMap.length_toList, Std.HashMap.length_toList, hsize]
  have hperm : m₁.toList.Perm m₂.toList :=
    nodup_subset_perm_of_eq_length (hashMap_toList_nodup m₁) hmem hlen
  intro k
  cases h1 : m₁.get? k with
  | some v =>
    have hp : (k, v) ∈ m₁.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    exact hsub k v hp
  | none =>
    cases h2 : m₂.get? k with
    | none => rfl
    | some v =>
      have hp2 : (k, v) ∈ m₂.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hp1 : (k, v) ∈ m₁.toList := hperm.mem_iff.mpr hp2
      have h1' : m₁.get? k = some v := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp1
      rw [h1] at h1'; cases h1'

/-- Exact structural equality of every wire-serialized field of two `Ixon.Env`s:
constants (`rawBytes` and decoded `get?`), `blobs`, `anonHints`, `names`,
`named` (keys and entries), `comms`, `main`, `assumptions`, `roleBinding`, and
`envelopeVersion`. Unpacked from `Ix.CompileM.LiveChecks.envWireEqB` by
`envWireEqB_sound`. -/
structure EnvWireEq (a b : Ixon.Env) : Prop where
  constsRaw : ∀ addr,
    (b.consts.get? addr).map Ixon.LazyConstant.rawBytes =
      (a.consts.get? addr).map Ixon.LazyConstant.rawBytes
  constsGet : ∀ addr,
    (b.consts.get? addr).map Ixon.LazyConstant.get? =
      (a.consts.get? addr).map Ixon.LazyConstant.get?
  blobs : ∀ addr, b.blobs.get? addr = a.blobs.get? addr
  anonHints : ∀ addr, b.anonHints.get? addr = a.anonHints.get? addr
  names : ∀ addr, b.names.get? addr = a.names.get? addr
  namedKey : ∀ n, b.named.getKey? n = a.named.getKey? n
  named : ∀ n, b.named.get? n = a.named.get? n
  comms : ∀ addr, b.comms.get? addr = a.comms.get? addr
  main : b.main = a.main
  assumptions : ∀ addr, b.assumptions.contains addr = a.assumptions.contains addr
  roleBinding : b.roleBinding = a.roleBinding
  envelopeVersion : b.envelopeVersion = a.envelopeVersion

theorem EnvWireEq.recordAt_eq {a b : Ixon.Env} (h : EnvWireEq a b) (addr : Address) :
    recordAt b addr = recordAt a addr := by
  unfold recordAt
  have hg := h.constsGet addr
  cases ha : a.consts.get? addr <;> cases hb : b.consts.get? addr <;> simp_all

theorem EnvWireEq.toExtendsAnon {a b : Ixon.Env} (h : EnvWireEq a b) : ExtendsAnon a b where
  consts addr lc hlc := by
    have hr := h.constsRaw addr
    have hg := h.constsGet addr
    rw [hlc] at hr hg
    cases hb : b.consts.get? addr with
    | none => rw [hb] at hr; cases hr
    | some lc' =>
      rw [hb] at hr hg
      exact ⟨lc', rfl, Option.some.inj hr, Option.some.inj hg⟩
  blobs addr bs hbs := (h.blobs addr).trans hbs
  anonHints addr hint hh := (h.anonHints addr).trans hh
  main := h.main
  assumptions addr := h.assumptions addr
  roleBinding rb hrb := h.roleBinding.trans hrb

/-- **Soundness of `Ix.CompileM.LiveChecks.envWireEqB`**: unpacks the live
round-trip boolean check into exact structural `EnvWireEq a b`. -/
theorem envWireEqB_sound {a b : Ixon.Env}
    (h : Ix.CompileM.LiveChecks.envWireEqB a b = true) : EnvWireEq a b := by
  unfold Ix.CompileM.LiveChecks.envWireEqB at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hConstSz, hConsts⟩, hBlobSz⟩, hBlobs⟩, hHintSz⟩, hHints⟩,
    hNameSz⟩, hNames⟩, hNamedSz⟩, hNamed⟩, hCommSz⟩, hComms⟩, hMain⟩, hAssSz⟩, hAss⟩, hRB⟩, hEnvVer⟩
  -- 1. `consts`: equal key sets via cardinality + per-key `lazyConstantPreserved_sound`.
  have hConstKeysPerm : (a.consts.toList.map Prod.fst).Perm (b.consts.toList.map Prod.fst) := by
    have hnd : (a.consts.toList.map Prod.fst).Nodup :=
      pairwise_bne_nodup (List.pairwise_map.mpr (by simpa [bne] using a.consts.distinct_keys_toList))
    have hlen : (a.consts.toList.map Prod.fst).length = (b.consts.toList.map Prod.fst).length := by
      simp only [List.length_map, Std.HashMap.length_toList, hConstSz]
    refine nodup_subset_perm_of_eq_length hnd ?_ hlen
    intro k hk
    obtain ⟨⟨k', lc⟩, hp, rfl⟩ := List.mem_map.mp hk
    have hc := hConsts (k', lc) hp
    cases hb : b.consts.get? k' with
    | none => rw [hb] at hc; cases hc
    | some lc' =>
      have hp' : (k', lc') ∈ b.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      exact List.mem_map.mpr ⟨(k', lc'), hp', rfl⟩
  have hConstNone : ∀ addr, a.consts.get? addr = none → b.consts.get? addr = none := by
    intro addr ha
    cases hb : b.consts.get? addr with
    | none => rfl
    | some lc' =>
      have hmemB : addr ∈ b.consts.toList.map Prod.fst :=
        List.mem_map.mpr ⟨(addr, lc'),
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?]), rfl⟩
      have hmemA : addr ∈ a.consts.toList.map Prod.fst := hConstKeysPerm.mem_iff.mpr hmemB
      obtain ⟨⟨k', lc⟩, hp, hkeq⟩ := List.mem_map.mp hmemA
      dsimp only at hkeq; subst hkeq
      have ha' : a.consts.get? k' = some lc := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      rw [ha] at ha'; cases ha'
  have hConstsBoth : ∀ addr,
      (b.consts.get? addr).map Ixon.LazyConstant.rawBytes =
        (a.consts.get? addr).map Ixon.LazyConstant.rawBytes ∧
      (b.consts.get? addr).map Ixon.LazyConstant.get? =
        (a.consts.get? addr).map Ixon.LazyConstant.get? := by
    intro addr
    cases ha : a.consts.get? addr with
    | none => rw [hConstNone addr ha]; exact ⟨rfl, rfl⟩
    | some lc =>
      have hp : (addr, lc) ∈ a.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hc := hConsts (addr, lc) hp
      cases hb : b.consts.get? addr with
      | none => rw [hb] at hc; cases hc
      | some lc' =>
        rw [hb] at hc
        obtain ⟨hraw, hdec⟩ := lazyConstantPreserved_sound hc
        exact ⟨congrArg some hraw, congrArg some hdec⟩
  -- 2. `blobs`, `anonHints`, `names`, `comms` via `hashMap_addr_ext`.
  have hBlobsEq : ∀ addr, b.blobs.get? addr = a.blobs.get? addr :=
    hashMap_addr_ext hBlobSz fun k v hp => hBlobs (k, v) hp
  have hHintsEq : ∀ addr, b.anonHints.get? addr = a.anonHints.get? addr :=
    hashMap_addr_ext hHintSz fun k v hp => hHints (k, v) hp
  have hNamesEq : ∀ addr, b.names.get? addr = a.names.get? addr :=
    hashMap_addr_ext hNameSz fun k n hp => by
      have hc := hNames (k, n) hp
      cases hb : b.names.get? k with
      | none => rw [hb] at hc; cases hc
      | some n' => rw [hb] at hc; exact congrArg some (Ix.Name.beqRaw_iff.mp hc).symm
  have hCommsEq : ∀ addr, b.comms.get? addr = a.comms.get? addr :=
    hashMap_addr_ext hCommSz fun k v hp => hComms (k, v) hp
  -- 3. `named`: exact `toList` permutation (using `Ix.Name.beqRaw` + `LawfulBEq Ixon.Named`),
  -- yielding both `getKey?` and `get?` equality on every `Ix.Name`.
  have hNamedPerm : a.named.toList.Perm b.named.toList := by
    have hlen : a.named.toList.length = b.named.toList.length := by
      rw [Std.HashMap.length_toList, Std.HashMap.length_toList, hNamedSz]
    refine nodup_subset_perm_of_eq_length (hashMap_toList_nodup a.named) ?_ hlen
    intro ⟨k, d⟩ hp
    have hc := hNamed (k, d) hp
    rw [Std.HashMap.get?_eq_getElem?] at hc
    cases hk : b.named.getKey? k with
    | none => rw [hk] at hc; cases hc
    | some k' =>
      cases hd : b.named[k]? with
      | none => rw [hk, hd] at hc; cases hc
      | some d' =>
        rw [hk, hd] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hkk : k' = k := Ix.Name.beqRaw_iff.mp hc.1
        have hdd : d' = d := hc.2
        subst hkk hdd
        exact Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mpr ⟨hk, hd⟩
  have hNamedGetEq : ∀ n, b.named.get? n = a.named.get? n := by
    intro n
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
    cases ha : a.named[n]? with
    | some d =>
      obtain ⟨k, hkn, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp ha
      exact Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr
        ⟨k, hkn, hNamedPerm.mem_iff.mp hmem⟩
    | none =>
      cases hb : b.named[n]? with
      | none => rfl
      | some d =>
        obtain ⟨k, hkn, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hb
        have ha' : a.named[n]? = some d :=
          Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr
            ⟨k, hkn, hNamedPerm.mem_iff.mpr hmem⟩
        rw [ha] at ha'; cases ha'
  have hNamedKeyEq : ∀ n, b.named.getKey? n = a.named.getKey? n := by
    intro n
    have hkey_of_get : ∀ {m₁ m₂ : Std.HashMap Ix.Name Ixon.Named},
        (∀ p, p ∈ m₁.toList → p ∈ m₂.toList) →
        ∀ k, m₁.getKey? n = some k → m₂.getKey? n = some k := by
      intro m₁ m₂ hsub k hk
      have hcont : m₁.contains n = true := by
        rw [← Std.HashMap.isSome_getKey?_eq_contains, hk]; rfl
      have hisSome : m₁[n]?.isSome = true := by
        rwa [Std.HashMap.contains_eq_isSome_getElem?] at hcont
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hisSome
      obtain ⟨k', hk'n, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hd
      have hk1 : m₁.getKey? k' = some k' :=
        (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hmem).1
      have hkeq : m₁.getKey? n = some k' := (Std.HashMap.getKey?_congr hk'n).trans hk1
      rw [hk] at hkeq
      have hkk' : k = k' := Option.some.inj hkeq
      subst hkk'
      have hk2 : m₂.getKey? k = some k :=
        (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp (hsub (k, d) hmem)).1
      exact (Std.HashMap.getKey?_congr hk'n).trans hk2
    cases ha : a.named.getKey? n with
    | some k => exact hkey_of_get (fun _ hp => hNamedPerm.mem_iff.mp hp) k ha
    | none =>
      cases hb : b.named.getKey? n with
      | none => rfl
      | some k =>
        have ha' := hkey_of_get (fun _ hp => hNamedPerm.mem_iff.mpr hp) k hb
        rw [ha] at ha'; cases ha'
  -- 4. `assumptions`: equal membership via cardinality + subset.
  have hAssPerm : a.assumptions.toList.Perm b.assumptions.toList := by
    have hnd : a.assumptions.toList.Nodup :=
      pairwise_bne_nodup (by simpa [bne] using Std.HashSet.distinct_toList (m := a.assumptions))
    have hlen : a.assumptions.toList.length = b.assumptions.toList.length := by
      rw [Std.HashSet.length_toList, Std.HashSet.length_toList, hAssSz]
    refine nodup_subset_perm_of_eq_length hnd ?_ hlen
    intro x hx
    exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr (hAss x hx))
  have hAssEq : ∀ addr, b.assumptions.contains addr = a.assumptions.contains addr := by
    intro addr
    cases ha : a.assumptions.contains addr with
    | true =>
      have hx : addr ∈ a.assumptions.toList :=
        Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mp ha)
      exact Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp (hAssPerm.mem_iff.mp hx))
    | false =>
      cases hb : b.assumptions.contains addr with
      | false => rfl
      | true =>
        have hx : addr ∈ b.assumptions.toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mp hb)
        have ha' : a.assumptions.contains addr = true :=
          Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp (hAssPerm.mem_iff.mpr hx))
        rw [ha] at ha'; cases ha'
  exact {
    constsRaw := fun addr => (hConstsBoth addr).1
    constsGet := fun addr => (hConstsBoth addr).2
    blobs := hBlobsEq
    anonHints := hHintsEq
    names := hNamesEq
    namedKey := hNamedKeyEq
    named := hNamedGetEq
    comms := hCommsEq
    main := hMain.symm
    assumptions := hAssEq
    roleBinding := hRB.symm
    envelopeVersion := hEnvVer.symm
  }

end LocalLawfulBEq

/-! ## Compiler-correctness transfer across `finalizedExtends` -/

private theorem compiledReach_stored_of_premises {env : Ix.Environment} {roots : List Ix.Name}
    {sub : Ix.Environment} {ixe : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (P : Premises env roots sub ixe failures t envQ)
    {a : Address} (hr : CompiledReach ixe (Seed ixe sub) a) :
    ixe.consts.contains a = true := by
  obtain ⟨-, pre, ds, -, hds, -⟩ := P.source
  obtain ⟨hsrc, -, -, -, -, -, -⟩ := Ix.LeanIngress.prepareSourceCollapsedAtUsing_good hds
  obtain ⟨rs, fin, decls, s, kb, -, htrace, -, -, -, -, -⟩ :=
    SourcePrelude.prepareSourceCollapsed_prefix hsrc
  have hsched := ReaderStreamsTrace.trace_scheduled htrace
  obtain ⟨_, L, -, -, -, -, hL, -, hord, -⟩ :=
    ClosureLayout.closureOrder_segments P htrace (ReaderStreamsTrace.layoutsHold P hsched)
  exact (hL a).mp ((ClosureLayout.mem_segmentsOf L _ _ a).mp ((hord.complete a).mpr hr)).1

private theorem published_stored {env : Ix.Environment} {sub : Ix.Environment}
    {roots : List Ix.Name} {ixe : Ixon.Env} {failures : Failures}
    (hclos : IsClosure env roots sub) (hcomp : compileReport env = .ok (ixe, failures))
    {n : Ix.Name} {ci : Ix.ConstantInfo} {d : Ixon.Named}
    (hsub : sub.consts.get? n = some ci) (hd : ixe.named.get? n = some d) :
    ∃ lc, ixe.consts.get? d.addr = some lc ∧ d.addr = Address.blake3Pure lc.rawBytes := by
  obtain ⟨k, hnk, hmem⟩ :=
    Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?] : ixe.named[n]? = some d)
  have henv : env.consts.get? n = some ci := hclos.mem_env hsub
  have hkcont : env.consts.contains k = true := by
    rw [Std.HashMap.contains_congr (BEq.symm hnk), Std.HashMap.contains_eq_isSome_getElem?,
      ← Std.HashMap.get?_eq_getElem?, henv]
    rfl
  obtain ⟨lc, hlc, -⟩ := publishedReadable hcomp k d hmem hkcont
  have hauth := (compileAuthentic env ixe (compile_eq_ok.mpr ⟨failures, hcomp⟩)).1 d.addr lc hlc
  exact ⟨lc, hlc, hauth⟩

/-- What survives in `artifact` from a certified `compileReport` output `ixe` on
closure `sub` (valid for both unstripped finalized artifacts and `--anon`-stripped
artifacts): `artifact` extends `ixe`, every constant of `sub` is published in
`ixe` at an address stored with identical `rawBytes`, decoded `get?`, and
`Address.blake3Pure` authenticity in `artifact`, `recordsOf artifact order =
recordsOf ixe order` on the accepted closure `order`, and every non-inert
constant's reading in `ReadingCovers` targets an address whose exact record
survives unchanged in `artifact`. -/
def PreservesPublishedClosure (ixe artifact : Ixon.Env) (sub : Ix.Environment)
    (t : Ix.Kernel.RoleTable) (envQ : Ix.Kernel.Env .source) : Prop :=
  ExtendsAnon ixe artifact ∧
  (∀ n ci, sub.consts.get? n = some ci →
    ∃ d lc lc', ixe.named.get? n = some d ∧ ixe.consts.get? d.addr = some lc ∧
      artifact.consts.get? d.addr = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧
      lc'.get? = lc.get? ∧ recordAt artifact d.addr = recordAt ixe d.addr ∧
      d.addr = Address.blake3Pure lc'.rawBytes) ∧
  ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
    ∃ limits order envA cx,
      IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
      recordsOf artifact order = recordsOf ixe order ∧
      (∀ a ∈ order, ∃ lc lc', ixe.consts.get? a = some lc ∧
        artifact.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧
        lc'.get? = lc.get? ∧ recordAt artifact a = recordAt ixe a ∧
        a = Address.blake3Pure lc'.rawBytes) ∧
      (∀ a b, (a, b) ∈ blobsOf ixe order →
        artifact.blobs.get? a = some b ∧ (a, b) ∈ blobsOf artifact order ∧
        a = Address.blake3Pure b) ∧
      admissionContext binding limits ixe order = some cx ∧
      RenamesSource ixe t cx envQ envA ∧
      CommutesStrong.{w} (readingAt ixe t cx) envQ envA ∧
      ReadingCovers ixe t cx sub envQ ∧
      (∀ n ci, (n, ci) ∈ sub.consts.toList →
        quotientKey ixe t n ≠ Ix.Kernel.sorryAxName →
        (quotientKey ixe t n).isCompilerTrust = false →
        ∃ c ∈ envQ.consts, ∃ d lc lc' e,
          c.name = quotientKey ixe t n ∧
          ixe.named.get? n = some d ∧
          keyAddress ixe t c.name = some d.addr ∧
          readingAt ixe t cx c = some e ∧
          ixe.consts.get? d.addr = some lc ∧
          artifact.consts.get? d.addr = some lc' ∧
          lc'.rawBytes = lc.rawBytes ∧
          lc'.get? = lc.get? ∧
          recordAt artifact d.addr = recordAt ixe d.addr ∧
          d.addr = Address.blake3Pure lc'.rawBytes)

/-- **Compiler-correctness transfer across `finalizedExtendsAnon`** (applies to
both finalized and `--anon`-stripped artifacts). -/
theorem compileCorrect_transfer_anon
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe artifact : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (hnone : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtendsAnon ixe artifact = true) :
    PreservesPublishedClosure.{w} ixe artifact sub t envQ := by
  have hext := finalizedExtendsAnon_sound hfe
  obtain ⟨hpub, hcov⟩ := ReaderStreamsTrace.compileCorrect.{w}
    env roots sub ixe failures t envQ table source compiled hnone bound agree evAgrees evChecks
  have hauth := compileAuthentic env ixe (compile_eq_ok.mpr ⟨failures, compiled⟩)
  have hP : Premises env roots sub ixe failures t envQ :=
    ⟨table, source, compiled, hnone, bound, agree, evAgrees, evChecks⟩
  have hsubPres : ∀ n ci, sub.consts.get? n = some ci →
      ∃ d lc lc', ixe.named.get? n = some d ∧ ixe.consts.get? d.addr = some lc ∧
        artifact.consts.get? d.addr = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧
        lc'.get? = lc.get? ∧ recordAt artifact d.addr = recordAt ixe d.addr ∧
        d.addr = Address.blake3Pure lc'.rawBytes := by
    intro n ci hci
    obtain ⟨d, hd⟩ := hpub n ci hci
    obtain ⟨lc, hlc, ha⟩ := published_stored source.1 compiled hci hd
    obtain ⟨lc', hlc', hraw, hget⟩ := hext.consts d.addr lc hlc
    exact ⟨d, lc, lc', hd, hlc, hlc', hraw, hget, hext.recordAt_eq hlc, by rw [hraw]; exact ha⟩
  obtain ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, hren, hcomm, hread⟩ := hcov
  have hdom : ∀ a ∈ order, ixe.consts.contains a = true := fun a ha =>
    compiledReach_stored_of_premises hP ((hacc.1.complete a).mp ha)
  refine ⟨hext, hsubPres, binding, hbind, limits, order, envA, cx, hacc, hext.recordsOf_eq hdom,
    ?_, ?_, hcx, hren, hcomm, hread, ?_⟩
  · intro a ha
    have hc := hdom a ha
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc
    obtain ⟨lc, hlc⟩ := hc
    have hlc' : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
    obtain ⟨lcA, hlcA, hraw, hget⟩ := hext.consts a lc hlc'
    exact ⟨lc, lcA, hlc', hlcA, hraw, hget, hext.recordAt_eq hlc',
      by rw [hraw]; exact hauth.1 a lc hlc'⟩
  · intro a b hab
    obtain ⟨hbA, hmemA⟩ := hext.blobsOf_subset hdom hab
    unfold blobsOf at hab
    rw [List.mem_filter] at hab
    have hbi : ixe.blobs.get? a = some b := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hab.1
    exact ⟨hbA, hmemA, hauth.2 a b hbi⟩
  · intro n ci hmem hns hnt
    obtain ⟨c, hcQ, hcname, hka, hsome⟩ := hread n ci hmem hns hnt
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hci : sub.consts.get? n = some ci := by
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList]
      exact ⟨n, BEq.rfl, hmem⟩
    obtain ⟨d, lc, lc', hd, hlc, hlc', hraw, hget, hrec, ha⟩ := hsubPres n ci hci
    rw [hd, Option.map_some] at hka
    exact ⟨c, hcQ, d, lc, lc', e, hcname, hd, hka, he, hlc, hlc', hraw, hget, hrec, ha⟩

/-- **Compiler-correctness transfer across `finalizedExtends`** (unstripped
finalized artifacts): every published constant and reading of `sub` survives in
`artifact` with the identical name-to-address entry, `rawBytes`, decoded
`Ixon.Constant`, and `Address.blake3Pure` authenticity, and `Published artifact sub`
holds. -/
theorem compileCorrect_transfer
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe artifact : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (hnone : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtends ixe artifact = true) :
    Published artifact sub ∧ Extends ixe artifact ∧
      PreservesPublishedClosure.{w} ixe artifact sub t envQ ∧
      (∀ n ci, sub.consts.get? n = some ci →
        ∃ d d' lc', ixe.named.get? n = some d ∧ artifact.named.get? n = some d' ∧
          d'.addr = d.addr ∧ artifact.consts.get? d'.addr = some lc' ∧
          recordAt artifact d'.addr = recordAt ixe d.addr) := by
  have hext := finalizedExtends_sound hfe
  have hAnon : Ix.CompileM.finalizedExtendsAnon ixe artifact = true := by
    unfold Ix.CompileM.finalizedExtends at hfe
    exact ((Bool.and_eq_true _ _).mp hfe).1
  have hpres := compileCorrect_transfer_anon.{w} table source compiled hnone bound agree
    evAgrees evChecks hAnon
  refine ⟨fun n ci hci => ?_, hext, hpres, fun n ci hci => ?_⟩
  · obtain ⟨d, _, _, hd, -⟩ := hpres.2.1 n ci hci
    obtain ⟨d', hd', -⟩ := hext.namedGet n d hd
    exact ⟨d', hd'⟩
  · obtain ⟨d, _, lc', hd, _, hlc', -, -, hrec, -⟩ := hpres.2.1 n ci hci
    obtain ⟨d', hd', haddr⟩ := hext.namedGet n d hd
    exact ⟨d, d', lc', hd, hd', haddr, by rwa [haddr], by rwa [haddr]⟩

/-- Executed-check variant of `compileCorrect_transfer`, taking
`compileChecked` (discharging `compileReport` and `artifactCheck` via
`compileChecked_ok` and `artifactCheck_sound`). -/
theorem compileCorrect_transfer_checked
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe artifact : Ixon.Env} {failures : Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (hnone : NoFailure failures sub)
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtends ixe artifact = true) :
    Published artifact sub ∧ Extends ixe artifact ∧
      PreservesPublishedClosure.{w} ixe artifact sub t envQ ∧
      (∀ n ci, sub.consts.get? n = some ci →
        ∃ d d' lc', ixe.named.get? n = some d ∧ artifact.named.get? n = some d' ∧
          d'.addr = d.addr ∧ artifact.consts.get? d'.addr = some lc' ∧
          recordAt artifact d'.addr = recordAt ixe d.addr) := by
  obtain ⟨hrep, hchk⟩ := compileChecked_ok compiled
  obtain ⟨hbound, hagree, hev⟩ := artifactCheck_sound hchk
  exact compileCorrect_transfer.{w} table source hrep hnone hbound hagree hev evChecks hfe

/-! ## Unfolding `Ix.CompileM.compileAndFinalize` -/

private theorem io_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (x >>= f) rw = EST.Out.ok b rw') :
    ∃ a rw₁, x rw = EST.Out.ok a rw₁ ∧ f a rw₁ = EST.Out.ok b rw' := by
  change EST.bind x f rw = EST.Out.ok b rw' at h
  unfold EST.bind at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

private theorem io_pure_ok {α : Type} {a b : α} {rw rw' : ST.Internal.Void IO.RealWorld}
    (h : (pure a : IO α) rw = EST.Out.ok b rw') : a = b := by
  cases h; rfl

private theorem io_ofExcept_ok {α : Type} {x : Except String α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (IO.ofExcept x : IO α) rw = EST.Out.ok a rw') :
    x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem io_throw_ne_ok {α : Type} {e : IO.Error} {a : α}
    {rw rw' : ST.Internal.Void IO.RealWorld}
    (h : (throw e : IO α) rw = EST.Out.ok a rw') : False := by
  cases h

private theorem io_tryCatch_ok {α : Type} {body : IO α} {handler : IO.Error → IO α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (tryCatch body handler) rw = EST.Out.ok a rw') :
    body rw = EST.Out.ok a rw' ∨
      ∃ e rw₁, body rw = EST.Out.error e rw₁ ∧ handler e rw₁ = EST.Out.ok a rw' := by
  change EST.tryCatch body handler rw = EST.Out.ok a rw' at h
  unfold EST.tryCatch at h
  split at h
  · exact .inl (by rwa [← h])
  · exact .inr ⟨_, _, ‹_›, h⟩

private theorem io_bind_throw_ne_ok {α β : Type} {e : IO.Error} {f : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : ((throw e : IO α) >>= f) rw = EST.Out.ok b rw') : False := by
  obtain ⟨_, _, ht, _⟩ := io_bind_ok h
  exact io_throw_ne_ok ht

private theorem io_tryFinally'_ok {α β : Type} {body : IO α} {fin : Option α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {p : α × β}
    (h : (tryFinally' body fin : IO (α × β)) rw = EST.Out.ok p rw') :
    ∃ rw₁, body rw = EST.Out.ok p.1 rw₁ := by
  dsimp only [tryFinally', instMonadFinallyEIO] at h
  unfold instMonadFinallyEIO._aux_1 at h
  cases hbr : body rw with
  | ok x s =>
    simp only [hbr] at h
    cases hfin : fin (some x) s with
    | ok y s' => simp only [hfin] at h; cases h; exact ⟨s, rfl⟩
    | error e s' => simp only [hfin] at h; cases h
  | error e s =>
    simp only [hbr] at h
    cases hfin : fin none s with
    | ok _ _ => simp only [hfin] at h; cases h
    | error _ _ => simp only [hfin] at h; cases h

private theorem io_tryFinally_ok {α β : Type} {body : IO α} {fin : IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (tryFinally body fin : IO α) rw = EST.Out.ok a rw') :
    ∃ rw₁, body rw = EST.Out.ok a rw₁ := by
  obtain ⟨p, _, htf, hret⟩ := io_bind_ok
    (show ((tryFinally' body fun _ => fin) >>= fun p => pure p.1) rw = EST.Out.ok a rw' from h)
  have hp := io_pure_ok hret
  subst hp
  exact io_tryFinally'_ok htf

private theorem io_ite_ok {α : Type} {c : Bool} {t e : IO α} {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (if c = true then t else e) rw = EST.Out.ok a rw') :
    (c = true ∧ t rw = EST.Out.ok a rw') ∨ (c = false ∧ e rw = EST.Out.ok a rw') := by
  cases c with
  | true => exact .inl ⟨rfl, h⟩
  | false => exact .inr ⟨rfl, h⟩

private theorem io_prefetch_ok {α β : Type} {c : Bool} {x : IO α} {k : Option α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (if c = true then ((some <$> x) >>= k) else (pure (none : Option α) >>= k)) rw =
      EST.Out.ok b rw') :
    ∃ opt rw₁, k opt rw₁ = EST.Out.ok b rw' := by
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨opt, rw₁, _, hk⟩ := io_bind_ok h
    exact ⟨opt, rw₁, hk⟩
  · obtain ⟨opt, rw₁, hp, hk⟩ := io_bind_ok h
    have := io_pure_ok hp; subst this
    exact ⟨none, rw₁, hk⟩

private theorem io_undecided_ok {α : Type} {c : Bool} {err : IO.Error} {k : Unit → IO α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (if c = true then k () else ((throw err : IO Unit) >>= k)) rw = EST.Out.ok a rw') :
    k () rw = EST.Out.ok a rw' := by
  rcases io_ite_ok h with ⟨_, hk⟩ | ⟨_, hth⟩
  · exact hk
  · exact (io_bind_throw_ne_ok hth).elim

private theorem io_bind_pure_ok {α β : Type} {x : α} {k : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : ((pure x : IO α) >>= k) rw = EST.Out.ok b rw') :
    k x rw = EST.Out.ok b rw' := by
  obtain ⟨v, _, hp, hk⟩ := io_bind_ok h
  cases hp
  exact hk

private theorem io_ite_bind_ok {α β : Type} {c : Bool} {x y : IO α} {k : α → IO β}
    {rw rw' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (if c = true then (x >>= k) else (y >>= k)) rw = EST.Out.ok b rw') :
    ∃ a rw₁, k a rw₁ = EST.Out.ok b rw' := by
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨a, rw₁, _, hk⟩ := io_bind_ok h; exact ⟨a, rw₁, hk⟩
  · obtain ⟨a, rw₁, _, hk⟩ := io_bind_ok h; exact ⟨a, rw₁, hk⟩

private theorem io_unless_ok {α : Type} {c : Bool} {x : IO Unit} {k : Unit → IO α}
    {rw rw' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (if c = true then k () else (x >>= k)) rw = EST.Out.ok a rw') :
    ∃ rw₁, k () rw₁ = EST.Out.ok a rw' := by
  rcases io_ite_ok h with ⟨_, hk⟩ | ⟨_, h⟩
  · exact ⟨rw, hk⟩
  · obtain ⟨u, rw₁, _, hk⟩ := io_bind_ok h; cases u; exact ⟨rw₁, hk⟩

private theorem sourceAcceptsQ_of_consts_eq {condense : Ix.Environment → Ix.CondensedBlocks}
    {env₁ env₂ sub : Ix.Environment} {roots : List Ix.Name} {ixe : Ixon.Env}
    {t : Ix.Kernel.RoleTable} {envS : Ix.Kernel.Env .source}
    (heq : env₁.consts = env₂.consts)
    (h : SourceAcceptsQ condense env₁ roots sub ixe t envS) :
    SourceAcceptsQ condense env₂ roots sub ixe t envS := by
  refine ⟨fun n => ?_, h.2⟩
  have hreach : ∀ m, Reaches env₁ roots m ↔ Reaches env₂ roots m := by
    intro m
    constructor <;> intro hr
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih =>
        refine .step ih ?_
        unfold DependsOn at hd ⊢
        rwa [← heq]
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih =>
        refine .step ih ?_
        unfold DependsOn at hd ⊢
        rwa [heq]
  simpa only [heq, hreach n] using h.1 n

/-- Empty `Failures` implies `NoFailure` on every sub-environment. -/
theorem noFailure_of_isEmpty {failures : Failures} {sub : Ix.Environment}
    (h : failures.isEmpty = true) : NoFailure failures sub := by
  unfold Failures.isEmpty at h
  simp only [Bool.and_eq_true] at h
  intro n _ _
  unfold Failures.failed
  simp only [Bool.or_eq_false_iff]
  constructor
  · cases hc : failures.ungrounded.contains n with
    | false => rfl
    | true =>
      have := (Std.HashMap.isEmpty_iff_forall_not_mem.mp h.1) n
      exact absurd (Std.HashMap.mem_iff_contains.mpr hc) this
  · cases hc : failures.blocks.contains n with
    | false => rfl
    | true =>
      have := (Std.HashMap.isEmpty_iff_forall_not_mem.mp h.2) n
      exact absurd (Std.HashMap.mem_iff_contains.mpr hc) this

private theorem compileCertifiedPrepared_ok
    {prepared : List (Lean.Name × Lean.ConstantInfo)} {annotated : Bool} {workers : Nat}
    {log : String → IO Unit} {defaultRoles binderData keepAnnotator : Bool}
    {modeCheck : Ix.CompileM.ModeChecker} {deferModeCheck : Bool}
    {installExtra : List (Lean.Name × Lean.ConstantInfo)}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    (h : Ix.CompileM.compileCertifiedPrepared prepared annotated workers log defaultRoles
            binderData keepAnnotator modeCheck deferModeCheck installExtra rw =
          EST.Out.ok (.ok out) rw') :
    out.prepared = prepared ∧
    out.annotated = annotated ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput prepared.toArray workers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (annotated = true → out.failures.isEmpty = true) := by
  unfold Ix.CompileM.compileCertifiedPrepared at h
  obtain ⟨_, _, _, h⟩ := io_bind_ok h
  obtain ⟨env₀, _, hEnv₀, h⟩ := io_bind_ok h
  have hEnv₀Eq : env₀ = Ix.CompileM.canonInput prepared.toArray workers := by cases hEnv₀; rfl
  subst hEnv₀Eq
  clear hEnv₀
  generalize Ix.CompileM.canonInput prepared.toArray workers = canon at h ⊢
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := io_bind_ok h
    obtain ⟨_, _, _, h⟩ := io_bind_ok h
    obtain ⟨abandon, _, _, h⟩ := io_bind_ok h
    let annTail (ixe : Ixon.Env) (failures : Failures)
        (annotator? : Option Ix.BinderAnnotator)
        (existing : Std.HashMap Ix.Kernel.Name Address) : IO (Except String Ix.CompileM.CertifiedOut) := do
      if annotated then
        unless failures.isEmpty do
          return .error "mode checking requires the complete requested closure"
        unless deferModeCheck do
          match modeCheck ixe with
          | .ok msg => log msg
          | .error e => return .error e
      let undecided := if binderData then
          (Ix.Compile.KernelAnnotate.undecidedSafe ixe workers).map toString
        else #[]
      return .ok { prepared, annotated, inputs := canon.consts.size, env := ixe, failures,
                   existing? := some existing, annotator?, undecided }
    have hAnnStep : ∀ {ixe : Ixon.Env} {failures : Failures}
        {annotator? : Option Ix.BinderAnnotator} {existing : Std.HashMap Ix.Kernel.Name Address}
        {s1 : ST.Internal.Void IO.RealWorld},
        annTail ixe failures annotator? existing s1 = EST.Out.ok (.ok out) rw' →
        out.prepared = prepared ∧ out.annotated = annotated ∧
        out.env = ixe ∧ out.failures = failures ∧
        (annotated = true → out.failures.isEmpty = true) := by
      intro ixe failures annotator? existing s1 hs
      dsimp only [annTail] at hs
      rcases io_ite_ok hs with ⟨_, hs⟩ | ⟨ha, hs⟩
      · rcases io_ite_ok hs with ⟨hfe, hs⟩ | ⟨_, hs⟩
        · rcases io_ite_ok hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · cases hs; exact ⟨rfl, rfl, rfl, rfl, fun _ => hfe⟩
          · cases hmc : modeCheck ixe with
            | error _ => simp only [hmc] at hs; cases hs
            | ok _ =>
              simp only [hmc] at hs
              obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
              cases hs; exact ⟨rfl, rfl, rfl, rfl, fun _ => hfe⟩
        · cases hs
      · cases hs; exact ⟨rfl, rfl, rfl, rfl, fun h' => nomatch (ha.symm.trans h')⟩
    let afterInstall (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        (env1 : Ix.Environment)
        (report : { r : Ix.Compile.ReadyCompile.ReportResult // r = compileReport env1 }) :
        IO (Except String Ix.CompileM.CertifiedOut) := do
      let (ixe, failures) ← match report.val with
        | .ok o => pure o
        | .error e => return .error e
      if let some n := Ix.CompileM.failureOutside env1 failures then
        return .error s!"source accounting: failure name '{n.pretty}' is outside the original input"
      let annotator? := if keepAnnotator then env1.binderAnnotator? else none
      let _ ← drop env1
      let existing ← match Ix.RoleBinding.sourceAddresses ixe with
        | .ok m => pure m
        | .error e => return .error e
      if defaultRoles && binderData && Ix.CompileM.defaultRoleTableCurrent then
        if let some (n, r, addr) := Ix.CompileM.unboundPublishedRole ixe (some existing) then
          return .error s!"role check failed: the published role {n.pretty} ({repr r}) is at {addr}, \
            not its bound address in the default role table"
      annTail ixe failures annotator? existing
    have hAfterInstall : ∀ (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        {env1 : Ix.Environment}
        {report : { r : Ix.Compile.ReadyCompile.ReportResult // r = compileReport env1 }}
        {s1 : ST.Internal.Void IO.RealWorld},
        env1.consts = canon.consts →
        afterInstall drop env1 report s1 = EST.Out.ok (.ok out) rw' →
        out.prepared = prepared ∧ out.annotated = annotated ∧
        (∃ env : Ix.Environment,
          env.consts = canon.consts ∧
          compileReport env = .ok (out.env, out.failures) ∧
          Ix.CompileM.failureOutside env out.failures = none) ∧
        (annotated = true → out.failures.isEmpty = true) := by
      intro drop env1 report s1 hConsts hs
      dsimp only [afterInstall] at hs
      cases hrv : report.val with
      | error _ => simp only [hrv] at hs; cases hs
      | ok pair =>
        rcases pair with ⟨ixe, failures⟩
        simp only [hrv] at hs
        have hs := io_bind_pure_ok hs
        cases hfo : Ix.CompileM.failureOutside env1 failures with
        | some _ => simp only [hfo] at hs; cases hs
        | none =>
          simp only [hfo] at hs
          obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
          cases hsa : Ix.RoleBinding.sourceAddresses ixe with
          | error _ => simp only [hsa] at hs; cases hs
          | ok existing =>
            simp only [hsa] at hs
            have hs := io_bind_pure_ok hs
            rcases io_ite_ok hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · cases hub : Ix.CompileM.unboundPublishedRole ixe (some existing) with
              | some _ => simp only [hub] at hs; cases hs
              | none =>
                simp only [hub] at hs
                obtain ⟨hpr, han, hev, hfl, hga⟩ := hAnnStep hs
                exact ⟨hpr, han, ⟨env1, hConsts, by rw [hev, hfl]; exact report.property.symm.trans hrv,
                  by rw [hfl]; exact hfo⟩, hga⟩
            · obtain ⟨hpr, han, hev, hfl, hga⟩ := hAnnStep hs
              exact ⟨hpr, han, ⟨env1, hConsts, by rw [hev, hfl]; exact report.property.symm.trans hrv,
                by rw [hfl]; exact hfo⟩, hga⟩
    let runAndFinish (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        (env1 : Ix.Environment)
        (inst1 : Option (Task (Except String Ix.Compile.KernelAnnotate.Installed))) :
        IO (Except String Ix.CompileM.CertifiedOut) := do
      let t1 ← IO.monoMsNow
      let report ← try
        (·.1) <$> Ix.Compile.ReadyCompile.reportIO { workers := workers } env1
      catch e =>
        abandon.set true
        throw e
      let t2 ← IO.monoMsNow
      log s!"compileReport: {t2 - t1}ms"
      if let some task := inst1 then
        match ← IO.wait task with
        | .ok installed =>
          log s!"binder data: installed {installed.installed} declarations, {installed.failures.size} \
            refused ({installed.lenient} of them entered without their checks), phase A in \
            {installed.waves} waves; phases (ms) {installed.times}; \
            {installed.endMs - installed.startMs}ms, ready {installed.endMs - t1}ms into the compile"
          for (name, why) in installed.failures.extract 0 20 do
            log s!"binder data: the kernel refused {name}: {(why.replace "\n" " ").take 200}"
        | .error e => return .error s!"binder data: IxCK's environment is not installed: {e}"
      afterInstall drop env1 report
    have hAfterPrep : ∀ (drop : Ix.Environment → IO (Task (Except IO.Error Unit)))
        (env1 : Ix.Environment)
        (inst1 : Option (Task (Except String Ix.Compile.KernelAnnotate.Installed)))
        (s1 : ST.Internal.Void IO.RealWorld),
        env1.consts = canon.consts →
        runAndFinish drop env1 inst1 s1 = EST.Out.ok (.ok out) rw' →
        out.prepared = prepared ∧ out.annotated = annotated ∧
        (∃ env : Ix.Environment,
          env.consts = canon.consts ∧
          compileReport env = .ok (out.env, out.failures) ∧
          Ix.CompileM.failureOutside env out.failures = none) ∧
        (annotated = true → out.failures.isEmpty = true) := by
      intro drop env1 inst1 s1 hConsts hs
      dsimp only [runAndFinish] at hs
      obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
      obtain ⟨report, _, _, hs⟩ := io_bind_ok hs
      obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
      obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
      cases inst1 with
      | none => exact hAfterInstall drop hConsts hs
      | some _ =>
        obtain ⟨wr, _, _, hs⟩ := io_bind_ok hs
        cases wr with
        | error _ => simp only at hs; cases hs
        | ok _ =>
          obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
          obtain ⟨_, _, _, hs⟩ := io_bind_ok hs
          exact hAfterInstall drop hConsts hs
    rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases hpre : Ix.Compile.KernelAnnotate.prelude? with
      | error _ => simp only [hpre] at h; cases h
      | ok _ =>
        simp only [hpre] at h
        obtain ⟨_, _, h⟩ := io_ite_bind_ok h
        obtain ⟨_, h⟩ := io_unless_ok h
        obtain ⟨task, s2, _, h⟩ := io_bind_ok h
        exact hAfterPrep _
          { canon with binderAnnotator? := some (Ix.Compile.KernelAnnotate.annotator canon task) }
          (some task) s2 rfl h
    · rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · exact hAfterPrep _
          { canon with binderAnnotator? := some (Ix.Compile.BinderData.modeOnlyAnnotator canon) }
          none _ rfl h
      · exact hAfterPrep _ canon none _ rfl h
  · cases h

/-- A `LiveChecks.checkDecodedRoundTrip` success yields exact `deEnvWithCircuitMeta`
decoding back to wire-equal `Env` and identical optional §7 `CircuitMeta`. -/
theorem checkDecodedRoundTrip_ok {artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta}
    {bytes : ByteArray}
    (h : Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok ()) :
    ∃ decoded cm?',
      Ixon.deEnvWithCircuitMeta bytes = .ok (decoded, cm?') ∧
      Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true ∧
      cm?' = cm? := by
  unfold Ix.CompileM.LiveChecks.checkDecodedRoundTrip at h
  obtain ⟨⟨decoded, cm?'⟩, hde, h⟩ := except_bind_ok h
  dsimp only at h
  by_cases hwire : Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true
  · simp only [hwire, ↓reduceIte] at h
    by_cases hcm : (cm?' == cm?) = true
    · have hcmEq : cm?' = cm? := by
        cases cm?' <;> cases cm?
        · rfl
        · cases hcm
        · cases hcm
        · exact congrArg some (circuitMeta_eq_of_beq hcm)
      exact ⟨decoded, cm?', hde, hwire, hcmEq⟩
    · simp [hcm, throw, throwThe, MonadExceptOf.throw] at h
  · have hwf : Ix.CompileM.LiveChecks.envWireEqB artifact decoded = false := by
      cases hx : Ix.CompileM.LiveChecks.envWireEqB artifact decoded <;> simp_all
    simp [hwf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem io_inline_binder_check_ok {α : Type}
    {defaultRoles : Bool} {log : String → IO Unit} {art : Ixon.Env}
    {und : Array String} {k : Ixon.Env → IO α} {er : α}
    {s1 s2 : ST.Internal.Void IO.RealWorld}
    (hb : (do
      if defaultRoles && Ix.CompileM.defaultRoleTableCurrent then
        if let some b := art.roleBinding then
          if let some t := Ix.Kernel.RoleTable.ofBytes b.bytes then
            if t.bound.size == Ix.Kernel.Role.all.length then
              let d ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
              unless b.address == d do
                throw (IO.userError s!"role check failed: the compile binds every role in the \
                  table at {b.address}, not at the default table's address {d}")
      log (toString "binder data: " ++ toString und.size ++
        toString " safe record(s) with an undecided binder")
      forIn (und.extract 0 20) PUnit.unit fun names _ => do
        log (toString "binder data: undecided binder in safe " ++ toString names)
        pure (ForInStep.yield PUnit.unit)
      unless und.isEmpty do
        throw (IO.userError s!"binder data: {und.size} safe record(s) with an undecided \
          binder")
      k art) s1 = EST.Out.ok er s2) :
    ∃ s1' s2', k art s1' = EST.Out.ok er s2' := by
  have hDone : ∀ {s1 s2 : ST.Internal.Void IO.RealWorld}
      (hc : (do
        log (toString "binder data: " ++ toString und.size ++
          toString " safe record(s) with an undecided binder")
        forIn (und.extract 0 20) PUnit.unit fun names _ => do
          log (toString "binder data: undecided binder in safe " ++ toString names)
          pure (ForInStep.yield PUnit.unit)
        let __jp : Unit → _ := fun _ => k art
        if und.isEmpty = true then __jp ()
        else (throw (IO.userError (toString "binder data: " ++ toString und.size ++
          toString " safe record(s) with an undecided binder")) : IO Unit) >>= __jp) s1 =
        EST.Out.ok er s2),
      ∃ s1' s2', k art s1' = EST.Out.ok er s2' := by
    intro _ _ hc
    obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
    obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
    have hc := io_undecided_ok hc
    exact ⟨_, _, hc⟩
  rcases io_ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
  · cases hrb : art.roleBinding with
    | none => simp only [hrb] at hb; exact hDone hb
    | some b =>
      simp only [hrb] at hb
      cases ht : Ix.Kernel.RoleTable.ofBytes b.bytes with
      | none => simp only [ht] at hb; exact hDone hb
      | some t =>
        simp only [ht] at hb
        rcases io_ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
        · obtain ⟨_, _, _, hb⟩ := io_bind_ok hb
          exact hDone (io_undecided_ok hb)
        · exact hDone hb
  · exact hDone hb

set_option maxRecDepth 2048 in
/-- **Outcome inversion for `Ix.CompileM.compileAndFinalize`**: whenever
`compileAndFinalize` returns `.ok (out, .done artifact bytes)`, it prepared the
input, complied with `allowPartial` (or zero failures), produced `out.env` and
`out.failures` via `compileReport` on an environment with the canonicalized
input constants, validated optional §7 metadata via `validateFinalized` before
`strip`, enforced `checkCircuitMetaAnon` after `strip`, serialized `bytes`
via `Ixon.serEnvWithCircuitMeta artifact cm?`, verified decoded round-trip via
`LiveChecks.checkDecodedRoundTrip`, and (for `allowPartial = false`,
`defaultRoles = true`, `binderData = .inline`) executed all live R56
`CompileCorrect.finalizedCheckedFull` and alias-fiber audit checks. -/
theorem compileAndFinalize_done
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    (h : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
            strip defaultRoles prefetch binderData onBinders modeCheck limits
            circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw') :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput out.prepared.toArray workers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (out.annotated = true → out.failures.isEmpty = true) ∧
    ∃ preStrip cm?,
      circuitMeta out preStrip = .ok cm? ∧
      Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
      artifact = strip preStrip ∧
      Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
      Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
      Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
      Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () ∧
      (allowPartial = false → defaultRoles = true → binderData = .inline →
        let canon := Ix.CompileM.canonInput out.prepared.toArray workers
        let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
        let sub := Ix.CompileM.LiveChecks.closure canon roots
        Ix.CompileM.finalizedExtends out.env preStrip = true ∧
        ∃ t envQ,
          Ix.Kernel.Reader.defaultTable = .ok t ∧
          Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
          Ix.CompileM.LiveChecks.artifactCheck t out.env = .ok () ∧
          Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
          (∀ allowed, allowedAliases = some allowed →
            Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed = .ok ()) ∧
          Ix.CompileM.LiveChecks.finalizeExtendsCheck t out.env preStrip = .ok ()) := by
  unfold Ix.CompileM.compileAndFinalize at h
  obtain ⟨_, _, h⟩ := io_prefetch_ok h
  obtain ⟨_, hrun⟩ := io_tryFinally_ok h
  obtain ⟨certRes, _, hCert, hrun⟩ := io_bind_ok hrun
  cases certRes with
  | error _ => cases hrun
  | ok out₀ =>
    have hrun := io_bind_pure_ok hrun
    obtain ⟨_, _, _, hrun⟩ := io_bind_ok hrun
    obtain ⟨_, _, _, hrun⟩ := io_bind_ok hrun
    rcases io_ite_ok hrun with ⟨_, hrun⟩ | ⟨href, hrun⟩
    · cases hrun
    · obtain ⟨er, _, htc, her⟩ := io_bind_ok hrun
      have herEq : er = .error (.ok (out, .done artifact bytes)) ∨
          er = .ok (.ok (out, .done artifact bytes)) := by
        cases er <;> (cases her; simp)
      rcases io_tryCatch_ok htc with hbody | ⟨_, _, _, hcatch⟩
      · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        have hPost : ∃ (preStrip : Ixon.Env) (cm? : Option Ixon.CircuitMeta),
            out₀ = out ∧
            circuitMeta out preStrip = .ok cm? ∧
            Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
            artifact = strip preStrip ∧
            Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
            Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
            Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
            Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () ∧
            (allowPartial = false → defaultRoles = true → binderData = .inline →
              let canon := Ix.CompileM.canonInput out.prepared.toArray workers
              let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
              let sub := Ix.CompileM.LiveChecks.closure canon roots
              Ix.CompileM.finalizedExtends out.env preStrip = true ∧
              ∃ t envQ,
                Ix.Kernel.Reader.defaultTable = .ok t ∧
                Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
                Ix.CompileM.LiveChecks.artifactCheck t out.env = .ok () ∧
                Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
                (∀ allowed, allowedAliases = some allowed →
                  Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed = .ok ()) ∧
                Ix.CompileM.LiveChecks.finalizeExtendsCheck t out.env preStrip = .ok ()) := by
          have hTail : ∀ (preStrip : Ixon.Env) {s1 s2 : ST.Internal.Void IO.RealWorld}
              (hjt : (do
                let cm? ← IO.ofExcept (circuitMeta out₀ preStrip)
                IO.ofExcept (Ix.CompileM.validateFinalized out₀.annotated modeCheck preStrip cm?)
                let t1 ← liftM IO.monoMsNow
                have a := strip preStrip
                unless Ix.CompileM.finalizedExtendsAnon preStrip a do
                  throw (IO.userError "live cert check: strip violated finalizedExtendsAnon")
                IO.ofExcept (Ix.CompileM.checkCircuitMetaAnon a cm?)
                let bs ← IO.ofExcept (Ixon.serEnvWithCircuitMeta a cm?)
                IO.ofExcept (Ix.CompileM.LiveChecks.checkDecodedRoundTrip a cm? bs)
                let t2 ← liftM IO.monoMsNow
                log (toString "serialize (" ++ toString bs.size ++ toString " bytes): " ++
                  toString (t2 - t1) ++ toString "ms")
                EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.done a bs))) s1 =
                EST.Out.ok er s2),
              ∃ cm?,
                out₀ = out ∧
                circuitMeta out preStrip = .ok cm? ∧
                Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
                artifact = strip preStrip ∧
                Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
                Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
                Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
                Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () := by
            intro preStrip _ _ hjt
            obtain ⟨cm?, _, hCm, hjt⟩ := io_bind_ok hjt
            obtain ⟨uVal, _, hVal, hjt⟩ := io_bind_ok hjt; cases uVal
            obtain ⟨_, _, _, hjt⟩ := io_bind_ok hjt
            rcases io_ite_ok hjt with ⟨hStripExt, hjt⟩ | ⟨_, hjt⟩
            · obtain ⟨uAnon, _, hAnon, hjt⟩ := io_bind_ok hjt; cases uAnon
              obtain ⟨bs, _, hSer, hjt⟩ := io_bind_ok hjt
              obtain ⟨uRt, _, hRt, hjt⟩ := io_bind_ok hjt; cases uRt
              obtain ⟨_, _, _, hjt⟩ := io_bind_ok hjt
              obtain ⟨_, _, _, hjt⟩ := io_bind_ok hjt
              have herVal := io_pure_ok hjt
              rcases herEq with h1 | h1
              · rw [h1] at herVal; cases herVal
                exact ⟨cm?, rfl, io_ofExcept_ok hCm, io_ofExcept_ok hVal, rfl, hStripExt,
                  io_ofExcept_ok hAnon, io_ofExcept_ok hSer, io_ofExcept_ok hRt⟩
              · rw [h1] at herVal; cases herVal
            · exact (io_bind_throw_ne_ok hjt).elim
          cases binderData with
          | off =>
            dsimp only at hbody
            have hbody := io_bind_pure_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨art, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_bind_pure_ok hbody
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · have hcond : (!allowPartial && defaultRoles && (Ix.CompileM.BinderDataMode.off != Ix.CompileM.BinderDataMode.off)) = false := by
                cases allowPartial <;> cases defaultRoles <;> decide
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbody
              obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
              exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
            · exact (io_bind_throw_ne_ok hbody).elim
          | inline =>
            dsimp only at hbody
            have hbody := io_bind_pure_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨art, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            let und := out₀.undecided ++
              (art.consts.fold (init := #[]) fun acc a lc =>
                if out₀.env.consts.contains a then acc else acc.push (a, lc)).filterMap
              fun (p : Address × Ixon.LazyConstant) => match p.2.get? with
                | some c =>
                  if !Ix.Compile.KernelAnnotate.unsafeOrPartial c &&
                      c.binders.any (·.nodes.any (·.isUndecided)) then some (toString p.1) else none
                | none => none
            have hInlineDone : ∀ {s1 s2 : ST.Internal.Void IO.RealWorld}
                {und : Array String}
                {k1 k2 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                (hc : (log (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder") >>= fun _ =>
                  forIn (und.extract 0 20) PUnit.unit (fun names _ => do
                    log (toString "binder data: undecided binder in safe " ++ toString names)
                    pure (ForInStep.yield PUnit.unit)) >>= fun _ =>
                  if und.isEmpty = true then k1
                  else (throw (IO.userError (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder")) : IO Unit) >>= fun _ => k2) s1 =
                  EST.Out.ok er s2),
                ∃ s1', k1 s1' = EST.Out.ok er s2 := by
              intro _ _ _ _ _ hc
              obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
              obtain ⟨_, _, _, hc⟩ := io_bind_ok hc
              rcases io_ite_ok hc with ⟨_, hc⟩ | ⟨_, hc⟩
              · exact ⟨_, hc⟩
              · exact (io_bind_throw_ne_ok hc).elim
            have hPeelIfThrow : ∀ {s1' s2' : ST.Internal.Void IO.RealWorld} {c : Bool} {m : String}
                {e1 e2 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                (_ : (if c = true then e1 else (throw (IO.userError m) : IO Unit) >>= fun _ => e2) s1' =
                  EST.Out.ok er s2'),
                c = true ∧ e1 s1' = EST.Out.ok er s2' := by
              intro _ _ _ _ _ _ h
              rcases io_ite_ok h with ⟨hc, h⟩ | ⟨_, h⟩
              · exact ⟨hc, h⟩
              · exact (io_bind_throw_ne_ok h).elim
            have hPeelMatchThrow : ∀ {β : Type} {s1' s2' : ST.Internal.Void IO.RealWorld}
                {q : Except String β} {m : String}
                {e1 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                {e2 : IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                (_ : (match q with | .ok _ => e1 | .error _ => (throw (IO.userError m) : IO Unit) >>= fun _ => e2) s1' =
                  EST.Out.ok er s2'),
                (∃ envQ, q = .ok envQ) ∧ e1 s1' = EST.Out.ok er s2' := by
              intro _ _ _ q _ _ _ h
              cases q with
              | ok envQ => exact ⟨⟨envQ, rfl⟩, h⟩
              | error _ => exact (io_bind_throw_ne_ok h).elim
            -- Peel `h1` identically in each of the 5 `hInlineDone` branches without `isDefEq` on nested tails.
            have hGetRes : ∀ {s1' s2' : ST.Internal.Void IO.RealWorld}
                (hfe : Ix.CompileM.finalizedExtends out₀.env art = true)
                (hlive : (!allowPartial && defaultRoles && (Ix.CompileM.BinderDataMode.inline != Ix.CompileM.BinderDataMode.off)) = true →
                  ∃ t envQ,
                    Ix.Kernel.Reader.defaultTable = .ok t ∧
                    Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
                    Ix.CompileM.LiveChecks.artifactCheck t out₀.env = .ok () ∧
                    Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                      (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                      (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) = .ok envQ ∧
                    (∀ allowed, allowedAliases = some allowed →
                      Ix.CompileM.LiveChecks.aliasFiberAuditCheck art
                        (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                          (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                        allowed = .ok ()) ∧
                    Ix.CompileM.LiveChecks.finalizeExtendsCheck t out₀.env art = .ok ())
                (ht : (do
                  let cm? ← IO.ofExcept (circuitMeta out₀ art)
                  IO.ofExcept (Ix.CompileM.validateFinalized out₀.annotated modeCheck art cm?)
                  let t1 ← liftM IO.monoMsNow
                  unless Ix.CompileM.finalizedExtendsAnon art (strip art) do
                    throw (IO.userError "live cert check: strip violated finalizedExtendsAnon")
                  IO.ofExcept (Ix.CompileM.checkCircuitMetaAnon (strip art) cm?)
                  let bytes ← IO.ofExcept (Ixon.serEnvWithCircuitMeta (strip art) cm?)
                  IO.ofExcept (Ix.CompileM.LiveChecks.checkDecodedRoundTrip (strip art) cm? bytes)
                  let __do_lift ← liftM IO.monoMsNow
                  log (toString "serialize (" ++ toString bytes.size ++ toString " bytes): " ++
                    toString (__do_lift - t1) ++ toString "ms")
                  EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.done (strip art) bytes))) s1' =
                  EST.Out.ok er s2'),
                ∃ (preStrip : Ixon.Env) (cm? : Option Ixon.CircuitMeta),
                  out₀ = out ∧
                  circuitMeta out preStrip = .ok cm? ∧
                  Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
                  artifact = strip preStrip ∧
                  Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
                  Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
                  Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
                  Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok () ∧
                  (allowPartial = false → defaultRoles = true → Ix.CompileM.BinderDataMode.inline = .inline →
                    let canon := Ix.CompileM.canonInput out.prepared.toArray workers
                    let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
                    let sub := Ix.CompileM.LiveChecks.closure canon roots
                    Ix.CompileM.finalizedExtends out.env preStrip = true ∧
                    ∃ t envQ,
                      Ix.Kernel.Reader.defaultTable = .ok t ∧
                      Ix.CompileM.LiveChecks.roleEvidenceCheck = true ∧
                      Ix.CompileM.LiveChecks.artifactCheck t out.env = .ok () ∧
                      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
                      (∀ allowed, allowedAliases = some allowed →
                        Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed = .ok ()) ∧
                      Ix.CompileM.LiveChecks.finalizeExtendsCheck t out.env preStrip = .ok ()) := by
              intro _ _ hfe hlive ht
              obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art ht
              subst houtEq
              exact ⟨art, cm?, rfl, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun ha hd _ =>
                ⟨hfe, hlive (by rw [ha, hd]; decide)⟩⟩
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · cases hrb : art.roleBinding with
              | none =>
                simp only [hrb] at hbody
                obtain ⟨_, h1⟩ := hInlineDone hbody
                have h1 := io_bind_pure_ok h1
                obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                  obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                  obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                  cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                      (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                      (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                        (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                  | ok envQ =>
                    rw [hq] at h1; dsimp only at h1
                    cases hAlOpt : allowedAliases with
                    | none =>
                      simp only [hAlOpt] at h1
                      obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                      simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                    | some allowed =>
                      simp only [hAlOpt] at h1
                      obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                      obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                      simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                  | error _ =>
                    rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
              | some b =>
                simp only [hrb] at hbody
                cases ht : Ix.Kernel.RoleTable.ofBytes b.bytes with
                | none =>
                  simp only [ht] at hbody
                  obtain ⟨_, h1⟩ := hInlineDone hbody
                  have h1 := io_bind_pure_ok h1
                  obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                  rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                  · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                    obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                    obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                    cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                        (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                          (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                        (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                          (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                    | ok envQ =>
                      rw [hq] at h1; dsimp only at h1
                      cases hAlOpt : allowedAliases with
                      | none =>
                        simp only [hAlOpt] at h1
                        obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                        simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                      | some allowed =>
                        simp only [hAlOpt] at h1
                        obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                        obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                        simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                    | error _ =>
                      rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                  · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
                | some t =>
                  simp only [ht] at hbody
                  rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
                  · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                    obtain ⟨_, h1⟩ := hInlineDone (io_undecided_ok hbody)
                    have h1 := io_bind_pure_ok h1
                    obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                    rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                    · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                      obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                      obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                      cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                          (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                          (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                      | ok envQ =>
                        rw [hq] at h1; dsimp only at h1
                        cases hAlOpt : allowedAliases with
                        | none =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                        | some allowed =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                      | error _ =>
                        rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                    · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
                  · obtain ⟨_, h1⟩ := hInlineDone hbody
                    have h1 := io_bind_pure_ok h1
                    obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
                    rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
                    · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                      obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                      obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                      cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                          (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                          (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                            (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                      | ok envQ =>
                        rw [hq] at h1; dsimp only at h1
                        cases hAlOpt : allowedAliases with
                        | none =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                        | some allowed =>
                          simp only [hAlOpt] at h1
                          obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                          obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                          simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                      | error _ =>
                        rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
                    · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
            · obtain ⟨_, h1⟩ := hInlineDone hbody
              have h1 := io_bind_pure_ok h1
              obtain ⟨hfe, h1⟩ := hPeelIfThrow h1
              rcases io_ite_ok h1 with ⟨hcond, h1⟩ | ⟨hcond, h1⟩
              · obtain ⟨t, _, ht, h1⟩ := io_bind_ok h1
                obtain ⟨hrec, h1⟩ := hPeelIfThrow h1
                obtain ⟨uArt, _, hArt, h1⟩ := io_bind_ok h1; cases uArt
                cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt out₀.env t
                    (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                      (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))
                    (blocksOf (Ix.CompileM.LiveChecks.closure (Ix.CompileM.canonInput out₀.prepared.toArray workers)
                      (Ix.CompileM.LiveChecks.logicalRoots out₀.prepared))) with
                | ok envQ =>
                  rw [hq] at h1; dsimp only at h1
                  cases hAlOpt : allowedAliases with
                  | none =>
                    simp only [hAlOpt] at h1
                    obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                    simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha), io_ofExcept_ok hFin⟩) h1
                  | some allowed =>
                    simp only [hAlOpt] at h1
                    obtain ⟨uAl, _, hAl, h1⟩ := io_bind_ok h1; cases uAl
                    obtain ⟨uFin, _, hFin, h1⟩ := io_bind_ok h1; cases uFin
                    simpa only [hAlOpt] using hGetRes hfe (fun _ => ⟨t, envQ, io_ofExcept_ok ht, hrec, io_ofExcept_ok hArt, hq, (fun _ ha => by rw [hAlOpt] at ha; cases ha; exact io_ofExcept_ok hAl), io_ofExcept_ok hFin⟩) h1
                | error _ =>
                  rw [hq] at h1; exact (io_bind_throw_ne_ok h1).elim
              · exact hGetRes hfe (fun h2 => by rw [h2] at hcond; cases hcond) h1
          | post =>
            dsimp only at hbody
            have hPrelim : ∀ {s1 s2 : ST.Internal.Void IO.RealWorld}
                {k : Ixon.Env → IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
                  (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization)))}
                {c : Bool} {m1 m2 : IO Ixon.Env}
                (h : (if c = true then m1 >>= k else m2 >>= k) s1 = EST.Out.ok er s2),
                ∃ prelim s1' s2', k prelim s1' = EST.Out.ok er s2' := by
              intro _ _ _ _ _ _ h
              rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩ <;>
                (obtain ⟨p, _, _, h⟩ := io_bind_ok h; exact ⟨p, _, _, h⟩)
            obtain ⟨prelim, _, _, hbody⟩ := hPrelim hbody
            obtain ⟨ab, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_undecided_ok hbody
            have hbody := io_bind_pure_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨art, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_bind_pure_ok hbody
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
              · obtain ⟨t, _, _, hbody⟩ := io_bind_ok hbody
                cases hrec : Ix.CompileM.LiveChecks.roleEvidenceCheck with
                | false => simp [hrec] at hbody; exact (io_bind_throw_ne_ok hbody).elim
                | true =>
                  simp only [hrec, ↓reduceIte] at hbody
                  obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                  cases hq : Ix.LeanIngress.checkSourceCollapsedBundledAt ab.1 t _ _ with
                  | error _ => rw [hq] at hbody; exact (io_bind_throw_ne_ok hbody).elim
                  | ok _ =>
                    rw [hq] at hbody; dsimp only at hbody
                    cases hAlOpt : allowedAliases with
                    | none =>
                      simp only [hAlOpt] at hbody
                      obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                      obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
                      exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
                    | some _ =>
                      simp only [hAlOpt] at hbody
                      obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                      obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                      obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
                      exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
              · obtain ⟨cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt⟩ := hTail art hbody
                exact ⟨art, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, fun _ _ h => by cases h⟩
            · exact (io_bind_throw_ne_ok hbody).elim
        obtain ⟨preStrip, cm?, houtEq, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, hlive⟩ := hPost
        subst houtEq
        unfold Ix.CompileM.compileCertified at hCert
        obtain ⟨_, _, _, hCert⟩ := io_bind_ok hCert
        cases hprep : Ix.CompileM.prepareCertified source constants with
        | error _ => simp only [hprep] at hCert; cases hCert
        | ok p =>
          rcases p with ⟨prepared, annotated⟩
          simp only [hprep] at hCert
          have hCert := io_bind_pure_ok hCert
          obtain ⟨_, _, _, hCert⟩ := io_bind_ok hCert
          obtain ⟨_, _, _, hCert⟩ := io_bind_ok hCert
          obtain ⟨hpr, han, henv, hann⟩ := compileCertifiedPrepared_ok hCert
          subst hpr han
          have hap : allowPartial = true ∨ out₀.failures.isEmpty = true := by
            cases allowPartial with
            | true => exact .inl rfl
            | false =>
              cases hfe' : out₀.failures.isEmpty with
              | true => exact .inr rfl
              | false => rw [hfe'] at href; cases href
          exact ⟨rfl, hap, henv, hann, preStrip, cm?, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, hlive⟩
      · cases hcatch
        rcases herEq with h1 | h1 <;> cases h1

/-! ## Written-artifact serialization specification and `compileWritten_sound` -/

/-- What `compileAndFinalize` establishes about the serialized `bytes` and
optional §7 circuit metadata on a `.done artifact bytes` result, anchored at an
explicit pre-`strip` artifact `preStrip` and metadata payload `cm?`. -/
def WrittenBytesSpecAt (preStrip : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (out : Ix.CompileM.CertifiedOut) (modeCheck : Ix.CompileM.ModeChecker)
    (strip : Ixon.Env → Ixon.Env)
    (circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta))
    (artifact : Ixon.Env) (bytes : ByteArray) : Prop :=
  circuitMeta out preStrip = .ok cm? ∧
  Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
  (out.annotated = true → ∃ msg, modeCheck preStrip = .ok msg) ∧
  artifact = strip preStrip ∧
  Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
  Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
  Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
  match cm? with
  | none => Ixon.serEnv artifact = .ok bytes
  | some cm =>
    CircuitMetaValid preStrip cm ∧
    CircuitMetaValid artifact cm ∧
    (artifact.named.isEmpty = true → ∀ g ∈ cm.guesses, g.name = none) ∧
    ∃ envBytes sec,
      Ixon.serEnv artifact = .ok envBytes ∧
      Ixon.CircuitMeta.serSection cm = .ok sec ∧
      Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
      bytes = envBytes ++ sec

/-- What `compileAndFinalize` establishes about the serialized `bytes` and
optional §7 circuit metadata on a `.done artifact bytes` result. -/
def WrittenBytesSpec (out : Ix.CompileM.CertifiedOut) (modeCheck : Ix.CompileM.ModeChecker)
    (strip : Ixon.Env → Ixon.Env)
    (circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta))
    (artifact : Ixon.Env) (bytes : ByteArray) : Prop :=
  ∃ preStrip cm?,
    WrittenBytesSpecAt preStrip cm? out modeCheck strip circuitMeta artifact bytes

private theorem writtenBytesSpecAt_of_done
    {out : Ix.CompileM.CertifiedOut} {modeCheck : Ix.CompileM.ModeChecker}
    {strip : Ixon.Env → Ixon.Env}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {preStrip artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta} {bytes : ByteArray}
    (hCm : circuitMeta out preStrip = .ok cm?)
    (hVal : Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok ())
    (hStrip : artifact = strip preStrip)
    (hStripExt : Ix.CompileM.finalizedExtendsAnon preStrip artifact = true)
    (hAnon : Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok ())
    (hSer : Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes) :
    WrittenBytesSpecAt preStrip cm? out modeCheck strip circuitMeta artifact bytes := by
  obtain ⟨hMode, hMeta⟩ := validateFinalized_ok hVal
  refine ⟨hCm, hVal, hMode, hStrip, hStripExt, hAnon, hSer, ?_⟩
  cases cm? with
  | none => exact hSer
  | some cm =>
    have hcv := hMeta cm rfl
    have hcvArt : CircuitMetaValid artifact cm :=
      hcv.mono (fun _ hc => (finalizedExtendsAnon_sound hStripExt).contains_const hc)
    obtain ⟨envBytes, sec, hEnv, hSec, hBytes⟩ :=
      (serEnvWithCircuitMeta_some_iff artifact cm bytes).mp hSer
    obtain ⟨sec', hSec', hGet', -⟩ := hcv.roundTrip
    rw [hSec] at hSec'
    cases hSec'
    exact ⟨hcv, hcvArt, checkCircuitMetaAnon_ok hAnon, envBytes, sec, hEnv, hSec, hGet', hBytes⟩

private theorem writtenBytesSpec_of_done
    {out : Ix.CompileM.CertifiedOut} {modeCheck : Ix.CompileM.ModeChecker}
    {strip : Ixon.Env → Ixon.Env}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {preStrip artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta} {bytes : ByteArray}
    (hCm : circuitMeta out preStrip = .ok cm?)
    (hVal : Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok ())
    (hStrip : artifact = strip preStrip)
    (hStripExt : Ix.CompileM.finalizedExtendsAnon preStrip artifact = true)
    (hAnon : Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok ())
    (hSer : Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes) :
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes :=
  ⟨preStrip, cm?, writtenBytesSpecAt_of_done hCm hVal hStrip hStripExt hAnon hSer⟩

/-- **Anonymous written-artifact soundness** (covers both finalized and
`--anon`-stripped outputs of `compileAndFinalize`). -/
theorem compileWritten_sound_anon
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {sub : Ix.Environment} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (sourceQ : SourceAcceptsQ blocksOf (Ix.CompileM.canonInput out.prepared.toArray workers)
      roots sub out.env t envQ)
    (hnone : NoFailure out.failures sub)
    (hart : artifactCheck t out.env = .ok ())
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtendsAnon out.env artifact = true) :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  obtain ⟨hprep, hap, ⟨env, hconsts, hrep, -⟩, -, preStrip, cm?, hCm, hVal, hStrip, hStripExt, hAnon, hSer, -, -⟩ :=
    compileAndFinalize_done hdone
  obtain ⟨hbound, hagree, hev⟩ := artifactCheck_sound hart
  have hsrc := sourceAcceptsQ_of_consts_eq hconsts.symm sourceQ
  have hpres := compileCorrect_transfer_anon.{w} table hsrc hrep hnone hbound hagree hev evChecks hfe
  exact ⟨hprep, hap, hpres, writtenBytesSpec_of_done hCm hVal hStrip hStripExt hAnon hSer⟩

/-- **Written-artifact soundness for `Ix.CompileM.compileAndFinalize`** (unstripped
finalized artifacts): ties `compileAndFinalize`'s exact `.done artifact bytes`
result to `compileCorrect_transfer`, `validateFinalized`, `checkCircuitMetaAnon`,
and `Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes` (including canonical
§7 section validation and suffix framing when `cm? = some cm`). -/
theorem compileWritten_sound
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {sub : Ix.Environment} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (sourceQ : SourceAcceptsQ blocksOf (Ix.CompileM.canonInput out.prepared.toArray workers)
      roots sub out.env t envQ)
    (hnone : NoFailure out.failures sub)
    (hart : artifactCheck t out.env = .ok ())
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtends out.env artifact = true) :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    Published artifact sub ∧
    Extends out.env artifact ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  have hext := finalizedExtends_sound hfe
  have hAnon : Ix.CompileM.finalizedExtendsAnon out.env artifact = true := by
    unfold Ix.CompileM.finalizedExtends at hfe
    exact ((Bool.and_eq_true _ _).mp hfe).1
  obtain ⟨hprep, hap, hpres, hspec⟩ :=
    compileWritten_sound_anon.{w} hdone table sourceQ hnone hart evChecks hAnon
  refine ⟨hprep, hap, fun n ci hci => ?_, hext, hpres, hspec⟩
  obtain ⟨d, _, _, hd, -⟩ := hpres.2.1 n ci hci
  obtain ⟨d', hd', -⟩ := hext.namedGet n d hd
  exact ⟨d', hd'⟩

/-- Executed-check variant of `compileWritten_sound` (parallel to
`CompileCorrect.checked`), discharging `SourceAcceptsQ` via
`checkSourceCollapsedBundledAt`, `RoleEvidenceChecks` via
`RoleClosure.roleEvidenceCheck`, and `NoFailure` directly from
`allowPartial = false` (via `noFailure_of_isEmpty`). -/
theorem compileWritten_sound_checked (V : Type w) [SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient :
      let canon := Ix.CompileM.canonInput out.prepared.toArray workers
      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t (closure canon roots)
        (blocksOf (closure canon roots)) = .ok envQ)
    (hart : artifactCheck t out.env = .ok ())
    (hfe : Ix.CompileM.finalizedExtends out.env artifact = true) :
    let sub := closure (Ix.CompileM.canonInput out.prepared.toArray workers) roots
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    out.failures.isEmpty = true ∧
    Published artifact sub ∧
    Extends out.env artifact ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  have hap := (compileAndFinalize_done hdone).2.1
  have hemp : out.failures.isEmpty = true := hap.resolve_left Bool.false_ne_true
  let canon := Ix.CompileM.canonInput out.prepared.toArray workers
  have hsrc := sourceAcceptsQ_of_check V (closureCorrect canon roots) quotient
  obtain ⟨hprep, -, hpub, hext, hpres, hspec⟩ := compileWritten_sound.{w} hdone table hsrc
    (noFailure_of_isEmpty hemp) hart (RoleClosure.roleEvidenceChecks_of_check V evidence) hfe
  exact ⟨hprep, hemp, hpub, hext, hpres, hspec⟩

/-! ## Closed live R56 soundness (`compileWritten_sound_live`) -/

private theorem isClosure_congr_consts {env₁ env₂ : Ix.Environment} {roots : List Ix.Name}
    {sub : Ix.Environment} (heq : env₁.consts = env₂.consts)
    (h : IsClosure env₁ roots sub) : IsClosure env₂ roots sub := by
  have hreach : ∀ n, Reaches env₁ roots n ↔ Reaches env₂ roots n := by
    intro n; constructor <;> intro hr
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih => exact .step ih (by unfold DependsOn at hd ⊢; rwa [← heq])
    · induction hr with
      | root hm => exact .root hm
      | step _ hd ih => exact .step ih (by unfold DependsOn at hd ⊢; rwa [heq])
  intro n
  exact ⟨fun hr => by rw [← heq]; exact (h n).1 ((hreach n).mpr hr),
    fun hr => (h n).2 (fun h1 => hr ((hreach n).mp h1))⟩

private theorem liveChecks_nameEq_eq : Ix.CompileM.LiveChecks.nameEq = nameEq := by
  funext a b
  induction a generalizing b with
  | anonymous h => cases b <;> simp [Ix.CompileM.LiveChecks.nameEq, nameEq]
  | str p s h ih => cases b <;> simp [Ix.CompileM.LiveChecks.nameEq, nameEq, ih]
  | num p i h ih => cases b <;> simp [Ix.CompileM.LiveChecks.nameEq, nameEq, ih]

private theorem liveChecks_hasStrLit_eq : Ix.CompileM.LiveChecks.hasStrLit = hasStrLit := by
  funext e
  induction e with
  | lit l _ => cases l <;> rfl
  | app f a _ ihf iha => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, ihf, iha]
  | lam _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, iht, ihb]
  | forallE _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, iht, ihb]
  | letE _ t v b _ _ iht ihv ihb => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, iht, ihv, ihb]
  | mdata _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, ih]
  | proj _ _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasStrLit, hasStrLit, ih]
  | _ => rfl

private theorem liveChecks_hasNatLit_eq : Ix.CompileM.LiveChecks.hasNatLit = hasNatLit := by
  funext e
  induction e with
  | lit l _ => cases l <;> rfl
  | app f a _ ihf iha => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, ihf, iha]
  | lam _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, iht, ihb]
  | forallE _ t b _ _ iht ihb => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, iht, ihb]
  | letE _ t v b _ _ iht ihv ihb => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, iht, ihv, ihb]
  | mdata _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, ih]
  | proj _ _ e _ ih => simp only [Ix.CompileM.LiveChecks.hasNatLit, hasNatLit, ih]
  | _ => rfl

private theorem liveChecks_literalSupport_eq :
    Ix.CompileM.LiveChecks.literalSupport = literalSupport := by
  funext ci
  unfold Ix.CompileM.LiveChecks.literalSupport literalSupport
  rw [liveChecks_hasStrLit_eq, liveChecks_hasNatLit_eq]
  rfl

private theorem liveChecks_dependencies_eq :
    Ix.CompileM.LiveChecks.dependencies = dependencies := by
  funext recursors ci
  unfold Ix.CompileM.LiveChecks.dependencies dependencies
  rw [liveChecks_literalSupport_eq, liveChecks_nameEq_eq]
  rfl

private theorem liveChecks_closureStep_eq :
    Ix.CompileM.LiveChecks.closureStep = closureStep := by
  funext env recursors s
  unfold Ix.CompileM.LiveChecks.closureStep closureStep
  rw [liveChecks_dependencies_eq]
  rfl

private theorem liveChecks_closure_eq (env : Ix.Environment) (roots : List Ix.Name) :
    Ix.CompileM.LiveChecks.closure env roots = closure env roots := by
  unfold Ix.CompileM.LiveChecks.closure closure closureLoop
  rw [liveChecks_closureStep_eq]
  rfl

private theorem liveChecks_preludeAgreeB_eq :
    Ix.CompileM.LiveChecks.preludeAgreeB = PreludeAgree.preludeAgreeB := by
  funext preS preA
  unfold Ix.CompileM.LiveChecks.preludeAgreeB PreludeAgree.preludeAgreeB
  rfl

private theorem liveChecks_admitsOf_eq :
    Ix.CompileM.LiveChecks.admitsOf = RoleClosure.admitsOf := by
  funext bd; cases bd <;> rfl

private theorem liveChecks_defaultAdmits_eq :
    Ix.CompileM.LiveChecks.defaultAdmits = RoleClosure.defaultAdmits :=
  congrArg (fun f => f Ix.Kernel.Admission.defaultBinding) liveChecks_admitsOf_eq

private theorem liveChecks_preludeAgreesOf_eq :
    Ix.CompileM.LiveChecks.preludeAgreesOf = RoleClosure.preludeAgreesOf := by
  funext tbl
  cases tbl with
  | error _ => rfl
  | ok t =>
    dsimp only [Ix.CompileM.LiveChecks.preludeAgreesOf, RoleClosure.preludeAgreesOf,
      RoleClosure.agreesOfReadings]
    cases Ix.Kernel.Reader.preludeFor (md := .source) t with
    | error _ => rfl
    | ok preS =>
      cases Ix.Kernel.Reader.preludeFor (md := .anon) t with
      | error _ => rfl
      | ok preA =>
        have h : Ix.CompileM.LiveChecks.preludeAgreeB = PreludeAgree.preludeAgreeB :=
          liveChecks_preludeAgreeB_eq
        rw [h]

private theorem liveChecks_preludeAgrees_eq :
    Ix.CompileM.LiveChecks.preludeAgrees = RoleClosure.preludeAgrees :=
  congrArg (fun f => f Ix.Kernel.Reader.defaultTable) liveChecks_preludeAgreesOf_eq

private theorem liveChecks_roleEvidenceCheck_eq :
    Ix.CompileM.LiveChecks.roleEvidenceCheck = RoleClosure.roleEvidenceCheck := by
  unfold Ix.CompileM.LiveChecks.roleEvidenceCheck RoleClosure.roleEvidenceCheck
  rw [liveChecks_defaultAdmits_eq, liveChecks_preludeAgrees_eq]
  have h1 : Ix.CompileM.LiveChecks.closureCheck = RoleClosure.closureCheck := rfl
  have h2 : Ix.CompileM.LiveChecks.preparedDefault = RoleClosure.preparedDefault := rfl
  have h3 : Ix.CompileM.LiveChecks.fallbackHashed = RoleClosure.fallbackHashed := rfl
  rw [h1, h2, h3]

private theorem liveChecks_recordOk_eq :
    Ix.CompileM.LiveChecks.recordOk = EvidenceCheck.recordOk := by
  funext ixe b full fb roles bound fbBlobs inReach rename a
  unfold Ix.CompileM.LiveChecks.recordOk EvidenceCheck.recordOk
  have hopt_eq : ∀ x y : Option Ixon.Constant, (x == y) = decide (x = y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [opt_const_beq_refl]
    · have hf : (x == y) = false := by
        cases hb : (x == y)
        · rfl
        · exact absurd (opt_const_eq_of_beq hb) h
      simp [h, hf]
  have hconst_eq : ∀ x y : Ixon.Constant, (x == y) = decide (x = y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [const_beq_refl]
    · have hf : (x == y) = false := by
        cases hb : (x == y)
        · rfl
        · exact absurd (const_eq_of_beq hb) h
      simp [h, hf]
  have hbr : Ix.CompileM.LiveChecks.bundleRecord b a = EvidenceCheck.bundleRecord b a := rfl
  have hrec : Ix.CompileM.LiveChecks.recordAt ixe a = recordAt ixe a := rfl
  have hty : Ix.CompileM.LiveChecks.typeOf b = EvidenceReading.typeOf b := rfl
  rw [hbr, hrec, hty]
  cases EvidenceCheck.bundleRecord b a with
  | none => rfl
  | some c =>
    dsimp only
    cases c.info with
    | defn d =>
      dsimp only
      simp only [hopt_eq, hconst_eq]
      cases recordAt ixe a with
      | none => rfl
      | some c' => dsimp only; rfl
    | _ => rfl

private theorem liveChecks_evidenceCheckB_eq :
    Ix.CompileM.LiveChecks.evidenceCheckB = EvidenceCheck.check := by
  funext ixe t b tA preA
  unfold Ix.CompileM.LiveChecks.evidenceCheckB EvidenceCheck.check
  rw [liveChecks_recordOk_eq]
  have hconst_eq : ∀ x y : Ixon.Constant, (x == y) = decide (x = y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp [const_beq_refl]
    · have hf : (x == y) = false := by
        cases hb : (x == y)
        · rfl
        · exact absurd (const_eq_of_beq hb) h
      simp [h, hf]
  have htail : ∀ (xs : List (Address × Ixon.Constant)),
      xs.all (fun p =>
        match recordAt ixe p.1, EvidenceCheck.fallbackStore preA p.1 with
        | some c', some c => c' == c
        | _, _ => true) =
      xs.all (fun p =>
        match recordAt ixe p.1, EvidenceCheck.fallbackStore preA p.1 with
        | some c', some c => decide (c' = c)
        | _, _ => true) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.all_cons, ih]
      cases recordAt ixe p.1 <;> cases EvidenceCheck.fallbackStore preA p.1 <;> simp [hconst_eq]
  have hrecEq : Ix.CompileM.LiveChecks.recordAt = recordAt := rfl
  have hownEq : Ix.CompileM.LiveChecks.ownerOf = ownerOf := rfl
  have hgrEq : Ix.CompileM.LiveChecks.groundRoles = groundRoles := rfl
  have hfbEq : Ix.CompileM.LiveChecks.fallbackStore = EvidenceCheck.fallbackStore := rfl
  have hfsEq : Ix.CompileM.LiveChecks.fullStore = EvidenceCheck.fullStore := rfl
  have hrsEq : Ix.CompileM.LiveChecks.recordSuccs = EvidenceCheck.recordSuccs := by
    funext e a; unfold Ix.CompileM.LiveChecks.recordSuccs EvidenceCheck.recordSuccs
    rw [hrecEq, hownEq]
    cases recordAt e a <;> rfl
  have hrlEq : Ix.CompileM.LiveChecks.reachLoop = EvidenceCheck.reachLoop := by
    funext e fuel s fr
    induction fuel generalizing s fr with
    | zero => rfl
    | succ fuel ih =>
      unfold Ix.CompileM.LiveChecks.reachLoop EvidenceCheck.reachLoop
      have hst : Ix.CompileM.LiveChecks.reachStep e s fr = EvidenceCheck.reachStep e s fr := by
        unfold Ix.CompileM.LiveChecks.reachStep EvidenceCheck.reachStep; rw [hrsEq]
      rw [hst]
      split
      · rfl
      · exact ih _ _
  have hrdEq : Ix.CompileM.LiveChecks.reachSeeds = EvidenceCheck.reachSeeds := by
    funext e tbl ro a; unfold Ix.CompileM.LiveChecks.reachSeeds EvidenceCheck.reachSeeds
    rw [hgrEq]
  have hroEq : Ix.CompileM.LiveChecks.reachOf = EvidenceCheck.reachOf := by
    funext e tbl ro a; unfold Ix.CompileM.LiveChecks.reachOf EvidenceCheck.reachOf
    rw [hrdEq, hrlEq]
  have hpaEq : Ix.CompileM.LiveChecks.proofAddrs = EvidenceCheck.proofAddrs := rfl
  have hexEq : Ix.CompileM.LiveChecks.expectedOf = EvidenceCheck.expectedOf := rfl
  rw [hrecEq, hfbEq, hfsEq, hroEq, hpaEq, hexEq]
  have hpair : ∀ {x y z : Bool}, x = y → (z && x) = (z && y) := fun h => by rw [h]
  exact hpair (htail (preA.records ++ preA.evidence).toList)

private theorem liveChecks_evidenceCheckOf_eq (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) :
    (fun qb db => Ix.CompileM.LiveChecks.evidenceCheckOf qb db t ixe) =
    (fun qb db => EvidenceCheck.evidenceCheckOf qb db Ix.Kernel.Reader.preludeFor t ixe) := by
  funext qb db
  cases qb with
  | error _ => cases db <;> rfl
  | ok b =>
    cases db with
    | error _ => rfl
    | ok bd =>
      dsimp only [Ix.CompileM.LiveChecks.evidenceCheckOf, EvidenceCheck.evidenceCheckOf]
      generalize Ix.Kernel.Admission.admitBinding Address.admissionHash bd = adm
      cases adm with
      | error _ => rfl
      | ok tA =>
        dsimp only
        cases Ix.Kernel.Reader.preludeFor tA with
        | error _ => rfl
        | ok preA =>
          dsimp only
          rw [liveChecks_evidenceCheckB_eq]

private theorem liveChecks_evidenceCheck_eq (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) :
    Ix.CompileM.LiveChecks.evidenceCheck t ixe = EvidenceCheck.evidenceCheck t ixe :=
  congrFun (congrFun (liveChecks_evidenceCheckOf_eq t ixe) (Ix.RoleEvidence.quotientBundle ()))
    Ix.Kernel.Admission.defaultBinding

private theorem liveChecks_artifactCheck_eq (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) :
    Ix.CompileM.LiveChecks.artifactCheck t ixe = artifactCheck t ixe := by
  unfold Ix.CompileM.LiveChecks.artifactCheck artifactCheck
  rw [liveChecks_evidenceCheck_eq]
  have h1 : Ix.CompileM.LiveChecks.publishedRolesBound t ixe = publishedRolesBound t ixe := rfl
  have h2 : Ix.CompileM.LiveChecks.publishedAgree ixe = publishedAgree ixe := rfl
  rw [h1, h2]

private theorem liveChecks_aliasFiberAuditCheck_eq (ixe : Ixon.Env) (sub : Ix.Environment)
    (allowed : List (Ix.Name × Ix.Name)) :
    Ix.CompileM.LiveChecks.aliasFiberAuditCheck ixe sub allowed =
      aliasFiberAuditCheck ixe sub allowed := rfl

private theorem liveCheckStep_bind_ok {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (Ix.CompileM.LiveChecks.checkStep b msg >>= k) = .ok ()) : b = true ∧ k () = .ok () := by
  cases b with
  | false => simp [Ix.CompileM.LiveChecks.checkStep, bind, Except.bind] at h
  | true => simpa [Ix.CompileM.LiveChecks.checkStep, bind, Except.bind] using h

/-- Soundness of the `module`-visible `LiveChecks.finalizeExtendsCheck`:
yields `Ix.Cert.FinalizedExtends t ixe ixeFinal` identically to
`Ix.Cert.finalizeExtendsCheck_sound`. -/
theorem liveChecks_finalizeExtendsCheck_sound {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (h : Ix.CompileM.LiveChecks.finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    FinalizedExtends t ixe ixeFinal := by
  unfold Ix.CompileM.LiveChecks.finalizeExtendsCheck at h
  obtain ⟨h1, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h2, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h3, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h4, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h5a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h5b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h6a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h6b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h7a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h7b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h8a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h8b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h8c, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h9a, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h9b, h⟩ := liveCheckStep_bind_ok h
  obtain ⟨h9c, h⟩ := liveCheckStep_bind_ok h
  have hConsts : ∀ a lc, ixe.consts.get? a = some lc →
      ∃ lc', ixeFinal.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get? := by
    intro a lc hlk
    have hmem : (a, lc) ∈ ixe.consts.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h1 (a, lc) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.consts.get? a with
    | none => rw [hlk'] at hi; cases hi
    | some lc' =>
      rw [hlk'] at hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      exact ⟨lc', rfl, ByteArray.ext hi.1, opt_const_eq_of_beq hi.2⟩
  have hSeeds : ∀ n d, ixe.named.get? n = some d →
      ixeFinal.consts.contains d.addr = true → ixe.consts.contains d.addr = true := by
    intro n d hlk hcF
    obtain ⟨n', _, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h2 (n', d) hmem
    simpa [hcF] using hi
  have hOwner : ∀ a c, recordAt ixe a = some c → ownerOf a c ≠ a →
      ixe.consts.contains (ownerOf a c) = true := by
    intro a c hrec hne
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h3 (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      simp only [Bool.or_eq_true, beq_iff_eq] at hi
      exact hi.resolve_left hne
  have hRefs : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.consts.contains b = true → ixe.consts.contains b = true := by
    intro a c hrec b href hcF
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h4 (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      have hbi := List.all_eq_true.mp hi b (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp href))
      simpa [hcF] using hbi
  have hGround : ∀ a b, ixe.consts.contains a = true → GroundEdge ixeFinal a b → GroundEdge ixe a b := by
    intro a b ha hg
    obtain ⟨hbF, t', hdt, s, hs, hbr⟩ := hg
    rw [table] at hdt; cases hdt
    have hgrEq : ∀ r, Ix.CompileM.LiveChecks.groundRoles r = groundRoles r := fun _ => rfl
    have hlitEq : ∀ c, Ix.CompileM.LiveChecks.literalRoles c = literalRoles c := fun _ => rfl
    have hrecEq : ∀ e x, Ix.CompileM.LiveChecks.recordAt e x = recordAt e x := fun _ _ => rfl
    have hownEq : ∀ x c, Ix.CompileM.LiveChecks.ownerOf x c = ownerOf x c := fun _ _ => rfl
    have hbOrig : ixe.consts.contains b = true := by
      cases hbc : ixe.consts.contains b with
      | true => rfl
      | false =>
        have hsi := List.all_eq_true.mp h5b s (Ix.Kernel.Role.mem_all s)
        simp only [hs, hbF, hbc, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hsi
        rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
        · have hri := List.all_eq_true.mp hsi.1 r (Ix.Kernel.Role.mem_all r)
          have hgrB : (groundRoles r).contains s = true := List.elem_eq_true_of_mem hgr
          simp only [hgrEq, hgrB, ↓reduceIte, hrp, Bool.and_eq_true] at hri
          subst hpEq; rw [ha] at hri; cases hri.1
        · have hri := List.all_eq_true.mp hsi.1 r (Ix.Kernel.Role.mem_all r)
          have hgrB : (groundRoles r).contains s = true := List.elem_eq_true_of_mem hgr
          simp only [hgrEq, hgrB, ↓reduceIte, hrp, hrecEq, hrecP, hownEq, hown, ha, Bool.not_true, Bool.and_false] at hri
          cases hri
        · have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
            obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
          obtain ⟨lc, hlc⟩ := hlcA
          obtain ⟨lcF, hlcF, _, hget⟩ := hConsts a lc hlc
          have hrecOrig : lc.get? = some c := by
            unfold recordAt at hrecA; rw [hlcF] at hrecA; exact hget.symm.trans hrecA
          have hmem : (a, lc) ∈ ixe.consts.toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
          have hai := List.all_eq_true.mp hsi.2 (a, lc) hmem
          have hlitB : (literalRoles c).contains s = true := List.elem_eq_true_of_mem hlit
          simp only [hlitEq, hrecOrig, hlitB, Bool.not_true] at hai; cases hai
    refine ⟨hbOrig, t, table, s, hs, ?_⟩
    rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
    · exact Or.inl ⟨r, p, hrp, hgr, Or.inl hpEq⟩
    · have hpOrig : ixe.consts.contains p = true := by
        cases hpc : ixe.consts.contains p with
        | true => rfl
        | false =>
          unfold recordAt at hrecP
          cases hlkF : ixeFinal.consts.get? p with
          | none => rw [hlkF] at hrecP; cases hrecP
          | some lcF =>
            rw [hlkF] at hrecP
            have hmem : (p, lcF) ∈ ixeFinal.consts.toList :=
              Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
            have hpi := List.all_eq_true.mp h5a (p, lcF) hmem
            have hget : lcF.get? = some c := hrecP
            simp only [hpc, Bool.false_eq_true, ↓reduceIte, hget, hownEq, hown, ha, Bool.not_true] at hpi
      have hlcP : ∃ lc, ixe.consts.get? p = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hpOrig
        obtain ⟨lc, hlc⟩ := hpOrig; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcP
      obtain ⟨lcF, hlcF, _, hget⟩ := hConsts p lc hlc
      have hrecOrig : recordAt ixe p = some c := by
        unfold recordAt at hrecP ⊢; rw [hlcF] at hrecP; rw [hlc]; exact hget.symm.trans hrecP
      exact Or.inl ⟨r, p, hrp, hgr, Or.inr ⟨c, hrecOrig, hown⟩⟩
    · have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
        obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcA
      obtain ⟨lcF, hlcF, _, hget⟩ := hConsts a lc hlc
      have hrecOrig : recordAt ixe a = some c := by
        unfold recordAt at hrecA ⊢; rw [hlcF] at hrecA; rw [hlc]; exact hget.symm.trans hrecA
      exact Or.inr ⟨c, hrecOrig, hlit⟩
  have hRecs : ∀ a b, ixe.consts.contains a = true →
      (RecursorEdge ixeFinal a b ↔ RecursorEdge ixe a b) := by
    intro a b ha
    have hidxEq : ∀ e, Ix.CompileM.LiveChecks.artifactRecIndex e = artifactRecIndex e := fun _ => rfl
    constructor
    · rintro ⟨_, hne, shapeNew, hblk, r, hrMem, rfl⟩
      have hmem : (a, shapeNew) ∈ (artifactRecIndex ixeFinal).blocks.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hblk
      have hai := List.all_eq_true.mp h6a (a, shapeNew) hmem
      simp only [ha, ↓reduceIte] at hai
      have hri := List.all_eq_true.mp hai r (Array.mem_toList_iff.mpr hrMem)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hri
      obtain ⟨hbc, hsh⟩ := hri.resolve_left hne
      rw [hidxEq] at hsh
      cases hshOld : (artifactRecIndex ixe).blocks[a]? with
      | none => rw [hshOld] at hsh; cases hsh
      | some shapeOld =>
        rw [hshOld] at hsh
        obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.any_eq_true.mp hsh
        exact ⟨hbc, hne, shapeOld, hshOld, r0, Array.mem_toList_iff.mp hr0Mem, beq_iff_eq.mp hr0Eq⟩
    · rintro ⟨_, hne, shapeOld, hblk, r, hrMem, rfl⟩
      have hmem : (a, shapeOld) ∈ (artifactRecIndex ixe).blocks.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hblk
      have hai := List.all_eq_true.mp h6b (a, shapeOld) hmem
      simp only [ha, ↓reduceIte] at hai
      have hri := List.all_eq_true.mp hai r (Array.mem_toList_iff.mpr hrMem)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hri
      obtain ⟨hbc, hsh⟩ := hri.resolve_left hne
      rw [hidxEq] at hsh
      cases hshNew : (artifactRecIndex ixeFinal).blocks[a]? with
      | none => rw [hshNew] at hsh; cases hsh
      | some shapeNew =>
        rw [hshNew] at hsh
        obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.any_eq_true.mp hsh
        exact ⟨hbc, hne, shapeNew, hshNew, r0, Array.mem_toList_iff.mp hr0Mem, beq_iff_eq.mp hr0Eq⟩
  have hBlobsP : ∀ a bs, ixe.blobs.get? a = some bs → ixeFinal.blobs.get? a = some bs := by
    intro a bs hlk
    have hmem : (a, bs) ∈ ixe.blobs.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h7a (a, bs) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.blobs.get? a with
    | none => rw [hlk'] at hi; cases hi
    | some bs' =>
      rw [hlk'] at hi
      exact congrArg some (ByteArray.ext (beq_iff_eq.mp hi))
  have hBlobsC : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.blobs.contains b = true → ixe.blobs.contains b = true := by
    intro a c hrec b href hbF
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h7b (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      have hbi := List.all_eq_true.mp hi b (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp href))
      simpa [hbF] using hbi
  have hHints : ∀ a i, ixe.consts.contains a = true →
      hintsOf ixeFinal (.member a i) = hintsOf ixe (.member a i) := by
    intro a i ha
    unfold hintsOf
    change (hintOf <$> ixeFinal.anonHints.get?
        (((Ix.CompileM.LiveChecks.projAtOf ixeFinal).get? (.member a i)).getD a)) =
      (hintOf <$> ixe.anonHints.get?
        (((Ix.CompileM.LiveChecks.projAtOf ixe).get? (.member a i)).getD a))
    cases hpo : (Ix.CompileM.LiveChecks.projAtOf ixe).get? (.member a i) with
    | some aOld =>
      have hmem : (Ix.Kernel.ConstRef.member a i, aOld) ∈ (Ix.CompileM.LiveChecks.projAtOf ixe).toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h8b (.member a i, aOld) hmem
      simp only [Ix.Kernel.ConstRef.block, ha, ↓reduceIte, Bool.and_eq_true] at hi
      rw [beq_iff_eq.mp hi.1]; simp only [Option.getD_some, opt_hint_eq_of_beq hi.2]
    | none =>
      have hpn : (Ix.CompileM.LiveChecks.projAtOf ixeFinal).get? (.member a i) = none := by
        cases hpn' : (Ix.CompileM.LiveChecks.projAtOf ixeFinal).get? (.member a i) with
        | none => rfl
        | some aNew =>
          have hmem : (Ix.Kernel.ConstRef.member a i, aNew) ∈ (Ix.CompileM.LiveChecks.projAtOf ixeFinal).toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
          have hi := List.all_eq_true.mp h8c (.member a i, aNew) hmem
          simp only [Ix.Kernel.ConstRef.block, ha, ↓reduceIte,
            Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hpo] at hi
          cases hi
      rw [hpn]; simp only [Option.getD_none]
      have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
        obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcA
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      rw [opt_hint_eq_of_beq (List.all_eq_true.mp h8a (a, lc) hmem)]
  have hNamed : ∀ n d, ixe.named.get? n = some d →
      ∃ d', ixeFinal.named.get? n = some d' ∧ d'.addr = d.addr := by
    intro n d hlk
    obtain ⟨n', hn'eq, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h9a (n', d) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.named.get? n' with
    | none => rw [hlk'] at hi; cases hi
    | some d' =>
      rw [hlk'] at hi
      have hcongr : ixeFinal.named.get? n = ixeFinal.named.get? n' := by
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.getElem?_congr hn'eq
      exact ⟨d', hcongr.trans hlk', beq_iff_eq.mp hi⟩
  have hSA : ∀ (x : Ix.Kernel.Name) (a : Address), (Ix.LeanIngress.sourceAddrs ixe)[x]? = some a →
      (Ix.LeanIngress.sourceAddrs ixeFinal)[x]? = some a := by
    intro x a hlk
    have hmem : (x, a) ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlk
    have hi := List.all_eq_true.mp h9b (x, a) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.1
  have hFA : ∀ (x : Ix.Kernel.Name), ((Ix.LeanIngress.sourceAddrs ixe)[x]?).isSome = true →
      Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) =
        Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x) := by
    intro x hsome
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : (x, a) ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha
    have hi := List.all_eq_true.mp h9b (x, a) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.2
  have hRB : PublishedRolesBound t ixeFinal := (publishedRolesBound_iff t ixeFinal).mp h9c
  have hBun : ∀ b, Ix.RoleEvidence.quotientBundle () = .ok b →
      Ix.LeanIngress.bundleDisjointB ixeFinal b = true := by
    intro b hb
    rw [hb] at h
    obtain ⟨h10a, _⟩ := liveCheckStep_bind_ok h
    exact h10a
  exact ⟨hConsts, hSeeds, hOwner, hRefs, hGround, hRecs, hBlobsP, hBlobsC, hHints, hNamed,
    Or.inr ⟨hSA, hFA, hRB, hBun⟩⟩

/-- **Closed live written-artifact soundness (`compileWritten_sound_live`)**:
derives EVERY `CompileCorrect.finalizedCheckedFull` premise (`defaultTable`,
`roleEvidenceCheck`, `artifactCheck`, `checkSourceCollapsedBundledAt`,
`NoFailure`, `FinalizedExtends`, optional `aliasFiberAuditCheck`, `finalizedExtends`,
post-`strip` `finalizedExtendsAnon`, `WrittenBytesSpecAt`, and structural
`EnvWireEq` across `deEnvWithCircuitMeta`) directly from
`hdone : Ix.CompileM.compileAndFinalize ... false ... true ... .inline ... = .ok (out, .done artifact bytes)`,
sharing a single `(t, envQ, preStrip, cm?, decoded)` existential across all
post-compile, post-`strip`, serialization, and round-trip conclusions. -/
theorem compileWritten_sound_live (V : Type w) [SetTheory V]
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {prefetch : Bool}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource
                strip true prefetch .inline onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw') :
    let canon := Ix.CompileM.canonInput out.prepared.toArray workers
    let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
    let sub := closure canon roots
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    out.failures.isEmpty = true ∧
    ∃ t envQ preStrip cm? decoded,
      Ix.Kernel.Reader.defaultTable = .ok t ∧
      RoleClosure.roleEvidenceCheck = true ∧
      artifactCheck t out.env = .ok () ∧
      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ ∧
      (∀ allowed, allowedAliases = some allowed →
        aliasFiberAuditCheck preStrip sub allowed = .ok () ∧
        AliasFiberAuditContract preStrip sub allowed) ∧
      FinalizedExtends t out.env preStrip ∧
      Ix.CompileM.finalizedExtends out.env preStrip = true ∧
      artifact = strip preStrip ∧
      Ix.CompileM.finalizedExtendsAnon preStrip artifact = true ∧
      Published preStrip sub ∧
      IxonCommutesCovering.{w} preStrip sub t envQ ∧
      PreservesPublishedClosure.{w} out.env preStrip sub t envQ ∧
      PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
      (∀ members : List (Ix.Name × Ix.ConstantInfo),
        ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
          ∃ limits' order envA cx,
            IxonAcceptsRef binding limits' preStrip (Seed preStrip sub) order envA ∧
            admissionContext binding limits' preStrip order = some cx ∧
            MutualBlockAligned preStrip sub t cx envQ envA members) ∧
      WrittenBytesSpecAt preStrip cm? out modeCheck strip circuitMeta artifact bytes ∧
      Ixon.deEnvWithCircuitMeta bytes = .ok (decoded, cm?) ∧
      Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true ∧
      EnvWireEq artifact decoded := by
  obtain ⟨hprep, hap, ⟨env, hconsts, hrep, -⟩, -, preStrip, cm?, hCm, hVal, hStrip, hStripExt, hAnon, hSer, hRt, hlive⟩ :=
    compileAndFinalize_done hdone
  have hemp : out.failures.isEmpty = true := hap.resolve_left Bool.false_ne_true
  obtain ⟨hfe, t, envQ, ht, hrev, hart, hq, hal, hfin⟩ := hlive rfl rfl rfl
  let canon := Ix.CompileM.canonInput out.prepared.toArray workers
  let roots := Ix.CompileM.LiveChecks.logicalRoots out.prepared
  let sub := closure canon roots
  have hrev' : RoleClosure.roleEvidenceCheck = true := by
    rw [liveChecks_roleEvidenceCheck_eq] at hrev; exact hrev
  have hart' : artifactCheck t out.env = .ok () := by
    rw [liveChecks_artifactCheck_eq t out.env] at hart; exact hart
  have hal' : ∀ allowed, allowedAliases = some allowed →
      aliasFiberAuditCheck preStrip sub allowed = .ok () ∧
      AliasFiberAuditContract preStrip sub allowed := by
    intro allowed hall
    have h1 : Ix.CompileM.LiveChecks.closure canon roots = sub := liveChecks_closure_eq canon roots
    have h2 : Ix.CompileM.LiveChecks.aliasFiberAuditCheck preStrip sub allowed =
        aliasFiberAuditCheck preStrip sub allowed :=
      liveChecks_aliasFiberAuditCheck_eq preStrip sub allowed
    have hok := hal allowed hall
    rw [h1, h2] at hok
    exact ⟨hok, aliasFiberAuditCheck_sound hok⟩
  have hq' : Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t sub (blocksOf sub) = .ok envQ := by
    have h1 : Ix.CompileM.LiveChecks.closure canon roots = sub := liveChecks_closure_eq canon roots
    rw [h1] at hq; exact hq
  have hfinExt : FinalizedExtends t out.env preStrip :=
    liveChecks_finalizeExtendsCheck_sound ht hfin
  have hcompiled : compileChecked t env = .ok (out.env, out.failures) := by
    show Except.bind (compileReport env) (fun o => Except.bind (artifactCheck t o.1) fun _ => Except.ok o) = _
    rw [hrep]; dsimp only [Except.bind]; rw [hart']
  have hnone : NoFailure out.failures sub := noFailure_of_isEmpty hemp
  have hsrc : SourceAcceptsQ blocksOf env roots sub out.env t envQ :=
    sourceAcceptsQ_of_check V (isClosure_congr_consts hconsts.symm (closureCorrect canon roots)) hq'
  have hevChecks : RoleClosure.RoleEvidenceChecks :=
    RoleClosure.roleEvidenceChecks_of_check V hrev'
  obtain ⟨hbound, hagree, hevAgrees⟩ := artifactCheck_sound hart'
  obtain ⟨hpub0, hcov0, _, _⟩ :=
    ReaderStreamsTrace.compileCorrect.artifactChecked.{w} ht hsrc hcompiled hnone hevChecks
  obtain ⟨hpubFinal, hcovFinal⟩ := hcov0.finalized ht hpub0 (sourceAcceptsQ_consts_good hsrc) hfinExt
  have hmutFinal := fun members => hcovFinal.mutualBlockAligned members
  have hfeAnonPre : Ix.CompileM.finalizedExtendsAnon out.env preStrip = true := by
    unfold Ix.CompileM.finalizedExtends at hfe
    exact ((Bool.and_eq_true _ _).mp hfe).1
  have hpresPre := compileCorrect_transfer_anon.{w} ht hsrc hrep hnone hbound hagree hevAgrees
    hevChecks hfeAnonPre
  have hpresArt := compileCorrect_transfer_anon.{w} ht hsrc hrep hnone hbound hagree hevAgrees
    hevChecks (finalizedExtendsAnon_trans hfeAnonPre hStripExt)
  have hspecAt := writtenBytesSpecAt_of_done hCm hVal hStrip hStripExt hAnon hSer
  obtain ⟨decoded, cm?', hde, hwire, hcmEq⟩ := checkDecodedRoundTrip_ok hRt
  subst hcmEq
  exact ⟨hprep, hemp,
    t, envQ, preStrip, cm?', decoded,
    ht, hrev', hart', hq', hal', hfinExt, hfe, hStrip, hStripExt,
    hpubFinal, hcovFinal, hpresPre, hpresArt, hmutFinal,
    hspecAt, hde, hwire, envWireEqB_sound hwire⟩

/-- info: 'Ix.Cert.envWireEqB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.envWireEqB_sound

/-- info: 'Ix.Cert.compileWritten_sound_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.compileWritten_sound_live

end Ix.Cert
