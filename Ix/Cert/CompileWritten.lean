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
   `compileWritten_sound_anon`, `compileWritten_sound`,
   `compileWritten_sound_checked`).** Unfolds `compileAndFinalize` directly on
   the `.done artifact bytes` outcome, extracting the `compileReport` witness
   from `Ix.Compile.ReadyCompile.reportIO`, `validateFinalized`,
   `checkCircuitMetaAnon`, and `Ixon.serEnvWithCircuitMeta artifact cm? = .ok
   bytes` (with the canonical §7 suffix decomposition when `cm? = some cm`).

## Remaining gaps

- **Checks not yet executed inside `compileAndFinalize`.** `compileAndFinalize`
  does not currently run `artifactCheck`, `checkSourceCollapsedBundledAt`,
  `RoleClosure.roleEvidenceCheck`, or `finalizedExtends` itself (and
  `binderData := .post` re-addresses records via `Ix.Compile.BinderData.apply`).
  Those checks remain explicit hypotheses of `compileWritten_sound` and
  `compileWritten_sound_checked`.
- **Closure and reading anchoring after extension.** `IxonAcceptsRef`,
  `admissionContext`, and `readingAt` remain anchored at `ixe`'s `ClosureOrder`,
  `blobsOf`, `hintsOf`, `sourceAddrs`, and `defaultBinding`: `finalize` may add
  new support, certificate, and evidence records (which can extend
  `CompiledReach`, change `HashMap.toList` permutation order of `blobsOf`, add
  `.dPrj` records inspected by `hintsOf`, or add names sharing an address with a
  compiled constant in `sourceAddrs`/`fiberAliasAt`), `--anon` stripping empties
  `named`, and a selected closure's `artifact.roleBinding` may bind a strict
  subset of `defaultTable`. What is transferred unconditionally is exact
  equality `recordsOf artifact order = recordsOf ixe order`, preservation of
  every constant's address, `rawBytes`, `recordAt`, and `Address.blake3Pure`
  authenticity, preservation of every blob and hint of `ixe`, and (when
  unstripped) `Published artifact sub` and every published `(name, addr)` entry.
- **Full §1–§6 `serEnv` / `deEnv` round-trip.** `Ix.Cert` does not yet prove
  `Ixon.deEnvWithCircuitMeta (Ixon.serEnvWithCircuitMeta artifact cm?) = .ok
  (artifact, cm?)` (sections §1–§6 use `Address.blake3` FFI and `partial`
  helpers `topologicalSortNames` and `Ix.Merkle.buildTree`). Only the §7 suffix
  framing (`serEnvWithCircuitMeta_some_iff`) and the exact-EOF §7 section
  round-trip (`validateCircuitMeta_ok`) are proved here.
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

/-! ## §7 circuit-metadata validation soundness -/

/-- Validated §7 circuit metadata against `artifact`: every referenced address
is 32 bytes and present in `artifact.consts`, and `Ixon.CircuitMeta.serSection`
round-trips canonically through `Ixon.CircuitMeta.getSection` with exact EOF. -/
structure CircuitMetaValid (artifact : Ixon.Env) (cm : Ixon.CircuitMeta) : Prop where
  byAddress : ∀ p ∈ cm.byAddress, p.1.hash.size = 32 ∧ artifact.consts.contains p.1 = true
  guesses : ∀ g ∈ cm.guesses,
    g.subject.hash.size = 32 ∧ artifact.consts.contains g.subject = true ∧
    g.checker.hash.size = 32 ∧ artifact.consts.contains g.checker = true ∧
    g.theoremAddr.hash.size = 32 ∧ artifact.consts.contains g.theoremAddr = true ∧
    ∀ ca, g.compAddr = some ca → ca.hash.size = 32 ∧ artifact.consts.contains ca = true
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
    addr.hash.size = 32 ∧ artifact.consts.contains addr = true := by
  unfold Ix.CompileM.checkCircuitMetaAddr at h
  by_cases hsz : addr.hash.size = 32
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
  have hByAddr' : ∀ p ∈ cm'.byAddress, p.1.hash.size = 32 ∧ artifact.consts.contains p.1 = true := by
    have hall := array_forIn_except_unit_ok
      (f := fun p : Address × Ixon.CircuitFnSchedule =>
        Ix.CompileM.checkCircuitMetaAddr artifact "byAddress" p.1)
      hByAddr
    intro p hp
    exact checkCircuitMetaAddr_ok (hall p hp)
  have hGuesses' : ∀ g ∈ cm'.guesses,
      g.subject.hash.size = 32 ∧ artifact.consts.contains g.subject = true ∧
      g.checker.hash.size = 32 ∧ artifact.consts.contains g.checker = true ∧
      g.theoremAddr.hash.size = 32 ∧ artifact.consts.contains g.theoremAddr = true ∧
      ∀ ca, g.compAddr = some ca → ca.hash.size = 32 ∧ artifact.consts.contains ca = true := by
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
    {rw rw' : Void IO.RealWorld} {b : β}
    (h : (x >>= f) rw = EST.Out.ok b rw') :
    ∃ a rw₁, x rw = EST.Out.ok a rw₁ ∧ f a rw₁ = EST.Out.ok b rw' := by
  change EST.bind x f rw = EST.Out.ok b rw' at h
  unfold EST.bind at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

private theorem io_pure_ok {α : Type} {a b : α} {rw rw' : Void IO.RealWorld}
    (h : (pure a : IO α) rw = EST.Out.ok b rw') : a = b := by
  cases h; rfl

private theorem io_ofExcept_ok {α : Type} {x : Except String α}
    {rw rw' : Void IO.RealWorld} {a : α}
    (h : (IO.ofExcept x : IO α) rw = EST.Out.ok a rw') :
    x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem io_throw_ne_ok {α : Type} {e : IO.Error} {a : α}
    {rw rw' : Void IO.RealWorld}
    (h : (throw e : IO α) rw = EST.Out.ok a rw') : False := by
  cases h

private theorem io_tryCatch_ok {α : Type} {body : IO α} {handler : IO.Error → IO α}
    {rw rw' : Void IO.RealWorld} {a : α}
    (h : (tryCatch body handler) rw = EST.Out.ok a rw') :
    body rw = EST.Out.ok a rw' ∨
      ∃ e rw₁, body rw = EST.Out.error e rw₁ ∧ handler e rw₁ = EST.Out.ok a rw' := by
  change EST.tryCatch body handler rw = EST.Out.ok a rw' at h
  unfold EST.tryCatch at h
  split at h
  · exact .inl (by rwa [← h])
  · exact .inr ⟨_, _, ‹_›, h⟩

private theorem io_bind_throw_ne_ok {α β : Type} {e : IO.Error} {f : α → IO β}
    {rw rw' : Void IO.RealWorld} {b : β}
    (h : ((throw e : IO α) >>= f) rw = EST.Out.ok b rw') : False := by
  obtain ⟨_, _, ht, _⟩ := io_bind_ok h
  exact io_throw_ne_ok ht

private theorem io_tryFinally'_ok {α β : Type} {body : IO α} {fin : Option α → IO β}
    {rw rw' : Void IO.RealWorld} {p : α × β}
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
    {rw rw' : Void IO.RealWorld} {a : α}
    (h : (tryFinally body fin : IO α) rw = EST.Out.ok a rw') :
    ∃ rw₁, body rw = EST.Out.ok a rw₁ := by
  obtain ⟨p, _, htf, hret⟩ := io_bind_ok
    (show ((tryFinally' body fun _ => fin) >>= fun p => pure p.1) rw = EST.Out.ok a rw' from h)
  have hp := io_pure_ok hret
  subst hp
  exact io_tryFinally'_ok htf

private theorem io_ite_ok {α : Type} {c : Bool} {t e : IO α} {rw rw' : Void IO.RealWorld} {a : α}
    (h : (if c = true then t else e) rw = EST.Out.ok a rw') :
    (c = true ∧ t rw = EST.Out.ok a rw') ∨ (c = false ∧ e rw = EST.Out.ok a rw') := by
  cases c with
  | true => exact .inl ⟨rfl, h⟩
  | false => exact .inr ⟨rfl, h⟩

private theorem io_prefetch_ok {α β : Type} {c : Bool} {x : IO α} {k : Option α → IO β}
    {rw rw' : Void IO.RealWorld} {b : β}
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
    {rw rw' : Void IO.RealWorld} {a : α}
    (h : (if c = true then k () else ((throw err : IO Unit) >>= k)) rw = EST.Out.ok a rw') :
    k () rw = EST.Out.ok a rw' := by
  rcases io_ite_ok h with ⟨_, hk⟩ | ⟨_, hth⟩
  · exact hk
  · exact (io_bind_throw_ne_ok hth).elim

private theorem io_bind_pure_ok {α β : Type} {x : α} {k : α → IO β}
    {rw rw' : Void IO.RealWorld} {b : β}
    (h : ((pure x : IO α) >>= k) rw = EST.Out.ok b rw') :
    k x rw = EST.Out.ok b rw' := by
  obtain ⟨v, _, hp, hk⟩ := io_bind_ok h
  cases hp
  exact hk

private theorem io_ite_bind_ok {α β : Type} {c : Bool} {x y : IO α} {k : α → IO β}
    {rw rw' : Void IO.RealWorld} {b : β}
    (h : (if c = true then (x >>= k) else (y >>= k)) rw = EST.Out.ok b rw') :
    ∃ a rw₁, k a rw₁ = EST.Out.ok b rw' := by
  rcases io_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨a, rw₁, _, hk⟩ := io_bind_ok h; exact ⟨a, rw₁, hk⟩
  · obtain ⟨a, rw₁, _, hk⟩ := io_bind_ok h; exact ⟨a, rw₁, hk⟩

private theorem io_unless_ok {α : Type} {c : Bool} {x : IO Unit} {k : Unit → IO α}
    {rw rw' : Void IO.RealWorld} {a : α}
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
    {canonWorkers installWorkers : Nat}
    {rw rw' : Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    (h : Ix.CompileM.compileCertifiedPrepared prepared annotated workers log defaultRoles
            binderData keepAnnotator modeCheck deferModeCheck installExtra
            canonWorkers installWorkers rw =
          EST.Out.ok (.ok out) rw') :
    out.prepared = prepared ∧
    out.annotated = annotated ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput prepared.toArray canonWorkers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (annotated = true → out.failures.isEmpty = true) := by
  unfold Ix.CompileM.compileCertifiedPrepared at h
  obtain ⟨_, _, _, h⟩ := io_bind_ok h
  obtain ⟨env₀, _, hEnv₀, h⟩ := io_bind_ok h
  have hEnv₀Eq : env₀ = Ix.CompileM.canonInput prepared.toArray canonWorkers := by cases hEnv₀; rfl
  subst hEnv₀Eq
  clear hEnv₀
  generalize Ix.CompileM.canonInput prepared.toArray canonWorkers = canon at h ⊢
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
        {s1 : Void IO.RealWorld},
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
    let afterInstall (drop : Ix.Environment → IO Unit)
        (env1 : Ix.Environment)
        (report : { r : Ix.Compile.ReadyCompile.ReportResult // r = compileReport env1 }) :
        IO (Except String Ix.CompileM.CertifiedOut) := do
      let (ixe, failures) ← match report.val with
        | .ok o => pure o
        | .error e => return .error e
      if let some n := Ix.CompileM.failureOutside env1 failures then
        return .error s!"source accounting: failure name '{n.pretty}' is outside the original input"
      let annotator? := if keepAnnotator then env1.binderAnnotator? else none
      drop env1
      let existing ← match Ix.RoleBinding.sourceAddresses ixe with
        | .ok m => pure m
        | .error e => return .error e
      if defaultRoles && binderData && Ix.CompileM.defaultRoleTableCurrent then
        if let some (n, r, addr) := Ix.CompileM.unboundPublishedRole ixe (some existing) then
          return .error s!"role check failed: the published role {n.pretty} ({repr r}) is at {addr}, \
            not its bound address in the default role table"
      annTail ixe failures annotator? existing
    have hAfterInstall : ∀ (drop : Ix.Environment → IO Unit)
        {env1 : Ix.Environment}
        {report : { r : Ix.Compile.ReadyCompile.ReportResult // r = compileReport env1 }}
        {s1 : Void IO.RealWorld},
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
    let runAndFinish (drop : Ix.Environment → IO Unit)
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
    have hAfterPrep : ∀ (drop : Ix.Environment → IO Unit)
        (env1 : Ix.Environment)
        (inst1 : Option (Task (Except String Ix.Compile.KernelAnnotate.Installed)))
        (s1 : Void IO.RealWorld),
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

/-- **Outcome inversion for `Ix.CompileM.compileAndFinalize`**: whenever
`compileAndFinalize` returns `.ok (out, .done artifact bytes)`, it prepared the
input, complied with `allowPartial` (or zero failures), produced `out.env` and
`out.failures` via `compileReport` on an environment with the canonicalized
input constants, validated optional §7 metadata via `validateFinalized` before
`strip`, enforced `checkCircuitMetaAnon` after `strip`, and serialized `bytes`
via `Ixon.serEnvWithCircuitMeta artifact cm?`. -/
theorem compileAndFinalize_done
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {canonWorkers installWorkers : Nat} {outPath? : Option System.FilePath}
    {rw rw' : Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    (h : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
            strip defaultRoles prefetch binderData onBinders modeCheck limits
            circuitMeta canonWorkers installWorkers outPath? rw =
          EST.Out.ok (.ok (out, .done artifact bytes)) rw') :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput out.prepared.toArray canonWorkers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (out.annotated = true → out.failures.isEmpty = true) ∧
    ∃ preStrip cm?,
      circuitMeta out preStrip = .ok cm? ∧
      Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
      artifact = strip preStrip ∧
      Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
      Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes := by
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
        obtain ⟨art0, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        let postFn (preStrip : Ixon.Env) :
            IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
              (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))) := do
          let cm? ← IO.ofExcept (circuitMeta out₀ preStrip)
          IO.ofExcept (Ix.CompileM.validateFinalized out₀.annotated modeCheck preStrip cm?)
          let t1 ← liftM IO.monoMsNow
          have a := strip preStrip
          IO.ofExcept (Ix.CompileM.checkCircuitMetaAnon a cm?)
          match outPath? with
          | none =>
            let bs ← IO.ofExcept (Ixon.serEnvWithCircuitMeta a cm?)
            let t2 ← liftM IO.monoMsNow
            log (toString "serialize (" ++ toString bs.size ++ toString " bytes): " ++
              toString (t2 - t1) ++ toString "ms")
            EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.done a bs))
          | some outPath =>
            let wr ← liftM (Ix.RoleBinding.Compile.writeEnvAtomic outPath a cm? workers)
            let n ← IO.ofExcept wr
            let t2 ← liftM IO.monoMsNow
            log (toString "serialize (" ++ toString n ++ toString " bytes): " ++
              toString (t2 - t1) ++ toString "ms")
            EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.written a n))
        have hPost : ∃ preStrip s1 s2, postFn preStrip s1 = EST.Out.ok er s2 := by
          cases binderData with
          | off =>
            have hbody := io_bind_pure_ok hbody
            exact ⟨art0, _, _, hbody⟩
          | post =>
            obtain ⟨⟨art1, _⟩, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_undecided_ok hbody
            have hbody := io_bind_pure_ok hbody
            exact ⟨art1, _, _, hbody⟩
          | inline =>
            have hInlineDone : ∀ (und : Array String) {s1 s2 : Void IO.RealWorld}
                (hcont : (do
                  log (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder")
                  forIn (und.extract 0 20) PUnit.unit fun names _ => do
                    log (toString "binder data: undecided binder in safe " ++ toString names)
                    pure (ForInStep.yield PUnit.unit)
                  let __jp : Unit → _ := fun _ => (pure art0 : IO Ixon.Env) >>= postFn
                  if und.isEmpty = true then __jp ()
                  else (throw (IO.userError (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder")) : IO Unit) >>= __jp) s1 =
                  EST.Out.ok er s2),
                ∃ preStrip s1' s2', postFn preStrip s1' = EST.Out.ok er s2' := by
              intro _ _ _ hcont
              obtain ⟨_, _, _, hcont⟩ := io_bind_ok hcont
              obtain ⟨_, _, _, hcont⟩ := io_bind_ok hcont
              have hcont := io_undecided_ok hcont
              have hcont := io_bind_pure_ok hcont
              exact ⟨art0, _, _, hcont⟩
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · cases hrb : art0.roleBinding with
              | none => simp only [hrb] at hbody; exact hInlineDone _ hbody
              | some b =>
                simp only [hrb] at hbody
                cases ht : Ix.Kernel.RoleTable.ofBytes b.bytes with
                | none => simp only [ht] at hbody; exact hInlineDone _ hbody
                | some t =>
                  simp only [ht] at hbody
                  rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
                  · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                    have hbody := io_undecided_ok hbody
                    exact hInlineDone _ hbody
                  · exact hInlineDone _ hbody
            · exact hInlineDone _ hbody
        obtain ⟨preStrip, _, _, hp⟩ := hPost
        dsimp only [postFn] at hp
        obtain ⟨cm?, _, hCm, hp⟩ := io_bind_ok hp
        obtain ⟨uVal, _, hVal, hp⟩ := io_bind_ok hp; cases uVal
        obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
        obtain ⟨uAnon, _, hAnon, hp⟩ := io_bind_ok hp; cases uAnon
        cases outPath? with
        | some outPath =>
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          have herVal := io_pure_ok hp
          rcases herEq with h1 | h1 <;> (rw [h1] at herVal; cases herVal)
        | none =>
          obtain ⟨bs, _, hSer, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          have herVal := io_pure_ok hp
          rcases herEq with h1 | h1
          · rw [h1] at herVal; cases herVal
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
              have hap : allowPartial = true ∨ out.failures.isEmpty = true := by
                cases allowPartial with
                | true => exact .inl rfl
                | false =>
                  cases hfe : out.failures.isEmpty with
                  | true => exact .inr rfl
                  | false => rw [hfe] at href; cases href
              exact ⟨rfl, hap, henv, hann, preStrip, cm?,
                io_ofExcept_ok hCm, io_ofExcept_ok hVal, rfl, io_ofExcept_ok hAnon, io_ofExcept_ok hSer⟩
          · rw [h1] at herVal; cases herVal
      · cases hcatch
        rcases herEq with h1 | h1 <;> cases h1

/-- **Outcome inversion for streamed `Ix.CompileM.compileAndFinalize`**: whenever
`compileAndFinalize` returns `.ok (out, .written artifact writtenBytes)` (streaming
directly to `outPath`), it prepared the input, complied with `allowPartial` (or
zero failures), produced `out.env` and `out.failures` via `compileReport` on an
environment with the canonicalized input constants, validated optional §7 metadata
via `validateFinalized` before `strip`, and enforced `checkCircuitMetaAnon` after
`strip`. -/
theorem compileAndFinalize_written
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {allowPartial : Bool} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {defaultRoles prefetch : Bool} {binderData : Ix.CompileM.BinderDataMode}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {canonWorkers installWorkers : Nat} {outPath? : Option System.FilePath}
    {rw rw' : Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {writtenBytes : Nat}
    (h : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
            strip defaultRoles prefetch binderData onBinders modeCheck limits
            circuitMeta canonWorkers installWorkers outPath? rw =
          EST.Out.ok (.ok (out, .written artifact writtenBytes)) rw') :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    (∃ env : Ix.Environment,
      env.consts = (Ix.CompileM.canonInput out.prepared.toArray canonWorkers).consts ∧
      compileReport env = .ok (out.env, out.failures) ∧
      Ix.CompileM.failureOutside env out.failures = none) ∧
    (out.annotated = true → out.failures.isEmpty = true) ∧
    ∃ preStrip cm?,
      circuitMeta out preStrip = .ok cm? ∧
      Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
      artifact = strip preStrip ∧
      Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () := by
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
      have herEq : er = .error (.ok (out, .written artifact writtenBytes)) ∨
          er = .ok (.ok (out, .written artifact writtenBytes)) := by
        cases er <;> (cases her; simp)
      rcases io_tryCatch_ok htc with hbody | ⟨_, _, _, hcatch⟩
      · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨art0, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
        let postFn (preStrip : Ixon.Env) :
            IO (Except (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))
              (Except String (Ix.CompileM.CertifiedOut × Ix.CompileM.Finalization))) := do
          let cm? ← IO.ofExcept (circuitMeta out₀ preStrip)
          IO.ofExcept (Ix.CompileM.validateFinalized out₀.annotated modeCheck preStrip cm?)
          let t1 ← liftM IO.monoMsNow
          have a := strip preStrip
          IO.ofExcept (Ix.CompileM.checkCircuitMetaAnon a cm?)
          match outPath? with
          | none =>
            let bs ← IO.ofExcept (Ixon.serEnvWithCircuitMeta a cm?)
            let t2 ← liftM IO.monoMsNow
            log (toString "serialize (" ++ toString bs.size ++ toString " bytes): " ++
              toString (t2 - t1) ++ toString "ms")
            EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.done a bs))
          | some outPath =>
            let wr ← liftM (Ix.RoleBinding.Compile.writeEnvAtomic outPath a cm? workers)
            let n ← IO.ofExcept wr
            let t2 ← liftM IO.monoMsNow
            log (toString "serialize (" ++ toString n ++ toString " bytes): " ++
              toString (t2 - t1) ++ toString "ms")
            EarlyReturnT.return (Except.ok (out₀, Ix.CompileM.Finalization.written a n))
        have hPost : ∃ preStrip s1 s2, postFn preStrip s1 = EST.Out.ok er s2 := by
          cases binderData with
          | off =>
            have hbody := io_bind_pure_ok hbody
            exact ⟨art0, _, _, hbody⟩
          | post =>
            obtain ⟨⟨art1, _⟩, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
            have hbody := io_undecided_ok hbody
            have hbody := io_bind_pure_ok hbody
            exact ⟨art1, _, _, hbody⟩
          | inline =>
            have hInlineDone : ∀ (und : Array String) {s1 s2 : Void IO.RealWorld}
                (hcont : (do
                  log (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder")
                  forIn (und.extract 0 20) PUnit.unit fun names _ => do
                    log (toString "binder data: undecided binder in safe " ++ toString names)
                    pure (ForInStep.yield PUnit.unit)
                  let __jp : Unit → _ := fun _ => (pure art0 : IO Ixon.Env) >>= postFn
                  if und.isEmpty = true then __jp ()
                  else (throw (IO.userError (toString "binder data: " ++ toString und.size ++
                    toString " safe record(s) with an undecided binder")) : IO Unit) >>= __jp) s1 =
                  EST.Out.ok er s2),
                ∃ preStrip s1' s2', postFn preStrip s1' = EST.Out.ok er s2' := by
              intro _ _ _ hcont
              obtain ⟨_, _, _, hcont⟩ := io_bind_ok hcont
              obtain ⟨_, _, _, hcont⟩ := io_bind_ok hcont
              have hcont := io_undecided_ok hcont
              have hcont := io_bind_pure_ok hcont
              exact ⟨art0, _, _, hcont⟩
            rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
            · cases hrb : art0.roleBinding with
              | none => simp only [hrb] at hbody; exact hInlineDone _ hbody
              | some b =>
                simp only [hrb] at hbody
                cases ht : Ix.Kernel.RoleTable.ofBytes b.bytes with
                | none => simp only [ht] at hbody; exact hInlineDone _ hbody
                | some t =>
                  simp only [ht] at hbody
                  rcases io_ite_ok hbody with ⟨_, hbody⟩ | ⟨_, hbody⟩
                  · obtain ⟨_, _, _, hbody⟩ := io_bind_ok hbody
                    have hbody := io_undecided_ok hbody
                    exact hInlineDone _ hbody
                  · exact hInlineDone _ hbody
            · exact hInlineDone _ hbody
        obtain ⟨preStrip, _, _, hp⟩ := hPost
        dsimp only [postFn] at hp
        obtain ⟨cm?, _, hCm, hp⟩ := io_bind_ok hp
        obtain ⟨uVal, _, hVal, hp⟩ := io_bind_ok hp; cases uVal
        obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
        obtain ⟨uAnon, _, hAnon, hp⟩ := io_bind_ok hp; cases uAnon
        cases outPath? with
        | none =>
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          have herVal := io_pure_ok hp
          rcases herEq with h1 | h1 <;> (rw [h1] at herVal; cases herVal)
        | some outPath =>
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          obtain ⟨_, _, _, hp⟩ := io_bind_ok hp
          have herVal := io_pure_ok hp
          rcases herEq with h1 | h1
          · rw [h1] at herVal; cases herVal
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
              have hap : allowPartial = true ∨ out.failures.isEmpty = true := by
                cases allowPartial with
                | true => exact .inl rfl
                | false =>
                  cases hfe : out.failures.isEmpty with
                  | true => exact .inr rfl
                  | false => rw [hfe] at href; cases href
              exact ⟨rfl, hap, henv, hann, preStrip, cm?,
                io_ofExcept_ok hCm, io_ofExcept_ok hVal, rfl, io_ofExcept_ok hAnon⟩
          · rw [h1] at herVal; cases herVal
      · cases hcatch
        rcases herEq with h1 | h1 <;> cases h1

/-! ## Written-artifact serialization specification and `compileWritten_sound` -/

/-- What `compileAndFinalize` establishes about the serialized `bytes` and
optional §7 circuit metadata on a `.done artifact bytes` result. -/
def WrittenBytesSpec (out : Ix.CompileM.CertifiedOut) (modeCheck : Ix.CompileM.ModeChecker)
    (strip : Ixon.Env → Ixon.Env)
    (circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta))
    (artifact : Ixon.Env) (bytes : ByteArray) : Prop :=
  ∃ preStrip cm?,
    circuitMeta out preStrip = .ok cm? ∧
    Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok () ∧
    (out.annotated = true → ∃ msg, modeCheck preStrip = .ok msg) ∧
    artifact = strip preStrip ∧
    Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok () ∧
    Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
    match cm? with
    | none => Ixon.serEnv artifact = .ok bytes
    | some cm =>
      CircuitMetaValid preStrip cm ∧
      (artifact.named.isEmpty = true → ∀ g ∈ cm.guesses, g.name = none) ∧
      ∃ envBytes sec,
        Ixon.serEnv artifact = .ok envBytes ∧
        Ixon.CircuitMeta.serSection cm = .ok sec ∧
        Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
        bytes = envBytes ++ sec

private theorem writtenBytesSpec_of_done
    {out : Ix.CompileM.CertifiedOut} {modeCheck : Ix.CompileM.ModeChecker}
    {strip : Ixon.Env → Ixon.Env}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {preStrip artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta} {bytes : ByteArray}
    (hCm : circuitMeta out preStrip = .ok cm?)
    (hVal : Ix.CompileM.validateFinalized out.annotated modeCheck preStrip cm? = .ok ())
    (hStrip : artifact = strip preStrip)
    (hAnon : Ix.CompileM.checkCircuitMetaAnon artifact cm? = .ok ())
    (hSer : Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes) :
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  obtain ⟨hMode, hMeta⟩ := validateFinalized_ok hVal
  refine ⟨preStrip, cm?, hCm, hVal, hMode, hStrip, hAnon, hSer, ?_⟩
  cases cm? with
  | none => exact hSer
  | some cm =>
    have hcv := hMeta cm rfl
    obtain ⟨envBytes, sec, hEnv, hSec, hBytes⟩ :=
      (serEnvWithCircuitMeta_some_iff artifact cm bytes).mp hSer
    obtain ⟨sec', hSec', hGet', -⟩ := hcv.roundTrip
    rw [hSec] at hSec'
    cases hSec'
    exact ⟨hcv, checkCircuitMetaAnon_ok hAnon, envBytes, sec, hEnv, hSec, hGet', hBytes⟩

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
    {canonWorkers installWorkers : Nat} {outPath? : Option System.FilePath}
    {rw rw' : Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {sub : Ix.Environment} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta canonWorkers installWorkers outPath? rw =
              EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (sourceQ : SourceAcceptsQ blocksOf (Ix.CompileM.canonInput out.prepared.toArray canonWorkers)
      roots sub out.env t envQ)
    (hnone : NoFailure out.failures sub)
    (hart : artifactCheck t out.env = .ok ())
    (evChecks : RoleClosure.RoleEvidenceChecks)
    (hfe : Ix.CompileM.finalizedExtendsAnon out.env artifact = true) :
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    (allowPartial = true ∨ out.failures.isEmpty = true) ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  obtain ⟨hprep, hap, ⟨env, hconsts, hrep, -⟩, -, preStrip, cm?, hCm, hVal, hStrip, hAnon, hSer⟩ :=
    compileAndFinalize_done hdone
  obtain ⟨hbound, hagree, hev⟩ := artifactCheck_sound hart
  have hsrc := sourceAcceptsQ_of_consts_eq hconsts.symm sourceQ
  have hpres := compileCorrect_transfer_anon.{w} table hsrc hrep hnone hbound hagree hev evChecks hfe
  exact ⟨hprep, hap, hpres, writtenBytesSpec_of_done hCm hVal hStrip hAnon hSer⟩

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
    {canonWorkers installWorkers : Nat} {outPath? : Option System.FilePath}
    {rw rw' : Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {sub : Ix.Environment} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers allowPartial log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta canonWorkers installWorkers outPath? rw =
              EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (sourceQ : SourceAcceptsQ blocksOf (Ix.CompileM.canonInput out.prepared.toArray canonWorkers)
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
    {canonWorkers installWorkers : Nat} {outPath? : Option System.FilePath}
    {rw rw' : Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    {roots : List Ix.Name} {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource
                strip defaultRoles prefetch binderData onBinders modeCheck limits
                circuitMeta canonWorkers installWorkers outPath? rw =
              EST.Out.ok (.ok (out, .done artifact bytes)) rw')
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient :
      let canon := Ix.CompileM.canonInput out.prepared.toArray canonWorkers
      Ix.LeanIngress.checkSourceCollapsedBundledAt out.env t (closure canon roots)
        (blocksOf (closure canon roots)) = .ok envQ)
    (hart : artifactCheck t out.env = .ok ())
    (hfe : Ix.CompileM.finalizedExtends out.env artifact = true) :
    let sub := closure (Ix.CompileM.canonInput out.prepared.toArray canonWorkers) roots
    Ix.CompileM.prepareCertified source constants = .ok (out.prepared, out.annotated) ∧
    out.failures.isEmpty = true ∧
    Published artifact sub ∧
    Extends out.env artifact ∧
    PreservesPublishedClosure.{w} out.env artifact sub t envQ ∧
    WrittenBytesSpec out modeCheck strip circuitMeta artifact bytes := by
  have hap := (compileAndFinalize_done hdone).2.1
  have hemp : out.failures.isEmpty = true := hap.resolve_left Bool.false_ne_true
  let canon := Ix.CompileM.canonInput out.prepared.toArray canonWorkers
  have hsrc := sourceAcceptsQ_of_check V (closureCorrect canon roots) quotient
  obtain ⟨hprep, -, hpub, hext, hpres, hspec⟩ := compileWritten_sound.{w} hdone table hsrc
    (noFailure_of_isEmpty hemp) hart (RoleClosure.roleEvidenceChecks_of_check V evidence) hfe
  exact ⟨hprep, hemp, hpub, hext, hpres, hspec⟩

end Ix.Cert
