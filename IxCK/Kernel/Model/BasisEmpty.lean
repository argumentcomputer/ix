module

public import IxCK.Kernel.Model.BasisStep
public import IxCK.Kernel.Model.BasisLfp
public import IxCK.Kernel.Model.Cover
/- `Ix.Kernel.PropWhen` seals its representation on purpose (the
`Std.HashMap` pattern, task #194): the datum's module is `public` but not
`@[expose]`d, so a `cases`-then-`rfl` proof cannot see the reduct.
`import all` restores that view HERE only. -/
import all IxCK.Kernel.PropWhen

public section

/-!
# The `Empty` block, P tier: the type-reading recipe, executed once
(task #161, ENDGAME F)

The ENDGAME E seal itemized the basis tier's remaining bill and its
item 2 — "compute `denoteMeta` at each basis `ConstantInfo`'s type and
exhibit `AnnotTerm.BitAgree` to `BConst.typeAV c us`" — is the only item
with twenty-two instances.  This file executes it at the smallest
block, and the point is not the two constants: it is that **the recipe
is now a proof and not a design**.

## The recipe, in four moves

1. `show` the pinned `ConstantInfo`'s type as a literal `Expr` tree
   (`show … from rfl`) — the `denoteMeta` clauses are `match`es and will
   not reduce until the scrutinee is a constructor application.  v1's
   `extendEmptyRecS` needs the same move for the same reason;
2. walk it with `denoteMeta_forallE`/`denoteMeta_sort`/`denoteMeta_app`/
   `denoteMeta_fvar` and `Expr.instantiate1_eq_self` at every closed
   binder body, with the constant leaves supplied by
   `acval_basis_pinned` (`Interp/BasisConsP.lean`) — the P tier's
   basis leaves are pinned *for free*, so no new field is needed;
3. exhibit `AnnotTerm.BitAgree` from the reading to `BConst.typeAV`;
4. `bitAgree_wellDenotedV` + `WellDenotedV_bconst_type` grades it and
   `interp_eq` + `bval_mem_type` inhabits it.

## THE FINDING: the bits match because `pwBit` and `typeAV` were written
## from the same pin

Move 3 is where the batch could have failed, and it does not, for a
reason worth naming.  `denoteMeta`'s codomain slot at a binder is
`pwBit ψ mb.pw`, and `pwBit ψ pw = if pw.holds ψ then 0 else 1`.  At
`Empty.rec`'s stored binders the pins are `.never` (the motive's
domain) and `.ifAllZero [u]` (the two outer binders), so the reading's
numerals are `1` and `0 ↔ ψ u = 0`.  `BConst.typeAV .emptyRec [1, v]`
carries `v + 1` and `v` in those same three slots.  Zero-ness agrees on
the nose — `1 = 0 ↔ v + 1 = 0` (both false) and `pwBit ψ (.ifAllZero
[u]) = 0 ↔ ψ u = 0` — which is the ENDGAME E doctrine *seen from the
other side*: E showed the hand-built towers' bits are read off the type
pins; here the **type readings'** bits are read off the same pins, and
`BitAgree` is precisely the statement that the two readings never
disagree where anything looks.

Nothing in this file chooses a numeral.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal
  emptyA emptyRecA emptyName uN)

universe w

variable {V : Type w} [SetTheory V]
variable {μ : CheckMode} {env : Env md}

/-! ## `Empty` -/

/-- The `Empty` former's type reading: `Sort 1`, which is
`BConst.typeAV .empty [1]` on the nose (no `BitAgree` needed — the
former has no binder, so there is no numeral to disagree about). -/
theorem denoteMeta_emptyA_type
    {acval : Key md → (LevelParam → Nat) → AnnotTerm} (ψ : LevelParam → Nat) :
    denoteMeta acval ⟨emptyA :: env.consts⟩ ψ 0 (emptyA (md := md)).toConstantVal.type
      = some (BConst.typeAV .empty [1]) := by
  rw [show (emptyA (md := md)).toConstantVal.type = Expr.sort (.succ .zero) from rfl,
    denoteMeta_sort]
  rfl

/-- **`Empty`, installed at the P tier.** -/
theorem extendEmpty (mp : EnvModelM V μ env)
    (hfresh : env.find? emptyName = none)
    (hwf : EnvWF ⟨emptyA :: env.consts⟩) :
    ConsLeaf mp emptyA := by
  refine consLeaf_of (declStep_preserves_of_basis_cons mp
    (A := fun _ => AnnotTerm.const .empty [1]) hfresh
    (fun _ _ _ h => nomatch h)
    (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide))
    (fun _ _ _ _ h => nomatch h)
    (Or.inl (by (cases md <;> decide)))
    (ConsHead.ofBasis hwf (fun _ => trivial) rfl
      (fun ψ t hp => by
        rw [show Ix.Kernel.Verify.pinnedStructT emptyA.name ψ
          = some (Term.const .empty [1]) from rfl] at hp
        rw [← Option.some.inj hp]
        rfl)
      (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun ψ => ⟨_, denoteMeta_emptyA_type ψ⟩) ?_ ?_)
  · intro ψ ta h ρ
    rw [denoteMeta_emptyA_type ψ] at h
    obtain rfl := (Option.some.inj h).symm
    exact WellDenotedV_bconst_type V .empty [1] ρ
  · intro ψ ta h ρ
    rw [denoteMeta_emptyA_type ψ] at h
    obtain rfl := (Option.some.inj h).symm
    exact bval_mem_type V .empty [1] ρ

/-! ## `Empty.rec` — the recipe's real instance

Two binders, three stored `PropWhen` pins, and the reading's numerals
are all three of them. -/

/-- `pwBit` at a `.never` pin: the graph regime, unconditionally. -/
theorem pwBit_never (ψ : LevelParam → Nat) :
    pwBit ψ Ix.Kernel.PropWhen.never = 1 := by rfl

/-- `pwBit` at a one-parameter `.ifAllZero` pin: zero exactly when the
parameter is.  One of the *three* shapes every basis binder reduces to
— see `pwBit_ifAllZero_nil`/`pwBit_ifAllZero_pair` for the other two. -/
theorem pwBit_ifAllZero_single (ψ : LevelParam → Nat) (n : LevelParam) :
    pwBit ψ (Ix.Kernel.PropWhen.ifAllZero [n]) = 0 ↔ ψ n = 0 := by
  rw [pwBit_eq_zero_iff]
  simp

/-! ### STOP-AND-NAME: two `pwBit` shapes, not one (ENDGAME G)

The ENDGAME F resume-here's item 1 grants a freedom — "the two `pwBit`
lemmas cover every binder" — and the discipline ledger's rule is that a
recorded freedom is a claim.  Re-checked by `#eval` over
`BasisKind.declsA`'s stored `PropWhen`s, and **it is false**: the
twenty remaining readings carry *three* pin shapes, not two.

| shape | where | `pwBit` |
|---|---|---|
| `.never` | everywhere | `1` (`pwBit_never`) |
| `.ifAllZero [p]` | `Nat.rec`, `PUnit.rec`, `Empty.rec`, `Eq.rec`, `Quot.mk`, `Quot.lift` | `0 ↔ ψ p = 0` |
| **`.ifAllZero []`** | `Eq.refl`, `PSigma'.rec`, `Quot.lift`, `Quot.ind`, `Quot.sound` | **`0`, unconditionally** |
| **`.ifAllZero [u, v]`** | `PSigma'.mk` | **`0 ↔ ψ u = 0 ∧ ψ v = 0`** |

Neither missing shape is a wall — both are one-liners below — but the
freedom was granted unchecked and the ledger's dual entries are why it
cost an `#eval` rather than a walled block.  F retired E's granted
vacuity the same way; this is the third such retirement running. -/

/-- `pwBit` at the *empty* `.ifAllZero` pin: zero unconditionally,
because `[].all _` is `true`.  The pin the `Prop`-valued basis
constants carry (`Eq.refl`, `PSigma'.rec`, `Quot.ind`, `Quot.sound`,
and `Quot.lift`'s invariance binder). -/
theorem pwBit_ifAllZero_nil (ψ : LevelParam → Nat) :
    pwBit ψ (Ix.Kernel.PropWhen.ifAllZero []) = 0 := by
  rw [pwBit_eq_zero_iff]
  simp

/-- `pwBit` at a two-parameter `.ifAllZero` pin: zero exactly when
*both* parameters are.  `PSigma'.mk`'s pin, and the basis tier's only
instance. -/
theorem pwBit_ifAllZero_pair (ψ : LevelParam → Nat) (n m : LevelParam) :
    pwBit ψ (Ix.Kernel.PropWhen.ifAllZero [n, m]) = 0 ↔ (ψ n = 0 ∧ ψ m = 0) := by
  rw [pwBit_eq_zero_iff]
  simp

/-- **`Empty.rec`'s type reading.**  The four moves of the module
docstring; the leaves are `acval_basis_pinned` at `Empty`. -/
theorem denoteMeta_emptyRecA_type {m : EnvModel V env}
    {A : (LevelParam → Nat) → AnnotTerm} (ψ : LevelParam → Nat)
    (hE : env.find? emptyName = some emptyA) :
    denoteMeta (acvalWith m.acval emptyRecA.name A)
        ⟨emptyRecA :: env.consts⟩ ψ 0 (emptyRecA (md := md)).toConstantVal.type
      = some (.pi 0 (pwBit ψ (.ifAllZero [uN]))
          (.pi 0 (pwBit ψ .never) (.const .empty [1]) (.sort (ψ uN)))
          (.pi 0 (pwBit ψ (.ifAllZero [uN])) (.const .empty [1])
            (.app (.bvar 1) (.bvar 0)))) := by
  have hpd : (Ix.Kernel.Verify.pinnedStructT (md := md)) emptyName ψ
      = some (Term.const .empty [1]) := by
    simp +decide [Ix.Kernel.Verify.pinnedStructT]
  have hleaf : acvalWith m.acval emptyRecA.name A emptyName ψ
      = AnnotTerm.const .empty [1] := by
    rw [acvalWith_ne (by (cases md <;> decide))]
    exact acval_basis_pinned hE (by (cases md <;> decide)) hpd
  have hEc : ∀ d : Nat,
      denoteMeta (acvalWith m.acval emptyRecA.name A)
          ⟨emptyRecA :: env.consts⟩ ψ d (.const emptyName [])
        = some (AnnotTerm.const .empty [1]) := by
    intro d
    have hf : (⟨emptyRecA :: env.consts⟩ : Env md).find? emptyName
        = some emptyA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by (cases md <;> decide))]; exact hE
    rw [denoteMeta_levelless_const hf (by rfl), hleaf]
  rw [show (emptyRecA (md := md)).toConstantVal.type
      = Expr.forallE
          (Expr.forallE (.const emptyName [])
            (.sort (.param uN)) { pw := .never })
          (Expr.forallE (.const emptyName [])
            (.app (.bvar 1) (.bvar 0))
            { pw := .ifAllZero [uN] })
          { pw := .ifAllZero [uN] } from rfl]
  simp [denoteMeta_forallE, denoteMeta_sort, denoteMeta_app, denoteMeta_fvar,
    Expr.instantiate1, hEc, Level.eval]

/-- **The reading agrees with `BConst.typeAV` on every numeral anything
reads.**  Three binders, three `pwBit`s, three `typeAV` slots, and the
iffs are `pwBit_never` and `pwBit_ifAllZero_single` — nothing here is
chosen. -/
theorem bitAgree_emptyRecA (ψ : LevelParam → Nat) :
    AnnotTerm.BitAgree
      (.pi 0 (pwBit ψ (.ifAllZero [uN]))
        (.pi 0 (pwBit ψ .never) (.const .empty [1]) (.sort (ψ uN)))
        (.pi 0 (pwBit ψ (.ifAllZero [uN])) (.const .empty [1])
          (.app (.bvar 1) (.bvar 0))))
      (BConst.typeAV .emptyRec [1, ψ uN]) := by
  have hz : pwBit ψ (Ix.Kernel.PropWhen.ifAllZero [uN]) = 0 ↔ ψ uN = 0 :=
    pwBit_ifAllZero_single ψ uN
  refine .pi hz (.pi ?_ (.const _ _) (.sort _))
    (.pi hz (.const _ _) (.app (.bvar 1) (.bvar 0)))
  rw [pwBit_never]
  simp

/-- **`Empty.rec`, installed at the P tier.** -/
theorem extendEmptyRec (mp : EnvModelM V μ env)
    (hE : env.find? emptyName = some emptyA)
    (hfresh : env.find? emptyRecA.name = none)
    (hwf : EnvWF ⟨emptyRecA :: env.consts⟩) :
    ConsLeaf mp emptyRecA := by
  have hty := fun ψ =>
    denoteMeta_emptyRecA_type (m := mp.base2)
      (A := fun ψ => AnnotTerm.const .emptyRec [1, ψ uN]) ψ hE
  refine consLeaf_of (declStep_preserves_of_basis_cons mp
    (A := fun ψ => AnnotTerm.const .emptyRec [1, ψ uN]) hfresh
    (fun _ _ _ h => nomatch h)
    (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide))
    (fun _ _ _ _ h => by injection h with _ _ _ h4; exact h4 ▸ rfl)
    (Or.inl (by (cases md <;> decide)))
    (ConsHead.ofBasis hwf (fun _ => trivial) rfl
      (fun ψ t hp => by
        rw [show Ix.Kernel.Verify.pinnedStructT emptyRecA.name ψ
          = some (Term.const .emptyRec [1, ψ uN]) from rfl] at hp
        rw [← Option.some.inj hp]
        rfl)
      (fun _ h => nomatch h)
      (fun _ _ _ _ h => by injection h with _ _ _ h4
                           intro r hr; rw [← h4] at hr; exact nomatch hr))
    (fun _ _ => rfl) ?_
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun ψ => ⟨_, hty ψ⟩) ?_ ?_)
  · intro ψ₁ ψ₂ hp
    rw [hp uN (by show uN ∈ [uN]; exact List.mem_cons_self)]
  · intro ψ ta h ρ
    rw [hty ψ] at h
    obtain rfl := (Option.some.inj h).symm
    exact (bitAgree_wellDenotedV (bitAgree_emptyRecA ψ) ρ).mpr
      (WellDenotedV_bconst_type V .emptyRec [1, ψ uN] ρ)
  · intro ψ ta h ρ
    rw [hty ψ] at h
    obtain rfl := (Option.some.inj h).symm
    rw [AnnotTerm.BitAgree.interp_eq V (bitAgree_emptyRecA ψ) ρ]
    exact bval_mem_type V .emptyRec [1, ψ uN] ρ

/-! ## The block

The dispatch mirrors `declBasisS_emptyK` link for link, and drives the
two lanes in lockstep: each cons runs the v1 install first (for the
`EnvS` base and its `cval` equation) and then the P install on top of
it.  `BasisInstallRun` is a right-nested `∧` chain, so the walk is an
`obtain` and two steps — there is no fold to invert. -/

/-- **The `Empty` block, installed at the P tier, with its lfp record**:
the carrier keeps the input's recorded blocks through both conses and
records the block's own clause (`emptyLfp`) at its former's, so coverage
carries from the input to the result. -/
theorem declBasisPL_emptyK {env₂ : Env md} (mp : EnvModelL V μ env)
    (h : Ix.Kernel.Semantics.BasisInstallRun env Ix.Kernel.BasisKind.emptyK.declsA env₂) :
    ∃ mp₂ : EnvModelL V μ env₂, ModelExt mp.toEnvModelM mp₂.toEnvModelM ∧
      (LfpCover mp [] → LfpCover mp₂ []) := by
  rw [show Ix.Kernel.BasisKind.emptyK.declsA = [emptyA, emptyRecA] from rfl]
    at h
  obtain ⟨h1, h2, hnil⟩ := h
  subst hnil
  have hf1 : env.find? emptyA.name = none :=
    Option.isNone_iff_eq_none.mp h1
  have hwf1 : EnvWF ⟨emptyA :: env.consts⟩ :=
    EnvWF.cons mp.base2.wf ⟨rfl, rfl, rfl, rfl,
      (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ heq => nomatch heq),
      (fun _ heq => nomatch heq),
      (by first
        | (refine Ix.Kernel.IndCapsWF.of_caps ?_ ?_ <;> intro h <;>
            first | exact absurd h (by decide) | rfl)
        | exact fun _ _ heq => ConstantInfo.noConfusion rfl (heq_of_eq heq))⟩
  obtain ⟨_, h1'⟩ := extendEmpty mp.toEnvModelM hf1 hwf1
  obtain ⟨mp1, hac1, hc1⟩ := coverA_pend (ex := []) hf1 h1'
  have hE : (⟨emptyA :: env.consts⟩ : Env md).find? emptyName
      = some emptyA := by
    rw [Ix.Kernel.Env.find?_cons]; exact if_pos rfl
  have hEl : ∀ ψ, mp1.base2.acval emptyName ψ = .const .empty [1] := fun _ =>
    acval_basis_pinned (m := mp1.base2) hE (by (cases md <;> decide)) rfl
  -- the block's clause, recorded at its former's cons
  let mp1' := mp1.addLfp (emptyLfp emptyName 1)
    (emptyLfp_clause 1 fun ψ _ => by rw [hEl ψ]; rfl) lfp0_stored
    (lfp0_reads hE fun _ => by
      show denoteMeta _ _ _ 0 (.sort _) = _; rw [denoteMeta_sort]; rfl)
    (lfp0_ctorReads hE (fun _ => ⟨_, by
      show denoteMeta _ _ _ 0 (.sort _) = _; rw [denoteMeta_sort]⟩)
      fun j hj => absurd hj (Nat.not_lt_zero j))
  have hc1' : LfpCover mp [] → LfpCover mp1' [] := fun h0 =>
    (hc1 h0).addLfp_to _ _ _ _ _ (nodup_one _) rfl
      (lfpAll_one (n := emptyName) (c := emptyA) rfl rfl hE
        (fun _ _ h => by injection h with _ h; subst h; rfl))
      (lfpOwn_former0 (c₀ := emptyA) rfl rfl rfl rfl rfl (by (cases md <;> decide))
        fun _ => rfl)
      (filter_not_mem_self _)
  have hf2 : (⟨emptyA :: env.consts⟩ : Env md).find? emptyRecA.name
      = none := Option.isNone_iff_eq_none.mp h2
  have hwf2 : EnvWF ⟨emptyRecA :: emptyA :: env.consts⟩ := by
    refine EnvWF.cons hwf1 ⟨rfl, rfl, ?_, rfl,
      (fun _ _ _ heq => nomatch heq),
      (fun _ _ _ _ heq => by
        injection heq with _ _ _ h4
        subst h4
        intro r hr; exact nomatch hr),
      (fun _ heq => nomatch heq),
      (by first
        | (refine Ix.Kernel.IndCapsWF.of_caps ?_ ?_ <;> intro h <;>
            first | exact absurd h (by decide) | rfl)
        | exact fun _ _ heq => ConstantInfo.noConfusion rfl (heq_of_eq heq))⟩
    show Expr.constsResolve _ (emptyRecA (md := md)).toConstantVal.type = true
    simp only [show (emptyRecA (md := md)).toConstantVal.type
        = Expr.forallE
            (Expr.forallE (.const emptyName [])
              (.sort (.param uN)) { pw := .never })
            (Expr.forallE (.const emptyName [])
              (.app (.bvar 1) (.bvar 0))
              { pw := .ifAllZero [uN] })
            { pw := .ifAllZero [uN] } from rfl,
      Expr.constsResolve, Bool.and_eq_true, Option.isSome_iff_exists]
    have hf : (⟨emptyRecA :: emptyA :: env.consts⟩ : Env md).find?
        emptyName = some emptyA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by (cases md <;> decide))]
      exact hE
    rw [hf]
    simp
  obtain ⟨_, h2'⟩ := extendEmptyRec mp1'.toEnvModelM hE hf2 hwf2
  obtain ⟨mp2, hac2, hc2⟩ := coverA_cons (mp := mp1') (ex := []) (ex' := []) hf2
    (fun _ h => h) (fun _ _ h => nomatch h) h2'
  exact ⟨mp2, ((ModelExt.refl (mp₁ := mp.toEnvModelM)).plain hac1 hf1).plain hac2 hf2,
    hc2 ∘ hc1'⟩

/-- **The `Empty` block, installed at the P tier.**  `BasisStepPB`'s
`emptyK` branch. -/
theorem declBasisPB_emptyK {env₂ : Env md} (mp : EnvModelM V μ env)
    (h : Ix.Kernel.Semantics.BasisInstallRun env Ix.Kernel.BasisKind.emptyK.declsA env₂) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ :=
  (declBasisPL_emptyK (EnvModelL.ofM mp) h).elim fun mp₂ h' => ⟨mp₂.toEnvModelM, h'.1⟩

/-! ## STOP-AND-NAME: no basis `rec_rules` row is vacuous by `fire`

The ENDGAME E seal's resume-here item 4 reads "`Eq.rec`'s single rule
is `.inert`, so its row is **vacuous** — `RecRules` premises
`fire ≠ .inert`".  That is false, and the two lemmas below mechanize
why: the **raw** pins (`eqBasis`, `natBasis`, …) all carry `.inert`,
the **annotated** pins (`BasisKind.declsA`) all carry `.plain`, and
`BasisStepPB` conses the annotated ones.  The annotator rewrites
`fire`; E read the raw pin.

So `Eq.rec` owes a full `RecRuleLaw`, and so do `PUnit.rec`,
`Nat.rec` (twice), `PSigma'.rec`, `Quot.lift` and `Quot.ind` — seven
rules across six recursors.  The one genuinely vacuous row is
`Empty.rec`'s, and it is vacuous because it has **no rules at all**,
which is exactly the case `declStep_preserves_of_basis_cons`'s `hnotrec`
premise covers, and exactly the block this file closes.

The compensation is real and general: since every stored rule is
`.plain`, `RecRuleLaw`'s two `.nested` conjuncts are unsatisfiable
across the whole basis tier, so the nested-aux machinery of task #105
is not needed here at all.  What is live in each of the seven rows is
the `.plain` conjunct and the fold contract. -/

/-- **Every stored basis recursor rule fires `.plain`.**  Computed, not
argued — and it is the *annotated* pin that governs. -/
theorem basis_rec_rules_plain (kind : Ix.Kernel.BasisKind) :
    ∀ ci ∈ kind.declsA (md := md),
      (match ci with
       | .recInfo _ _ _ rules =>
         rules.all fun rl => Ix.Kernel.RecRule.fire rl == .plain
       | _ => true) = true := by
  cases kind <;> (cases md <;> decide)

/-- **`Empty.rec` and `False.rec` are the only basis recursors with no
rules** — the sole rows `declStep_preserves_of_basis_cons`'s `hnotrec` premise
can discharge, and the reason this file's block (and its `False` twin,
`BasisFalseP.lean`, task #181) are the ones that close this way. -/
theorem basis_rec_rules_nonempty (kind : Ix.Kernel.BasisKind)
    (hk : kind ≠ .emptyK) (hk' : kind ≠ .falseK) :
    ∀ ci ∈ kind.declsA (md := md),
      (match ci with
       | .recInfo _ _ _ rules => !rules.isEmpty
       | _ => true) = true := by
  cases kind
  case emptyK => exact absurd rfl hk
  case falseK => exact absurd rfl hk'
  all_goals (cases md <;> decide)

end Ix.Kernel.Model
