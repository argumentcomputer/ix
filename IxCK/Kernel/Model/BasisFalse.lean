module

public import IxCK.Kernel.Model.BasisEmpty
/- `Ix.Kernel.PropWhen` seals its representation on purpose (the
`Std.HashMap` pattern, task #194): the datum's module is `public` but not
`@[expose]`d, so a `cases`-then-`rfl` proof cannot see the reduct.
`import all` restores that view HERE only. -/
import all IxCK.Kernel.PropWhen

public section

/-!
# The `False` block, P tier (task #181)

`IxCK/Kernel/Model/BasisEmpty.lean`'s recipe at the pinned `False` block
(`IxCK/Kernel/Basis/False.lean`): `False` is `Empty.{0}` in the
built-in currency — the leaf `.const .empty [0]` reads to the empty
set at `Sort 0`, `False.rec`'s leaf is `.const .emptyRec [0, ψ u]` —
so every move below is the `Empty` module's with the level numeral `1`
replaced by `0`.  `BConst.typeAV`/`bval_mem_type`/`WellDenotedV_bconst_type`
are stated at every level list, so nothing new is proved about the
built-ins; the type readings are recomputed at the `False` pins
(`denoteMeta_falseA_type`, `denoteMeta_falseRecA_type`) and `BitAgree`d to
`BConst.typeAV .empty [0]` / `.emptyRec [0, ψ u]`.

The point of the pin is the capstone: `no_constant_of_False`
(`CapstoneP.lean`) reads the leaf's value off `basis_pinnedL` exactly as
`no_constant_of_Empty` does, so `no_proof_of_False_pure` needs no
hypothesis about how a stream declared `False`.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal
  falseA falseRecA falseName uN)

universe w

variable {V : Type w} [SetTheory V]
variable {μ : CheckMode} {env : Env md}

/-! ## `Empty` -/

/-- The `False` former's type reading: `Sort 0`, which is
`BConst.typeAV .empty [0]` on the nose (no `BitAgree` needed — the
former has no binder, so there is no numeral to disagree about). -/
theorem denoteMeta_falseA_type
    {acval : Key md → (LevelParam → Nat) → AnnotTerm} (ψ : LevelParam → Nat) :
    denoteMeta acval ⟨falseA :: env.consts⟩ ψ 0 (falseA (md := md)).toConstantVal.type
      = some (BConst.typeAV .empty [0]) := by
  rw [show (falseA (md := md)).toConstantVal.type = Expr.sort .zero from rfl,
    denoteMeta_sort]
  rfl

/-- **`False`, installed at the P tier.** -/
theorem extendFalse (mp : EnvModelM V μ env)
    (hfresh : env.find? falseName = none)
    (hwf : EnvWF ⟨falseA :: env.consts⟩) :
    ConsLeaf mp falseA := by
  refine consLeaf_of (declStep_preserves_of_basis_cons mp
    (A := fun _ => AnnotTerm.const .empty [0]) hfresh
    (fun _ _ _ h => nomatch h)
    (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide))
    (fun _ _ _ _ h => nomatch h)
    (Or.inl (by (cases md <;> decide)))
    (ConsHead.ofBasis hwf (fun _ => trivial) rfl
      (fun ψ t hp => by
        rw [show Ix.Kernel.Verify.pinnedStructT falseA.name ψ
          = some (Term.const .empty [0]) from rfl] at hp
        rw [← Option.some.inj hp]
        rfl)
      (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun ψ => ⟨_, denoteMeta_falseA_type ψ⟩) ?_ ?_)
  · intro ψ ta h ρ
    rw [denoteMeta_falseA_type ψ] at h
    obtain rfl := (Option.some.inj h).symm
    exact WellDenotedV_bconst_type V .empty [0] ρ
  · intro ψ ta h ρ
    rw [denoteMeta_falseA_type ψ] at h
    obtain rfl := (Option.some.inj h).symm
    exact bval_mem_type V .empty [0] ρ

/-! ## `False.rec` — the recipe at `Prop`

Two binders, three stored `PropWhen` pins — the same three as
`Empty.rec`'s (`.ifAllZero [u]`, `.never`, `.ifAllZero [u]`): the
motive's domain `False → Sort u` has sort `imax 0 (u+1) = u+1`, never
`Prop`; the two outer binders' types have sort `imax (u+1) u` and
`imax 0 u = u`, `Prop` exactly at `u = 0`.  The `pwBit` lemmas are
`BasisEmptyP.lean`'s. -/

/-- **`False.rec`'s type reading.**  The four moves of the module
docstring; the leaves are `acval_basis_pinned` at `Empty`. -/
theorem denoteMeta_falseRecA_type {m : EnvModel V env}
    {A : (LevelParam → Nat) → AnnotTerm} (ψ : LevelParam → Nat)
    (hE : env.find? falseName = some falseA) :
    denoteMeta (acvalWith m.acval falseRecA.name A)
        ⟨falseRecA :: env.consts⟩ ψ 0 (falseRecA (md := md)).toConstantVal.type
      = some (.pi 0 (pwBit ψ (.ifAllZero [uN]))
          (.pi 0 (pwBit ψ .never) (.const .empty [0]) (.sort (ψ uN)))
          (.pi 0 (pwBit ψ (.ifAllZero [uN])) (.const .empty [0])
            (.app (.bvar 1) (.bvar 0)))) := by
  have hpd : (Ix.Kernel.Verify.pinnedStructT (md := md)) falseName ψ
      = some (Term.const .empty [0]) := by
    simp +decide [Ix.Kernel.Verify.pinnedStructT]
  have hleaf : acvalWith m.acval falseRecA.name A falseName ψ
      = AnnotTerm.const .empty [0] := by
    rw [acvalWith_ne (by (cases md <;> decide))]
    exact acval_basis_pinned hE (by (cases md <;> decide)) hpd
  have hEc : ∀ d : Nat,
      denoteMeta (acvalWith m.acval falseRecA.name A)
          ⟨falseRecA :: env.consts⟩ ψ d (.const falseName [])
        = some (AnnotTerm.const .empty [0]) := by
    intro d
    have hf : (⟨falseRecA :: env.consts⟩ : Env md).find? falseName
        = some falseA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by (cases md <;> decide))]; exact hE
    rw [denoteMeta_levelless_const hf (by rfl), hleaf]
  rw [show (falseRecA (md := md)).toConstantVal.type
      = Expr.forallE
          (Expr.forallE (.const falseName [])
            (.sort (.param uN)) { pw := .never })
          (Expr.forallE (.const falseName [])
            (.app (.bvar 1) (.bvar 0))
            { pw := .ifAllZero [uN] })
          { pw := .ifAllZero [uN] } from rfl]
  simp [denoteMeta_forallE, denoteMeta_sort, denoteMeta_app, denoteMeta_fvar,
    Expr.instantiate1, hEc, Level.eval]

/-- **The reading agrees with `BConst.typeAV` on every numeral anything
reads.**  Three binders, three `pwBit`s, three `typeAV` slots, and the
iffs are `pwBit_never` and `pwBit_ifAllZero_single` — nothing here is
chosen. -/
theorem bitAgree_falseRecA (ψ : LevelParam → Nat) :
    AnnotTerm.BitAgree
      (.pi 0 (pwBit ψ (.ifAllZero [uN]))
        (.pi 0 (pwBit ψ .never) (.const .empty [0]) (.sort (ψ uN)))
        (.pi 0 (pwBit ψ (.ifAllZero [uN])) (.const .empty [0])
          (.app (.bvar 1) (.bvar 0))))
      (BConst.typeAV .emptyRec [0, ψ uN]) := by
  have hz : pwBit ψ (Ix.Kernel.PropWhen.ifAllZero [uN]) = 0 ↔ ψ uN = 0 :=
    pwBit_ifAllZero_single ψ uN
  refine .pi hz (.pi ?_ (.const _ _) (.sort _))
    (.pi hz (.const _ _) (.app (.bvar 1) (.bvar 0)))
  rw [pwBit_never]
  simp

/-- **`False.rec`, installed at the P tier.** -/
theorem extendFalseRec (mp : EnvModelM V μ env)
    (hE : env.find? falseName = some falseA)
    (hfresh : env.find? falseRecA.name = none)
    (hwf : EnvWF ⟨falseRecA :: env.consts⟩) :
    ConsLeaf mp falseRecA := by
  have hty := fun ψ =>
    denoteMeta_falseRecA_type (m := mp.base2)
      (A := fun ψ => AnnotTerm.const .emptyRec [0, ψ uN]) ψ hE
  refine consLeaf_of (declStep_preserves_of_basis_cons mp
    (A := fun ψ => AnnotTerm.const .emptyRec [0, ψ uN]) hfresh
    (fun _ _ _ h => nomatch h)
    (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide)) (by (cases md <;> decide))
    (fun _ _ _ _ h => by injection h with _ _ _ h4; exact h4 ▸ rfl)
    (Or.inl (by (cases md <;> decide)))
    (ConsHead.ofBasis hwf (fun _ => trivial) rfl
      (fun ψ t hp => by
        rw [show Ix.Kernel.Verify.pinnedStructT falseRecA.name ψ
          = some (Term.const .emptyRec [0, ψ uN]) from rfl] at hp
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
    exact (bitAgree_wellDenotedV (bitAgree_falseRecA ψ) ρ).mpr
      (WellDenotedV_bconst_type V .emptyRec [0, ψ uN] ρ)
  · intro ψ ta h ρ
    rw [hty ψ] at h
    obtain rfl := (Option.some.inj h).symm
    rw [AnnotTerm.BitAgree.interp_eq V (bitAgree_falseRecA ψ) ρ]
    exact bval_mem_type V .emptyRec [0, ψ uN] ρ

/-! ## The block

The dispatch mirrors `declBasisS_emptyK (the `Empty` twin)` link for link, and drives the
two lanes in lockstep: each cons runs the v1 install first (for the
`EnvS` base and its `cval` equation) and then the P install on top of
it.  `BasisInstallRun` is a right-nested `∧` chain, so the walk is an
`obtain` and two steps — there is no fold to invert. -/

/-- **The `False` block, installed at the P tier, with its lfp record**:
`declBasisPL_emptyK`'s at level `0`. -/
theorem declBasisPL_falseK {env₂ : Env md} (mp : EnvModelL V μ env)
    (h : Ix.Kernel.Semantics.BasisInstallRun env Ix.Kernel.BasisKind.falseK.declsA env₂) :
    ∃ mp₂ : EnvModelL V μ env₂, ModelExt mp.toEnvModelM mp₂.toEnvModelM ∧
      (LfpCover mp [] → LfpCover mp₂ []) := by
  rw [show Ix.Kernel.BasisKind.falseK.declsA = [falseA, falseRecA] from rfl]
    at h
  obtain ⟨h1, h2, hnil⟩ := h
  subst hnil
  have hf1 : env.find? falseA.name = none :=
    Option.isNone_iff_eq_none.mp h1
  have hwf1 : EnvWF ⟨falseA :: env.consts⟩ :=
    EnvWF.cons mp.base2.wf ⟨rfl, rfl, rfl, rfl,
      (fun _ _ _ heq => nomatch heq), (fun _ _ _ _ heq => nomatch heq),
      (fun _ heq => nomatch heq),
      (by first
        | (refine Ix.Kernel.IndCapsWF.of_caps ?_ ?_ <;> intro h <;>
            first | exact absurd h (by decide) | rfl)
        | exact fun _ _ heq => ConstantInfo.noConfusion rfl (heq_of_eq heq))⟩
  obtain ⟨_, h1'⟩ := extendFalse mp.toEnvModelM hf1 hwf1
  obtain ⟨mp1, hac1, hc1⟩ := coverA_pend (ex := []) hf1 h1'
  have hE : (⟨falseA :: env.consts⟩ : Env md).find? falseName
      = some falseA := by
    rw [Ix.Kernel.Env.find?_cons]; exact if_pos rfl
  have hEl : ∀ ψ, mp1.base2.acval falseName ψ = .const .empty [0] := fun _ =>
    acval_basis_pinned (m := mp1.base2) hE (by (cases md <;> decide)) rfl
  -- the block's clause, recorded at its former's cons
  let mp1' := mp1.addLfp (emptyLfp falseName 0)
    (emptyLfp_clause 0 fun ψ _ => by rw [hEl ψ]; rfl) lfp0_stored
    (lfp0_reads hE fun _ => by
      show denoteMeta _ _ _ 0 (.sort _) = _; rw [denoteMeta_sort]; rfl)
    (lfp0_ctorReads hE (fun _ => ⟨_, by
      show denoteMeta _ _ _ 0 (.sort _) = _; rw [denoteMeta_sort]⟩)
      fun j hj => absurd hj (Nat.not_lt_zero j))
  have hc1' : LfpCover mp [] → LfpCover mp1' [] := fun h0 =>
    (hc1 h0).addLfp_to _ _ _ _ _ (nodup_one _) rfl
      (lfpAll_one (n := falseName) (c := falseA) rfl rfl hE
        (fun _ _ h => by injection h with _ h; subst h; rfl))
      (lfpOwn_former0 (c₀ := falseA) rfl rfl rfl rfl rfl (by (cases md <;> decide))
        fun _ => rfl)
      (filter_not_mem_self _)
  have hf2 : (⟨falseA :: env.consts⟩ : Env md).find? falseRecA.name
      = none := Option.isNone_iff_eq_none.mp h2
  have hwf2 : EnvWF ⟨falseRecA :: falseA :: env.consts⟩ := by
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
    show Expr.constsResolve _ (falseRecA (md := md)).toConstantVal.type = true
    simp only [show (falseRecA (md := md)).toConstantVal.type
        = Expr.forallE
            (Expr.forallE (.const falseName [])
              (.sort (.param uN)) { pw := .never })
            (Expr.forallE (.const falseName [])
              (.app (.bvar 1) (.bvar 0))
              { pw := .ifAllZero [uN] })
            { pw := .ifAllZero [uN] } from rfl,
      Expr.constsResolve, Bool.and_eq_true, Option.isSome_iff_exists]
    have hf : (⟨falseRecA :: falseA :: env.consts⟩ : Env md).find?
        falseName = some falseA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by (cases md <;> decide))]
      exact hE
    rw [hf]
    simp
  obtain ⟨_, h2'⟩ := extendFalseRec mp1'.toEnvModelM hE hf2 hwf2
  obtain ⟨mp2, hac2, hc2⟩ := coverA_cons (mp := mp1') (ex := []) (ex' := []) hf2
    (fun _ h => h) (fun _ _ h => nomatch h) h2'
  exact ⟨mp2, ((ModelExt.refl (mp₁ := mp.toEnvModelM)).plain hac1 hf1).plain hac2 hf2,
    hc2 ∘ hc1'⟩

/-- **The `False` block, installed at the P tier.**  `BasisStepPB`'s
`falseK` branch. -/
theorem declBasisPB_falseK {env₂ : Env md} (mp : EnvModelM V μ env)
    (h : Ix.Kernel.Semantics.BasisInstallRun env Ix.Kernel.BasisKind.falseK.declsA env₂) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ :=
  (declBasisPL_falseK (EnvModelL.ofM mp) h).elim fun mp₂ h' => ⟨mp₂.toEnvModelM, h'.1⟩



end Ix.Kernel.Model
