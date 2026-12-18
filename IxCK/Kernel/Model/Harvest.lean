module

import IxCK.Kernel.Model.Capstone
public import IxCK.Kernel.Model.JudgeSound
public import IxCK.Kernel.Model.ThmVal
public import IxCK.Kernel.Model.Cover
import IxCK.Kernel.Model.NatEqs
public import IxCK.Kernel.Model.DivModCert
public import IxCK.Kernel.Model.NatEqs
public import IxCK.Kernel.Model.ErasePwInv
import IxCK.Kernel.Model.DivMod
import IxCK.Kernel.Model.Caps
import IxCK.Kernel.Model.RecRulesCons
import IxCK.Kernel.Semantics.DeclRun
import IxCK.Kernel.Model.Annot.BitLevels

public section

/-!
# The harvest, value kinds (the fold's species)

The `defn`, `thm`, `axiom`, and `opaque` species of the declaration
fold's model invariant.

`harvestDefn`: from a checked `def`'s harvest relation (`DeclDefnR`)
and the P machinery at the prefix environment, the P invariant extends —
`declStep_preserves_of_cons`'s premises assembled end to end:

* the v1 base and its agreement come **constructively** from
  `declDefnS` (`∃ m'`, not a `Nonempty`);
* the new leaf `A ψ` is the value's own `denoteMeta` reading (the
  `accepted_reads` totality leaf at the H1-exposed infer run); its
  laws are `denoteMeta_closed` / `denoteMeta_params_ext` / the claims'
  `WellDenotedV` conclusions at `Sat_nil`;
* the leaf erases to the v1 leaf (`hAerase`) through `denoteMeta_erase`,
  `denote_install` (at `LitAgree.of_fresh` — freshness alone), and the
  new base's own `defn_eq` field;
* the membership (`hmemNew`) is the claims' membership at the value
  run carried across the H1-exposed defeq run by the defeq claim;
* `nat_heads` at the extension derives from guard reflection
  (`natLitSupported_cons_back`) + freshness — no bespoke premise.

No routed semantic premise any more: the subject-side totality leaf
is `acceptedReads_of` (`Steps/Accepted.lean`, task #161 ENDGAME A),
so the harvests take the environment invariant and the install-tier
pins alone.
`LitGuardsAgree` is GONE from every harvest: the guard equality is
refutable at a support-completing install, and the monotone crossing
(`denoteMeta_cons_fresh_mono`) plus guard reflection replace every use —
the harvests carry no literal-tier premise at all.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics Ix.Kernel.SetModel
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal
  ReducibilityHint inferTypeCore isDefEqCore)

universe w

variable {V : Type w} [SetTheory V]
variable {μ : CheckMode} {env : Env md} {F : Nat}

/-- **The `Nat` guard reflects across a value-kind cons**: the three
components need `indInfo`/`ctorInfo` shapes, which no `defn`/`thm`/
`axiom` cons can supply — so a guard true at the extension was true
at the prefix.  (This kills the routed guard-equality premise: the
nat half is free, and the str half is never consulted backward.) -/
theorem natLitSupported_cons_back {env : Env md} {c₀ : ConstantInfo md}
    (hknd : (∀ cv mI, c₀ ≠ .indInfo cv mI) ∧
      ∀ cv a b, c₀ ≠ .ctorInfo cv a b)
    (hg : Ix.Kernel.natLitSupported ⟨c₀ :: env.consts⟩ = true) :
    Ix.Kernel.natLitSupported env = true := by
  have hfind : ∀ p : Key md,
      (⟨c₀ :: env.consts⟩ : Env md).find? p
        = if c₀.name = p then some c₀ else env.find? p := by
    intro p
    show List.find? _ (c₀ :: env.consts) = _
    by_cases hp : c₀.name = p
    · rw [List.find?_cons_of_pos (by simpa using hp), if_pos hp]
    · rw [List.find?_cons_of_neg (by simpa using hp), if_neg hp]
      rfl
  simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  rw [hfind] at h1 h2 h3
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · revert h1
    split
    · cases c₀ with
      | indInfo cv mI => exact absurd rfl (hknd.1 cv mI)
      | _ => intro h; simp [natIndOk] at h
    · exact id
  · revert h2
    split
    · cases c₀ with
      | ctorInfo cv a b => exact absurd rfl (hknd.2 cv a b)
      | _ => intro h; simp [natZeroOk] at h
    · exact id
  · revert h3
    split
    · cases c₀ with
      | ctorInfo cv a b => exact absurd rfl (hknd.2 cv a b)
      | _ => intro h; simp [natSuccOk] at h
    · exact id

/-- **`nat_heads` at a fresh cons, from the routed guard agreement.**
The three literal heads are *stored* wherever the guard holds, so
freshness makes each of them distinct from the new name and the fresh
leaf is invisible to all three — `mp.nat_heads` transports unchanged.
No bespoke premise: `harvestThm` and `harvestAxiom` call it. -/
theorem natHeads_cons_fresh (mp : EnvModelM V μ env)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    (hfresh : env.find? c₀.name = none)
    (hknd : (∀ cv mI, c₀ ≠ .indInfo cv mI) ∧
      ∀ cv a b, c₀ ≠ .ctorInfo cv a b)
    (m2 : EnvModel V ⟨c₀ :: env.consts⟩)
    (hacval : m2.acval = acvalWith mp.base2.acval c₀.name A)
    (φ : LevelParam → Nat) : NatHeads m2 φ := by
  intro hg ρ
  rw [hacval]
  have hgold : Ix.Kernel.natLitSupported env = true :=
    natLitSupported_cons_back hknd hg
  have hstored : ∀ n0, (env.find? n0).isSome = true → n0 ≠ c₀.name := by
    intro n0 hs hh
    rw [hh, hfresh] at hs
    exact nomatch hs
  have hz : (env.find? natZeroName).isSome = true := by
    have hgg := hgold
    simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hgg
    obtain ⟨⟨-, hz0⟩, -⟩ := hgg
    revert hz0; cases env.find? natZeroName <;> simp [natZeroOk]
  have hsc : (env.find? natSuccName).isSome = true := by
    have hgg := hgold
    simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hgg
    obtain ⟨-, hs0⟩ := hgg
    revert hs0; cases env.find? natSuccName <;> simp [natSuccOk]
  have hn : (env.find? natName).isSome = true := by
    have hgg := hgold
    simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hgg
    obtain ⟨⟨hn0, -⟩, -⟩ := hgg
    revert hn0; cases env.find? natName <;> simp [natIndOk]
  have e1 : acvalWith mp.base2.acval c₀.name A natZeroName
      = mp.base2.acval natZeroName :=
    acvalWith_ne (hstored _ hz)
  have e2 : acvalWith mp.base2.acval c₀.name A natSuccName
      = mp.base2.acval natSuccName :=
    acvalWith_ne (hstored _ hsc)
  have e3 : acvalWith mp.base2.acval c₀.name A natName
      = mp.base2.acval natName :=
    acvalWith_ne (hstored _ hn)
  have := mp.nat_heads φ hgold ρ
  simpa only [e1, e2, e3] using this

/-- **A plain cons extends and carries coverage**: the cons lemmas' exposed form,
at a fresh head that is neither a projection table, a theorem, an inductive former
nor a constructor, is a one-step extension on a carrier that keeps the input's
recorded blocks (`coverA_cons`). -/
theorem plainExtCover {env : Env md} (mp : EnvModelM V μ env) {c₀ : ConstantInfo md}
    {A : (LevelParam → Nat) → AnnotTerm}
    (h : ∃ mp' : EnvModelM V μ ⟨c₀ :: env.consts⟩,
      mp'.base2.acval = acvalWith mp.base2.acval c₀.name A)
    (hfresh : env.find? c₀.name = none)
    (hntc : ∀ tbl, c₀ ≠ .projInfo tbl := by intro _ h; exact nomatch h)
    (hnthm : ∀ (cv : ConstantVal md) (v : Expr md), c₀ ≠ .thmInfo cv v := by
      intro _ _ h; exact nomatch h)
    (hni : ∀ cv caps, c₀ ≠ .indInfo cv caps := by intro _ _ h; exact nomatch h)
    (hnct : ∀ cv nPc nF, c₀ ≠ .ctorInfo cv nPc nF := by intro _ _ _ h; exact nomatch h) :
    ∃ mp' : EnvModelM V μ ⟨c₀ :: env.consts⟩, ModelExt mp mp' ∧
      (LfpCover mp [] → LfpCover mp' []) := by
  obtain ⟨mp', hac, hcov⟩ := coverA_cons (ex := []) (ex' := []) hfresh (fun _ h => h)
    (fun cv caps h => absurd h (hni cv caps)) h hntc (fun _ h => Or.inl h)
    (fun cv nPc nF h => absurd h (hnct cv nPc nF))
  exact ⟨mp', (ModelExt.refl (mp₁ := mp)).plain hac hfresh hntc hnthm, hcov⟩

/-- **The `defn` harvest** (see the module docstring).
The carrier keeps the input's recorded blocks, and coverage crosses the cons. -/
theorem harvestDefnJC {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    {env₂ : Env md}
    (hR : DeclDefnRunJ J env cv value hint env₂) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ ∧
      (LfpCover mp [] → LfpCover mp₂ []) := by
  obtain ⟨type', value', hcv, hvfr, rfl, hnatc, hdmc⟩ := hR
  obtain ⟨hfind, hnres, hpshape, hnd, hlbt, hitf, hann, htp, htr,
    hrunT⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, hvp, hvr, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  obtain ⟨htf', hbt'⟩ := hJ.annot_syntax hann hitf hlbt
  obtain ⟨hvf', hbv'⟩ := hJ.annot_syntax hannv hvhf hvlb
  have hfresh : env.find? cv.name = none :=
    Option.isNone_iff_eq_none.mp hfind
  -- the scoping packages of the primed forms
  have hwv : Expr.WScoped 0 value' := Expr.WScoped.of_not_hasFvar hvf'
  have hLv : Expr.LeavesBounded value' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlv : value'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf'
  have hwt : Expr.WScoped 0 type' := Expr.WScoped.of_not_hasFvar htf'
  have hLt : Expr.LeavesBounded type' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlt : type'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'
  have hCv : CtxOk mp.base2 (fun _ => 0) 0 ([] : List AnnotTerm) value' :=
    CtxOk.nil hnlv
  -- the leaf: the value's reading, per assignment
  have hAex : ∀ ψ : LevelParam → Nat,
      ∃ va, denoteMeta mp.base2.acval env ψ 0 value' = some va := by
    intro ψ
    exact hJ.accepted ψ hvrun hwv hbv' hLv
  let A : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 value').getD default
  have hA : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 value' = some (A ψ) := by
    intro ψ
    obtain ⟨va, hva⟩ := hAex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 value').getD default)
    simp [hva]
  -- the type's reading, per assignment
  obtain ⟨stype, u, hst, hens⟩ := hrunT
  have hTex : ∀ ψ : LevelParam → Nat,
      ∃ ta, denoteMeta mp.base2.acval env ψ 0 type' = some ta := by
    intro ψ
    exact hJ.accepted ψ hst hwt hbt' hLt
  let Ta : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 type').getD default
  have hTa : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 type' = some (Ta ψ) := by
    intro ψ
    obtain ⟨ta, hta⟩ := hTex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 type').getD default)
    simp [hta]
  -- the claims and the reads, per assignment
  have hclaims : ∀ ψ, True ∧ True ∧ DefEqClaimJ J mp.base2 ψ ∧ InferClaimJ J mp.base2 ψ :=
    fun ψ => ⟨trivial, trivial, hJ.defeq ψ, hJ.infer ψ⟩
  have hreads : ∀ ψ, InferReadsJ J mp.base2 ψ := hJ.reads
  -- the value's rows: gradings and the membership at its own type
  have hrowsV : ∀ ψ : LevelParam → Nat, ∃ vta,
      denoteMeta mp.base2.acval env ψ 0 vtype = some vta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (A ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ vta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (A ψ) ∈ˢ interp V ρ vta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨vta, hvta⟩ :=
      hreads ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv)
        (hA ψ)
    exact ⟨vta, hvta, ihi hvrun hwv hbv' hLv (CtxOk.nil hnlv)
      (hA ψ) hvta⟩
  -- the type's rows: its own grading as a subject
  have hrowsT : ∀ ψ : LevelParam → Nat, ∃ sta,
      denoteMeta mp.base2.acval env ψ 0 stype = some sta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (Ta ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ sta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (Ta ψ) ∈ˢ interp V ρ sta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨sta, hsta⟩ :=
      hreads ψ hst hwt hbt' hLt (CtxOk.nil hnlt)
        (hTa ψ)
    exact ⟨sta, hsta, ihi hst hwt hbt' hLt (CtxOk.nil hnlt)
      (hTa ψ) hsta⟩
  -- the leaf laws
  have hAclosed : ∀ (ψ : LevelParam → Nat) (k : Nat),
      (A ψ).liftN 1 k = A ψ := fun ψ k =>
    denoteMeta_closed mp.base2.acval_erase mp.base2.cval_closed
      hvf' hbv' (hA ψ) 1 k
  have hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cv.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂ := by
    intro ψ₁ ψ₂ hψ
    have := denoteMeta_params_ext mp.base2 hψ 0 value' hvp
    rw [hA ψ₁, hA ψ₂] at this
    exact Option.some.inj this
  have hAok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      WellDenoted V ρ (A ψ) := by
    intro ψ ρ
    obtain ⟨vta, hvta, hrE, -, -⟩ := hrowsV ψ
    exact (hrE ρ (Sat_nil V ρ)).1
  have hAvalid : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      AnnotValid V ρ (A ψ) := by
    intro ψ ρ
    obtain ⟨vta, hvta, hrE, -, -⟩ := hrowsV ψ
    exact (hrE ρ (Sat_nil V ρ)).2
  -- the membership at the declared type, across the defeq run
  have hmemA : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      interp V ρ (A ψ) ∈ˢ interp V ρ (Ta ψ) := by
    intro ψ ρ
    obtain ⟨-, -, ihd, ihi⟩ := hclaims ψ
    obtain ⟨vta, hvta, hrE, hrT, hrM⟩ := hrowsV ψ
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    -- vtype's scoping package
    have hwvt : Expr.WScoped 0 vtype :=
      (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).1
    have hbvt : vtype.looseBVarsBounded 0 = true :=
      (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).2.1
    have hnlvt : vtype.fvarLeaves = [] := by
      have hsub := (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).2.2
      cases hh : vtype.fvarLeaves with
      | nil => rfl
      | cons l ls =>
        have := hsub l (by rw [hh]; exact List.mem_cons_self ..)
        rw [hnlv] at this
        exact absurd this (List.not_mem_nil)
    have hLvt : Expr.LeavesBounded vtype := fun l hl => by
      rw [hnlvt] at hl
      exact absurd hl (List.not_mem_nil)
    have heq := ihd hvde hwvt hbvt hLvt hwt hbt' hLt
      (CtxOk.nil hnlvt) (CtxOk.nil hnlt) hvta (hTa ψ)
      hrT htE ρ (Sat_nil V ρ)
    rw [← heq]
    exact hrM ρ (Sat_nil V ρ)
  -- the transfer to the extension
  have hcbT : ConstsBound env type' := constsBound_of_constsResolve _ htr
  have hcbV : ConstsBound env value' := constsBound_of_constsResolve _ hvr
  have hcomp : ∀ (ψ : LevelParam → Nat) (e : Expr md), ConstsBound env e →
      ∀ {ea : AnnotTerm}, denoteMeta mp.base2.acval env ψ 0 e = some ea →
      denoteMeta (acvalWith mp.base2.acval cv.name A)
          ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint ::
            env.consts⟩ ψ 0 e = some ea :=
    fun ψ e hcb {ea} h =>
      denoteMeta_cons_fresh_mono
        (acval := mp.base2.acval)
        (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
        (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
        ψ 0 e hcb h
  -- assemble
  refine plainExtCover mp (declStep_preserves_of_cons mp
    (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
    (A := A) hfresh
    (ConsHead.ofFresh
      (EnvWF.cons mp.base2.wf ⟨htf', htp,
        Expr.constsResolve_mono htr, hbt',
        (fun _ _ _ heq => by
          obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.defnInfo.inj heq
          exact ⟨hvf', hvp, Expr.constsResolve_mono hvr, hbv'⟩),
        (fun _ _ _ _ heq => nomatch heq),
        (fun _ heq => nomatch heq),
      (fun _ _ heq => nomatch heq)⟩)
      (fun ψ => denote_closed mp.base2.cval_closed hvf' hbv'
        (denoteMeta_erase mp.base2.acval_erase 0 value' (hA ψ)))
      hnres (fun _ heq => nomatch heq)
      (fun _ _ _ _ heq => nomatch heq)) hAclosed
    hAparams hAok hAvalid ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hfresh
  · -- `htyReads`
    intro ψ
    show ∃ ta, denoteMeta (acvalWith mp.base2.acval cv.name A)
      ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint ::
        env.consts⟩ ψ 0 type' = some ta
    exact ⟨Ta ψ, hcomp ψ type' hcbT (hTa ψ)⟩
  · -- `htyOk`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    exact htE ρ (Sat_nil V ρ)
  · -- `hmemNew`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    exact hmemA ψ ρ
  · -- `hvalReads`
    intro ψ cv2 value2 hmem
    obtain ⟨hint2, hdt⟩ := hmem
    injection hdt with h1 h2 h3
    show denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint ::
          env.consts⟩ ψ 0 value2
      = some (A ψ)
    rw [h2]
    exact hcomp ψ value' hcbV (hA ψ)
  · -- `nat_heads` at the extension, from the guard agreement
    intro φ hg ρ
    show interp V ρ (acvalWith mp.base2.acval cv.name A natZeroName
          (Level.substFn φ [] []))
        ∈ˢ interp V ρ (acvalWith mp.base2.acval cv.name A natName
          (Level.substFn φ [] [])) ∧
      interp V ρ (acvalWith mp.base2.acval cv.name A natSuccName
          (Level.substFn φ [] []))
        ∈ˢ piR 1 (interp V ρ (acvalWith mp.base2.acval cv.name A
            natName (Level.substFn φ [] [])))
          (fun _ => interp V ρ (acvalWith mp.base2.acval cv.name A
            natName (Level.substFn φ [] [])))
    have hgold : Ix.Kernel.natLitSupported env = true :=
      natLitSupported_cons_back
        ⟨(fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)),
          (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))⟩ hg
    have hstored : ∀ n0, (env.find? n0).isSome = true →
        n0 ≠ cv.name := by
      intro n0 hs hh
      rw [hh, hfresh] at hs
      exact nomatch hs
    have hz : (env.find? natZeroName).isSome = true := by
      have hgg := hgold
      simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hgg
      obtain ⟨⟨-, hz0⟩, -⟩ := hgg
      revert hz0; cases env.find? natZeroName <;> simp [natZeroOk]
    have hsc : (env.find? natSuccName).isSome = true := by
      have hgg := hgold
      simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hgg
      obtain ⟨-, hs0⟩ := hgg
      revert hs0; cases env.find? natSuccName <;> simp [natSuccOk]
    have hn : (env.find? natName).isSome = true := by
      have hgg := hgold
      simp only [Ix.Kernel.natLitSupported, Bool.and_eq_true] at hgg
      obtain ⟨⟨hn0, -⟩, -⟩ := hgg
      revert hn0; cases env.find? natName <;> simp [natIndOk]
    have e1 : acvalWith mp.base2.acval cv.name A natZeroName
        = mp.base2.acval natZeroName :=
      acvalWith_ne (hstored _ hz)
    have e2 : acvalWith mp.base2.acval cv.name A natSuccName
        = mp.base2.acval natSuccName :=
      acvalWith_ne (hstored _ hsc)
    have e3 : acvalWith mp.base2.acval cv.name A natName
        = mp.base2.acval natName :=
      acvalWith_ne (hstored _ hn)
    have := mp.nat_heads φ hgold ρ
    simpa only [e1, e2, e3] using this
  · -- `nat_ops` at the extension: the operation's own install goes
    -- through the run-certificate conversion; any other definition
    -- preserves the stored entries
    intro φ
    by_cases hno : Ix.Kernel.natOpNames.contains cv.name = true
    · -- the install
      obtain ⟨hg2, hdeps₂, hruns⟩ := hnatc hno
      have hcmem : cv.name ∈ Ix.Kernel.natOpNames :=
        List.contains_iff_mem.mp hno
      -- the self entry of the dependency check: level-mono + pinned
      have hself : cv.name ∈ Ix.Kernel.natOpDeps cv.name := by
        have h7 := hcmem
        simp only [Ix.Kernel.natOpNames, List.mem_cons,
          List.not_mem_nil, or_false] at h7
        rcases h7 with h | h | h | h | h | h | h <;> rw [h] <;> (cases md <;> decide)
      have hd := List.all_eq_true.mp hdeps₂ cv.name (by simpa using hself)
      unfold Ix.Kernel.natOpStoredOk at hd
      rw [show (⟨ConstantInfo.defnInfo ⟨cv.name, cv.levelParams, type'⟩
            value' hint :: env.consts⟩ : Env md).find? cv.name
          = some (.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value'
            hint) from by
        rw [Ix.Kernel.Env.find?_cons]; exact if_pos rfl] at hd
      simp only [Bool.and_eq_true] at hd
      have hlpcv : cv.levelParams = [] := by
        simpa [List.isEmpty_iff] using hd.1
      have hpin : Ix.Kernel.natOpTyPinned
          (⟨ConstantInfo.defnInfo ⟨cv.name, cv.levelParams, type'⟩
            value' hint :: env.consts⟩ : Env md) cv.name type' = true :=
        hd.2
      have hsE : Ix.Kernel.natLitSupported env = true :=
        natLitSupported_cons_back
          ⟨(fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)),
            (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))⟩
          (Ix.Kernel.natOpGuard_deps hg2).1
      have hTok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
          WellDenotedV V ρ (Ta ψ) := fun ψ ρ => by
        obtain ⟨sta, hsta, hT1, -, -⟩ := hrowsT ψ
        exact hT1 ρ (Sat_nil V ρ)
      have hA2 : ∀ ψ, denoteMeta mp.base2.acval env ψ 2 value'
          = some (A ψ) := fun ψ =>
        denoteMeta_depth_of_closed mp.base2.acval_closed hvf'
          (hAclosed ψ) (hA ψ) 2
      obtain ⟨hSelfBin, hSelfUn⟩ := natSelfHead_install (φ := φ) mp
        hcmem hfresh hpin hsE hTa hTok hA2
        (fun ψ ρ => ⟨hAok ψ ρ, hAvalid ψ ρ⟩) hmemA
      exact natOps_install mp ((hclaims φ).2.2.1) (mp.nat_ops φ)
        hcmem hfresh hlpcv hsE hg2 hdeps₂ hruns hA hAclosed hvf' hbv'
        hSelfBin hSelfUn _ rfl
    · exact natOps_cons_fresh mp (mp.nat_ops φ)
        (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
        (A := A) hfresh (hntc := fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
        (Or.inr (fun hm => hno (List.contains_iff_mem.mpr hm))) _ rfl
  · -- `div_mod` at the extension: a WF operation's own install goes
    -- through the certificate conversion; any other definition
    -- preserves the stored entries
    intro φ
    by_cases hno : Ix.Kernel.natDivModNames.contains cv.name = true
    · obtain ⟨hgenv, _, -, hcerts⟩ := hdmc hno
      exact divMod_install mp (mp.div_mod φ) mp.eq_law
        (fun {d} {e} {t} hrun hw hb hL =>
          hJ.accepted φ hrun hw hb hL)
        hJ.toJudgeFrames (hJ.frame φ) (hreads φ) ((hclaims φ).2.2.2) ((hclaims φ).2.2.1)
        (List.contains_iff_mem.mp hno) hfresh hgenv hcerts
        hA hAclosed hvf' hbv'
        hTa (fun ψ ρ => by
          obtain ⟨sta, hsta, hT1, -, -⟩ := hrowsT ψ
          exact hT1 ρ (Sat_nil V ρ))
        (fun ψ ρ => ⟨hAok ψ ρ, hAvalid ψ ρ⟩) hmemA _ rfl
    · exact divMod_cons_fresh (mp.div_mod φ)
        (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
        (A := A) hfresh
        (Or.inr (fun hm => hno (List.contains_iff_mem.mpr hm))) _ rfl
  · -- `eq_law` at the extension: a definition is not an inductive
    exact eqLaw_cons_valueKind mp.eq_law
      (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
      (A := A) (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `caps_ok` at the extension: a value-kind cons is neither a
    -- former, nor a capability constructor, nor a projection function,
    -- so no stored family can be completed here
    exact capsOk_cons_fresh mp mp.caps_ok
      (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `rec_rules` at the extension: a value-kind cons is neither a
    -- recursor nor a constructor, so no stored rule moves
    exact fun φ => recRules_cons_fresh mp
      (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ
  · -- `tower_ok`: a value-kind cons is never a
    -- tower entry
    exact fun φ => towerOk_cons_fresh mp
      (c₀ := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ

/-- `harvestDefnJC` without the coverage. -/
theorem harvestDefnJ {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    {env₂ : Env md}
    (hR : DeclDefnRunJ J env cv value hint env₂) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ :=
  (harvestDefnJC mp hJ hR).imp fun _ h => h.1

/-- The kernel's `defn` harvest: `harvestDefnJ` at the fold's runs (the
certificate run read as `DivModCertsJ`, `declDefnRun_runJ`). -/
theorem harvestDefn (hμ : μ.verifiedChecks = true)
    (mp : EnvModelM V μ env)
    {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    {env₂ : Env md}
    (hR : DeclDefnRun μ F env cv value hint env₂) :
    Nonempty (EnvModelM V μ env₂) :=
  let ⟨mp₂, _⟩ := harvestDefnJ mp (judgeSound_runJ hμ mp F) (declDefnRun_runJ hR)
  ⟨mp₂⟩

/-! ## The `thm` mirror

`harvestThm` is `harvestDefn` at `DeclThmR`/`declThmS`, and the
mirror is exact: the same two front doors (`ConstantValR`,
`ValueFrontR`), the same leaf (the
value's `denoteMeta` reading), the same claims, the same crossing.  The
three deltas are all shape:

* the stored kind is `.thmInfo cvA value'` — no `hint`, and the v1
  step is `declThmS`, which takes **no** `DivModPinS` (a theorem has
  neither the structural-`Nat` nor the div/mod pin clause, so the
  harvest sheds `hdm` too);
* there is no erasure link to read: a theorem is opaque to reduction
  (`unfoldDefinition` has no `thmInfo` arm — anticipating
  https://github.com/leanprover/lean4/pull/14896), so the invariant
  keeps no equation between the value and the leaf, and `hvalReads`
  is vacuous (its one arm is a `defnInfo`).  The value is still read
  once, here: the leaf `A` is its reading, and `hmemA` is what makes
  the constant an inhabitant of its statement.

`DeclThmR`'s two extra conjuncts (H1's prop-check run triple and the
semantic `.sort 0` front) are **not spent**: the type's P reading and
its grading come from `ConstantValR`'s own run, exactly as in the
species, and the P invariant stores no is-a-proposition field.  They
are destructured away with `-`. -/
theorem harvestThmJ {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {value type' value' : Expr md}
    (hcv : ConstantValRunJ J env cv type') (hvfr : ValueFrontRunJ J env cv value type' value') :
    ∃ (A : (LevelParam → Nat) → AnnotTerm)
      (mp₂ : EnvModelM V μ
        ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value') :: env.consts⟩),
      mp₂.base2.acval = acvalWith mp.base2.acval cv.name A ∧
      ∀ ψ, denoteMeta mp.base2.acval env ψ 0 value' = some (A ψ) := by
  obtain ⟨hfind, hnres, hpshape, hnd, hlbt, hitf, hann, htp, htr,
    hrunT⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, hvp, hvr, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  obtain ⟨htf', hbt'⟩ := hJ.annot_syntax hann hitf hlbt
  obtain ⟨hvf', hbv'⟩ := hJ.annot_syntax hannv hvhf hvlb
  have hfresh : env.find? cv.name = none :=
    Option.isNone_iff_eq_none.mp hfind
  -- the scoping packages of the primed forms
  have hwv : Expr.WScoped 0 value' := Expr.WScoped.of_not_hasFvar hvf'
  have hLv : Expr.LeavesBounded value' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlv : value'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf'
  have hwt : Expr.WScoped 0 type' := Expr.WScoped.of_not_hasFvar htf'
  have hLt : Expr.LeavesBounded type' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlt : type'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'
  -- the leaf: the value's reading, per assignment
  have hAex : ∀ ψ : LevelParam → Nat,
      ∃ va, denoteMeta mp.base2.acval env ψ 0 value' = some va := by
    intro ψ
    exact hJ.accepted ψ hvrun hwv hbv' hLv
  let A : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 value').getD default
  have hA : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 value' = some (A ψ) := by
    intro ψ
    obtain ⟨va, hva⟩ := hAex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 value').getD default)
    simp [hva]
  -- the type's reading, per assignment
  obtain ⟨stype, u, hst, hens⟩ := hrunT
  have hTex : ∀ ψ : LevelParam → Nat,
      ∃ ta, denoteMeta mp.base2.acval env ψ 0 type' = some ta := by
    intro ψ
    exact hJ.accepted ψ hst hwt hbt' hLt
  let Ta : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 type').getD default
  have hTa : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 type' = some (Ta ψ) := by
    intro ψ
    obtain ⟨ta, hta⟩ := hTex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 type').getD default)
    simp [hta]
  -- the claims and the reads, per assignment
  have hclaims : ∀ ψ, True ∧ True ∧ DefEqClaimJ J mp.base2 ψ ∧ InferClaimJ J mp.base2 ψ :=
    fun ψ => ⟨trivial, trivial, hJ.defeq ψ, hJ.infer ψ⟩
  have hreads : ∀ ψ, InferReadsJ J mp.base2 ψ := hJ.reads
  -- the value's rows: gradings and the membership at its own type
  have hrowsV : ∀ ψ : LevelParam → Nat, ∃ vta,
      denoteMeta mp.base2.acval env ψ 0 vtype = some vta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (A ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ vta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (A ψ) ∈ˢ interp V ρ vta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨vta, hvta⟩ :=
      hreads ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv)
        (hA ψ)
    exact ⟨vta, hvta, ihi hvrun hwv hbv' hLv (CtxOk.nil hnlv)
      (hA ψ) hvta⟩
  -- the type's rows: its own grading as a subject
  have hrowsT : ∀ ψ : LevelParam → Nat, ∃ sta,
      denoteMeta mp.base2.acval env ψ 0 stype = some sta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (Ta ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ sta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (Ta ψ) ∈ˢ interp V ρ sta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨sta, hsta⟩ :=
      hreads ψ hst hwt hbt' hLt (CtxOk.nil hnlt)
        (hTa ψ)
    exact ⟨sta, hsta, ihi hst hwt hbt' hLt (CtxOk.nil hnlt)
      (hTa ψ) hsta⟩
  -- the leaf laws
  have hAclosed : ∀ (ψ : LevelParam → Nat) (k : Nat),
      (A ψ).liftN 1 k = A ψ := fun ψ k =>
    denoteMeta_closed mp.base2.acval_erase mp.base2.cval_closed
      hvf' hbv' (hA ψ) 1 k
  have hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cv.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂ := by
    intro ψ₁ ψ₂ hψ
    have := denoteMeta_params_ext mp.base2 hψ 0 value' hvp
    rw [hA ψ₁, hA ψ₂] at this
    exact Option.some.inj this
  have hAok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      WellDenoted V ρ (A ψ) := by
    intro ψ ρ
    obtain ⟨vta, hvta, hrE, -, -⟩ := hrowsV ψ
    exact (hrE ρ (Sat_nil V ρ)).1
  have hAvalid : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      AnnotValid V ρ (A ψ) := by
    intro ψ ρ
    obtain ⟨vta, hvta, hrE, -, -⟩ := hrowsV ψ
    exact (hrE ρ (Sat_nil V ρ)).2
  -- the membership at the declared type, across the defeq run
  have hmemA : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      interp V ρ (A ψ) ∈ˢ interp V ρ (Ta ψ) := by
    intro ψ ρ
    obtain ⟨-, -, ihd, ihi⟩ := hclaims ψ
    obtain ⟨vta, hvta, hrE, hrT, hrM⟩ := hrowsV ψ
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    -- vtype's scoping package
    have hwvt : Expr.WScoped 0 vtype :=
      (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).1
    have hbvt : vtype.looseBVarsBounded 0 = true :=
      (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).2.1
    have hnlvt : vtype.fvarLeaves = [] := by
      have hsub := (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).2.2
      cases hh : vtype.fvarLeaves with
      | nil => rfl
      | cons l ls =>
        have := hsub l (by rw [hh]; exact List.mem_cons_self ..)
        rw [hnlv] at this
        exact absurd this (List.not_mem_nil)
    have hLvt : Expr.LeavesBounded vtype := fun l hl => by
      rw [hnlvt] at hl
      exact absurd hl (List.not_mem_nil)
    have heq := ihd hvde hwvt hbvt hLvt hwt hbt' hLt
      (CtxOk.nil hnlvt) (CtxOk.nil hnlt) hvta (hTa ψ)
      hrT htE ρ (Sat_nil V ρ)
    rw [← heq]
    exact hrM ρ (Sat_nil V ρ)
  -- the transfer to the extension
  have hcbT : ConstsBound env type' := constsBound_of_constsResolve _ htr
  have hcbV : ConstsBound env value' := constsBound_of_constsResolve _ hvr
  have hcomp : ∀ (ψ : LevelParam → Nat) (e : Expr md), ConstsBound env e →
      ∀ {ea : AnnotTerm}, denoteMeta mp.base2.acval env ψ 0 e = some ea →
      denoteMeta (acvalWith mp.base2.acval cv.name A)
          ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value') ::
            env.consts⟩ ψ 0 e = some ea :=
    fun ψ e hcb {ea} h =>
      denoteMeta_cons_fresh_mono
        (acval := mp.base2.acval)
        (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
        (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
        ψ 0 e hcb h
  -- assemble
  refine leafWith (declStep_preserves_of_cons mp
    (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
    (A := A) hfresh
    (ConsHead.ofFresh
      (EnvWF.cons mp.base2.wf ⟨htf', htp,
        Expr.constsResolve_mono htr, hbt',
        (fun _ _ _ heq => nomatch heq),
        (fun _ _ _ _ heq => nomatch heq),
        (fun _ heq => nomatch heq),
      (fun _ _ heq => nomatch heq)⟩)
      (fun ψ => denote_closed mp.base2.cval_closed hvf' hbv'
        (denoteMeta_erase mp.base2.acval_erase 0 value' (hA ψ)))
      hnres (fun _ heq => nomatch heq)
      (fun _ _ _ _ heq => nomatch heq)) hAclosed
    hAparams hAok hAvalid ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hA
  · -- `htyReads`
    intro ψ
    show ∃ ta, denoteMeta (acvalWith mp.base2.acval cv.name A)
      ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value') ::
        env.consts⟩ ψ 0 type' = some ta
    exact ⟨Ta ψ, hcomp ψ type' hcbT (hTa ψ)⟩
  · -- `htyOk`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value') ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    exact htE ρ (Sat_nil V ρ)
  · -- `hmemNew`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value') ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    exact hmemA ψ ρ
  · -- `hvalReads`: vacuous — a theorem is opaque to reduction, so the
    -- invariant asks for no reading of its value at its leaf
    intro ψ cv2 value2 hmem
    obtain ⟨_, hdt⟩ := hmem
    exact nomatch hdt
  · -- `nat_heads` at the extension, from the guard agreement
    exact fun φ => natHeads_cons_fresh mp
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value')) (A := A)
      hfresh ⟨(fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)),
          (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))⟩
      _ rfl φ
  · -- `nat_ops` at the extension: a theorem is not a definition
    exact fun φ => natOps_cons_fresh mp (mp.nat_ops φ)
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value')) (A := A)
      hfresh (hntc := fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (Or.inl (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))) _ rfl
  · -- `div_mod`/`eq_law` at the extension: a theorem is neither a
    -- definition nor an inductive
    exact fun φ => divMod_cons_fresh (mp.div_mod φ)
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
      (A := A) hfresh
      (Or.inl (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))) _ rfl
  · exact eqLaw_cons_valueKind mp.eq_law
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
      (A := A) (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `caps_ok` at the extension: a value-kind cons is neither a
    -- former, nor a capability constructor, nor a projection function,
    -- so no stored family can be completed here
    exact capsOk_cons_fresh mp mp.caps_ok
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `rec_rules` at the extension: a value-kind cons is neither a
    -- recursor nor a constructor, so no stored rule moves
    exact fun φ => recRules_cons_fresh mp
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ
  · -- `tower_ok`: a value-kind cons is never a
    -- tower entry
    exact fun φ => towerOk_cons_fresh mp
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value'))
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ

/-- The kernel's `thm` harvest: `harvestThmJ` at the fold's runs (the record's
raw value stored, `runJ`'s `thmValue`). -/
theorem harvestThm (hμ : μ.verifiedChecks = true)
    (mp : EnvModelM V μ env)
    {cv : ConstantVal md} {value : Expr md} {env₂ : Env md}
    (hR : DeclThmRun μ F env cv value env₂) :
    Nonempty (EnvModelM V μ env₂) := by
  obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hR
  obtain ⟨_, mp₂, _⟩ := harvestThmJ mp (judgeSound_runJ hμ mp F) hcv hvfr
  exact ⟨mp₂⟩

/-! ## The `axiom` kind

`harvestAxiom` is not a mirror of the species but of
`declStep2M_of_axiom` (`Step2Cons.lean`) at the P fields: **an axiom
has no value**, so the leaf is not a reading of anything the harvest
can see, and the constructive v1 step (`declAxiomExtS` /
`declAxiomLeafExtS`, `Install/Axiom.lean`) produces its leaf from the
pinned families' bespoke keys (`StdAxiomKeyS`, `trustCompilerKeyS`,
`ofReduceKeyS`).  So the leaf and its facts arrive as **premises** —
that is the pin tier's bill, and it is a real bill, not a conditional
form: `declAxiomLeafExtS` already yields `hbase`, `hag`, an `A`,
`hAerase` and `hAok` constructively; what P adds to that list is
`hAclosed`, `hAparams`, `hAvalid` and the interp membership `hmemA`.

What the harvest still does for free, and why the wrapper is worth
having: the *type* side is harvested exactly as in the species — the
type's P reading and its grading come from `ConstantValR`'s own
`inferType` run through `accepted_reads` and `checkSoundAt` — the
crossing to the extension is `denoteMeta_cons_fresh`, `hvalReads`'s two
arms are both `nomatch` (an axiom is neither a `def` nor a `thm`), and
`nat_heads` comes from the routed guard agreement plus freshness.
`hmemA` is stated at the **prefix** reading, which is where the pin
tier works; the wrapper crosses it.

`DeclAxiomR`'s fourth branch — the tolerated skip — needs none of
this: it stores nothing (`env₂ = env`), so its P invariant is `mp`
itself. -/
/-- **The axiom harvest** (see the section docstring).  The carrier keeps the
input's recorded blocks, and coverage crosses the cons. -/
theorem harvestAxiomJC {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {type' : Expr md} {A : (LevelParam → Nat) → AnnotTerm}
    (hcv : ConstantValRunJ J env cv type')
    (hAvclosed : ∀ ψ : LevelParam → Nat, Term.Closed ((A ψ).erase))
    (hAclosed : ∀ (ψ : LevelParam → Nat) (k : Nat), (A ψ).liftN 1 k = A ψ)
    (hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cv.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂)
    (hAok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), WellDenoted V ρ (A ψ))
    (hAvalid : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      AnnotValid V ρ (A ψ))
    (hmemA : ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ 0 type' = some ta →
      ∀ ρ : Nat → V, interp V ρ (A ψ) ∈ˢ interp V ρ ta) :
    ∃ mp₂ : EnvModelM V μ ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩,
      ModelExt mp mp₂ ∧
      (LfpCover mp [] → LfpCover mp₂ []) := by
  obtain ⟨hfind, hnres, hpshape, hnd, hlbt, hitf, hann, htp, htr,
    hrunT⟩ := hcv
  obtain ⟨htf', hbt'⟩ := hJ.annot_syntax hann hitf hlbt
  have hfresh : env.find? cv.name = none :=
    Option.isNone_iff_eq_none.mp hfind
  -- the type's scoping package
  have hwt : Expr.WScoped 0 type' := Expr.WScoped.of_not_hasFvar htf'
  have hLt : Expr.LeavesBounded type' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlt : type'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'
  -- the type's reading, per assignment
  obtain ⟨stype, u, hst, hens⟩ := hrunT
  have hTex : ∀ ψ : LevelParam → Nat,
      ∃ ta, denoteMeta mp.base2.acval env ψ 0 type' = some ta := by
    intro ψ
    exact hJ.accepted ψ hst hwt hbt' hLt
  let Ta : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 type').getD default
  have hTa : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 type' = some (Ta ψ) := by
    intro ψ
    obtain ⟨ta, hta⟩ := hTex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 type').getD default)
    simp [hta]
  -- the claims and the reads, per assignment
  have hclaims : ∀ ψ, True ∧ True ∧ DefEqClaimJ J mp.base2 ψ ∧ InferClaimJ J mp.base2 ψ :=
    fun ψ => ⟨trivial, trivial, hJ.defeq ψ, hJ.infer ψ⟩
  have hreads : ∀ ψ, InferReadsJ J mp.base2 ψ := hJ.reads
  -- the type's rows: its own grading as a subject
  have hrowsT : ∀ ψ : LevelParam → Nat, ∃ sta,
      denoteMeta mp.base2.acval env ψ 0 stype = some sta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (Ta ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ sta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (Ta ψ) ∈ˢ interp V ρ sta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨sta, hsta⟩ :=
      hreads ψ hst hwt hbt' hLt (CtxOk.nil hnlt)
        (hTa ψ)
    exact ⟨sta, hsta, ihi hst hwt hbt' hLt (CtxOk.nil hnlt)
      (hTa ψ) hsta⟩
  -- the transfer to the extension
  have hcbT : ConstsBound env type' := constsBound_of_constsResolve _ htr
  have hcomp : ∀ (ψ : LevelParam → Nat) (e : Expr md), ConstsBound env e →
      ∀ {ea : AnnotTerm}, denoteMeta mp.base2.acval env ψ 0 e = some ea →
      denoteMeta (acvalWith mp.base2.acval cv.name A)
          ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
            env.consts⟩ ψ 0 e = some ea :=
    fun ψ e hcb {ea} h =>
      denoteMeta_cons_fresh_mono
        (acval := mp.base2.acval)
        (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
        (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
        ψ 0 e hcb h
  -- assemble
  refine plainExtCover mp (declStep_preserves_of_cons mp
    (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
    (A := A) hfresh
    (ConsHead.ofFresh
      (EnvWF.cons mp.base2.wf ⟨htf', htp,
        Expr.constsResolve_mono htr, hbt',
        (fun _ _ _ heq => nomatch heq),
        (fun _ _ _ _ heq => nomatch heq),
        (fun _ heq => nomatch heq),
      (fun _ _ heq => nomatch heq)⟩)
      hAvclosed hnres (fun _ heq => nomatch heq)
      (fun _ _ _ _ heq => nomatch heq))
    hAclosed
    hAparams hAok hAvalid ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hfresh
  · -- `htyReads`
    intro ψ
    show ∃ ta, denoteMeta (acvalWith mp.base2.acval cv.name A)
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
        env.consts⟩ ψ 0 type' = some ta
    exact ⟨Ta ψ, hcomp ψ type' hcbT (hTa ψ)⟩
  · -- `htyOk`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    exact htE ρ (Sat_nil V ρ)
  · -- `hmemNew`: the pin tier's membership, crossed
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    exact hmemA ψ (Ta ψ) (hTa ψ) ρ
  · -- `hvalReads`: an axiom is neither a `def` nor a `thm`
    intro ψ cv2 value2 hmem
    obtain ⟨_, hdt⟩ := hmem
    exact nomatch hdt
  · -- `nat_heads` at the extension, from the guard agreement
    exact fun φ => natHeads_cons_fresh mp
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) (A := A)
      hfresh ⟨(fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)),
          (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))⟩
      _ rfl φ
  · -- `nat_ops` at the extension: an axiom is not a definition
    exact fun φ => natOps_cons_fresh mp (mp.nat_ops φ)
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) (A := A)
      hfresh (hntc := fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (Or.inl (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))) _ rfl
  · -- `div_mod`/`eq_law` at the extension: an axiom is neither
    exact fun φ => divMod_cons_fresh (mp.div_mod φ)
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh
      (Or.inl (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))) _ rfl
  · exact eqLaw_cons_valueKind mp.eq_law
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `caps_ok` at the extension: a value-kind cons is neither a
    -- former, nor a capability constructor, nor a projection function,
    -- so no stored family can be completed here
    exact capsOk_cons_fresh mp mp.caps_ok
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `rec_rules` at the extension: a value-kind cons is neither a
    -- recursor nor a constructor, so no stored rule moves
    exact fun φ => recRules_cons_fresh mp
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ
  · -- `tower_ok`: a value-kind cons is never a
    -- tower entry
    exact fun φ => towerOk_cons_fresh mp
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ

/-- `harvestAxiomJC` without the coverage. -/
theorem harvestAxiomJ {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {type' : Expr md} {A : (LevelParam → Nat) → AnnotTerm}
    (hcv : ConstantValRunJ J env cv type')
    (hAvclosed : ∀ ψ : LevelParam → Nat, Term.Closed ((A ψ).erase))
    (hAclosed : ∀ (ψ : LevelParam → Nat) (k : Nat), (A ψ).liftN 1 k = A ψ)
    (hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cv.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂)
    (hAok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), WellDenoted V ρ (A ψ))
    (hAvalid : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      AnnotValid V ρ (A ψ))
    (hmemA : ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ 0 type' = some ta →
      ∀ ρ : Nat → V, interp V ρ (A ψ) ∈ˢ interp V ρ ta) :
    ∃ mp₂ : EnvModelM V μ ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩,
      ModelExt mp mp₂ :=
  (harvestAxiomJC mp hJ hcv hAvclosed hAclosed hAparams hAok hAvalid hmemA).imp
    fun _ h => h.1

/-- The kernel's axiom harvest: `harvestAxiomJ` at the fold's runs. -/
theorem harvestAxiom (hμ : μ.verifiedChecks = true)
    (mp : EnvModelM V μ env)
    {cv : ConstantVal md} {type' : Expr md} {A : (LevelParam → Nat) → AnnotTerm}
    (hcv : ConstantValRun μ F env cv type')
    (hAvclosed : ∀ ψ : LevelParam → Nat, Term.Closed ((A ψ).erase))
    (hAclosed : ∀ (ψ : LevelParam → Nat) (k : Nat), (A ψ).liftN 1 k = A ψ)
    (hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cv.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂)
    (hAok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), WellDenoted V ρ (A ψ))
    (hAvalid : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      AnnotValid V ρ (A ψ))
    (hmemA : ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ 0 type' = some ta →
      ∀ ρ : Nat → V, interp V ρ (A ψ) ∈ˢ interp V ρ ta) :
    Nonempty (EnvModelM V μ
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩) :=
  let ⟨mp₂, _⟩ :=
    harvestAxiomJ mp (judgeSound_runJ hμ mp F) hcv hAvclosed hAclosed hAparams hAok hAvalid hmemA
  ⟨mp₂⟩

/-! ## The `opaque` kind (using the exposed leaf equation)

`extendValueS` exposes the leaf equation (`declOpaqueS` carries it with
the annotate link), and the harvest reads the erasure link directly off
that exposed equation — no `denote_install`, no `defn_eq`/`thm_ok`
detour. -/

/-- **The `opaque` harvest over a judgement package**: the proof
below, with every run read through `JudgeSound`. `harvestOpaque` is its kernel
instance; the rules tier's derivations give another.
The carrier keeps the input's recorded blocks, and coverage crosses the cons. -/
theorem harvestOpaqueJC {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {value : Expr md} {env₂ : Env md}
    (hR : DeclOpaqueRunJ J env cv value env₂) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ ∧
      (LfpCover mp [] → LfpCover mp₂ []) := by
  obtain ⟨type', value', hcv, hvfr, rfl⟩ := hR
  obtain ⟨hfind, hnres, hpshape, hnd, hlbt, hitf, hann, htp, htr,
    hrunT⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, hvp, hvr, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  obtain ⟨htf', hbt'⟩ := hJ.annot_syntax hann hitf hlbt
  obtain ⟨hvf', hbv'⟩ := hJ.annot_syntax hannv hvhf hvlb
  have hfresh : env.find? cv.name = none :=
    Option.isNone_iff_eq_none.mp hfind
  -- the scoping packages of the primed forms
  have hwv : Expr.WScoped 0 value' := Expr.WScoped.of_not_hasFvar hvf'
  have hLv : Expr.LeavesBounded value' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlv : value'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf'
  have hwt : Expr.WScoped 0 type' := Expr.WScoped.of_not_hasFvar htf'
  have hLt : Expr.LeavesBounded type' := fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'] at hl
    exact absurd hl (List.not_mem_nil)
  have hnlt : type'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'
  -- the leaf: the value's reading, per assignment
  have hAex : ∀ ψ : LevelParam → Nat,
      ∃ va, denoteMeta mp.base2.acval env ψ 0 value' = some va := by
    intro ψ
    exact hJ.accepted ψ hvrun hwv hbv' hLv
  let A : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 value').getD default
  have hA : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 value' = some (A ψ) := by
    intro ψ
    obtain ⟨va, hva⟩ := hAex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 value').getD default)
    simp [hva]
  -- the type's reading, per assignment
  obtain ⟨stype, u, hst, hens⟩ := hrunT
  have hTex : ∀ ψ : LevelParam → Nat,
      ∃ ta, denoteMeta mp.base2.acval env ψ 0 type' = some ta := by
    intro ψ
    exact hJ.accepted ψ hst hwt hbt' hLt
  let Ta : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => (denoteMeta mp.base2.acval env ψ 0 type').getD default
  have hTa : ∀ ψ : LevelParam → Nat,
      denoteMeta mp.base2.acval env ψ 0 type' = some (Ta ψ) := by
    intro ψ
    obtain ⟨ta, hta⟩ := hTex ψ
    show _ = some ((denoteMeta mp.base2.acval env ψ 0 type').getD default)
    simp [hta]
  -- the claims and the reads, per assignment
  have hclaims : ∀ ψ, True ∧ True ∧ DefEqClaimJ J mp.base2 ψ ∧ InferClaimJ J mp.base2 ψ :=
    fun ψ => ⟨trivial, trivial, hJ.defeq ψ, hJ.infer ψ⟩
  have hreads : ∀ ψ, InferReadsJ J mp.base2 ψ := hJ.reads
  -- the value's rows: gradings and the membership at its own type
  have hrowsV : ∀ ψ : LevelParam → Nat, ∃ vta,
      denoteMeta mp.base2.acval env ψ 0 vtype = some vta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (A ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ vta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (A ψ) ∈ˢ interp V ρ vta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨vta, hvta⟩ :=
      hreads ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv)
        (hA ψ)
    exact ⟨vta, hvta, ihi hvrun hwv hbv' hLv (CtxOk.nil hnlv)
      (hA ψ) hvta⟩
  -- the type's rows: its own grading as a subject
  have hrowsT : ∀ ψ : LevelParam → Nat, ∃ sta,
      denoteMeta mp.base2.acval env ψ 0 stype = some sta ∧
      ((∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (Ta ψ)) ∧
        (∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ sta) ∧
        ∀ ρ : Nat → V, Sat V [] ρ →
          interp V ρ (Ta ψ) ∈ˢ interp V ρ sta) := by
    intro ψ
    obtain ⟨-, -, -, ihi⟩ := hclaims ψ
    obtain ⟨sta, hsta⟩ :=
      hreads ψ hst hwt hbt' hLt (CtxOk.nil hnlt)
        (hTa ψ)
    exact ⟨sta, hsta, ihi hst hwt hbt' hLt (CtxOk.nil hnlt)
      (hTa ψ) hsta⟩
  -- the leaf laws
  have hAclosed : ∀ (ψ : LevelParam → Nat) (k : Nat),
      (A ψ).liftN 1 k = A ψ := fun ψ k =>
    denoteMeta_closed mp.base2.acval_erase mp.base2.cval_closed
      hvf' hbv' (hA ψ) 1 k
  have hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cv.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂ := by
    intro ψ₁ ψ₂ hψ
    have := denoteMeta_params_ext mp.base2 hψ 0 value' hvp
    rw [hA ψ₁, hA ψ₂] at this
    exact Option.some.inj this
  have hAok : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      WellDenoted V ρ (A ψ) := by
    intro ψ ρ
    obtain ⟨vta, hvta, hrE, -, -⟩ := hrowsV ψ
    exact (hrE ρ (Sat_nil V ρ)).1
  have hAvalid : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      AnnotValid V ρ (A ψ) := by
    intro ψ ρ
    obtain ⟨vta, hvta, hrE, -, -⟩ := hrowsV ψ
    exact (hrE ρ (Sat_nil V ρ)).2
  -- the membership at the declared type, across the defeq run
  have hmemA : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      interp V ρ (A ψ) ∈ˢ interp V ρ (Ta ψ) := by
    intro ψ ρ
    obtain ⟨-, -, ihd, ihi⟩ := hclaims ψ
    obtain ⟨vta, hvta, hrE, hrT, hrM⟩ := hrowsV ψ
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    -- vtype's scoping package
    have hwvt : Expr.WScoped 0 vtype :=
      (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).1
    have hbvt : vtype.looseBVarsBounded 0 = true :=
      (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).2.1
    have hnlvt : vtype.fvarLeaves = [] := by
      have hsub := (hJ.frame ψ hvrun hwv hbv' hLv (CtxOk.nil hnlv) (hA ψ)).2.2
      cases hh : vtype.fvarLeaves with
      | nil => rfl
      | cons l ls =>
        have := hsub l (by rw [hh]; exact List.mem_cons_self ..)
        rw [hnlv] at this
        exact absurd this (List.not_mem_nil)
    have hLvt : Expr.LeavesBounded vtype := fun l hl => by
      rw [hnlvt] at hl
      exact absurd hl (List.not_mem_nil)
    have heq := ihd hvde hwvt hbvt hLvt hwt hbt' hLt
      (CtxOk.nil hnlvt) (CtxOk.nil hnlt) hvta (hTa ψ)
      hrT htE ρ (Sat_nil V ρ)
    rw [← heq]
    exact hrM ρ (Sat_nil V ρ)
  -- the transfer to the extension
  have hcbT : ConstsBound env type' := constsBound_of_constsResolve _ htr
  have hcbV : ConstsBound env value' := constsBound_of_constsResolve _ hvr
  have hcomp : ∀ (ψ : LevelParam → Nat) (e : Expr md), ConstsBound env e →
      ∀ {ea : AnnotTerm}, denoteMeta mp.base2.acval env ψ 0 e = some ea →
      denoteMeta (acvalWith mp.base2.acval cv.name A)
          ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
            env.consts⟩ ψ 0 e = some ea :=
    fun ψ e hcb {ea} h =>
      denoteMeta_cons_fresh_mono
        (acval := mp.base2.acval)
        (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
        (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
        ψ 0 e hcb h
  -- assemble
  refine plainExtCover mp (declStep_preserves_of_cons mp
    (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
    (A := A) hfresh
    (ConsHead.ofFresh
      (EnvWF.cons mp.base2.wf ⟨htf', htp,
        Expr.constsResolve_mono htr, hbt',
        (fun _ _ _ heq => nomatch heq),
        (fun _ _ _ _ heq => nomatch heq),
        (fun _ heq => nomatch heq),
      (fun _ _ heq => nomatch heq)⟩)
      (fun ψ => denote_closed mp.base2.cval_closed hvf' hbv'
        (denoteMeta_erase mp.base2.acval_erase 0 value' (hA ψ)))
      hnres (fun _ heq => nomatch heq)
      (fun _ _ _ _ heq => nomatch heq))
    hAclosed
    hAparams hAok hAvalid ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hfresh
  · -- `htyReads`
    intro ψ
    show ∃ ta, denoteMeta (acvalWith mp.base2.acval cv.name A)
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
        env.consts⟩ ψ 0 type' = some ta
    exact ⟨Ta ψ, hcomp ψ type' hcbT (hTa ψ)⟩
  · -- `htyOk`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    obtain ⟨sta, hsta, htE, -, -⟩ := hrowsT ψ
    exact htE ρ (Sat_nil V ρ)
  · -- `hmemNew`
    intro ψ ta hta ρ
    replace hta : denoteMeta (acvalWith mp.base2.acval cv.name A)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ::
          env.consts⟩ ψ 0 type' = some ta := hta
    obtain rfl : ta = Ta ψ :=
      (Option.some.inj
        ((hcomp ψ type' hcbT (hTa ψ)).symm.trans hta)).symm
    exact hmemA ψ ρ
  · -- `hvalReads`: an opaque stores an axiom — both arms impossible
    intro ψ cv2 value2 hmem
    obtain ⟨_, hdt⟩ := hmem
    exact nomatch hdt
  · -- `nat_heads` at the extension, from the guard agreement
    exact fun φ => natHeads_cons_fresh mp
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) (A := A)
      hfresh ⟨(fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)),
          (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))⟩
      _ rfl φ
  · -- `nat_ops` at the extension: an opaque stores an axiom entry
    exact fun φ => natOps_cons_fresh mp (mp.nat_ops φ)
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) (A := A)
      hfresh (hntc := fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (Or.inl (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))) _ rfl
  · -- `div_mod`/`eq_law` at the extension: an opaque stores an axiom
    -- entry, which is neither a definition nor an inductive
    exact fun φ => divMod_cons_fresh (mp.div_mod φ)
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh
      (Or.inl (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))) _ rfl
  · exact eqLaw_cons_valueKind mp.eq_law
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `caps_ok` at the extension: a value-kind cons is neither a
    -- former, nor a capability constructor, nor a projection function,
    -- so no stored family can be completed here
    exact capsOk_cons_fresh mp mp.caps_ok
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl
  · -- `rec_rules` at the extension: a value-kind cons is neither a
    -- recursor nor a constructor, so no stored rule moves
    exact fun φ => recRules_cons_fresh mp
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ
  · -- `tower_ok`: a value-kind cons is never a
    -- tower entry
    exact fun φ => towerOk_cons_fresh mp
      (c₀ := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
      (A := A) hfresh (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
      (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) _ rfl φ

/-- `harvestOpaqueJC` without the coverage. -/
theorem harvestOpaqueJ {J : Judgements md}
    (mp : EnvModelM V μ env) (hJ : JudgeSound J mp.base2)
    {cv : ConstantVal md} {value : Expr md} {env₂ : Env md}
    (hR : DeclOpaqueRunJ J env cv value env₂) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt mp mp₂ :=
  (harvestOpaqueJC mp hJ hR).imp fun _ h => h.1

/-- The kernel's `opaque` harvest: `harvestOpaqueJ` at the fold's runs
(an inert compiler-trust opaque installs nothing and keeps the model). -/
theorem harvestOpaque (hμ : μ.verifiedChecks = true)
    (mp : EnvModelM V μ env)
    {cv : ConstantVal md} {value : Expr md} {env₂ : Env md}
    (hR : DeclOpaqueRun μ F env cv value env₂) :
    Nonempty (EnvModelM V μ env₂) := by
  rcases hR with ⟨-, rfl⟩ | hR
  · exact ⟨mp⟩
  · let ⟨mp₂, _⟩ := harvestOpaqueJ mp (judgeSound_runJ hμ mp F) hR
    exact ⟨mp₂⟩

end Ix.Kernel.Model
