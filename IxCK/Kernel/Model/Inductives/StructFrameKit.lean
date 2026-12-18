module

public import IxCK.Kernel.Model.Inductives.StructBits
public import IxCK.Kernel.Model.Inductives.StructCaps
public import IxCK.Kernel.Model.Inductives.StructRead
public import IxCK.Kernel.Model.Inductives.StructFrame
public import IxCK.Kernel.Model.Inductives.StructRows
public import IxCK.Kernel.Model.Inductives.StructTele
public import IxCK.Kernel.Model.Inductives.StructFrames
public import IxCK.Kernel.Model.Inductives.StructLaws
public import IxCK.Kernel.Model.Inductives.StructData
public import IxCK.Kernel.Model.Inductives.StructStageFormer
public import IxCK.Kernel.Model.Annot.BitInstall

public section

/-!
# Block library: a constructor's frames and the former's stage data

The single-constructor readings the block stages are built from: the
annotated Π-bits (`StructBits`), `CapsOk` across the member conses
(`StructCaps`), the stored types' readings (`StructRead`), the opened
frames, their rows and telescope walks (`StructFrame`, `StructRows`,
`StructTele`, `StructFrames`), fits (`StructLaws`) and the former's
stage data (`StructData`, `StructStageFormer`), re-exported under one
module, plus what the block route adds:

* `etaCtor_ne_of_closed`: a family whose capability constructor is
  stored in the prefix does not have a fresh head as that constructor;
* **the unmentioned leaf** (`denoteMeta_agree_of_readsAt`): a term
  whose looked-up names all satisfy `P` reads the same under any two
  leaf assignments that agree on `P`.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel (Env Expr Key Level LevelParam ConstantInfo ConstantVal IndCaps
  natLitSupported strLitSupported natZeroName natSuccName stringOfListName listNilName
  listConsName charName charOfNatName projChainKey)

variable {md : Ix.Kernel.Mode}

/-- A family whose capability constructor is stored in the prefix does
not have a fresh head as that constructor. -/
theorem etaCtor_ne_of_closed {env : Env md} {c₀ : ConstantInfo md} {caps' : IndCaps md}
    (hfresh : env.find? c₀.name = none)
    (h : ∃ C cvC', caps'.etaCtor = some C ∧
      env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields)) :
    caps'.etaCtor ≠ some c₀.name := by
  obtain ⟨C, cvC', hC, hfC'⟩ := h
  intro hh
  rw [hh] at hC
  cases hC
  rw [hfresh] at hfC'
  exact nomatch hfC'

/-! ## The unmentioned leaf -/

/-- **The names a reading of `e` looks up satisfy `P`**: its constants,
the projection-chain constant a stored projection entry past the first
two fields consults when it is stored,
and, at a literal the environment supports, the support constants the
literal's reading consults.  (`fvar` annotations are never read.) -/
@[expose] def Expr.ReadsAt (P : Key md → Prop) (env : Env md) : Expr md → Prop
  | .const n _ => P n
  | .app f a => Expr.ReadsAt P env f ∧ Expr.ReadsAt P env a
  | .lam ty b _ => Expr.ReadsAt P env ty ∧ Expr.ReadsAt P env b
  | .forallE ty b _ => Expr.ReadsAt P env ty ∧ Expr.ReadsAt P env b
  | .proj sn i e =>
      (∀ entry, env.findProj? sn i = some entry → ¬ entry.off ≤ 1 →
        (env.find? (projChainKey sn i)).isSome = true → P (projChainKey sn i)) ∧
        Expr.ReadsAt P env e
  | .lit (.natVal _) => natLitSupported env = true → P natZeroName ∧ P natSuccName
  | .lit (.strVal _) => strLitSupported env = true →
      P stringOfListName ∧ P listNilName ∧ P listConsName ∧ P charName ∧ P charOfNatName ∧
        P natZeroName ∧ P natSuccName
  | _ => True

/-- Opening at a variable keeps the looked-up names. -/
theorem Expr.ReadsAt.instantiate1 {P : Key md → Prop} {env : Env md} {v : Expr md}
    (hv : Expr.ReadsAt P env v) :
    ∀ (e : Expr md) (k : Nat), Expr.ReadsAt P env e →
      Expr.ReadsAt P env (e.instantiate1 v k) := by
  intro e
  induction e with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | app f a ihf iha => intro k h; exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b m iht ihb => intro k h; exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b m iht ihb => intro k h; exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | proj s i e ihe => intro k h; exact ⟨h.1, ihe k h.2⟩
  | letE => intro _ _; trivial
  | _ => intro _ h; exact h

/-- **A reading consults the leaves only at the names it looks up**: two
leaf assignments agreeing there read `e` alike (the two runs are `none`
together). -/
theorem denoteMeta_agree_of_readsAt
    {acval₁ acval₂ : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {φ : LevelParam → Nat}
    {P : Key md → Prop} (hag : ∀ n, P n → acval₁ n = acval₂ n) :
    ∀ (d : Nat) (e : Expr md), Expr.ReadsAt P env e →
      denoteMeta acval₁ env φ d e = denoteMeta acval₂ env φ d e := by
  intro d e
  induction d, e using denoteMeta.induct (env := env) with
  | case1 d u => intro _; rw [denoteMeta, denoteMeta]
  | case2 d idx ty => intro _; rw [denoteMeta, denoteMeta]
  | case3 d n us ci hf hlen =>
    intro hcr
    rw [denoteMeta, denoteMeta, hf]
    dsimp only
    rw [if_pos hlen, if_pos hlen, hag n hcr]
  | case4 d n us ci hf hlen =>
    intro _
    rw [denoteMeta, denoteMeta, hf]
    dsimp only
    rw [if_neg hlen, if_neg hlen]
  | case5 d n us hf => intro _; rw [denoteMeta, denoteMeta, hf]
  | case6 d ty body m ihty ihbody =>
    intro hcr
    rw [denoteMeta, denoteMeta, ihty hcr.1,
      ihbody (Expr.ReadsAt.instantiate1 (v := .fvar d ty) (by simp [Expr.ReadsAt]) _ 0 hcr.2)]
  | case7 d ty body m ihty ihbody =>
    intro hcr
    rw [denoteMeta, denoteMeta, ihty hcr.1,
      ihbody (Expr.ReadsAt.instantiate1 (v := .fvar d ty) (by simp [Expr.ReadsAt]) _ 0 hcr.2)]
  | case8 d f a ihf iha =>
    intro hcr
    rw [denoteMeta, denoteMeta, ihf hcr.1, iha hcr.2]
  | case9 d ty val body =>
    intro _
    rw [denoteMeta, denoteMeta]
  | case10 d sn i e ihe =>
    intro hcr
    rw [denoteMeta, denoteMeta, ihe hcr.2]
    cases denoteMeta acval₂ env φ d e with
    | none => rfl
    | some ea =>
      show (match env.findProj? sn i with
          | some entry => projNodeAV? acval₁ env sn i entry ea
          | none => AnnotTerm.projPair? i ea) =
        (match env.findProj? sn i with
          | some entry => projNodeAV? acval₂ env sn i entry ea
          | none => AnnotTerm.projPair? i ea)
      cases hfp : env.findProj? sn i with
      | none => rfl
      | some entry =>
        dsimp only
        unfold projNodeAV?
        split
        · rfl
        · rename_i hoff
          split
          · rename_i hs
            rw [hag _ (hcr.1 entry hfp hoff hs)]
          · rfl
  | case11 d n hsup =>
    intro hcr
    obtain ⟨hZ, hS⟩ := hcr hsup
    rw [denoteMeta, denoteMeta, if_pos hsup, if_pos hsup, hag natZeroName hZ,
      hag natSuccName hS]
  | case12 d n hsup =>
    intro _
    rw [denoteMeta, denoteMeta, if_neg hsup, if_neg hsup]
  | case13 d s hsup =>
    intro hcr
    obtain ⟨hO, hN, hC, hH, hF, hZ, hS⟩ := hcr hsup
    rw [denoteMeta, denoteMeta, if_pos hsup, if_pos hsup,
      hag stringOfListName hO, hag listNilName hN, hag listConsName hC,
      hag charName hH, hag charOfNatName hF, hag natZeroName hZ, hag natSuccName hS]
  | case14 d s hsup =>
    intro _
    rw [denoteMeta, denoteMeta, if_neg hsup, if_neg hsup]
  | case15 d x hs hfv hc hpi hlam happ hlet hproj hnat hstr =>
    intro _
    cases x with
    | bvar i => rw [denoteMeta.eq_def, denoteMeta.eq_def]
    | sort u => exact absurd rfl (hs u)
    | fvar i ty => exact absurd rfl (hfv i ty)
    | const n us => exact absurd rfl (hc n us)
    | forallE ty b m => exact absurd rfl (hpi ty b m)
    | lam ty b m => exact absurd rfl (hlam ty b m)
    | app f a => exact absurd rfl (happ f a)
    | letE ty v b _ => exact absurd rfl (hlet ty v b _)
    | proj sn i e => exact absurd rfl (hproj sn i e)
    | lit l =>
      cases l with
      | natVal n => exact absurd rfl (hnat n)
      | strVal s => exact absurd rfl (hstr s)

section Caps

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode} {env : Env md}

/-- **`CapsOk` at a block-member cons, at a block.**  `capsOk_cons_native`
with `hother` weakened to what a block can supply: every other stored
family's capability constructor is not this head, and the refutation may
use the family's storedness at the extension, so that a block's
still-pending members are refuted from the head's kind rather than from
closure. -/
theorem capsOk_cons_block (mp : EnvModelM V μ env)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm} {T : Key md}
    (hfresh : env.find? c₀.name = none)
    (hcross : ConsCrossEnv env c₀)
    (hpshape : c₀.name.isProjFnShape = false)
    (hkind : (∃ cvT caps, c₀ = .indInfo cvT caps ∧ c₀.name = T) ∨
      ∀ cv caps, c₀ ≠ .indInfo cv caps)
    (hother : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      env.find? T' = some (.indInfo cvT' caps') → T' ≠ T →
      Ix.Kernel.reservedBasisNames.contains T' = false →
      caps'.eta = true →
      Ix.Kernel.EtaFamilyStored ⟨c₀ :: env.consts⟩ T' caps' →
      caps'.etaCtor ≠ some c₀.name)
    (m₂ : EnvModel V ⟨c₀ :: env.consts⟩)
    (hac : m₂.acval = acvalWith mp.base2.acval c₀.name A)
    (hTlaws : ∀ (cvT : ConstantVal md) (caps : IndCaps md),
      (⟨c₀ :: env.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
      Ix.Kernel.reservedBasisNames.contains T = false →
      (caps.eta = true → Ix.Kernel.EtaFamilyStored ⟨c₀ :: env.consts⟩ T caps →
        ∀ φ' : LevelParam → Nat, EtaLaw m₂ φ' T cvT caps) ∧
      (caps.unitlike = true → ∀ φ' : LevelParam → Nat, UnitLaw m₂ φ' T cvT caps)) :
    CapsOk m₂ := by
  -- a stored family other than the block's is a prefix lookup
  have hdown : ∀ n : Key md, n ≠ c₀.name →
      (⟨c₀ :: env.consts⟩ : Env md).find? n = env.find? n := by
    intro n hn
    rw [Ix.Kernel.Env.find?_cons, if_neg (fun hh => hn hh.symm)]
  have hneT : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      (⟨c₀ :: env.consts⟩ : Env md).find? T' = some (.indInfo cvT' caps') →
      T' ≠ T → T' ≠ c₀.name := by
    intro T' cvT' caps' hf hne hh
    rcases hkind with ⟨cvT₀, caps₀, rfl, hname⟩ | hnotind
    · exact hne (hh.trans hname)
    · rw [hh, Ix.Kernel.Env.find?_cons_self] at hf
      exact hnotind cvT' caps' (Option.some.inj hf)
  constructor
  · -- the η half
    intro T' cvT' caps' hf hcape hres hfam φ' C hC us hlen
    by_cases hTT : T' = T
    · subst hTT
      exact (hTlaws cvT' caps' hf hres).1 hcape hfam φ' C hC us hlen
    have hnT' : T' ≠ c₀.name := hneT T' cvT' caps' hf hTT
    have hfE : env.find? T' = some (.indInfo cvT' caps') := by
      rwa [hdown _ hnT'] at hf
    -- the family's names are all prefix lookups
    have hnC : C ≠ c₀.name := fun hh =>
      hother T' cvT' caps' hfE hTT hres hcape hfam (by rw [hC, hh])
    have hnP : ∀ j, j < caps'.etaFields → projFnName T' j ≠ c₀.name := by
      intro j _ hh
      have := projFnName_isProjFnShape T' j
      rw [hh, hpshape] at this
      exact nomatch this
    have hfam₀ : Ix.Kernel.EtaFamilyStored env T' caps' := by
      obtain ⟨C'', hC'', hCres, ⟨cvC'', hfC''⟩, hfP⟩ := hfam
      obtain rfl : C'' = C := Option.some.inj (hC''.symm.trans hC)
      refine ⟨C'', hC'', hCres, ⟨cvC'', by rwa [hdown _ hnC] at hfC''⟩, ?_⟩
      intro j hj
      obtain ⟨cv2, mI2, rP2, rules2, hf2⟩ := hfP j hj
      exact ⟨cv2, mI2, rP2, rules2, by rwa [hdown _ (hnP j hj)] at hf2⟩
    obtain ⟨TVa, hTVa, hokTVa, hlaw⟩ :=
      mp.caps_ok.1 T' cvT' caps' hfE hcape hres hfam₀ φ' C hC us hlen
    refine ⟨TVa, ?_, hokTVa, ?_⟩
    · rw [hac]
      exact denoteMeta_cons_mono hfresh
        ((hcross.typeOf hfE).instantiateLevelParams _ _) _ 0
        (constsBound_instType mp.base2.wf
          (Ix.Kernel.Semantics.Env.find?_mem hfE) us) hTVa
    · intro ρ ts rest x hlents hfit hmem
      rw [hac, acvalWith_ne hnT'] at hmem
      have hfab : etaFabArgsV
            (fun n => interp V ρ
              (m₂.acval n (Level.substFn φ' cvT'.levelParams us)))
            T' ts x caps'.etaFields
          = etaFabArgsV
            (fun n => interp V ρ
              (mp.base2.acval n (Level.substFn φ' cvT'.levelParams us)))
            T' ts x caps'.etaFields := by
        unfold etaFabArgsV projSpines
        refine congrArg _ (List.map_congr_left fun j hj => ?_)
        dsimp only
        rw [hac, acvalWith_ne (hnP j (List.mem_range.mp hj))]
      rw [hfab, hac, acvalWith_ne hnC]
      exact hlaw ρ ts rest x hlents hfit hmem
  · -- the unit-like half
    intro T' cvT' caps' hf hcapu hres φ' us hlen
    by_cases hTT : T' = T
    · subst hTT
      exact (hTlaws cvT' caps' hf hres).2 hcapu φ' us hlen
    have hnT' : T' ≠ c₀.name := hneT T' cvT' caps' hf hTT
    have hfE : env.find? T' = some (.indInfo cvT' caps') := by
      rwa [hdown _ hnT'] at hf
    obtain ⟨TVa, hTVa, hokTVa, hlaw⟩ :=
      mp.caps_ok.2 T' cvT' caps' hfE hcapu hres φ' us hlen
    refine ⟨TVa, ?_, hokTVa, ?_⟩
    · rw [hac]
      exact denoteMeta_cons_mono hfresh
        ((hcross.typeOf hfE).instantiateLevelParams _ _) _ 0
        (constsBound_instType mp.base2.wf
          (Ix.Kernel.Semantics.Env.find?_mem hfE) us) hTVa
    · intro ρ ts rest x y hlents hfit hmx hmy
      rw [hac, acvalWith_ne hnT'] at hmx hmy
      exact hlaw ρ ts rest x y hlents hfit hmx hmy


end Caps

end Ix.Kernel.Model
