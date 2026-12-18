module

public import IxCK.Kernel.Model.Inductives.FixKit
public import IxCK.Kernel.Verify.Inductives.BlockGuards
public section

/-!
# The constructors' loop at a block member

`ctorsLoopEta` (`FixKit.lean`) at the BLOCK's η invariant
(`Ix.Kernel.BlockEtaInv`): every
stored family outside the block is closed, and every stored member's η
constructor is one of THAT member's own constructors — so a constructor
of the member being consed completes no other member's η family, which
is what `hout` (the block's distinct constructor names) says.  The
loop itself is member-local — it is already abstract in the former's
leaf (`leafT`), in the fibre fold (`hfold`) and in the carried
invariant (`Inv`), so the block's member is the one-member loop at
this invariant and nothing else changes.

What stays the caller's at a block member, and is where the `k`
members' data meet: `leafT` (the member's stored leaf) with `hfold` its
fibre law at member `m`'s own index readings (the override law,
`blockHoleFold`), and `Inv` recording what the OTHER members' formers
still are.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal IndCaps InductiveShape
  BinderMeta RecRule)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- The one-family shape a member's scalars present to the sum route's
loop: the loop reads a shape's name, level parameters, parameter and
index counts, sort and the two flags, and nothing else. -/
def memberShapeI (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level)
    (isProp large : Bool) : InductiveShape md where
  cvT := { name := T, levelParams := lps, type := .sort .zero }
  ctors := []
  nP := nP
  nIdx := nIdx
  cvR := { name := default, levelParams := [], type := .sort .zero }
  elim := default
  resSort := resSort
  rhss := []
  large := large
  isProp := isProp

/-- **The constructors' conses at a block member.** -/
theorem blockCtorsLoopJ {J : Judgements md}
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {env₀ envI : (Env md)} {cvTa : (ConstantVal md)}
    {ctors ctorsA : List ((ConstantVal md) × Nat)} {sortss : List (List Level)}
    {names : List (Key md)} {ctorsOf : Key md → List (Key md)}
    (hout : ∀ cA ∈ ctorsA, ∀ T'' ∈ names, T'' ≠ T → cA.1.name ∉ ctorsOf T'')
    (hfr : JudgeFrames J envI)
    (hCtors : SumCtorsRunJ J env₀ envI T lps nP nIdx resSort isProp large cvTa ctors ctorsA sortss)
    (hnd : (ctorsA.map (·.1.name)).Nodup)
    (hlpsT : cvTa.levelParams = lps)
    (hlpsA : ∀ cA ∈ ctorsA, cA.1.levelParams = lps)
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {idxF : Nat → List (Expr md)} {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm} {srcsF : Nat → List (Option Nat)}
    (hFssParams : ∀ ψ₁ ψ₂ : LevelParam → Nat, (∀ q ∈ lps, ψ₁ q = ψ₂ q) →
      fssOf nP (ctorDataList dsF esF ψ₁ ctorsA 0) = fssOf nP (ctorDataList dsF esF ψ₂ ctorsA 0))
    (hFssBelow : ∀ ψ : LevelParam → Nat, ∀ Fs ∈ fssOf nP (ctorDataList dsF esF ψ ctorsA 0),
      FieldsBelow nP Fs)
    (hiff : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ ↔
        Sat V (((dsF j ψ).take nP).map (·.2.2)).reverse ρ)
    (hFssOkP : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ →
      SumFieldsOkB (resSort.eval ψ) ρ (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)) ∧
      SumFieldsValid ρ (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)))
    (hIdx : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((dsF j ψ).take nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((dsF j ψ).drop nP).map (·.2.2)) bs →
        SpineFit ρ (((ppsAll ψ).drop nP).map (·.2.2)) (idxValsAt ρ (esF j ψ) bs))
    (Inv : ∀ {env' : (Env md)}, EnvModel V env' → Prop)
    (hInv : ∀ {env' : (Env md)} (m' : EnvModel V env') (cA : (ConstantVal md) × Nat)
      (A : (LevelParam → Nat) → AnnotTerm)
      (mC : EnvModel V ⟨.ctorInfo cA.1 nP cA.2 :: env'.consts⟩),
      cA ∈ ctorsA → env'.find? cA.1.name = none →
      mC.acval = acvalWith m'.acval cA.1.name A → Inv m' → Inv mC)
    -- the block's capability record and its laws at every carrier the
    -- invariant reaches
    (caps : IndCaps md)
    (leafT : (LevelParam → Nat) → AnnotTerm)
    (hTlawsOf : ∀ {env' : (Env md)} (m' : EnvModel V env') (k : Nat) (cA : (ConstantVal md) × Nat),
      ctorsA[k]? = some cA → Inv m' →
      FormerData m' cvTa (nP + nIdx) resSort ppsAll →
      (∀ ψ, m'.acval T ψ = leafT ψ) →
      (∀ ψ, m'.acval cA.1.name ψ
        = sumMkAV (resSort.eval ψ) k (dsF k ψ) (((dsF k ψ).drop nP).map (·.2.2))
            (uChains (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)))) →
      CapsLawsAt m' T cvTa caps)
    (hfold : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((dsF j ψ).drop nP).map (·.2.2)) bs →
        interp V (consList bs ρ)
            (AnnotTerm.mkAppN (leafT ψ) (paramBvars nP cA.2 ++ esF j ψ))
          = sumSet (resSort.eval ψ) (sumFibre (resSort.eval ψ)
              (consList (idxValsAt ρ (esF j ψ) bs) ρ)
              (rChains nIdx nIdx (fssOf nP (ctorDataList dsF esF ψ ctorsA 0))
                (essOf (ctorDataList dsF esF ψ ctorsA 0))))) :
    ∀ (rest : List ((ConstantVal md) × Nat)) (k : Nat) (env : (Env md)) (mp : EnvModelM V μ env),
      (∀ i, rest[i]? = ctorsA[k + i]?) → k + rest.length = ctorsA.length →
      Ix.Kernel.BlockEtaInv env names ctorsOf →
      env.find? T = some (.indInfo cvTa caps) →
      FormerData mp.base2 cvTa (nP + nIdx) resSort ppsAll →
      (∀ ψ, mp.base2.acval T ψ = leafT ψ) →
      ConsedAt mp.base2 T lps nP nIdx resSort isProp large
        idxF dsF esF srcsF ctorsA k →
      PendingAt mp.base2 T lps nP nIdx resSort isProp large
        idxF dsF esF srcsF ctorsA k →
      Inv mp.base2 →
      ∃ mp' : EnvModelM V μ (Ix.Kernel.consSumCtors nP rest env),
        Ix.Kernel.BlockEtaInv (Ix.Kernel.consSumCtors nP rest env) names ctorsOf ∧
        (Ix.Kernel.consSumCtors nP rest env).find? T
          = some (.indInfo cvTa caps) ∧
        FormerData mp'.base2 cvTa (nP + nIdx) resSort ppsAll ∧
        (∀ ψ, mp'.base2.acval T ψ = leafT ψ) ∧
        ConsedAt mp'.base2 T lps nP nIdx resSort isProp large
          idxF dsF esF srcsF ctorsA ctorsA.length ∧
        Inv mp'.base2 ∧ ModelExt mp mp' :=
  ctorsLoopEtaJ (p := memberShapeI T lps nP nIdx resSort isProp large)
    hfr hCtors hnd hlpsT hlpsA hFssParams hFssBelow hiff hFssOkP hIdx Inv hInv
    caps leafT hTlawsOf (fun e => Ix.Kernel.BlockEtaInv e names ctorsOf)
    (fun _ _ _ hfresh hE => hE.cons hfresh)
    (fun _ cA hcA hfresh hE _ _ _ hf hne hres hcape _ =>
      hE.other hfresh (hout cA hcA) hf hne hres hcape)
    hfold

end Ix.Kernel.Model
