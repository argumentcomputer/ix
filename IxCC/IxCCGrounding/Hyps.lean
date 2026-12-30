import IxCCGrounding.Facts
import IxCCGrounding.Support
import IxCCGrounding.RecLevels

/-!
# What the fundamental lemma assumes (`IxCCGrounding.Hyps`)

Three kinds of hypothesis, kept apart because they are discharged differently:

* **Stored-shape and program facts** (`Faith`, `NatBasis`, in `IxCCGrounding.Syntax`): decided by
  the check (`IxCCGrounding.Check`) on the program and the kernel's reading.
* **`CaseFires`, per `case` constant**: F5's meaning; the generic `case` lemma derives it from a
  checked shape.
* **`WordFires`, at the word entries** (step W): F6w's meaning, derived from the checked word facts
  (`IxCCGrounding.WordFire`), vacuous where there is no word entry (`wordFires_of_noWord`). The
  faithfulness clauses are taken here at the word clause `True` because the word entries' facts
  reach the lemma through `words` instead: `True` drops nothing the lemma reads (no step reads
  `NoWord`), and `Faith` itself keeps `NoWord`.
* **The run terms run** (`FundHyps.value`, the `Runs` half of `FundHyps.eqn`): `IxCCGrounding.Runs`
  derives them from the checks and the typing hypothesis `SitesOk`, which
  `IxCCGrounding.Direct.Sites` derives in turn from typing at the sites the direct route refuses
  (`SitesOkRes`).
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **F5 at the `case` constant `c`**: whenever SrcEval's F5 selects rule `j` with field slots
`fields` for a major value related to the major argument's set, the key applied to the arguments
is the selected minor's set applied to sets related to the fields, through graph-regime sites.
Per inductive; `NatFire` proves it at `Nat.casesOn`. -/
def CaseFiresS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop) (c : CId) : Prop :=
  ∀ (r : CId) (sf kk : Bool) (lvls np nmot nmin ni : Nat) (ind : CId)
    (rules : List IxCC.Src.Rule) (ty : Term),
    p.table.resolveOf c = some (.case r) →
    p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) →
    ∀ (ls : Levels) (φ : LevelParam → Nat) (T : KExpr) (ρ σ : BVarIdx → V) (R : KExpr)
      (As : List V),
      HeadAt M p κ lpsOf S Ok (.cases c) ls φ (κ c) T → Fits M.cval env φ ρ T As σ R →
      As.length = np + 1 + ni + 1 + nmin → LastSiteOk (M.cval (κ c) φ) As →
      ∀ (Tm : V) (mv : Value) (j : Nat) (fields : List Slot),
        As[np + 1 + ni]? = some Tm → RelVS strict M p κ lpsOf S Ok mv Tm →
        p.selectRule ind np mv = some (j, fields) →
        ∃ (Mn : V) (Ys : List V), As[np + 1 + ni + 1 + j]? = some Mn ∧
          RelSlotsS strict M p κ lpsOf S Ok fields Ys ∧
          As.foldl app (M.cval (κ c) φ) = Ys.foldl app Mn ∧ AppChain Mn Ys

/-- **F6w at the word entries of `S`** (step W): the stored constant is a head (stored without level
parameters, a binder for every argument), and whenever F6w returns a value on forced arguments
related to sets `As`, the key applied to `As` is related to it. `wordFires_of_facts`
(`IxCCGrounding.WordFire`) proves it from the checked word facts; in the families landed before
the word case it is vacuous (`wordFires_of_noWord`). -/
def WordFiresS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop) : Prop :=
  ∀ c w op thm, S c → p.table.resolveOf c = some (.word w op thm) →
    (∃ ci : ConstantInfo .anon, env.find? (κ c) = some ci ∧ ci.toConstantVal.levelParams = [] ∧
      op.srcArity w ≤ kPis ci.toConstantVal.type) ∧
    ∀ (φ : LevelParam → Nat) (ci : ConstantInfo .anon)
      (ρ σ : BVarIdx → V) (R : KExpr) (As : List V) (vs : List Value) (v : Value),
      env.find? (κ c) = some ci →
      Fits M.cval env φ ρ ci.toConstantVal.type As σ R →
      As.length = op.srcArity w →
      RelVsS strict M p κ lpsOf S Ok vs (if w == .w64 && op.isDivWide then As.take 3 else As) →
      p.wordValue w op vs = .ok v →
      RelVS strict M p κ lpsOf S Ok v (As.foldl app (M.cval (κ c) φ))

/-- With no word entry in `S`, `WordFires` holds vacuously. -/
theorem wordFires_of_noWord {strict : Bool} {M : Model V env} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop} (h : NoWord p S) :
    WordFiresS strict M p κ lpsOf S Ok :=
  fun c w op thm hS hr => absurd hr (h.1 c w op thm hS)

/-- Shape relating `As` to `A` and `toForceAs` for an `ArrayOp` (`set` and `getInternal` have an
unforced trailing proof arg). The representation primitives `toLimbs` and `ofLimbs` take no type
parameter: every argument is forced, and `A` (their `irr none` slot) is not among `As`. -/
def ArrayForceAs (op : IxCC.Src.ArrayOp) (A : V) (As toForceAs : List V) : Prop :=
  match op with
  | .set | .getInternal => ∃ Xh, As = A :: toForceAs ++ [Xh]
  | .toLimbs | .ofLimbs => As = toForceAs
  | _ => As = A :: toForceAs

/-- **F6a at the `Array` primitive entries of `S`** (`Resolve.array`): the stored constant is a
1-level-parameter head (level-monomorphic for the representation primitives) with a binder for
every argument, and whenever F6a returns a value on its
type-parameter slot `sα` and forced value arguments `vs` (with all arguments `args` related to `As`
fitting the stored type), the key applied to `As` is related to it. -/
def ArrayFiresS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop) : Prop :=
  ∀ c op thm, S c → p.table.resolveOf c = some (.array op thm) →
    (∃ ci : ConstantInfo .anon, env.find? (κ c) = some ci ∧
      ci.toConstantVal.levelParams.length = (if op.isNatRep then 0 else 1) ∧
      op.srcArity ≤ kPis ci.toConstantVal.type) ∧
    ∀ (ls : Levels) (φ : LevelParam → Nat) (ci : ConstantInfo .anon)
      (ρ σ : BVarIdx → V) (R : KExpr) (args : List Slot) (As : List V)
      (sα : Slot) (toForce : List Slot) (A : V) (toForceAs : List V)
      (vs : List Value) (v : Value),
      LvAt φ (lpsOf c) ls → env.find? (κ c) = some ci →
      ci.toConstantVal.levelParams = lpsOf c → Ok c ls →
      Fits M.cval env φ ρ ci.toConstantVal.type As σ R →
      RelSlotsS strict M p κ lpsOf S Ok args As →
      Program.arrayForceSlots op args = some (sα, toForce) →
      RelSlotS strict M p κ lpsOf S Ok sα A →
      RelVsS strict M p κ lpsOf S Ok vs toForceAs →
      ArrayForceAs op A As toForceAs →
      p.arrayValue op ls sα vs = .ok v →
      RelVS strict M p κ lpsOf S Ok v (As.foldl app (M.cval (κ c) φ))

/-- With no array entry in `S`, `ArrayFires` holds vacuously. -/
theorem arrayFires_of_noArray {strict : Bool} {M : Model V env} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop} (h : NoArray p S) :
    ArrayFiresS strict M p κ lpsOf S Ok :=
  fun c op thm hS hr => absurd hr (h c op thm hS)

/-- Shape relating `As` to `toForceAs` for a `LimbOp` (`divWide64` has a 4th unforced proof arg). -/
def LimbForceAs (op : IxCC.Src.LimbOp) (As toForceAs : List V) : Prop :=
  if op = .divWide64 then ∃ Xh, As = toForceAs ++ [Xh] else As = toForceAs

/-- **F6l at the 64-bit hardware limb entries of `S`** (`Resolve.limb`): the stored constant is a
level-monomorphic head with a binder for every argument, and whenever F6l returns a value on its
forced arguments `vs` (with all arguments `args` related to `As` fitting the stored type), the key
applied to `As` is related to it. -/
def LimbFiresS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop) : Prop :=
  ∀ c op thm, S c → p.table.resolveOf c = some (.limb op thm) →
    (∃ ci : ConstantInfo .anon, env.find? (κ c) = some ci ∧
      ci.toConstantVal.levelParams = [] ∧ op.srcArity ≤ kPis ci.toConstantVal.type) ∧
    ∀ (φ : LevelParam → Nat) (ci : ConstantInfo .anon)
      (ρ σ : BVarIdx → V) (R : KExpr) (args : List Slot) (As : List V)
      (toForce : List Slot) (toForceAs : List V) (vs : List Value) (v : Value),
      env.find? (κ c) = some ci →
      Fits M.cval env φ ρ ci.toConstantVal.type As σ R →
      RelSlotsS strict M p κ lpsOf S Ok args As →
      Program.limbForceSlots op args = some toForce →
      RelVsS strict M p κ lpsOf S Ok vs toForceAs →
      LimbForceAs op As toForceAs →
      p.limbValue op vs = .ok v →
      RelVS strict M p κ lpsOf S Ok v (As.foldl app (M.cval (κ c) φ))

/-- With no limb entry in `S`, `LimbFires` holds vacuously. -/
theorem limbFires_of_noLimb {strict : Bool} {M : Model V env} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop} (h : NoLimb p S) :
    LimbFiresS strict M p κ lpsOf S Ok :=
  fun c op thm hS hr => absurd hr (h c op thm hS)

abbrev CaseFires (M : Model V env) := CaseFiresS false M
abbrev WordFires (M : Model V env) := WordFiresS false M
abbrev ArrayFires (M : Model V env) := ArrayFiresS false M
abbrev LimbFires (M : Model V env) := LimbFiresS false M

/-- **Everything the fundamental lemma assumes.** -/
structure FundHyps (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : Prop where
  /-- the laws other than canonicity (δ, ι, level-parameter irrelevance, the projection law, the
  `Nat` accelerations) -/
  laws : LawsCore M
  /-- canonicity, where a `flat` or `noParams` recursor of `S` has a rule over a constructor with
  level parameters (`ctorImage_canon`, `ctorFields_canon`): the law, or no such constructor
  (`RecNoLevels`). The `case` entries' canonicity is inside `cases`. -/
  canon : CtorCanon M ∨ ∀ r, S r →
    (recClassB p env κ r = some .flat ∨ recClassB p env κ r = some .noParams) →
      RecNoLevels env (κ r)
  /-- at every `ordinary` recursor of `S` (W-c): its `Ok` instances at its level count, and the
  constructor image at the major domain's levels from canonicity, from no level parameter, or from
  level agreement at the `Ok` instances (`OrdLevels`) -/
  ordinary : ∀ r, S r → recClassB p env κ r = some .ordinary → OrdLevels M p κ lpsOf Ok r
  /-- at every `noParamsRec` recursor of `S` (IxMP lane R, class 1): its `Ok` instances at its
  level count (its rule bodies' recursive calls read it at its own level variables) -/
  noParamsRec : ∀ r, S r → recClassB p env κ r = some .noParamsRec →
    ∀ ls, Ok r ls → ls.length = (lpsOf r).length
  /-- the `Nat` basis the literal reading uses is stored as the kernel's reading stores it -/
  natBasis : NatBasis env
  /-- the stored-shape and program facts (the word clause apart: `words`) -/
  faith : FaithWith (RecFacts p env κ lpsOf S) True p env κ lpsOf S
  /-- F6w's meaning at every word entry of `S` (step W) -/
  words : WordFires M p κ lpsOf S Ok
  /-- F6a's meaning at every `Array` entry of `S` -/
  arrays : ArrayFires M p κ lpsOf S Ok
  /-- F6l's meaning at every 64-bit hardware limb entry of `S` -/
  limbs : LimbFires M p κ lpsOf S Ok
  /-- E9's meaning at every string literal of a term SrcEval evaluates at a constant of `S` -/
  strs : ∀ s, ClosureLit p S s → StrFact M p κ lpsOf S Ok s
  /-- F5's meaning at every `case` constant of `S` whose recursor is of kind `ordinary` (at kind
  `empty` SrcEval traps, so F5 is never asked: step E0) -/
  cases : ∀ c r, S c → p.table.resolveOf c = some (.case r) → p.table.recKindOf r = some .ordinary →
    CaseFires M p κ lpsOf S Ok c
  /-- an `eqn` entry's function denotes the kernel term `e` its body corresponds to (the `eqn`
  lemma), and its body runs (typing) -/
  eqn : ∀ c thm body, S c → p.table.resolveOf c = some (.eqn thm body) → ∃ e : KExpr,
    (∀ φ ρ X, Denotes M.cval env φ ρ e X → M.cval (κ c) φ = X) ∧
    ∀ ls φ, Ok c ls → LvAt φ (lpsOf c) ls → Runs M κ Ok (lpsOf c) ls φ [] [] body e
  /-- **typing**: the stored value of a definition SrcEval unfolds by δ runs, at every instance
  `Ok` admits -/
  value : ∀ c ls lvls ty v cv val hint, S c → Ok c ls → p.table.resolveOf c = none →
    p.decl? c = some (.defn .defn .safe lvls ty v) →
    env.find? (κ c) = some (.defnInfo cv val hint) →
    ∀ φ, LvAt φ (lpsOf c) ls → Runs M κ Ok (lpsOf c) ls φ [] [] v val

/-- **F5 at a `subsingleton`-kind `case` constant `c` at a proposition instance** (step Pc-Prop):
when SrcEval's `RecKind.atLevels` stays `.subsingleton w []`, SrcEval does not force the major and
returns minor 0 directly; the model evaluates the `casesOn` application to that minor. -/
def CaseSubFires (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) (c : CId) : Prop :=
  ∀ (r : CId) (sf kk : Bool) (lvls np nmot nmin ni : Nat) (ind : CId)
    (rules : List IxCC.Src.Rule) (ty : Term) (w : IxCC.Src.PropWhen),
    p.table.resolveOf c = some (.case r) →
    p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) →
    ∀ (ls : Levels) (φ : LevelParam → Nat) (T : KExpr) (ρ σ : BVarIdx → V) (R : KExpr)
      (As : List V),
      (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w []) →
      HeadAt M p κ lpsOf S Ok (.cases c) ls φ (κ c) T → Fits M.cval env φ ρ T As σ R →
      As.length = np + 1 + ni + 1 + nmin → LastSiteOk (M.cval (κ c) φ) As →
      ∃ Mn, As[np + 1 + ni + 1]? = some Mn ∧ As.foldl app (M.cval (κ c) φ) = Mn

/-- **Everything the fundamental lemma assumes, with the `case` kinds read per instance** (steps
Pc and Pc-Prop): `FundHyps` with the faithfulness clauses at any kinds (`True`: the lemma reads
only their arity), the kind read instead at each `Ok` instance (`kindAt`: `ordinary` at its
levels, `empty`, or `subsingleton w []` at a proposition instance), F5's meaning at every `case`
constant with an `ordinary` instance (`cases`), and the subsingleton branch's meaning at every
`case` constant with a `subsingleton w []` instance (`subCases`). `FundHyps.toK` gives it from
`FundHyps`; `PcRoot` gives it at `OkIn` from `pcInstB` (vacuous `subCases`); `PcProp` discharges
`pcInstB` for `PUnit.casesOn` at `Prop` directly via `CaseSubFires`. -/
structure FundHypsKS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop) : Prop where
  laws : LawsCore M
  canon : CtorCanon M ∨ ∀ r, S r →
    (recClassB p env κ r = some .flat ∨ recClassB p env κ r = some .noParams) →
      RecNoLevels env (κ r)
  /-- at every `ordinary` recursor of `S` (W-c): its `Ok` instances at its level count, and the
  constructor image at the major domain's levels from canonicity, from no level parameter, or from
  level agreement at the `Ok` instances (`OrdLevels`) -/
  ordinary : ∀ r, S r → recClassB p env κ r = some .ordinary → OrdLevels M p κ lpsOf Ok r
  /-- at every `noParamsRec` recursor of `S` (IxMP lane R, class 1): its `Ok` instances at its
  level count -/
  noParamsRec : ∀ r, S r → recClassB p env κ r = some .noParamsRec →
    ∀ ls, Ok r ls → ls.length = (lpsOf r).length
  natBasis : NatBasis env
  faith : FaithWithK (RecFacts p env κ lpsOf S) True (fun _ => True) p env κ lpsOf S
  words : WordFiresS strict M p κ lpsOf S Ok
  arrays : ArrayFiresS strict M p κ lpsOf S Ok
  limbs : LimbFiresS strict M p κ lpsOf S Ok
  strs : ∀ s, ClosureLit p S s → StrFactS strict M p κ lpsOf S Ok s
  /-- at every `Ok` instance of a `case` entry, its recursor's kind at the instance's levels is
  `ordinary` (SrcEval forces the major and fires F5), `empty` (SrcEval traps), or `subsingleton w []`
  (SrcEval takes minor 0 directly without forcing the major) -/
  kindAt : ∀ c r ls, S c → p.table.resolveOf c = some (.case r) → Ok c ls →
    (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary ∨
      p.table.recKindOf r = some .empty ∨
      ∃ w, (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w [])
  cases : ∀ c r, S c → p.table.resolveOf c = some (.case r) →
    (∃ ls, Ok c ls ∧ (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary) →
    CaseFiresS strict M p κ lpsOf S Ok c
  subCases : ∀ c r, S c → p.table.resolveOf c = some (.case r) →
    (∃ ls w, Ok c ls ∧ (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w [])) →
    CaseSubFires M p κ lpsOf S Ok c
  eqn : ∀ c thm body, S c → p.table.resolveOf c = some (.eqn thm body) → ∃ e : KExpr,
    (∀ φ ρ X, Denotes M.cval env φ ρ e X → M.cval (κ c) φ = X) ∧
    ∀ ls φ, Ok c ls → LvAt φ (lpsOf c) ls → RunsS strict M κ Ok (lpsOf c) ls φ [] [] body e
  value : ∀ c ls lvls ty v cv val hint, S c → Ok c ls → p.table.resolveOf c = none →
    p.decl? c = some (.defn .defn .safe lvls ty v) →
    env.find? (κ c) = some (.defnInfo cv val hint) →
    ∀ φ, LvAt φ (lpsOf c) ls → RunsS strict M κ Ok (lpsOf c) ls φ [] [] v val

abbrev FundHypsK (M : Model V env) := FundHypsKS false M

/-- `FundHyps` gives `FundHypsK`: the static kind (`ordinary` or `empty`) is the kind at every
level. -/
theorem FundHyps.toK {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok : CId → Levels → Prop} (H : FundHyps M p κ lpsOf S Ok) :
    FundHypsK M p κ lpsOf S Ok where
  laws := H.laws
  canon := H.canon
  ordinary := H.ordinary
  noParamsRec := H.noParamsRec
  natBasis := H.natBasis
  faith := FaithWithK.monoK (fun _ _ => trivial) H.faith
  words := H.words
  arrays := H.arrays
  limbs := H.limbs
  strs := H.strs
  kindAt := fun c r _ hS hr _ => by
    rcases (H.faith.caseRec c r hS hr).1 with hk | hk
    · exact .inl (by rw [hk]; rfl)
    · exact .inr (.inl hk)
  cases := fun c r hS hr ⟨ls, _, hk⟩ => by
    rcases (H.faith.caseRec c r hS hr).1 with hk' | hk'
    · exact H.cases c r hS hr hk'
    · rw [hk'] at hk
      simp [IxCC.Src.RecKind.atLevels] at hk
  subCases := fun c r hS hr ⟨ls, w, _, hk⟩ => by
    rcases (H.faith.caseRec c r hS hr).1 with hk' | hk' <;>
      simp [hk', IxCC.Src.RecKind.atLevels] at hk
  eqn := H.eqn
  value := H.value

end Sem

end IxCC.Grounding
