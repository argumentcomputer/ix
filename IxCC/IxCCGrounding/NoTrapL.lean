import IxCCGrounding.LetTyped
import IxCCGrounding.NoTrap
import IxCC.Ground.TrapFreeCheck

/-!
# The trap origins on Route M (`IxCCGrounding.NoTrapL`)

`TrapOrigins` over the closure of the production Route M array check (`groundCheckArrL`), from
the decisions of `IxCC.Ground.TrapFreeCheck`: the array facts the check carries and an in-range
theorem at every `getInternal` entry give `ArrayNoTrap` (`arrayNoTrap_of_facts`); the empty kinds
have the empty-eliminator shape. With `fundHypsKS_of_groundCheckArrL_ctor` at strict it is what
`noTrapK` reads.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- **The trap origins are closed on Route M**: over `Sl` of the array check, given an in-range
theorem at every `getInternal` entry and the empty-eliminator shape at every `empty` kind. -/
theorem trapOrigins_of_checkArrL (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {Ok : CId → Levels → Prop}
    (hchk : groundCheckArrL p env κ lpsOf ann Sl arrAux = true)
    (hlt : ∀ c ∈ Sl, ∀ thm, p.table.resolveOf c = some (.array .getInternal thm) →
      ∃ kLt, arrayLtStmtOkB env arrAux.ak arrAux.lo (κ c) kLt = true)
    (hrec : ∀ r ∈ Sl, p.table.recKindOf r = some .empty → emptyRecB p env κ r = true)
    (hcase : ∀ c ∈ Sl, ∀ r, p.table.resolveOf c = some (.case r) →
      p.table.recKindOf r = some .empty → emptyCasesB p env κ c = true) :
    TrapOrigins M p κ lpsOf (· ∈ Sl) Ok := by
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb hchk
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨-, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  refine ⟨arrayNoTrap_of_facts hL hN (arrayFacts_of_check (array_of_checkBigNatL hbn))
    fun c thm hc hr => ?_, fun r hr hk => hrec r hr hk, fun c r hc hr hk => hcase c hc r hr hk⟩
  obtain ⟨kLt, h⟩ := hlt c hc thm hr
  exact ⟨kLt, arrayLtStmtOk_of_check h⟩

/-- **The trap origins are closed under `groundCheckBigNatL`**: over `Sl` of the `BigNat` check,
given an in-range theorem at every `getInternal` entry and the empty-eliminator shape at every
`empty` kind. -/
theorem trapOrigins_of_checkBigNatL (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys} {Ok : CId → Levels → Prop}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hlt : ∀ c ∈ Sl, ∀ thm, p.table.resolveOf c = some (.array .getInternal thm) →
      ∃ kLt, arrayLtStmtOkB env arrAux.ak arrAux.lo (κ c) kLt = true)
    (hrec : ∀ r ∈ Sl, p.table.recKindOf r = some .empty → emptyRecB p env κ r = true)
    (hcase : ∀ c ∈ Sl, ∀ r, p.table.resolveOf c = some (.case r) →
      p.table.recKindOf r = some .empty → emptyCasesB p env κ c = true) :
    TrapOrigins M p κ lpsOf (· ∈ Sl) Ok := by
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨-, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  refine ⟨arrayNoTrap_of_facts hL hN (arrayFacts_of_check (array_of_checkBigNatL hchk))
    fun c thm hc hr => ?_, fun r hr hk => hrec r hr hk, fun c r hc hr hk => hcase c hc r hr hk⟩
  obtain ⟨kLt, h⟩ := hlt c hc thm hr
  exact ⟨kLt, arrayLtStmtOk_of_check h⟩

end Sem

end IxCC.Grounding
