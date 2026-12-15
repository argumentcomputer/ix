import IxCC.Ground.ArrayLtCheck
import IxCC.Ground.EmptyRecCheck

/-!
# The trap origins, decided over a closure (`IxCC.Ground.TrapFreeCheck`)

SrcEval traps in two places a typed program can reach: `Array.getInternal` out of range, and an
eliminator of an empty type. Over a closure `Sl` these decide that neither is reachable:

* `arrayLtAllB`: every `getInternal` entry has a stored in-range theorem (`arrayLtStmtOkB`), whose
  key `lt c` the caller supplies as data. An entry without a key is refused.
* `emptyRecsAllB`, `emptyCasesAllB`: every recursor or `case` entry whose recursor has the static
  kind `empty` has the empty-eliminator shape (`emptyRecB`, `emptyCasesB`).
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (CId Program)

section

variable (p : Program) (env : KEnv) (κ : CId → KKey)

/-- At `c`: when `c` is a `getInternal` entry, its in-range theorem is at key `lt c` and has the
stored statement `arrayLtStmtOkB` reads. -/
def arrayLtAtB (ak : ArrayKeys) (lo : ListOpsKeys) (lt : CId → Option KKey) (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.array .getInternal _) =>
    match lt c with
    | some kLt => arrayLtStmtOkB env ak lo (κ c) kLt
    | none => false
  | _ => true

/-- `arrayLtAtB` at every constant of `Sl`. -/
def arrayLtAllB (ak : ArrayKeys) (lo : ListOpsKeys) (lt : CId → Option KKey) (Sl : List CId) :
    Bool :=
  Sl.all (arrayLtAtB p env κ ak lo lt)

/-- At `r`: when `r`'s recursor kind is `empty`, `r` is an empty eliminator. -/
def emptyRecAtB (r : CId) : Bool :=
  match p.table.recKindOf r with
  | some .empty => emptyRecB p env κ r
  | _ => true

/-- `emptyRecAtB` at every constant of `Sl`. -/
def emptyRecsAllB (Sl : List CId) : Bool :=
  Sl.all (emptyRecAtB p env κ)

/-- At `c`: when `c` is a `case` entry whose recursor's kind is `empty`, `c` is an empty
`casesOn`. -/
def emptyCasesAtB (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.case r) =>
    match p.table.recKindOf r with
    | some .empty => emptyCasesB p env κ c
    | _ => true
  | _ => true

/-- `emptyCasesAtB` at every constant of `Sl`. -/
def emptyCasesAllB (Sl : List CId) : Bool :=
  Sl.all (emptyCasesAtB p env κ)

variable {p env κ}

theorem arrayLt_of_check {ak : ArrayKeys} {lo : ListOpsKeys} {lt : CId → Option KKey}
    {Sl : List CId} (h : arrayLtAllB p env κ ak lo lt Sl = true) :
    ∀ c ∈ Sl, ∀ thm, p.table.resolveOf c = some (.array .getInternal thm) →
      ∃ kLt, arrayLtStmtOkB env ak lo (κ c) kLt = true := by
  intro c hc thm hr
  have h1 := List.all_eq_true.mp h c hc
  simp only [arrayLtAtB, hr] at h1
  cases hl : lt c with
  | none => rw [hl] at h1; cases h1
  | some kLt => rw [hl] at h1; exact ⟨kLt, h1⟩

theorem emptyRecs_of_check {Sl : List CId} (h : emptyRecsAllB p env κ Sl = true) :
    ∀ r ∈ Sl, p.table.recKindOf r = some .empty → emptyRecB p env κ r = true := by
  intro r hr hk
  have h1 := List.all_eq_true.mp h r hr
  simpa only [emptyRecAtB, hk] using h1

theorem emptyCases_of_check {Sl : List CId} (h : emptyCasesAllB p env κ Sl = true) :
    ∀ c ∈ Sl, ∀ r, p.table.resolveOf c = some (.case r) → p.table.recKindOf r = some .empty →
      emptyCasesB p env κ c = true := by
  intro c hc r hr hk
  have h1 := List.all_eq_true.mp h c hc
  simpa only [emptyCasesAtB, hr, hk] using h1

end

end IxCC.Grounding
