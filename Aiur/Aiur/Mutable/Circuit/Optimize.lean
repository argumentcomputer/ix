import Aiur.Mutable.Circuit.Basic
import Aiur.Mutable.Circuit.Soundness
import Aiur.Mutable.MultiStark
import Aiur.Tiling.Poly

set_option backward.do.legacy false

/-! # Certified Witness-Column Sharing & Lookup Merging for `Aiur.Mutable.Circuit`

Proof-carrying validator for Mutable Aiur AIR optimizations deployed in `MutableStarkBackend`:
1. **Column substitution & affine elimination (`ArithExpr.subst`, `MutWireValue.subst`,
   `MutChip.substVars`, `ArithExpr.eval_subst`)**: maps logical witness variables `v < orig.numVars`
   to affine/polynomial expressions over compressed physical columns `0 .. opt.numVars - 1`
   (plain disjoint-branch column sharing is the special case `σ v = .var (map v)`).
2. **Certified mutually exclusive lookup merging (`MergedLookupGroup`, `mergedLookup_ledger_eq`)**:
   proves that merging `k` mutually exclusive lookups `(enable_i, payload_i)` into one lookup
   `(optEnable, optPayload)` preserves both the exact field-valued LogUp ledger (`Ledger F`) and
   the exact active evaluated multiset across all 6 Mutable Aiur buses (`CALL`, `ROM`, `RAM`,
   `ALLOC`, `RANGE16`, `SLICE_INIT`).
3. **Chip- and system-level certified validators (`MutChipOptCert`, `MutOptCert`,
   `checkMutChipOpt`, `checkMutSystemOpt`)**:
   - `checkMutChipOpt_sound`: lifts any valid row of `opt` to a valid row of `orig` with identical
     public interface (`name`, `isMutable`, `inputs`, `output`, `tIn`, `tOut`), identical 6-bus
     `MutChip.rowLedgers`, and permutation-equivalent active events and premises.
   - `checkMutSystemOpt_sound`: lifts `PureDerives` and any `AcceptedMutTrace optSys root` to an
     `AcceptedMutTrace origSys root` preserving row count, `totalOwnTicks`, and `totalSliceInitRows`.
   - `optimized_mutable_circuit_sound` & `optimized_mutable_circuit_sound_goldilocks`: compose
     `checkMutSystemOpt_sound` with `mutable_circuit_sound` / `mutable_circuit_sound_goldilocks`
     to derive big-step `EvalFn` directly from an accepted trace of an optimized system.
4. **Concrete Goldilocks non-vacuity witness (`optimized_mutable_circuit_sound_goldilocks_nonvacuity`)**:
   compiles a real 2-arm mutable `match` program, compresses its witness columns (14 → 7) and
   merges its 2 mutually exclusive call sends into 1, checks `checkMutChipOpt` and
   `checkMutSystemOpt`, and instantiates `checkMutChipOpt_sound`, `mergedLookup_ledger_eq`, and
   `optimized_mutable_circuit_sound_goldilocks`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

namespace Aiur.Scalar.Circuit.ArithExpr

/-- Substitute every witness variable `v` by the expression `σ v`. -/
def subst (σ : Var → ArithExpr F) : ArithExpr F → ArithExpr F
  | .const c => .const c
  | .var v => σ v
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)

/-- Return `true` iff the expression is a single variable reference `.var p`. -/
def isVar : ArithExpr F → Bool
  | .var _ => true
  | _ => false

end Aiur.Scalar.Circuit.ArithExpr

namespace Aiur.Mutable

/-- Apply variable/expression substitution `σ` to every word of a symbolic `MutWireValue`. -/
def MutWireValue.subst (σ : Scalar.Circuit.Var → Scalar.Circuit.ArithExpr F)
    (w : MutWireValue (Scalar.Circuit.ArithExpr F)) :
    MutWireValue (Scalar.Circuit.ArithExpr F) :=
  w.map (Scalar.Circuit.ArithExpr.subst σ)

end Aiur.Mutable

namespace Aiur.Mutable.Circuit

open Aiur.MultiStarkSpec (callTag romTag AirExpr AirLookup lowerPoly)
open Aiur.MultiStarkBridge (CircuitTrace airLookupLedger)
open Aiur.Mutable.MultiStark (ramTag allocTag range16Tag sliceInitTag inputRowLedger
  encodeMutMessage encodeAllocTuple encodeRamTuple encodeRange16Tuple
  encodeSliceInitCall sliceInitOpEvalToCall lowerMutChip lowerMutSend
  lowerMutRomAccess mutChipReceiveArgs restrictBus)
open Aiur.Tiling (Ledger Poly)

/-! ## 1. Column Substitution, Environment Lifting, and Row Lifting -/

namespace ArithExpr

abbrev subst (σ : Var → ArithExpr F) (e : ArithExpr F) : ArithExpr F :=
  Scalar.Circuit.ArithExpr.subst σ e

abbrev isVar (e : ArithExpr F) : Bool :=
  Scalar.Circuit.ArithExpr.isVar e

end ArithExpr

/-- Lift a physical row assignment `env : Var → F` through the substitution map
`σ : Var → ArithExpr F` to obtain the logical variable assignment `v ↦ (σ v).denote env`. -/
def liftEnv [Field F] (σ : Var → ArithExpr F) (env : Var → F) : Var → F :=
  fun v => (σ v).denote env

/-- Substituting variables by themselves is the identity. -/
@[simp] theorem ArithExpr.subst_var (e : ArithExpr F) :
    e.subst ArithExpr.var = e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | add a b iha ihb => simp [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst, iha, ihb]
  | sub a b iha ihb => simp [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst, iha, ihb]
  | mul a b iha ihb => simp [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst, iha, ihb]

/-- Exact evaluation-substitution law for `ArithExpr`. -/
theorem ArithExpr.eval_subst [Field F] (σ : Var → ArithExpr F) (env : Var → F)
    (e : ArithExpr F) :
    (e.subst σ).denote env = e.denote (liftEnv σ env) := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | add a b iha ihb =>
      simp [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, iha, ihb]
  | sub a b iha ihb =>
      simp [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, iha, ihb]
  | mul a b iha ihb =>
      simp [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, iha, ihb]

/-- Two assignments agreeing on `0 .. numVars - 1` give identical denotations on every
in-bounds expression. -/
theorem ArithExpr.denote_congr_inBounds [Field F] {numVars : Nat} {a b : Var → F}
    (h : ∀ v < numVars, a v = b v) {e : ArithExpr F} (hb : e.inBounds numVars = true) :
    e.denote a = e.denote b := by
  induction e with
  | const _ => rfl
  | var v =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hb
      exact h v hb
  | add x y ihx ihy =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hb.1, ihy hb.2]
  | sub x y ihx ihy =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hb.1, ihy hb.2]
  | mul x y ihx ihy =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hb.1, ihy hb.2]

/-- Substitution preserves bounds whenever `σ` maps every `v < n` into `0 .. m - 1`. -/
theorem ArithExpr.subst_inBounds {n m : Nat} {σ : Var → ArithExpr F}
    (hσ : ∀ v < n, (σ v).inBounds m = true) {e : ArithExpr F} (hb : e.inBounds n = true) :
    (e.subst σ).inBounds m = true := by
  induction e with
  | const _ => rfl
  | var v =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hb
      exact hσ v hb
  | add x y ihx ihy =>
      simp only [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst,
        ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb ⊢
      exact ⟨ihx hb.1, ihy hb.2⟩
  | sub x y ihx ihy =>
      simp only [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst,
        ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb ⊢
      exact ⟨ihx hb.1, ihy hb.2⟩
  | mul x y ihx ihy =>
      simp only [ArithExpr.subst, Scalar.Circuit.ArithExpr.subst,
        ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb ⊢
      exact ⟨ihx hb.1, ihy hb.2⟩

/-- Lift a physical `Row F` to a logical `Row F` of length `numVars` by evaluating `σ v` for
each `v ∈ [0, numVars)`. -/
def liftRow [Field F] (numVars : Nat) (chipName : String) (σ : Var → ArithExpr F)
    (optRow : Row F) : Row F :=
  ⟨chipName, (List.range numVars).map fun v => (σ v).denote optRow.assignment⟩

@[simp] theorem liftRow_length [Field F] (numVars : Nat) (chipName : String)
    (σ : Var → ArithExpr F) (optRow : Row F) :
    (liftRow numVars chipName σ optRow).values.length = numVars := by
  simp [liftRow]

theorem liftRow_assignment_lt [Field F] {numVars : Nat} {chipName : String}
    {σ : Var → ArithExpr F} {optRow : Row F} {v : Var} (hv : v < numVars) :
    (liftRow numVars chipName σ optRow).assignment v = liftEnv σ optRow.assignment v := by
  simp [liftRow, Row.assignment, Scalar.Circuit.Row.assignment, liftEnv, hv]

theorem denote_liftRow_of_inBounds [Field F] {numVars : Nat} {chipName : String}
    {σ : Var → ArithExpr F} {optRow : Row F} {e : ArithExpr F}
    (hb : e.inBounds numVars = true) :
    e.denote (liftRow numVars chipName σ optRow).assignment =
      (e.subst σ).denote optRow.assignment := by
  rw [ArithExpr.denote_congr_inBounds (fun _ hv => liftRow_assignment_lt hv) hb,
    ← ArithExpr.eval_subst]

/-- Variable projection of a substitution `σ`: returns `p` when `σ v = .var p`, else `v`. -/
def substVar (σ : Var → ArithExpr F) (v : Var) : Var :=
  match σ v with
  | .var p => p
  | _ => v

theorem substVar_denote [Field F] {σ : Var → ArithExpr F} {v : Var} {env : Var → F}
    (hvar : (σ v).isVar = true) :
    env (substVar σ v) = (σ v).denote env := by
  cases h : σ v <;> simp [ArithExpr.isVar, Scalar.Circuit.ArithExpr.isVar, h] at hvar
  simp [substVar, h, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]

/-- Substitution on `Constraint F` (an alias for `ArithExpr.subst`). -/
abbrev Constraint.subst (σ : Var → ArithExpr F) (c : Constraint F) : Constraint F :=
  Scalar.Circuit.ArithExpr.subst σ c

/-- Substitution on `MutSend F` (substitutes `args`, `enable`, `timing.fst`, and projects
variable-only fields `result` and `timing.snd` via `substVar`). -/
def MutSend.subst (σ : Var → ArithExpr F) (s : MutSend F) : MutSend F :=
  { channel := s.channel
    args := s.args.map (MutWireValue.subst σ)
    result := s.result.map (substVar σ)
    timing := s.timing.map fun (tIn, tOut) => (tIn.subst σ, substVar σ tOut)
    enable := s.enable.subst σ }

/-- Substitution on `MutMemoryLookup F`. -/
def MutMemoryLookup.subst (σ : Var → ArithExpr F) (m : MutMemoryLookup F) : MutMemoryLookup F :=
  { address := m.address.subst σ
    value := m.value.subst σ
    enable := m.enable.subst σ }

/-- Substitution on `RamOp F`. -/
def RamOp.subst (σ : Var → ArithExpr F) (op : RamOp F) : RamOp F :=
  { kind := op.kind
    width := op.width
    address := op.address.subst σ
    prevTs := op.prevTs.subst σ
    curTs := op.curTs.subst σ
    oldValue := op.oldValue.subst σ
    newValue := op.newValue.subst σ
    enable := op.enable.subst σ }

/-- Substitution on `TsRangeCheck F`. -/
def TsRangeCheck.subst (σ : Var → ArithExpr F) (chk : TsRangeCheck F) : TsRangeCheck F :=
  { curTs := chk.curTs.subst σ
    prevTs := chk.prevTs.subst σ
    limbs := chk.limbs.map (substVar σ)
    enable := chk.enable.subst σ }

/-- Substitution on `Range48Check F`. -/
def Range48Check.subst (σ : Var → ArithExpr F) (rc : Range48Check F) : Range48Check F :=
  { value := rc.value.subst σ
    limbs := rc.limbs.map (substVar σ)
    enable := rc.enable.subst σ }

/-- Substitution on `SliceInitOp F`. -/
def SliceInitOp.subst (σ : Var → ArithExpr F) (op : SliceInitOp F) : SliceInitOp F :=
  { width := op.width
    tIn := op.tIn.subst σ
    len := op.len.subst σ
    init := op.init.subst σ
    base := op.base.subst σ
    tOut := op.tOut.subst σ
    enable := op.enable.subst σ }

mutual
  /-- Substitution on chronological `MutEvent F` trees. -/
  def MutEvent.subst (σ : Var → ArithExpr F) : MutEvent F → MutEvent F
    | .ram op => .ram (op.subst σ)
    | .call s => .call (s.subst σ)
    | .sliceInit op => .sliceInit (op.subst σ)
    | .choice arms => .choice (MutEvent.substArms σ arms)
  termination_by e => sizeOf e

  def MutEvent.substList (σ : Var → ArithExpr F) : List (MutEvent F) → List (MutEvent F)
    | [] => []
    | e :: es => e.subst σ :: MutEvent.substList σ es
  termination_by es => sizeOf es

  def MutEvent.substArms (σ : Var → ArithExpr F) :
      List (ArithExpr F × List (MutEvent F)) → List (ArithExpr F × List (MutEvent F))
    | [] => []
    | (sel, evs) :: rest => (sel.subst σ, MutEvent.substList σ evs) :: MutEvent.substArms σ rest
  termination_by arms => sizeOf arms
end

/-- Substitute every variable reference in a `MutChip F` through `σ`, targeting `newNumVars`
physical witness columns. -/
def MutChip.substVars (newNumVars : Nat) (σ : Var → ArithExpr F) (chip : MutChip F) :
    MutChip F :=
  { name := chip.name
    isMutable := chip.isMutable
    inputs := chip.inputs.map (MutWireValue.map (substVar σ))
    output := chip.output.subst σ
    tIn := chip.tIn.map (substVar σ)
    tOut := chip.tOut.map (ArithExpr.subst σ)
    numVars := newNumVars
    constraints := chip.constraints.map (ArithExpr.subst σ)
    sends := chip.sends.map (MutSend.subst σ)
    memory := chip.memory.map (MutMemoryLookup.subst σ)
    ramOps := chip.ramOps.map (RamOp.subst σ)
    tsChecks := chip.tsChecks.map (TsRangeCheck.subst σ)
    rangeChecks := chip.rangeChecks.map (Range48Check.subst σ)
    sliceInits := chip.sliceInits.map (SliceInitOp.subst σ)
    events := MutEvent.substList σ chip.events }

theorem RamOp.eval_subst [Field F] (σ : Var → ArithExpr F) (env : Var → F) (op : RamOp F) :
    (op.subst σ).eval env = op.eval (liftEnv σ env) := by
  simp [RamOp.subst, RamOp.eval, MutWireValue.subst, MutWireValue.map, List.map_map,
    Function.comp_def, ArithExpr.eval_subst]

theorem SliceInitOp.eval_subst [Field F] (σ : Var → ArithExpr F) (env : Var → F)
    (op : SliceInitOp F) :
    (op.subst σ).eval env = op.eval (liftEnv σ env) := by
  simp [SliceInitOp.subst, SliceInitOp.eval, MutWireValue.subst, MutWireValue.map, List.map_map,
    Function.comp_def, ArithExpr.eval_subst]

/-! ## 2. Structural Decidable Equality Helpers & Polynomial Ideal Entailment -/

/-- Sound structural equality test on `ArithExpr F`. -/
def arithExprEq [DecidableEq F] : ArithExpr F → ArithExpr F → Bool
  | .const a, .const b => decide (a = b)
  | .var a, .var b => decide (a = b)
  | .add a₁ b₁, .add a₂ b₂ => arithExprEq a₁ a₂ && arithExprEq b₁ b₂
  | .sub a₁ b₁, .sub a₂ b₂ => arithExprEq a₁ a₂ && arithExprEq b₁ b₂
  | .mul a₁ b₁, .mul a₂ b₂ => arithExprEq a₁ a₂ && arithExprEq b₁ b₂
  | _, _ => false

theorem arithExprEq_eq [DecidableEq F] : ∀ {a b : ArithExpr F}, arithExprEq a b = true → a = b
  | .const _, .const _, h => by simp [arithExprEq] at h; exact congrArg _ h
  | .var _, .var _, h => by simp [arithExprEq] at h; exact congrArg _ h
  | .add _ _, .add _ _, h => by
      simp only [arithExprEq, Bool.and_eq_true] at h
      rw [arithExprEq_eq h.1, arithExprEq_eq h.2]
  | .sub _ _, .sub _ _, h => by
      simp only [arithExprEq, Bool.and_eq_true] at h
      rw [arithExprEq_eq h.1, arithExprEq_eq h.2]
  | .mul _ _, .mul _ _, h => by
      simp only [arithExprEq, Bool.and_eq_true] at h
      rw [arithExprEq_eq h.1, arithExprEq_eq h.2]
  | .const _, .var _, h | .const _, .add _ _, h | .const _, .sub _ _, h | .const _, .mul _ _, h
  | .var _, .const _, h | .var _, .add _ _, h | .var _, .sub _ _, h | .var _, .mul _ _, h
  | .add _ _, .const _, h | .add _ _, .var _, h | .add _ _, .sub _ _, h | .add _ _, .mul _ _, h
  | .sub _ _, .const _, h | .sub _ _, .var _, h | .sub _ _, .add _ _, h | .sub _ _, .mul _ _, h
  | .mul _ _, .const _, h | .mul _ _, .var _, h | .mul _ _, .add _ _, h | .mul _ _, .sub _ _, h =>
      by simp [arithExprEq] at h

/-- Sound list equality helper parametrized by a sound element equality test. -/
def listEqBy (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqBy eq xs ys
  | _, _ => false

theorem listEqBy_eq {eq : α → α → Bool} (heq : ∀ {a b}, eq a b = true → a = b) :
    ∀ {xs ys : List α}, listEqBy eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [listEqBy, Bool.and_eq_true] at h
      rw [heq h.1, listEqBy_eq heq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [listEqBy] at h

def wireExprEq [DecidableEq F] (a b : MutWireValue (ArithExpr F)) : Bool :=
  decide (a.type = b.type) && listEqBy arithExprEq a.words b.words

theorem wireExprEq_eq [DecidableEq F] {a b : MutWireValue (ArithExpr F)}
    (h : wireExprEq a b = true) : a = b := by
  rcases a with ⟨ta, wa⟩
  rcases b with ⟨tb, wb⟩
  simp only [wireExprEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1, listEqBy_eq arithExprEq_eq h.2]

def ramOpEq [DecidableEq F] (a b : RamOp F) : Bool :=
  decide (a.kind = b.kind) && decide (a.width = b.width) &&
  arithExprEq a.address b.address && arithExprEq a.prevTs b.prevTs &&
  arithExprEq a.curTs b.curTs && wireExprEq a.oldValue b.oldValue &&
  wireExprEq a.newValue b.newValue && arithExprEq a.enable b.enable

theorem ramOpEq_eq [DecidableEq F] {a b : RamOp F} (h : ramOpEq a b = true) : a = b := by
  rcases a with ⟨k1, w1, ad1, pt1, ct1, ov1, nv1, e1⟩
  rcases b with ⟨k2, w2, ad2, pt2, ct2, ov2, nv2, e2⟩
  simp only [ramOpEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hk, hw⟩, had⟩, hpt⟩, hct⟩, hov⟩, hnv⟩, he⟩
  rw [hk, hw, arithExprEq_eq had, arithExprEq_eq hpt, arithExprEq_eq hct,
    wireExprEq_eq hov, wireExprEq_eq hnv, arithExprEq_eq he]

def mutSendEq [DecidableEq F] (a b : MutSend F) : Bool :=
  decide (a.channel = b.channel) && listEqBy wireExprEq a.args b.args &&
  decide (a.result = b.result) &&
  (match a.timing, b.timing with
   | none, none => true
   | some (t1, v1), some (t2, v2) => arithExprEq t1 t2 && decide (v1 = v2)
   | _, _ => false) &&
  arithExprEq a.enable b.enable

theorem mutSendEq_eq [DecidableEq F] {a b : MutSend F} (h : mutSendEq a b = true) : a = b := by
  rcases a with ⟨ch1, ar1, r1, tm1, e1⟩
  rcases b with ⟨ch2, ar2, r2, tm2, e2⟩
  simp only [mutSendEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hch, har⟩, hr⟩, htm⟩, he⟩
  have htm' : tm1 = tm2 := by
    cases tm1 with
    | none =>
        cases tm2 with
        | none => rfl
        | some _ => simp at htm
    | some p1 =>
        cases tm2 with
        | none => simp at htm
        | some p2 =>
            rcases p1 with ⟨t1, v1⟩
            rcases p2 with ⟨t2, v2⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
            rw [arithExprEq_eq htm.1, htm.2]
  rw [hch, listEqBy_eq wireExprEq_eq har, hr, htm', arithExprEq_eq he]

def sliceInitOpEq [DecidableEq F] (a b : SliceInitOp F) : Bool :=
  decide (a.width = b.width) && arithExprEq a.tIn b.tIn && arithExprEq a.len b.len &&
  wireExprEq a.init b.init && arithExprEq a.base b.base &&
  arithExprEq a.tOut b.tOut && arithExprEq a.enable b.enable

theorem sliceInitOpEq_eq [DecidableEq F] {a b : SliceInitOp F}
    (h : sliceInitOpEq a b = true) : a = b := by
  rcases a with ⟨w1, ti1, l1, i1, b1, to1, e1⟩
  rcases b with ⟨w2, ti2, l2, i2, b2, to2, e2⟩
  simp only [sliceInitOpEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hw, hti⟩, hl⟩, hi⟩, hb⟩, hto⟩, he⟩
  rw [hw, arithExprEq_eq hti, arithExprEq_eq hl, wireExprEq_eq hi,
    arithExprEq_eq hb, arithExprEq_eq hto, arithExprEq_eq he]

/-- Certificate witnessing membership of a polynomial `target` in the ideal generated by
`optConstraints`: `target ≡ ∑ (coeff, idx) ∈ terms, coeff * optConstraints[idx]`.
The empty list `[]` certifies polynomial identity `target ≡ 0`. -/
abbrev IdealProof (F : Type) := List (ArithExpr F × Nat)

/-- Construct the polynomial combination `∑ (coeff, idx), coeff * cs[idx]`. -/
def idealComb [Zero F] (cs : List (Constraint F)) : IdealProof F → ArithExpr F
  | [] => .const 0
  | (coeff, idx) :: rest =>
      .add (.mul coeff (cs.getD idx (.const 0))) (idealComb cs rest)

/-- Executable validator: checks every referenced constraint index is in bounds and that
`target` and `idealComb cs pf` have identical sparse polynomial normal forms. -/
def checkIdealZero [CommRing F] [DecidableEq F]
    (cs : List (Constraint F)) (target : ArithExpr F) (pf : IdealProof F) : Bool :=
  pf.all (fun p => decide (p.2 < cs.length)) &&
  Poly.Identical (Poly.ofExpr target) (Poly.ofExpr (idealComb cs pf))

/-- Executable equality check `lhs = rhs` modulo `cs`. -/
def checkIdealEq [CommRing F] [DecidableEq F]
    (cs : List (Constraint F)) (lhs rhs : ArithExpr F) (pf : IdealProof F) : Bool :=
  checkIdealZero cs (.sub lhs rhs) pf

theorem idealComb_denote_zero [Field F] {cs : List (Constraint F)} {a : Var → F}
    (hsat : Satisfies cs a) :
    ∀ pf : IdealProof F, pf.all (fun p => decide (p.2 < cs.length)) = true →
      (idealComb cs pf).denote a = 0
  | [], _ => rfl
  | (coeff, idx) :: rest, hok => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hmem : cs.getD idx (.const 0) ∈ cs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hok.1, Option.getD_some]
        exact List.getElem_mem hok.1
      have hc : (cs.getD idx (.const 0)).denote a = 0 := hsat _ hmem
      have hrest := idealComb_denote_zero hsat rest hok.2
      simp only [idealComb, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
      dsimp only [ArithExpr.denote] at hc hrest
      rw [hc, hrest]
      ring

/-- Soundness of `checkIdealZero`: any certified polynomial vanishes on every row satisfying `cs`. -/
theorem checkIdealZero_sound [Field F] [DecidableEq F] {cs : List (Constraint F)} {a : Var → F}
    {target : ArithExpr F} {pf : IdealProof F}
    (hsat : Satisfies cs a) (hok : checkIdealZero cs target pf = true) :
    target.denote a = 0 := by
  simp only [checkIdealZero, Bool.and_eq_true] at hok
  have heq := Poly.Identical.denote (a := a) hok.2
  rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at heq
  have hz := idealComb_denote_zero hsat pf hok.1
  dsimp only [ArithExpr.denote] at hz ⊢
  rw [heq, hz]

/-- Soundness of `checkIdealEq`: certified expressions evaluate identically on rows satisfying `cs`. -/
theorem checkIdealEq_sound [Field F] [DecidableEq F] {cs : List (Constraint F)} {a : Var → F}
    {lhs rhs : ArithExpr F} {pf : IdealProof F}
    (hsat : Satisfies cs a) (hok : checkIdealEq cs lhs rhs pf = true) :
    lhs.denote a = rhs.denote a :=
  sub_eq_zero.mp (checkIdealZero_sound hsat hok)

/-- Check `zip`-aligned lists of `(target, proof)` pairs against `cs`. -/
def checkAllIdealZero [CommRing F] [DecidableEq F] (cs : List (Constraint F)) :
    List (ArithExpr F) → List (IdealProof F) → Bool
  | [], [] => true
  | t :: ts, p :: ps => checkIdealZero cs t p && checkAllIdealZero cs ts ps
  | _, _ => false

theorem checkAllIdealZero_sound [Field F] [DecidableEq F] {cs : List (Constraint F)} {a : Var → F}
    (hsat : Satisfies cs a) :
    ∀ {ts : List (ArithExpr F)} {ps : List (IdealProof F)},
      checkAllIdealZero cs ts ps = true → ∀ t ∈ ts, t.denote a = 0
  | [], [], _, _, h => by cases h
  | t :: ts, p :: ps, hok, x, hx => by
      simp only [checkAllIdealZero, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact checkIdealZero_sound hsat hok.1
      · exact checkAllIdealZero_sound hsat hok.2 x hx'
  | [], _ :: _, hok, _, _ | _ :: _, [], hok, _, _ => by simp [checkAllIdealZero] at hok

/-- Check `zip`-aligned expression equality lists `(lhs_r, rhs_r)` with proofs `ps`. -/
def checkAllIdealEq [CommRing F] [DecidableEq F] (cs : List (Constraint F)) :
    List (ArithExpr F) → List (ArithExpr F) → List (IdealProof F) → Bool
  | [], [], [] => true
  | l :: ls, r :: rs, p :: ps => checkIdealEq cs l r p && checkAllIdealEq cs ls rs ps
  | _, _, _ => false

theorem checkAllIdealEq_sound [Field F] [DecidableEq F] {cs : List (Constraint F)} {a : Var → F}
    (hsat : Satisfies cs a) :
    ∀ {ls rs : List (ArithExpr F)} {ps : List (IdealProof F)},
      checkAllIdealEq cs ls rs ps = true → ls.map (·.denote a) = rs.map (·.denote a)
  | [], [], [], _ => rfl
  | l :: ls, r :: rs, p :: ps, hok => by
      simp only [checkAllIdealEq, Bool.and_eq_true] at hok
      simp [checkIdealEq_sound hsat hok.1, checkAllIdealEq_sound hsat hok.2]
  | [], [], _ :: _, hok | [], _ :: _, _, hok | _ :: _, [], _, hok | _ :: _, _ :: _, [], hok => by
      simp [checkAllIdealEq] at hok

/-! ## 3. Mutually Exclusive Lookup Merging (`MergedLookupGroup`, `mergedLookup_ledger_eq`) -/

/-- All ordered pairs `(x_i, x_j)` with `i < j`. -/
def upperPairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ upperPairs xs

/-- Symbolic sum `e_0 + e_1 + ... + e_{k-1}`. -/
def sumExprs [Zero F] : List (ArithExpr F) → ArithExpr F
  | [] => .const 0
  | [e] => e
  | e :: es => .add e (sumExprs es)

theorem sumExprs_denote [Field F] (a : Var → F) :
    ∀ es : List (ArithExpr F), (sumExprs es).denote a = (es.map (·.denote a)).sum
  | [] => by simp [sumExprs, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
  | [e] => by simp [sumExprs]
  | e :: e' :: es => by
      have ih := sumExprs_denote a (e' :: es)
      simp only [sumExprs, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- A group of `k` mutually exclusive original lookups `(enable_i, payload_i)` merged into ONE
physical lookup `(optEnable, optPayload)`. -/
structure MergedLookupGroup (F : Type) where
  optEnable : ArithExpr F
  optPayload : List (ArithExpr F)
  members : List (ArithExpr F × List (ArithExpr F))
  deriving Repr

/-- Proof certificate for a `MergedLookupGroup`:
- `sumProof`: certifies `optEnable = ∑_i enable_i`,
- `boolProofs`: for `members.length ≥ 2`, certifies `enable_i * (enable_i - 1) = 0`,
- `mutexProofs`: for `members.length ≥ 2`, certifies `enable_i * enable_j = 0` for all `i < j`
  (ordered by `upperPairs members`),
- `payloadProofs`: for each member `i` and coordinate `r`, certifies
  `enable_i * (optPayload[r] - payload_i[r]) = 0`. -/
structure MergedLookupCert (F : Type) where
  sumProof : IdealProof F
  boolProofs : List (IdealProof F) := []
  mutexProofs : List (IdealProof F) := []
  payloadProofs : List (List (IdealProof F))
  deriving Repr, Inhabited

/-- Check guarded payload agreement `en * (optPayload[r] - memPayload[r]) = 0` across coordinates. -/
def checkPayloadMux [CommRing F] [DecidableEq F] (cs : List (Constraint F))
    (en : ArithExpr F) : List (ArithExpr F) → List (ArithExpr F) → List (IdealProof F) → Bool
  | [], [], [] => true
  | o :: os, m :: ms, p :: ps =>
      checkIdealZero cs (.mul en (.sub o m)) p && checkPayloadMux cs en os ms ps
  | _, _, _ => false

theorem checkPayloadMux_sound [Field F] [DecidableEq F] {cs : List (Constraint F)} {a : Var → F}
    (hsat : Satisfies cs a) {en : ArithExpr F} (hen : en.denote a ≠ 0) :
    ∀ {os ms : List (ArithExpr F)} {ps : List (IdealProof F)},
      checkPayloadMux cs en os ms ps = true → os.map (·.denote a) = ms.map (·.denote a)
  | [], [], [], _ => rfl
  | o :: os, m :: ms, p :: ps, hok => by
      simp only [checkPayloadMux, Bool.and_eq_true] at hok
      have h0 : en.denote a * (o.denote a - m.denote a) = 0 := checkIdealZero_sound hsat hok.1
      have ho : o.denote a = m.denote a :=
        sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hen)
      simp [ho, checkPayloadMux_sound hsat hen hok.2]
  | [], [], _ :: _, hok | [], _ :: _, _, hok | _ :: _, [], _, hok | _ :: _, _ :: _, [], hok => by
      simp [checkPayloadMux] at hok

def checkMembersPayloadMux [CommRing F] [DecidableEq F] (cs : List (Constraint F))
    (optPayload : List (ArithExpr F)) :
    List (ArithExpr F × List (ArithExpr F)) → List (List (IdealProof F)) → Bool
  | [], [] => true
  | (en, p) :: ms, pf :: pfs =>
      checkPayloadMux cs en optPayload p pf && checkMembersPayloadMux cs optPayload ms pfs
  | _, _ => false

theorem checkMembersPayloadMux_sound [Field F] [DecidableEq F] {cs : List (Constraint F)}
    {a : Var → F} (hsat : Satisfies cs a) {optPayload : List (ArithExpr F)} :
    ∀ {ms : List (ArithExpr F × List (ArithExpr F))} {pfs : List (List (IdealProof F))},
      checkMembersPayloadMux cs optPayload ms pfs = true →
      ∀ m ∈ ms, m.1.denote a ≠ 0 → optPayload.map (·.denote a) = m.2.map (·.denote a)
  | [], [], _, _, hm, _ => by cases hm
  | (en, p) :: ms, pf :: pfs, hok, x, hx, hen => by
      simp only [checkMembersPayloadMux, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact checkPayloadMux_sound hsat hen hok.1
      · exact checkMembersPayloadMux_sound hsat hok.2 x hx' hen
  | [], _ :: _, hok, _, _, _ | _ :: _, [], hok, _, _, _ => by simp [checkMembersPayloadMux] at hok

/-- Executable validator for a `MergedLookupGroup` against `cs`.
For singleton groups (`members.length ≤ 1`), booleanity and mutual exclusion are not required
(only `optEnable = en` and `en * (optPayload - payload) = 0`). For `members.length ≥ 2`, checks
sum of enables, booleanity of every enable, pairwise mutual exclusion, and guarded payload muxing. -/
def checkMergedLookupGroup [CommRing F] [DecidableEq F] (cs : List (Constraint F))
    (g : MergedLookupGroup F) (cert : MergedLookupCert F) : Bool :=
  let enables := g.members.map Prod.fst
  let sumOk := checkIdealEq cs g.optEnable (sumExprs enables) cert.sumProof
  let muxOk := checkMembersPayloadMux cs g.optPayload g.members cert.payloadProofs
  if g.members.length ≤ 1 then
    sumOk && muxOk
  else
    let boolPolys := enables.map fun e => ArithExpr.mul e (.sub e (.const 1))
    let mutexPolys := (upperPairs enables).map fun (e₁, e₂) => ArithExpr.mul e₁ e₂
    sumOk && muxOk &&
      checkAllIdealZero cs boolPolys cert.boolProofs &&
      checkAllIdealZero cs mutexPolys cert.mutexProofs

/-- Semantic validity of a `MergedLookupGroup` on an assignment `a`: either at most 1 member
with matching enable & guarded payload, or `≥ 2` mutually exclusive boolean members. -/
def MergedLookupGroup.ValidOn [Field F] (g : MergedLookupGroup F) (a : Var → F) : Prop :=
  g.optEnable.denote a = (g.members.map fun m => m.1.denote a).sum ∧
  (∀ m ∈ g.members, m.1.denote a ≠ 0 → g.optPayload.map (·.denote a) = m.2.map (·.denote a)) ∧
  (g.members.length ≤ 1 ∨
    ((∀ m ∈ g.members, m.1.denote a = 0 ∨ m.1.denote a = 1) ∧
     (∀ p ∈ upperPairs (g.members.map Prod.fst), p.1.denote a * p.2.denote a = 0)))

theorem checkMergedLookupGroup_sound [Field F] [DecidableEq F] {cs : List (Constraint F)}
    {a : Var → F} {g : MergedLookupGroup F} {cert : MergedLookupCert F}
    (hsat : Satisfies cs a) (hok : checkMergedLookupGroup cs g cert = true) :
    g.ValidOn a := by
  unfold checkMergedLookupGroup at hok
  dsimp only at hok
  split_ifs at hok with hle
  · simp only [Bool.and_eq_true] at hok
    have hsum := checkIdealEq_sound hsat hok.1
    rw [sumExprs_denote, List.map_map] at hsum
    exact ⟨hsum, checkMembersPayloadMux_sound hsat hok.2, Or.inl hle⟩
  · simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hsumOk, hmuxOk⟩, hboolOk⟩, hmutexOk⟩
    have hsum := checkIdealEq_sound hsat hsumOk
    rw [sumExprs_denote, List.map_map] at hsum
    refine ⟨hsum, checkMembersPayloadMux_sound hsat hmuxOk, Or.inr ⟨?_, ?_⟩⟩
    · intro m hm
      have h0 := checkAllIdealZero_sound hsat hboolOk
        (ArithExpr.mul m.1 (.sub m.1 (.const 1)))
        (List.mem_map.mpr ⟨m.1, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩)
      simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at h0
      exact h0
    · intro p hp
      have h0 := checkAllIdealZero_sound hsat hmutexOk
        (ArithExpr.mul p.1 p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using h0

private theorem mem_upperPairs_cons_fst {x : α} {xs : List α} {y : α} (hy : y ∈ xs) :
    (x, y) ∈ upperPairs (x :: xs) := by
  simp only [upperPairs, List.mem_append, List.mem_map]
  exact Or.inl ⟨y, hy, rfl⟩

/-- Auxiliary mutex-list induction: given boolean, pairwise mutually exclusive members with
guarded payload agreement, the single merged lookup matches the sum of members under ANY
projection `proj : List F → β` and scalar `sign : F`. -/
private theorem mutex_members_map_ledger_eq {β : Type} [Field F] [DecidableEq β]
    (a : Var → F) (proj : List F → β) (sign : F) (optPayload : List (ArithExpr F)) :
    ∀ (ms : List (ArithExpr F × List (ArithExpr F))),
      (∀ m ∈ ms, m.1.denote a ≠ 0 → optPayload.map (·.denote a) = m.2.map (·.denote a)) →
      (∀ m ∈ ms, m.1.denote a = 0 ∨ m.1.denote a = 1) →
      (∀ p ∈ upperPairs (ms.map Prod.fst), p.1.denote a * p.2.denote a = 0) →
      Finsupp.single (proj (optPayload.map (·.denote a)))
          (sign * (ms.map fun m => m.1.denote a).sum) =
        (ms.map fun m =>
          Finsupp.single (proj (m.2.map (·.denote a))) (sign * m.1.denote a)).sum
  | [], _, _, _ => by simp
  | m :: rest, hmux, hbool, hmutex => by
      have hmBool := hbool m (by simp)
      have hrestMux : ∀ x ∈ rest, x.1.denote a ≠ 0 →
          optPayload.map (·.denote a) = x.2.map (·.denote a) :=
        fun x hx => hmux x (List.mem_cons_of_mem _ hx)
      have hrestBool : ∀ x ∈ rest, x.1.denote a = 0 ∨ x.1.denote a = 1 :=
        fun x hx => hbool x (List.mem_cons_of_mem _ hx)
      have hrestMutex : ∀ p ∈ upperPairs (rest.map Prod.fst), p.1.denote a * p.2.denote a = 0 :=
        fun p hp => hmutex p (by simp [upperPairs, hp])
      rcases hmBool with hm0 | hm1
      · simp only [List.map_cons, List.sum_cons, hm0, zero_add, mul_zero, Finsupp.single_zero]
        exact mutex_members_map_ledger_eq a proj sign optPayload rest
          hrestMux hrestBool hrestMutex
      · have hrestZero : ∀ x ∈ rest, x.1.denote a = 0 := by
          intro x hx
          have hpair : (m.1, x.1) ∈ upperPairs ((m :: rest).map Prod.fst) :=
            mem_upperPairs_cons_fst (List.mem_map.mpr ⟨x, hx, rfl⟩)
          simpa [hm1] using hmutex (m.1, x.1) hpair
        have hsumZero : (rest.map fun x => x.1.denote a).sum = 0 :=
          List.sum_eq_zero fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
            exact hrestZero x hx
        have hlegZero : (rest.map fun x =>
            Finsupp.single (proj (x.2.map (·.denote a))) (sign * x.1.denote a)).sum = 0 :=
          List.sum_eq_zero fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
            simp [hrestZero x hx]
        have hpay : optPayload.map (·.denote a) = m.2.map (·.denote a) :=
          hmux m (by simp) (by simp [hm1])
        simp only [List.map_cons, List.sum_cons, hm1, hsumZero, add_zero, hlegZero, hpay]

/-- **Projected Merged Lookup Ledger Equality (`mergedLookup_map_ledger_eq`):**
Under `g.ValidOn a`, for ANY tuple projection `proj : List F → β` and scalar `sign : F`, the
single merged lookup `(optEnable, optPayload)` contributes the exact sum of the `k` original
lookups `(enable_i, payload_i)`. -/
theorem mergedLookup_map_ledger_eq {β : Type} [Field F] [DecidableEq β]
    {g : MergedLookupGroup F} {a : Var → F} (hval : g.ValidOn a)
    (proj : List F → β) (sign : F) :
    Finsupp.single (proj (g.optPayload.map (·.denote a))) (sign * g.optEnable.denote a) =
      (g.members.map fun m =>
        Finsupp.single (proj (m.2.map (·.denote a))) (sign * m.1.denote a)).sum := by
  rcases hval with ⟨hsum, hmux, hle | ⟨hbool, hmutex⟩⟩
  · rw [hsum]
    cases hm : g.members with
    | nil => simp
    | cons m rest =>
        cases rest with
        | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            by_cases hen : m.1.denote a = 0
            · simp [hen]
            · have hp := hmux m (by simp [hm]) hen
              rw [hp]
        | cons _ _ =>
            simp [hm] at hle
  · rw [hsum]
    exact mutex_members_map_ledger_eq a proj sign g.optPayload g.members hmux hbool hmutex

/-- **Key Merged Lookup Ledger Equality (`mergedLookup_ledger_eq`):**
For ANY valid assignment `a` of `opt`, the field-valued LogUp ledger contributed by ONE merged
lookup `(optEnable, optPayload)` equals the EXACT sum of the `k` original lookups. -/
theorem mergedLookup_ledger_eq [Field F] [DecidableEq F]
    {g : MergedLookupGroup F} {a : Var → F} (hval : g.ValidOn a) (sign : F := 1) :
    Finsupp.single (g.optPayload.map (·.denote a)) (sign * g.optEnable.denote a) =
      (g.members.map fun m =>
        Finsupp.single (m.2.map (·.denote a)) (sign * m.1.denote a)).sum :=
  mergedLookup_map_ledger_eq hval id sign

/-- Active-member equivalence for any valid `MergedLookupGroup`: whenever any original member
`m` is nonzero (`m.enable ≠ 0`), the merged lookup has the EXACT same enable and evaluated
payload. -/
theorem mergedLookup_member_active_eq [Field F] {g : MergedLookupGroup F} {a : Var → F}
    (hval : g.ValidOn a) {m : ArithExpr F × List (ArithExpr F)}
    (hm : m ∈ g.members) (hen : m.1.denote a ≠ 0) :
    g.optEnable.denote a = m.1.denote a ∧
    g.optPayload.map (·.denote a) = m.2.map (·.denote a) := by
  rcases hval with ⟨hsum, hmux, hle | ⟨hbool, hmutex⟩⟩
  · refine ⟨?_, hmux m hm hen⟩
    cases hms : g.members with
    | nil => simp [hms] at hm
    | cons x rest =>
        cases rest with
        | nil =>
            simp only [hms, List.mem_singleton] at hm
            subst hm
            simpa [hms] using hsum
        | cons _ _ => simp [hms] at hle
  · refine ⟨?_, hmux m hm hen⟩
    rw [hsum]
    have go : ∀ (ms : List (ArithExpr F × List (ArithExpr F))),
        (∀ x ∈ ms, x.1.denote a = 0 ∨ x.1.denote a = 1) →
        (∀ p ∈ upperPairs (ms.map Prod.fst), p.1.denote a * p.2.denote a = 0) →
        ∀ x ∈ ms, x.1.denote a ≠ 0 → (ms.map fun y => y.1.denote a).sum = x.1.denote a := by
      intro ms
      induction ms with
      | nil => intro _ _ _ h; cases h
      | cons hd tl ih =>
          intro hb hmu x hx hne
          have hhd := hb hd (by simp)
          have htlb : ∀ y ∈ tl, y.1.denote a = 0 ∨ y.1.denote a = 1 :=
            fun y hy => hb y (List.mem_cons_of_mem _ hy)
          have htlmu : ∀ p ∈ upperPairs (tl.map Prod.fst), p.1.denote a * p.2.denote a = 0 :=
            fun p hp => hmu p (by simp [upperPairs, hp])
          rcases List.mem_cons.mp hx with hxeq | hxtl
          · rw [hxeq] at hne ⊢
            have hhd1 : hd.1.denote a = 1 := hhd.resolve_left hne
            have htl0 : (tl.map fun y => y.1.denote a).sum = 0 :=
              List.sum_eq_zero fun v hv => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
                have hpair : (hd.1, y.1) ∈ upperPairs ((hd :: tl).map Prod.fst) :=
                  mem_upperPairs_cons_fst (List.mem_map.mpr ⟨y, hy, rfl⟩)
                simpa [hhd1] using hmu (hd.1, y.1) hpair
            simp [hhd1, htl0]
          · have hx1 : x.1.denote a = 1 := (htlb x hxtl).resolve_left hne
            have hpair : (hd.1, x.1) ∈ upperPairs ((hd :: tl).map Prod.fst) :=
              mem_upperPairs_cons_fst (List.mem_map.mpr ⟨x, hxtl, rfl⟩)
            have hhd0 : hd.1.denote a = 0 := by simpa [hx1] using hmu (hd.1, x.1) hpair
            simp only [List.map_cons, List.sum_cons, hhd0, zero_add]
            exact ih htlb htlmu x hxtl hne
    exact go g.members hbool hmutex m hm hen

/-- Active-list equality (`enable = 1`) for a valid `MergedLookupGroup`. -/
theorem mergedLookup_active_eq_one [Field F] [DecidableEq F]
    {g : MergedLookupGroup F} {a : Var → F} (hval : g.ValidOn a) :
    (if g.optEnable.denote a = 1 then [g.optPayload.map (·.denote a)] else []) =
      g.members.flatMap fun m =>
        if m.1.denote a = 1 then [m.2.map (·.denote a)] else [] := by
  rcases hval with ⟨hsum, hmux, hle | ⟨hbool, hmutex⟩⟩
  · cases hms : g.members with
    | nil =>
        have h0 : g.optEnable.denote a = 0 := by simpa [hms] using hsum
        simp [h0]
    | cons m rest =>
        cases rest with
        | nil =>
            have heq : g.optEnable.denote a = m.1.denote a := by simpa [hms] using hsum
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, heq]
            by_cases h1 : m.1.denote a = 1
            · have hp := hmux m (by simp [hms]) (by simp [h1])
              simp [h1, hp]
            · simp [h1]
        | cons _ _ => simp [hms] at hle
  · rw [hsum]
    have go : ∀ (ms : List (ArithExpr F × List (ArithExpr F))),
        (∀ x ∈ ms, x.1.denote a ≠ 0 → g.optPayload.map (·.denote a) = x.2.map (·.denote a)) →
        (∀ x ∈ ms, x.1.denote a = 0 ∨ x.1.denote a = 1) →
        (∀ p ∈ upperPairs (ms.map Prod.fst), p.1.denote a * p.2.denote a = 0) →
        (if (ms.map fun m => m.1.denote a).sum = 1 then [g.optPayload.map (·.denote a)] else []) =
          ms.flatMap fun m => if m.1.denote a = 1 then [m.2.map (·.denote a)] else [] := by
      intro ms
      induction ms with
      | nil => intro _ _ _; simp
      | cons hd tl ih =>
          intro hm hb hmu
          have htlM : ∀ x ∈ tl, x.1.denote a ≠ 0 →
              g.optPayload.map (·.denote a) = x.2.map (·.denote a) :=
            fun x hx => hm x (List.mem_cons_of_mem _ hx)
          have htlB : ∀ x ∈ tl, x.1.denote a = 0 ∨ x.1.denote a = 1 :=
            fun x hx => hb x (List.mem_cons_of_mem _ hx)
          have htlMu : ∀ p ∈ upperPairs (tl.map Prod.fst), p.1.denote a * p.2.denote a = 0 :=
            fun p hp => hmu p (by simp [upperPairs, hp])
          rcases hb hd (by simp) with h0 | h1
          · simp only [List.map_cons, List.sum_cons, h0, zero_add, List.flatMap_cons,
              zero_ne_one, ↓reduceIte, List.nil_append]
            exact ih htlM htlB htlMu
          · have htlZero : ∀ x ∈ tl, x.1.denote a = 0 := by
              intro x hx
              have hpair : (hd.1, x.1) ∈ upperPairs ((hd :: tl).map Prod.fst) :=
                mem_upperPairs_cons_fst (List.mem_map.mpr ⟨x, hx, rfl⟩)
              simpa [h1] using hmu (hd.1, x.1) hpair
            have hsumZ : (tl.map fun x => x.1.denote a).sum = 0 :=
              List.sum_eq_zero fun v hv => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
                exact htlZero x hx
            have hflatZ : (tl.flatMap fun m =>
                if m.1.denote a = 1 then [m.2.map (·.denote a)] else []) = [] :=
              List.flatMap_eq_nil_iff.mpr fun x hx => by simp [htlZero x hx]
            have hp := hm hd (by simp) (by simp [h1])
            simp [h1, hsumZ, hflatZ, hp]
    exact go g.members hmux hbool hmutex

/-- Active-list equality (`enable ≠ 0`) for a valid `MergedLookupGroup`. -/
theorem mergedLookup_active_ne_zero [Field F] [DecidableEq F]
    {g : MergedLookupGroup F} {a : Var → F} (hval : g.ValidOn a) :
    (if g.optEnable.denote a ≠ 0 then [g.optPayload.map (·.denote a)] else []) =
      g.members.flatMap fun m =>
        if m.1.denote a ≠ 0 then [m.2.map (·.denote a)] else [] := by
  rcases hval with ⟨hsum, hmux, hle | ⟨hbool, hmutex⟩⟩
  · cases hms : g.members with
    | nil =>
        have h0 : g.optEnable.denote a = 0 := by simpa [hms] using hsum
        simp [h0]
    | cons m rest =>
        cases rest with
        | nil =>
            have heq : g.optEnable.denote a = m.1.denote a := by simpa [hms] using hsum
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, heq]
            by_cases h0 : m.1.denote a = 0
            · simp [h0]
            · have hp := hmux m (by simp [hms]) h0
              simp [h0, hp]
        | cons _ _ => simp [hms] at hle
  · have hEqOne := mergedLookup_active_eq_one ⟨hsum, hmux, Or.inr ⟨hbool, hmutex⟩⟩
    have hoptBool : g.optEnable.denote a = 0 ∨ g.optEnable.denote a = 1 := by
      by_cases hex : ∃ m ∈ g.members, m.1.denote a ≠ 0
      · obtain ⟨m, hm, hne⟩ := hex
        have h1 : m.1.denote a = 1 := (hbool m hm).resolve_left hne
        have heq := (mergedLookup_member_active_eq ⟨hsum, hmux, Or.inr ⟨hbool, hmutex⟩⟩ hm hne).1
        exact Or.inr (heq.trans h1)
      · push Not at hex
        left
        rw [hsum]
        exact List.sum_eq_zero fun v hv => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
          exact hex m hm
    have hLhs : (if g.optEnable.denote a ≠ 0 then [g.optPayload.map (·.denote a)] else []) =
        (if g.optEnable.denote a = 1 then [g.optPayload.map (·.denote a)] else []) := by
      rcases hoptBool with h0 | h1
      · simp [h0]
      · simp [h1]
    have hRhs : (g.members.flatMap fun m =>
        if m.1.denote a ≠ 0 then [m.2.map (·.denote a)] else []) =
        (g.members.flatMap fun m =>
        if m.1.denote a = 1 then [m.2.map (·.denote a)] else []) := by
      apply List.flatMap_congr
      intro m hm
      rcases hbool m hm with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hLhs, hRhs, hEqOne]

/-! ## 4. Six-Bus `MutChip.rowLedgers` and Exact Match with `MultiStark.lowerMutChip` -/

/-- Exact 6-bus per-row LogUp ledger bundle of a `MutChip F`. -/
structure MutRowLedgers (F : Type) [Zero F] where
  call : Ledger F
  rom : Ledger F
  ram : Ledger F
  alloc : Ledger F
  range16 : Ledger F
  sliceInit : Ledger F

/-- Assignment-level `MutChip.receive` matching `MutChip.receive row = chip.receiveAssign row.assignment`. -/
def MutChip.receiveAssign [Field F] (chip : MutChip F) (a : Var → F) : MutMessage F :=
  { channel := chip.name
    args := chip.inputs.map (MutWireValue.map a)
    result := chip.output.map (ArithExpr.denote a)
    timing := match chip.tIn, chip.tOut with
      | some v, some e => some (a v, e.denote a)
      | _, _ => none }

@[simp] theorem MutChip.receive_eq_receiveAssign [Field F] (chip : MutChip F) (row : Row F) :
    chip.receive row = chip.receiveAssign row.assignment := rfl

/-- Exact 6-bus per-row LogUp ledgers (`CALL`, `ROM`, `RAM`, `ALLOC`, `RANGE16`, `SLICE_INIT`)
of a `MutChip F` on row assignment `a`, given `callableId` and receive multiplicity `recvMult`. -/
noncomputable def MutChip.rowLedgers [Field F] [DecidableEq F]
    (callableId : String → Nat) (recvMult : F) (chip : MutChip F) (a : Var → F) :
    MutRowLedgers F where
  call :=
    Finsupp.single (encodeMutMessage callableId (chip.receiveAssign a)) (-recvMult) +
    (chip.sends.map fun s =>
      Finsupp.single (encodeMutMessage callableId (s.message a)) (s.enable.denote a)).sum
  rom :=
    (chip.memory.map fun m =>
      Finsupp.single
        ([(romTag : F), (m.value.words.length : F), m.address.denote a] ++
          m.value.words.map (ArithExpr.denote a))
        (m.enable.denote a)).sum
  ram :=
    (chip.ramOps.map fun op =>
      (if op.kind ≠ .alloc then
        Finsupp.single
          (encodeRamTuple (op.width, op.address.denote a, op.prevTs.denote a,
            op.oldValue.words.map (ArithExpr.denote a)))
          (-(op.enable.denote a))
      else 0) +
      Finsupp.single
        (encodeRamTuple (op.width, op.address.denote a, op.curTs.denote a,
          op.newValue.words.map (ArithExpr.denote a)))
        (op.enable.denote a)).sum
  alloc :=
    (chip.ramOps.map fun op =>
      if op.kind = .alloc then
        Finsupp.single (encodeAllocTuple (op.width, op.address.denote a)) (-(op.enable.denote a))
      else 0).sum
  range16 :=
    (chip.tsChecks.flatMap fun chk =>
      chk.limbs.map fun v =>
        Finsupp.single (encodeRange16Tuple (a v)) (chk.enable.denote a)).sum +
    (chip.rangeChecks.flatMap fun rc =>
      rc.limbs.map fun v =>
        Finsupp.single (encodeRange16Tuple (a v)) (rc.enable.denote a)).sum
  sliceInit :=
    (chip.sliceInits.map fun op =>
      Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval a)))
        (op.enable.denote a)).sum

private theorem evalExpr_lowerPoly_row [Field F] (tr : CircuitTrace F) (r : Nat)
    (e : ArithExpr F) :
    tr.evalExpr r (lowerPoly e) = e.denote (tr.mainRow r) := by
  simpa [CircuitTrace.evalExpr] using
    Aiur.MultiStarkSpec.eval_lowerPoly (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
      (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
      (if r + 1 < tr.height then 1 else 0) e

private theorem eval_mutChipReceiveArgs [Field F] (callableId : String → Nat)
    {chip : MutChip F} (hwf : chip.wellFormed = true) (tr : CircuitTrace F) (r : Nat) :
    (mutChipReceiveArgs callableId chip).map (tr.evalExpr r) =
      encodeMutMessage callableId (chip.receiveAssign (tr.mainRow r)) := by
  simp only [MutChip.wellFormed, Bool.and_eq_true] at hwf
  have hmut := hwf.1.1.1.1.1.1.1.1.2
  unfold mutChipReceiveArgs encodeMutMessage MutChip.receiveAssign
  cases hM : chip.isMutable <;> cases hI : chip.tIn <;> cases hO : chip.tOut <;>
    simp only [hM, hI, hO] at hmut ⊢
  all_goals try exact absurd hmut Bool.false_ne_true
  · simp [List.map_append, List.map_map, List.map_flatMap, Function.comp_def, MutWireValue.map,
      List.flatMap_map, CircuitTrace.evalExpr, AirExpr.eval, Aiur.MultiStarkSpec.eval_lowerPoly]
  · simp [List.map_append, List.map_map, List.map_flatMap, Function.comp_def, MutWireValue.map,
      List.flatMap_map, CircuitTrace.evalExpr, AirExpr.eval, Aiur.MultiStarkSpec.eval_lowerPoly]

private theorem airLookupLedger_lowerMutSend [Field F] [DecidableEq F]
    (callableId : String → Nat) (tr : CircuitTrace F) (r : Nat) (s : MutSend F) :
    airLookupLedger tr r (lowerMutSend callableId s) =
      Finsupp.single (encodeMutMessage callableId (s.message (tr.mainRow r)))
        (s.enable.denote (tr.mainRow r)) := by
  unfold airLookupLedger lowerMutSend AirLookup.push encodeMutMessage MutSend.message
  cases hT : s.timing with
  | none =>
      simp [List.map_append, List.map_map, List.map_flatMap, Function.comp_def, MutWireValue.map,
        List.flatMap_map, CircuitTrace.evalExpr, AirExpr.eval, Aiur.MultiStarkSpec.eval_lowerPoly]
  | some p =>
      rcases p with ⟨tIn, tOut⟩
      simp [List.map_append, List.map_map, List.map_flatMap, Function.comp_def, MutWireValue.map,
        List.flatMap_map, CircuitTrace.evalExpr, AirExpr.eval, Aiur.MultiStarkSpec.eval_lowerPoly]

private theorem airLookupLedger_lowerMutRomAccess [Field F] [DecidableEq F]
    (tr : CircuitTrace F) (r : Nat) (m : MutMemoryLookup F) :
    airLookupLedger tr r (lowerMutRomAccess m) =
      Finsupp.single
        ([(romTag : F), (m.value.words.length : F), m.address.denote (tr.mainRow r)] ++
          m.value.words.map (ArithExpr.denote (tr.mainRow r)))
        (m.enable.denote (tr.mainRow r)) := by
  unfold airLookupLedger lowerMutRomAccess AirLookup.push
  simp [List.map_append, List.map_map, Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval,
    Aiur.MultiStarkSpec.eval_lowerPoly]

/-- `MutChip.rowLedgers` coincides 1-for-1 with the 6-bus decomposition of
`MultiStark.lowerMutChip` on every active row (`tr.mainRow r chip.numVars = 1`). -/
theorem MutChip.rowLedgers_eq_lowerMutChip_active [Field F] [DecidableEq F]
    (hsmall : OfflineRam.SmallCast F 7) (callableId : String → Nat) (noMemoize : Bool)
    {chip : MutChip F} (hwf : chip.wellFormed = true)
    (tr : CircuitTrace F) (r : Nat) (hact : tr.mainRow r chip.numVars = 1) :
    let w := tr.mainRow r
    let L := inputRowLedger (lowerMutChip callableId noMemoize chip) tr r
    let recvMult := if chip.usesFixedActiveReceive noMemoize then (1 : F) else w (chip.numVars + 1)
    let rl := chip.rowLedgers callableId recvMult w
    restrictBus callTag L = rl.call ∧
    restrictBus romTag L = rl.rom ∧
    restrictBus allocTag L = rl.alloc ∧
    restrictBus ramTag L = rl.ram ∧
    restrictBus range16Tag L = rl.range16 ∧
    restrictBus sliceInitTag L = rl.sliceInit := by
  have hbus := MultiStark.lowerMutChip_active_rowLedger_buses hsmall callableId noMemoize chip tr r hact
  rcases hbus with ⟨hCall, hRom, hAlloc, hRam, hR16, hSi⟩
  refine ⟨?_, ?_, hAlloc, hRam, hR16, hSi⟩
  · rw [hCall]
    simp only [MutChip.rowLedgers, eval_mutChipReceiveArgs callableId hwf tr r]
    congr 1
    · split_ifs <;> rfl
    · congr 1
      apply List.map_congr_left
      intro s _
      exact airLookupLedger_lowerMutSend callableId tr r s
  · rw [hRom]
    simp only [MutChip.rowLedgers]
    congr 1
    apply List.map_congr_left
    intro m _
    exact airLookupLedger_lowerMutRomAccess tr r m

/-! ## 5. Event-Tree Leaf Extraction & Guard Soundness -/

mutual
  def MutEvent.ramLeaves : MutEvent F → List (RamOp F)
    | .ram op => [op]
    | .call _ => []
    | .sliceInit _ => []
    | .choice arms => MutEvent.armsRamLeaves arms
  termination_by e => sizeOf e

  def MutEvent.listRamLeaves : List (MutEvent F) → List (RamOp F)
    | [] => []
    | e :: es => e.ramLeaves ++ MutEvent.listRamLeaves es
  termination_by es => sizeOf es

  def MutEvent.armsRamLeaves : List (ArithExpr F × List (MutEvent F)) → List (RamOp F)
    | [] => []
    | (_, evs) :: rest => MutEvent.listRamLeaves evs ++ MutEvent.armsRamLeaves rest
  termination_by arms => sizeOf arms
end

mutual
  def MutEvent.callLeaves : MutEvent F → List (MutSend F)
    | .ram _ => []
    | .call s => [s]
    | .sliceInit _ => []
    | .choice arms => MutEvent.armsCallLeaves arms
  termination_by e => sizeOf e

  def MutEvent.listCallLeaves : List (MutEvent F) → List (MutSend F)
    | [] => []
    | e :: es => e.callLeaves ++ MutEvent.listCallLeaves es
  termination_by es => sizeOf es

  def MutEvent.armsCallLeaves : List (ArithExpr F × List (MutEvent F)) → List (MutSend F)
    | [] => []
    | (_, evs) :: rest => MutEvent.listCallLeaves evs ++ MutEvent.armsCallLeaves rest
  termination_by arms => sizeOf arms
end

mutual
  def MutEvent.sliceInitLeaves : MutEvent F → List (SliceInitOp F)
    | .ram _ => []
    | .call _ => []
    | .sliceInit op => [op]
    | .choice arms => MutEvent.armsSliceInitLeaves arms
  termination_by e => sizeOf e

  def MutEvent.listSliceInitLeaves : List (MutEvent F) → List (SliceInitOp F)
    | [] => []
    | e :: es => e.sliceInitLeaves ++ MutEvent.listSliceInitLeaves es
  termination_by es => sizeOf es

  def MutEvent.armsSliceInitLeaves : List (ArithExpr F × List (MutEvent F)) → List (SliceInitOp F)
    | [] => []
    | (_, evs) :: rest => MutEvent.listSliceInitLeaves evs ++ MutEvent.armsSliceInitLeaves rest
  termination_by arms => sizeOf arms
end

mutual
  /-- Guard polynomials `leaf.enable * (1 - g)` for every enclosing `.choice` selector `g`
  along the path to a leaf event. Vanishing of these polynomials guarantees that an inactive
  arm (`g ≠ 1`) forces every leaf enable inside that arm to be `0`. -/
  def MutEvent.leafGuardPolys [One F] (guards : List (ArithExpr F)) :
      MutEvent F → List (ArithExpr F)
    | .ram op => guards.map fun g => .mul op.enable (.sub (.const 1) g)
    | .call s => guards.map fun g => .mul s.enable (.sub (.const 1) g)
    | .sliceInit op => guards.map fun g => .mul op.enable (.sub (.const 1) g)
    | .choice arms => MutEvent.armsLeafGuardPolys guards arms
  termination_by e => sizeOf e

  def MutEvent.listLeafGuardPolys [One F] (guards : List (ArithExpr F)) :
      List (MutEvent F) → List (ArithExpr F)
    | [] => []
    | e :: es => e.leafGuardPolys guards ++ MutEvent.listLeafGuardPolys guards es
  termination_by es => sizeOf es

  def MutEvent.armsLeafGuardPolys [One F] (guards : List (ArithExpr F)) :
      List (ArithExpr F × List (MutEvent F)) → List (ArithExpr F)
    | [] => []
    | (sel, evs) :: rest =>
        MutEvent.listLeafGuardPolys (sel :: guards) evs ++ MutEvent.armsLeafGuardPolys guards rest
  termination_by arms => sizeOf arms
end

private theorem leafGuardPolys_mono_mem [One F] {g : ArithExpr F} {gs : List (ArithExpr F)} :
    (∀ e : MutEvent F, ∀ p ∈ e.leafGuardPolys gs, p ∈ e.leafGuardPolys (g :: gs)) ∧
    (∀ es : List (MutEvent F), ∀ p ∈ MutEvent.listLeafGuardPolys gs es,
      p ∈ MutEvent.listLeafGuardPolys (g :: gs) es) := by
  suffices h :
      (∀ e : MutEvent F, ∀ gs₁ gs₂ : List (ArithExpr F), (∀ x ∈ gs₁, x ∈ gs₂) →
        ∀ p ∈ e.leafGuardPolys gs₁, p ∈ e.leafGuardPolys gs₂) ∧
      (∀ es : List (MutEvent F), ∀ gs₁ gs₂ : List (ArithExpr F), (∀ x ∈ gs₁, x ∈ gs₂) →
        ∀ p ∈ MutEvent.listLeafGuardPolys gs₁ es, p ∈ MutEvent.listLeafGuardPolys gs₂ es) ∧
      (∀ arms : List (ArithExpr F × List (MutEvent F)), ∀ gs₁ gs₂ : List (ArithExpr F),
        (∀ x ∈ gs₁, x ∈ gs₂) →
        ∀ p ∈ MutEvent.armsLeafGuardPolys gs₁ arms, p ∈ MutEvent.armsLeafGuardPolys gs₂ arms) by
    exact ⟨fun e => h.1 e gs (g :: gs) (fun _ hx => List.mem_cons_of_mem _ hx),
           fun es => h.2.1 es gs (g :: gs) (fun _ hx => List.mem_cons_of_mem _ hx)⟩
  have hmut : ∀ n : Nat,
      (∀ e : MutEvent F, sizeOf e ≤ n → ∀ gs₁ gs₂, (∀ x ∈ gs₁, x ∈ gs₂) →
        ∀ p ∈ e.leafGuardPolys gs₁, p ∈ e.leafGuardPolys gs₂) ∧
      (∀ es : List (MutEvent F), sizeOf es ≤ n → ∀ gs₁ gs₂, (∀ x ∈ gs₁, x ∈ gs₂) →
        ∀ p ∈ MutEvent.listLeafGuardPolys gs₁ es, p ∈ MutEvent.listLeafGuardPolys gs₂ es) ∧
      (∀ arms : List (ArithExpr F × List (MutEvent F)), sizeOf arms ≤ n → ∀ gs₁ gs₂,
        (∀ x ∈ gs₁, x ∈ gs₂) →
        ∀ p ∈ MutEvent.armsLeafGuardPolys gs₁ arms, p ∈ MutEvent.armsLeafGuardPolys gs₂ arms) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun e h => by cases e <;> simp at h,
                fun es h => by cases es <;> simp at h,
                fun arms h => by cases arms <;> simp at h⟩
    | succ n ih =>
        refine ⟨?_, ?_, ?_⟩
        · intro e hsz gs₁ gs₂ hsub p hp
          cases e with
          | ram op =>
              simp only [MutEvent.leafGuardPolys, List.mem_map] at hp ⊢
              obtain ⟨x, hx, rfl⟩ := hp; exact ⟨x, hsub x hx, rfl⟩
          | call s =>
              simp only [MutEvent.leafGuardPolys, List.mem_map] at hp ⊢
              obtain ⟨x, hx, rfl⟩ := hp; exact ⟨x, hsub x hx, rfl⟩
          | sliceInit op =>
              simp only [MutEvent.leafGuardPolys, List.mem_map] at hp ⊢
              obtain ⟨x, hx, rfl⟩ := hp; exact ⟨x, hsub x hx, rfl⟩
          | choice arms =>
              simp only [MutEvent.leafGuardPolys] at hp ⊢
              exact ih.2.2 arms (by simp at hsz; omega) gs₁ gs₂ hsub p hp
        · intro es hsz gs₁ gs₂ hsub p hp
          cases es with
          | nil => simp [MutEvent.listLeafGuardPolys] at hp
          | cons e rest =>
              simp only [MutEvent.listLeafGuardPolys, List.mem_append] at hp ⊢
              rcases hp with h1 | h2
              · exact Or.inl (ih.1 e (by simp at hsz; omega) gs₁ gs₂ hsub p h1)
              · exact Or.inr (ih.2.1 rest (by simp at hsz; omega) gs₁ gs₂ hsub p h2)
        · intro arms hsz gs₁ gs₂ hsub p hp
          match arms with
          | [] => simp [MutEvent.armsLeafGuardPolys] at hp
          | (sel, evs) :: rest =>
              simp only [MutEvent.armsLeafGuardPolys, List.mem_append] at hp ⊢
              rcases hp with h1 | h2
              · left
                refine ih.2.1 evs (by simp at hsz; omega) (sel :: gs₁) (sel :: gs₂) ?_ p h1
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hsub x hx')
              · right
                exact ih.2.2 rest (by simp at hsz; omega) gs₁ gs₂ hsub p h2
  exact ⟨fun e => (hmut (sizeOf e)).1 e le_rfl,
         fun es => (hmut (sizeOf es)).2.1 es le_rfl,
         fun arms => (hmut (sizeOf arms)).2.2 arms le_rfl⟩

private theorem leafGuard_kills_leaves [Field F] (a : Var → F) (g : ArithExpr F)
    (hg : g.denote a ≠ 1) :
    (∀ e : MutEvent F, ∀ gs, g ∈ gs → (∀ p ∈ e.leafGuardPolys gs, p.denote a = 0) →
      (∀ op ∈ e.ramLeaves, op.enable.denote a = 0) ∧
      (∀ s ∈ e.callLeaves, s.enable.denote a = 0) ∧
      (∀ op ∈ e.sliceInitLeaves, op.enable.denote a = 0)) ∧
    (∀ es : List (MutEvent F), ∀ gs, g ∈ gs →
      (∀ p ∈ MutEvent.listLeafGuardPolys gs es, p.denote a = 0) →
      (∀ op ∈ MutEvent.listRamLeaves es, op.enable.denote a = 0) ∧
      (∀ s ∈ MutEvent.listCallLeaves es, s.enable.denote a = 0) ∧
      (∀ op ∈ MutEvent.listSliceInitLeaves es, op.enable.denote a = 0)) := by
  have h1g : (1 : F) - g.denote a ≠ 0 := sub_ne_zero.mpr hg.symm
  have hmut : ∀ n : Nat,
      (∀ e : MutEvent F, sizeOf e ≤ n → ∀ gs, g ∈ gs →
        (∀ p ∈ e.leafGuardPolys gs, p.denote a = 0) →
        (∀ op ∈ e.ramLeaves, op.enable.denote a = 0) ∧
        (∀ s ∈ e.callLeaves, s.enable.denote a = 0) ∧
        (∀ op ∈ e.sliceInitLeaves, op.enable.denote a = 0)) ∧
      (∀ es : List (MutEvent F), sizeOf es ≤ n → ∀ gs, g ∈ gs →
        (∀ p ∈ MutEvent.listLeafGuardPolys gs es, p.denote a = 0) →
        (∀ op ∈ MutEvent.listRamLeaves es, op.enable.denote a = 0) ∧
        (∀ s ∈ MutEvent.listCallLeaves es, s.enable.denote a = 0) ∧
        (∀ op ∈ MutEvent.listSliceInitLeaves es, op.enable.denote a = 0)) ∧
      (∀ arms : List (ArithExpr F × List (MutEvent F)), sizeOf arms ≤ n → ∀ gs, g ∈ gs →
        (∀ p ∈ MutEvent.armsLeafGuardPolys gs arms, p.denote a = 0) →
        (∀ op ∈ MutEvent.armsRamLeaves arms, op.enable.denote a = 0) ∧
        (∀ s ∈ MutEvent.armsCallLeaves arms, s.enable.denote a = 0) ∧
        (∀ op ∈ MutEvent.armsSliceInitLeaves arms, op.enable.denote a = 0)) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun e h => by cases e <;> simp at h,
                fun es h => by cases es <;> simp at h,
                fun arms h => by cases arms <;> simp at h⟩
    | succ n ih =>
        refine ⟨?_, ?_, ?_⟩
        · intro e hsz gs hmem hz
          cases e with
          | ram op =>
              have h0 := hz (.mul op.enable (.sub (.const 1) g))
                (by simp only [MutEvent.leafGuardPolys]; exact List.mem_map.mpr ⟨g, hmem, rfl⟩)
              simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, mul_eq_zero] at h0
              have hop0 : op.enable.denote a = 0 := h0.resolve_right h1g
              refine ⟨fun x hx => by simp [MutEvent.ramLeaves] at hx; subst hx; exact hop0,
                      fun _ hx => by simp [MutEvent.callLeaves] at hx,
                      fun _ hx => by simp [MutEvent.sliceInitLeaves] at hx⟩
          | call s =>
              have h0 := hz (.mul s.enable (.sub (.const 1) g))
                (by simp only [MutEvent.leafGuardPolys]; exact List.mem_map.mpr ⟨g, hmem, rfl⟩)
              simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, mul_eq_zero] at h0
              have hs0 : s.enable.denote a = 0 := h0.resolve_right h1g
              refine ⟨fun _ hx => by simp [MutEvent.ramLeaves] at hx,
                      fun x hx => by simp [MutEvent.callLeaves] at hx; subst hx; exact hs0,
                      fun _ hx => by simp [MutEvent.sliceInitLeaves] at hx⟩
          | sliceInit op =>
              have h0 := hz (.mul op.enable (.sub (.const 1) g))
                (by simp only [MutEvent.leafGuardPolys]; exact List.mem_map.mpr ⟨g, hmem, rfl⟩)
              simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, mul_eq_zero] at h0
              have hop0 : op.enable.denote a = 0 := h0.resolve_right h1g
              refine ⟨fun _ hx => by simp [MutEvent.ramLeaves] at hx,
                      fun _ hx => by simp [MutEvent.callLeaves] at hx,
                      fun x hx => by simp [MutEvent.sliceInitLeaves] at hx; subst hx; exact hop0⟩
          | choice arms =>
              simp only [MutEvent.ramLeaves, MutEvent.callLeaves, MutEvent.sliceInitLeaves]
              exact ih.2.2 arms (by simp at hsz; omega) gs hmem
                (fun p hp => hz p (by simpa [MutEvent.leafGuardPolys] using hp))
        · intro es hsz gs hmem hz
          cases es with
          | nil =>
              refine ⟨fun _ h => by simp [MutEvent.listRamLeaves] at h,
                      fun _ h => by simp [MutEvent.listCallLeaves] at h,
                      fun _ h => by simp [MutEvent.listSliceInitLeaves] at h⟩
          | cons e rest =>
              have h1 := ih.1 e (by simp at hsz; omega) gs hmem
                (fun p hp => hz p (by simp [MutEvent.listLeafGuardPolys, hp]))
              have h2 := ih.2.1 rest (by simp at hsz; omega) gs hmem
                (fun p hp => hz p (by simp [MutEvent.listLeafGuardPolys, hp]))
              refine ⟨fun x hx => by
                        simp only [MutEvent.listRamLeaves, List.mem_append] at hx
                        exact hx.elim (h1.1 x) (h2.1 x),
                      fun x hx => by
                        simp only [MutEvent.listCallLeaves, List.mem_append] at hx
                        exact hx.elim (h1.2.1 x) (h2.2.1 x),
                      fun x hx => by
                        simp only [MutEvent.listSliceInitLeaves, List.mem_append] at hx
                        exact hx.elim (h1.2.2 x) (h2.2.2 x)⟩
        · intro arms hsz gs hmem hz
          match arms with
          | [] =>
              refine ⟨fun _ h => by simp [MutEvent.armsRamLeaves] at h,
                      fun _ h => by simp [MutEvent.armsCallLeaves] at h,
                      fun _ h => by simp [MutEvent.armsSliceInitLeaves] at h⟩
          | (sel, evs) :: rest =>
              have h1 := ih.2.1 evs (by simp at hsz; omega) (sel :: gs)
                (List.mem_cons_of_mem _ hmem)
                (fun p hp => hz p (by simp [MutEvent.armsLeafGuardPolys, hp]))
              have h2 := ih.2.2 rest (by simp at hsz; omega) gs hmem
                (fun p hp => hz p (by simp [MutEvent.armsLeafGuardPolys, hp]))
              refine ⟨fun x hx => by
                        simp only [MutEvent.armsRamLeaves, List.mem_append] at hx
                        exact hx.elim (h1.1 x) (h2.1 x),
                      fun x hx => by
                        simp only [MutEvent.armsCallLeaves, List.mem_append] at hx
                        exact hx.elim (h1.2.1 x) (h2.2.1 x),
                      fun x hx => by
                        simp only [MutEvent.armsSliceInitLeaves, List.mem_append] at hx
                        exact hx.elim (h1.2.2 x) (h2.2.2 x)⟩
  exact ⟨fun e => (hmut (sizeOf e)).1 e le_rfl,
         fun es => (hmut (sizeOf es)).2.1 es le_rfl⟩

/-- When every guard polynomial `leaf.enable * (1 - sel)` vanishes on `a`, flattening
`MutEvent.activeRamOps`, `MutEvent.activeSliceInits`, and `MutEvent.activeEvents` (for calls)
coincides exactly with filtering the leaf lists by each leaf's own `enable`. -/
theorem MutEvent.active_eq_filter_leaves [Field F] [DecidableEq F] (a : Var → F)
    (es : List (MutEvent F))
    (hguards : ∀ p ∈ MutEvent.listLeafGuardPolys [] es, p.denote a = 0) :
    MutEvent.activeRamOps a es =
      (MutEvent.listRamLeaves es).filter (fun op => decide (op.enable.denote a = 1)) ∧
    MutEvent.activeSliceInits a es =
      (MutEvent.listSliceInitLeaves es).filter (fun op => decide (op.enable.denote a ≠ 0)) ∧
    ((MutEvent.activeEvents a es).filterMap fun
        | .call s => s.callClaim? a
        | .ram _ | .sliceInit _ => none) =
      (MutEvent.listCallLeaves es).filterMap (fun s =>
        if s.enable.denote a = 1 then s.callClaim? a else none) := by
  have hmut : ∀ n : Nat,
      (∀ e : MutEvent F, sizeOf e ≤ n →
        (∀ p ∈ e.leafGuardPolys [], p.denote a = 0) →
        e.activeRamOpsOf a =
          e.ramLeaves.filter (fun op => decide (op.enable.denote a = 1)) ∧
        e.activeSliceInitsOf a =
          e.sliceInitLeaves.filter (fun op => decide (op.enable.denote a ≠ 0)) ∧
        ((e.activeEventsOf a).filterMap fun
            | .call s => s.callClaim? a
            | .ram _ | .sliceInit _ => none) =
          e.callLeaves.filterMap (fun s =>
            if s.enable.denote a = 1 then s.callClaim? a else none)) ∧
      (∀ es' : List (MutEvent F), sizeOf es' ≤ n →
        (∀ p ∈ MutEvent.listLeafGuardPolys [] es', p.denote a = 0) →
        MutEvent.activeRamOps a es' =
          (MutEvent.listRamLeaves es').filter (fun op => decide (op.enable.denote a = 1)) ∧
        MutEvent.activeSliceInits a es' =
          (MutEvent.listSliceInitLeaves es').filter (fun op => decide (op.enable.denote a ≠ 0)) ∧
        ((MutEvent.activeEvents a es').filterMap fun
            | .call s => s.callClaim? a
            | .ram _ | .sliceInit _ => none) =
          (MutEvent.listCallLeaves es').filterMap (fun s =>
            if s.enable.denote a = 1 then s.callClaim? a else none)) ∧
      (∀ arms : List (ArithExpr F × List (MutEvent F)), sizeOf arms ≤ n →
        (∀ p ∈ MutEvent.armsLeafGuardPolys [] arms, p.denote a = 0) →
        MutEvent.activeRamOpsArms a arms =
          (MutEvent.armsRamLeaves arms).filter (fun op => decide (op.enable.denote a = 1)) ∧
        MutEvent.activeSliceInitsArms a arms =
          (MutEvent.armsSliceInitLeaves arms).filter (fun op => decide (op.enable.denote a ≠ 0)) ∧
        ((MutEvent.activeEventsArms a arms).filterMap fun
            | .call s => s.callClaim? a
            | .ram _ | .sliceInit _ => none) =
          (MutEvent.armsCallLeaves arms).filterMap (fun s =>
            if s.enable.denote a = 1 then s.callClaim? a else none)) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun e h => by cases e <;> simp at h,
                fun es' h => by cases es' <;> simp at h,
                fun arms h => by cases arms <;> simp at h⟩
    | succ n ih =>
        refine ⟨?_, ?_, ?_⟩
        · intro e hsz hz
          cases e with
          | ram op =>
              simp only [MutEvent.activeRamOpsOf, MutEvent.ramLeaves,
                MutEvent.activeSliceInitsOf, MutEvent.sliceInitLeaves,
                MutEvent.activeEventsOf, MutEvent.callLeaves]
              by_cases h1 : op.enable.denote a = 1 <;> simp [h1]
          | call s =>
              simp only [MutEvent.activeRamOpsOf, MutEvent.ramLeaves,
                MutEvent.activeSliceInitsOf, MutEvent.sliceInitLeaves,
                MutEvent.activeEventsOf, MutEvent.callLeaves]
              by_cases h1 : s.enable.denote a = 1
              · cases hc : s.callClaim? a <;> simp [h1, hc]
              · simp [h1]
          | sliceInit op =>
              simp only [MutEvent.activeRamOpsOf, MutEvent.ramLeaves,
                MutEvent.activeSliceInitsOf, MutEvent.sliceInitLeaves,
                MutEvent.activeEventsOf, MutEvent.callLeaves]
              by_cases h0 : op.enable.denote a = 0 <;> simp [h0]
          | choice arms =>
              simp only [MutEvent.activeRamOpsOf, MutEvent.ramLeaves,
                MutEvent.activeSliceInitsOf, MutEvent.sliceInitLeaves,
                MutEvent.activeEventsOf, MutEvent.callLeaves]
              exact ih.2.2 arms (by simp at hsz; omega)
                (fun p hp => hz p (by simpa [MutEvent.leafGuardPolys] using hp))
        · intro es' hsz hz
          cases es' with
          | nil =>
              simp [MutEvent.listRamLeaves, MutEvent.listSliceInitLeaves, MutEvent.listCallLeaves]
          | cons e rest =>
              have h1 := ih.1 e (by simp at hsz; omega)
                (fun p hp => hz p (by simp [MutEvent.listLeafGuardPolys, hp]))
              have h2 := ih.2.1 rest (by simp at hsz; omega)
                (fun p hp => hz p (by simp [MutEvent.listLeafGuardPolys, hp]))
              simp only [MutEvent.activeRamOps_cons, MutEvent.listRamLeaves, List.filter_append,
                MutEvent.activeSliceInits_cons, MutEvent.listSliceInitLeaves,
                MutEvent.activeEvents_cons, MutEvent.listCallLeaves, List.filterMap_append]
              exact ⟨by rw [h1.1, h2.1], by rw [h1.2.1, h2.2.1], by rw [h1.2.2, h2.2.2]⟩
        · intro arms hsz hz
          match arms with
          | [] =>
              simp [MutEvent.activeRamOpsArms, MutEvent.armsRamLeaves,
                MutEvent.activeSliceInitsArms, MutEvent.armsSliceInitLeaves,
                MutEvent.activeEventsArms, MutEvent.armsCallLeaves]
          | (sel, evs) :: rest =>
              have hrest := ih.2.2 rest (by simp at hsz; omega)
                (fun p hp => hz p (by simp [MutEvent.armsLeafGuardPolys, hp]))
              have hevsGuards : ∀ p ∈ MutEvent.listLeafGuardPolys [sel] evs, p.denote a = 0 :=
                fun p hp => hz p (by simp [MutEvent.armsLeafGuardPolys, hp])
              simp only [MutEvent.activeRamOpsArms, MutEvent.armsRamLeaves, List.filter_append,
                MutEvent.activeSliceInitsArms, MutEvent.armsSliceInitLeaves,
                MutEvent.activeEventsArms, MutEvent.armsCallLeaves, List.filterMap_append]
              by_cases hsel : sel.denote a = 1
              · have hevs0 : ∀ p ∈ MutEvent.listLeafGuardPolys [] evs, p.denote a = 0 :=
                  fun p hp => hevsGuards p (leafGuardPolys_mono_mem.2 evs p hp)
                have hevs := ih.2.1 evs (by simp at hsz; omega) hevs0
                simp only [hsel, ↓reduceIte]
                exact ⟨by rw [hevs.1, hrest.1], by rw [hevs.2.1, hrest.2.1],
                  by rw [hevs.2.2, hrest.2.2]⟩
              · have hkill := (leafGuard_kills_leaves a sel hsel).2 evs [sel] (by simp) hevsGuards
                have hramNil : (MutEvent.listRamLeaves evs).filter
                    (fun op => decide (op.enable.denote a = 1)) = [] :=
                  List.filter_eq_nil_iff.mpr fun op hop => by simp [hkill.1 op hop]
                have hsiNil : (MutEvent.listSliceInitLeaves evs).filter
                    (fun op => decide (op.enable.denote a ≠ 0)) = [] :=
                  List.filter_eq_nil_iff.mpr fun op hop => by simp [hkill.2.2 op hop]
                have hcallNil : (MutEvent.listCallLeaves evs).filterMap
                    (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) = [] := by
                  have hgo : ∀ l : List (MutSend F), (∀ s ∈ l, s.enable.denote a = 0) →
                      l.filterMap (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) = [] := by
                    intro l hl
                    induction l with
                    | nil => rfl
                    | cons s ss ihs =>
                        simp [hl s (by simp), ihs (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                  exact hgo _ hkill.2.1
                simp only [hsel, ↓reduceIte, List.nil_append, List.filterMap_nil]
                rw [hramNil, hsiNil, hcallNil, List.nil_append, List.nil_append, List.nil_append]
                exact hrest
  exact (hmut (sizeOf es)).2.1 es le_rfl hguards

/-! ## 6. Generic Bus-Partition Validator & `checkMutChipOpt` -/

/-- One merged group targeting an `opt` bus entry: lists the indices of original entries merged
into it along with their `MergedLookupCert`. -/
structure BusGroupCert (F : Type) where
  origIndices : List Nat
  cert : MergedLookupCert F
  deriving Repr

/-- Partition check: `groups` (one per `opt` item) plus `dropped` (dead original items with
`enable = 0`) form an exact disjoint cover of `0 .. origLen - 1`. -/
def checkBusPartition [CommRing F] [DecidableEq F]
    (cs : List (Constraint F))
    (origItems : List α) (optItems : List β)
    (metaMatch : α → β → Bool)
    (origEnable : α → ArithExpr F) (origPayload : α → List (ArithExpr F))
    (optEnable : β → ArithExpr F) (optPayload : β → List (ArithExpr F))
    (groups : List (BusGroupCert F)) (dropped : List (Nat × IdealProof F)) : Bool :=
  let allOrig := groups.flatMap (·.origIndices) ++ dropped.map Prod.fst
  let coverOk :=
    decide (groups.length = optItems.length) &&
    decide allOrig.Nodup &&
    decide (allOrig.length = origItems.length) &&
    allOrig.all (fun i => decide (i < origItems.length))
  let groupsOk := (optItems.zip groups).all fun (optIt, grp) =>
    grp.origIndices.all (fun i =>
      match origItems[i]? with
      | some origIt => metaMatch origIt optIt
      | none => false) &&
    let members := grp.origIndices.filterMap fun i =>
      (origItems[i]?).map fun origIt => (origEnable origIt, origPayload origIt)
    checkMergedLookupGroup cs ⟨optEnable optIt, optPayload optIt, members⟩ grp.cert
  let droppedOk := dropped.all fun (i, pf) =>
    match origItems[i]? with
    | some origIt => checkIdealZero cs (origEnable origIt) pf
    | none => false
  coverOk && groupsOk && droppedOk

/-- Helper: a `Nodup` list of length `n` whose elements are all `< n` is a permutation of
`List.range n`. -/
private theorem perm_range_of_nodup_len {xs : List Nat} {n : Nat}
    (hnodup : xs.Nodup) (hlen : xs.length = n) (hlt : ∀ x ∈ xs, x < n) :
    xs.Perm (List.range n) := by
  have hsub : xs.toFinset ⊆ (List.range n).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact List.mem_range.mpr (hlt x hx)
  have hcard : (List.range n).toFinset.card ≤ xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range,
        List.toFinset_card_of_nodup hnodup, hlen]
  have heq : xs.toFinset = (List.range n).toFinset := Finset.eq_of_subset_of_card_le hsub hcard
  rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range]
  intro x
  rw [← List.mem_toFinset, ← List.mem_toFinset, heq]

/-- Helper: `origItems` equals `(List.range origItems.length).filterMap (origItems[·]?)`. -/
private theorem range_filterMap_getElem? (xs : List α) :
    (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
        List.getElem?_cons_zero, List.filterMap_map]
      exact congrArg (x :: ·) ih

private theorem filterMap_map_opt (f : α → Option β) (g : β → γ) (xs : List α) :
    xs.filterMap (fun x => (f x).map g) = (xs.filterMap f).map g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filterMap_cons]
      cases f x <;> simp [ih]

private theorem list_sum_swap {M : Type*} [AddCommMonoid M]
    (xs : List α) (ys : List β) (f : α → β → M) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ihy]
          ac_rfl

private theorem list_map_add_sum {M : Type*} [AddCommMonoid M]
    (xs : List α) (f g : α → M) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

private theorem perm_flatMap_of_forall₂ {α β γ : Type*} {xs : List α} {ys : List β}
    {f : α → List γ} {g : β → List γ}
    (h : List.Forall₂ (fun x y => (f x).Perm (g y)) xs ys) :
    (xs.flatMap f).Perm (ys.flatMap g) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons hxy _ ih =>
      simp only [List.flatMap_cons]
      exact hxy.append ih

private theorem perm_flatMap_right {α β : Type*} {xs ys : List α} (f : α → List β)
    (h : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact (List.perm_append_comm.append_right _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_zip_eq {M : Type*} [AddCommMonoid M] {xs : List α} {ys : List β}
    (hlen : ys.length = xs.length) (f : α → M) (g : β → M)
    (heq : ∀ p ∈ xs.zip ys, f p.1 = g p.2) :
    (xs.map f).sum = (ys.map g).sum := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hxy : f x = g y := heq (x, y) (by simp)
          have hrest : ∀ p ∈ xs.zip ys, f p.1 = g p.2 :=
            fun p hp => heq p (List.mem_cons_of_mem _ hp)
          simp only [List.map_cons, List.sum_cons, hxy, ih hlen hrest]

private theorem perm_flatMap_zip {xs : List α} {ys : List β}
    (hlen : ys.length = xs.length) (f : α → List γ) (g : β → List γ)
    (heq : ∀ p ∈ xs.zip ys, (f p.1).Perm (g p.2)) :
    (xs.flatMap f).Perm (ys.flatMap g) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact List.Perm.refl _
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hxy : (f x).Perm (g y) := heq (x, y) (by simp)
          have hrest : ∀ p ∈ xs.zip ys, (f p.1).Perm (g p.2) :=
            fun p hp => heq p (List.mem_cons_of_mem _ hp)
          simp only [List.flatMap_cons]
          exact hxy.append (ih hlen hrest)

private theorem filterMap_flatMap_indices (f : Nat → Option α) (gs : List (BusGroupCert F)) :
    (gs.flatMap (·.origIndices)).filterMap f = gs.flatMap (fun g => g.origIndices.filterMap f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [List.filterMap_append, ih]

private theorem sum_flatMap_eq {M : Type*} [AddCommMonoid M] (xs : List α) (f : α → List M) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem mutWireValue_eq {α : Type} {a b : MutWireValue α}
    (ht : a.type = b.type) (hw : a.words = b.words) : a = b := by
  cases a; cases b; cases ht; cases hw; rfl

/-- Structural unpacking of `checkBusPartition = true` on any assignment satisfying `cs`. -/
private theorem checkBusPartition_unpack [Field F] [DecidableEq F]
    {cs : List (Constraint F)} {a : Var → F} (hsat : Satisfies cs a)
    {origItems : List α} {optItems : List β}
    {metaMatch : α → β → Bool}
    {origEnable : α → ArithExpr F} {origPayload : α → List (ArithExpr F)}
    {optEnable : β → ArithExpr F} {optPayload : β → List (ArithExpr F)}
    {groups : List (BusGroupCert F)} {dropped : List (Nat × IdealProof F)}
    (hok : checkBusPartition cs origItems optItems metaMatch
      origEnable origPayload optEnable optPayload groups dropped = true) :
    groups.length = optItems.length ∧
    ((groups.flatMap (·.origIndices) ++ dropped.map Prod.fst).filterMap (fun i => origItems[i]?)).Perm
      origItems ∧
    (∀ p ∈ optItems.zip groups,
      let gItems := p.2.origIndices.filterMap (fun i => origItems[i]?)
      (∀ x ∈ gItems, metaMatch x p.1 = true) ∧
      MergedLookupGroup.ValidOn
        ⟨optEnable p.1, optPayload p.1, gItems.map fun x => (origEnable x, origPayload x)⟩ a) ∧
    (∀ x ∈ (dropped.map Prod.fst).filterMap (fun i => origItems[i]?),
      (origEnable x).denote a = 0) := by
  unfold checkBusPartition at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨hlen, hnodup⟩, hlenAll⟩, hltAll⟩, hgroupsOk⟩, hdropOk⟩
  have hpermRange :
      (groups.flatMap (·.origIndices) ++ dropped.map Prod.fst).Perm (List.range origItems.length) :=
    perm_range_of_nodup_len hnodup hlenAll hltAll
  have hpermItems :
      ((groups.flatMap (·.origIndices) ++ dropped.map Prod.fst).filterMap
        (fun i => origItems[i]?)).Perm origItems := by
    simpa only [range_filterMap_getElem?] using hpermRange.filterMap (fun i => origItems[i]?)
  refine ⟨hlen, hpermItems, ?_, ?_⟩
  · intro p hp
    have hpg := hgroupsOk p hp
    rcases hpg with ⟨hmeta, hmlg⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, hget⟩ := List.mem_filterMap.mp hx
      have hm := hmeta i hi
      rw [hget] at hm
      exact hm
    · have hmemEq :
          (p.2.origIndices.filterMap fun i =>
            (origItems[i]?).map fun origIt => (origEnable origIt, origPayload origIt)) =
          (p.2.origIndices.filterMap (fun i => origItems[i]?)).map
            (fun x => (origEnable x, origPayload x)) :=
        filterMap_map_opt (fun i => origItems[i]?) _ p.2.origIndices
      rw [← hmemEq]
      exact checkMergedLookupGroup_sound hsat hmlg
  · intro x hx
    obtain ⟨i, hi, hget⟩ := List.mem_filterMap.mp hx
    obtain ⟨⟨j, pf⟩, hmem, rfl⟩ := List.mem_map.mp hi
    have hd := hdropOk (j, pf) hmem
    rw [hget] at hd
    exact checkIdealZero_sound hsat hd

/-- Generic `AddCommMonoid` sum preservation across a certified `checkBusPartition`. -/
private theorem checkBusPartition_sum_eq {M : Type*} [AddCommMonoid M] [Field F] [DecidableEq F]
    {cs : List (Constraint F)} {a : Var → F} (hsat : Satisfies cs a)
    {origItems : List α} {optItems : List β}
    {metaMatch : α → β → Bool}
    {origEnable : α → ArithExpr F} {origPayload : α → List (ArithExpr F)}
    {optEnable : β → ArithExpr F} {optPayload : β → List (ArithExpr F)}
    {groups : List (BusGroupCert F)} {dropped : List (Nat × IdealProof F)}
    (hok : checkBusPartition cs origItems optItems metaMatch
      origEnable origPayload optEnable optPayload groups dropped = true)
    (origEntry : α → M) (optEntry : β → M)
    (hZero : ∀ x, (origEnable x).denote a = 0 → origEntry x = 0)
    (hGroup : ∀ optIt (gItems : List α),
      (∀ x ∈ gItems, metaMatch x optIt = true) →
      MergedLookupGroup.ValidOn
        ⟨optEnable optIt, optPayload optIt, gItems.map fun x => (origEnable x, origPayload x)⟩ a →
      optEntry optIt = (gItems.map origEntry).sum) :
    (origItems.map origEntry).sum = (optItems.map optEntry).sum := by
  obtain ⟨hlen, hperm, hgrps, hdrop⟩ := checkBusPartition_unpack hsat hok
  rw [← (hperm.map origEntry).sum_eq, List.filterMap_append, List.map_append, List.sum_append]
  have hdropZero : (((dropped.map Prod.fst).filterMap (fun i => origItems[i]?)).map origEntry).sum = 0 :=
    List.sum_eq_zero fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact hZero x (hdrop x hx)
  rw [hdropZero, add_zero]
  have hflat :
      (((groups.flatMap (·.origIndices)).filterMap (fun i => origItems[i]?)).map origEntry).sum =
      (groups.map fun grp =>
        ((grp.origIndices.filterMap (fun i => origItems[i]?)).map origEntry).sum).sum := by
    rw [filterMap_flatMap_indices, List.map_flatMap, sum_flatMap_eq]
  rw [hflat]
  exact (sum_zip_eq hlen optEntry
    (fun grp => ((grp.origIndices.filterMap (fun i => origItems[i]?)).map origEntry).sum)
    (fun p hp => hGroup p.1 _ (hgrps p hp).1 (hgrps p hp).2)).symm

/-- Generic active-list permutation preservation across a certified `checkBusPartition`. -/
private theorem checkBusPartition_active_perm [Field F] [DecidableEq F]
    {cs : List (Constraint F)} {a : Var → F} (hsat : Satisfies cs a)
    {origItems : List α} {optItems : List β}
    {metaMatch : α → β → Bool}
    {origEnable : α → ArithExpr F} {origPayload : α → List (ArithExpr F)}
    {optEnable : β → ArithExpr F} {optPayload : β → List (ArithExpr F)}
    {groups : List (BusGroupCert F)} {dropped : List (Nat × IdealProof F)}
    (hok : checkBusPartition cs origItems optItems metaMatch
      origEnable origPayload optEnable optPayload groups dropped = true)
    (origAct : α → List γ) (optAct : β → List γ)
    (hNil : ∀ x, (origEnable x).denote a = 0 → origAct x = [])
    (hGroup : ∀ optIt (gItems : List α),
      (∀ x ∈ gItems, metaMatch x optIt = true) →
      MergedLookupGroup.ValidOn
        ⟨optEnable optIt, optPayload optIt, gItems.map fun x => (origEnable x, origPayload x)⟩ a →
      (optAct optIt).Perm (gItems.flatMap origAct)) :
    (origItems.flatMap origAct).Perm (optItems.flatMap optAct) := by
  obtain ⟨hlen, hperm, hgrps, hdrop⟩ := checkBusPartition_unpack hsat hok
  have h1 : (origItems.flatMap origAct).Perm
      (((groups.flatMap (·.origIndices) ++ dropped.map Prod.fst).filterMap
        (fun i => origItems[i]?)).flatMap origAct) :=
    perm_flatMap_right origAct hperm.symm
  have hdropNil : (((dropped.map Prod.fst).filterMap (fun i => origItems[i]?)).flatMap origAct) = [] :=
    List.flatMap_eq_nil_iff.mpr fun x hx => hNil x (hdrop x hx)
  rw [List.filterMap_append, List.flatMap_append, hdropNil, List.append_nil,
    filterMap_flatMap_indices, List.flatMap_assoc] at h1
  have h2 := perm_flatMap_zip hlen optAct
    (fun grp => (grp.origIndices.filterMap (fun i => origItems[i]?)).flatMap origAct)
    (fun p hp => hGroup p.1 _ (hgrps p hp).1 (hgrps p hp).2)
  exact h1.trans h2.symm

/-- Generic validity lifting across a certified `checkBusPartition`. -/
private theorem checkBusPartition_lift_prop [Field F] [DecidableEq F]
    {cs : List (Constraint F)} {a : Var → F} (hsat : Satisfies cs a)
    {origItems : List α} {optItems : List β}
    {metaMatch : α → β → Bool}
    {origEnable : α → ArithExpr F} {origPayload : α → List (ArithExpr F)}
    {optEnable : β → ArithExpr F} {optPayload : β → List (ArithExpr F)}
    {groups : List (BusGroupCert F)} {dropped : List (Nat × IdealProof F)}
    (hok : checkBusPartition cs origItems optItems metaMatch
      origEnable origPayload optEnable optPayload groups dropped = true)
    (P : α → Prop) (Q : β → Prop)
    (hZero : ∀ x, (origEnable x).denote a = 0 → P x)
    (hStep : ∀ optIt x, metaMatch x optIt = true →
      (origEnable x).denote a ≠ 0 →
      (optEnable optIt).denote a = (origEnable x).denote a →
      (optPayload optIt).map (·.denote a) = (origPayload x).map (·.denote a) →
      Q optIt → P x)
    (hOpt : ∀ y ∈ optItems, Q y) :
    ∀ x ∈ origItems, P x := by
  obtain ⟨hlen, hperm, hgrps, hdrop⟩ := checkBusPartition_unpack hsat hok
  intro x hx
  have hx' := hperm.mem_iff.mpr hx
  rw [List.filterMap_append, List.mem_append] at hx'
  rcases hx' with hInGrp | hInDrop
  · obtain ⟨i, hi, hget⟩ := List.mem_filterMap.mp hInGrp
    obtain ⟨grp, hgrpMem, hiMem⟩ := List.mem_flatMap.mp hi
    have hidx : ∃ k, ∃ (hk : k < groups.length), groups[k] = grp := by
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgrpMem
      exact ⟨k, hk, hgk⟩
    obtain ⟨k, hk, rfl⟩ := hidx
    have hkOpt : k < optItems.length := hlen ▸ hk
    have hpMem : (optItems[k], groups[k]) ∈ optItems.zip groups := by
      rw [← List.getElem_zip (h := by simp [hk, hkOpt])]
      exact List.getElem_mem _
    obtain ⟨hmeta, hval⟩ := hgrps (optItems[k], groups[k]) hpMem
    have hxG : x ∈ groups[k].origIndices.filterMap (fun j => origItems[j]?) :=
      List.mem_filterMap.mpr ⟨i, hiMem, hget⟩
    by_cases h0 : (origEnable x).denote a = 0
    · exact hZero x h0
    · have hmem : (origEnable x, origPayload x) ∈
          (groups[k].origIndices.filterMap (fun j => origItems[j]?)).map
            (fun y => (origEnable y, origPayload y)) :=
        List.mem_map.mpr ⟨x, hxG, rfl⟩
      obtain ⟨henEq, hpayEq⟩ := mergedLookup_member_active_eq hval hmem h0
      exact hStep optItems[k] x (hmeta x hxG) h0 henEq hpayEq (hOpt _ (List.getElem_mem hkOpt))
  · exact hZero x (hdrop x hInDrop)

/-- Reconstruct `List (MutWireValue γ)` equality from matching types, word lengths, and flat words. -/
theorem mutWireValueList_map_eq_of_flatMap {α β γ : Type}
    {xs : List (MutWireValue α)} {ys : List (MutWireValue β)}
    {f : α → γ} {g : β → γ}
    (htys : xs.map MutWireValue.type = ys.map MutWireValue.type)
    (hlens : xs.map (fun w => w.words.length) = ys.map (fun w => w.words.length))
    (hflat : (xs.flatMap MutWireValue.words).map f = (ys.flatMap MutWireValue.words).map g) :
    xs.map (MutWireValue.map f) = ys.map (MutWireValue.map g) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at htys
  | cons x xs ih =>
      cases ys with
      | nil => simp at htys
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at htys hlens
          simp only [List.flatMap_cons, List.map_append] at hflat
          have hlenMap : (x.words.map f).length = (y.words.map g).length := by
            simp [hlens.1]
          obtain ⟨hxy, hrest⟩ := List.append_inj hflat hlenMap
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, ih htys.2 hlens.2 hrest⟩
          rcases x with ⟨tx, wx⟩
          rcases y with ⟨ty, wy⟩
          simp only [MutWireValue.map] at hxy ⊢
          simp only at htys
          rw [htys.1, hxy]

/-! ### Bus-Specific Payload Encoders & Metadata Checks -/

/-- Turn a finite lift table `lift : List (ArithExpr F)` into `Var → ArithExpr F`. -/
def liftFn [Zero F] (lift : List (ArithExpr F)) (v : Var) : ArithExpr F :=
  lift.getD v (.const 0)

def sendMetaMatch (a b : MutSend F) : Bool :=
  decide (a.channel = b.channel) &&
  decide (a.args.map MutWireValue.type = b.args.map MutWireValue.type) &&
  decide (a.args.map (fun w => w.words.length) = b.args.map (fun w => w.words.length)) &&
  decide (a.result.type = b.result.type) &&
  decide (a.result.words.length = b.result.words.length) &&
  decide (a.timing.isSome = b.timing.isSome)

def sendPayload (σ : Var → ArithExpr F) (s : MutSend F) : List (ArithExpr F) :=
  let argExprs := (s.args.flatMap MutWireValue.words).map (ArithExpr.subst σ)
  let resExprs := s.result.words.map σ
  match s.timing with
  | some (tIn, tOut) => [tIn.subst σ] ++ argExprs ++ [σ tOut] ++ resExprs
  | none => argExprs ++ resExprs

def memMetaMatch (a b : MutMemoryLookup F) : Bool :=
  decide (a.value.type = b.value.type) &&
  decide (a.value.words.length = b.value.words.length)

def memPayload (σ : Var → ArithExpr F) (m : MutMemoryLookup F) : List (ArithExpr F) :=
  m.address.subst σ :: m.value.words.map (ArithExpr.subst σ)

def ramMetaMatch (a b : RamOp F) : Bool :=
  decide (a.kind = b.kind) &&
  decide (a.width = b.width) &&
  decide (a.oldValue.type = b.oldValue.type) &&
  decide (a.oldValue.words.length = b.oldValue.words.length) &&
  decide (a.newValue.type = b.newValue.type) &&
  decide (a.newValue.words.length = b.newValue.words.length)

def ramPayload (σ : Var → ArithExpr F) (op : RamOp F) : List (ArithExpr F) :=
  [op.address.subst σ, op.prevTs.subst σ, op.curTs.subst σ] ++
    op.oldValue.words.map (ArithExpr.subst σ) ++
    op.newValue.words.map (ArithExpr.subst σ)

def tsCheckMetaMatch (a b : TsRangeCheck F) : Bool :=
  decide (a.limbs.length = b.limbs.length)

def tsCheckPayload (σ : Var → ArithExpr F) (chk : TsRangeCheck F) : List (ArithExpr F) :=
  ArithExpr.sub (chk.curTs.subst σ) (chk.prevTs.subst σ) :: chk.limbs.map σ

def rangeCheckMetaMatch (a b : Range48Check F) : Bool :=
  decide (a.limbs.length = b.limbs.length)

def rangeCheckPayload (σ : Var → ArithExpr F) (rc : Range48Check F) : List (ArithExpr F) :=
  rc.value.subst σ :: rc.limbs.map σ

def sliceInitMetaMatch (a b : SliceInitOp F) : Bool :=
  decide (a.width = b.width) &&
  decide (a.init.type = b.init.type) &&
  decide (a.init.words.length = b.init.words.length)

def sliceInitPayload (σ : Var → ArithExpr F) (op : SliceInitOp F) : List (ArithExpr F) :=
  [op.tIn.subst σ, op.len.subst σ, op.base.subst σ, op.tOut.subst σ] ++
    op.init.words.map (ArithExpr.subst σ)

/-! ### Chip-Level Certificate (`MutChipOptCert`) & Validator (`checkMutChipOpt`) -/

/-- Proof-carrying optimization certificate for a single `MutChip F`:
witnesses column sharing / affine elimination (`lift`), public interface equivalence,
algebraic constraint entailment, mutually exclusive lookup merging across all 6 buses,
and event-tree leaf guard consistency. -/
structure MutChipOptCert (F : Type) where
  lift : List (ArithExpr F)
  inputProofs : List (IdealProof F)
  outputProofs : List (IdealProof F)
  tInProof : IdealProof F := []
  tOutProof : IdealProof F := []
  constraintProofs : List (IdealProof F)
  sendGroups : List (BusGroupCert F) := []
  droppedSends : List (Nat × IdealProof F) := []
  memoryGroups : List (BusGroupCert F) := []
  droppedMemory : List (Nat × IdealProof F) := []
  ramOpGroups : List (BusGroupCert F) := []
  droppedRamOps : List (Nat × IdealProof F) := []
  tsCheckGroups : List (BusGroupCert F) := []
  droppedTsChecks : List (Nat × IdealProof F) := []
  rangeCheckGroups : List (BusGroupCert F) := []
  droppedRangeChecks : List (Nat × IdealProof F) := []
  sliceInitGroups : List (BusGroupCert F) := []
  droppedSliceInits : List (Nat × IdealProof F) := []
  origEventGuardProofs : List (IdealProof F) := []
  optEventGuardProofs : List (IdealProof F) := []
  deriving Repr, Inhabited

/-- Executable certified validator for single-chip witness-column sharing, affine elimination,
and disjoint-branch lookup merging (`orig` → `opt`). -/
def checkMutChipOpt [CommRing F] [DecidableEq F]
    (orig opt : MutChip F) (cert : MutChipOptCert F) : Bool :=
  let σ := liftFn cert.lift
  let headerOk :=
    orig.wellFormed && opt.wellFormed &&
    decide (orig.name = opt.name) &&
    decide (orig.isMutable = opt.isMutable) &&
    decide (cert.lift.length = orig.numVars) &&
    cert.lift.all (ArithExpr.inBounds opt.numVars)
  let ifaceOk :=
    decide (orig.inputs.map MutWireValue.type = opt.inputs.map MutWireValue.type) &&
    decide (orig.inputs.map (fun w => w.words.length) = opt.inputs.map (fun w => w.words.length)) &&
    checkAllIdealEq opt.constraints
      ((orig.inputs.flatMap MutWireValue.words).map σ)
      ((opt.inputs.flatMap MutWireValue.words).map ArithExpr.var)
      cert.inputProofs &&
    decide (orig.output.type = opt.output.type) &&
    decide (orig.output.words.length = opt.output.words.length) &&
    checkAllIdealEq opt.constraints
      (orig.output.words.map (ArithExpr.subst σ))
      opt.output.words
      cert.outputProofs &&
    (match orig.tIn, opt.tIn with
     | some v1, some v2 => checkIdealEq opt.constraints (σ v1) (.var v2) cert.tInProof
     | none, none => true
     | _, _ => false) &&
    (match orig.tOut, opt.tOut with
     | some e1, some e2 => checkIdealEq opt.constraints (e1.subst σ) e2 cert.tOutProof
     | none, none => true
     | _, _ => false)
  let consOk :=
    checkAllIdealZero opt.constraints
      (orig.constraints.map (ArithExpr.subst σ))
      cert.constraintProofs
  let sendsOk :=
    checkBusPartition opt.constraints orig.sends opt.sends sendMetaMatch
      (fun s => s.enable.subst σ) (sendPayload σ)
      (fun s => s.enable) (sendPayload ArithExpr.var)
      cert.sendGroups cert.droppedSends
  let memOk :=
    checkBusPartition opt.constraints orig.memory opt.memory memMetaMatch
      (fun m => m.enable.subst σ) (memPayload σ)
      (fun m => m.enable) (memPayload ArithExpr.var)
      cert.memoryGroups cert.droppedMemory
  let ramOk :=
    checkBusPartition opt.constraints orig.ramOps opt.ramOps ramMetaMatch
      (fun op => op.enable.subst σ) (ramPayload σ)
      (fun op => op.enable) (ramPayload ArithExpr.var)
      cert.ramOpGroups cert.droppedRamOps
  let tsOk :=
    checkBusPartition opt.constraints orig.tsChecks opt.tsChecks tsCheckMetaMatch
      (fun chk => chk.enable.subst σ) (tsCheckPayload σ)
      (fun chk => chk.enable) (tsCheckPayload ArithExpr.var)
      cert.tsCheckGroups cert.droppedTsChecks
  let rcOk :=
    checkBusPartition opt.constraints orig.rangeChecks opt.rangeChecks rangeCheckMetaMatch
      (fun rc => rc.enable.subst σ) (rangeCheckPayload σ)
      (fun rc => rc.enable) (rangeCheckPayload ArithExpr.var)
      cert.rangeCheckGroups cert.droppedRangeChecks
  let siOk :=
    checkBusPartition opt.constraints orig.sliceInits opt.sliceInits sliceInitMetaMatch
      (fun op => op.enable.subst σ) (sliceInitPayload σ)
      (fun op => op.enable) (sliceInitPayload ArithExpr.var)
      cert.sliceInitGroups cert.droppedSliceInits
  let eventsOk :=
    listEqBy ramOpEq (MutEvent.listRamLeaves orig.events) orig.ramOps &&
    listEqBy mutSendEq (MutEvent.listCallLeaves orig.events) (orig.sends.filter (·.timing.isSome)) &&
    listEqBy sliceInitOpEq (MutEvent.listSliceInitLeaves orig.events) orig.sliceInits &&
    checkAllIdealZero opt.constraints
      ((MutEvent.listLeafGuardPolys [] orig.events).map (ArithExpr.subst σ))
      cert.origEventGuardProofs &&
    listEqBy ramOpEq (MutEvent.listRamLeaves opt.events) opt.ramOps &&
    listEqBy mutSendEq (MutEvent.listCallLeaves opt.events) (opt.sends.filter (·.timing.isSome)) &&
    listEqBy sliceInitOpEq (MutEvent.listSliceInitLeaves opt.events) opt.sliceInits &&
    checkAllIdealZero opt.constraints
      (MutEvent.listLeafGuardPolys [] opt.events)
      cert.optEventGuardProofs
  headerOk && ifaceOk && consOk && sendsOk && memOk && ramOk && tsOk && rcOk && siOk && eventsOk

/-! ### Bus-Specific Payload Reconstruction & Soundness Helpers -/

private theorem sendPayload_denote_eq_msg [Field F] {σ : Var → ArithExpr F} {a : Var → F}
    {origS optS : MutSend F}
    (hmeta : sendMetaMatch origS optS = true)
    (hpay : (sendPayload ArithExpr.var optS).map (·.denote a) =
      (sendPayload σ origS).map (·.denote a)) :
    optS.message a = origS.message (liftEnv σ a) := by
  simp only [sendMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨hch, hargTys⟩, hargLens⟩, hresTy⟩, _⟩, htimSome⟩
  have hargFlatLen : (optS.args.flatMap MutWireValue.words).length =
      (origS.args.flatMap MutWireValue.words).length := by
    have go : ∀ {xs ys : List (MutWireValue (ArithExpr F))},
        xs.map (fun w => w.words.length) = ys.map (fun w => w.words.length) →
        (xs.flatMap MutWireValue.words).length = (ys.flatMap MutWireValue.words).length := by
      intro xs ys h
      induction xs generalizing ys with
      | nil => cases ys <;> simp at h ⊢
      | cons x xs ih =>
          cases ys with
          | nil => simp at h
          | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at h
              simp [List.flatMap_cons, h.1, ih h.2]
    exact go hargLens.symm
  cases hT1 : origS.timing with
  | none =>
      cases hT2 : optS.timing with
      | some _ => simp [hT1, hT2] at htimSome
      | none =>
          simp only [sendPayload, hT1, hT2, List.map_append, List.map_map, Function.comp_def,
            ArithExpr.subst_var, ArithExpr.eval_subst] at hpay
          have hlen1 : ((optS.args.flatMap MutWireValue.words).map (ArithExpr.denote a)).length =
              ((origS.args.flatMap MutWireValue.words).map (ArithExpr.denote (liftEnv σ a))).length := by
            simp [hargFlatLen]
          obtain ⟨hargsFlat, hresFlat⟩ := List.append_inj hpay hlen1
          have hargsEq := mutWireValueList_map_eq_of_flatMap hargTys.symm hargLens.symm hargsFlat
          have hresEq : optS.result.map a = origS.result.map (liftEnv σ a) :=
            mutWireValue_eq hresTy.symm hresFlat
          simp [MutSend.message, hch, hT1, hT2, hargsEq, hresEq]
  | some p1 =>
      cases hT2 : optS.timing with
      | none => simp [hT1, hT2] at htimSome
      | some p2 =>
          rcases p1 with ⟨ti1, to1⟩
          rcases p2 with ⟨ti2, to2⟩
          simp only [sendPayload, hT1, hT2, List.map_append, List.map_cons, List.map_nil,
            List.map_map, Function.comp_def, ArithExpr.subst_var, ArithExpr.eval_subst,
            List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hpay
          rcases hpay with ⟨htiEq, hrest⟩
          have hlen1 : ((optS.args.flatMap MutWireValue.words).map (ArithExpr.denote a)).length =
              ((origS.args.flatMap MutWireValue.words).map (ArithExpr.denote (liftEnv σ a))).length := by
            simp [hargFlatLen]
          obtain ⟨hargsFlat, htail⟩ := List.append_inj hrest hlen1
          simp only [List.cons.injEq] at htail
          rcases htail with ⟨htoEq, hresFlat⟩
          have hargsEq := mutWireValueList_map_eq_of_flatMap hargTys.symm hargLens.symm hargsFlat
          have hresEq : optS.result.map a = origS.result.map (liftEnv σ a) :=
            mutWireValue_eq hresTy.symm hresFlat
          have htoEq' : a to2 = liftEnv σ a to1 := htoEq
          simp [MutSend.message, hch, hT1, hT2, hargsEq, hresEq, htiEq, htoEq']

private theorem sendPayload_encodeMutMessage [Field F] (callableId : String → Nat)
    (σ : Var → ArithExpr F) (a : Var → F) (s : MutSend F) :
    encodeMutMessage callableId (s.message (liftEnv σ a)) =
      [(callTag : F), (callableId s.channel : F)] ++ (sendPayload σ s).map (·.denote a) := by
  unfold encodeMutMessage MutSend.message sendPayload
  cases hT : s.timing with
  | none =>
      simp only [Option.map_none, List.map_append, List.map_map, List.map_flatMap,
        Function.comp_def, MutWireValue.map, List.flatMap_map, ArithExpr.eval_subst,
        List.cons_append, List.nil_append]
      rfl
  | some p =>
      rcases p with ⟨ti, tOut⟩
      simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.map_flatMap, Function.comp_def, MutWireValue.map, List.flatMap_map,
        ArithExpr.eval_subst, List.cons_append, List.nil_append, List.append_assoc]
      rfl

private theorem sendPayload_encodeMutMessage_var [Field F] (callableId : String → Nat)
    (a : Var → F) (s : MutSend F) :
    encodeMutMessage callableId (s.message a) =
      [(callTag : F), (callableId s.channel : F)] ++
        (sendPayload ArithExpr.var s).map (·.denote a) := by
  have h := sendPayload_encodeMutMessage callableId ArithExpr.var a s
  have hle : liftEnv ArithExpr.var a = a := funext fun _ => rfl
  rwa [hle] at h

private theorem ramPayload_eval_eq [Field F] {σ : Var → ArithExpr F} {a : Var → F}
    {origOp optOp : RamOp F}
    (hmeta : ramMetaMatch origOp optOp = true)
    (hpay : (ramPayload ArithExpr.var optOp).map (·.denote a) =
      (ramPayload σ origOp).map (·.denote a)) :
    optOp.eval a = origOp.eval (liftEnv σ a) := by
  simp only [ramMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨hk, hw⟩, hovTy⟩, hovLen⟩, hnvTy⟩, _⟩
  simp only [ramPayload, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, ArithExpr.subst_var, ArithExpr.eval_subst, List.cons_append,
    List.nil_append, List.cons.injEq] at hpay
  rcases hpay with ⟨haddr, hprev, hcur, hvals⟩
  have hlenOld : (optOp.oldValue.words.map (ArithExpr.denote a)).length =
      (origOp.oldValue.words.map (ArithExpr.denote (liftEnv σ a))).length := by
    simp [hovLen]
  obtain ⟨hold, hnew⟩ := List.append_inj hvals hlenOld
  have holdEq : optOp.oldValue.map (ArithExpr.denote a) =
      origOp.oldValue.map (ArithExpr.denote (liftEnv σ a)) :=
    mutWireValue_eq hovTy.symm hold
  have hnewEq : optOp.newValue.map (ArithExpr.denote a) =
      origOp.newValue.map (ArithExpr.denote (liftEnv σ a)) :=
    mutWireValue_eq hnvTy.symm hnew
  simp [RamOp.eval, hk, hw, haddr, hprev, hcur, holdEq, hnewEq]

private theorem sliceInitPayload_eval_eq [Field F] {σ : Var → ArithExpr F} {a : Var → F}
    {origOp optOp : SliceInitOp F}
    (hmeta : sliceInitMetaMatch origOp optOp = true)
    (hpay : (sliceInitPayload ArithExpr.var optOp).map (·.denote a) =
      (sliceInitPayload σ origOp).map (·.denote a)) :
    optOp.eval a = origOp.eval (liftEnv σ a) ∧
    optOp.toSliceInitCall a = origOp.toSliceInitCall (liftEnv σ a) := by
  simp only [sliceInitMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨hw, hiTy⟩, _⟩
  simp only [sliceInitPayload, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, ArithExpr.subst_var, ArithExpr.eval_subst, List.cons_append,
    List.nil_append, List.cons.injEq] at hpay
  rcases hpay with ⟨hti, hlen, hbase, hto, hinit⟩
  have hinitEq : optOp.init.map (ArithExpr.denote a) =
      origOp.init.map (ArithExpr.denote (liftEnv σ a)) :=
    mutWireValue_eq hiTy.symm hinit
  refine ⟨by simp [SliceInitOp.eval, hw, hti, hlen, hbase, hto, hinitEq],
    by simp [SliceInitOp.toSliceInitCall, hw, hti, hlen, hbase, hto, hinit]⟩

/-- Agreement of `orig` row evaluation under `liftRow` vs `liftEnv` on all well-formed fields. -/
private theorem liftRow_congr_chip [Field F] [DecidableEq F]
    {orig : MutChip F} (hwf : orig.wellFormed = true)
    {rom : MutWireROM F} (σ : Var → ArithExpr F) (optRow : Row F) :
    let origRow := liftRow orig.numVars orig.name σ optRow
    let aL := origRow.assignment
    let aE := liftEnv σ optRow.assignment
    orig.receive origRow = orig.receiveAssign aE ∧
    (orig.toActiveMutRow origRow).claim = (orig.toActiveMutRowAssign aE).claim ∧
    (Satisfies orig.constraints aL ↔ Satisfies orig.constraints aE) ∧
    (∀ m ∈ orig.memory, m.Valid rom aL ↔ m.Valid rom aE) ∧
    (∀ chk ∈ orig.tsChecks, chk.Valid aL ↔ chk.Valid aE) ∧
    (∀ rc ∈ orig.rangeChecks, rc.Valid aL ↔ rc.Valid aE) ∧
    orig.premises origRow = orig.sends.filterMap (fun s =>
      if s.enable.denote aE = 1 then some (s.message aE) else none) ∧
    orig.activeRamOps origRow = MutEvent.activeRamOps aE orig.events ∧
    orig.activeSliceInits origRow = MutEvent.activeSliceInits aE orig.events ∧
    orig.activeFnMutCalls origRow =
      ((MutEvent.activeEvents aE orig.events).filterMap fun
        | .call s => s.callClaim? aE
        | .ram _ | .sliceInit _ => none) ∧
    (∀ callableId recvMult, orig.rowLedgers callableId recvMult aL =
      orig.rowLedgers callableId recvMult aE) := by
  set origRow := liftRow orig.numVars orig.name σ optRow
  set aL := origRow.assignment
  set aE := liftEnv σ optRow.assignment
  have hlt : ∀ v < orig.numVars, aL v = aE v := fun _ hv => liftRow_assignment_lt hv
  have hcongr : ∀ e : ArithExpr F, e.inBounds orig.numVars = true → e.denote aL = e.denote aE :=
    fun _ hb => ArithExpr.denote_congr_inBounds hlt hb
  simp only [MutChip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, hOut⟩, hMut⟩, hCon⟩, hSends⟩, hMem⟩, hRam⟩, hTs⟩, hRc⟩, hSi⟩, hEvs⟩
  have hInputsEq : orig.inputs.map (MutWireValue.map aL) = orig.inputs.map (MutWireValue.map aE) := by
    apply List.map_congr_left
    intro w hw
    rcases w with ⟨ty, ws⟩
    simp only [MutWireValue.map]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact hlt v (hIn v (List.mem_flatMap.mpr ⟨⟨ty, ws⟩, hw, hv⟩))
  have hOutputEq : orig.output.map (ArithExpr.denote aL) = orig.output.map (ArithExpr.denote aE) :=
    mutWireValue_eq rfl (List.map_congr_left fun e he => hcongr e (hOut e he))
  have hTInEq : (match orig.tIn with | some v => aL v | none => 0) =
      (match orig.tIn with | some v => aE v | none => 0) ∧
      (match orig.tIn, orig.tOut with | some v, some e => some (aL v, e.denote aL) | _, _ => none) =
      (match orig.tIn, orig.tOut with | some v, some e => some (aE v, e.denote aE) | _, _ => none) ∧
      (match orig.tOut with | some e => e.denote aL | none => 0) =
      (match orig.tOut with | some e => e.denote aE | none => 0) := by
    cases hM : orig.isMutable <;> cases hI : orig.tIn <;> cases hO : orig.tOut <;>
      simp only [hM, hI, hO, Bool.and_eq_true, decide_eq_true_eq] at hMut ⊢
    all_goals try exact absurd hMut Bool.false_ne_true
    · exact ⟨trivial, trivial, trivial⟩
    · exact ⟨hlt _ hMut.1, by rw [hlt _ hMut.1, hcongr _ hMut.2], hcongr _ hMut.2⟩
  have hSendEq : ∀ s ∈ orig.sends, s.enable.denote aL = s.enable.denote aE ∧
      s.message aL = s.message aE := by
    intro s hs
    have hsb := hSends s hs
    simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsb
    refine ⟨hcongr _ hsb.1.1.2, ?_⟩
    unfold MutSend.message
    congr 1
    · apply List.map_congr_left
      intro w hw
      exact mutWireValue_eq rfl (List.map_congr_left fun e he =>
        hcongr e (hsb.1.2 e (List.mem_flatMap.mpr ⟨w, hw, he⟩)))
    · exact mutWireValue_eq rfl (List.map_congr_left fun v hv => hlt v (hsb.1.1.1 v hv))
    · cases hT : s.timing with
      | none => rfl
      | some p =>
          rcases p with ⟨ti, tOut⟩
          simp only [hT, Bool.and_eq_true, decide_eq_true_eq] at hsb
          simp [hcongr _ hsb.2.1, hlt _ hsb.2.2]
  have hEvsCongr :
      (∀ e : MutEvent F, e.inBounds orig.numVars = true →
        e.activeRamOpsOf aL = e.activeRamOpsOf aE ∧
        e.activeSliceInitsOf aL = e.activeSliceInitsOf aE ∧
        e.activeEventsOf aL = e.activeEventsOf aE) ∧
      (∀ es : List (MutEvent F), MutEvent.listInBounds orig.numVars es = true →
        MutEvent.activeRamOps aL es = MutEvent.activeRamOps aE es ∧
        MutEvent.activeSliceInits aL es = MutEvent.activeSliceInits aE es ∧
        MutEvent.activeEvents aL es = MutEvent.activeEvents aE es) := by
    have hmut : ∀ n : Nat,
        (∀ e : MutEvent F, sizeOf e ≤ n → e.inBounds orig.numVars = true →
          e.activeRamOpsOf aL = e.activeRamOpsOf aE ∧
          e.activeSliceInitsOf aL = e.activeSliceInitsOf aE ∧
          e.activeEventsOf aL = e.activeEventsOf aE) ∧
        (∀ es : List (MutEvent F), sizeOf es ≤ n → MutEvent.listInBounds orig.numVars es = true →
          MutEvent.activeRamOps aL es = MutEvent.activeRamOps aE es ∧
          MutEvent.activeSliceInits aL es = MutEvent.activeSliceInits aE es ∧
          MutEvent.activeEvents aL es = MutEvent.activeEvents aE es) ∧
        (∀ arms : List (ArithExpr F × List (MutEvent F)), sizeOf arms ≤ n →
          MutEvent.armsInBounds orig.numVars arms = true →
          MutEvent.activeRamOpsArms aL arms = MutEvent.activeRamOpsArms aE arms ∧
          MutEvent.activeSliceInitsArms aL arms = MutEvent.activeSliceInitsArms aE arms ∧
          MutEvent.activeEventsArms aL arms = MutEvent.activeEventsArms aE arms) := by
      intro n
      induction n with
      | zero =>
          refine ⟨fun e h => by cases e <;> simp at h,
                  fun es h => by cases es <;> simp at h,
                  fun arms h => by cases arms <;> simp at h⟩
      | succ n ih =>
          refine ⟨?_, ?_, ?_⟩
          · intro e hsz hb
            cases e with
            | ram op =>
                simp only [MutEvent.inBounds, RamOp.inBounds, Bool.and_eq_true] at hb
                simp [MutEvent.activeRamOpsOf, MutEvent.activeSliceInitsOf,
                  MutEvent.activeEventsOf, hcongr _ hb.2]
            | call s =>
                simp only [MutEvent.inBounds, MutSend.inBounds, Bool.and_eq_true] at hb
                simp [MutEvent.activeRamOpsOf, MutEvent.activeSliceInitsOf,
                  MutEvent.activeEventsOf, hcongr _ hb.1.1.1.2]
            | sliceInit op =>
                simp only [MutEvent.inBounds, SliceInitOp.inBounds, Bool.and_eq_true] at hb
                simp [MutEvent.activeRamOpsOf, MutEvent.activeSliceInitsOf,
                  MutEvent.activeEventsOf, hcongr _ hb.2]
            | choice arms =>
                simp only [MutEvent.inBounds] at hb
                simp only [MutEvent.activeRamOpsOf, MutEvent.activeSliceInitsOf,
                  MutEvent.activeEventsOf]
                exact ih.2.2 arms (by simp at hsz; omega) hb
          · intro es hsz hb
            cases es with
            | nil => simp
            | cons e rest =>
                simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb
                have h1 := ih.1 e (by simp at hsz; omega) hb.1
                have h2 := ih.2.1 rest (by simp at hsz; omega) hb.2
                simp [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]
          · intro arms hsz hb
            match arms with
            | [] => simp [MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms,
                MutEvent.activeEventsArms]
            | (sel, evs) :: rest =>
                simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hb
                have h1 := ih.2.1 evs (by simp at hsz; omega) hb.1.2
                have h2 := ih.2.2 rest (by simp at hsz; omega) hb.2
                simp [MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms,
                  MutEvent.activeEventsArms, hcongr _ hb.1.1, h1.1, h2.1, h1.2.1, h2.2.1,
                  h1.2.2, h2.2.2]
    exact ⟨fun e => (hmut (sizeOf e)).1 e le_rfl,
           fun es => (hmut (sizeOf es)).2.1 es le_rfl⟩
  have hEvsEq := hEvsCongr.2 orig.events hEvs
  have hCallClaimEq : ∀ e ∈ MutEvent.activeEvents aE orig.events,
      (match e with | .call s => s.callClaim? aL | .ram _ | .sliceInit _ => none) =
      (match e with | .call s => s.callClaim? aE | .ram _ | .sliceInit _ => none) := by
    have hmemBounds : ∀ es : List (MutEvent F), MutEvent.listInBounds orig.numVars es = true →
        ∀ e ∈ MutEvent.activeEvents aE es,
          match e with | .call s => s.inBounds orig.numVars = true | _ => True := by
      have hm : ∀ n : Nat,
          (∀ e : MutEvent F, sizeOf e ≤ n → e.inBounds orig.numVars = true →
            ∀ x ∈ e.activeEventsOf aE,
              match x with | .call s => s.inBounds orig.numVars = true | _ => True) ∧
          (∀ es : List (MutEvent F), sizeOf es ≤ n → MutEvent.listInBounds orig.numVars es = true →
            ∀ x ∈ MutEvent.activeEvents aE es,
              match x with | .call s => s.inBounds orig.numVars = true | _ => True) ∧
          (∀ arms : List (ArithExpr F × List (MutEvent F)), sizeOf arms ≤ n →
            MutEvent.armsInBounds orig.numVars arms = true →
            ∀ x ∈ MutEvent.activeEventsArms aE arms,
              match x with | .call s => s.inBounds orig.numVars = true | _ => True) := by
        intro n
        induction n with
        | zero =>
            refine ⟨fun e h => by cases e <;> simp at h,
                    fun es h => by cases es <;> simp at h,
                    fun arms h => by cases arms <;> simp at h⟩
        | succ n ih =>
            refine ⟨?_, ?_, ?_⟩
            · intro e hsz hb x hx
              cases e with
              | ram op =>
                  simp only [MutEvent.activeEventsOf] at hx
                  split at hx <;> simp at hx
                  subst hx; trivial
              | call s =>
                  simp only [MutEvent.inBounds, Bool.and_eq_true] at hb
                  simp only [MutEvent.activeEventsOf] at hx
                  split at hx <;> simp at hx
                  subst hx; exact hb.1
              | sliceInit op =>
                  simp only [MutEvent.activeEventsOf] at hx
                  split at hx <;> simp at hx
                  subst hx; trivial
              | choice arms =>
                  simp only [MutEvent.inBounds] at hb
                  simp only [MutEvent.activeEventsOf] at hx
                  exact ih.2.2 arms (by simp at hsz; omega) hb x hx
            · intro es hsz hb x hx
              cases es with
              | nil => simp at hx
              | cons e rest =>
                  simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb
                  simp only [MutEvent.activeEvents_cons, List.mem_append] at hx
                  exact hx.elim (ih.1 e (by simp at hsz; omega) hb.1 x)
                    (ih.2.1 rest (by simp at hsz; omega) hb.2 x)
            · intro arms hsz hb x hx
              match arms with
              | [] => simp [MutEvent.activeEventsArms] at hx
              | (sel, evs) :: rest =>
                  simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hb
                  simp only [MutEvent.activeEventsArms, List.mem_append] at hx
                  rcases hx with h1 | h2
                  · split at h1
                    · exact ih.2.1 evs (by simp at hsz; omega) hb.1.2 x h1
                    · simp at h1
                  · exact ih.2.2 rest (by simp at hsz; omega) hb.2 x h2
      exact fun es => (hm (sizeOf es)).2.1 es le_rfl
    intro e he
    cases e with
    | ram _ => rfl
    | sliceInit _ => rfl
    | call s =>
        have hsb := hmemBounds orig.events hEvs (.call s) he
        simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsb
        have hmsg : s.message aL = s.message aE := by
          unfold MutSend.message
          congr 1
          · apply List.map_congr_left
            intro w hw
            rcases w with ⟨ty, ws⟩
            simp only [MutWireValue.map]
            congr 1
            apply List.map_congr_left
            intro ex hex
            exact hcongr ex (hsb.1.2 ex (List.mem_flatMap.mpr ⟨⟨ty, ws⟩, hw, hex⟩))
          · exact mutWireValue_eq rfl (List.map_congr_left fun v hv => hlt v (hsb.1.1.1 v hv))
          · cases hT : s.timing with
            | none => rfl
            | some p =>
                rcases p with ⟨ti, tOut⟩
                simp only [hT, Bool.and_eq_true, decide_eq_true_eq] at hsb
                simp [hcongr _ hsb.2.1, hlt _ hsb.2.2]
        simp [MutSend.callClaim?, hmsg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change MutChip.receiveAssign orig aL = orig.receiveAssign aE
    simp [MutChip.receiveAssign, hInputsEq, hOutputEq, hTInEq.2.1]
  · change (orig.toActiveMutRowAssign aL).claim = (orig.toActiveMutRowAssign aE).claim
    simp only [MutChip.toActiveMutRowAssign, Telescoping.CallClaim.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨trivial, hInputsEq, hOutputEq⟩, hTInEq.1, hTInEq.2.2⟩
  · constructor
    · intro hs c hc
      have h := hs c hc
      dsimp only [ArithExpr.denote] at hcongr
      rw [← hcongr c (hCon c hc)]
      exact h
    · intro hs c hc
      have h := hs c hc
      dsimp only [ArithExpr.denote] at hcongr
      change Scalar.Circuit.ArithExpr.denote aL c = 0
      rw [hcongr c (hCon c hc)]
      exact h
  · intro m hm
    have hmb := hMem m hm
    simp only [MutMemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hmb
    have hvalEq : m.value.map (ArithExpr.denote aL) = m.value.map (ArithExpr.denote aE) :=
      mutWireValue_eq rfl (List.map_congr_left fun e he => hcongr e (hmb.2 e he))
    change m.Valid rom aL ↔ m.Valid rom aE
    simp [MutMemoryLookup.Valid, hcongr _ hmb.1.1, hcongr _ hmb.1.2, hvalEq]
  · intro chk hchk
    have hcb := hTs chk hchk
    simp only [TsRangeCheck.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcb
    have hlimEq : ∀ v ∈ chk.limbs, aL v = aE v := fun v hv => hlt v (hcb.1.2 v hv)
    change chk.Valid aL ↔ chk.Valid aE
    unfold TsRangeCheck.Valid
    rw [hcongr _ hcb.2, hcongr _ hcb.1.1.1, hcongr _ hcb.1.1.2]
    cases hlim : chk.limbs with
    | nil => simp
    | cons l0 r0 =>
      cases r0 with
      | nil => simp
      | cons l1 r1 =>
        cases r1 with
        | nil => simp
        | cons l2 r2 =>
          cases r2 with
          | nil =>
              have h0 := hlimEq l0 (by simp [hlim])
              have h1 := hlimEq l1 (by simp [hlim])
              have h2 := hlimEq l2 (by simp [hlim])
              simp only [h0, h1, h2]
              constructor <;> intro h hen <;>
                obtain ⟨hb, heq⟩ := h hen <;>
                refine ⟨fun v hv => ?_, heq⟩
              · rw [← hlimEq v (by simpa [hlim] using hv)]; exact hb v hv
              · rw [hlimEq v (by simpa [hlim] using hv)]; exact hb v hv
          | cons _ _ => simp
  · intro rc hrc
    have hrb := hRc rc hrc
    simp only [Range48Check.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrb
    have hlimEq : ∀ v ∈ rc.limbs, aL v = aE v := fun v hv => hlt v (hrb.1.2 v hv)
    change rc.Valid aL ↔ rc.Valid aE
    unfold Range48Check.Valid
    rw [hcongr _ hrb.2, hcongr _ hrb.1.1]
    cases hlim : rc.limbs with
    | nil => simp
    | cons l0 r0 =>
      cases r0 with
      | nil => simp
      | cons l1 r1 =>
        cases r1 with
        | nil => simp
        | cons l2 r2 =>
          cases r2 with
          | nil =>
              have h0 := hlimEq l0 (by simp [hlim])
              have h1 := hlimEq l1 (by simp [hlim])
              have h2 := hlimEq l2 (by simp [hlim])
              simp only [h0, h1, h2]
              constructor <;> intro h hen <;>
                obtain ⟨hb, heq⟩ := h hen <;>
                refine ⟨fun v hv => ?_, heq⟩
              · rw [← hlimEq v (by simpa [hlim] using hv)]; exact hb v hv
              · rw [hlimEq v (by simpa [hlim] using hv)]; exact hb v hv
          | cons _ _ => simp
  · unfold MutChip.premises
    change orig.sends.filterMap (fun s => if s.enable.denote aL = 1 then some (s.message aL) else none) = _
    apply List.filterMap_congr rfl
    intro s hs
    obtain ⟨hen, hmsg⟩ := hSendEq s hs
    simp [hen, hmsg]
  · exact hEvsEq.1
  · exact hEvsEq.2.1
  · unfold MutChip.activeFnMutCalls
    rw [hEvsEq.2.2]
    exact List.filterMap_congr rfl hCallClaimEq
  · intro callableId recvMult
    have hRec : orig.receiveAssign aL = orig.receiveAssign aE := by
      simp [MutChip.receiveAssign, hInputsEq, hOutputEq, hTInEq.2.1]
    have hCall : (orig.rowLedgers callableId recvMult aL).call =
        (orig.rowLedgers callableId recvMult aE).call := by
      simp only [MutChip.rowLedgers, hRec]
      congr 2
      apply List.map_congr_left
      intro s hs
      obtain ⟨hen, hmsg⟩ := hSendEq s hs
      rw [hen, hmsg]
    have hRom : (orig.rowLedgers callableId recvMult aL).rom =
        (orig.rowLedgers callableId recvMult aE).rom := by
      simp only [MutChip.rowLedgers]
      congr 1
      apply List.map_congr_left
      intro m hm
      have hmb := hMem m hm
      simp only [MutMemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hmb
      have hws : m.value.words.map (ArithExpr.denote aL) =
          m.value.words.map (ArithExpr.denote aE) :=
        List.map_congr_left fun e he => hcongr e (hmb.2 e he)
      rw [hcongr _ hmb.1.1, hcongr _ hmb.1.2, hws]
    have hRamL : (orig.rowLedgers callableId recvMult aL).ram =
        (orig.rowLedgers callableId recvMult aE).ram := by
      simp only [MutChip.rowLedgers]
      congr 1
      apply List.map_congr_left
      intro op hop
      have hob := hRam op hop
      simp only [RamOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hob
      have hold : op.oldValue.words.map (ArithExpr.denote aL) =
          op.oldValue.words.map (ArithExpr.denote aE) :=
        List.map_congr_left fun e he => hcongr e (hob.1.1.2 e he)
      have hnew : op.newValue.words.map (ArithExpr.denote aL) =
          op.newValue.words.map (ArithExpr.denote aE) :=
        List.map_congr_left fun e he => hcongr e (hob.1.2 e he)
      rw [hcongr _ hob.1.1.1.1.1, hcongr _ hob.1.1.1.1.2, hcongr _ hob.1.1.1.2,
        hcongr _ hob.2, hold, hnew]
    have hAlloc : (orig.rowLedgers callableId recvMult aL).alloc =
        (orig.rowLedgers callableId recvMult aE).alloc := by
      simp only [MutChip.rowLedgers]
      congr 1
      apply List.map_congr_left
      intro op hop
      have hob := hRam op hop
      simp only [RamOp.inBounds, Bool.and_eq_true] at hob
      rw [hcongr _ hob.1.1.1.1.1, hcongr _ hob.2]
    have hR16 : (orig.rowLedgers callableId recvMult aL).range16 =
        (orig.rowLedgers callableId recvMult aE).range16 := by
      simp only [MutChip.rowLedgers]
      congr 1
      · congr 1
        apply List.flatMap_congr
        intro chk hchk
        have hcb := hTs chk hchk
        simp only [TsRangeCheck.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcb
        apply List.map_congr_left
        intro v hv
        rw [hlt v (hcb.1.2 v hv), hcongr _ hcb.2]
      · congr 1
        apply List.flatMap_congr
        intro rc hrc
        have hrb := hRc rc hrc
        simp only [Range48Check.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrb
        apply List.map_congr_left
        intro v hv
        rw [hlt v (hrb.1.2 v hv), hcongr _ hrb.2]
    have hSiL : (orig.rowLedgers callableId recvMult aL).sliceInit =
        (orig.rowLedgers callableId recvMult aE).sliceInit := by
      simp only [MutChip.rowLedgers]
      congr 1
      apply List.map_congr_left
      intro op hop
      have hob := hSi op hop
      simp only [SliceInitOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hob
      have hiw : op.init.map (ArithExpr.denote aL) = op.init.map (ArithExpr.denote aE) :=
        mutWireValue_eq rfl (List.map_congr_left fun e he => hcongr e (hob.1.1.1.2 e he))
      have hev : op.eval aL = op.eval aE := by
        simp [SliceInitOp.eval, hcongr _ hob.1.1.1.1.1, hcongr _ hob.1.1.1.1.2,
          hcongr _ hob.1.1.2, hcongr _ hob.1.2, hiw]
      rw [hev, hcongr _ hob.2]
    cases hL : orig.rowLedgers callableId recvMult aL
    cases hR : orig.rowLedgers callableId recvMult aE
    simp only [hL, hR] at hCall hRom hRamL hAlloc hR16 hSiL
    congr

/-- **Chip-Level Optimization Soundness (`checkMutChipOpt_sound`):**
If `checkMutChipOpt orig opt cert = true` and `optRow` is a valid row of `opt` under `rom`, then
the lifted logical row `origRow := liftRow orig.numVars orig.name (liftFn cert.lift) optRow` is:
1. A valid row of `orig` (`orig.ValidRow rom origRow`),
2. Identical on the public interface (`name`, `isMutable`, `receive`, `toActiveMutRow.claim`),
3. Identical on all 6 per-bus LogUp ledgers `rowLedgers` (`CALL`, `ROM`, `RAM`, `ALLOC`,
   `RANGE16`, `SLICE_INIT`) for every `callableId` and `recvMult`,
4. Permutation-equivalent on `premises`, `activeFnMutCalls`, `activeSliceInitCalls`, and
   evaluated `activeRamOps`, with identical `toActiveMutRow.ownTicks`. -/
theorem checkMutChipOpt_sound [Field F] [DecidableEq F]
    {orig opt : MutChip F} {cert : MutChipOptCert F}
    (hok : checkMutChipOpt orig opt cert = true)
    {rom : MutWireROM F} {optRow : Row F}
    (hvalid : opt.ValidRow rom optRow) :
    let origRow := liftRow orig.numVars orig.name (liftFn cert.lift) optRow
    orig.name = opt.name ∧
    orig.isMutable = opt.isMutable ∧
    orig.ValidRow rom origRow ∧
    orig.receive origRow = opt.receive optRow ∧
    (orig.toActiveMutRow origRow).claim = (opt.toActiveMutRow optRow).claim ∧
    (∀ callableId recvMult,
      orig.rowLedgers callableId recvMult origRow.assignment =
        opt.rowLedgers callableId recvMult optRow.assignment) ∧
    (orig.premises origRow).Perm (opt.premises optRow) ∧
    (orig.activeFnMutCalls origRow).Perm (opt.activeFnMutCalls optRow) ∧
    (orig.activeSliceInitCalls origRow).Perm (opt.activeSliceInitCalls optRow) ∧
    ((orig.activeRamOps origRow).map (·.eval origRow.assignment)).Perm
      ((opt.activeRamOps optRow).map (·.eval optRow.assignment)) ∧
    (orig.toActiveMutRow origRow).ownTicks = (opt.toActiveMutRow optRow).ownTicks := by
  let σ := liftFn cert.lift
  let origRow := liftRow orig.numVars orig.name σ optRow
  let aOpt := optRow.assignment
  let aE := liftEnv σ aOpt
  rcases hvalid with ⟨_, _, hOptSat, hOptMem, hOptTs, hOptRc⟩
  unfold checkMutChipOpt at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hHeader, hIface⟩, hConsOk⟩, hSendsOk⟩, hMemOk⟩, hRamOk⟩, hTsOk⟩,
    hRcOk⟩, hSiOk⟩, hEvsOk⟩
  rcases hHeader with ⟨⟨⟨⟨⟨hOrigWf, _⟩, hNameEq⟩, hMutEq⟩, _⟩, _⟩
  rcases hIface with ⟨⟨⟨⟨⟨⟨⟨hInTys, hInLens⟩, hInEq⟩, hOutTy⟩, hOutLen⟩, hOutEq⟩, hTInOk⟩, hTOutOk⟩
  rcases hEvsOk with ⟨⟨⟨⟨⟨⟨⟨hOrigRamL, hOrigCallL⟩, hOrigSiL⟩, hOrigGuardOk⟩,
    hOptRamL⟩, hOptCallL⟩, hOptSiL⟩, hOptGuardOk⟩
  have hCongr := liftRow_congr_chip (rom := rom) hOrigWf σ optRow
  rcases hCongr with ⟨hRecC, hClaimC, hSatC, hMemC, hTsC, hRcC, hPremC,
    hRamOpC, hSiC, hCallC, hLedC⟩
  -- 1. Public interface equality
  have hInputsEq : orig.inputs.map (MutWireValue.map aE) =
      opt.inputs.map (MutWireValue.map aOpt) := by
    have hflat := checkAllIdealEq_sound hOptSat hInEq
    simp only [List.map_map, Function.comp_def] at hflat
    exact mutWireValueList_map_eq_of_flatMap hInTys hInLens hflat
  have hOutputEq : orig.output.map (ArithExpr.denote aE) =
      opt.output.map (ArithExpr.denote aOpt) := by
    have hout := checkAllIdealEq_sound hOptSat hOutEq
    simp only [List.map_map, Function.comp_def, ArithExpr.eval_subst] at hout
    exact mutWireValue_eq hOutTy hout
  have hTInEq : (match orig.tIn with | some v => aE v | none => 0) =
      (match opt.tIn with | some v => aOpt v | none => 0) := by
    cases h1 : orig.tIn with
    | none =>
        cases h2 : opt.tIn with
        | none => rfl
        | some _ => simp [h1, h2] at hTInOk
    | some v1 =>
        cases h2 : opt.tIn with
        | none => simp [h1, h2] at hTInOk
        | some v2 =>
            simp only [h1, h2] at hTInOk
            simpa [aE, aOpt, σ, liftEnv, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
              checkIdealEq_sound hOptSat hTInOk
  have hTOutEq : (match orig.tOut with | some e => e.denote aE | none => 0) =
      (match opt.tOut with | some e => e.denote aOpt | none => 0) := by
    cases h1 : orig.tOut with
    | none =>
        cases h2 : opt.tOut with
        | none => rfl
        | some _ => simp [h1, h2] at hTOutOk
    | some e1 =>
        cases h2 : opt.tOut with
        | none => simp [h1, h2] at hTOutOk
        | some e2 =>
            simp only [h1, h2] at hTOutOk
            simpa [aE, aOpt, σ, ArithExpr.eval_subst] using checkIdealEq_sound hOptSat hTOutOk
  have hTimingEq : (match orig.tIn, orig.tOut with
        | some v, some e => some (aE v, e.denote aE) | _, _ => none) =
      (match opt.tIn, opt.tOut with
        | some v, some e => some (aOpt v, e.denote aOpt) | _, _ => none) := by
    cases h1 : orig.tIn <;> cases h2 : opt.tIn <;>
      cases h3 : orig.tOut <;> cases h4 : opt.tOut <;>
      simp only [h1, h2, h3, h4] at hTInOk hTOutOk hTInEq hTOutEq ⊢
    all_goals try rfl
    all_goals try cases hTInOk
    all_goals try cases hTOutOk
    simp [hTInEq, hTOutEq]
  have hRecAssignEq : orig.receiveAssign aE = opt.receiveAssign aOpt := by
    simp [MutChip.receiveAssign, hNameEq, hInputsEq, hOutputEq, hTimingEq]
  have hRecEq : orig.receive origRow = opt.receive optRow := hRecC.trans hRecAssignEq
  have hClaimEq : (orig.toActiveMutRow origRow).claim = (opt.toActiveMutRow optRow).claim := by
    rw [hClaimC]
    simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
      Telescoping.CallClaim.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨hNameEq, hInputsEq, hOutputEq⟩, hTInEq, hTOutEq⟩
  -- 2. Constraints satisfaction
  have hOrigSatE : Satisfies orig.constraints aE := by
    intro c hc
    have h0 := checkAllIdealZero_sound hOptSat hConsOk (c.subst σ)
      (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rwa [ArithExpr.eval_subst] at h0
  have hOrigSat : Satisfies orig.constraints origRow.assignment := hSatC.mpr hOrigSatE
  -- 3. Memory validity lifting
  have hOrigMem : ∀ m ∈ orig.memory, m.Valid rom origRow.assignment := by
    have hE : ∀ m ∈ orig.memory, m.Valid rom aE :=
      checkBusPartition_lift_prop hOptSat hMemOk
        (fun m => m.Valid rom aE) (fun m => m.Valid rom aOpt)
        (fun m h0 hen => by
          rw [ArithExpr.eval_subst] at h0
          exact False.elim (zero_ne_one (h0.symm.trans hen)))
        (fun optM origM hmeta _ henEq hpayEq hoptV hen => by
          have hen1 : (origM.enable.subst σ).denote aOpt = 1 := by rwa [ArithExpr.eval_subst]
          have hoptEn : optM.enable.denote aOpt = 1 := henEq.trans hen1
          have hoptIn := hoptV hoptEn
          simp only [memMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmeta
          simp only [memPayload, List.map_cons, List.map_map, Function.comp_def,
            ArithExpr.subst_var, ArithExpr.eval_subst, List.cons.injEq] at hpayEq
          rcases hpayEq with ⟨haddr, hwords⟩
          have hvalEq : optM.value.map (ArithExpr.denote aOpt) =
              origM.value.map (ArithExpr.denote aE) :=
            mutWireValue_eq hmeta.1.symm hwords
          rwa [← haddr, ← hvalEq])
        hOptMem
    intro m hm; exact (hMemC m hm).mpr (hE m hm)
  -- 4. TsRangeCheck validity lifting
  have hOrigTs : ∀ chk ∈ orig.tsChecks, chk.Valid origRow.assignment := by
    have hE : ∀ chk ∈ orig.tsChecks, chk.Valid aE :=
      checkBusPartition_lift_prop hOptSat hTsOk
        (fun chk => chk.Valid aE) (fun chk => chk.Valid aOpt)
        (fun chk h0 hen => by
          rw [ArithExpr.eval_subst] at h0
          exact False.elim (zero_ne_one (h0.symm.trans hen)))
        (fun optC origC _ _ henEq hpayEq hoptV hen => by
          have hen1 : (origC.enable.subst σ).denote aOpt = 1 := by rwa [ArithExpr.eval_subst]
          have hoptEn : optC.enable.denote aOpt = 1 := henEq.trans hen1
          obtain ⟨hbound, hmatch⟩ := hoptV hoptEn
          simp only [tsCheckPayload, List.map_cons, List.map_map, Function.comp_def,
            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ArithExpr.subst_var,
            ArithExpr.eval_subst, List.cons.injEq] at hpayEq
          rcases hpayEq with ⟨hdiff, hlimbsEq⟩
          have hlimbsE : optC.limbs.map aOpt = origC.limbs.map aE := hlimbsEq
          refine ⟨?_, ?_⟩
          · intro v hv
            have hmem : aE v ∈ origC.limbs.map aE := List.mem_map.mpr ⟨v, hv, rfl⟩
            rw [← hlimbsE] at hmem
            obtain ⟨u, hu, huv⟩ := List.mem_map.mp hmem
            obtain ⟨n, hn, hnu⟩ := hbound u hu
            exact ⟨n, hn, huv.symm.trans hnu⟩
          · cases h1 : origC.limbs with
            | nil =>
                cases h2 : optC.limbs with
                | nil => simpa [h2] using hmatch
                | cons _ _ => simp [h1, h2] at hlimbsE
            | cons l0 r0 =>
              cases h2 : optC.limbs with
              | nil => simp [h1, h2] at hlimbsE
              | cons k0 s0 =>
                cases r0 with
                | nil =>
                    cases s0 with
                    | nil => simpa [h2] using hmatch
                    | cons _ _ => simp [h1, h2] at hlimbsE
                | cons l1 r1 =>
                  cases s0 with
                  | nil => simp [h1, h2] at hlimbsE
                  | cons k1 s1 =>
                    cases r1 with
                    | nil =>
                        cases s1 with
                        | nil => simpa [h2] using hmatch
                        | cons _ _ => simp [h1, h2] at hlimbsE
                    | cons l2 r2 =>
                      cases s1 with
                      | nil => simp [h1, h2] at hlimbsE
                      | cons k2 s2 =>
                        cases r2 with
                        | nil =>
                            cases s2 with
                            | nil =>
                                simp only [h1, h2, List.map_cons, List.map_nil, List.cons.injEq,
                                  and_true] at hlimbsE
                                simp only [h2] at hmatch
                                simp only
                                dsimp only [aE, aOpt, σ, ArithExpr.denote] at hdiff hlimbsE hmatch ⊢
                                rw [← hdiff, ← hlimbsE.1, ← hlimbsE.2.1, ← hlimbsE.2.2]
                                exact hmatch
                            | cons _ _ => simp [h1, h2] at hlimbsE
                        | cons _ _ =>
                            cases s2 with
                            | nil => simp [h1, h2] at hlimbsE
                            | cons _ _ => simpa [h2] using hmatch)
        hOptTs
    intro chk hchk; exact (hTsC chk hchk).mpr (hE chk hchk)
  -- 5. Range48Check validity lifting
  have hOrigRc : ∀ rc ∈ orig.rangeChecks, rc.Valid origRow.assignment := by
    have hE : ∀ rc ∈ orig.rangeChecks, rc.Valid aE :=
      checkBusPartition_lift_prop hOptSat hRcOk
        (fun rc => rc.Valid aE) (fun rc => rc.Valid aOpt)
        (fun rc h0 hen => by rw [ArithExpr.eval_subst] at h0; exact absurd h0 hen)
        (fun optC origC _ _ henEq hpayEq hoptV hen => by
          have hoptEn : optC.enable.denote aOpt ≠ 0 := by
            rw [henEq, ArithExpr.eval_subst]; exact hen
          obtain ⟨hbound, hmatch⟩ := hoptV hoptEn
          simp only [rangeCheckPayload, List.map_cons, List.map_map, Function.comp_def,
            ArithExpr.subst_var, ArithExpr.eval_subst, List.cons.injEq] at hpayEq
          rcases hpayEq with ⟨hvalEq, hlimbsEq⟩
          have hlimbsE : optC.limbs.map aOpt = origC.limbs.map aE := hlimbsEq
          refine ⟨?_, ?_⟩
          · intro v hv
            have hmem : aE v ∈ origC.limbs.map aE := List.mem_map.mpr ⟨v, hv, rfl⟩
            rw [← hlimbsE] at hmem
            obtain ⟨u, hu, huv⟩ := List.mem_map.mp hmem
            obtain ⟨n, hn, hnu⟩ := hbound u hu
            exact ⟨n, hn, huv.symm.trans hnu⟩
          · cases h1 : origC.limbs with
            | nil =>
                cases h2 : optC.limbs with
                | nil => simpa [h2] using hmatch
                | cons _ _ => simp [h1, h2] at hlimbsE
            | cons l0 r0 =>
              cases h2 : optC.limbs with
              | nil => simp [h1, h2] at hlimbsE
              | cons k0 s0 =>
                cases r0 with
                | nil =>
                    cases s0 with
                    | nil => simpa [h2] using hmatch
                    | cons _ _ => simp [h1, h2] at hlimbsE
                | cons l1 r1 =>
                  cases s0 with
                  | nil => simp [h1, h2] at hlimbsE
                  | cons k1 s1 =>
                    cases r1 with
                    | nil =>
                        cases s1 with
                        | nil => simpa [h2] using hmatch
                        | cons _ _ => simp [h1, h2] at hlimbsE
                    | cons l2 r2 =>
                      cases s1 with
                      | nil => simp [h1, h2] at hlimbsE
                      | cons k2 s2 =>
                        cases r2 with
                        | nil =>
                            cases s2 with
                            | nil =>
                                simp only [h1, h2, List.map_cons, List.map_nil, List.cons.injEq,
                                  and_true] at hlimbsE
                                simp only [h2] at hmatch
                                simp only
                                dsimp only [aE, aOpt, σ, ArithExpr.denote] at hvalEq hlimbsE hmatch ⊢
                                rw [← hvalEq, ← hlimbsE.1, ← hlimbsE.2.1, ← hlimbsE.2.2]
                                exact hmatch
                            | cons _ _ => simp [h1, h2] at hlimbsE
                        | cons _ _ =>
                            cases s2 with
                            | nil => simp [h1, h2] at hlimbsE
                            | cons _ _ => simpa [h2] using hmatch)
        hOptRc
    intro rc hrc; exact (hRcC rc hrc).mpr (hE rc hrc)
  have hOrigValid : orig.ValidRow rom origRow :=
    ⟨hOrigWf, liftRow_length _ _ _ _, hOrigSat, hOrigMem, hOrigTs, hOrigRc⟩
  -- 6. All 6 per-bus rowLedgers equality
  have hLedgersEq : ∀ callableId recvMult,
      orig.rowLedgers callableId recvMult origRow.assignment =
        opt.rowLedgers callableId recvMult optRow.assignment := by
    intro callableId recvMult
    rw [hLedC]
    have hCallEq : (orig.rowLedgers callableId recvMult aE).call =
        (opt.rowLedgers callableId recvMult aOpt).call := by
      simp only [MutChip.rowLedgers, hRecAssignEq]
      congr 1
      apply checkBusPartition_sum_eq hOptSat hSendsOk
        (fun s => Finsupp.single (encodeMutMessage callableId (s.message aE)) (s.enable.denote aE))
        (fun s => Finsupp.single (encodeMutMessage callableId (s.message aOpt)) (s.enable.denote aOpt))
      · intro s h0
        rw [ArithExpr.eval_subst] at h0
        simp [aE, aOpt, σ, h0]
      · intro optS gItems hmeta hval
        have hml := mergedLookup_map_ledger_eq hval
          (fun xs => [(callTag : F), (callableId optS.channel : F)] ++ xs) 1
        simp only [one_mul, List.map_map, Function.comp_def] at hml
        rw [sendPayload_encodeMutMessage_var callableId aOpt optS, hml]
        congr 1
        apply List.map_congr_left
        intro s hs
        have hch : s.channel = optS.channel := by
          have hm := hmeta s hs
          simp only [sendMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
          exact hm.1.1.1.1.1
        rw [← hch, ← sendPayload_encodeMutMessage callableId σ aOpt s, ArithExpr.eval_subst]
    have hRomEq : (orig.rowLedgers callableId recvMult aE).rom =
        (opt.rowLedgers callableId recvMult aOpt).rom := by
      simp only [MutChip.rowLedgers]
      apply checkBusPartition_sum_eq hOptSat hMemOk
      · intro m h0
        rw [ArithExpr.eval_subst] at h0
        simp [aE, aOpt, σ, h0]
      · intro optM gItems hmeta hval
        have hml := mergedLookup_map_ledger_eq hval
          (fun xs => [(romTag : F), (optM.value.words.length : F)] ++ xs) 1
        simp only [one_mul, List.map_map, Function.comp_def] at hml
        have hLhs : [(romTag : F), (optM.value.words.length : F), optM.address.denote aOpt] ++
            optM.value.words.map (ArithExpr.denote aOpt) =
            [(romTag : F), (optM.value.words.length : F)] ++
              (memPayload ArithExpr.var optM).map (·.denote aOpt) := by
          simp [memPayload, List.map_map, Function.comp_def]
        rw [hLhs, hml]
        congr 1
        apply List.map_congr_left
        intro m hm
        have hlen : m.value.words.length = optM.value.words.length := by
          have hmt := hmeta m hm
          simp only [memMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
          exact hmt.2
        rw [← hlen, ArithExpr.eval_subst]
        simp [memPayload, List.map_map, Function.comp_def, ArithExpr.eval_subst, aE, aOpt, σ]
    have hAllocEq : (orig.rowLedgers callableId recvMult aE).alloc =
        (opt.rowLedgers callableId recvMult aOpt).alloc := by
      simp only [MutChip.rowLedgers]
      apply checkBusPartition_sum_eq hOptSat hRamOk
      · intro op h0
        rw [ArithExpr.eval_subst] at h0
        by_cases hk : op.kind = .alloc <;> simp [hk, aE, aOpt, σ, h0]
      · intro optOp gItems hmeta hval
        by_cases hk : optOp.kind = .alloc
        · have hml := mergedLookup_map_ledger_eq hval
            (fun xs => encodeAllocTuple (optOp.width, xs.getD 0 0)) (-1)
          simp only [hk, ↓reduceIte]
          have hLhs : Finsupp.single (encodeAllocTuple (optOp.width, optOp.address.denote aOpt))
              (-optOp.enable.denote aOpt) =
              Finsupp.single (encodeAllocTuple (optOp.width,
                ((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 0 0))
                (-1 * optOp.enable.denote aOpt) := by
            simp [ramPayload]
          rw [hLhs, hml]
          simp only [List.map_map, Function.comp_def]
          congr 1
          apply List.map_congr_left
          intro op hop
          have hmt := hmeta op hop
          simp only [ramMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
          have hkop : op.kind = .alloc := hmt.1.1.1.1.1.trans hk
          have hwop : op.width = optOp.width := hmt.1.1.1.1.2
          simp [hkop, hwop, ramPayload, ArithExpr.eval_subst, aE, aOpt, σ]
        · simp only [hk, ↓reduceIte]
          symm
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hv
          have hmt := hmeta op hop
          simp only [ramMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
          have hkop : op.kind ≠ .alloc := by rw [hmt.1.1.1.1.1]; exact hk
          simp [hkop]
    have hRamEq : (orig.rowLedgers callableId recvMult aE).ram =
        (opt.rowLedgers callableId recvMult aOpt).ram := by
      simp only [MutChip.rowLedgers]
      apply checkBusPartition_sum_eq hOptSat hRamOk
      · intro op h0
        rw [ArithExpr.eval_subst] at h0
        by_cases hk : op.kind ≠ .alloc <;> simp [hk, aE, aOpt, σ, h0]
      · intro optOp gItems hmeta hval
        have hPush := mergedLookup_map_ledger_eq hval
          (fun xs => encodeRamTuple (optOp.width, xs.getD 0 0, xs.getD 2 0,
            xs.drop (3 + optOp.oldValue.words.length))) 1
        have hPushEq :
            Finsupp.single (encodeRamTuple (optOp.width, optOp.address.denote aOpt,
              optOp.curTs.denote aOpt, optOp.newValue.words.map (ArithExpr.denote aOpt)))
              (optOp.enable.denote aOpt) =
            (gItems.map fun op =>
              Finsupp.single (encodeRamTuple (op.width, op.address.denote aE,
                op.curTs.denote aE, op.newValue.words.map (ArithExpr.denote aE)))
                (op.enable.denote aE)).sum := by
          have hL : encodeRamTuple (optOp.width, optOp.address.denote aOpt, optOp.curTs.denote aOpt,
                optOp.newValue.words.map (ArithExpr.denote aOpt)) =
              encodeRamTuple (optOp.width,
                ((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 0 0,
                ((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 2 0,
                ((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).drop
                  (3 + optOp.oldValue.words.length)) := by
            simp only [ramPayload, List.map_append, List.map_cons, List.map_nil, List.map_map,
              Function.comp_def, ArithExpr.subst_var, List.cons_append, List.nil_append,
              List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
              Nat.add_comm 3, Nat.add_assoc]
            simp [List.drop_left']
          rw [hL, ← one_mul (optOp.enable.denote aOpt), hPush, List.map_map]
          congr 1
          apply List.map_congr_left
          intro op hop
          have hmt := hmeta op hop
          simp only [ramMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
          have hwop := hmt.1.1.1.1.2
          have hovLen := hmt.1.1.2
          simp only [Function.comp_def, one_mul, ArithExpr.eval_subst, ramPayload,
            List.map_append, List.map_cons, List.map_nil, List.map_map,
            List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
            hwop, ← hovLen]
          simp [List.drop_succ_cons, Nat.add_comm 3, List.drop_left', aE, aOpt, σ]
        have hPullEq :
            (if optOp.kind ≠ .alloc then
              Finsupp.single (encodeRamTuple (optOp.width, optOp.address.denote aOpt,
                optOp.prevTs.denote aOpt, optOp.oldValue.words.map (ArithExpr.denote aOpt)))
                (-(optOp.enable.denote aOpt))
            else 0) =
            (gItems.map fun op =>
              if op.kind ≠ .alloc then
                Finsupp.single (encodeRamTuple (op.width, op.address.denote aE,
                  op.prevTs.denote aE, op.oldValue.words.map (ArithExpr.denote aE)))
                  (-(op.enable.denote aE))
              else 0).sum := by
          by_cases hk : optOp.kind = .alloc
          · simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte]
            symm
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hv
            have hmt := hmeta op hop
            simp only [ramMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
            have hkop : op.kind = .alloc := hmt.1.1.1.1.1.trans hk
            simp only [hkop, ne_eq, not_true_eq_false, ↓reduceIte]
          · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
            have hPull := mergedLookup_map_ledger_eq hval
              (fun xs => encodeRamTuple (optOp.width, xs.getD 0 0, xs.getD 1 0,
                (xs.drop 3).take optOp.oldValue.words.length)) (-1)
            have hL : encodeRamTuple (optOp.width, optOp.address.denote aOpt,
                  optOp.prevTs.denote aOpt, optOp.oldValue.words.map (ArithExpr.denote aOpt)) =
                encodeRamTuple (optOp.width,
                  ((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 0 0,
                  ((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 1 0,
                  (((ramPayload ArithExpr.var optOp).map (·.denote aOpt)).drop 3).take
                    optOp.oldValue.words.length) := by
              simp [ramPayload, List.map_map, Function.comp_def, List.take_left']
            rw [hL, show -optOp.enable.denote aOpt = -1 * optOp.enable.denote aOpt by ring,
              hPull, List.map_map]
            congr 1
            apply List.map_congr_left
            intro op hop
            have hmt := hmeta op hop
            simp only [ramMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
            have hkop : op.kind ≠ .alloc := by rw [hmt.1.1.1.1.1]; exact hk
            have hwop := hmt.1.1.1.1.2
            have hovLen := hmt.1.1.2
            simp [hkop, hwop, ← hovLen, ramPayload, List.map_map, Function.comp_def,
              ArithExpr.eval_subst, List.take_left', aE, aOpt, σ]
        rw [list_map_add_sum, ← hPullEq, ← hPushEq]
    have hR16Eq : (orig.rowLedgers callableId recvMult aE).range16 =
        (opt.rowLedgers callableId recvMult aOpt).range16 := by
      simp only [MutChip.rowLedgers]
      rw [sum_flatMap_eq, sum_flatMap_eq, sum_flatMap_eq, sum_flatMap_eq]
      congr 1
      · apply checkBusPartition_sum_eq hOptSat hTsOk
        · intro chk h0
          rw [ArithExpr.eval_subst] at h0
          exact List.sum_eq_zero fun v hv => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp [aE, aOpt, σ, h0]
        · intro optC gItems hmeta hval
          have hrangeOpt : (optC.limbs.map fun v =>
              Finsupp.single (encodeRange16Tuple (aOpt v)) (optC.enable.denote aOpt)).sum =
              ((List.range optC.limbs.length).map fun r =>
                Finsupp.single (encodeRange16Tuple
                  (((tsCheckPayload ArithExpr.var optC).map (·.denote aOpt)).getD (r + 1) 0))
                  (1 * optC.enable.denote aOpt)).sum := by
            congr 1
            apply List.ext_getElem (by simp)
            intro r hr1 hr2
            have hr : r < optC.limbs.length := by simpa using hr1
            simp only [List.getElem_map, List.getElem_range, one_mul, tsCheckPayload,
              List.map_cons, List.map_map, Function.comp_def, List.getD_eq_getElem?_getD,
              List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hr,
              Option.map_some, Option.getD_some, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
          rw [hrangeOpt]
          have hstep : ((List.range optC.limbs.length).map fun r =>
              Finsupp.single (encodeRange16Tuple
                (((tsCheckPayload ArithExpr.var optC).map (·.denote aOpt)).getD (r + 1) 0))
                (1 * optC.enable.denote aOpt)).sum =
              ((List.range optC.limbs.length).map fun r =>
                (gItems.map fun chk =>
                  Finsupp.single (encodeRange16Tuple
                    (((tsCheckPayload σ chk).map (·.denote aOpt)).getD (r + 1) 0))
                    (1 * (chk.enable.subst σ).denote aOpt)).sum).sum := by
            congr 1
            apply List.map_congr_left
            intro r _
            simpa [List.map_map, Function.comp_def] using
              mergedLookup_map_ledger_eq hval
                (fun xs => encodeRange16Tuple (xs.getD (r + 1) 0)) 1
          rw [hstep, list_sum_swap]
          congr 1
          apply List.map_congr_left
          intro chk hchk
          have hlen : chk.limbs.length = optC.limbs.length := by
            simpa [tsCheckMetaMatch] using hmeta chk hchk
          congr 1
          apply List.ext_getElem (by simp [hlen])
          intro r hr1 hr2
          have hr : r < chk.limbs.length := by simpa [hlen] using hr1
          simp only [List.getElem_map, List.getElem_range, one_mul, ArithExpr.eval_subst,
            tsCheckPayload, List.map_cons, List.map_map, Function.comp_def,
            List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some, aE, aOpt, σ, liftEnv]
      · apply checkBusPartition_sum_eq hOptSat hRcOk
        · intro rc h0
          rw [ArithExpr.eval_subst] at h0
          exact List.sum_eq_zero fun v hv => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp [aE, aOpt, σ, h0]
        · intro optC gItems hmeta hval
          have hrangeOpt : (optC.limbs.map fun v =>
              Finsupp.single (encodeRange16Tuple (aOpt v)) (optC.enable.denote aOpt)).sum =
              ((List.range optC.limbs.length).map fun r =>
                Finsupp.single (encodeRange16Tuple
                  (((rangeCheckPayload ArithExpr.var optC).map (·.denote aOpt)).getD (r + 1) 0))
                  (1 * optC.enable.denote aOpt)).sum := by
            congr 1
            apply List.ext_getElem (by simp)
            intro r hr1 hr2
            have hr : r < optC.limbs.length := by simpa using hr1
            simp only [List.getElem_map, List.getElem_range, one_mul, rangeCheckPayload,
              List.map_cons, List.map_map, Function.comp_def, List.getD_eq_getElem?_getD,
              List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hr,
              Option.map_some, Option.getD_some, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
          rw [hrangeOpt]
          have hstep : ((List.range optC.limbs.length).map fun r =>
              Finsupp.single (encodeRange16Tuple
                (((rangeCheckPayload ArithExpr.var optC).map (·.denote aOpt)).getD (r + 1) 0))
                (1 * optC.enable.denote aOpt)).sum =
              ((List.range optC.limbs.length).map fun r =>
                (gItems.map fun rc =>
                  Finsupp.single (encodeRange16Tuple
                    (((rangeCheckPayload σ rc).map (·.denote aOpt)).getD (r + 1) 0))
                    (1 * (rc.enable.subst σ).denote aOpt)).sum).sum := by
            congr 1
            apply List.map_congr_left
            intro r _
            simpa [List.map_map, Function.comp_def] using
              mergedLookup_map_ledger_eq hval
                (fun xs => encodeRange16Tuple (xs.getD (r + 1) 0)) 1
          rw [hstep, list_sum_swap]
          congr 1
          apply List.map_congr_left
          intro rc hrc
          have hlen : rc.limbs.length = optC.limbs.length := by
            simpa [rangeCheckMetaMatch] using hmeta rc hrc
          congr 1
          apply List.ext_getElem (by simp [hlen])
          intro r hr1 hr2
          have hr : r < rc.limbs.length := by simpa [hlen] using hr1
          simp only [List.getElem_map, List.getElem_range, one_mul, ArithExpr.eval_subst,
            rangeCheckPayload, List.map_cons, List.map_map, Function.comp_def,
            List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some, aE, aOpt, σ, liftEnv]
    have hSiEq : (orig.rowLedgers callableId recvMult aE).sliceInit =
        (opt.rowLedgers callableId recvMult aOpt).sliceInit := by
      simp only [MutChip.rowLedgers]
      apply checkBusPartition_sum_eq hOptSat hSiOk
      · intro op h0
        rw [ArithExpr.eval_subst] at h0
        simp [aE, aOpt, σ, h0]
      · intro optOp gItems hmeta hval
        have hml := mergedLookup_map_ledger_eq hval
          (fun xs => encodeSliceInitCall ⟨optOp.width, xs.getD 0 0, xs.getD 1 0, xs.drop 4,
            xs.getD 2 0, xs.getD 3 0⟩) 1
        have hL : encodeSliceInitCall (sliceInitOpEvalToCall (optOp.eval aOpt)) =
            encodeSliceInitCall ⟨optOp.width,
              ((sliceInitPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 0 0,
              ((sliceInitPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 1 0,
              ((sliceInitPayload ArithExpr.var optOp).map (·.denote aOpt)).drop 4,
              ((sliceInitPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 2 0,
              ((sliceInitPayload ArithExpr.var optOp).map (·.denote aOpt)).getD 3 0⟩ := by
          simp [sliceInitPayload, sliceInitOpEvalToCall, SliceInitOp.eval, MutWireValue.map,
            List.map_map, Function.comp_def]
        rw [hL, ← one_mul (optOp.enable.denote aOpt), hml, List.map_map]
        congr 1
        apply List.map_congr_left
        intro op hop
        have hmt := hmeta op hop
        simp only [sliceInitMetaMatch, Bool.and_eq_true, decide_eq_true_eq] at hmt
        simp [Function.comp_def, hmt.1.1, sliceInitPayload, sliceInitOpEvalToCall,
          SliceInitOp.eval, MutWireValue.map, List.map_map, ArithExpr.eval_subst, aE, aOpt, σ]
    cases hL : orig.rowLedgers callableId recvMult aE
    cases hR : opt.rowLedgers callableId recvMult aOpt
    simp only [hL, hR] at hCallEq hRomEq hRamEq hAllocEq hR16Eq hSiEq
    congr
  -- 7. Active premises, activeFnMutCalls, activeSliceInitCalls, activeRamOps permutations
  have hPremPerm : (orig.premises origRow).Perm (opt.premises optRow) := by
    rw [hPremC]
    have hfilt : ∀ (ss : List (MutSend F)) (a : Var → F),
        ss.filterMap (fun s => if s.enable.denote a = 1 then some (s.message a) else none) =
        ss.flatMap (fun s => if s.enable.denote a = 1 then [s.message a] else []) := by
      intro ss a
      induction ss with
      | nil => rfl
      | cons s rest ih =>
          simp only [List.filterMap_cons, List.flatMap_cons]
          by_cases h1 : s.enable.denote a = 1 <;> simp [h1, ih]
    rw [hfilt orig.sends aE]
    change (orig.sends.flatMap _).Perm (opt.sends.filterMap _)
    rw [hfilt opt.sends aOpt]
    apply checkBusPartition_active_perm hOptSat hSendsOk
    · intro s h0
      rw [ArithExpr.eval_subst] at h0
      simp [aE, aOpt, σ, h0]
    · intro optS gItems hmeta hval
      have hact := mergedLookup_active_eq_one hval
      by_cases hopt1 : optS.enable.denote optRow.assignment = 1
      · simp only [hopt1, ↓reduceIte] at hact
        simp only [aOpt, hopt1, ↓reduceIte]
        have hlen1 : (gItems.flatMap fun s => if s.enable.denote aE = 1 then [s.message aE] else []).length = 1 := by
          have hlenMap : ∀ {α' β' : Type} (l : List α') (p : α' → Prop) [DecidablePred p]
              (f : α' → β') (g : α' → List F),
              (l.flatMap fun x => if p x then [f x] else []).length =
                (l.flatMap fun x => if p x then [g x] else []).length := by
            intro _ _ l p _ f g
            induction l with
            | nil => rfl
            | cons x xs ih =>
                simp only [List.flatMap_cons, List.length_append]
                by_cases hpx : p x <;> simp [hpx, ih]
          have h1 := hlenMap gItems (fun s => s.enable.denote aE = 1) (fun s => s.message aE)
            (fun s => (sendPayload σ s).map (·.denote aOpt))
          have h2 : (gItems.flatMap fun s =>
              if s.enable.denote aE = 1 then [(sendPayload σ s).map (·.denote aOpt)] else []) =
              [(sendPayload ArithExpr.var optS).map (·.denote aOpt)] := by
            rw [hact, List.flatMap_map]
            apply List.flatMap_congr
            intro s _; simp [aE, aOpt, σ, ArithExpr.eval_subst]
          rw [h1, h2]; rfl
        cases hl : gItems.flatMap (fun s => if s.enable.denote aE = 1 then [s.message aE] else []) with
        | nil => simp [hl] at hlen1
        | cons msg rest =>
            cases rest with
            | cons _ _ => simp [hl] at hlen1
            | nil =>
                have hmsgMem : msg ∈ gItems.flatMap
                    (fun s => if s.enable.denote aE = 1 then [s.message aE] else []) := by
                  rw [hl]; simp
                obtain ⟨s, hs, hsm⟩ := List.mem_flatMap.mp hmsgMem
                by_cases hs1 : s.enable.denote aE = 1
                · simp only [hs1, ↓reduceIte, List.mem_singleton] at hsm
                  subst hsm
                  have hne : (s.enable.subst σ).denote aOpt ≠ 0 := by
                    rw [ArithExpr.eval_subst, hs1]; exact one_ne_zero
                  have hpay := (mergedLookup_member_active_eq hval
                    (List.mem_map.mpr ⟨s, hs, rfl⟩) hne).2
                  rw [sendPayload_denote_eq_msg (hmeta s hs) hpay]
                · simp [hs1] at hsm
      · simp only [hopt1, ↓reduceIte] at hact
        simp only [aOpt, hopt1, ↓reduceIte]
        have hnil : gItems.flatMap (fun s => if s.enable.denote aE = 1 then [s.message aE] else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro s hs
          by_cases hs1 : s.enable.denote aE = 1
          · exfalso
            have hmem : (sendPayload σ s).map (·.denote optRow.assignment) ∈
                (gItems.map fun x => (x.enable.subst σ, sendPayload σ x)).flatMap fun m =>
                  if m.1.denote optRow.assignment = 1 then [m.2.map (·.denote optRow.assignment)] else [] := by
              rw [List.mem_flatMap]
              refine ⟨(s.enable.subst σ, sendPayload σ s), List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
              simp [ArithExpr.eval_subst]
              exact hs1
            rw [← hact] at hmem
            simp at hmem
          · simp [hs1]
        rw [hnil]
  -- Event leaf guard vanishing on orig (under aE) and opt (under aOpt)
  have hOrigEvAct := MutEvent.active_eq_filter_leaves aE orig.events (fun p hp => by
    have h0 := checkAllIdealZero_sound hOptSat hOrigGuardOk (p.subst σ)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rwa [ArithExpr.eval_subst] at h0)
  have hOptEvAct := MutEvent.active_eq_filter_leaves optRow.assignment opt.events
    (checkAllIdealZero_sound hOptSat hOptGuardOk)
  have hOrigRamEq := listEqBy_eq ramOpEq_eq hOrigRamL
  have hOrigCallEq := listEqBy_eq mutSendEq_eq hOrigCallL
  have hOrigSiEq := listEqBy_eq sliceInitOpEq_eq hOrigSiL
  have hOptRamEq := listEqBy_eq ramOpEq_eq hOptRamL
  have hOptCallEq := listEqBy_eq mutSendEq_eq hOptCallL
  have hOptSiEq := listEqBy_eq sliceInitOpEq_eq hOptSiL
  -- 8. activeFnMutCalls permutation (directly from hPremPerm restricted to timing.isSome!)
  have hFnCallsPerm : (orig.activeFnMutCalls origRow).Perm (opt.activeFnMutCalls optRow) := by
    have hproj : ∀ (c : MutChip F) (a : Var → F),
        (c.sends.filter (·.timing.isSome)).filterMap
          (fun s => if s.enable.denote a = 1 then s.callClaim? a else none) =
        (c.sends.filterMap (fun s => if s.enable.denote a = 1 then some (s.message a) else none)).filterMap
          MutMessage.callClaim? := by
      intro c a
      induction c.sends with
      | nil => rfl
      | cons s rest ih =>
          simp only [List.filter_cons, List.filterMap_cons]
          cases hT : s.timing with
          | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : s.enable.denote a = 1
              · simp only [h1, ↓reduceIte, List.filterMap_cons]
                have hnone : (s.message a).callClaim? = none := by
                  simp [MutMessage.callClaim?, MutSend.message, hT]
                rw [hnone, ih]
              · simp only [h1, ↓reduceIte, List.filterMap_cons, ih]
          | some p =>
              simp only [Option.isSome_some, ↓reduceIte, List.filterMap_cons]
              by_cases h1 : s.enable.denote a = 1
              · simp only [h1, ↓reduceIte, List.filterMap_cons]
                cases hc : (s.message a).callClaim? with
                | none =>
                    have hs : s.callClaim? a = none := hc
                    simp only [hs, ih]
                | some c =>
                    have hs : s.callClaim? a = some c := hc
                    simp only [hs, ih]
              · simp only [h1, ↓reduceIte, List.filterMap_cons, ih]
    rw [hCallC, hOrigEvAct.2.2, hOrigCallEq, hproj orig aE]
    have hOptActive : opt.activeFnMutCalls optRow =
        (opt.premises optRow).filterMap MutMessage.callClaim? := by
      unfold MutChip.activeFnMutCalls MutChip.premises
      exact hOptEvAct.2.2.trans (by rw [hOptCallEq, hproj opt optRow.assignment])
    rw [hOptActive, ← hPremC]
    exact hPremPerm.filterMap _
  -- 9. activeSliceInitCalls permutation
  have hSiCallsPerm : (orig.activeSliceInitCalls origRow).Perm (opt.activeSliceInitCalls optRow) := by
    have hfilt : ∀ (ops : List (SliceInitOp F)) (a : Var → F),
        (ops.filter (fun op => decide (op.enable.denote a ≠ 0))).map (·.toSliceInitCall a) =
        ops.flatMap (fun op => if op.enable.denote a ≠ 0 then [op.toSliceInitCall a] else []) := by
      intro ops a
      induction ops with
      | nil => rfl
      | cons op rest ih =>
          simp only [List.filter_cons, List.flatMap_cons]
          by_cases h0 : op.enable.denote a = 0
          · have hdec : decide (op.enable.denote a ≠ 0) = false := by simp [h0]
            have hne : ¬(op.enable.denote a ≠ 0) := by simp [h0]
            rw [hdec, if_neg Bool.false_ne_true, if_neg hne, List.nil_append, ih]
          · have hdec : decide (op.enable.denote a ≠ 0) = true := by simp [h0]
            have hne : op.enable.denote a ≠ 0 := h0
            rw [hdec, if_pos rfl, if_pos hne, List.map_cons, List.singleton_append, ih]
    have hSiEvalEq : orig.activeSliceInitCalls origRow =
        (orig.activeSliceInits origRow).map (·.toSliceInitCall aE) := by
      unfold MutChip.activeSliceInitCalls
      rw [hSiC, hOrigEvAct.2.1, hOrigSiEq]
      apply List.map_congr_left
      intro op hop
      have hmem : op ∈ orig.sliceInits := (List.mem_filter.mp hop).1
      simp only [MutChip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hOrigWf
      have hob := hOrigWf.1.2 op hmem
      simp only [SliceInitOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hob
      have hc : ∀ e : ArithExpr F, e.inBounds orig.numVars = true →
          e.denote origRow.assignment = e.denote aE :=
        fun _ hb => ArithExpr.denote_congr_inBounds (fun _ hv => liftRow_assignment_lt hv) hb
      simp only [SliceInitOp.toSliceInitCall, hc _ hob.1.1.1.1.1, hc _ hob.1.1.1.1.2,
        hc _ hob.1.1.2, hc _ hob.1.2]
      congr 1
      exact List.map_congr_left fun e he => hc e (hob.1.1.1.2 e he)
    rw [hSiEvalEq, hSiC, hOrigEvAct.2.1, hOrigSiEq, hfilt orig.sliceInits aE]
    have hOptSi : opt.activeSliceInitCalls optRow =
        opt.sliceInits.flatMap (fun op =>
          if op.enable.denote optRow.assignment ≠ 0 then [op.toSliceInitCall optRow.assignment] else []) := by
      unfold MutChip.activeSliceInitCalls MutChip.activeSliceInits
      rw [hOptEvAct.2.1, hOptSiEq, hfilt opt.sliceInits optRow.assignment]
    rw [hOptSi]
    apply checkBusPartition_active_perm hOptSat hSiOk
    · intro op h0
      rw [ArithExpr.eval_subst] at h0
      simp [aE, aOpt, σ, h0]
    · intro optOp gItems hmeta hval
      have hact := mergedLookup_active_ne_zero hval
      by_cases hopt0 : optOp.enable.denote optRow.assignment = 0
      · simp only [hopt0, ne_eq, not_true_eq_false, ↓reduceIte] at hact ⊢
        have hnil : gItems.flatMap (fun op =>
            if op.enable.denote aE ≠ 0 then [op.toSliceInitCall aE] else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro op hop
          by_cases he : op.enable.denote aE = 0
          · simp [he]
          · exfalso
            have hmem : (sliceInitPayload σ op).map (·.denote optRow.assignment) ∈
                (gItems.map fun x => (x.enable.subst σ, sliceInitPayload σ x)).flatMap fun m =>
                  if m.1.denote optRow.assignment ≠ 0 then [m.2.map (·.denote optRow.assignment)] else [] := by
              rw [List.mem_flatMap]
              refine ⟨(op.enable.subst σ, sliceInitPayload σ op),
                List.mem_map.mpr ⟨op, hop, rfl⟩, ?_⟩
              simp [ArithExpr.eval_subst]
              exact he
            rw [← hact] at hmem; simp at hmem
        rw [hnil]
      · simp only [hopt0, ne_eq, not_false_eq_true, ↓reduceIte] at hact ⊢
        have hlen1 : (gItems.flatMap fun op =>
            if op.enable.denote aE ≠ 0 then [op.toSliceInitCall aE] else []).length = 1 := by
          have hlenMap : ∀ {α' β' : Type} (l : List α') (p : α' → Prop) [DecidablePred p]
              (f : α' → β') (g : α' → List F),
              (l.flatMap fun x => if p x then [f x] else []).length =
                (l.flatMap fun x => if p x then [g x] else []).length := by
            intro _ _ l p _ f g
            induction l with
            | nil => rfl
            | cons x xs ih =>
                simp only [List.flatMap_cons, List.length_append]
                by_cases hpx : p x <;> simp [hpx, ih]
          have h1 := hlenMap gItems (fun op => op.enable.denote aE ≠ 0)
            (fun op => op.toSliceInitCall aE)
            (fun op => (sliceInitPayload σ op).map (·.denote optRow.assignment))
          have h2 : (gItems.flatMap fun op =>
              if op.enable.denote aE ≠ 0 then [(sliceInitPayload σ op).map (·.denote optRow.assignment)] else []) =
              [(sliceInitPayload ArithExpr.var optOp).map (·.denote optRow.assignment)] := by
            rw [hact, List.flatMap_map]
            apply List.flatMap_congr
            intro op _; simp [aE, aOpt, σ, ArithExpr.eval_subst]
          rw [h1, h2]; rfl
        cases hl : gItems.flatMap (fun op =>
            if op.enable.denote aE ≠ 0 then [op.toSliceInitCall aE] else []) with
        | nil => rw [hl] at hlen1; simp at hlen1
        | cons c rest =>
            cases rest with
            | cons _ _ => rw [hl] at hlen1; simp at hlen1
            | nil =>
                have hcMem : c ∈ gItems.flatMap
                    (fun op => if op.enable.denote aE ≠ 0 then [op.toSliceInitCall aE] else []) := by
                  rw [hl]; simp
                obtain ⟨op, hop, hcm⟩ := List.mem_flatMap.mp hcMem
                by_cases he : op.enable.denote aE = 0
                · simp [he] at hcm
                · simp only [he, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_singleton] at hcm
                  subst hcm
                  have hne : (op.enable.subst σ).denote optRow.assignment ≠ 0 := by
                    rw [ArithExpr.eval_subst]; exact he
                  have hpay := (mergedLookup_member_active_eq hval
                    (List.mem_map.mpr ⟨op, hop, rfl⟩) hne).2
                  rw [(sliceInitPayload_eval_eq (hmeta op hop) hpay).2]
  -- 10. activeRamOps evaluated permutation
  have hRamOpsPerm :
      ((orig.activeRamOps origRow).map (·.eval origRow.assignment)).Perm
        ((opt.activeRamOps optRow).map (·.eval optRow.assignment)) := by
    have hfilt : ∀ (ops : List (RamOp F)) (a : Var → F),
        (ops.filter (fun op => decide (op.enable.denote a = 1))).map (·.eval a) =
        ops.flatMap (fun op => if op.enable.denote a = 1 then [op.eval a] else []) := by
      intro ops a
      induction ops with
      | nil => rfl
      | cons op rest ih =>
          simp only [List.filter_cons, List.flatMap_cons]
          by_cases h1 : op.enable.denote a = 1 <;> simp [h1, ih]
    have hOrigEval : (orig.activeRamOps origRow).map (·.eval origRow.assignment) =
        (orig.activeRamOps origRow).map (·.eval aE) := by
      rw [hRamOpC, hOrigEvAct.1, hOrigRamEq]
      apply List.map_congr_left
      intro op hop
      have hmem : op ∈ orig.ramOps := (List.mem_filter.mp hop).1
      simp only [MutChip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hOrigWf
      have hob := hOrigWf.1.1.1.1.2 op hmem
      simp only [RamOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hob
      have hc : ∀ e : ArithExpr F, e.inBounds orig.numVars = true →
          e.denote origRow.assignment = e.denote aE :=
        fun _ hb => ArithExpr.denote_congr_inBounds (fun _ hv => liftRow_assignment_lt hv) hb
      have hold : op.oldValue.map (ArithExpr.denote origRow.assignment) =
          op.oldValue.map (ArithExpr.denote aE) :=
        mutWireValue_eq rfl (List.map_congr_left fun e he => hc e (hob.1.1.2 e he))
      have hnew : op.newValue.map (ArithExpr.denote origRow.assignment) =
          op.newValue.map (ArithExpr.denote aE) :=
        mutWireValue_eq rfl (List.map_congr_left fun e he => hc e (hob.1.2 e he))
      simp [RamOp.eval, hc _ hob.1.1.1.1.1, hc _ hob.1.1.1.1.2, hc _ hob.1.1.1.2, hold, hnew]
    rw [hOrigEval, hRamOpC, hOrigEvAct.1, hOrigRamEq, hfilt orig.ramOps aE]
    have hOptR : (opt.activeRamOps optRow).map (·.eval optRow.assignment) =
        opt.ramOps.flatMap (fun op => if op.enable.denote optRow.assignment = 1 then [op.eval optRow.assignment] else []) := by
      unfold MutChip.activeRamOps
      rw [hOptEvAct.1, hOptRamEq, hfilt opt.ramOps optRow.assignment]
    rw [hOptR]
    apply checkBusPartition_active_perm hOptSat hRamOk
    · intro op h0
      rw [ArithExpr.eval_subst] at h0
      simp [aE, aOpt, σ, h0]
    · intro optOp gItems hmeta hval
      have hact := mergedLookup_active_eq_one hval
      by_cases hopt1 : optOp.enable.denote optRow.assignment = 1
      · simp only [hopt1, ↓reduceIte] at hact ⊢
        have hlen1 : (gItems.flatMap fun op =>
            if op.enable.denote aE = 1 then [op.eval aE] else []).length = 1 := by
          have hlenMap : ∀ {α' β' : Type} (l : List α') (p : α' → Prop) [DecidablePred p]
              (f : α' → β') (g : α' → List F),
              (l.flatMap fun x => if p x then [f x] else []).length =
                (l.flatMap fun x => if p x then [g x] else []).length := by
            intro _ _ l p _ f g
            induction l with
            | nil => rfl
            | cons x xs ih =>
                simp only [List.flatMap_cons, List.length_append]
                by_cases hpx : p x <;> simp [hpx, ih]
          have h1 := hlenMap gItems (fun op => op.enable.denote aE = 1)
            (fun op => op.eval aE) (fun op => (ramPayload σ op).map (·.denote optRow.assignment))
          have h2 : (gItems.flatMap fun op =>
              if op.enable.denote aE = 1 then [(ramPayload σ op).map (·.denote optRow.assignment)] else []) =
              [(ramPayload ArithExpr.var optOp).map (·.denote optRow.assignment)] := by
            rw [hact, List.flatMap_map]
            apply List.flatMap_congr
            intro op _; simp [aE, aOpt, σ, ArithExpr.eval_subst]
          rw [h1, h2]; rfl
        cases hl : gItems.flatMap (fun op =>
            if op.enable.denote aE = 1 then [op.eval aE] else []) with
        | nil => simp [hl] at hlen1
        | cons ev rest =>
            cases rest with
            | cons _ _ => simp [hl] at hlen1
            | nil =>
                have hevMem : ev ∈ gItems.flatMap
                    (fun op => if op.enable.denote aE = 1 then [op.eval aE] else []) := by
                  rw [hl]; simp
                obtain ⟨op, hop, hem⟩ := List.mem_flatMap.mp hevMem
                by_cases h1 : op.enable.denote aE = 1
                · simp only [h1, ↓reduceIte, List.mem_singleton] at hem
                  subst hem
                  have hne : (op.enable.subst σ).denote optRow.assignment ≠ 0 := by
                    rw [ArithExpr.eval_subst, h1]; exact one_ne_zero
                  have hpay := (mergedLookup_member_active_eq hval
                    (List.mem_map.mpr ⟨op, hop, rfl⟩) hne).2
                  rw [ramPayload_eval_eq (hmeta op hop) hpay]
                · simp [h1] at hem
      · simp only [hopt1, ↓reduceIte] at hact ⊢
        have hnil : gItems.flatMap (fun op =>
            if op.enable.denote aE = 1 then [op.eval aE] else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro op hop
          by_cases h1 : op.enable.denote aE = 1
          · exfalso
            have hmem : (ramPayload σ op).map (·.denote optRow.assignment) ∈
                (gItems.map fun x => (x.enable.subst σ, ramPayload σ x)).flatMap fun m =>
                  if m.1.denote optRow.assignment = 1 then [m.2.map (·.denote optRow.assignment)] else [] := by
              rw [List.mem_flatMap]
              refine ⟨(op.enable.subst σ, ramPayload σ op),
                List.mem_map.mpr ⟨op, hop, rfl⟩, ?_⟩
              simp [ArithExpr.eval_subst]
              exact h1
            rw [← hact] at hmem; simp at hmem
          · simp [h1]
        rw [hnil]
  -- 11. ownTicks equality from activeRamOps length equality
  have hOwnTicksEq : (orig.toActiveMutRow origRow).ownTicks =
      (opt.toActiveMutRow optRow).ownTicks := by
    simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
      Telescoping.ActiveMutRow.ownTicks, MutEvent.activeSteps_filter_isRamTick_length]
    have hlenEq := hRamOpsPerm.length_eq
    simp only [List.length_map, MutChip.activeRamOps] at hlenEq
    omega
  exact ⟨hNameEq, hMutEq, hOrigValid, hRecEq, hClaimEq, hLedgersEq,
    hPremPerm, hFnCallsPerm, hSiCallsPerm, hRamOpsPerm, hOwnTicksEq⟩

/-! ## 7. System-Level Certified Lifting & Goldilocks End-to-End Soundness -/

/-- System-level optimization certificate matching `origSys.chips` 1-to-1 with `optSys.chips`. -/
structure MutOptCert (F : Type) where
  chipCerts : List (MutChipOptCert F)
  deriving Repr

/-- Executable system-level optimization validator: checks metadata preservation, unique chip
names, and `checkMutChipOpt` on every `(origChip, optChip, chipCert)` triple. -/
def checkMutSystemOpt [CommRing F] [DecidableEq F]
    (origSys optSys : MutSystem F) (cert : MutOptCert F) : Bool :=
  decide (origSys.chips.length = optSys.chips.length) &&
  decide (cert.chipCerts.length = optSys.chips.length) &&
  decide (origSys.enums = optSys.enums) &&
  decide (origSys.maps = optSys.maps) &&
  decide (origSys.mapClaims = optSys.mapClaims) &&
  decide (origSys.noMemoize = optSys.noMemoize) &&
  decide (optSys.chips.map (·.name)).Nodup &&
  ((origSys.chips.zip optSys.chips).zip cert.chipCerts).all fun ((origC, optC), cCert) =>
    checkMutChipOpt origC optC cCert

/-- Executable row-lifting map from an optimized system row `(optChip, optRow)` to its
corresponding original system row `(origChip, origRow)`. -/
def liftMutRowEntry [Field F] (origSys optSys : MutSystem F) (cert : MutOptCert F)
    (p : MutChip F × Row F) : MutChip F × Row F :=
  let idx := optSys.chips.findIdx (fun c => decide (c.name = p.1.name))
  let origChip := origSys.chips.getD idx p.1
  let chipCert := cert.chipCerts.getD idx default
  (origChip, liftRow origChip.numVars origChip.name (liftFn chipCert.lift) p.2)

private theorem findChip_of_checkMutSystemOpt [CommRing F] [DecidableEq F]
    {origSys optSys : MutSystem F} {cert : MutOptCert F}
    (hok : checkMutSystemOpt origSys optSys cert = true)
    {optChip : MutChip F} (hmem : optChip ∈ optSys.chips) :
    let idx := optSys.chips.findIdx (fun c => decide (c.name = optChip.name))
    idx < origSys.chips.length ∧
    idx < optSys.chips.length ∧
    idx < cert.chipCerts.length ∧
    optSys.chips[idx]? = some optChip ∧
    ∃ origChip chipCert,
      origSys.chips[idx]? = some origChip ∧
      cert.chipCerts[idx]? = some chipCert ∧
      origChip ∈ origSys.chips ∧
      checkMutChipOpt origChip optChip chipCert = true := by
  unfold checkMutSystemOpt at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hLenO, hLenC⟩, _⟩, _⟩, _⟩, _⟩, hNodup⟩, hAll⟩
  obtain ⟨k, hk, hOptK⟩ := List.mem_iff_getElem.mp hmem
  set p := fun c : MutChip F => decide (c.name = optChip.name)
  have hex : ∃ c ∈ optSys.chips, p c = true := ⟨optChip, hmem, by simp [p]⟩
  have hltIdx : optSys.chips.findIdx p < optSys.chips.length := List.findIdx_lt_length.mpr hex
  have hpIdx : p optSys.chips[optSys.chips.findIdx p] = true := List.findIdx_getElem (w := hltIdx)
  have hnameEq : optSys.chips[optSys.chips.findIdx p].name = optSys.chips[k].name := by
    simp only [p, decide_eq_true_eq] at hpIdx
    rw [hpIdx, hOptK]
  have hidxEqK : optSys.chips.findIdx p = k := by
    have hnodupGet := List.nodup_iff_injective_getElem.mp hNodup
    have h1 : optSys.chips.findIdx p < (optSys.chips.map (·.name)).length := by simpa using hltIdx
    have h2 : k < (optSys.chips.map (·.name)).length := by simpa using hk
    have hfin := @hnodupGet ⟨optSys.chips.findIdx p, h1⟩ ⟨k, h2⟩ (by simpa using hnameEq)
    simpa using congrArg Fin.val hfin
  have hltOrig : optSys.chips.findIdx p < origSys.chips.length := by omega
  have hltCert : optSys.chips.findIdx p < cert.chipCerts.length := by omega
  have hOptAt : optSys.chips[optSys.chips.findIdx p] = optChip := by simp [hidxEqK, hOptK]
  have hZipMem : ((origSys.chips[optSys.chips.findIdx p], optSys.chips[optSys.chips.findIdx p]),
      cert.chipCerts[optSys.chips.findIdx p]) ∈
      (origSys.chips.zip optSys.chips).zip cert.chipCerts := by
    have hlenZip : optSys.chips.findIdx p < ((origSys.chips.zip optSys.chips).zip cert.chipCerts).length := by
      simp [hltOrig, hltIdx, hltCert]
    have hget : ((origSys.chips.zip optSys.chips).zip cert.chipCerts)[optSys.chips.findIdx p] =
        ((origSys.chips[optSys.chips.findIdx p], optSys.chips[optSys.chips.findIdx p]),
          cert.chipCerts[optSys.chips.findIdx p]) := by
      simp
    rw [← hget]
    exact List.getElem_mem hlenZip
  have hChipOk := hAll _ hZipMem
  rw [hOptAt] at hChipOk
  refine ⟨hltOrig, hltIdx, hltCert, by rw [List.getElem?_eq_getElem hltIdx, hOptAt],
    origSys.chips[optSys.chips.findIdx p], cert.chipCerts[optSys.chips.findIdx p],
    List.getElem?_eq_getElem hltOrig, List.getElem?_eq_getElem hltCert,
    List.getElem_mem hltOrig, hChipOk⟩

/-- Lift any `PureDerives` derivation from the optimized system `optSys` to `origSys`. -/
theorem liftPureDerives [Field F] [DecidableEq F]
    {origSys optSys : MutSystem F} {cert : MutOptCert F}
    (hok : checkMutSystemOpt origSys optSys cert = true)
    {rom : MutWireROM F} {msg : MutMessage F}
    (hderiv : PureDerives optSys rom msg) :
    PureDerives origSys rom msg := by
  have hmapEq : origSys.mapClaims = optSys.mapClaims := by
    unfold checkMutSystemOpt at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  induction hderiv with
  | map hmap =>
      exact .map (by unfold MutSystem.MapClaim at hmap ⊢; rw [hmapEq]; exact hmap)
  | @chip optChip optRow hmem hpure hvalid _ ih =>
      obtain ⟨_, _, _, _, origChip, chipCert, _, _, hOrigMem, hChipOk⟩ :=
        findChip_of_checkMutSystemOpt hok hmem
      obtain ⟨_, hMutEq, hOrigValid, hRecEq, _, _, hPremPerm, _, _, _, _⟩ :=
        checkMutChipOpt_sound hChipOk hvalid
      rw [← hRecEq]
      exact .chip hOrigMem (hMutEq.trans hpure) hOrigValid
        (fun m hm => ih m (hPremPerm.mem_iff.mp hm))

/-- **System-Level Optimization Soundness (`checkMutSystemOpt_sound`):**
If `checkMutSystemOpt origSys optSys cert = true`, every `AcceptedMutTrace optSys root` lifts to
an `AcceptedMutTrace origSys root` with identical `rom`, `mutRows.length`, `totalOwnTicks`,
`totalSliceInitRows`, `sliceInitTables`, `allocs`, and `finals`. -/
theorem checkMutSystemOpt_sound [Field F] [DecidableEq F]
    {origSys optSys : MutSystem F} {cert : MutOptCert F}
    (hok : checkMutSystemOpt origSys optSys cert = true)
    {root : MutMessage F} (optTrace : AcceptedMutTrace optSys root) :
    ∃ origTrace : AcceptedMutTrace origSys root,
      origTrace.rom = optTrace.rom ∧
      origTrace.mutRows = optTrace.mutRows.map (liftMutRowEntry origSys optSys cert) ∧
      origTrace.mutRows.length = optTrace.mutRows.length ∧
      origTrace.totalOwnTicks = optTrace.totalOwnTicks ∧
      origTrace.totalSliceInitRows = optTrace.totalSliceInitRows ∧
      origTrace.sliceInitTables = optTrace.sliceInitTables := by
  set origMutRows := optTrace.mutRows.map (liftMutRowEntry origSys optSys cert)
  have hRowProps : ∀ p ∈ optTrace.mutRows,
      let q := liftMutRowEntry origSys optSys cert p
      q.1 ∈ origSys.chips ∧ q.1.isMutable = true ∧ q.1.ValidRow optTrace.rom q.2 ∧
      (q.1.toActiveMutRow q.2).claim = (p.1.toActiveMutRow p.2).claim ∧
      (q.1.premises q.2).Perm (p.1.premises p.2) ∧
      (q.1.activeFnMutCalls q.2).Perm (p.1.activeFnMutCalls p.2) ∧
      (q.1.activeSliceInitCalls q.2).Perm (p.1.activeSliceInitCalls p.2) ∧
      ((q.1.activeRamOps q.2).map (·.eval q.2.assignment)).Perm
        ((p.1.activeRamOps p.2).map (·.eval p.2.assignment)) ∧
      (q.1.toActiveMutRow q.2).ownTicks = (p.1.toActiveMutRow p.2).ownTicks := by
    intro p hp
    obtain ⟨hmem, hmut, hval⟩ := optTrace.mutRowsValid p hp
    obtain ⟨_, _, _, _, origChip, chipCert, hOrigGet, hCertGet, hOrigMem, hChipOk⟩ :=
      findChip_of_checkMutSystemOpt hok hmem
    have hqEq : liftMutRowEntry origSys optSys cert p =
        (origChip, liftRow origChip.numVars origChip.name (liftFn chipCert.lift) p.2) := by
      simp [liftMutRowEntry, List.getD_eq_getElem?_getD, hOrigGet, hCertGet]
    rw [hqEq]
    obtain ⟨_, hMutEq, hOrigVal, _, hClaimEq, _, hPremP, hFnP, hSiP, hRamP, hOwnEq⟩ :=
      checkMutChipOpt_sound hChipOk hval
    exact ⟨hOrigMem, hMutEq.trans hmut, hOrigVal, hClaimEq, hPremP, hFnP, hSiP, hRamP, hOwnEq⟩
  have hMutRowsValid : ∀ q ∈ origMutRows,
      q.1 ∈ origSys.chips ∧ q.1.isMutable = true ∧ q.1.ValidRow optTrace.rom q.2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have h := hRowProps p hp
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hPureValid : ∀ q ∈ origMutRows, ∀ msg ∈ q.1.premises q.2, msg.timing = none →
      PureDerives origSys optTrace.rom msg := by
    intro q hq msg hm hnone
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hprem := (hRowProps p hp).2.2.2.2.1
    exact liftPureDerives hok (optTrace.pureValid p hp msg (hprem.mem_iff.mp hm) hnone)
  have hClaimsEq : (origMutRows.map fun q => (q.1.toActiveMutRow q.2).claim) =
      (optTrace.mutRows.map fun p => (p.1.toActiveMutRow p.2).claim) := by
    simp only [origMutRows, List.map_map, Function.comp_def]
    exact List.map_congr_left fun p hp => (hRowProps p hp).2.2.2.1
  have hFnCallsPerm : (origMutRows.flatMap fun q => q.1.activeFnMutCalls q.2).Perm
      (optTrace.mutRows.flatMap fun p => p.1.activeFnMutCalls p.2) := by
    simp only [origMutRows, List.flatMap_map]
    refine perm_flatMap_of_forall₂ ?_
    exact List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => (hRowProps _ (List.getElem_mem hi)).2.2.2.2.2.1⟩
  have hMutCallBal : fnMutCallBalanced origMutRows optTrace.rootClaim := by
    unfold fnMutCallBalanced
    rw [hClaimsEq]
    exact optTrace.mutCallBal.trans (hFnCallsPerm.cons _).symm
  have hSiCallsPerm : (allSliceInitDemandedCalls origMutRows).Perm
      (allSliceInitDemandedCalls optTrace.mutRows) := by
    unfold allSliceInitDemandedCalls
    simp only [origMutRows, List.flatMap_map]
    refine perm_flatMap_of_forall₂ ?_
    exact List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => (hRowProps _ (List.getElem_mem hi)).2.2.2.2.2.2.1⟩
  have hSiCallBal : sliceInitCallBalanced origMutRows optTrace.sliceInitTables :=
    optTrace.sliceInitCallBal.trans hSiCallsPerm.symm
  have hRamOpsPerm : (activeRamOpsEval origMutRows).Perm (activeRamOpsEval optTrace.mutRows) := by
    unfold activeRamOpsEval
    simp only [origMutRows, List.flatMap_map]
    refine perm_flatMap_of_forall₂ ?_
    exact List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => (hRowProps _ (List.getElem_mem hi)).2.2.2.2.2.2.2.1⟩
  have hAllocBal : rawAllocBalanceWithSlices origMutRows optTrace.sliceInitTables optTrace.allocs := by
    unfold rawAllocBalanceWithSlices rawAllocLedgerWithSlices rawAllocLedger
    rw [(hRamOpsPerm.map _).sum_eq]
    exact optTrace.allocBal
  have hRamBal : rawRamBalanceWithSlices origMutRows optTrace.sliceInitTables optTrace.finals := by
    unfold rawRamBalanceWithSlices rawRamLedgerWithSlices rawRamLedger
    rw [(hRamOpsPerm.map _).sum_eq, (hRamOpsPerm.map _).sum_eq]
    exact optTrace.ramBal
  let origTrace : AcceptedMutTrace origSys root := {
    rom := optTrace.rom
    romValid := optTrace.romValid
    mutRows := origMutRows
    mutRowsValid := hMutRowsValid
    pureValid := hPureValid
    rootClaim := optTrace.rootClaim
    rootClaimEq := optTrace.rootClaimEq
    rootTInZero := optTrace.rootTInZero
    sliceInitTables := optTrace.sliceInitTables
    sliceInitTablesValid := optTrace.sliceInitTablesValid
    sliceInitTablesBound := optTrace.sliceInitTablesBound
    mutCallBal := hMutCallBal
    sliceInitCallBal := hSiCallBal
    allocs := optTrace.allocs
    allocsValid := optTrace.allocsValid
    finals := optTrace.finals
    allocBal := hAllocBal
    ramBal := hRamBal
  }
  have hOwnTicksEq : origTrace.totalOwnTicks = optTrace.totalOwnTicks := by
    unfold AcceptedMutTrace.totalOwnTicks AcceptedMutTrace.activeRows
      AcceptedMutTrace.totalSliceInitRows
    dsimp only [origTrace, activeMutRows]
    congr 1
    congr 1
    simp only [origMutRows, List.map_map, Function.comp_def]
    exact List.map_congr_left fun p hp => (hRowProps p hp).2.2.2.2.2.2.2.2
  exact ⟨origTrace, rfl, rfl, by simp [origTrace, origMutRows], hOwnTicksEq, rfl, rfl⟩

/-- **Arbitrary-Field End-to-End Soundness for Optimized Systems (`optimized_mutable_circuit_sound`):**
Composes `checkMutSystemOpt_sound` with `mutable_circuit_sound`. -/
theorem optimized_mutable_circuit_sound [Field F] [DecidableEq F]
    {program : MutProgram F} {origSys optSys : MutSystem F} {cert : MutOptCert F}
    (compiled : compile program = .ok origSys)
    (hopt : checkMutSystemOpt origSys optSys cert = true)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue F)} {output : MutWireValue F} {tOut : F}
    (optTrace : AcceptedMutTrace optSys ⟨name, wires, output, some (0, tOut)⟩)
    (hSmall : OfflineRam.SmallCast F (optTrace.totalOwnTicks + 2 ^ 50))
    {args : List (MutSourceValue F)} {result : MutValue F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue F) (heap : MutHeap F) (ram : MutRam F)
      (wr : List (F × MutValue F)),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (optTrace.rom.decode program.enums) heap ram wr ∧
      Represents (optTrace.rom.decode program.enums) heap (ramSchema wr) source result := by
  obtain ⟨origTrace, hrom, _, _, hown, _, _⟩ := checkMutSystemOpt_sound hopt optTrace
  rw [← hrom]
  exact mutable_circuit_sound compiled hentry origTrace (hown ▸ hSmall) hargs hres

/-- **Headline Goldilocks End-to-End Soundness (`optimized_mutable_circuit_sound_goldilocks`):**
Composes `checkMutSystemOpt_sound` directly with `Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks`
to derive big-step `EvalFn` directly from an accepted trace of an optimized, column-shared,
lookup-merged `MutSystem` over Goldilocks (`GF`). -/
theorem optimized_mutable_circuit_sound_goldilocks
    {program : MutProgram Aiur.Library.U32.Goldilocks.F}
    {origSys optSys : MutSystem Aiur.Library.U32.Goldilocks.F}
    {cert : MutOptCert Aiur.Library.U32.Goldilocks.F}
    (compiled : compile program = .ok origSys)
    (hopt : checkMutSystemOpt origSys optSys cert = true)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue Aiur.Library.U32.Goldilocks.F)}
    {output : MutWireValue Aiur.Library.U32.Goldilocks.F}
    {tOut : Aiur.Library.U32.Goldilocks.F}
    (optTrace : AcceptedMutTrace optSys ⟨name, wires, output, some (0, tOut)⟩)
    (hlen : optTrace.mutRows.length ≤ 2 ^ 39)
    (hramBound : ∀ c ∈ origSys.chips, c.isMutable = true → 1 + c.ramOps.length ≤ 32)
    (hsliceRows : optTrace.totalSliceInitRows ≤ 2 ^ 39)
    {args : List (MutSourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : MutValue Aiur.Library.U32.Goldilocks.F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F)
      (ram : MutRam Aiur.Library.U32.Goldilocks.F)
      (wr : List (Aiur.Library.U32.Goldilocks.F × MutValue Aiur.Library.U32.Goldilocks.F)),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (optTrace.rom.decode program.enums) heap ram wr ∧
      Represents (optTrace.rom.decode program.enums) heap (ramSchema wr) source result := by
  obtain ⟨origTrace, hrom, _, hlenEq, _, hsliceEq, _⟩ := checkMutSystemOpt_sound hopt optTrace
  rw [← hrom]
  exact mutable_circuit_sound_goldilocks compiled hentry origTrace
    (hlenEq ▸ hlen)
    (fun p hp => hramBound p.1 (origTrace.mutRowsValid p hp).1 (origTrace.mutRowsValid p hp).2.1)
    (hsliceEq ▸ hsliceRows)
    hargs hres

/-- Companion Goldilocks soundness theorem requiring the per-row RAM-op bound only on the
**optimized** chip (`1 + p.1.ramOps.length ≤ 32`), covering aggressive RAM-op merging where
`origChip.ramOps.length` exceeded 31 before disjoint-branch merging. -/
theorem optimized_mutable_circuit_sound_goldilocks_optBound
    {program : MutProgram Aiur.Library.U32.Goldilocks.F}
    {origSys optSys : MutSystem Aiur.Library.U32.Goldilocks.F}
    {cert : MutOptCert Aiur.Library.U32.Goldilocks.F}
    (compiled : compile program = .ok origSys)
    (hopt : checkMutSystemOpt origSys optSys cert = true)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue Aiur.Library.U32.Goldilocks.F)}
    {output : MutWireValue Aiur.Library.U32.Goldilocks.F}
    {tOut : Aiur.Library.U32.Goldilocks.F}
    (optTrace : AcceptedMutTrace optSys ⟨name, wires, output, some (0, tOut)⟩)
    (hlen : optTrace.mutRows.length ≤ 2 ^ 39)
    (hramBound : ∀ p ∈ optTrace.mutRows, 1 + p.1.ramOps.length ≤ 32)
    (hsliceRows : optTrace.totalSliceInitRows ≤ 2 ^ 39)
    {args : List (MutSourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : MutValue Aiur.Library.U32.Goldilocks.F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F)
      (ram : MutRam Aiur.Library.U32.Goldilocks.F)
      (wr : List (Aiur.Library.U32.Goldilocks.F × MutValue Aiur.Library.U32.Goldilocks.F)),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (optTrace.rom.decode program.enums) heap ram wr ∧
      Represents (optTrace.rom.decode program.enums) heap (ramSchema wr) source result := by
  have hlenAct : optTrace.activeRows.length ≤ 2 ^ 39 := by
    simpa [AcceptedMutTrace.activeRows] using hlen
  have hownBound : ∀ r ∈ optTrace.activeRows, r.ownTicks ≤ 32 := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hmem, _, hval⟩ := optTrace.mutRowsValid p hp
    obtain ⟨_, _, _, _, origChip, chipCert, _, _, _, hChipOk⟩ :=
      findChip_of_checkMutSystemOpt hopt hmem
    unfold checkMutChipOpt at hChipOk
    dsimp only at hChipOk
    simp only [Bool.and_eq_true] at hChipOk
    have hOptRamEq := listEqBy_eq ramOpEq_eq hChipOk.2.1.1.1.2
    have hOptGuard := checkAllIdealZero_sound hval.2.2.1 hChipOk.2.2
    have hActEq := (MutEvent.active_eq_filter_leaves p.2.assignment p.1.events hOptGuard).1
    have hle : (p.1.toActiveMutRow p.2).ownTicks ≤ 1 + p.1.ramOps.length := by
      simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
        Telescoping.ActiveMutRow.ownTicks, MutEvent.activeSteps_filter_isRamTick_length,
        hActEq, hOptRamEq]
      exact Nat.add_le_add_left (List.length_filter_le _ _) 1
    exact hle.trans (hramBound p hp)
  have htot44 : (optTrace.activeRows.map (·.ownTicks)).sum ≤ 2 ^ 44 :=
    Telescoping.sum_ownTicks_le_of_bound hlenAct hownBound
  have hSmall : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F
      (optTrace.totalOwnTicks + 2 ^ 50) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      unfold AcceptedMutTrace.totalOwnTicks
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      omega)
  exact optimized_mutable_circuit_sound compiled hopt hentry optTrace hSmall hargs hres

/-! ## 8. Concrete Goldilocks Non-Vacuity Witness (2-Arm `match` Sharing & Lookup Merging) -/

/-- Concrete 2-function mutable program (`Nat` literals, lifted via `.toField GF`) with a 2-arm
`match` issuing mutually exclusive mutable calls in each branch:
- `inc(v) := v + 1`,
- `dispatch(tag, x) := match tag { 0 => inc(x), _ => inc(x + 10) }`. -/
def nonvacuityMatchProgram : MutProgram Nat :=
  { functions := [
      { name := "inc"
        isMutable := true
        params := [("v", .field)]
        result := .field
        body := .binary .add (.var "v") (.literal 1) },
      { name := "dispatch"
        isMutable := true
        params := [("tag", .field), ("x", .field)]
        result := .field
        body := .matchValue (.var "tag") [
          (.literal 0, .call "inc" [.var "x"]),
          (.wildcard, .call "inc" [.binary .add (.var "x") (.literal 10)])
        ] }
    ] }

private def nvOrigInc : MutChip Aiur.Library.U32.Goldilocks.F :=
  { name := "inc"
    isMutable := true
    inputs := [⟨.field, [0]⟩]
    output := ⟨.field, [.var 1]⟩
    tIn := some 2
    tOut := some (.add (.var 2) (.const 1))
    numVars := 3
    constraints := [.mul (.const 1) (.sub (.var 1) (.add (.var 0) (.const 1)))]
    sends := []
    memory := []
    ramOps := []
    tsChecks := []
    rangeChecks := []
    sliceInits := []
    events := [] }

private def nvSend1 : MutSend Aiur.Library.U32.Goldilocks.F :=
  ⟨"inc", [⟨.field, [.var 1]⟩], ⟨.field, [9]⟩, some (.add (.var 3) (.const 1), 10), .var 8⟩

private def nvSend2 : MutSend Aiur.Library.U32.Goldilocks.F :=
  ⟨"inc", [⟨.field, [.add (.var 1) (.const 10)]⟩], ⟨.field, [12]⟩,
    some (.add (.var 3) (.const 1), 13), .var 11⟩

private def nvOrigDispatch : MutChip Aiur.Library.U32.Goldilocks.F :=
  { name := "dispatch"
    isMutable := true
    inputs := [⟨.field, [0]⟩, ⟨.field, [1]⟩]
    output := ⟨.field, [.var 2]⟩
    tIn := some 3
    tOut := some (.var 5)
    numVars := 14
    constraints := [
      .mul (.var 6) (.sub (.var 6) (.const 1)),
      .mul (.sub (.var 0) (.const 0)) (.var 6),
      .sub (.mul (.sub (.var 0) (.const 0)) (.var 7)) (.sub (.const 1) (.var 6)),
      .mul (.var 8) (.sub (.var 8) (.const 1)),
      .sub (.var 8) (.mul (.const 1) (.var 6)),
      .mul (.var 8) (.sub (.var 8) (.const 1)),
      .mul (.var 8) (.sub (.var 4) (.var 9)),
      .mul (.var 8) (.sub (.var 5) (.var 10)),
      .mul (.var 11) (.sub (.var 11) (.const 1)),
      .sub (.var 11) (.mul (.mul (.const 1) (.sub (.const 1) (.var 6))) (.const 1)),
      .mul (.var 11) (.sub (.var 11) (.const 1)),
      .mul (.var 11) (.sub (.var 4) (.var 12)),
      .mul (.var 11) (.sub (.var 5) (.var 13)),
      .mul (.var 8) (.var 11),
      .sub (.add (.add (.const 0) (.var 8)) (.var 11)) (.const 1),
      .mul (.const 1) (.sub (.var 2) (.var 4))
    ]
    sends := [nvSend1, nvSend2]
    memory := []
    ramOps := []
    tsChecks := []
    rangeChecks := []
    sliceInits := []
    events := [.choice [(.var 8, [.call nvSend1]), (.var 11, [.call nvSend2])]] }

private def nvOptSend : MutSend Aiur.Library.U32.Goldilocks.F :=
  ⟨"inc",
    [⟨.field, [.add (.var 1) (.mul (.const 10) (.sub (.const 1) (.var 3)))]⟩],
    ⟨.field, [5]⟩,
    some (.add (.var 2) (.const 1), 6),
    .const 1⟩

private def nvOptDispatch : MutChip Aiur.Library.U32.Goldilocks.F :=
  { name := "dispatch"
    isMutable := true
    inputs := [⟨.field, [0]⟩, ⟨.field, [1]⟩]
    output := ⟨.field, [.var 5]⟩
    tIn := some 2
    tOut := some (.var 6)
    numVars := 7
    constraints := [
      .mul (.var 3) (.sub (.var 3) (.const 1)),
      .mul (.var 0) (.var 3),
      .sub (.mul (.var 0) (.var 4)) (.sub (.const 1) (.var 3))
    ]
    sends := [nvOptSend]
    memory := []
    ramOps := []
    tsChecks := []
    rangeChecks := []
    sliceInits := []
    events := [.call nvOptSend] }

private def nvIncCert : MutChipOptCert Aiur.Library.U32.Goldilocks.F :=
  { lift := [.var 0, .var 1, .var 2]
    inputProofs := [[]]
    outputProofs := [[]]
    tInProof := []
    tOutProof := []
    constraintProofs := [[(.const 1, 0)]] }

private def nvSendGroupCert : MergedLookupCert Aiur.Library.U32.Goldilocks.F :=
  { sumProof := []
    boolProofs := [[(.const 1, 0)], [(.const 1, 0)]]
    mutexProofs := [[(.const (-1), 0)]]
    payloadProofs := [
      [[], [(.const (-10), 0)], [], []],
      [[], [(.const 10, 0)], [], []]
    ] }

private def nvDispatchCert : MutChipOptCert Aiur.Library.U32.Goldilocks.F :=
  { lift := [
      .var 0, .var 1, .var 5, .var 2, .var 5, .var 6,
      .var 3, .var 4, .var 3, .var 5, .var 6,
      .sub (.const 1) (.var 3), .var 5, .var 6
    ]
    inputProofs := [[], []]
    outputProofs := [[]]
    tInProof := []
    tOutProof := []
    constraintProofs := [
      [(.const 1, 0)],
      [(.const 1, 1)],
      [(.const 1, 2)],
      [(.const 1, 0)],
      [],
      [(.const 1, 0)],
      [],
      [],
      [(.const 1, 0)],
      [],
      [(.const 1, 0)],
      [],
      [],
      [(.const (-1), 0)],
      [],
      []
    ]
    sendGroups := [{ origIndices := [0, 1], cert := nvSendGroupCert }]
    origEventGuardProofs := [[(.const (-1), 0)], [(.const (-1), 0)]]
    optEventGuardProofs := [] }

private def nvOrigSys : MutSystem Aiur.Library.U32.Goldilocks.F :=
  ⟨[nvOrigInc, nvOrigDispatch], [], [], [], false⟩

private def nvOptSys : MutSystem Aiur.Library.U32.Goldilocks.F :=
  ⟨[nvOrigInc, nvOptDispatch], [], [], [], false⟩

private def nvSysCert : MutOptCert Aiur.Library.U32.Goldilocks.F :=
  ⟨[nvIncCert, nvDispatchCert]⟩

/-- **Concrete Goldilocks Non-Vacuity Witness (`optimized_mutable_circuit_sound_goldilocks_nonvacuity`):**
Compiles `nonvacuityMatchProgram.toField GF` to `origSys`, compresses the 2-arm mutable `match`
chip `dispatch` via disjoint-branch witness-column sharing + affine elimination
(`optDispatch.numVars = 7 < 14 = origDispatch.numVars`) and mutually exclusive call-send merging
(`optDispatch.sends.length = 1 < 2 = origDispatch.sends.length`), certifies both
`checkMutChipOpt` and `checkMutSystemOpt`, concretely instantiates `checkMutChipOpt_sound`
(yielding `rowLedgers` equality on a valid witness row) and `mergedLookup_ledger_eq` (yielding
exact LogUp ledger equality for the merged 2-arm call send), and invokes
`optimized_mutable_circuit_sound_goldilocks` to derive big-step
`EvalFn (nonvacuityMatchProgram.toField GF) "dispatch" [.field 0, .field 41] ([], []) (.field 42) (heap, ram)`. -/
theorem optimized_mutable_circuit_sound_goldilocks_nonvacuity :
    let GF := Aiur.Library.U32.Goldilocks.F
    ∃ (origSys optSys : MutSystem GF)
      (origChip optChip : MutChip GF)
      (chipCert : MutChipOptCert GF)
      (sysCert : MutOptCert GF)
      (optRow : Row GF)
      (mergedGroup : MergedLookupGroup GF)
      (optTrace : AcceptedMutTrace optSys
        ⟨"dispatch", [⟨.field, [0]⟩, ⟨.field, [41]⟩], ⟨.field, [42]⟩, some (0, 2)⟩)
      (heap : MutHeap GF)
      (ram : MutRam GF),
      compile (nonvacuityMatchProgram.toField GF) = .ok origSys ∧
      checkEntry (nonvacuityMatchProgram.toField GF) "dispatch" = .ok () ∧
      origChip ∈ origSys.chips ∧
      optChip ∈ optSys.chips ∧
      optChip.numVars < origChip.numVars ∧
      optChip.sends.length < origChip.sends.length ∧
      checkMutChipOpt origChip optChip chipCert = true ∧
      checkMutSystemOpt origSys optSys sysCert = true ∧
      optChip.ValidRow {} optRow ∧
      origChip.ValidRow {} (liftRow origChip.numVars origChip.name (liftFn chipCert.lift) optRow) ∧
      (∀ (callableId : String → Nat) (recvMult : GF),
        origChip.rowLedgers callableId recvMult
          (liftRow origChip.numVars origChip.name (liftFn chipCert.lift) optRow).assignment =
        optChip.rowLedgers callableId recvMult optRow.assignment) ∧
      mergedGroup.members.length = 2 ∧
      (Finsupp.single (mergedGroup.optPayload.map (·.denote optRow.assignment))
          (mergedGroup.optEnable.denote optRow.assignment) =
        (mergedGroup.members.map fun m =>
          Finsupp.single (m.2.map (·.denote optRow.assignment))
            (m.1.denote optRow.assignment)).sum) ∧
      EvalFn (nonvacuityMatchProgram.toField GF) "dispatch"
        [.field 0, .field 41] ([], []) (.field 42) (heap, ram) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let prog : MutProgram GF := nonvacuityMatchProgram.toField GF
  have hlayF : MutDeclarations.layout [] .field = .ok .field := by
    simp [MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames, MutTy.layoutWith,
      bind, Except.bind, pure, Except.pure]
  have htc : typecheck prog = .ok () := by
    have hdecls : checkMutDeclarations ([] : MutDeclarations) = .ok () := rfl
    have h1 : ("inc" == "dispatch") = false := rfl
    have h2 : ("tag" == "x") = false := rfl
    have h3 : ("x" == "tag") = false := rfl
    have h4 : ("dispatch" == "inc") = false := rfl
    simp [prog, nonvacuityMatchProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
      MutExpr.map, MutPattern.map, typecheck, hdecls, checkTables, findDuplicate, checkFunction,
      MutTy.checkNames, inferType, inferTypes, checkArms, checkPattern, patternTypes, requireType,
      MutProgram.findSignature?, MutProgram.findFunction?, h1, h2, h3, h4,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have hwfInc : nvOrigInc.wellFormed = true := by
    simp [MutChip.wellFormed, nvOrigInc, Scalar.Circuit.ArithExpr.inBounds]
  have hwfOrigDisp : nvOrigDispatch.wellFormed = true := by
    simp [MutChip.wellFormed, nvOrigDispatch, nvSend1, nvSend2,
      MutEvent.inBounds, MutEvent.armsInBounds, MutSend.inBounds,
      Scalar.Circuit.ArithExpr.inBounds]
  have hwfOptDisp : nvOptDispatch.wellFormed = true := by
    simp [MutChip.wellFormed, nvOptDispatch, nvOptSend,
      MutEvent.inBounds, MutSend.inBounds, Scalar.Circuit.ArithExpr.inBounds]
  have hlowInc : Compiler.lowerFunction prog
      { name := "inc", isMutable := true, params := [("v", .field)], result := .field,
        body := .binary .add (.var "v") (.literal 1) } = .ok nvOrigInc := by
    unfold Compiler.lowerFunction
    simp only [↓reduceIte, StateT.run, bind, Except.bind, StateT.bind, StateT.pure, pure,
      Except.pure, Compiler.freshValues, Compiler.freshValue, Compiler.freshWords,
      Compiler.fresh, Compiler.getLayout, Compiler.validateValues, Compiler.validateValue,
      Compiler.validate, Compiler.lowerExpr, Compiler.asField, Compiler.constrainValue,
      Compiler.constrainWords, Compiler.constrain, Compiler.guarded,
      prog, nonvacuityMatchProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
      hlayF, MutLayout.width, Except.mapError, liftM, monadLift, MonadLift.monadLift,
      StateT.lift, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
      StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.range',
      List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, beq_self_eq_true, eq_self,
      Bool.false_eq_true, Bool.not_true, ne_eq, not_true_eq_false, MutWireValue.map,
      MutWireValue.field, Array.toList_push, nvOrigInc]
  have hlowDisp : Compiler.lowerFunction prog
      { name := "dispatch", isMutable := true, params := [("tag", .field), ("x", .field)],
        result := .field,
        body := .matchValue (.var "tag") [
          (.literal 0, .call "inc" [.var "x"]),
          (.wildcard, .call "inc" [.binary .add (.var "x") (.literal 10)])
        ] } = .ok nvOrigDispatch := by
    have htx : ("tag" == "x") = false := rfl
    have hxt : ("x" == "tag") = false := rfl
    have hdi : ("dispatch" == "inc") = false := rfl
    have hid : ("inc" == "dispatch") = false := rfl
    unfold Compiler.lowerFunction
    simp only [↓reduceIte, StateT.run, bind, Except.bind, StateT.bind, StateT.pure, pure,
      Except.pure, Compiler.freshValues, Compiler.freshValue, Compiler.freshWords,
      Compiler.fresh, Compiler.getLayout, Compiler.validateValues, Compiler.validateValue,
      Compiler.validate, Compiler.lowerExpr, Compiler.lowerArgs, Compiler.lowerArms,
      Compiler.lowerPattern, Compiler.equalIndicator, Compiler.checkPatterns,
      Compiler.excludePairs, Compiler.asField, Compiler.constrainValue,
      Compiler.constrainWords, Compiler.constrain, Compiler.guarded, Compiler.boolean,
      Compiler.emitSend, inferType, inferTypes, checkArms, checkPattern, patternTypes,
      requireType, findDuplicate, MutPattern.irrefutable, MutPattern.condition,
      MutProgram.findSignature?, MutProgram.findFunction?, prog, nonvacuityMatchProgram,
      MutProgram.toField, MutProgram.map, MutFunction.map, MutExpr.map, MutPattern.map,
      hlayF, MutLayout.width, htx, hxt, hdi, hid, Except.mapError, liftM, monadLift,
      MonadLift.monadLift, StateT.lift, get, getThe, MonadStateOf.get, StateT.get, set,
      MonadStateOf.set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.range',
      List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil,
      List.any_cons, List.any_nil, List.forIn_cons, List.forIn_nil,
      beq_self_eq_true, bne_self_eq_false, eq_self, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_and, Bool.and_false,
      decide_false, decide_true, ne_eq, not_true_eq_false, reduceCtorEq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, MutWireValue.map, MutWireValue.field,
      Array.toList_push, nvOrigDispatch, nvSend1, nvSend2]
  have hcompiled : compile prog = .ok nvOrigSys := by
    unfold compile
    rw [htc]
    have henums : prog.enums = [] := rfl
    have hfuns : prog.functions = [
        { name := "inc", isMutable := true, params := [("v", .field)], result := .field,
          body := .binary .add (.var "v") (.literal 1) },
        { name := "dispatch", isMutable := true, params := [("tag", .field), ("x", .field)],
          result := .field,
          body := .matchValue (.var "tag") [
            (.literal 0, .call "inc" [.var "x"]),
            (.wildcard, .call "inc" [.binary .add (.var "x") (.literal 10)])
          ] }] := by
      simp [prog, nonvacuityMatchProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
        MutExpr.map, MutPattern.map]
    rw [henums, hfuns]
    have hneq : ("dispatch" = "inc") = false := by decide
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
      List.forIn_nil, List.mapM_cons, List.mapM_nil, hlowInc, hlowDisp,
      checkMutChips, List.mem_cons, List.not_mem_nil, or_false, hneq,
      ↓reduceIte, hwfInc, hwfOrigDisp, Bool.not_true, Bool.false_eq_true]
    rfl
  have hentry : checkEntry prog "dispatch" = .ok () := by
    rw [checkEntry_ok]
    refine ⟨⟨[("tag", .field), ("x", .field)], .field, true⟩,
      by simp [prog, nonvacuityMatchProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
        MutProgram.findSignature?, MutProgram.findFunction?], ?_⟩
    intro ty hty
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl <;>
      simp [MutTy.pointerFree, prog, nonvacuityMatchProgram, MutProgram.toField,
        MutProgram.map, hlayF, MutLayout.pointerFree]
  have hIncChipCheck : checkMutChipOpt nvOrigInc nvOrigInc nvIncCert = true := by
    unfold checkMutChipOpt
    dsimp only
    rw [hwfInc]
    simp only [nvOrigInc, nvIncCert,
      MutEvent.listRamLeaves, MutEvent.listCallLeaves, MutEvent.listSliceInitLeaves,
      MutEvent.listLeafGuardPolys]
    decide
  have hChipCheck : checkMutChipOpt nvOrigDispatch nvOptDispatch nvDispatchCert = true := by
    unfold checkMutChipOpt
    dsimp only
    rw [hwfOrigDisp, hwfOptDisp]
    simp only [nvOrigDispatch, nvOptDispatch, nvDispatchCert, nvSendGroupCert,
      nvSend1, nvSend2, nvOptSend,
      MutEvent.listRamLeaves, MutEvent.ramLeaves, MutEvent.armsRamLeaves,
      MutEvent.listCallLeaves, MutEvent.callLeaves, MutEvent.armsCallLeaves,
      MutEvent.listSliceInitLeaves, MutEvent.sliceInitLeaves, MutEvent.armsSliceInitLeaves,
      MutEvent.listLeafGuardPolys, MutEvent.leafGuardPolys, MutEvent.armsLeafGuardPolys,
      checkBusPartition, sendMetaMatch, listEqBy, mutSendEq, ramOpEq, sliceInitOpEq,
      wireExprEq, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, List.filter_cons, List.filter_nil, List.append_nil,
      List.nil_append, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.isSome_some, ↓reduceIte, eq_self, decide_true, Bool.true_and, Bool.and_true]
    decide
  have hSysCheck : checkMutSystemOpt nvOrigSys nvOptSys nvSysCert = true := by
    unfold checkMutSystemOpt
    simp only [nvOrigSys, nvOptSys, nvSysCert, List.length_cons, List.length_nil,
      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      hIncChipCheck, hChipCheck]
    decide
  -- Concrete optimized witness rows for dispatch(0, 41) = 42 calling inc(41) = 42
  let optDispRow : Row GF := ⟨"dispatch", [0, 41, 0, 1, 0, 42, 2]⟩
  let incRow : Row GF := ⟨"inc", [41, 42, 1]⟩
  have hOptDispValid : nvOptDispatch.ValidRow {} optDispRow := by
    refine ⟨hwfOptDisp, rfl, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
    intro p hp
    simp only [nvOptDispatch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [optDispRow, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]
  have hIncValid : nvOrigInc.ValidRow {} incRow := by
    refine ⟨hwfInc, rfl, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
    intro p hp
    simp only [nvOrigInc, List.mem_singleton] at hp
    subst hp
    simp [incRow, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]
    norm_num
  -- Concrete instantiation of `checkMutChipOpt_sound` and `mergedLookup_ledger_eq`
  have hChipSound := checkMutChipOpt_sound hChipCheck hOptDispValid
  let mergedGroup : MergedLookupGroup GF :=
    ⟨nvOptSend.enable, sendPayload ArithExpr.var nvOptSend,
      [(nvSend1.enable.subst (liftFn nvDispatchCert.lift),
        sendPayload (liftFn nvDispatchCert.lift) nvSend1),
       (nvSend2.enable.subst (liftFn nvDispatchCert.lift),
        sendPayload (liftFn nvDispatchCert.lift) nvSend2)]⟩
  have hMergedGroupValid : mergedGroup.ValidOn optDispRow.assignment :=
    checkMergedLookupGroup_sound (cert := nvSendGroupCert) hOptDispValid.2.2.1 (by decide)
  have hMergedLedgerEq :
      Finsupp.single (mergedGroup.optPayload.map (·.denote optDispRow.assignment))
          (mergedGroup.optEnable.denote optDispRow.assignment) =
        (mergedGroup.members.map fun m =>
          Finsupp.single (m.2.map (·.denote optDispRow.assignment))
            (m.1.denote optDispRow.assignment)).sum := by
    simpa only [one_mul] using mergedLookup_ledger_eq hMergedGroupValid (sign := 1)
  -- Assemble accepted trace on the optimized system `nvOptSys`
  let rootMsg : MutMessage GF :=
    ⟨"dispatch", [⟨.field, [0]⟩, ⟨.field, [41]⟩], ⟨.field, [42]⟩, some (0, 2)⟩
  let rootClaim : Telescoping.CallClaim (MutCallPayload GF) GF :=
    ⟨("dispatch", [⟨.field, [0]⟩, ⟨.field, [41]⟩], ⟨.field, [42]⟩), 0, 2⟩
  let incClaim : Telescoping.CallClaim (MutCallPayload GF) GF :=
    ⟨("inc", [⟨.field, [41]⟩], ⟨.field, [42]⟩), 1, 2⟩
  have hDispClaim : (nvOptDispatch.toActiveMutRow optDispRow).claim = rootClaim := by
    simp [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, nvOptDispatch, optDispRow,
      rootClaim, MutWireValue.map, Scalar.Circuit.Row.assignment,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
  have hIncClaim : (nvOrigInc.toActiveMutRow incRow).claim = incClaim := by
    simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, nvOrigInc, incRow,
      incClaim, List.map_cons, List.map_nil, MutWireValue.map, Scalar.Circuit.Row.assignment,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    norm_num
  have hDispCalls : nvOptDispatch.activeFnMutCalls optDispRow = [incClaim] := by
    simp [MutChip.activeFnMutCalls, nvOptDispatch, nvOptSend, optDispRow, incClaim,
      MutEvent.activeEventsOf, MutSend.callClaim?, MutMessage.callClaim?,
      MutSend.message, MutMessage.payload, MutWireValue.map, Scalar.Circuit.Row.assignment,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
  have hIncCalls : nvOrigInc.activeFnMutCalls incRow = [] := by
    simp [MutChip.activeFnMutCalls, nvOrigInc]
  let mutRows : List (MutChip GF × Row GF) := [(nvOptDispatch, optDispRow), (nvOrigInc, incRow)]
  have hMutCallField :
      fnMutProvideFieldLedger mutRows - fnMutDemandFieldLedger mutRows rootClaim = 0 := by
    rw [sub_eq_zero]
    simp [fnMutProvideFieldLedger, fnMutDemandFieldLedger, Telescoping.listLedger, mutRows,
      hDispClaim, hIncClaim, hDispCalls, hIncCalls]
  have hActiveRam : activeRamOpsEval mutRows = [] := by
    simp [activeRamOpsEval, mutRows, MutChip.activeRamOps, nvOptDispatch, nvOrigInc,
      MutEvent.activeRamOpsOf]
  let optTrace : AcceptedMutTrace nvOptSys rootMsg :=
    AcceptedMutTrace.ofFieldLedgers {} (by intro _ h; cases h) mutRows
      (by intro p hp
          simp only [mutRows, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨by simp [nvOptSys], rfl, hOptDispValid⟩
          · exact ⟨by simp [nvOptSys], rfl, hIncValid⟩)
      (by intro p hp msg hm hnone
          simp only [mutRows, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp [MutChip.premises, nvOptDispatch, nvOptSend, MutSend.message,
              ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] at hm
            subst hm
            simp at hnone
          · simp [MutChip.premises, nvOrigInc] at hm)
      rootClaim rfl rfl [] List.nodup_nil []
      (OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (le_refl _))
      (by simp [mutRows, hDispCalls, hIncCalls, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [Aiur.Library.U32.Goldilocks.modulus])
      (by simp [hActiveRam, Aiur.Library.U32.Goldilocks.modulus])
      hMutCallField
      (sliceInitTables := [])
      (hSliceCallBound := by
        simp [allSliceInitProvidedCalls, allSliceInitDemandedCalls, mutRows,
          MutChip.activeSliceInitCalls, MutChip.activeSliceInits, nvOptDispatch, nvOrigInc,
          MutEvent.activeSliceInitsOf, Aiur.Library.U32.Goldilocks.modulus])
      (hSliceRamBound := by
        simp [allSliceInitRamEvents, hActiveRam, Aiur.Library.U32.Goldilocks.modulus])
      (hSliceCallField := by
        simp [sliceInitCallFieldLedger, allSliceInitProvidedCalls, allSliceInitDemandedCalls,
          mutRows, MutChip.activeSliceInitCalls, MutChip.activeSliceInits, nvOptDispatch,
          nvOrigInc, MutEvent.activeSliceInitsOf])
      (hAllocField := by simp [rawAllocFieldLedger, hActiveRam])
      (hRamField := by simp [rawRamFieldLedger, hActiveRam])
  have hlen : optTrace.mutRows.length ≤ 2 ^ 39 := by
    simp [optTrace, AcceptedMutTrace.ofFieldLedgers, mutRows]
  have hramBound : ∀ c ∈ nvOrigSys.chips, c.isMutable = true → 1 + c.ramOps.length ≤ 32 := by
    intro c hc _
    simp only [nvOrigSys, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [nvOrigInc, nvOrigDispatch]
  have hsliceRows : optTrace.totalSliceInitRows ≤ 2 ^ 39 := by
    simp [optTrace, AcceptedMutTrace.ofFieldLedgers, AcceptedMutTrace.totalSliceInitRows]
  have hargs : Compiler.DecodesValues prog.enums [⟨.field, [0]⟩, ⟨.field, [41]⟩]
      (entryValues ([.field 0, .field 41] : List (MutSourceValue GF))) := by
    simp only [entryValues, List.map_cons, List.map_nil, MutValue.mapAddress]
    exact .cons (Compiler.decode_field prog.enums 0)
      (.cons (Compiler.decode_field prog.enums 41) .nil)
  have hres : (⟨.field, [42]⟩ : MutWireValue GF).decode prog.enums = some (.field 42) :=
    Compiler.decode_field prog.enums 42
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    optimized_mutable_circuit_sound_goldilocks hcompiled hSysCheck hentry optTrace
      hlen hramBound hsliceRows hargs hres
  cases hrep
  exact ⟨nvOrigSys, nvOptSys, nvOrigDispatch, nvOptDispatch, nvDispatchCert, nvSysCert,
    optDispRow, mergedGroup, optTrace, heap, ram, hcompiled, hentry,
    by simp [nvOrigSys], by simp [nvOptSys],
    by decide, by decide, hChipCheck, hSysCheck, hOptDispValid, hChipSound.2.2.1,
    hChipSound.2.2.2.2.2.1, rfl, hMergedLedgerEq, heval⟩

end Aiur.Mutable.Circuit
