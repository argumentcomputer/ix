import Ix.Cert.ProgramBridge.Link

set_option autoImplicit false

/-! # Moving the key-graph and fixed-table semantics between lowerings and systems

The outer lowering differs from the batch lowering in its fixed-table circuits, which it pads to a
least trace height, and in the ROM circuits, which it does not segment. The semantic link of a key
to a lowering (`Ix.Cert.IxVMBridge.KeyGraphSem`, `FixedTableSem`) only reads the constraints and
the lookups of the lowered circuits, the circuit records and fixed-trace positions of the system,
and the rows of the fixed traces. This file moves the link:

* `keyGraphSem_congr_sys`, `fixedTableSem_congr_sys`: between two systems with the same circuits
  and fixed-trace positions (the system of a key with and without the stage-1 pinning flag);
* `keyGraphSem_of_agree`: to a lowering whose circuits have the same constraints and lookups
  (`loweredAgreeB`, decided at runtime);
* `fixedTableSem_of_padRel`: from fixed traces `T₀` to padded fixed traces `T₁`, whose row `r`
  is row `r` of `T₀` below the height of `T₀` and row `0` above it (`padRelB`), for fixed tables
  whose lookup arguments read only fixed columns and constants (`AirExpr.prepConstB`).
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec.Stark (fixedRows)
open Cryptix.CertiFRI.Stark (System)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey (FixedTableSem fixedRowFp)
open Aiur Aiur.MultiStarkSpec Aiur.MultiStarkBridge

/-! ## Expressions of fixed columns and constants -/

/-- An expression built from constants and fixed columns only. -/
def _root_.Aiur.MultiStarkSpec.AirExpr.prepConstB {F : Type} : AirExpr F → Bool
  | .const _ => true
  | .preprocessed _ => true
  | .add a b => a.prepConstB && b.prepConstB
  | .sub a b => a.prepConstB && b.prepConstB
  | .mul a b => a.prepConstB && b.prepConstB
  | .neg a => a.prepConstB
  | _ => false

/-- An expression of constants and fixed columns evaluates by its fixed columns alone. -/
theorem _root_.Aiur.MultiStarkSpec.AirExpr.eval_of_prepConstB {F : Type} [Ring F]
    {e : AirExpr F} (h : e.prepConstB = true)
    (m n p m' n' : Nat → F) (f l t f' l' t' : F) :
    e.eval m n p f l t = e.eval m' n' p f' l' t' := by
  induction e with
  | const c => rfl
  | preprocessed i => rfl
  | add a b iha ihb =>
    simp only [AirExpr.prepConstB, Bool.and_eq_true] at h
    simp only [AirExpr.eval, iha h.1, ihb h.2]
  | sub a b iha ihb =>
    simp only [AirExpr.prepConstB, Bool.and_eq_true] at h
    simp only [AirExpr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [AirExpr.prepConstB, Bool.and_eq_true] at h
    simp only [AirExpr.eval, iha h.1, ihb h.2]
  | neg a iha =>
    simp only [AirExpr.prepConstB] at h
    simp only [AirExpr.eval, iha h]
  | main _ => simp [AirExpr.prepConstB] at h
  | mainNext _ => simp [AirExpr.prepConstB] at h
  | isFirstRow => simp [AirExpr.prepConstB] at h
  | isLastRow => simp [AirExpr.prepConstB] at h
  | isTransition => simp [AirExpr.prepConstB] at h

/-- On two traces with the same fixed row, an expression of constants and fixed columns has the
same value. -/
theorem evalExpr_of_prepConstB {e : AirExpr Fp} (h : e.prepConstB = true)
    {tr tr' : CircuitTrace Fp} {r r' : Nat} (hp : tr.prepRow r = tr'.prepRow r') :
    tr.evalExpr r e = tr'.evalExpr r' e := by
  unfold CircuitTrace.evalExpr
  rw [hp]
  exact AirExpr.eval_of_prepConstB h _ _ _ _ _ _ _ _ _ _ _

/-- The lookup arguments of every fixed table with rows read only constants and fixed columns. -/
def tablesPrepConstB (tbls : List (CircuitInput Fp)) : Bool :=
  tbls.all fun c => c.preprocessed.height == 0 ||
    c.lookups.all fun l => l.args.all AirExpr.prepConstB

/-! ## Systems with the same circuits -/

theorem keyGraphSem_congr_sys {s s' : System Goldilocks Digest}
    {lowered : List (CompiledCircuit Fp)} (hc : s.circuits = s'.circuits)
    (h : Ix.Cert.IxVMBridge.KeyGraphSem s lowered) :
    Ix.Cert.IxVMBridge.KeyGraphSem s' lowered := by
  unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal at h ⊢
  rw [← hc]
  exact h

theorem fixedTableSem_congr_sys {s s' : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks}
    {source : Aiur.Circuit.System Fp} {callableId : String → Nat} {nFn : ℕ}
    {tbls : List (CircuitInput Fp)} (hc : s.circuits = s'.circuits)
    (hi : s.preprocessedIndices = s'.preprocessedIndices)
    (h : FixedTableSem s T source callableId nFn tbls) :
    FixedTableSem s' T source callableId nFn tbls := by
  unfold FixedTableSem fixedRowFp at h ⊢
  rw [← hc, ← hi]
  exact h

/-! ## Lowerings with the same constraints and lookups -/

/-- Two lowerings have the same number of circuits, and circuit by circuit the same constraints
and lookups. -/
def loweredAgreeB (L₀ L₁ : List (CompiledCircuit Fp)) : Bool :=
  decide ((L₀.map fun c => (c.constraints, c.lookups)) = L₁.map fun c => (c.constraints, c.lookups))

theorem loweredAgreeB_spec {L₀ L₁ : List (CompiledCircuit Fp)} (h : loweredAgreeB L₀ L₁ = true) :
    L₀.length = L₁.length ∧ ∀ (i : ℕ) (h₀ : i < L₀.length) (h₁ : i < L₁.length),
      L₀[i].constraints = L₁[i].constraints ∧ L₀[i].lookups = L₁[i].lookups := by
  unfold loweredAgreeB at h
  have he := of_decide_eq_true h
  have hlen : L₀.length = L₁.length := by simpa using congrArg List.length he
  refine ⟨hlen, fun i h₀ h₁ => ?_⟩
  have := congrArg (·[i]?) he
  simp only [List.getElem?_map, List.getElem?_eq_getElem h₀, List.getElem?_eq_getElem h₁,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  exact this

theorem keyGraphSem_of_agree {s : System Goldilocks Digest} {L₀ L₁ : List (CompiledCircuit Fp)}
    (hagree : loweredAgreeB L₀ L₁ = true) (h : Ix.Cert.IxVMBridge.KeyGraphSem s L₁) :
    Ix.Cert.IxVMBridge.KeyGraphSem s L₀ := by
  obtain ⟨hlen, hci⟩ := loweredAgreeB_spec hagree
  unfold Ix.Cert.IxVMBridge.KeyGraphSem at h ⊢
  obtain ⟨hsize, hsem⟩ := h
  refine ⟨hsize.trans hlen.symm, fun ci h₀ R _ φ v => ?_⟩
  have h₁ : ci < L₁.length := hlen ▸ h₀
  obtain ⟨hc, hl⟩ := hci ci h₀ h₁
  rw [hc, hl]
  exact hsem ci h₁ φ v

/-! ## Padded fixed traces -/

/-- **The padding relation of fixed traces** at the fixed-table circuits `nFn + i`, `i < nT`:
every such circuit with a fixed trace in `s₀` has one in `s₁`, at least as tall, of the same
width, whose row `r` is row `r` of `T₀` below the height `h₀` of `s₀` and row `0` above it. -/
def padRelB (s₀ : System Goldilocks Digest) (T₀ : FixedKeygen.FixedTrace Goldilocks)
    (s₁ : System Goldilocks Digest) (T₁ : FixedKeygen.FixedTrace Goldilocks) (nFn nT : ℕ) : Bool :=
  (List.range nT).all fun i =>
    let ci := nFn + i
    let c₀ := s₀.circuits.getD ci default
    let c₁ := s₁.circuits.getD ci default
    !(s₀.preprocessedIndices.getD ci none).isSome ||
      ((s₁.preprocessedIndices.getD ci none).isSome &&
        decide (c₀.preprocessedHeight ≤ c₁.preprocessedHeight) &&
        c₀.preprocessedWidth == c₁.preprocessedWidth &&
        (List.range c₁.preprocessedHeight).all fun r =>
          (fixedRows T₁ ci).getD r #[] ==
            (fixedRows T₀ ci).getD (if r < c₀.preprocessedHeight then r else 0) #[])

theorem padRelB_spec {s₀ s₁ : System Goldilocks Digest} {T₀ T₁ : FixedKeygen.FixedTrace Goldilocks}
    {nFn nT : ℕ} (h : padRelB s₀ T₀ s₁ T₁ nFn nT = true) {i : ℕ} (hi : i < nT)
    (hs : (s₀.preprocessedIndices.getD (nFn + i) none).isSome = true) :
    (s₁.preprocessedIndices.getD (nFn + i) none).isSome = true ∧
      (s₀.circuits.getD (nFn + i) default).preprocessedHeight ≤
        (s₁.circuits.getD (nFn + i) default).preprocessedHeight ∧
      (s₀.circuits.getD (nFn + i) default).preprocessedWidth =
        (s₁.circuits.getD (nFn + i) default).preprocessedWidth ∧
      ∀ r < (s₁.circuits.getD (nFn + i) default).preprocessedHeight,
        (fixedRows T₁ (nFn + i)).getD r #[] =
          (fixedRows T₀ (nFn + i)).getD
            (if r < (s₀.circuits.getD (nFn + i) default).preprocessedHeight then r else 0) #[] := by
  unfold padRelB at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨h1, h2, h3, h4⟩

/-- **Fixed-table semantics of padded fixed traces.** If the fixed traces `T₀` of `s₀` satisfy
`FixedTableSem` for fixed tables whose lookup arguments read only constants and fixed columns,
and `T₁` of `s₁` pad them (`padRelB`), then `T₁` satisfies `FixedTableSem` for the same tables:
every row of `T₁` is a row of `T₀`. -/
theorem fixedTableSem_of_padRel {s₀ s₁ : System Goldilocks Digest} {T₀ T₁ : FixedKeygen.FixedTrace Goldilocks}
    {source : Aiur.Circuit.System Fp} {callableId : String → Nat} {nFn : ℕ}
    {tbls : List (CircuitInput Fp)}
    (h₀ : FixedTableSem s₀ T₀ source callableId nFn tbls)
    (hargs : tablesPrepConstB tbls = true)
    (hrel : padRelB s₀ T₀ s₁ T₁ nFn tbls.length = true) :
    FixedTableSem s₁ T₁ source callableId nFn tbls := by
  intro i hi hpos
  obtain ⟨hs₀, hh₀, H₀⟩ := h₀ i hi hpos
  obtain ⟨hs₁, hle, hw, hrows⟩ := padRelB_spec hrel hi hs₀
  refine ⟨hs₁, lt_of_lt_of_le hh₀ hle, ?_⟩
  intro tr htr hprep r hr l hl
  have hpc : ∀ a ∈ l.args, a.prepConstB = true := by
    have := List.all_eq_true.mp hargs _ (List.getElem_mem hi)
    simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at this
    rcases this with h0 | hall
    · omega
    · exact hall l hl
  set h₀' := (s₀.circuits.getD (nFn + i) default).preprocessedHeight
  set r₀ := if r < h₀' then r else 0 with hr₀
  have hr₀lt : r₀ < h₀' := by rw [hr₀]; split <;> omega
  let tr₀ : CircuitTrace Fp :=
    { height := h₀', mainRow := fun _ _ => 0, prepRow := fun r' => fixedRowFp s₀ T₀ (nFn + i) r' }
  have hmem := H₀ tr₀ rfl (fun _ _ => rfl) r₀ hr₀lt l hl
  have hrowEq : tr.prepRow r = tr₀.prepRow r₀ := by
    rw [hprep r hr]
    funext j
    have hr₁ : r < (s₁.circuits.getD (nFn + i) default).preprocessedHeight := htr ▸ hr
    simp only [tr₀, fixedRowFp, hrows r hr₁, hw, hr₀]
  have hargsEq : l.args.map (tr.evalExpr r) = l.args.map (tr₀.evalExpr r₀) :=
    List.map_congr_left fun a ha => evalExpr_of_prepConstB (hpc a ha) hrowEq
  rw [hargsEq]
  exact hmem

end Ix.Cert.ProgramBridge
