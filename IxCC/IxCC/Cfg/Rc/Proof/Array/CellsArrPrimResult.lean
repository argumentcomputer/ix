import IxCC.Cfg.Rc.Proof.Array.CellsArrPrimCall
import IxCC.Cfg.Rc.Proof.Array.CellsArrPrimPacked
import IxCC.Cfg.Rc.Proof.Array.CellsArrSat
import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec
import IxCC.Cfg.Rc.Proof.Array.CellsRcUniqResult
import IxCC.Cfg.Rc.Proof.Array.ReuseSteps
import IxCC.Cfg.Rc.Proof.Array.CellsBindContinue
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult
import IxCC.Cfg.Rc.Proof.Array.CellsRowHelpers
import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsCallFit
import IxCC.Cfg.Rc.Proof.Array.CellsCallArgs

/-! # The array-primitive step of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Proves the array-primitive row (`ArrPrimResultSpec`) on the counted-cells route:
* layout and shape facts (`arrOpKind_cellsL`, `staticPush_cellsL`, `CellsShapeState.toPrim`);
* callee raw-ABI and saturating-parameter matching (`cellsArrPrim_abi_expected`,
  `cellsArrPrim_satParams`) over `setUniq`, `pushUniq`, `ofLimbs`, and every static-kind wrapper;
* operand and result range lemmas (`arrPrim_argsFitSat`, `packedValue_fit`, `arrPrim_elemFit`,
  `arrPrim_retFit`, `valRepOk_natValue`);
* generic step wrappers (`cells_arrPrim_step`, `cells_arrPrim_step_trap`) keeping match-on-width
  predicates polymorphic in `R`;
* per-activation composition `cells_arrPrim_at` ending in `cells_bind_continue` and top-level
  row theorem `cells_arrPrim_result`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Rc.Procs (AddressMap Slot)
open IxCC.Own.Plain (Ctx)

/-- The element kind `ArrayNative.consume` reads off the cells layout is the one of the certified
array layout: both read only the certificate. -/
theorem arrOpKind_cellsL (F : Fir.Program) (P : Program) (f x : Nat) (op : Src.ArrOp)
    (args : List Fir.Arg) (nc : Bool) :
    ArrayNative.arrOpKind (cellsL F P) f x op args nc =
      ArrayNative.arrOpKind (cellsArrL F) f x op args nc := by
  have hcert := cellsL_cert F P
  cases op <;> cases args <;>
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, Raw.ArrLayout.argArrKind, hcert]

/-- `staticPush` reads only the certificate, so it agrees on `cellsL F P` and `cellsArrL F`. -/
theorem staticPush_cellsL (F : Fir.Program) (P : Program) (uniqSets : ArrayUniq.ProgramUniqSets)
    (f x : Nat) (args : List Fir.Arg) :
    ArrayNative.staticPush (cellsL F P) uniqSets f x args =
      ArrayNative.staticPush (cellsArrL F) uniqSets f x args := by
  have hcert := cellsL_cert F P
  cases args with
  | nil => unfold ArrayNative.staticPush; rfl
  | cons a _ =>
    cases a with
    | var _ =>
      unfold ArrayNative.staticPush Raw.ArrLayout.arrKind
      rw [hcert]
    | lit _ | erased => unfold ArrayNative.staticPush; rfl

/-- **The cells shape state at an array primitive** gives `ArrPrimShape` at `cellsArrL F`. -/
theorem CellsShapeState.toPrim {F : Fir.Program} {P : Program} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    (h : CellsShapeState F (cellsL F P) H addresses mem f Γ sourceEnv ownedEnv sourceJoins
      ownedJoins (.bind x (.prim (.arr op) args) k)) :
    ArrPrimShape F (cellsArrL F) H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k) := by
  have hcert := cellsL_cert F P
  obtain ⟨fs, href, hco, _⟩ := h.codeOk
  have hc := cellsCodeOk_of_nonCase hco (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  have hflows := h.codeFlows
  have harr := h.arrCode
  have henv := h.envOk
  rw [hcert] at href hc hflows harr henv
  exact ⟨⟨fs, href, hc⟩, hflows, harr, henv, fun y v hy hv => hcert ▸ h.envRepOk y v hy hv⟩

/-! ## Callee ABI on the cells tables -/

/-- Every static array wrapper id sits at or above `P.base.size`. -/
theorem arrStaticOpId_ge (P : Program) {k : ElemKind} {op : Src.ArrOp} {nc : Bool}
    {callee : Lir.FunId} (hcid : ArrayNative.arrStaticOpId (layoutOf P) k op nc = some callee) :
    P.base.size ≤ callee := by
  have hbase : P.base.size ≤ ArrayNative.arrBase (layoutOf P) := by
    simp only [ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]; omega
  cases k with
  | boxed =>
    simp only [ArrayNative.arrStaticOpId, Option.map_eq_some_iff] at hcid
    obtain ⟨idx, -, rfl⟩ := hcid
    simp only [ArrayNative.arrOpWrapperId]; omega
  | packed pw =>
    cases op with
    | empty | size =>
      simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid
      subst hcid
      simp only [ArrayNative.arrOpWrapperId]; omega
    | toLimbs =>
      cases pw <;> simp only [ArrayNative.arrStaticOpId, Option.some.injEq, reduceCtorEq] at hcid
      subst hcid
      simp only [ArrayNative.toLimbsId]; omega
    | ofLimbs =>
      cases pw <;> cases nc <;>
        simp only [ArrayNative.arrStaticOpId, Option.some.injEq, reduceCtorEq] at hcid
      subst hcid
      simp only [ArrayNative.ofLimbsId]; omega
    | replicate | get | set | push | pop | append | extract | copySlice | ofList | toList =>
      simp only [ArrayNative.arrStaticOpId, Option.map_eq_some_iff] at hcid
      obtain ⟨idx, -, rfl⟩ := hcid
      simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega

/-- Any consumed array-primitive callee id sits at or above `P.base.size`. -/
theorem cellsArrPrim_callee_ge (F : Fir.Program) (P : Program)
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true))
       else if op == .push && ArrayNative.staticPush (cellsArrL F) uniqSets f x args then
        ArrayNative.pushUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true)
       else ArrayNative.arrStaticOpId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op true) = some callee) :
    P.base.size ≤ callee := by
  by_cases hu : (op == .set && uniqSets.isUniqSet f x) = true
  · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
    subst hcid
    simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, Layout.init, Layout.incProc,
      layoutOf]; omega
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hp : (op == .push && ArrayNative.staticPush (cellsArrL F) uniqSets f x args) = true
  · simp only [hp, ↓reduceIte] at hcid
    generalize ArrayNative.arrOpKind (cellsArrL F) f x op args true = k at hcid
    cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hcid
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
      subst hcid
      simp only [ArrayNative.pushUniqWrapId, ArrayNative.arrBase, Layout.init, Layout.incProc,
        layoutOf]; omega
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
    exact arrStaticOpId_ge P hcid

/-- The `ofLimbs` wrapper has tagged parameter and return ABI on the cells tables. -/
theorem arrOfLimbs_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (cellsTablesOf F P pairs slow).paramWidths (ArrayNative.ofLimbsId (layoutOf P)) 0 =
      arrExpectedParamWidths (.packed .w64) .ofLimbs ∧
    (cellsTablesOf F P pairs slow).retWidth (ArrayNative.ofLimbsId (layoutOf P)) =
      (arrOpRetWidth (.packed .w64) .ofLimbs).map ArrayNative.x86ToSrcWidth := by
  have hge : P.base.size ≤ ArrayNative.ofLimbsId (layoutOf P) := by
    simp only [ArrayNative.ofLimbsId, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hge,
    cellsTablesOf_retWidth_ge F P pairs slow hge,
    arrRawTablesOf_paramWidths_ge F P pairs hge,
    arrRawTablesOf_retWidth_ge F P pairs hge]
  have h1 : ¬ (ArrayNative.arrBase (layoutOf P) + 67 ≤ ArrayNative.ofLimbsId (layoutOf P) ∧
      ArrayNative.ofLimbsId (layoutOf P) < ArrayNative.arrBase (layoutOf P) + 67 + 40) := by
    simp only [ArrayNative.ofLimbsId, Lir.FunId]; omega
  have h2 : ¬ (ArrayNative.arrBase (layoutOf P) + 122 ≤ ArrayNative.ofLimbsId (layoutOf P) ∧
      ArrayNative.ofLimbsId (layoutOf P) < ArrayNative.arrBase (layoutOf P) + 126) := by
    simp only [ArrayNative.ofLimbsId, Lir.FunId]; omega
  have h3 : ¬ (ArrayUniq.setUniqBase (layoutOf P) + 1 ≤ ArrayNative.ofLimbsId (layoutOf P) ∧
      ArrayNative.ofLimbsId (layoutOf P) < ArrayUniq.setUniqBase (layoutOf P) + 5) := by
    simp only [ArrayNative.ofLimbsId, ArrayNative.arrBase, ArrayUniq.setUniqBase, Lir.FunId]
    omega
  constructor
  · simp only [ArrayNative.runtimeParamWidths, ArrayUniq.uniqRuntimeParamWidths,
      arrExpectedParamWidths]
    split
    · next hc => exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
    · split
      · next hc => exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h2 hc
      · split
        · next hc => exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h3 hc
        · rfl
  · simp only [ArrayNative.runtimeRetWidth, arrOpRetWidth, Option.map_none]
    split
    · next hc => exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
    · rfl

/-- **The parameter and return widths of a consumed array primitive's callee** on `cellsTablesOf`:
matches `arrExpectedParamWidths` and `arrOpRetWidth` across `setUniq`, `pushUniq`, `ofLimbs`,
and every static-kind wrapper. -/
theorem cellsArrPrim_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat}
    {op : Src.ArrOp} {args : List Fir.Arg} {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true))
       else if op == .push && ArrayNative.staticPush (cellsArrL F) uniqSets f x args then
        ArrayNative.pushUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true)
       else ArrayNative.arrStaticOpId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op true) = some callee) :
    (cellsTablesOf F P pairs slow).paramWidths callee 0 =
      arrExpectedParamWidths (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op ∧
    (cellsTablesOf F P pairs slow).retWidth callee =
      (arrOpRetWidth (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op).map
        ArrayNative.x86ToSrcWidth := by
  by_cases hu : (op == .set && uniqSets.isUniqSet f x) = true
  · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
    have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
    subst hopS hcid
    have hge : P.base.size ≤ ArrayUniq.setUniqId (layoutOf P)
        (ArrayNative.arrOpKind (cellsArrL F) f x .set args true) := by
      simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, Layout.init, Layout.incProc,
        layoutOf]; omega
    rw [cellsTablesOf_paramWidths_ge F P pairs slow hge,
      cellsTablesOf_retWidth_ge F P pairs slow hge]
    exact arrSetUniq_abi_expected F P pairs _
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hp : (op == .push && ArrayNative.staticPush (cellsArrL F) uniqSets f x args) = true
  · simp only [hp, ↓reduceIte] at hcid
    have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    subst hopP
    generalize hk : ArrayNative.arrOpKind (cellsArrL F) f x .push args true = k at hcid ⊢
    cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hcid
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
      subst hcid
      have hge : P.base.size ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw := by
        simp only [ArrayNative.pushUniqWrapId, ArrayNative.arrBase, Layout.init, Layout.incProc,
          layoutOf]; omega
      rw [cellsTablesOf_paramWidths_ge F P pairs slow hge,
        cellsTablesOf_retWidth_ge F P pairs slow hge]
      exact arrPushUniq_abi_expected F P pairs pw
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hol : op = .ofLimbs
  · subst hol
    generalize hk : ArrayNative.arrOpKind (cellsArrL F) f x .ofLimbs args true = k at hcid ⊢
    have hkw : k = .packed .w64 ∧ callee = ArrayNative.ofLimbsId (layoutOf P) := by
      revert hcid
      cases k with
      | boxed => simp [ArrayNative.arrStaticOpId, arrOpIndex]
      | packed pw => cases pw <;> simp [ArrayNative.arrStaticOpId, eq_comm]
    obtain ⟨rfl, rfl⟩ := hkw
    exact arrOfLimbs_abi_expected F P pairs slow
  · have hge := arrStaticOpId_ge P hcid
    have hcid0 : ArrayNative.arrStaticOpId (layoutOf P)
        (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op false = some callee := by
      revert hcid
      cases ArrayNative.arrOpKind (cellsArrL F) f x op args true with
      | boxed => exact id
      | packed pw => cases op <;> first | exact id | exact absurd rfl hol
    rw [cellsTablesOf_paramWidths_ge F P pairs slow hge,
      cellsTablesOf_retWidth_ge F P pairs slow hge]
    exact arrOp_abi_expected F P pairs hcid0

/-- **The saturating parameter flags of a consumed array primitive's callee** on `cellsTablesOf`:
matches `arrSatParams` across `setUniq`, `pushUniq`, and every static-kind wrapper. -/
theorem cellsArrPrim_satParams (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat}
    {op : Src.ArrOp} {args : List Fir.Arg} {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true))
       else if op == .push && ArrayNative.staticPush (cellsArrL F) uniqSets f x args then
        ArrayNative.pushUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true)
       else ArrayNative.arrStaticOpId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op true) = some callee) :
    (cellsTablesOf F P pairs slow).satParams callee =
      arrSatParams (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op := by
  by_cases hu : (op == .set && uniqSets.isUniqSet f x) = true
  · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
    have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
    subst hopS hcid
    exact cellsTablesOf_satParams_setUniq F P pairs slow _
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hp : (op == .push && ArrayNative.staticPush (cellsArrL F) uniqSets f x args) = true
  · simp only [hp, ↓reduceIte] at hcid
    have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    subst hopP
    generalize ArrayNative.arrOpKind (cellsArrL F) f x .push args true = k at hcid ⊢
    cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hcid
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
      subst hcid
      exact cellsTablesOf_satParams_pushUniq F P pairs slow pw
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
    exact cellsTablesOf_satParams_arr F P pairs slow hcid

/-! ## The operands' and the result's ranges -/

theorem satVals_length {nc : Bool} (H : Own.Heap nc) :
    ∀ (ws : List (Option Src.Width)) (sats : List Bool) (vs : List Own.RVal),
      (satVals H ws sats vs).length = vs.length
  | _, _, [] => rfl
  | ws, sats, _ :: vs => by
    simp only [satVals, List.length_cons, satVals_length H ws.tail sats.tail vs]

theorem argsFitSat_of_get {nc : Bool} {H : Own.Heap nc} {R : Rt.NatCells.CellTables}
    {f : Fir.FunId} :
    ∀ {ws : List (Option Src.Width)} {sats : List Bool} {as : List Fir.Arg} {vs : List Own.RVal},
      as.length = vs.length →
      (∀ i a v, as[i]? = some a → vs[i]? = some v →
        ArgFitSat H R f (ws.getD i none) (sats.getD i false) a v) →
      ArgsFitSat H R f ws sats as vs
  | ws, sats, [], [], _, _ => .nil ws sats
  | _, _, [], _ :: _, h, _ => by simp at h
  | _, _, _ :: _, [], h, _ => by simp at h
  | ws, sats, a :: as, v :: vs, h, hi => by
    refine .cons ?_ (argsFitSat_of_get (by simpa using h) fun i a' v' ha hv => ?_)
    · have := hi 0 a v rfl rfl
      cases ws <;> cases sats <;> simpa using this
    · have := hi (i + 1) a' v' (by simpa using ha) (by simpa using hv)
      cases ws <;> cases sats <;> simpa using this

/-- Every non-saturating raw `.w64` position of an array operation is its stored-element slot. -/
theorem arrExpectedParamWidths_w64_sat_or_elem (k : ElemKind) (op : Src.ArrOp) (i : Nat)
    (hsw : (arrExpectedParamWidths k op).getD i none = some .w64)
    (hsat : (arrSatParams k op).getD i false = false) :
    arrElemPos op = some i := by
  cases k with
  | boxed => simp [arrExpectedParamWidths] at hsw
  | packed pw =>
    cases op with
    | empty | size | toLimbs | ofLimbs => simp [arrExpectedParamWidths] at hsw
    | pop | ofList | toList =>
      cases i <;> simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | append =>
      rcases i with _ | _ | _ <;> simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | replicate =>
      match i with
      | 0 => simp [arrSatParams] at hsat
      | 1 => rfl
      | _ + 2 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | get =>
      match i with
      | 0 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
      | 1 => simp [arrSatParams] at hsat
      | _ + 2 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | set =>
      match i with
      | 0 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
      | 1 => simp [arrSatParams] at hsat
      | 2 => rfl
      | _ + 3 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | push =>
      match i with
      | 0 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
      | 1 => rfl
      | _ + 2 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | extract =>
      match i with
      | 0 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
      | 1 | 2 => simp [arrSatParams] at hsat
      | _ + 3 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
    | copySlice =>
      match i with
      | 0 | 2 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw
      | 1 | 3 | 4 => simp [arrSatParams] at hsat
      | _ + 5 => simp [arrExpectedParamWidths, arrOpParamWidths] at hsw

/-- **`ArgsFitSat` of an array operation's operands** at `arrExpectedParamWidths` and
`arrSatParams`: saturating `.w64` index/bound positions take any natural in `H` (`hfit`);
non-saturating `.w64` positions are stored elements (`helem`); narrower raw positions fit below
their width's bound (`hfit`); tagged positions satisfy `hkeepF`, `hvar`, `htag`. -/
theorem arrPrim_argsFitSat {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {src : Nat}
    {k : ElemKind} {op : Src.ArrOp} {σf : Nat → Shape.Shape} {args : List Fir.Arg}
    {vs : List Own.RVal} {logical : List Fir.Val} {ρ : Own.Env}
    (hvs : Own.evalArgs ρ args = some vs) (hden : Sem.Forall2 (Own.Proof.Den H) vs logical)
    (hfit : ∀ (i : Nat) sw v, (arrExpectedParamWidths k op).getD i none = some sw →
      vs[i]? = some v →
      ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size))
    (helem : ∀ (i : Nat) v, (arrExpectedParamWidths k op).getD i none = some .w64 →
      arrElemPos op = some i → vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64)
    (hkeepF : ∀ y, R.varWidth src y = some .w64 →
      NatCells.keepsRaw .w64 (σf y) (W.mem src y) = true)
    (hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σf y) w)
    (htag : NatCells.TaggedArgsOk W src (arrExpectedParamWidths k op) args) :
    ArgsFitSat H R src (arrExpectedParamWidths k op) (arrSatParams k op) args vs := by
  have hlv : args.length = vs.length := (Own.evalArgs_length ρ hvs).symm
  refine argsFitSat_of_get hlv fun i a v ha hv => ?_
  obtain ⟨w, hw, hd⟩ := hden.get hv
  unfold ArgFitSat
  cases hpw : (arrExpectedParamWidths k op).getD i none with
  | none =>
    have hne : ((none : Option Src.Width) == some .w64) = false := rfl
    simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    intro y hy hy64 n hn
    subst hy hn
    have hwf : W.mem src y = false := by
      cases h : W.mem src y with
      | false => rfl
      | true => exact absurd ⟨y, rfl, h⟩ (htag i _ ha hpw)
    have hk := hkeepF y hy64
    rw [hwf] at hk
    obtain ⟨m, hm, -, h63⟩ := rawFit hk hd (hvar i y w ha hw) (fun h => by cases h)
    simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
    subst hm
    exact h63 rfl
  | some sw =>
    by_cases h64 : sw = .w64
    · subst h64
      cases hsat : (arrSatParams k op).getD i false with
      | true =>
        simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
        obtain ⟨n, hn, -⟩ := hfit i .w64 v hpw hv
        exact ⟨n, hn⟩
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hpos := arrExpectedParamWidths_w64_sat_or_elem k op i hpw hsat
        obtain ⟨n, hn, hlt⟩ := helem i v hpw hpos hv
        exact ⟨n, hn, by simpa [Src.Width.size, Src.Width.bits] using hlt⟩
    · have hne : ((some sw : Option Src.Width) == some .w64) = false :=
        beq_false_of_ne (fun h => h64 (Option.some.inj h))
      simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨n, -, hn⟩ := hfit i sw v hpw hv
      exact ⟨n, (hn h64).1, (hn h64).2⟩

/-- **A `packedValueOk` operand** is a natural literal below `2^64`: a word source holds a word,
an operand certified below `2^63` a literal. -/
theorem packedValue_fit {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes}
    {W : WordDefs.WordDefs} {f : Nat} {H : Own.Heap true} {ρo : Own.Env} {ρf : Fir.Env}
    {a : Fir.Arg} {v : Own.RVal} {w : Fir.Val}
    (hok : WordDefs.packedValueOk fs W f a = true)
    (henvOk : Fir.Shape.EnvOk cert Fir.Shape.arrEnc fs ρf)
    (hv : Own.evalArg ρo a = some v) (hw : a.eval ρf = some w) (hden : Own.Proof.Den H v w)
    (hwl : ∀ y v, W.mem f y = true → ρo.get? y = some v → NatCells.WordLits.IsWord v) :
    ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64 := by
  simp only [WordDefs.packedValueOk, Bool.or_eq_true] at hok
  rcases hok with hwd | hle
  · cases a with
    | var y =>
      obtain ⟨n, hn, rfl⟩ := hwl y v hwd hv
      exact ⟨n, rfl, hn⟩
    | lit l =>
      cases l with
      | nat n =>
        simp only [Own.evalArg, Option.some.injEq] at hv
        subst hv
        simp only [WordDefs.wordArg, decide_eq_true_eq] at hwd
        exact ⟨n, rfl, hwd⟩
      | str _ => simp [WordDefs.wordArg] at hwd
    | erased => simp [WordDefs.wordArg] at hwd
  · have hvo := Fir.Proof.Shape.argSound henvOk (Fir.Proof.Shape.argShape_ok fs a) hw
    obtain ⟨n, hn, -, hcase⟩ := ValOk_of_den_natLt_cells hden hvo hle
    rcases hcase with h | ⟨hge, -⟩
    · exact ⟨n, h, by omega⟩
    · unfold Own.natCellMin at hge
      omega

/-- **`RetFit` of an array operation's result** `res` (`hden`: of the source value `w` at `x`'s
certified shape `σx`): a raw destination from `keepsRaw` at `σx`, words at a word-defined one; a
tagged destination of a raw `.w64` result from `σx` below `2^63` (`hget`). -/
theorem arrPrim_retFit {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {res : Own.RVal}
    {w : Fir.Val} (hden : Own.Proof.Den H res w) {wx wg : Option Src.Width}
    {σx : Shape.Shape} {wordX : Bool}
    (hx : ∀ sw, wx = some sw → NatCells.keepsRaw sw σx wordX = true)
    (vx : Fir.Shape.ValOk cert Fir.Shape.arrEnc σx w)
    (wordRes : wordX = true → NatCells.WordLits.IsWord res)
    (hget : wx = none → wg = some .w64 → σx.le (.natLt (2 ^ 63)) = true) :
    RetFit wx wg res := by
  cases wx with
  | some sw =>
    obtain ⟨n, rfl, hn, -⟩ := rawFit (hx sw rfl) hden vx wordRes
    exact ⟨n, rfl, hn⟩
  | none =>
    cases wg with
    | none => trivial
    | some sg =>
      cases sg with
      | w64 =>
        obtain ⟨n, hn, -, hcase⟩ := ValOk_of_den_natLt_cells hden vx (hget rfl rfl)
        rcases hcase with h | ⟨hge, -⟩
        · exact ⟨n, h, hn⟩
        · unfold Own.natCellMin at hge
          omega
      | _ => trivial

/-- **The stored element of `replicate`, `set` or `push` at a raw `.w64` position** is a natural
literal below `2^64`: the array is packed at `.w64`, so `packedStoreOk` makes the element a
`packedValueOk` operand (`set`/`push` read the operand array's kind, which `arrPrimConsistent`
equates with the result's). -/
theorem arrPrim_elemFit {F : Fir.Program} {L : Raw.ArrLayout} {W : WordDefs.WordDefs}
    {H : Own.Heap true} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {vs : List Own.RVal} {logical : List Fir.Val} {ρo : Own.Env} {ρf : Fir.Env}
    (henvOk : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f) ρf)
    (harrPrim : Raw.arrPrimConsistent F L.cert (L.cert.fn f) x op args = true)
    (hstore : WordDefs.packedStoreOk F L W f x op args = true)
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some logical)
    (hden : Sem.Forall2 (Own.Proof.Den H) vs logical)
    (hwl : ∀ y v, W.mem f y = true → ρo.get? y = some v → NatCells.WordLits.IsWord v) :
    ∀ (i : Nat) v, (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op).getD i
        none = some .w64 →
      arrElemPos op = some i → vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64 := by
  intro i v hsw hpos hv
  have hfin : ∀ a, args[i]? = some a → WordDefs.packedValueOk (L.cert.fn f) W f a = true →
      ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64 := by
    intro a ha hok
    obtain ⟨w, hw, hd⟩ := hden.get hv
    exact packedValue_fit hok henvOk (ownEvalArgs_get hvs ha hv) (firEvalArgs_get hws ha hw) hd
      hwl
  cases op <;> simp only [arrElemPos, reduceCtorEq, Option.some.injEq] at hpos <;> subst hpos
  · rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, as⟩⟩⟩ <;>
      simp only [Raw.arrPrimConsistent, Bool.false_eq_true] at harrPrim
    have hk : ArrayNative.arrOpKind L f x .replicate [a0, a1] true = L.arrKind f x := rfl
    rw [hk] at hsw
    cases hkx : L.arrKind f x with
    | boxed => simp [hkx, arrExpectedParamWidths] at hsw
    | packed pw =>
      rw [hkx] at hsw
      cases pw <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, ArrayNative.x86ToSrcWidth] at hsw
      refine hfin a1 rfl ?_
      simpa [WordDefs.packedStoreOk, hkx] using hstore
  · rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, as⟩⟩⟩⟩ <;>
      simp only [Raw.arrPrimConsistent, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq]
        at harrPrim
    have hk : ArrayNative.arrOpKind L f x .set [a0, a1, a2] true = L.arrKind f x := rfl
    rw [hk] at hsw
    cases hkx : L.arrKind f x with
    | boxed => simp [hkx, arrExpectedParamWidths] at hsw
    | packed pw =>
      rw [hkx] at hsw
      cases pw <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, ArrayNative.x86ToSrcWidth] at hsw
      have hka : L.argArrKind f a0 = .packed .w64 := by
        have h1 : L.argArrKind f a0 = L.arrKind f x := harrPrim.1
        rw [h1, hkx]
      refine hfin a2 rfl ?_
      simpa [WordDefs.packedStoreOk, hka] using hstore
  · rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, as⟩⟩⟩ <;>
      simp only [Raw.arrPrimConsistent, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq]
        at harrPrim
    have hk : ArrayNative.arrOpKind L f x .push [a0, a1] true = L.arrKind f x := rfl
    rw [hk] at hsw
    cases hkx : L.arrKind f x with
    | boxed => simp [hkx, arrExpectedParamWidths] at hsw
    | packed pw =>
      rw [hkx] at hsw
      cases pw <;>
        simp [arrExpectedParamWidths, arrOpParamWidths, ArrayNative.x86ToSrcWidth] at hsw
      have hka : L.argArrKind f a0 = .packed .w64 := by
        have h1 : L.argArrKind f a0 = L.arrKind f x := harrPrim.1
        rw [h1, hkx]
      refine hfin a1 rfl ?_
      simpa [WordDefs.packedStoreOk, hka] using hstore

/-- The representation of a natural `n` held as a literal or as a live leaf cell is all boxed. -/
theorem allBoxed_natValue {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {v : Own.RVal} {n : Nat}
    (hv : v = .lit (.nat n) ∨ ∃ l refs m, v = .loc l ∧
      H.cell? l = some (.live refs m (Own.natBody n))) :
    RawW.AllBoxed (arrRepModel H addresses mem) v := by
  rcases hv with rfl | ⟨l, refs, m, rfl, hc⟩
  · exact .atom rfl rfl
  · have hne : ((Own.natBody n).ctor == Fir.arrInfo (Own.natBody n).fields.length) = false := by
      simp only [Own.natBody, List.length_singleton]; decide
    refine .ctor (c := Own.natInfo.key) (fs := [.lit (.nat n)]) ?_ ?_ ?_
    · simp only [arrRepModel, hc, hne, Bool.false_eq_true, ↓reduceIte]
    · simp only [arrRepModel, hc, hne, Bool.false_eq_true, ↓reduceIte]; rfl
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact .atom rfl rfl

/-- **The result of `ofLimbs`** at the destination's certified shape `σ`: a natural `n`, held as
a literal or as a live leaf cell, of a shape that holds the source's literal `n`. -/
theorem valRepOk_natValue {cert : Fir.Shape.ShapeCert} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {σ : Shape.Shape} {v : Own.RVal} {n : Nat}
    (h : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ (.lit (.nat n)))
    (hv : v = .lit (.nat n) ∨ ∃ l refs m, v = .loc l ∧
      H.cell? l = some (.live refs m (Own.natBody n))) :
    RawW.ValRepOk cert (arrRepModel H addresses mem) σ v := by
  have hb := allBoxed_natValue (addresses := addresses) (mem := mem) hv
  induction σ with
  | any => exact .any hb
  | nat => exact .nat hb
  | natLt _ => exact .natLt hb
  | word _ => exact .word hb
  | irr | enum _ | data _ | fn _ _ => cases h
  | arr _ _ => cases h with | arr ha _ _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at ha
  | inter _ _ iha ihb => cases h with | inter ha hb' => exact .inter (iha ha) (ihb hb')

/-! ## Generic step wrappers (polymorphic in `R`) -/

/-- An array wrapper's return relation (`ArrResRel`) gives the cell slot at the mapped width. -/
theorem cellSlot_of_arrResRel {addresses : AddressMap} {rw : Option X86.Width}
    {res : Own.RVal} {resW : Lir.Word} (h : ArrResRel addresses rw res resW) :
    CellSlot addresses (rw.map ArrayNative.x86ToSrcWidth) res resW := by
  cases rw with
  | none => exact h
  | some pw =>
    obtain ⟨n, rfl, hlt, rfl⟩ := h
    exact ⟨by cases pw <;> simpa [ArrayNative.x86ToSrcWidth, Src.Width.size, Src.Width.bits,
      X86.Width.bits] using hlt, rfl⟩

/-- **`CellsCursor.step_arrPrim_okSat` at `source`**, generic in `R`: builds `ArgsFitSat`,
`RetFit`, `ArrArgsRel` (at `satVals`) and `CellSlot` inside so the caller never instantiates
match-on-width predicates at concrete table projections. -/
theorem cells_arrPrim_step {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    {cert : Fir.Shape.ShapeCert} {σf : Nat → Shape.Shape}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    {x callee : Nat} {args : List Fir.Arg} {rest' : List Cfg.Instr}
    (cursor : CellsCursor R P lp
      { source with rest := .bind x (.fir (.call callee args)) :: rest' } target)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (real : x < bound)
    {H : Own.Heap true} {vs : List Own.RVal} {logical : List Fir.Val}
    (hvs : Own.evalArgs source.env args = some vs)
    (hden : Sem.Forall2 (Own.Proof.Den H) vs logical)
    {k : ElemKind} {op : Src.ArrOp}
    (hlen : vs.length = (arrOpParamWidths k op).length)
    (hpws : R.paramWidths callee 0 = arrExpectedParamWidths k op)
    (hsats : R.satParams callee = arrSatParams k op)
    (hwg : R.retWidth callee = (arrOpRetWidth k op).map ArrayNative.x86ToSrcWidth)
    (hfit : ∀ (i : Nat) sw v, (arrExpectedParamWidths k op).getD i none = some sw →
      vs[i]? = some v →
      ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size))
    (helem : ∀ (i : Nat) v, (arrExpectedParamWidths k op).getD i none = some .w64 →
      arrElemPos op = some i → vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64)
    (hkeepF : ∀ y, R.varWidth source.fn y = some .w64 →
      NatCells.keepsRaw .w64 (σf y) (W.mem source.fn y) = true)
    (hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σf y) w)
    (htag : NatCells.TaggedArgsOk W source.fn (arrExpectedParamWidths k op) args)
    {mem : X86.Memory} {ext : Nat → Nat} {context base bump limit : Lir.Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    {H' : Own.Heap true} {res : Own.RVal} {wRes : Fir.Val}
    (hdenRes : Own.Proof.Den H' res wRes)
    (hx : ∀ sw, R.varWidth source.fn x = some sw →
      NatCells.keepsRaw sw (σf x) (W.mem source.fn x) = true)
    (vx : Fir.Shape.ValOk cert Fir.Shape.arrEnc (σf x) wRes)
    (wordRes : W.mem source.fn x = true → NatCells.WordLits.IsWord res)
    (immRes : ∀ {addresses' resW}, CellSlot addresses' (R.retWidth callee) res resW →
      R.wrapSizeId = some callee → ImmVal res)
    (hget : R.varWidth source.fn x = none → R.retWidth callee = some .w64 →
      (σf x).le (.natLt (2 ^ 63)) = true)
    (Post : X86.Memory → Lir.Word → List Slot → (Nat → List Lir.Word) → Lir.Word → X86.Memory →
      AddressMap → Prop)
    (call : ∀ {mem₁ : X86.Memory} {bump₁ : Lir.Word} {slots₁ : List Slot}
        {lists₁ : Nat → List Lir.Word} {words : List Lir.Word},
      ArrArgsRel addresses (arrOpParamWidths k op)
        (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs) words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ProcOutcomeOk lp callee entryEnv mem₁ context fun resW mem' =>
          ∃ addresses' : AddressMap,
            Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
            ArrResRel addresses' (arrOpRetWidth k op) res resW ∧
            (∀ y l, source.env.get? y = some (.loc l) → addresses' l = addresses l))
    (callers : List Lir.Frame) :
    (∃ (mem₁ : X86.Memory) (bump₁ : Lir.Word) (slots₁ : List Slot) (lists₁ : Nat → List Lir.Word)
        (resW : Lir.Word) (mem' : X86.Memory) (addresses' : AddressMap) (after : Lir.Frame)
        (c : Nat),
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ ∧
      Post mem₁ bump₁ slots₁ lists₁ resW mem' addresses' ∧
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' context after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := rest', env := source.env.insert x res } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := rest', env := source.env.insert x res } after.env) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  have hfits : ArgsFitSat H R source.fn (R.paramWidths callee 0) (R.satParams callee) args vs := by
    rw [hpws, hsats]
    exact arrPrim_argsFitSat hvs hden hfit helem hkeepF hvar htag
  have hretFit : RetFit (R.varWidth source.fn x) (R.retWidth callee) res :=
    arrPrim_retFit hdenRes hx vx wordRes hget
  exact CellsCursor.step_arrPrim_okSat
    (source := { source with rest := .bind x (.fir (.call callee args)) :: rest' })
    lookup cursor (rel.withRest _) supply hdefs himmT rfl hnoElide real hvs hfits inv hretFit
    wordRes immRes Post
    (fun hslots hstep => by
      rw [hpws, hsats] at hslots
      have hlen' : (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs).length =
          (arrOpParamWidths k op).length := by
        rw [satVals_length]; exact hlen
      have hargsRel := arrArgsRel_of_expected hlen' (cellSlots_slotsRelW hslots)
      obtain ⟨wObj, entryEnv, hfn, hbind, hout⟩ := call hargsRel hstep
      refine ⟨wObj, entryEnv, hfn, hbind, ?_⟩
      rcases hout with ⟨c, resW, mem', hret, addresses', hpost, hresRel, haddr⟩ | hheap
      · refine .inl ⟨c, resW, mem', hret, addresses', hpost, ?_, haddr⟩
        rw [hwg]
        exact cellSlot_of_arrResRel hresRel
      · exact .inr hheap) callers

/-- **`CellsCursor.step_arrPrim_trapSat` at `source`**, generic in `R`: for out-of-bounds trapping
`get`/`set`. -/
theorem cells_arrPrim_step_trap {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {ok : Own.Body → Prop}
    {cert : Fir.Shape.ShapeCert} {σf : Nat → Shape.Shape}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    {x callee : Nat} {args : List Fir.Arg} {rest' : List Cfg.Instr}
    (cursor : CellsCursor R P lp
      { source with rest := .bind x (.fir (.call callee args)) :: rest' } target)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn callee args = false)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (real : x < bound)
    {H : Own.Heap true} {vs : List Own.RVal} {logical : List Fir.Val}
    (hvs : Own.evalArgs source.env args = some vs)
    (hden : Sem.Forall2 (Own.Proof.Den H) vs logical)
    {k : ElemKind} {op : Src.ArrOp}
    (hlen : vs.length = (arrOpParamWidths k op).length)
    (hpws : R.paramWidths callee 0 = arrExpectedParamWidths k op)
    (hsats : R.satParams callee = arrSatParams k op)
    (hfit : ∀ (i : Nat) sw v, (arrExpectedParamWidths k op).getD i none = some sw →
      vs[i]? = some v →
      ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size))
    (helem : ∀ (i : Nat) v, (arrExpectedParamWidths k op).getD i none = some .w64 →
      arrElemPos op = some i → vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64)
    (hkeepF : ∀ y, R.varWidth source.fn y = some .w64 →
      NatCells.keepsRaw .w64 (σf y) (W.mem source.fn y) = true)
    (hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σf y) w)
    (htag : NatCells.TaggedArgsOk W source.fn (arrExpectedParamWidths k op) args)
    {mem : X86.Memory} {ext : Nat → Nat} {context base bump limit : Lir.Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (call : ∀ {mem₁ : X86.Memory} {bump₁ : Lir.Word} {slots₁ : List Slot}
        {lists₁ : Nat → List Lir.Word} {words : List Lir.Word},
      ArrArgsRel addresses (arrOpParamWidths k op)
        (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs) words →
      SlowStep ok H addresses mem H addresses mem₁ ext context base bump₁ limit regionBytes
        slots₁ lists₁ →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ArrTrapOutcome lp callee entryEnv mem₁ context)
    (callers : List Lir.Frame) :
    (∃ c final, Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c final ∧
      Lir.step lp final = .trap) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  have hfits : ArgsFitSat H R source.fn (R.paramWidths callee 0) (R.satParams callee) args vs := by
    rw [hpws, hsats]
    exact arrPrim_argsFitSat hvs hden hfit helem hkeepF hvar htag
  exact CellsCursor.step_arrPrim_trapSat
    (source := { source with rest := .bind x (.fir (.call callee args)) :: rest' })
    lookup cursor (rel.withRest _) supply hdefs himmT rfl hnoElide real hvs hfits inv
    (fun hslots hstep => by
      rw [hpws, hsats] at hslots
      have hlen' : (satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs).length =
          (arrOpParamWidths k op).length := by
        rw [satVals_length]; exact hlen
      exact call (arrArgsRel_of_expected hlen' (cellSlots_slotsRelW hslots)) hstep) callers

/-! ## Cells-level helpers for the owned side, shapes, and word results -/

/-- No consumed array primitive callee is `incWrapper`, `decWrapper`, or `freeLeafId`. -/
private theorem cellsArrPrim_not_elided (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow)
    {f callee : Nat} {args : List Fir.Arg} {k : ElemKind} {op : Src.ArrOp}
    {b1 b2 : Bool}
    (hcid : (if b1 then some (ArrayUniq.setUniqId (layoutOf P) k)
      else if b2 then ArrayNative.pushUniqId (layoutOf P) k
      else ArrayNative.arrStaticOpId (layoutOf P) k op true) = some callee) :
    Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) f callee args = false := by
  have hrange : ((layoutOf P).init < callee ∧ callee < (layoutOf P).init + 120) ∨
      (layoutOf P).init + 120 < callee := by
    split at hcid
    · cases hcid
      have hlt5 := ArrayUniq.elemKindIndex_lt k
      left
      simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase]
      omega
    · split at hcid
      · cases k with
        | boxed => simp [ArrayNative.pushUniqId] at hcid
        | packed pw =>
          simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
          subst hcid
          right
          simp only [ArrayNative.pushUniqWrapId, ArrayNative.arrBase]
          omega
      · cases k with
        | boxed =>
          simp only [ArrayNative.arrStaticOpId] at hcid
          cases hidx : arrOpIndex op with
          | none => simp [hidx] at hcid
          | some idx =>
            simp only [hidx, Option.map_some, Option.some.injEq] at hcid
            subst hcid
            have hlt : idx < 12 := by cases op <;> simp [arrOpIndex] at hidx <;> omega
            left
            simp only [ArrayNative.arrOpWrapperId, ArrayNative.arrBase]
            omega
        | packed pw =>
          have hpk : ArrayNative.packedKindIndex pw < 4 := by cases pw <;> decide
          cases op with
          | empty =>
            simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid
            subst hcid; left; simp only [ArrayNative.arrOpWrapperId, ArrayNative.arrBase]; omega
          | size =>
            simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid
            subst hcid; left; simp only [ArrayNative.arrOpWrapperId, ArrayNative.arrBase]; omega
          | toLimbs =>
            cases pw <;> simp [ArrayNative.arrStaticOpId] at hcid
            subst hcid; right; simp only [ArrayNative.toLimbsId, ArrayNative.arrBase]; omega
          | ofLimbs =>
            cases pw <;> simp [ArrayNative.arrStaticOpId] at hcid
            subst hcid; right; simp only [ArrayNative.ofLimbsId, ArrayNative.arrBase]; omega
          | replicate | get | set | push | pop | append | extract | copySlice | ofList | toList =>
            simp [ArrayNative.arrStaticOpId, packedOpIndex] at hcid
            subst hcid
            left
            simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
              ArrayNative.arrBase]
            omega
  refine isElidedRcCall_cellsTablesOf_of_ne ?_ ?_ ?_
  · intro h
    have h' : callee = (layoutOf P).sourceCount := h
    have hinit : (layoutOf P).init =
        (layoutOf P).sourceCount + 2 + (layoutOf P).ctors.length + 2 +
          (layoutOf P).ctors.length := rfl
    omega
  · intro h
    have h' : callee = (layoutOf P).sourceCount + 1 := h
    have hinit : (layoutOf P).init =
        (layoutOf P).sourceCount + 2 + (layoutOf P).ctors.length + 2 +
          (layoutOf P).ctors.length := rfl
    omega
  · intro h
    have h' : callee = (layoutOf P).init + 3 + 117 := h
    omega

/-- A binding position `At` puts the binding's unconsumed instruction in a block of `P.base`. -/
theorem at_bind_base_mem {F : Fir.Program} {P : Program} {source : Cfg.Frame}
    {env : Own.Env} {joins : List Own.Plain.JEntry} {x : Nat} {rhs : Fir.Rhs}
    {cont : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBind : At F P source env joins (.bind x rhs cont) rslots) :
    ∃ fd b, P.base.fun? source.fn = some fd ∧ b ∈ fd.blocks ∧
      Cfg.Instr.bind x (Own.immRhs rhs) ∈ b.body := by
  obtain ⟨fd, _, _, _, _, _, _, _, lookup, -, layout, -⟩ := atBind
  obtain ⟨term, blockLookup⟩ := Cfg.Proof.impl_head layout
  refine ⟨fd, _, lookup, List.mem_of_getElem? blockLookup, ?_⟩
  simp [skeleton, Cfg.Proof.spine]

private theorem arrPrim_takeConsumed_avail_sub :
    ∀ {Γ Γ' : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      Own.Plain.takeConsumed Γ us as = .ok Γ' → ∀ z, Γ'.avail z = true → Γ.avail z = true
  | _, _, [], _, h, z, hz => by simp [Own.Plain.takeConsumed] at h; subst h; exact hz
  | _, _, _ :: _, [], h, z, hz => by simp [Own.Plain.takeConsumed] at h; subst h; exact hz
  | _, _, .consume :: us, .var y :: as, h, z, hz => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok h
    exact (Own.Plain.Ctx.take_weaker ht).avail (arrPrim_takeConsumed_avail_sub hrest z hz)
  | _, _, .consume :: us, .lit _ :: as, h, z, hz
  | _, _, .consume :: us, .erased :: as, h, z, hz
  | _, _, .read :: us, _ :: as, h, z, hz
  | _, _, .imm :: us, _ :: as, h, z, hz => by
    simp only [Own.Plain.takeConsumed] at h
    exact arrPrim_takeConsumed_avail_sub h z hz

private theorem arrPrim_markImm_avail_sub {Γ : Ctx} :
    ∀ {Γ₁ : Ctx} (_ : ∀ z, Γ₁.avail z = true → Γ.avail z = true)
      {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      (∀ y, Fir.Arg.var y ∈ as → Γ.avail y = true) →
      ∀ z, (Own.Plain.markImm Γ₁ us as).avail z = true → Γ.avail z = true
  | _, htake, [], _, _, z, hz => htake z hz
  | _, htake, _ :: _, [], _, z, hz => by
    simp only [Own.Plain.markImm] at hz; exact htake z hz
  | _, htake, .imm :: us, .var y :: as, hav, z, hz =>
    arrPrim_markImm_avail_sub (Γ₁ := _) (fun u hu => by
      by_cases huy : u = y
      · subst huy; exact hav u List.mem_cons_self
      · exact htake u (cctx_setImmUniq_avail_ne huy hu))
      (fun u hu => hav u (List.mem_cons_of_mem _ hu)) z hz
  | _, htake, .imm :: us, .lit _ :: as, hav, z, hz
  | _, htake, .imm :: us, .erased :: as, hav, z, hz
  | _, htake, .consume :: us, _ :: as, hav, z, hz
  | _, htake, .read :: us, _ :: as, hav, z, hz => by
    simp only [Own.Plain.markImm] at hz
    exact arrPrim_markImm_avail_sub htake (fun u hu => hav u (List.mem_cons_of_mem _ hu)) z hz

private theorem arrPrim_takeConsumed_epochs :
    ∀ {Γ Γ' : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      Own.Plain.takeConsumed Γ us as = .ok Γ' →
      (∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch) →
      ∀ y e, Γ'.brw.get? y = some e → e ≤ Γ'.epoch
  | _, _, [], _, h, he => by simp [Own.Plain.takeConsumed] at h; subst h; exact he
  | _, _, _ :: _, [], h, he => by simp [Own.Plain.takeConsumed] at h; subst h; exact he
  | _, _, .consume :: us, .var y :: as, h, he => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok h
    have hw := Own.Plain.Ctx.take_weaker ht
    exact arrPrim_takeConsumed_epochs hrest (by rw [hw.brw, hw.epoch]; exact he)
  | _, _, .consume :: us, .lit _ :: as, h, he
  | _, _, .consume :: us, .erased :: as, h, he
  | _, _, .read :: us, _ :: as, h, he
  | _, _, .imm :: us, _ :: as, h, he => by
    simp only [Own.Plain.takeConsumed] at h
    exact arrPrim_takeConsumed_epochs h he

private theorem arrPrim_markImm_epochs :
    ∀ {Γ : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      (∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch) →
      ∀ y e, (Own.Plain.markImm Γ us as).brw.get? y = some e →
        e ≤ (Own.Plain.markImm Γ us as).epoch
  | _, [], _, he => he
  | _, _ :: _, [], he => by simpa [Own.Plain.markImm] using he
  | Γ, .imm :: us, .var x :: as, he =>
    arrPrim_markImm_epochs (Γ := Γ.setImmUniq x) fun y e hy => by
      simp only [Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm, Src.NatMap.get?_erase] at hy ⊢
      split at hy
      · cases hy
      · exact he y e hy
  | _, .imm :: us, .lit _ :: as, he
  | _, .imm :: us, .erased :: as, he
  | _, .consume :: us, _ :: as, he
  | _, .read :: us, _ :: as, he => by
    simp only [Own.Plain.markImm]
    exact arrPrim_markImm_epochs he

/-- Availability of registers other than `x` is monotone across `Own.Plain.primStep`. -/
theorem arrPrim_avail_sub {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {args : List Fir.Arg}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := by
  intro z hne hz
  unfold Own.Plain.primStep at h
  obtain ⟨_, hneed, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨Γ₁, htake, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, _, h3⟩ := Own.Plain.except_bind_ok h2
  have hav := Own.Plain.Ctx.needArgs_avail hneed
  let Γ₂ := Own.Plain.markImm Γ₁ sig.args args
  let Γ₃ := if sig.release then Γ₂.release else Γ₂
  have hz3 : Γ₃.avail z = true := by
    cases hs : sig.result with
    | imm =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      exact cctx_setImmUniq_avail_ne hne hz
    | fresh b =>
      cases b with
      | true =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
        exact cctx_addUniqOwn_avail_ne hne hz
      | false =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
        exact cctx_addOwn_avail_ne hne hz
    | borrowed _ =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.isImm,
        Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
        Src.NatMap.contains, Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
      exact hz
  have hz2 : Γ₂.avail z = true := by
    dsimp only [Γ₃] at hz3
    split at hz3
    · exact arr_ctx_release_avail_sub
        (arrPrim_markImm_epochs (arrPrim_takeConsumed_epochs htake hepoch)) hz3
    · exact hz3
  exact arrPrim_markImm_avail_sub (arrPrim_takeConsumed_avail_sub htake) hav z hz2

/-- The destination `x` is available after `Own.Plain.primStep`. -/
theorem arrPrim_avail_self {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {args : List Fir.Arg} (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    Γ'.avail x = true := by
  unfold Own.Plain.primStep at h
  obtain ⟨_, _, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨_, _, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, _, h3⟩ := Own.Plain.except_bind_ok h2
  cases hs : sig.result with
  | imm =>
    simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
      Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert]
  | fresh b =>
    cases b with
    | true =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
        Own.Plain.Ctx.tokens, Src.NatMap.getD, Src.NatMap.get?_insert]
    | false =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.tokens, Src.NatMap.getD,
        Src.NatMap.get?_insert]
  | borrowed _ =>
    simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.borrowed,
      Src.NatMap.get?_insert]

/-- Transport `ArrInputsKindOk` across a memory step that preserves live array kinds on `H`. -/
theorem arrInputsKindOk_preserve {H : Own.Heap true} {addresses : AddressMap}
    {mem mem₁ : X86.Memory} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {k : ElemKind}
    {op : Src.ArrOp} {vs : List Own.RVal} {ws : List Fir.Val}
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (hkinds : ArrKindsPreserved H H addresses addresses mem mem₁)
    (hkIn : ArrInputsKindOk H lc addresses mem k op vs) :
    ArrInputsKindOk H lc addresses mem₁ k op vs := by
  have hlive : ∀ v ∈ vs, ∀ l, v = .loc l → LiveArrKind addresses mem l k →
      LiveArrKind addresses mem₁ l k := by
    intro v hv l hl hkl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨w, -, hden⟩ := hds.get hi
    subst hl
    obtain ⟨rc, m, b, hc, -⟩ := Own.Proof.den_locN hden
    exact hkinds l rc m b k (Own.Proof.cell?_some hc) hc hkl
  cases op <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [ArrInputsKindOk] at hkIn ⊢
  all_goals first
    | exact hkIn
    | exact fun l hl => hlive _ (by simp) l hl (hkIn l hl)
    | exact ⟨fun l hl => hlive _ (by simp) l hl (hkIn.1 l hl),
        fun l hl => hlive _ (by simp) l hl (hkIn.2 l hl)⟩

/-- For `ofLimbs` at kind `.packed .w64`, any location operand has `LiveArrKind (.packed .w64)`. -/
theorem ofLimbs_inputsKindOk {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {ctx base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f x : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {args : List Fir.Arg}
    {k : Own.Plain.Code} {vs : List Own.RVal}
    (hready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr .ofLimbs) args) k))
    (havail : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hvs : Own.evalArgs ownedEnv args = some vs)
    (harity : args.length = 1)
    (hk64 : ArrayNative.arrOpKind L f x .ofLimbs args true = .packed .w64) :
    ∀ l, Own.RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64) := by
  intro l hmem
  have hlen := Own.evalArgs_length ownedEnv hvs
  rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp at harity
  rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
  simp only [List.mem_singleton] at hmem
  subst hmem
  have ha0 : Own.evalArg ownedEnv a0 = some (.loc l) := ownEvalArgs_get hvs (i := 0) rfl rfl
  have hrep := arrPrimShape_arg_valRepOk hshape ha0 (fun y hy => havail y (by rw [hy]; simp))
  have hka : L.argArrKind f a0 = .packed .w64 := hk64
  cases hs : Fir.Shape.argShape (L.cert.fn f) a0 with
  | arr e len =>
    rw [hs] at hrep
    have hsk : Raw.ArrLayout.shapeArrKind (.arr e len) = .packed .w64 := by
      simpa [Raw.ArrLayout.argArrKind, hs] using hka
    rw [← hsk]
    exact ValRepOk_liveArrKind hready hHok hrep l rfl
  | _ => simp [Raw.ArrLayout.argArrKind, Raw.ArrLayout.shapeArrKind, hs] at hka

/-- The `hofList` premise of `arr_prim_inputsKindOkN` on an admitted cells compile: for `ofList`,
`adm.packedOfList` certifies the element shape below `2^63`; for every other operation, either
arity differs from 1 or a non-stuck evaluation contradicts a `.data d` operand. -/
theorem arrPrim_hofList {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {ctx base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    {f x : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {op : Src.ArrOp}
    {args : List Fir.Arg} {k : Own.Plain.Code} {vs : List Own.RVal} {ws : List Fir.Val}
    {origFd : Cfg.Fun} {origB : Cfg.Block}
    (horigF : P.base.fun? f = some origFd) (horigB : origB ∈ origFd.blocks)
    (horigI : Cfg.Instr.bind x (.fir (.prim (.arr op) args)) ∈ origB.body)
    (hshape : ArrPrimShape F (cellsArrL F) H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k))
    (havail : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hvs : Own.evalArgs ownedEnv args = some vs) (hws : Fir.evalArgs sourceEnv args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (harity : args.length = op.arity)
    (hne : op.eval (Own.pmodel H (Fir.listCtors F.ctors F.known)) (vs.map .val) ≠ .stuck) :
    true = true → ∀ a0, args = [a0] → ∀ d e,
      Fir.Shape.argShape ((cellsArrL F).cert.fn f) a0 = .data d →
      Fir.Shape.listDataElem? F (cellsArrL F).cert d = some e →
      (cellsArrL F).arrKind f x = .packed .w64 → e.le (.natLt (2 ^ 63)) = true := by
  intro _ a0 hargsEq d e hs he hkA
  subst hargsEq
  have hlen := Own.evalArgs_length ownedEnv hvs
  rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
  cases hds with
  | @cons _ w0 _ ws' hd0 _ =>
  have ha0 : Own.evalArg ownedEnv a0 = some v0 := ownEvalArgs_get hvs (i := 0) rfl rfl
  have hw0 : a0.eval sourceEnv = some w0 := firEvalArgs_get hws (i := 0) rfl rfl
  have hvo : Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc (.data d) w0 := by
    have h := Fir.Proof.Shape.argSound hshape.envOk (Fir.Proof.Shape.argShape_ok _ a0) hw0
    rwa [hs] at h
  have hrep : RawW.ValRepOk (cellsArrL F).cert (arrRepModel H addresses mem) (.data d) v0 := by
    have h := arrPrimShape_arg_valRepOk hshape ha0 (fun y hy => havail y (by rw [hy]; simp))
    rwa [hs] at h
  have hnotNat : ∀ n, v0.natIn H = some n → False := by
    intro n hn
    cases hrep with
    | data _ _ _ hctor _ =>
      cases v0 with
      | lit _ | erased => simp [arrRepModel] at hctor
      | ctor0 _ => simp [Own.RVal.natIn] at hn
      | loc ℓ =>
        cases hc : H.cell? ℓ with
        | none => simp [Own.RVal.natIn, hc] at hn
        | some c =>
          cases c with
          | dead => simp [Own.RVal.natIn, hc] at hn
          | live rc m b =>
            simp only [Own.RVal.natIn, hc] at hn
            have hdenN : Own.Proof.Den H (.loc ℓ) (.lit (.nat n)) := Own.Proof.den_natCellN hc hn
            have hEq := Option.some.inj (hd0.symm.trans hdenN)
            rw [hEq] at hvo
            cases hvo
  have hnotArr : ∀ xs, v0.asArr H = some xs → False := by
    intro xs hxs
    cases hrep with
    | data _ _ hNoArr _ _ =>
      cases v0 with
      | lit _ | erased => simp [Own.RVal.asArr] at hxs
      | ctor0 c =>
        simp only [Own.RVal.asArr] at hxs
        split at hxs
        · next hkey =>
          have hcEq := hc0 (.ctor0 c) (by simp) c rfl hkey
          subst hcEq
          simp [arrRepModel] at hNoArr
        · cases hxs
      | loc ℓ =>
        rw [Own.RVal.asArr_loc] at hxs
        cases hc : H.cell? ℓ with
        | none => simp [hc] at hxs
        | some c =>
          cases c with
          | dead => simp [hc] at hxs
          | live rc m b =>
            simp only [hc] at hxs
            split at hxs
            · next hkey =>
              have hctor := arrBody_of_ready ready hc hkey.1 hkey.2
              simp [arrRepModel, hc, hctor] at hNoArr
            · cases hxs
  cases op with
  | ofList =>
    have hcert := cellsL_cert F P
    rw [← hcert] at hs he
    have hkL : (cellsL F P).arrKind f x = .packed .w64 := by
      simpa [Raw.ArrLayout.arrKind, hcert] using hkA
    exact adm.packedOfList f origFd horigF origB horigB x a0 horigI d e hs he hkL
  | replicate | get | set | push | append | extract | copySlice =>
    simp [Src.ArrOp.arity] at harity
  | empty | toLimbs =>
    exfalso
    simp only [List.map, Src.ArrOp.eval] at hne
    cases hnat : Own.PVal.asNat H (.val v0) with
    | none => simp [Own.pmodel, hnat] at hne
    | some n => exact hnotNat n (by rwa [← Own.PVal.asNat_val])
  | size | pop | toList | ofLimbs =>
    exfalso
    simp only [List.map, Src.ArrOp.eval] at hne
    cases harr : Own.PVal.asArr H (.val v0) with
    | none => simp [Own.pmodel, harr] at hne
    | some ps =>
      simp only [Own.PVal.asArr, Option.map_eq_some_iff] at harr
      obtain ⟨xs, hxs, -⟩ := harr
      exact hnotArr xs hxs

/-- A packed-`get` wrapper id has `Some` return width under `runtimeRetWidth`. -/
theorem runtimeRetWidth_of_isPackedGet (l : Layout) {g : Lir.FunId}
    (h : WordDefs.isPackedGet l g = true) :
    ∃ pw : X86.Width, ArrayNative.runtimeRetWidth l g = some (ArrayNative.x86ToSrcWidth pw) := by
  simp only [WordDefs.isPackedGet, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h
  have hcheck : ∀ pw : X86.Width, ArrayNative.arrStaticOpId l (.packed pw) .get = some g →
      ArrayNative.runtimeRetWidth l g = some (ArrayNative.x86ToSrcWidth pw) := by
    intro pw hg
    simp only [ArrayNative.arrStaticOpId, packedOpIndex, Option.map_some, Option.some.injEq] at hg
    subst hg
    have hlo : ArrayNative.arrBase l + 67 ≤ ArrayNative.arrPackedWrapperId l pw 1 := by
      simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega
    have hhi : ArrayNative.arrPackedWrapperId l pw 1 < ArrayNative.arrBase l + 67 + 40 := by
      simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]
      cases pw <;> simp [ArrayNative.packedKindIndex] <;> omega
    have hrel : ArrayNative.arrPackedWrapperId l pw 1 - (ArrayNative.arrBase l + 67) =
        10 * ArrayNative.packedKindIndex pw + 1 := by
      simp only [ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase]; omega
    simp only [ArrayNative.runtimeRetWidth]
    split
    · rw [hrel]
      cases pw <;> rfl
    · next hc =>
      exfalso; apply hc; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  rcases h with h | h | h | h
  · exact ⟨.w8, hcheck .w8 h⟩
  · exact ⟨.w16, hcheck .w16 h⟩
  · exact ⟨.w32, hcheck .w32 h⟩
  · exact ⟨.w64, hcheck .w64 h⟩

/-- **Word result of an array primitive**: if `x` is word-defined in `cellsW`, the consumed call
must be a packed `get`, so `evalArr` returns a literal below `2^64`. -/
theorem arrPrim_wordRes {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow)
    {f x callee : Nat} {fd : Cfg.Fun} {b : Cfg.Block} {op : Src.ArrOp} {args : List Fir.Arg}
    (hf : f < P.base.size) (lookup : (consumed P pairs).fun? f = some fd)
    (hb : b ∈ fd.blocks) (hi : Cfg.Instr.bind x (.fir (.call callee args)) ∈ b.body)
    (hge : P.base.size ≤ callee)
    (hret : (cellsTablesOf F P pairs slow).retWidth callee =
      (arrOpRetWidth (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op).map
        ArrayNative.x86ToSrcWidth)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {ctx base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {vs : List Own.RVal} {res : Own.RVal}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hp : PackedLitsAt H addresses mem)
    (hkIn : ArrInputsKindOk H lc addresses mem
      (ArrayNative.arrOpKind (cellsArrL F) f x op args true) op vs)
    (he : Own.Plain.evalArr H op vs lc = .ok (res, H')) :
    (cellsW F P).mem f x = true → NatCells.WordLits.IsWord res := by
  intro hx
  have hF := facts.funOk f fd hf lookup
  rcases NatCells.WordLits.wordRhs_call (hF.bind b hb x _ hi hx) with hr | hpg
  · have hs := (NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1).rets _ hr
    rw [cellsConsumed_fun_none adm.consuming hge] at hs
    cases hs
  · obtain ⟨pw, hrt⟩ := runtimeRetWidth_of_isPackedGet (layoutOf P) hpg
    rw [cellsTablesOf_retWidth_ge F P pairs slow hge, arrRawTablesOf_retWidth_ge F P pairs hge,
      hrt] at hret
    generalize hk : ArrayNative.arrOpKind (cellsArrL F) f x op args true = k at hret hkIn
    cases k with
    | boxed => simp [arrOpRetWidth] at hret
    | packed pw' =>
      cases op <;> simp only [arrOpRetWidth, Option.map_none, Option.map_some, reduceCtorEq] at hret
      rcases vs with _ | ⟨a, rest⟩
      · unfold Own.Plain.evalArr at he; simp [Src.ArrOp.eval] at he
      · have hbody : ∀ ℓ rc m (bd : Own.Body), a = .loc ℓ → H.cell? ℓ = some (.live rc m bd) →
            bd.ctor.key = .arr → Own.natCell? m bd = none →
            bd.ctor = Fir.arrInfo bd.fields.length :=
          fun _ _ _ _ _ hc hkey hnn => arrBody_of_ready ready hc hkey hnn
        exact (NatCells.PackedLits.evalArr_get_lit (hp.asArr hkIn hbody) he).mono
          (NatCells.PackedLits.widthBound_le pw')

/-- **`ValRepOk` of `ofLimbs`'s result** on the cells route: `evalArr` places the natural via
`Own.Plain.placeNat`, which is a literal or live leaf cell denoting that literal. -/
theorem ofLimbs_resValRepOk {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap true}
    {addresses' : AddressMap} {mem' : X86.Memory} {σ : Shape.Shape}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {vs : List Own.RVal}
    {res : Own.RVal} {logical : Fir.Val}
    (heval : Own.Plain.evalArr H .ofLimbs vs lc = .ok (res, H'))
    (hden : Own.Proof.Den H' res logical)
    (hvalOk : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical) :
    RawW.ValRepOk cert (arrRepModel H' addresses' mem') σ res := by
  have he0 : Own.Plain.evalArr H .ofLimbs vs none = .ok (res, H') := by
    rwa [evalArr_lc_irrel (by decide) (by decide)] at heval
  rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · unfold Own.Plain.evalArr at he0; simp [Src.ArrOp.eval] at he0
  · obtain ⟨_, -, ls, -, hpl⟩ := evalArr_ofLimbs he0
    generalize IxCC.NatRep.natOfLimbs ls = n at hpl
    by_cases hlt : n < 2 ^ 63
    · rw [placeNat_small H hlt] at hpl
      simp only [Prod.mk.injEq] at hpl
      obtain ⟨rfl, rfl⟩ := hpl
      have hlog : logical = .lit (.nat n) :=
        Option.some.inj (hden.symm.trans (Own.Proof.den_lit H' (.nat n)))
      subst hlog
      exact valRepOk_natValue hvalOk (.inl rfl)
    · have hge : 2 ^ 63 ≤ n := Nat.le_of_not_lt hlt
      rw [placeNat_big H hge] at hpl
      simp only [Prod.mk.injEq] at hpl
      obtain ⟨rfl, rfl⟩ := hpl
      have hc : (H.alloc .rc (Own.natBody n)).2.cell? H.size =
          some (.live 1 .dyn (Own.natBody n)) := Own.Proof.alloc_cell .rc H _
      have hdenN : Own.Proof.Den (H.alloc .rc (Own.natBody n)).2 (.loc H.size) (.lit (.nat n)) :=
        Own.Proof.den_natCellN hc (Own.natCell?_natBody hge)
      have hlog : logical = .lit (.nat n) := Option.some.inj (hden.symm.trans hdenN)
      subst hlog
      exact valRepOk_natValue hvalOk (.inr ⟨H.size, 1, .dyn, rfl, hc⟩)
  · unfold Own.Plain.evalArr at he0; simp only [List.map, Src.ArrOp.eval] at he0; cases he0

/-- **The packed-64 `toList` element shape** from `adm.packedToList`, for `arrPrim_toListBelow`. -/
theorem arrPrim_toListShape {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {H : Own.Heap true} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {origFd : Cfg.Fun} {origB : Cfg.Block}
    (horigF : P.base.fun? f = some origFd) (horigB : origB ∈ origFd.blocks)
    (horigI : Cfg.Instr.bind x (.fir (.prim (.arr op) args)) ∈ origB.body)
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {vs : List Own.RVal} {ws : List Fir.Val}
    (henvOk : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f) sourceEnv)
    (hvs : Own.evalArgs ownedEnv args = some vs) (hws : Fir.evalArgs sourceEnv args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws) :
    op = .toList → ArrayNative.arrOpKind (cellsArrL F) f x op args true = .packed .w64 →
    ∀ a, vs = [a] → ∃ w e len, Own.Proof.Den H a w ∧
      Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (.arr e len) w ∧
      e.le (.natLt (2 ^ 63)) = true := by
  intro hop hk a hvsEq
  subst hop hvsEq
  have hlen := Own.evalArgs_length ownedEnv hvs
  rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp at hlen
  have hkL : (cellsL F P).argArrKind f a0 = .packed .w64 := by
    have h1 := arrOpKind_cellsL F P f x .toList [a0] true
    simpa [ArrayNative.arrOpKind] using h1.trans hk
  obtain ⟨e, len, hsh, hle⟩ :=
    adm.packedToList f origFd horigF origB horigB _ horigI x a0 [] rfl hkL
  rcases hds with _ | ⟨hd, _⟩
  have hw0 : a0.eval sourceEnv = some _ := firEvalArgs_get hws (i := 0) rfl rfl
  have hvo := Fir.Proof.Shape.argSound henvOk (Fir.Proof.Shape.argShape_ok _ a0) hw0
  rw [hsh] at hvo
  exact ⟨_, e, len, hd, hvo, hle⟩

/-- `replicate` does not trap. -/
private theorem evalArr_trap_ne_replicate {H : Own.Heap true} {op : Src.ArrOp}
    {vs : List Own.RVal} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (htrap : Own.Plain.evalArr H op vs lc = .trap) : op ≠ .replicate := by
  have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
    intro α o; cases o <;> simp [Sem.Result.ofOption]
  intro hrep; subst hrep
  unfold Own.Plain.evalArr at htrap
  cases hop : Src.ArrOp.replicate.eval (Own.pmodel H lc) (vs.map .val) with
  | trap => exact absurd (Src.ArrOp.eval_trap hop) (by decide)
  | stuck | timeout | resource _ => simp [hop] at htrap
  | ok pv =>
    simp only [hop] at htrap
    cases pv with
    | val u => exact hofOpt htrap
    | arr ps =>
      cases hp : Own.Plain.pvals ps with
      | none => simp [hp] at htrap
      | some us =>
        simp only [hp, Own.Plain.placeArr] at htrap
        cases us with
        | nil => exact hofOpt htrap
        | cons u us' =>
          simp only [Own.Plain.inPlace, Own.Plain.placeCopy] at htrap
          cases hinc : Own.Plain.incList H (u :: us') with
          | none => simp [hinc] at htrap
          | some _ => simp only [hinc] at htrap; exact hofOpt htrap
    | list ps =>
      cases lc with
      | none => simp at htrap
      | some pair =>
        cases hp : Own.Plain.pvals ps with
        | none => simp [hp] at htrap
        | some us =>
          simp only [hp] at htrap
          cases ha : Own.Plain.allocList pair.1 pair.2 H us with
          | none => simp [ha] at htrap
          | some _ => simp only [ha] at htrap; exact hofOpt htrap

private theorem hc0_satVals {H : Own.Heap true} {ws : List (Option Src.Width)}
    {sats : List Bool} {vs : List Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0) :
    ∀ v ∈ satVals H ws sats vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
  intro v hv c hvc hck
  rcases mem_satVals hv with h | ⟨_, rfl⟩
  · exact hc0 v h c hvc hck
  · cases hvc

private theorem hdup_satVals {H : Own.Heap true} {ws : List (Option Src.Width)}
    {sats : List Bool} {vs : List Own.RVal}
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) :
    ∀ v ∈ satVals H ws sats vs, Own.Rc.CanDup H v := by
  intro v hv
  rcases mem_satVals hv with h | ⟨_, rfl⟩
  · exact hdup v h
  · trivial

private theorem hbnd_satVals {H : Own.Heap true} {ws : List (Option Src.Width)}
    {sats : List Bool} {vs : List Own.RVal}
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v) :
    ∀ v ∈ satVals H ws sats vs, Own.Plain.Bounded H.size v := by
  intro v hv
  rcases mem_satVals hv with h | ⟨_, rfl⟩
  · exact hbnd v h
  · trivial

private theorem huniqA_satVals {H : Own.Heap true} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal} {p1 p2 : Bool}
    (h1 : p1 = true → op = .set) (h2 : p2 = true → op = .push)
    (huniqA : p1 = true ∨ p2 = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b)) :
    p1 = true ∨ p2 = true →
      ∀ a rest l, satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs = a :: rest →
        a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
  intro hp a rest l hsat hal
  have hheadFalse : (arrSatParams k op).headD false = false := by
    rcases hp with h | h
    · rw [h1 h]; cases k <;> rfl
    · rw [h2 h]; cases k <;> rfl
  cases vs with
  | nil => simp [satVals] at hsat
  | cons v0 vs' =>
    simp only [satVals, hheadFalse, satVal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.cons.injEq] at hsat
    obtain ⟨rfl, -⟩ := hsat
    exact huniqA hp v0 vs' l rfl hal

private theorem hkInL_satVals {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {k : ElemKind} {op : Src.ArrOp} {vs : List Own.RVal}
    (hkInL : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs →
      LiveArrKind addresses mem l (.packed .w64)) :
    op = .ofLimbs → ∀ l, Own.RVal.loc l ∈
        satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs →
      LiveArrKind addresses mem l (.packed .w64) := by
  intro hol l hmem
  rcases mem_satVals hmem with h | ⟨_, h⟩
  · exact hkInL hol l h
  · cases h

private theorem hbelow_satVals {H : Own.Heap true} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal}
    (hbelow : op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    op = .toList → k = .packed .w64 →
      ∀ a qs, satVals H (arrExpectedParamWidths k op) (arrSatParams k op) vs = [a] →
        a.asArr H = some qs → ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n) := by
  intro hop hk a qs hsat has
  subst hop hk
  rw [show arrSatParams (.packed .w64) .toList = [] from rfl, satVals_nil_sats] at hsat
  exact hbelow rfl rfl a qs hsat has

/-- **Trapping array call under saturated `.w64` operands**: trapping operations never include
`replicate`, so `evalArr_satVals` preserves the trap directly. -/
private theorem arrPrim_call_trap_sat {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Lir.Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op)
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .trap) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ArrTrapOutcome lp callee entryEnv mem context := by
  have hne : op ≠ .replicate := evalArr_trap_ne_replicate hev
  have hevSat : Own.Plain.evalArr H op
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) lc = .trap := by
    rw [evalArr_satVals hne (fun _ _ _ ha => asArr_length_lt_natCellMin ready ha)]
    exact hev
  exact arrPrim_call_trap hrun hwrap hll hlc hcid hsup htoListPin ready ordered
    (hc0_satVals hc0) (fun k' => by rw [consumedVals_satVals]; exact hcons k')
    (hdup_satVals hdup) (hbnd_satVals hbnd) hargs
    ((arrInputsKindOk_satVals H lc addresses mem _ op vs).mpr hkIn)
    (huniqA_satVals (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
      (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1) huniqA)
    hevSat

/-- **Non-trapping array call under saturated `.w64` operands**: delegates to `arrPrim_call_ok`
when saturation preserves `evalArr` (`evalArr_satVals`, `evalArr_satVals_replicate_lt`), and stops
with `.heap` via `arrCallOutcomeK_replicate_big` for packed `replicate` at count `≥ 2^64`. -/
private theorem arrPrim_call_ok_sat {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    (hofl : lp.funcs[ArrayNative.ofLimbsId l]? =
      some (wrapOfLimbs ((ArrayNative.staticFns l).forKind (.packed .w64))))
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Lir.Word} {res : Own.RVal}
    (hfit : ∀ (i : Nat) sw v,
      (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op).getD i none =
        some sw →
      vs[i]? = some v → ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size))
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op)
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (hkInL : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64))
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .ok (res, H'))
    (hbelow : op = .toList → ArrayNative.arrOpKind L f x op args true = .packed .w64 →
      ∀ a qs, vs = [a] → a.asArr H = some qs → ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcomeOk lp callee entryEnv mem context
        (ArrPrimRet (ArrayNative.arrOpKind L f x op args true) op H H' res addresses
          (arrNextExternal ext op vs res) context base limit mem slots) := by
  have callAtSat : Own.Plain.evalArr H op
      (satVals H (arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args true) op)
        (arrSatParams (ArrayNative.arrOpKind L f x op args true) op) vs) lc = .ok (res, H') →
      ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
        Lir.bindParams {} wObj.params words = some entryEnv ∧
        ProcOutcomeOk lp callee entryEnv mem context
          (ArrPrimRet (ArrayNative.arrOpKind L f x op args true) op H H' res addresses
            (arrNextExternal ext op vs res) context base limit mem slots) := by
    intro hevSat
    obtain ⟨wObj, entryEnv, hfn, hbind, hout⟩ := arrPrim_call_ok hrun hwrap hll hlc hofl hcid hsup
      htoListPin ready ordered (hc0_satVals hc0)
      (fun k' => by rw [consumedVals_satVals]; exact hcons k')
      (hdup_satVals hdup) (hbnd_satVals hbnd) hargs
      ((arrInputsKindOk_satVals H lc addresses mem _ op vs).mpr hkIn)
      (hkInL_satVals hkInL)
      (huniqA_satVals (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
        (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1) huniqA)
      hevSat (hbelow_satVals hbelow)
    rw [arrNextExternal_satVals] at hout
    exact ⟨wObj, entryEnv, hfn, hbind, hout⟩
  by_cases hrep : op = .replicate
  · subst hrep
    cases hk : ArrayNative.arrOpKind L f x .replicate args true with
    | boxed =>
      rw [← hk]
      refine callAtSat ?_
      rw [hk, show arrSatParams .boxed .replicate = [] from rfl, satVals_nil_sats]
      exact hev
    | packed pw =>
      have hargs' := hargs
      rw [hk] at hargs'
      rcases vs with _ | ⟨vn, _ | ⟨ve, _ | ⟨_, _⟩⟩⟩
      · simp [arrOpParamWidths, satVals] at hargs'; cases hargs'
      · simp [arrOpParamWidths, satVals] at hargs'; cases hargs' with | cons _ h => cases h
      · obtain ⟨n, hn, -⟩ := hfit 0 .w64 vn
          (by rw [hk]; simp [arrExpectedParamWidths, arrOpParamWidths, ArrayNative.x86ToSrcWidth])
          rfl
        by_cases hlt : n < 2 ^ 64
        · rw [← hk]
          refine callAtSat ?_
          rw [hk, evalArr_satVals_replicate_lt hn hlt]
          exact hev
        · have hmin : min n (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
          have hsat : satVals H (arrExpectedParamWidths (.packed pw) .replicate)
              (arrSatParams (.packed pw) .replicate) [vn, ve] =
              [.lit (.nat (2 ^ 64 - 1)), ve] := by
            simp [arrExpectedParamWidths, arrOpParamWidths, arrSatParams, satVals, satVal,
              ArrayNative.x86ToSrcWidth, hn, hmin]
          rw [hsat] at hargs'
          cases hargs' with
          | cons h0 hrest =>
            cases hrest with
            | cons _ hnil =>
              cases hnil
              obtain ⟨m, hm, -, rfl⟩ := h0
              simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
              rw [← hm]
              obtain ⟨fn, wf, entryEnv, hwid, hfn, hbind, hout⟩ :=
                arrCallOutcomeK_replicate_big hwrap ready (pw := pw) (H' := H')
                  (external' := arrNextExternal ext .replicate [vn, ve] res) (res := res)
                  (vs := [vn, ve])
              have hcid' : ArrayNative.arrStaticOpId l (.packed pw) .replicate true =
                  some callee := by
                have h1 : (Src.ArrOp.replicate == Src.ArrOp.set) = false := rfl
                have h2 : (Src.ArrOp.replicate == Src.ArrOp.push) = false := rfl
                simpa only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk] using hcid
              have hfnEq : fn = callee := Option.some.inj (hwid.symm.trans hcid')
              subst hfnEq
              exact ⟨wf, entryEnv, hfn, hbind, ProcOutcomeOk.of_arrCall hout (fun h => by cases h)⟩
      · simp [arrOpParamWidths, satVals] at hargs'
        cases hargs' with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  · refine callAtSat ?_
    rw [evalArr_satVals hrep (fun _ _ _ ha => asArr_length_lt_natCellMin ready ha)]
    exact hev

/-! ## Per-activation composition (`cells_arrPrim_at`) and top-level row (`cells_arrPrim_result`) -/

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`x := arr op args; k` at one activation on the cells route** (analogue of
`arr_prim_result`), ending in `cells_bind_continue`. -/
theorem cells_arrPrim_at
    (facts : CellsFunFacts F bodies P pairs slow)
    (x : Fir.Var) (op : Src.ArrOp) (args : List Fir.Arg)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    (sourceJoins : List Fir.JEntry) (k : Own.Plain.Code)
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.bind x (.prim (.arr op) args) k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.bind x (.prim (.arr op) args) k) =
      .bind x (.prim (.arr op) args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_prim]
  have scope : x ∉ live ∧
      Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.arr op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  -- Program tables and pinned list constructors
  have htables := generate_tables (checkScopedProgramN_generate adm.scopedProgram)
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  let lc := Fir.listCtors F.ctors F.known
  have hlcEq : Fir.listCtors P.base.ctors P.base.known = lc := by rw [hctorsEq, hknownEq]
  have hlcCtorOk : ∀ nilC consC, lc = some (nilC, consC) →
      (CtorOk (arrTablesOf P pairs) nilC ∧ nilC.fieldless = true) ∧
      (CtorOk (arrTablesOf P pairs) consC ∧ consC.fieldless = false) := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := adm.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm
      exact hlm
    obtain ⟨n', c', hlc', _, hnilOk, hconsOk⟩ := listLayoutMatches_spec (pairs := pairs)
      adm.listLayoutOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact ⟨hnilOk, hconsOk⟩
  have htoListPin : op = .toList → lc.isSome = true := by
    intro hopEq; subst hopEq
    have hhasTL : F.hasToList = true := by
      cases htl : F.hasToList with
      | true => rfl
      | false =>
        exact absurd rfl (rhs_isToListPrim_ne (code_hasToList_bind (before.noToList htl)).1)
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := adm.listMatch
      simp only [hhasTL, Bool.not_true, Bool.false_and, Bool.false_or] at hlm
      exact hlm
    obtain ⟨nilC, consC, hlc', _, _, _⟩ := listLayoutMatches_spec (pairs := pairs)
      adm.listLayoutOk hm
    rw [hlcEq] at hlc'; simp [hlc']
  obtain ⟨llW, hllW, hlcMatch, hwrapOk⟩ := prog.wrappers
  -- Checker step and operands
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  change Own.Plain.primStep Γ (Own.Plain.primSig F.ctors (.arr op) args.length true) x args =
    .ok Γ' at hbind
  obtain ⟨Γ₁, hneed, htake, _, _⟩ := Own.Plain.primStep_ok hbind
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := Own.Plain.needArgs_sem before.owned.den havail
  obtain ⟨owned₁, _, hs₁, _⟩ := Own.Plain.takeConsumed_vals before.owned.takeInv hvs htake
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hframeArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub sub hvs
  obtain ⟨origFd, origB, horigF, horigB, horigI⟩ := at_bind_base_mem before.layout
  simp only [Own.immRhs] at horigI
  -- Consumed cursor and block
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  cases hci : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      (.bind x (.fir (.prim (.arr op) args))) (arrUniqSetsOf F bodies borrows uniqs true)
      true true with
  | error e => simp [List.mapM_cons, hci, bind, Except.bind] at hmap
  | ok cinst =>
  obtain ⟨callee, hcidL, harity, rfl⟩ := cellsConsume_arrPrim hci
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true) hci hmap
  subst hcrest
  have hcid : (if op == .set && (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x
      then some (ArrayUniq.setUniqId (layoutOf P)
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true))
      else if op == .push && ArrayNative.staticPush (cellsArrL F)
          (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args then
        ArrayNative.pushUniqId (layoutOf P)
          (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true)
      else ArrayNative.arrStaticOpId (layoutOf P)
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op true) = some callee := by
    rwa [arrOpKind_cellsL, staticPush_cellsL] at hcidL
  have hcalleeGe := cellsArrPrim_callee_ge F P hcid
  have habi := cellsArrPrim_abi_expected F P pairs slow hcid
  have hsatP := cellsArrPrim_satParams F P pairs slow hcid
  have hsup : op ≠ .ofLimbs →
      routeArrOp (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op = true :=
    cells_routeArrOp hcid
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at
      (source := { source with rest := .bind x (.fir (.call callee args)) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.call callee args)) ∈ block.body := by rw [← hbody]; simp
  have hlast : tail = [] → pre ++ [Cfg.Instr.bind x (.fir (.call callee args))] = block.body := by
    intro htail; subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    subst hrest'; exact hbody
  have hlenVs : vs.length =
      (arrOpParamWidths (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true)
        op).length := by
    have hlv := Own.evalArgs_length source.env hframeArgs
    cases ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true <;> cases op <;>
      simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
  -- Shared operand and heap facts
  have hliveArgs : ∀ arg ∈ args,
      Rt.Proof.LiveArg (Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function) arg :=
    liveArgs_of (Rt.Proof.instr_live blockLookup hbody)
  have hvsOk : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v :=
    before.frame.compatible.args hliveArgs hframeArgs
  have hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
    intro v hv c hvc hck
    have hok := hvsOk v hv
    rw [hvc] at hok
    rcases hok with ⟨hof, _⟩ | hEq
    · exfalso
      have htab := hof.table
      rw [arrTablesOf_ctors] at htab
      unfold Fir.CtorInfo.ofKey at htab
      rw [hck] at htab
      cases hf : P.base.ctors.find? (·.key == .arr) with
      | none => simp [hf] at htab
      | some c' =>
        have hany : P.base.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        have hna := adm.noArrCtor
        simp [hany] at hna
    · exact hEq
  have hconsBound : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      Own.Rc.holdRoots external (roots ++ slotVals) k' := fun k' => by
    have := hs₁ k'
    rw [show (Own.Plain.primSig F.ctors (.arr op) args.length true).args =
        (Own.Plain.arrSig op).args from rfl] at this
    simp only [Own.Rc.holdRoots, Own.Rc.refsIn_append] at this ⊢; omega
  have hdup : ∀ v ∈ vs, Own.Rc.CanDup H v := by
    intro v hv
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨w, -, hden⟩ := hds.get hi'
    exact canDup_of_den_unified heap.arr.ready hden
  have hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v :=
    arr_evalArgs_bounded before.frame.bounded hframeArgs
  -- Uniqueness of the array operand for count-free `set` and `push`
  have huniqA :
      (op == .set && (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x) = true ∨
      (op == .push && ArrayNative.staticPush (cellsArrL F)
          (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
    rintro (hu | hp) a rest l hvsEq haEq
    · have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
      have hisU : (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x = true := by
        simp only [Bool.and_eq_true] at hu; exact hu.2
      subst hopS
      cases args with
      | nil => simp [Own.evalArgs] at hvs; subst hvs; cases hvsEq
      | cons aArg restArgs =>
        cases ha0 : Own.evalArg ownedEnv aArg with
        | none => simp [Own.evalArgs, ha0] at hvs
        | some v0 =>
          cases hvr : Own.evalArgs ownedEnv restArgs with
          | none => simp [Own.evalArgs, ha0, hvr] at hvs
          | some vsr =>
            simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
            rw [← hvs, List.cons.injEq] at hvsEq
            obtain ⟨rfl, rfl⟩ := hvsEq
            cases aArg with
            | lit _ | erased => simp [Own.evalArg] at ha0; rw [← ha0] at haEq; cases haEq
            | var arr =>
              have hgetT : ((arrUniqSetsOf F bodies borrows uniqs true).getD source.fn .leaf).get?
                  x = some true := by
                simpa [ArrayUniq.ProgramUniqSets.isUniqSet, Option.getD] using
                  (by cases hg : ((arrUniqSetsOf F bodies borrows uniqs true).getD source.fn
                          .leaf).get? x with
                      | none => simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU
                      | some b =>
                        cases b <;> simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU ⊢)
              have hcont := before.uniqSetsOk.1 arr restArgs rfl hgetT
              rcases before.uok arr hcont with himm | huniq
              · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
                have : v' = .loc l :=
                  Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this; exact absurd rfl (himmV l)
              · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
                have : v' = .loc l :=
                  Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this
                obtain ⟨b, hcb, _, _, _⟩ := hvu
                exact ⟨b, hcb⟩
    · have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
      have hsp : ArrayNative.staticPush (cellsArrL F) (arrUniqSetsOf F bodies borrows uniqs true)
          source.fn x args = true := by simp only [Bool.and_eq_true] at hp; exact hp.2
      subst hopP
      obtain ⟨arr, restArgs, pw, hargsEq, hisD, -⟩ := ArrayNative.staticPush_packed hsp
      subst hargsEq
      cases ha0 : Own.evalArg ownedEnv (.var arr) with
      | none => simp [Own.evalArgs, ha0] at hvs
      | some v0 =>
        cases hvr : Own.evalArgs ownedEnv restArgs with
        | none => simp [Own.evalArgs, ha0, hvr] at hvs
        | some vsr =>
          simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
          rw [← hvs, List.cons.injEq] at hvsEq
          obtain ⟨rfl, rfl⟩ := hvsEq
          have hgetT := DropUniq.isUniqDec_get? hisD
          rcases DropUniq.UniqDecsOkSome.classifiedPush before.uniqDecsOk before.uok hgetT with
            himm | huniq
          · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
            have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
            subst this; exact absurd rfl (himmV l)
          · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
            have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
            subst this
            obtain ⟨b, hcb, _, _, _⟩ := hvu
            exact ⟨b, hcb⟩
  -- Shape facts
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hprimShape := before.shape.toPrim
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  obtain ⟨hrhsOk, hkOk⟩ := codeOk_bind_arr_inv hcodeOk
  have harrC := hprimShape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hstore : WordDefs.packedStoreOk F (cellsArrL F) (cellsW F P) source.fn x op args = true :=
    adm.packedStores source.fn origFd horigF origB horigB _ horigI x op args rfl
  -- Shared fit and box premises for `cells_arrPrim_step` / `cells_arrPrim_step_trap`
  have hkeepF : ∀ y, (cellsTablesOf F P pairs slow).varWidth source.fn y = some .w64 →
      NatCells.keepsRaw .w64 (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y h =>
    facts.keepsVar source.fn y .w64
      ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → ws[i]? = some w →
      Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc
        (((cellsArrL F).cert.fn source.fn).var y) w := fun i y w ha hw =>
    hprimShape.envOk y w (firEvalArgs_get hws ha hw)
  have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
      (arrExpectedParamWidths (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op)
      args := by
    have hbox := (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup
      block hb _ hi).1
    simpa only [habi.1] using hbox
  have hwlOwned : ∀ y v, (cellsW F P).mem source.fn y = true → ownedEnv.get? y = some v →
      NatCells.WordLits.IsWord v := fun y v hm hv =>
    before.frame.env.wl y v hm (sub y v hv)
  -- Heap invariant
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  -- Step the source & owned semantics via `Own.Plain.arr_step`
  rcases Own.Plain.arr_step before.owned fresh hbind with
    hstuck | ⟨hfirTrap, hownTrap⟩ | ⟨logical, res, H', owned', hfirOk, hownOk, st', hreach, hpriv⟩
  · rw [hstuck]; trivial
  · -- Out-of-bounds trap (`get` or `set`)
    rw [hfirTrap]; simp only [Sem.Result.bind]
    have hevalTrap : Own.Plain.evalArr H op vs lc = .trap := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownTrap
    have hneStuck := evalArr_nonStuck_opEval (.inl hevalTrap)
    have hfitN := arr_prim_fitArgsN (natCells := true) hprimShape.envOk harrC.1 hvs hws hds rfl
      hneStuck
    have helemN := arrPrim_elemFit hprimShape.envOk harrC.1 hstore hvs hws hds hwlOwned
    have hkIn : ArrInputsKindOk H lc addresses memory
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op vs :=
      arr_prim_inputsKindOkN (natCells := true) heap.arr.ready heap.arr.ordered hparts
        hprimShape havail hvs hws hds hneStuck
        (arrPrim_hofList adm heap.arr.ready horigF horigB horigI hprimShape havail hvs hws hds
          hc0 harity hneStuck)
    rcases cells_arrPrim_step_trap (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
        (cert := (cellsArrL F).cert) (σf := ((cellsArrL F).cert.fn source.fn).var)
        lookup cursor (cellsArrPrim_not_elided F P pairs slow hcid)
        before.frame.env supply hdefs himmT real hframeArgs hds hlenVs habi.1
        hsatP hfitN helemN hkeepF hvar htag inv
        (fun {mem₁ bump₁ slots₁ lists₁ words} hargsRel hstep => by
          have hkIn₁ := arrInputsKindOk_preserve hds hstep.kinds hkIn
          exact arrPrim_call_trap_sat prog.runtime hwrapOk hllW hlcMatch hcid hsup htoListPin
            hstep.inv.ready heap.arr.ordered hc0 hconsBound hdup hbnd hargsRel hkIn₁ huniqA
            hevalTrap) callers with
      ⟨c, final, hstar, htrap⟩ | failed
    · exact .inl ⟨c, final, by rw [hinit]; exact hstar, htrap⟩
    · exact .inr (by rw [hinit]; exact failed)
  · -- Successful array operation
    rw [hfirOk, Sem.Result.bind_ok]
    have hevalOk : Own.Plain.evalArr H op vs lc = .ok (res, H') := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownOk
    have hnoArrF : !F.ctors.any (·.key == .arr) = true := by
      rw [← hctorsEq]; simpa using adm.noArrCtor
    have hneStuck := evalArr_nonStuck_opEval (.inr ⟨(res, H'), hevalOk⟩)
    have hfitN := arr_prim_fitArgsN (natCells := true) hprimShape.envOk harrC.1 hvs hws hds rfl
      hneStuck
    have helemN := arrPrim_elemFit hprimShape.envOk harrC.1 hstore hvs hws hds hwlOwned
    have hkIn : ArrInputsKindOk H lc addresses memory
        (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op vs :=
      arr_prim_inputsKindOkN (natCells := true) heap.arr.ready heap.arr.ordered hparts
        hprimShape havail hvs hws hds hneStuck
        (arrPrim_hofList adm heap.arr.ready horigF horigB horigI hprimShape havail hvs hws hds
          hc0 harity hneStuck)
    -- Shape of the result
    have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
    have hvalOkFs : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var x) logical :=
      Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk hfirOk
    have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (((cellsL F P).cert.fn source.fn).var x) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ _ (href.var_le x) hvalOkFs
    have hvalOkA : Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc
        (((cellsArrL F).cert.fn source.fn).var x) logical := by
      simpa only [cellsL_cert] using hvalOk
    have hdenRes : Own.Proof.Den H' res logical := by
      obtain ⟨v', w', hv', hw', hd⟩ := st'.den x (arrPrim_avail_self hbind)
      have : v' = res := Option.some.inj (hv'.symm.trans (Src.NatMap.get?_insert_self ..))
      have : w' = logical := Option.some.inj (hw'.symm.trans (Src.NatMap.get?_insert_self ..))
      subst_vars; exact hd
    have hwordRes : (cellsW F P).mem source.fn x = true → NatCells.WordLits.IsWord res :=
      arrPrim_wordRes adm facts hrange lookup hb hi hcalleeGe habi.2 heap.arr.ready heap.packed
        hkIn hevalOk
    have hxKeeps : ∀ sw, (cellsTablesOf F P pairs slow).varWidth source.fn x = some sw →
        NatCells.keepsRaw sw (((cellsArrL F).cert.fn source.fn).var x)
          ((cellsW F P).mem source.fn x) = true := fun sw h =>
      facts.keepsVar source.fn x sw
        ((cellsTablesOf_varWidth F P pairs slow source.fn x).symm.trans h)
    have hget : (cellsTablesOf F P pairs slow).varWidth source.fn x = none →
        (cellsTablesOf F P pairs slow).retWidth callee = some .w64 →
        (((cellsArrL F).cert.fn source.fn).var x).le (.natLt (2 ^ 63)) = true := by
      intro hxN hg64
      rw [← cellsL_cert F P]
      exact adm.getFit source.fn x callee args function block lookup hb hi hg64 hxN
    have htoListSh := arrPrim_toListShape adm horigF horigB horigI before.shape.envOk hvs hws hds
    let Post := fun (mem₁ : X86.Memory) (_ : Lir.Word) (slots₁ : List Slot)
        (_ : Nat → List Lir.Word) (resW : Lir.Word) (mem' : X86.Memory)
        (addresses' : AddressMap) =>
      ArrPrimPost (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op H H' res
        addresses (arrNextExternal (Own.Rc.holdRoots external (roots ++ slotVals)) op vs res)
        context base limit mem₁ slots₁ resW mem' addresses'
    rcases cells_arrPrim_step (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
        (cert := (cellsArrL F).cert) (σf := ((cellsArrL F).cert.fn source.fn).var)
        lookup cursor (cellsArrPrim_not_elided F P pairs slow hcid)
        before.frame.env supply hdefs himmT real hframeArgs hds hlenVs habi.1
        hsatP habi.2 hfitN helemN hkeepF hvar htag inv hdenRes hxKeeps hvalOkA hwordRes
        (fun {addresses' resW} hslot hsize => by
          have hcal : callee = ArrayNative.arrOpWrapperId (layoutOf P) 2 :=
            (Option.some.inj hsize).symm
          have hopSize : op = .size := by
            have hcid' : (if op == .set &&
                (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x then
                some (ArrayUniq.setUniqId (layoutOf P)
                  (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true))
              else if op == .push && ArrayNative.staticPush (cellsArrL F)
                  (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args then
                ArrayNative.pushUniqId (layoutOf P)
                  (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true)
              else ArrayNative.arrStaticOpId (layoutOf P)
                  (ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true) op true) =
                some (ArrayNative.arrOpWrapperId (layoutOf P) 2) := hcal ▸ hcid
            generalize hk : ArrayNative.arrOpKind (cellsArrL F) source.fn x op args true = k at hcid'
            by_cases hu : (op == .set &&
                (arrUniqSetsOf F bodies borrows uniqs true).isUniqSet source.fn x) = true
            · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid'
              cases k with
              | boxed =>
                simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex,
                  ArrayNative.arrOpWrapperId, ArrayNative.arrBase, Lir.FunId] at hcid'; omega
              | packed pw =>
                cases pw <;> simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase,
                  ArrayUniq.elemKindIndex, ArrayNative.arrOpWrapperId,
                  ArrayNative.arrBase, Lir.FunId] at hcid' <;> omega
            simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid'
            by_cases hp : (op == .push && ArrayNative.staticPush (cellsArrL F)
                (arrUniqSetsOf F bodies borrows uniqs true) source.fn x args) = true
            · simp only [hp, ↓reduceIte] at hcid'
              cases k with
              | boxed => simp [ArrayNative.pushUniqId] at hcid'
              | packed pw =>
                cases pw <;> simp [ArrayNative.pushUniqId, ArrayNative.pushUniqWrapId,
                  ArrayNative.packedKindIndex, ArrayNative.arrOpWrapperId,
                  ArrayNative.arrBase] at hcid' <;> omega
            simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid'
            cases k with
            | boxed =>
              cases op <;> simp [ArrayNative.arrStaticOpId, arrOpIndex,
                ArrayNative.arrOpWrapperId, ArrayNative.arrBase] at hcid' <;> first | rfl | omega
            | packed pw =>
              cases op <;> first
              | rfl
              | (cases pw <;> simp [ArrayNative.arrStaticOpId, packedOpIndex,
                  ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
                  ArrayNative.packedKindIndex, ArrayNative.arrOpWrapperId,
                  ArrayNative.toLimbsId, ArrayNative.ofLimbsId,
                  ArrayNative.arrBase] at hcid' <;> omega)
          subst hopSize
          have hretN : (cellsTablesOf F P pairs slow).retWidth callee = none := by
            rw [habi.2]; cases ArrayNative.arrOpKind (cellsArrL F) source.fn x .size args true <;> rfl
          rw [hretN] at hslot
          have hresLit : ∃ n, res = .lit (.nat n) := by
            unfold Own.Plain.evalArr at hevalOk
            cases hvsE : vs with
            | nil => simp [hvsE, Src.ArrOp.eval] at hevalOk
            | cons a rest =>
              cases rest with
              | cons _ _ => simp [hvsE, Src.ArrOp.eval] at hevalOk
              | nil =>
                simp only [hvsE, List.map_cons, List.map_nil, Src.ArrOp.eval, Own.pmodel,
                  Own.PVal.asArr] at hevalOk
                cases hasA : a.asArr H with
                | none => simp [hasA] at hevalOk
                | some es =>
                  simp only [hasA, Own.Plain.arrSig, Own.Plain.consumedVals, Own.Rc.dropAll,
                    Option.map_some, Own.Plain.placeVal, Sem.Result.ofOption,
                    Sem.Result.ok.injEq, Prod.mk.injEq] at hevalOk
                  exact ⟨_, hevalOk.1.symm⟩
          obtain ⟨n, rfl⟩ := hresLit
          exact .inl ⟨n, natWord_lt hslot, rfl⟩)
        hget Post
        (fun {mem₁ bump₁ slots₁ lists₁ words} hargsRel hstep => by
          have hkIn₁ := arrInputsKindOk_preserve hds hstep.kinds hkIn
          have hkInL₁ : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs →
              LiveArrKind addresses mem₁ l (.packed .w64) := by
            intro hol l hmem
            subst hol
            have hk64 : ArrayNative.arrOpKind (cellsArrL F) source.fn x .ofLimbs args true =
                .packed .w64 := by
              have hcid' := hcid
              have h1 : (Src.ArrOp.ofLimbs == Src.ArrOp.set) = false := rfl
              have h2 : (Src.ArrOp.ofLimbs == Src.ArrOp.push) = false := rfl
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcid'
              cases hkE : ArrayNative.arrOpKind (cellsArrL F) source.fn x .ofLimbs args true with
              | boxed => rw [hkE] at hcid'; simp [ArrayNative.arrStaticOpId, arrOpIndex] at hcid'
              | packed pw =>
                rw [hkE] at hcid'
                cases pw <;> simp [ArrayNative.arrStaticOpId] at hcid'
                rfl
            have hk0 := ofLimbs_inputsKindOk heap.arr.ready heap.arr.ordered hprimShape havail hvs
              harity hk64 l hmem
            obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hmem
            obtain ⟨w, -, hden⟩ := hds.get hi'
            obtain ⟨rc, m, b, hc, -⟩ := Own.Proof.den_locN hden
            exact hstep.kinds l rc m b (.packed .w64) (Own.Proof.cell?_some hc) hc hk0
          have hbelow₁ := arrPrim_toListBelow hstep.inv.ready
            (CellsHeapState.of_slowHeap hstep.inv).1.packed hkIn₁ htoListSh
          obtain ⟨wObj, entryEnv, hfn, hbindE, hout⟩ :=
            arrPrim_call_ok_sat prog.runtime hwrapOk hllW hlcMatch prog.ofLimbs hcid hsup htoListPin
              hstep.inv.ready heap.arr.ordered hfitN hc0 hconsBound hdup hbnd hargsRel hkIn₁ hkInL₁
              huniqA hevalOk hbelow₁
          refine ⟨wObj, entryEnv, hfn, hbindE, ?_⟩
          rcases hout with ⟨c, resW, mem', hret, addresses', hpost⟩ | hheap
          · obtain ⟨bump', slots', lists', hready', hkept', hresRel, haddr, hkinds', hresKind,
                hr, hw⟩ := hpost
            refine .inl ⟨c, resW, mem', hret, addresses',
              ⟨bump', slots', lists', hready', hkept', hresRel, haddr, hkinds', hresKind, hr, hw⟩,
              hresRel, fun y l hy => haddr l (before.frame.bounded y (.loc l) hy)⟩
          · exact .inr hheap) callers with
      ⟨mem₁, bump₁, slots₁, lists₁, resW, mem', addresses', after, c, hstep, hpost, hdsts,
        htrace, hcur, henv⟩ | failed
    · obtain ⟨bump', slots', lists', hready', _, _, holdAddr, hkinds', hresKindOk, _, _⟩ := hpost
      -- Heap state after the operation
      have hbalOwned : Own.Rc.Balance H' (Own.Rc.holdRoots external (owned' ++ slotVals)) [] := by
        intro l'; have := st'.counts l'
        simp only [Own.Rc.holdRoots, Own.Rc.refsIn, Nat.add_zero] at this ⊢; omega
      have hextEq : arrNextExternal (Own.Rc.holdRoots external (roots ++ slotVals)) op vs res =
          Own.Rc.holdRoots external (owned' ++ slotVals) :=
        arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
      have hready'' := hready'.congr_external hextEq
      obtain ⟨hheapOkCtor', hresOkCtor⟩ := heap.arr.compatible.evalArr hlcCtorOk hvsOk hevalOk
      obtain ⟨hHok', hgrow, hresBnd⟩ :=
        Own.Plain.evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) heap.arr.ordered hbnd
          hevalOk
      have hhist : HeapHistory H.size addresses H'.size addresses' := ⟨hgrow, holdAddr⟩
      have hlb : LiveBack H H' := LiveBack.of_evalArr hevalOk
      have hakAll : ArrKindsPreserved H H' addresses addresses' memory mem' :=
        arrKindsPreserved_trans hstep.kinds hkinds' (LiveBack.refl H) hlb
      -- PackedLitsAt across the array primitive
      have hkIn₁ := arrInputsKindOk_preserve hds hstep.kinds hkIn
      have hpacked' : PackedLitsAt H' addresses' mem' := by
        refine PackedLitsAt.of_arrPrim hevalOk (CellsHeapState.of_slowHeap hstep.inv).1.packed
          hstep.inv.ready hkinds' (listCtors_hcons F.ctors F.known) hresKindOk ?_
        intro w hkEq hno
        have hstored := arrPrim_storedLits
          (by simpa [hkEq] using hfitN) (by simpa [hkEq] using helemN)
        exact arrPrim_litGates hevalOk (CellsHeapState.of_slowHeap hstep.inv).1.packed
          hstep.inv.ready (by simpa [hkEq] using hkIn₁) hstored (by simpa [hkEq] using hsup)
          (fun _ _ h => ⟨(Fir.listCtors_spec h).2.2.1, (Fir.listCtors_spec h).2.2.2.1⟩) hno
      have heap' : CellsHeapState P pairs H' addresses' mem' external (owned' ++ slotVals)
          context base bump' limit regionBytes slots' lists' :=
        ⟨⟨hready'', hHok', hheapOkCtor', heap.arr.extent⟩, hpacked'⟩
      -- Result representation
      have hresRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
          (((cellsL F P).cert.fn source.fn).var x) res := by
        by_cases hol : op = .ofLimbs
        · subst hol
          exact ofLimbs_resValRepOk hevalOk hdenRes hvalOk
        · rw [cellsL_cert]
          exact arr_prim_resValRepOkN (natCells := true) heap.arr.ready heap.arr.ordered hparts
            hprimShape havail hvs hws hds hbnd hnoArrF hevalOk hdenRes hvalOkA hakAll hlb
            hresKindOk (fun _ => hol)
      -- Fused/tested frame clauses (consumed instruction is `.call`, not `.prim`)
      have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
          Rt.Lower.fusable (cellsTablesOf F P pairs slow).base (Rt.Lower.useCounts function)
            block' = none := by
        intro hempty block' hblock'
        rw [blockLookup] at hblock'; cases hblock'
        cases hf : Rt.Lower.fusable (cellsTablesOf F P pairs slow).base
            (Rt.Lower.useCounts function) block with
        | none => rfl
        | some q =>
          obtain ⟨init, c, a, a'⟩ := q
          exact absurd hf (notFusable_of_last (hlast hempty) (fun _ _ h => by cases h) init c a a')
      have hfused' : ∀ block', function.blocks[source.blk]? = some block' →
          FusedDoneCells (cellsTablesOf F P pairs slow) function block' H'
            { source with rest := tail, env := source.env.insert x res } := fun block' hblock' => by
        cases tail with
        | nil => exact fun _ _ _ _ hf => by rw [hnf rfl block' hblock'] at hf; cases hf
        | cons _ _ => exact FusedDoneCells.of_rest (by simp)
      have htested' : ∀ block', function.blocks[source.blk]? = some block' →
          TestedWord (cellsTablesOf F P pairs slow) function block' addresses'
            { source with rest := tail, env := source.env.insert x res } after.env :=
        fun block' hblock' => by
          cases tail with
          | nil => exact fun _ _ _ _ hf => by rw [hnf rfl block' hblock'] at hf; cases hf
          | cons _ _ => exact TestedWord.of_rest (by simp)
      exact cells_bind_continue (r := .prim (.arr op) args) next sourceLookup before continuation
        bodyScope ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ st' typed
        (before.uok.bindStep (borrows := borrows) hbind
          (fun y hu hi => (before.owned.uniqOk y hu).1 hi))
        (before.projNotIn.of_primStep (projOf_none_of_fresh before.owned fresh).1 hbind)
        (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
          rw [rset_primStep hbind] at hs; exact hs))
        (arrPrim_avail_sub before.owned.pre.epochs hbind)
        heap.arr.ready heap.arr.ordered heap' hresBnd (fun _ => hresOkCtor) hvalOk hdenRes hresRep
        hreach hpriv hhist hlb hakAll
        (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
            exact htrace)
        hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail) hfused' htested'
    · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

/-- **The array-primitive row of the cells induction (`ArrPrimResultSpec`)**. -/
theorem cells_arrPrim_result (facts : CellsFunFacts F bodies P pairs slow) :
    ArrPrimResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock :=
  fun x op args adm prog sourceJoins k next =>
    cells_arrPrim_at facts x op args adm prog sourceJoins k next

end

end IxCC.Cfg.Rc.Proof.Array.Cells
