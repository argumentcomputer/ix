import IxCCAiur.SourceForward
import IxCCAiur.World
import IxCCAiur.TypedWorld
import Aiur.Generic.ExactSemantics
import Aiur.Optimized.ExactCompleteness

/-! # Square 6 Bridge: Squares 1 → 6 Forward Simulation, `PtrEqReflect` Exact Lift & `S6-04` Discharge (`IxCCAiur.OptimizedForwardBridge`)

Composes `IxCCAiur`'s Square 1 → 5 forward simulation (`SourceForward`), Square 6 `S6-04` typed world
checks (`World.checkTypedWorldBase` / `TypedWorld.checkTypedWorldFull`), and Formal Aiur's
`ptrEqFree`-free Square 6 exact completeness (`Aiur.Optimized.ExactCompleteness`) into
`ModulesArtifact.checkMemo`, `Physical.Prepared`, and `Grouping.Plan`:

1. **Section 1 — Exact Semantics Lift (`EvalFn` → `ExactEvalFn`) & `PtrEqReflect` Wrapper Transport**:
   * `checkSourcePtrEqFree` + `exactEvalFn_of_evalFn_checkSourcePtrEqFree`: computable syntactic
     `ptr_eq`-freeness checker lifting `SourceSemantics.EvalFn` to `SourceSemantics.ExactEvalFn`.
   * `BoundFnFwdSpecExact` & `WorldFwdSubExact` + `evalFn_worldFwdSubExact`: exact-address
     counterpart of `SourceForward.WorldFwdSub` transporting `EvalFn` across `HeapValRel` into
     `ExactEvalFn`, allowing bound functions (including `PtrEqReflect` wrappers with
     `ptrEqFree = false`) to use `.builtin .ptrEq`.
   * `evalExpr_ptrEqWrapper_exact` & `evalFn_ptrEqWrapper_exact`: exact-address operational
     semantics for `TypedLower.ptrEqWrapperBody` (O(1) equal-address fastpath returning `1` →
     `w.trueNm`, distinct-address fallback calling `Prog::f<fid>_slow`).
   * `PtrEqWrapBridge` & `evalFn_lift_to_exact_with_ptrEqWraps`: lifts an `EvalFn` on an
     unwrapped `ptrEqFree` world directly into an `ExactEvalFn` on a `PtrEqReflect`-wrapped world
     (supporting recursive & mutually recursive wrapped functions and heap reallocation!).
   * `worldFwdSubExact_of_certifiedLinkFns` & `evalFn_certifiedLinkFns_forward_exact`:
     5-pass Square 5 certified linker forward transport directly into `ExactEvalFn`.

2. **Section 2 — `S6-04` Typed World Checks → `TypedForwardWorld`**:
   * `worldProvidesFnWellFormed_of_checkTypedFunction` &
     `worldProvidesFnWellFormed_tyToCore_of_checkTypedFunction`: discharges
     `TypedForward.WorldProvidesFnWellFormed` directly from `World.checkTypedFunction`.
   * `enumsMatchLowered_of_checkTypedWorldFull`, `typedForwardWorld_provides_of_checkTypedWorldFull`,
     and `typedForwardWorld_of_checkTypedWorldFull`: links `TypedWorld.checkTypedWorldFull` directly
     to the function, enum, hint, and byte-check obligations of `TypedForwardWorld`.

3. **Section 3 — End-to-End Squares 1 → 6 Forward Simulation Headlines (Zero `ptrEqFree` Restriction!)**:
   * `ix_to_aiur_forward_sq1_to_sq6_checkMemo` (+ `_VSet`, `_typed`, `_limb`)
   * `ix_to_aiur_forward_sq1_to_sq6_physical` (+ `_VSet`)
   * `ix_to_aiur_forward_sq1_to_sq6_grouped`
   * `ix_to_aiur_forward_sq1_to_sq6_ptrEq` (explicitly allows `PtrEqReflect` wrappers with
     `ptrEqFree = false` via `evalFn_lift_to_exact_with_ptrEqWraps`!)

4. **Section 4 — Concrete Goldilocks Non-Vacuity Witness (`sq6_forward_nonvacuous`)**:
   * Instantiates the Squares 5 → 6 forward chain on a real compiled `Modules.Program Goldilocks.F`
     containing `Prog::main0`, a real `TypedLower.ptrEqWrapperBody` wrapper `Prog::f0` calling
     `.builtin .ptrEq`, and `Prog::f0_slow`, proving `compiled.specialized.program.ptrEqFree = false`
     AND full `Physical.Prepared.checkMemo = .ok ()` + `wrom.Valid` + `HeapCells` + `Represents`.

5. **Section 5 — Axiom Hygiene Fences**:
   * Pins all flagship theorems strictly to `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.OptimizedForwardBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Optimized
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValOk ValsOk)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified funName entryName entryParamName
   qualifyName qualifyTy qualifyExpr qualifyPat qualifyExprF entryParamName_inj)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.TypedRep (Rep Features scanFeatures repOf dataQName enumQName validEnum validData)
open IxCC.AiurBackend.TypedLower (LoweredProgram ptrEqWrapperBody)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.TypedBackward (TVR dummyEnc coreProgram typedLowerProgram_inv)
open IxCC.AiurBackend.TypedForward (TypedForwardWorld TypedForwardDom WorldProvidesFnWellFormed EnumsMatchLowered)
open IxCC.AiurBackend.BigNatLower
  (BigRep BigNatPlan FastRepEnv varBigRep retBigRep
   lowerProgramWithBigNat lowerProgramWithBigNatPlanLimbEntry)
open IxCC.AiurBackend.BigNatWholeProof (bigFast BTVR isUnboundFnName dataCtorsNodup)
open IxCC.AiurBackend.BigNatForward
  (BigNatForwardWorld BigNatForwardDom BigLimbEntryArgs lpHasObjBN
   ix_to_aiur_forward_sq1_to_sq4 ix_to_aiur_forward_sq1_to_sq4_limb
   ix_to_aiur_forward_sq1_to_sq4_typed)
open IxCC.AiurBackend.PtrEqReflect (PtrEqWrapSpec slowFunName)
open IxCC.AiurBackend.FirPassCompose (FirChainExact)
open IxCC.AiurBackend.LinkPasses (certifiedLinkFns certifiedLinkFns_hRunSub checkRunSub runSub_of_checkRunSub)
open IxCC.AiurBackend.SourceForward
  (HeapValRel EnvRel isBoundSymbol isBoundSymbol_nil not_mem_of_isBoundSymbol_false
   inst_not_mem_of_isBoundSymbol_false WorldFwdSub BoundFnFwdSpec LinkedSourceCompat
   boundQualifiedNames isUnboundFnName_of_not_mem_boundQualified wellFormed_enum_mono
   evalFnN_worldFwdSub_rel evalFn_worldFwdSub_rel worldFwdSub_of_certifiedLinkFns
   ix_to_aiur_forward_sq1_to_sq5 ix_to_aiur_forward_sq1_to_sq5_VSet)

universe u w

/-! ## Section 1: Bridging `SourceSemantics.EvalFn` (Sq5) → `SourceSemantics.ExactEvalFn` (Sq6) -/

section ExactSemanticsBridge

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 1.1 Computable `checkSourcePtrEqFree` & Direct Lift -/

/-- Computable syntactic check that every function body in `s.program` contains no
`Builtin.ptrEq` occurrence. -/
def checkSourcePtrEqFree (s : Generic.Source F) : Bool :=
  s.program.functions.all fun f => f.body.genericPtrEqFree

omit [Field F] [DecidableEq F] in
/-- Static map outputs converted by `Generic.constantExpr` never contain `Builtin.ptrEq`. -/
theorem genericPtrEqFree_constantExpr :
    ∀ (c : Constant F), (Generic.constantExpr c).genericPtrEqFree = true
  | .field _ => by simp [Generic.constantExpr, Generic.Expr.genericPtrEqFree]
  | .ptr _ a => Empty.elim a
  | .tuple xs => by
    simp only [Generic.constantExpr, Generic.Expr.genericPtrEqFree,
      List.map_map, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
    intro x hx
    exact genericPtrEqFree_constantExpr x
  | .construct _ _ xs => by
    simp only [Generic.constantExpr, Generic.Expr.genericPtrEqFree,
      List.map_map, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
    intro x hx
    exact genericPtrEqFree_constantExpr x
termination_by c => sizeOf c
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] in
/-- Whenever `checkSourcePtrEqFree s = true`, every body returned by `s.world.prepare`
satisfies `body.genericPtrEqFree = true`. -/
theorem world_prepare_genericPtrEqFree_of_check {s : Generic.Source F}
    (hfree : checkSourcePtrEqFree s = true) :
    ∀ name args ts ls e, s.world.prepare name args = .ok (ts, ls, e) →
      e.genericPtrEqFree = true := by
  intro name args ts ls e hp
  simp only [Generic.Source.world, Generic.sourceWorld] at hp
  cases hsf : s.program.sourceFunction? name with
  | some sfn =>
    rw [hsf] at hp
    simp only [Generic.SourceFunction.prepare] at hp
    split at hp
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨_, _, rfl⟩ := hp
      unfold Generic.Program.sourceFunction? at hsf
      simp only [bind, Option.bind, pure] at hsf
      cases hof : Instance.ofSymbol name with
      | error _ => simp [hof, Except.toOption] at hsf
      | ok inst =>
        rw [hof] at hsf
        simp only [Except.toOption] at hsf
        cases hfind : s.program.findFunction? inst.name with
        | none => simp [hfind] at hsf
        | some f =>
          rw [hfind] at hsf
          cases harg : Generic.arguments f.typeParams inst.types with
          | error _ => simp [harg] at hsf
          | ok _ =>
            simp only [harg, Option.some.injEq] at hsf
            subst hsf
            have hmem : f ∈ s.program.functions := List.mem_of_find?_eq_some hfind
            exact List.all_eq_true.mp hfree f hmem
    · cases hp
  | none =>
    rw [hsf] at hp
    simp only [bind, Except.bind, pure, Except.pure] at hp
    cases hlm : lookupMap s.tables name args with
    | error _ => rw [hlm] at hp; cases hp
    | ok c =>
      rw [hlm] at hp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨_, _, rfl⟩ := hp
      exact genericPtrEqFree_constantExpr c

/-- **Direct `ptr_eq`-free lift (`exactEvalFn_of_evalFn_checkSourcePtrEqFree`)**:
whenever `checkSourcePtrEqFree s = true`, every `SourceSemantics.EvalFn` derivation on
`s.world` lifts directly to `SourceSemantics.ExactEvalFn`. -/
theorem exactEvalFn_of_evalFn_checkSourcePtrEqFree {s : Generic.Source F}
    (hfree : checkSourcePtrEqFree s = true)
    {name : String} {args : List (SourceValue F)} {b a : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world name args b r a) :
    SourceSemantics.ExactEvalFn s.world name args b r a :=
  SourceSemantics.ExactEvalFn.of_evalFn_ptrEqFree (world_prepare_genericPtrEqFree_of_check hfree) ev

/-! ### 1.2 Exact World-Forward Subsumption (`WorldFwdSubExact`) & Relational Transport -/

/-- Exact-address counterpart of `SourceForward.BoundFnFwdSpec`: any `EvalFn` execution of a
bound function `nm` in `wOrig` on `HeapValRel`-related arguments constructively produces a
genuine `SourceSemantics.ExactEvalFn` derivation in `wRun`, extending `h2` monotonically and
preserving `HeapValRel`. Supports BOTH Square 5 precompiles AND `PtrEqReflect` wrappers
(`ptrEqFree = false`). -/
def BoundFnFwdSpecExact (wOrig wRun : World F) (nm : String) : Prop :=
  ∀ (args1 args2 : List (SourceValue F)) (h1 h1' h2 : Heap F) (r1 : SourceValue F),
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    EvalFn wOrig nm args1 h1 r1 h1' →
    ∃ (r2 : SourceValue F) (h2' : Heap F),
      Heap.Extends h2 h2' ∧
      HeapValRel h1' h2' r1 r2 ∧
      SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2'

/-- Exact-address counterpart of `SourceForward.WorldFwdSub`:
1. Hint typing, global constant declarations, and constant depth are preserved monotonically.
2. Every non-bound callable (`isBoundSymbol boundNames nm = false`) prepares identically up to
   `HeapValRel` AND its body is `genericPtrEqFree`.
3. Every bound callable (`isBoundSymbol boundNames nm = true`) satisfies `BoundFnFwdSpecExact`
   (and may freely execute `.builtin .ptrEq` in `wRun`!). -/
structure WorldFwdSubExact (wOrig wRun : World F) (boundNames : List String) : Prop where
  typed_mono : ∀ t c, wOrig.typed t c = true → wRun.typed t c = true
  constant_mono : ∀ nm t pat, wOrig.constant nm t = .ok pat → wRun.constant nm t = .ok pat
  constDepth_le : wOrig.constDepth ≤ wRun.constDepth
  prepare_unbound_rel : ∀ nm h1 h2 args1 args2 types locals1 body,
    isBoundSymbol boundNames nm = false →
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    wOrig.prepare nm args1 = .ok (types, locals1, body) →
    body.genericPtrEqFree = true ∧
    ∃ locals2,
      EnvRel h1 h2 locals1 locals2 ∧
      wRun.prepare nm args2 = .ok (types, locals2, body)
  boundSpec : ∀ nm, isBoundSymbol boundNames nm = true → BoundFnFwdSpecExact wOrig wRun nm

omit [Field F] [DecidableEq F] in
/-- Symmetry of `HeapValRel` (needed to deduce `HeapValueEq h1` from shared right-hand pointers). -/
theorem heapValRel_symm {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) : HeapValRel h2 h1 v2 v1 := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (HeapValRel h2 h1) ys xs) with
  | field x => exact .field x
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr h1At h2At ht1 ht2 _ ih => exact .ptr h2At h1At ht2 ht1 ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [Field F] [DecidableEq F] in
/-- Two values in `h1` related by `HeapValRel` to the SAME value in `h2` are `HeapValueEq h1`. -/
theorem heapValRel_heapValueEq_of_same_right {h1 h2 : Heap F} {v1 v1' v2 : SourceValue F}
    (hr1 : HeapValRel h1 h2 v1 v2) (hr2 : HeapValRel h1 h2 v1' v2) :
    HeapValueEq h1 v1 v1' :=
  HeapValRel.heapValueEq_of_same_left (heapValRel_symm hr1) (heapValRel_symm hr2)

/-! #### Compact Relational Step Lemmas (Reusing `SourceForward.evalFnN_worldFwdSub_rel`) -/

private def singleExprWorld (types : Types) (e : Generic.Expr F) : World F where
  prepare _ args :=
    .ok (types, ((List.range args.length).map entryParamName).zip args, e)
  typed _ _ := false
  constant _ _ := .error (.unboundVariable "")
  constDepth := 0

private theorem worldFwdSub_singleExprWorld (types : Types) (e : Generic.Expr F) :
    WorldFwdSub (singleExprWorld (F := F) types e) (singleExprWorld (F := F) types e) [] where
  typed_mono := fun _ _ h => h
  constant_mono := fun _ _ _ h => h
  constDepth_le := Nat.le_refl _
  prepare_unbound := fun _ _ _ _ _ _ h => h
  prepare_unbound_rel := by
    intro nm h1 h2 args1 args2 ts loc1 body _ hArgs hp
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    refine ⟨((List.range args2.length).map entryParamName).zip args2, ?_, rfl⟩
    rw [hArgs.length_eq]
    exact EnvRel.zip hArgs
  boundSpec := fun _ h => by simp [isBoundSymbol_nil] at h

omit [Field F] [DecidableEq F] in
private theorem find?_zip_nodup {α : Type} {ks : List String} {vs : List α}
    (hnd : ks.Nodup) {k : String} {v : α} (hmem : (k, v) ∈ ks.zip vs) :
    (ks.zip vs).find? (·.1 == k) = some (k, v) := by
  induction ks generalizing vs with
  | nil => simp at hmem
  | cons a rest ih =>
    cases vs with
    | nil => simp at hmem
    | cons b vrest =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      simp only [List.zip_cons_cons, List.find?]
      rcases hmem with ⟨rfl, rfl⟩ | htl
      · simp
      · have hne : a ≠ k := fun heq => hnd.1 (heq ▸ (List.of_mem_zip htl).1)
        have hbf : (a == k) = false := beq_false_of_ne hne
        simp only [hbf]
        exact ih hnd.2 htl

private theorem nodup_map_entryParamName (n : Nat) :
    ((List.range n).map entryParamName).Nodup :=
  (List.nodup_range).map fun _ _ h => entryParamName_inj h

private theorem evalArgsN_entryVars {w : World F} {d : Nat} {types : Types} {h : Heap F}
    (args : List (SourceValue F)) :
    EvalArgsN w d types (((List.range args.length).map entryParamName).zip args)
      ((List.range args.length).map fun i => Generic.Expr.var (α := F) (entryParamName i)) h args h := by
  set loc := ((List.range args.length).map entryParamName).zip args
  have hnd := nodup_map_entryParamName args.length
  have hrec : ∀ (m k : Nat), k + m = args.length →
      EvalArgsN w d types loc
        (((List.range m).map fun j => k + j).map
          fun i => Generic.Expr.var (α := F) (entryParamName i)) h (args.drop k) h := by
    intro m; induction m with
    | zero =>
      intro k hkm
      have hge : args.length ≤ k := by omega
      simp [List.drop_eq_nil_of_le hge]
      exact .nil
    | succ m ih =>
      intro k hkm
      have hlt : k < args.length := by omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.drop_eq_getElem_cons hlt]
      have hmem : (entryParamName k, args[k]) ∈ loc := by
        have hget : loc[k]'(by simp [loc]; omega) = (entryParamName k, args[k]) := by simp [loc]
        rw [← hget]
        exact List.getElem_mem (by simp [loc]; omega)
      refine .cons (.var (find?_zip_nodup hnd hmem)) ?_
      have hmap :
          (List.map (fun i => Generic.Expr.var (α := F) (entryParamName i))
            (List.map (fun j => k + j) (List.map Nat.succ (List.range m)))) =
          (List.map (fun i => Generic.Expr.var (α := F) (entryParamName i))
            (List.map (fun j => (k + 1) + j) (List.range m))) := by
        simp only [List.map_map]; congr 1; funext j; simp only [Function.comp_def]; congr 2; omega
      rw [hmap]
      exact ih (k + 1) (by omega)
  simpa using hrec args.length 0 (by omega)

private theorem evalArgsN_entryVars_inv {w : World F} {d : Nat} {types : Types}
    {args vs : List (SourceValue F)} {h h' : Heap F}
    (ev : EvalArgsN w d types (((List.range args.length).map entryParamName).zip args)
      ((List.range args.length).map fun i => Generic.Expr.var (α := F) (entryParamName i)) h vs h') :
    vs = args ∧ h' = h := by
  set loc := ((List.range args.length).map entryParamName).zip args
  have hnd := nodup_map_entryParamName args.length
  have hrec : ∀ (m k : Nat), k + m = args.length → ∀ {vs h h'},
      EvalArgsN w d types loc
        (((List.range m).map fun j => k + j).map
          fun i => Generic.Expr.var (α := F) (entryParamName i)) h vs h' →
      vs = args.drop k ∧ h' = h := by
    intro m; induction m with
    | zero =>
      intro k hkm vs h h' hev
      cases hev
      exact ⟨(List.drop_eq_nil_of_le (by omega)).symm, rfl⟩
    | succ m ih =>
      intro k hkm vs h h' hev
      have hlt : k < args.length := by omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons] at hev
      cases hev with
      | cons hhd htl =>
        cases hhd with
        | var hf =>
          have hmem : (entryParamName k, args[k]) ∈ loc := by
            have hget : loc[k]'(by simp [loc]; omega) = (entryParamName k, args[k]) := by simp [loc]
            rw [← hget]
            exact List.getElem_mem (by simp [loc]; omega)
          have hf' := find?_zip_nodup hnd hmem
          simp only [Nat.add_zero] at hf
          rw [hf'] at hf
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hf
          subst hf
          have hmap :
              (List.map (fun i => Generic.Expr.var (α := F) (entryParamName i))
                (List.map (fun j => k + j) (List.map Nat.succ (List.range m)))) =
              (List.map (fun i => Generic.Expr.var (α := F) (entryParamName i))
                (List.map (fun j => (k + 1) + j) (List.range m))) := by
            simp only [List.map_map]; congr 1; funext j; simp only [Function.comp_def]; congr 2; omega
          rw [hmap] at htl
          obtain ⟨hvs, hh⟩ := ih (k + 1) (by omega) htl
          rw [List.drop_eq_getElem_cons hlt, hvs]
          exact ⟨rfl, hh⟩
  have ev' : EvalArgsN w d types loc
      (((List.range args.length).map fun j => 0 + j).map
        fun i => Generic.Expr.var (α := F) (entryParamName i)) h vs h' := by
    simpa using ev
  simpa using hrec args.length 0 (by omega) ev'

private theorem evalArgsExitN_var_false {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {h h' : Heap F} {t : ExitTarget} {r : SourceValue F} :
    ∀ {ks : List String},
      EvalArgsExitN w d types loc (ks.map Generic.Expr.var) h t r h' → False
  | [], ev => by cases ev
  | _ :: _, .head ev => by cases ev
  | _ :: _, .tail _ tl => evalArgsExitN_var_false tl

omit [Field F] [DecidableEq F] in
private theorem loadValue_rel_exact {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) (hld : loadValue h1 v1 = .ok r1) :
    ∃ r2, loadValue h2 v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hr with
  | field _ | tuple _ | construct _ => simp [loadValue, throw, throwThe, MonadExceptOf.throw] at hld
  | ptr h1At h2At ht1 ht2 hval =>
    simp only [loadValue, h1At, ht1, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at hld
    subst hld
    exact ⟨_, by simp [loadValue, h2At, ht2], hval⟩

private theorem projectValue_rel_exact {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F} {idx : Nat}
    (hr : HeapValRel h1 h2 v1 v2) (hp : projectValue v1 idx = .ok r1) :
    ∃ r2, projectValue v2 idx = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  have ev1 : EvalFnN (singleExprWorld [] (.project (.var (entryParamName 0)) idx)) 0 "p" [v1] h1 r1 h1 :=
    .intro rfl (.project (.var (by simp)) hp)
  obtain ⟨_, r2, h2', _, hRel, ev2⟩ :=
    evalFnN_worldFwdSub_rel (worldFwdSub_singleExprWorld [] (.project (.var (entryParamName 0)) idx))
      0 (.cons hr .nil) ev1
  cases ev2 with
  | intro hprep hbody =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hbody with
    | project evx hp2 =>
      cases evx with
      | var hf =>
        simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil,
          List.zip_cons_cons, List.zip_nil_right, List.find?, beq_self_eq_true,
          Option.some.injEq, Prod.mk.injEq, true_and] at hf
        subst hf
        exact ⟨r2, hp2, hRel⟩
  | returned hprep hexit =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hexit with | fromProject hx => cases hx

private theorem sliceValue_rel_exact {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    {start : Nat} {stop : Option Nat}
    (hr : HeapValRel h1 h2 v1 v2) (hs : sliceValue v1 start stop = .ok r1) :
    ∃ r2, sliceValue v2 start stop = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  have ev1 : EvalFnN (singleExprWorld [] (.slice (.var (entryParamName 0)) start stop)) 0 "s" [v1] h1 r1 h1 :=
    .intro rfl (.slice (.var (by simp)) hs)
  obtain ⟨_, r2, h2', _, hRel, ev2⟩ :=
    evalFnN_worldFwdSub_rel (worldFwdSub_singleExprWorld [] (.slice (.var (entryParamName 0)) start stop))
      0 (.cons hr .nil) ev1
  cases ev2 with
  | intro hprep hbody =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hbody with
    | slice evx hs2 =>
      cases evx with
      | var hf =>
        simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil,
          List.zip_cons_cons, List.zip_nil_right, List.find?, beq_self_eq_true,
          Option.some.injEq, Prod.mk.injEq, true_and] at hf
        subst hf
        exact ⟨r2, hs2, hRel⟩
  | returned hprep hexit =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hexit with | fromSlice hx => cases hx

private theorem memberValue_rel_exact {h1 h2 : Heap F} {types : Types} {field : FieldRef}
    {v1 v2 r1 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) (hm : memberValue types field v1 = .ok r1) :
    ∃ r2, memberValue types field v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  have ev1 : EvalFnN (singleExprWorld types (.member (.var (entryParamName 0)) field)) 0 "m" [v1] h1 r1 h1 :=
    .intro rfl (.member (.var (by simp)) hm)
  obtain ⟨_, r2, h2', _, hRel, ev2⟩ :=
    evalFnN_worldFwdSub_rel (worldFwdSub_singleExprWorld types (.member (.var (entryParamName 0)) field))
      0 (.cons hr .nil) ev1
  cases ev2 with
  | intro hprep hbody =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hbody with
    | member evx hm2 =>
      cases evx with
      | var hf =>
        simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil,
          List.zip_cons_cons, List.zip_nil_right, List.find?, beq_self_eq_true,
          Option.some.injEq, Prod.mk.injEq, true_and] at hf
        subst hf
        exact ⟨r2, hm2, hRel⟩
  | returned hprep hexit =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hexit with | fromMember hx => cases hx

private theorem updateValue_rel_exact {h1 h2 : Heap F} {types : Types}
    {paths : List UpdatePath} {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2)
    (hu : Update.value types paths vs1 = .ok r1) :
    ∃ r2, Update.value types paths vs2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  have ev1 : EvalFnN (singleExprWorld types
      (.update paths ((List.range vs1.length).map fun i => Generic.Expr.var (entryParamName i))))
      0 "u" vs1 h1 r1 h1 :=
    .intro rfl (.update (evalArgsN_entryVars vs1) hu)
  obtain ⟨_, r2, h2', _, hRel, ev2⟩ :=
    evalFnN_worldFwdSub_rel (worldFwdSub_singleExprWorld types
      (.update paths ((List.range vs1.length).map fun i => Generic.Expr.var (entryParamName i))))
      0 hvs ev1
  cases ev2 with
  | intro hprep hbody =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hbody with
    | update evArgs hu2 =>
      rw [hvs.length_eq] at evArgs
      obtain ⟨rfl, rfl⟩ := evalArgsN_entryVars_inv evArgs
      exact ⟨r2, hu2, hRel⟩
  | returned hprep hexit =>
    simp only [singleExprWorld, Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    cases hexit with
    | fromUpdate hax =>
      have hmap :
          ((List.range vs1.length).map fun i => Generic.Expr.var (α := F) (entryParamName i)) =
          ((List.range vs1.length).map entryParamName).map Generic.Expr.var := by
        simp [List.map_map, Function.comp_def]
      rw [hmap] at hax
      exact False.elim (evalArgsExitN_var_false hax)

omit [Field F] [DecidableEq F] in
private theorem recordHead_order_rel_exact {α : Type} {R : α → α → Prop}
    (head : RecordHead) {xs ys : List α} {fb1 fb2 : α}
    (hxy : List.Forall₂ R xs ys) (hfb : R fb1 fb2) :
    List.Forall₂ R (head.order xs fb1) (head.order ys fb2) := by
  unfold RecordHead.order
  rw [hxy.length_eq]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi1 hi2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  cases hslot : (head.positions ys.length)[i]'(by simpa using hi1) with
  | none => exact hfb
  | some idx =>
    by_cases hlt : idx < xs.length
    · have hltY : idx < ys.length := hxy.length_eq ▸ hlt
      have h1 : xs[idx]? = some xs[idx] := List.getElem?_eq_getElem hlt
      have h2 : ys[idx]? = some ys[idx] := List.getElem?_eq_getElem hltY
      simpa [h1, h2] using (List.forall₂_iff_get.mp hxy).2 idx hlt hltY
    · have hltY : ¬ idx < ys.length := by rw [← hxy.length_eq]; exact hlt
      have h1 : xs[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      have h2 : ys[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hltY)
      simpa [h1, h2] using hfb

omit [Field F] [DecidableEq F] in
private theorem reorderBindings_rel_exact {h1 h2 : Heap F}
    {bs1 bs2 : Environment F Nat} (hbs : EnvRel h1 h2 bs1 bs2) :
    ∀ {names : List String} {positions : List Nat} {ord1 : Environment F Nat},
      reorderBindings names positions bs1 = some ord1 →
      ∃ ord2, reorderBindings names positions bs2 = some ord2 ∧ EnvRel h1 h2 ord1 ord2
  | [], [], _, h => by
    simp only [reorderBindings, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _, h => by simp [reorderBindings] at h
  | _ :: _, [], _, h => by simp [reorderBindings] at h
  | nm :: nms, idx :: idxs, ord1, h => by
    simp only [reorderBindings, bind, Option.bind, pure] at h ⊢
    cases hget1 : bs1[idx]? with
    | none => rw [hget1] at h; cases h
    | some p1 =>
      rw [hget1] at h; dsimp only at h
      have hlt : idx < bs1.length := (List.getElem?_eq_some_iff.mp hget1).1
      have hlt2 : idx < bs2.length := hbs.length_eq ▸ hlt
      have hget2 : bs2[idx]? = some bs2[idx] := List.getElem?_eq_getElem hlt2
      have hpair := (List.forall₂_iff_get.mp hbs).2 idx hlt hlt2
      simp only [List.get_eq_getElem] at hpair
      rw [(List.getElem?_eq_some_iff.mp hget1).2] at hpair
      rw [hget2]; dsimp only
      cases hrec : reorderBindings nms idxs bs1 with
      | none => rw [hrec] at h; cases h
      | some rest1 =>
        rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨rest2, hrec2, hrelRest⟩ := reorderBindings_rel_exact hbs hrec
        rw [hrec2]
        exact ⟨(nm, bs2[idx].2) :: rest2, rfl, .cons ⟨rfl, hpair.2⟩ hrelRest⟩

omit [Field F] [DecidableEq F] in
private theorem matchListWith_rel_exact {α : Type} {h1 h2 : Heap F}
    {f1 f2 : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a v1 v2 o1, HeapValRel h1 h2 v1 v2 → f1 a v1 = .ok o1 →
      match o1 with
      | none => f2 a v2 = .ok none
      | some bs1 => ∃ bs2, f2 a v2 = .ok (some bs2) ∧ EnvRel h1 h2 bs1 bs2) :
    ∀ {ps : List α} {vs1 vs2 : List (SourceValue F)} {o1 : Option (Environment F Nat)},
      List.Forall₂ (HeapValRel h1 h2) vs1 vs2 →
      matchListWith f1 ps vs1 = .ok o1 →
      match o1 with
      | none => matchListWith f2 ps vs2 = .ok none
      | some bs1 => ∃ bs2, matchListWith f2 ps vs2 = .ok (some bs2) ∧ EnvRel h1 h2 bs1 bs2
  | [], [], [], _, .nil, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _ :: _, _, .cons _ _, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | _ :: _, [], [], _, .nil, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | p :: ps, v1 :: vs1, v2 :: vs2, o1, .cons hhd htl, h => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hm1 : f1 p v1 with
    | error e => rw [hm1] at h; cases h
    | ok om1 =>
      rw [hm1] at h
      have hstep := hf p v1 v2 om1 hhd hm1
      cases om1 with
      | none => simp only [Except.ok.injEq] at h; subst h; simp [hstep]
      | some b1 =>
        obtain ⟨b2, hm2, hrelB⟩ := hstep
        rw [hm2]; dsimp only at h ⊢
        cases hrest1 : matchListWith f1 ps vs1 with
        | error e => rw [hrest1] at h; cases h
        | ok or1 =>
          rw [hrest1] at h
          have hstepR := matchListWith_rel_exact hf htl hrest1
          cases or1 with
          | none => simp only [Except.ok.injEq] at h; subst h; simp [hstepR]
          | some r1 =>
            obtain ⟨r2, hrest2, hrelR⟩ := hstepR
            simp only [Except.ok.injEq] at h; subst h
            exact ⟨b2 ++ r2, by simp [hrest2], EnvRel.append hrelB hrelR⟩

omit [Field F] in
private theorem matchPatternWith_rel_exact
    {c1 c2 : String → Generic.Ty → Except EvalError (Generic.Pattern F)}
    (hc : ∀ nm t p, c1 nm t = .ok p → c2 nm t = .ok p) {h1 h2 : Heap F} :
    ∀ {d1 d2 : Nat} {types : Types}
      {pat : Generic.Pattern F} {v1 v2 : SourceValue F}
      {o1 : Option (Environment F Nat)},
      d1 ≤ d2 → HeapValRel h1 h2 v1 v2 →
      matchPatternWith c1 d1 types h1 pat v1 = .ok o1 →
      match o1 with
      | none => matchPatternWith c2 d2 types h2 pat v2 = .ok none
      | some bs1 => ∃ bs2, matchPatternWith c2 d2 types h2 pat v2 = .ok (some bs2) ∧ EnvRel h1 h2 bs1 bs2
  | _, _, _, .literal x, _, _, _, _, hvr, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h
    cases hvr with
    | field y =>
      by_cases hxy : x = y
      · subst hxy; simp only [Aiur.Pattern.bindings, ↓reduceIte] at h; subst h
        exact ⟨[], by simp [matchPatternWith, Aiur.Pattern.bindings], .nil⟩
      · simp only [Aiur.Pattern.bindings, hxy, ↓reduceIte] at h; subst h
        simp [matchPatternWith, Aiur.Pattern.bindings, hxy]
    | tuple _ | construct _ | ptr _ _ _ _ _ =>
      simp only [Aiur.Pattern.bindings] at h; subst h; simp [matchPatternWith, Aiur.Pattern.bindings]
  | _, _, _, .wildcard, _, _, _, _, _, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], by simp [matchPatternWith, pure, Except.pure], .nil⟩
  | _, _, _, .bind nm, _, v2, _, _, hvr, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[(nm, v2)], by simp [matchPatternWith, pure, Except.pure], .cons ⟨rfl, hvr⟩ .nil⟩
  | d1, d2, types, .global nm ann, v1, v2, o1, hd, hvr, h => by
    cases ann with
    | none => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at h
    | some ty =>
      cases d1 with
      | zero => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at h
      | succ d1' =>
        cases d2 with
        | zero => omega
        | succ d2' =>
          simp only [matchPatternWith, bind, Except.bind] at h ⊢
          cases hlu : c1 nm (ty.subst types) with
          | error e => rw [hlu] at h; cases h
          | ok body =>
            rw [hlu] at h; dsimp only at h
            rw [hc nm (ty.subst types) body hlu]; dsimp only
            exact matchPatternWith_rel_exact hc (Nat.le_of_succ_le_succ hd) hvr h
  | d1, d2, types, .orElse left right layout, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at h ⊢
    cases hl : matchPatternWith c1 d1 types h1 left v1 with
    | error e => rw [hl] at h; cases h
    | ok ol =>
      rw [hl] at h; dsimp only at h
      have hstepl := matchPatternWith_rel_exact hc hd hvr hl
      cases ol with
      | some bs1 =>
        obtain ⟨bs2, hl2, hrelL⟩ := hstepl
        rw [hl2]; dsimp only at h ⊢
        cases hord1 : reorderBindings layout.names (List.range layout.names.length) bs1 with
        | none => rw [hord1] at h; cases h
        | some ord1 =>
          rw [hord1] at h; simp only [Except.ok.injEq] at h; subst h
          obtain ⟨ord2, hord2, hrelO⟩ := reorderBindings_rel_exact hrelL hord1
          exact ⟨ord2, by simp [hord2], hrelO⟩
      | none =>
        rw [hstepl]; dsimp only at h ⊢
        cases hr : matchPatternWith c1 d1 types h1 right v1 with
        | error e => rw [hr] at h; cases h
        | ok or1 =>
          rw [hr] at h; dsimp only at h
          have hstepr := matchPatternWith_rel_exact hc hd hvr hr
          cases or1 with
          | none => rw [hstepr]; simp only [Except.ok.injEq] at h; subst h; rfl
          | some bs1 =>
            obtain ⟨bs2, hr2, hrelR⟩ := hstepr
            rw [hr2]; dsimp only at h ⊢
            cases hord1 : reorderBindings layout.names layout.rightOrder bs1 with
            | none => rw [hord1] at h; cases h
            | some ord1 =>
              rw [hord1] at h; simp only [Except.ok.injEq] at h; subst h
              obtain ⟨ord2, hord2, hrelO⟩ := reorderBindings_rel_exact hrelR hord1
              exact ⟨ord2, by simp [hord2], hrelO⟩
  | d1, d2, types, .load pat, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind] at h ⊢
    cases hld1 : loadValue h1 v1 with
    | error e => rw [hld1] at h; cases h
    | ok u1 =>
      rw [hld1] at h; dsimp only at h
      obtain ⟨u2, hld2, hru⟩ := loadValue_rel_exact hvr hld1
      rw [hld2]; dsimp only
      exact matchPatternWith_rel_exact hc hd hru h
  | d1, d2, types, .tuple ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_exact
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_exact hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .array ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_exact
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_exact hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .repeat pat n, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (xs.length != n) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_exact (fun _ u1 u2 o' hu ha => matchPatternWith_rel_exact hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .record head ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases h1 : (nm != constructorName types head.type || ct != structConstructor) = true
      · simp only [h1, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : ((head.order (ps.attach.map some) none).length != xs.length) = true
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at h; subst h; rw [← hlen]; simp only [h2, ↓reduceIte]
        · rw [← hlen]; simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine matchListWith_rel_exact ?_ items h
          intro child u1 u2 o' hu ha
          cases child with
          | none => simp only [Except.ok.injEq] at ha; subst ha; exact ⟨[], rfl, .nil⟩
          | some sub => exact matchPatternWith_rel_exact hc hd hu ha
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .construct t c ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (nm != constructorName types t || ct != c || ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_exact
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_exact hc hd hu ha) items h
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .constructAs params t c ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (nm != constructorName types t || ct != c || ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_exact
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_exact hc hd hu ha) items h
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
termination_by d1 _ _ pat _ _ _ => (d1, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  all_goals try have := List.sizeOf_lt_of_mem a.property
  all_goals try have := List.sizeOf_lt_of_mem sub.property
  all_goals omega

omit [Field F] in
private theorem selectArm_rel_exact {w1 w2 : World F}
    (hc : ∀ nm t p, w1.constant nm t = .ok p → w2.constant nm t = .ok p)
    (hd : w1.constDepth ≤ w2.constDepth)
    {h1 h2 : Heap F} {types : Types} {v1 v2 : SourceValue F}
    (hvr : HeapValRel h1 h2 v1 v2)
    {arms : List (Generic.Pattern F × Generic.Expr F)}
    {bs1 : Environment F Nat} {body : Generic.Expr F}
    (hs : SourceSemantics.selectArm w1 types h1 v1 arms = .ok (some (bs1, body))) :
    ∃ bs2, SourceSemantics.selectArm w2 types h2 v2 arms = .ok (some (bs2, body)) ∧
      EnvRel h1 h2 bs1 bs2 := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hs
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure] at hs ⊢
    cases hm1 : w1.matchPattern types h1 pat v1 with
    | error e => rw [hm1] at hs; cases hs
    | ok om1 =>
      rw [hm1] at hs; dsimp only at hs
      have hstep := matchPatternWith_rel_exact hc hd hvr hm1
      cases om1 with
      | some b1 =>
        obtain ⟨b2, hm2, hrelB⟩ := hstep
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hm2' : w2.matchPattern types h2 pat v2 = .ok (some b2) := hm2
        rw [hm2']
        exact ⟨b2, rfl, hrelB⟩
      | none =>
        have hm2' : w2.matchPattern types h2 pat v2 = .ok none := hstep
        rw [hm2']; dsimp only
        exact ih hs

private theorem builtin_rel_exact {h1 h2 : Heap F} {op : Generic.Builtin}
    (hnotPtr : op ≠ .ptrEq)
    {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2)
    (hop : Generic.Builtin.eval h1 op vs1 r1) :
    ∃ r2, Generic.Builtin.evalExact h2 op vs2 r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases op with
  | ptrEq => exact absurd rfl hnotPtr
  | ascribe t =>
    dsimp only [Generic.Builtin.eval, Generic.Builtin.evalExact] at hop ⊢
    cases hvs with
    | nil => simp [Generic.Builtin.apply] at hop
    | cons h1' htl =>
      cases htl with
      | nil =>
        simp only [Generic.Builtin.apply, Except.ok.injEq] at hop; subst hop
        exact ⟨_, rfl, h1'⟩
      | cons _ _ => simp [Generic.Builtin.apply] at hop
  | debug l =>
    dsimp only [Generic.Builtin.eval, Generic.Builtin.evalExact] at hop ⊢
    simp only [Generic.Builtin.apply, Except.ok.injEq] at hop; subst hop
    exact ⟨.tuple [], rfl, .tuple .nil⟩
  | assertEq a =>
    dsimp only [Generic.Builtin.eval, Generic.Builtin.evalExact] at hop ⊢
    cases hvs with
    | nil => simp [Generic.Builtin.apply] at hop
    | cons h1' htl =>
      cases htl with
      | nil => simp [Generic.Builtin.apply] at hop
      | cons h2' htl2 =>
        cases htl2 with
        | cons _ _ => simp [Generic.Builtin.apply] at hop
        | nil =>
          simp only [Generic.Builtin.apply] at hop ⊢
          obtain ⟨hpf, heq, rfl⟩ := evalAssertEq_ok.mp hop
          have e1 := h1'.eq_of_pointerFree hpf
          have e2 := h2'.eq_of_pointerFree (heq ▸ hpf)
          rw [← e1, ← e2]
          exact ⟨.tuple [], evalAssertEq_ok.mpr ⟨hpf, heq, rfl⟩, .tuple .nil⟩

/-! #### Core Shared Mutual Transport Induction (`EvalExprN` on `ptr_eq`-free Expr → `ExactEvalExpr`) -/

mutual

private theorem evalExprN_exact_rel_aux {wOrig wRun : World F}
    (htyped : ∀ t c, wOrig.typed t c = true → wRun.typed t c = true)
    (hconst : ∀ nm t pat, wOrig.constant nm t = .ok pat → wRun.constant nm t = .ok pat)
    (hdepth : wOrig.constDepth ≤ wRun.constDepth)
    (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 r1},
      e.genericPtrEqFree = true →
      EnvRel h1 h2 loc1 loc2 →
      EvalExprN wOrig d types loc1 e h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalExpr wRun types loc2 e h2 r2 h2'
  | _, _, _, _, _, _, _, _, _, _, .literal =>
    ⟨.field _, _, Heap.Extends.refl _, .field _, .literal⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .var hf => by
    obtain ⟨v2, hf2, hvr⟩ := hEnv.find? hf
    exact ⟨v2, _, Heap.Extends.refl _, hvr, .var hf2⟩
  | _, _, _, _, _, _, _, _, _, _, .global hlu hi hv => by
    obtain ⟨r2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (genericPtrEqFree_toExpr _ hi) .nil hv
    exact ⟨r2, h2', ext2, hvr, .global (hconst _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .tuple xs => by
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨.tuple vs2, h2', ext2, .tuple hvs, .tuple ev2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .array xs => by
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨.tuple vs2, h2', ext2, .tuple hvs, .array ev2⟩
  | _, _, _, .repeat _ len, _, h1', _, _, hFree, hEnv, .repeat (value := v1) x => by
    obtain ⟨v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv x
    have hrep : ∀ n, List.Forall₂ (HeapValRel h1' h2') (List.replicate n v1) (List.replicate n v2) := by
      intro n
      induction n with
      | zero => exact .nil
      | succ _ ih => exact .cons hvr ih
    exact ⟨.tuple (List.replicate len v2), h2', ext2, .tuple (hrep len), .repeat ev2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .index x hp => by
    obtain ⟨v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_exact hvr hp
    exact ⟨r2, h2', ext2, hrr, .index ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .slice x hs => by
    obtain ⟨v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv x
    obtain ⟨r2, hs2, hrr⟩ := sliceValue_rel_exact hvr hs
    exact ⟨r2, h2', ext2, hrr, .slice ev2 hs2⟩
  | _, _, _, .builtin op operands, _, _, _, _, hFree, hEnv, .builtin xs ha => by
    have hne : op ≠ .ptrEq := by
      intro h; subst h; simp [Generic.Expr.genericPtrEqFree] at hFree
    have hArgsFree : operands.all Generic.Expr.genericPtrEqFree = true := by
      cases op <;> simp_all [Generic.Expr.genericPtrEqFree]
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (List.all_eq_true.mp hArgsFree) hEnv xs
    obtain ⟨r2, ha2, hrr⟩ := builtin_rel_exact hne hvs ha
    exact ⟨r2, h2', ext2, hrr, .builtin ev2 ha2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .update xs hu => by
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    obtain ⟨r2, hu2, hrr⟩ := updateValue_rel_exact hvs hu
    exact ⟨r2, h2', ext2, hrr, .update ev2 hu2⟩
  | _, _, _, .record head _, _, _, _, _, hFree, hEnv, .record xs => by
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨_, h2', ext2, .construct (recordHead_order_rel_exact head hvs (.tuple .nil)), .record ev2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .member x hm => by
    obtain ⟨v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv x
    obtain ⟨r2, hm2, hrr⟩ := memberValue_rel_exact hvr hm
    exact ⟨r2, h2', ext2, hrr, .member ev2 hm2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .construct xs => by
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨_, h2', ext2, .construct hvs, .construct ev2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .constructAs xs => by
    obtain ⟨vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨_, h2', ext2, .construct hvs, .constructAs ev2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .project x hp => by
    obtain ⟨v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_exact hvr hp
    exact ⟨r2, h2', ext2, hrr, .project ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .letValue hv hm hb => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv hv
    obtain ⟨bs2, hmRun, hbsRel⟩ := matchPatternWith_rel_exact hconst hdepth hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨r2, h2', ext23, hrr, evB2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.2 hEnvM hb
    exact ⟨r2, h2', ext12.trans ext23, hrr, .letValue evV2 hmRun evB2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .store (input := inp1) (middle := hm1) hv => by
    obtain ⟨inp2, hm2, ext2, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv hv
    have hty := hvr.type_eq
    have h1At : (hm1 ++ [inp1])[hm1.length]? = some inp1 := by simp
    have h2At : (hm2 ++ [inp2])[hm2.length]? = some inp2 := by simp
    have hvr' := hvr.mono (Heap.Extends.snoc hm1 inp1) (Heap.Extends.snoc hm2 inp2)
    refine ⟨.ptr inp2.type hm2.length, hm2 ++ [inp2], ext2.trans (Heap.Extends.snoc hm2 inp2), ?_, .store evV2⟩
    rw [← hty]
    exact .ptr h1At h2At rfl hty.symm hvr'
  | _, _, _, _, _, _, _, _, hFree, hEnv, .load hv hl => by
    obtain ⟨p2, h2', ext2, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv hv
    obtain ⟨r2, hl2, hrr⟩ := loadValue_rel_exact hvr hl
    exact ⟨r2, h2', ext2, hrr, .load evV2 hl2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .hint (witness := wit) hk ht => by
    obtain ⟨_, h2', ext2, _, evK2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv hk
    exact ⟨wit.toValue, h2', ext2, HeapValRel.ofConstant wit, .hint evK2 (htyped _ _ ht)⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .neg hv hop => by
    obtain ⟨v2, h2', ext2, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv hv
    cases hvr with
    | field x =>
      simp only [evalNeg, Except.ok.injEq] at hop; subst hop
      exact ⟨.field (-x), h2', ext2, .field (-x), .neg evV2 rfl⟩
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalNeg] at hop
  | _, _, _, .binary op _ _, _, _, _, r1, hFree, hEnv, .binary hl hr hop => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨x2, hm2, ext12, hrx, evL2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv hl
    obtain ⟨y2, h2', ext23, hry, evR2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.2 (hEnv.mono hl.heap_extends ext12) hr
    cases hrx with
    | field a =>
      cases hry with
      | field b =>
        have hres : ∃ z : F, r1 = .field z := by
          cases op <;> simp [evalBinOp] at hop
          all_goals try (subst hop; exact ⟨_, rfl⟩)
          split at hop
          · cases hop
          · injection hop with e; subst e; exact ⟨_, rfl⟩
        obtain ⟨z, hz⟩ := hres
        rw [hz] at hop ⊢
        exact ⟨.field z, h2', ext12.trans ext23, .field z, .binary evL2 evR2 hop⟩
      | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
  | _, _, _, _, _, _, _, _, hFree, hEnv, .call hlt hargs hcal => by
    obtain ⟨inps2, hm2, ext12, hInps, evA2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv hargs
    obtain ⟨r2, h2', ext23, hrr, evC2⟩ := ihFn _ hlt hInps hcal
    exact ⟨r2, h2', ext12.trans ext23, hrr, .call evA2 evC2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .matchValue hv hs hb => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true, List.all_map, List.all_eq_true,
      Function.comp_def, id_eq] at hFree
    obtain ⟨inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv hv
    obtain ⟨bs2, hsRun, hbsRel⟩ := selectArm_rel_exact hconst hdepth hvr hs
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨r2, h2', ext23, hrr, evB2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (selected_genericPtrEqFree hs hFree.2) hEnvM hb
    exact ⟨r2, h2', ext12.trans ext23, hrr, .matchValue evV2 hsRun evB2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .block hb => by
    obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv hb
    exact ⟨r2, h2', ext2, hrr, .block evB2⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .blockExit hb => by
    obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv hb
    exact ⟨r2, h2', ext2, hrr, .blockExit evB2⟩

private theorem evalArgsN_exact_rel_aux {wOrig wRun : World F}
    (htyped : ∀ t c, wOrig.typed t c = true → wRun.typed t c = true)
    (hconst : ∀ nm t pat, wOrig.constant nm t = .ok pat → wRun.constant nm t = .ok pat)
    (hdepth : wOrig.constDepth ≤ wRun.constDepth)
    (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 vs1},
      (∀ e ∈ es, e.genericPtrEqFree = true) →
      EnvRel h1 h2 loc1 loc2 →
      EvalArgsN wOrig d types loc1 es h1 vs1 h1' →
      ∃ vs2 h2', Heap.Extends h2 h2' ∧ List.Forall₂ (HeapValRel h1' h2') vs1 vs2 ∧
        SourceSemantics.ExactEvalArgs wRun types loc2 es h2 vs2 h2'
  | _, _, _, _, _, _, _, _, _, _, .nil => ⟨[], _, Heap.Extends.refl _, .nil, .nil⟩
  | _, _, _, _, _, _, _, _, hFree, hEnv, .cons hd tl => by
    obtain ⟨v2, hm2, ext12, hvr, evH2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (hFree _ (by simp)) hEnv hd
    obtain ⟨vs2, h2', ext23, hvs, evT2⟩ :=
      evalArgsN_exact_rel_aux htyped hconst hdepth d ihFn
        (fun e he => hFree e (by simp [he])) (hEnv.mono hd.heap_extends ext12) tl
    exact ⟨v2 :: vs2, h2', ext12.trans ext23,
      .cons (hvr.mono tl.heap_extends ext23) hvs, .cons evH2 evT2⟩

private theorem evalExitN_exact_rel_aux {wOrig wRun : World F}
    (htyped : ∀ t c, wOrig.typed t c = true → wRun.typed t c = true)
    (hconst : ∀ nm t pat, wOrig.constant nm t = .ok pat → wRun.constant nm t = .ok pat)
    (hdepth : wOrig.constDepth ≤ wRun.constDepth)
    (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 t r1},
      e.genericPtrEqFree = true →
      EnvRel h1 h2 loc1 loc2 →
      EvalExitN wOrig d types loc1 e h1 t r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalExit wRun types loc2 e h2 t r2 h2'
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .exit v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .exit ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .exitPayload v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .exitPayload ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromBlock hd b => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv b
    exact ⟨r2, h2', ext2, hrr, .fromBlock hd ev2⟩
  | _, _, _, _, _, _, _, _, _, _, _, .fromGlobal hlu hi v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (genericPtrEqFree_toExpr _ hi) .nil v
    exact ⟨r2, h2', ext2, hrr, .fromGlobal (hconst _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromTuple xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromTuple ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromArray xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromArray ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromRepeat v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromRepeat ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromIndex v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromIndex ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromSlice v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromSlice ev2⟩
  | _, _, _, .builtin op _, _, _, _, _, _, hFree, hEnv, .fromBuiltin xs => by
    cases op with
    | ptrEq => simp [Generic.Expr.genericPtrEqFree] at hFree
    | ascribe _ | debug _ | assertEq _ =>
      obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
        evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
      exact ⟨r2, h2', ext2, hrr, .fromBuiltin ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromUpdate xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromUpdate ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromRecord xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromRecord ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromMember v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromMember ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromConstruct xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromConstruct ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromConstructAs xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromConstructAs ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromProject v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromProject ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromLetValue v => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromLetValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .letBody hv hm hb => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv hv
    obtain ⟨bs2, hmRun, hbsRel⟩ := matchPatternWith_rel_exact hconst hdepth hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨r2, h2', ext23, hrr, evB2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn hFree.2 hEnvM hb
    exact ⟨r2, h2', ext12.trans ext23, hrr, .letBody evV2 hmRun evB2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromStore v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromStore ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromLoad v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromLoad ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromHint v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromHint ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromNeg v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa only [Generic.Expr.genericPtrEqFree] using hFree) hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromNeg ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .binaryLeft v => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv v
    exact ⟨r2, h2', ext2, hrr, .binaryLeft ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .binaryRight hl hr => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨_, hm2, ext12, _, evL2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv hl
    obtain ⟨r2, h2', ext23, hrr, evR2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn hFree.2 (hEnv.mono hl.heap_extends ext12) hr
    exact ⟨r2, h2', ext12.trans ext23, hrr, .binaryRight evL2 evR2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromCall xs => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn (by simpa [Generic.Expr.genericPtrEqFree] using hFree) hEnv xs
    exact ⟨r2, h2', ext2, hrr, .fromCall ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .fromMatchValue v => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true] at hFree
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv v
    exact ⟨r2, h2', ext2, hrr, .fromMatchValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .matchBody hv hs hb => by
    simp only [Generic.Expr.genericPtrEqFree, Bool.and_eq_true, List.all_map, List.all_eq_true,
      Function.comp_def, id_eq] at hFree
    obtain ⟨inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn hFree.1 hEnv hv
    obtain ⟨bs2, hsRun, hbsRel⟩ := selectArm_rel_exact hconst hdepth hvr hs
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨r2, h2', ext23, hrr, evB2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (selected_genericPtrEqFree hs hFree.2) hEnvM hb
    exact ⟨r2, h2', ext12.trans ext23, hrr, .matchBody evV2 hsRun evB2⟩

private theorem evalArgsExitN_exact_rel_aux {wOrig wRun : World F}
    (htyped : ∀ t c, wOrig.typed t c = true → wRun.typed t c = true)
    (hconst : ∀ nm t pat, wOrig.constant nm t = .ok pat → wRun.constant nm t = .ok pat)
    (hdepth : wOrig.constDepth ≤ wRun.constDepth)
    (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 t r1},
      (∀ e ∈ es, e.genericPtrEqFree = true) →
      EnvRel h1 h2 loc1 loc2 →
      EvalArgsExitN wOrig d types loc1 es h1 t r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalArgsExit wRun types loc2 es h2 t r2 h2'
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .head v => by
    obtain ⟨r2, h2', ext2, hrr, ev2⟩ :=
      evalExitN_exact_rel_aux htyped hconst hdepth d ihFn (hFree _ (by simp)) hEnv v
    exact ⟨r2, h2', ext2, hrr, .head ev2⟩
  | _, _, _, _, _, _, _, _, _, hFree, hEnv, .tail hd tl => by
    obtain ⟨_, hm2, ext12, _, evH2⟩ :=
      evalExprN_exact_rel_aux htyped hconst hdepth d ihFn (hFree _ (by simp)) hEnv hd
    obtain ⟨r2, h2', ext23, hrr, evT2⟩ :=
      evalArgsExitN_exact_rel_aux htyped hconst hdepth d ihFn
        (fun e he => hFree e (by simp [he])) (hEnv.mono hd.heap_extends ext12) tl
    exact ⟨r2, h2', ext12.trans ext23, hrr, .tail evH2 evT2⟩

end

/-- **Exact-Address World-Forward Transport (`evalFn_worldFwdSubExact`)**:
transports ANY `EvalFn` derivation in `wOrig` across `WorldFwdSubExact wOrig wRun boundNames`
into a genuine `SourceSemantics.ExactEvalFn` derivation in `wRun`, preserving `HeapValRel` up to
heap extension — even when bound functions in `wRun` execute `.builtin .ptrEq`! -/
theorem evalFn_worldFwdSubExact {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSubExact wOrig wRun boundNames)
    {nm : String} {args1 args2 : List (SourceValue F)}
    {h1 h1' h2 : Heap F} {r1 : SourceValue F}
    (hArgs : List.Forall₂ (HeapValRel h1 h2) args1 args2)
    (ev : EvalFn wOrig nm args1 h1 r1 h1') :
    ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
      SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hgo : ∀ (d : Nat) {nm : String} {args1 args2 : List (SourceValue F)}
      {h1 h1' h2 : Heap F} {r1 : SourceValue F},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalFn wRun nm args2 h2 r2 h2' := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro nm args1 args2 h1 h1' h2 r1 hArgs ev
      cases hmem : isBoundSymbol boundNames nm with
      | true => exact sub.boundSpec nm hmem args1 args2 h1 h1' h2 r1 hArgs ev.toEvalFn
      | false =>
        cases ev with
        | intro hp hb =>
          obtain ⟨hFree, loc2, hEnv, hp2⟩ :=
            sub.prepare_unbound_rel nm h1 h2 args1 args2 _ _ _ hmem hArgs hp
          obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
            evalExprN_exact_rel_aux sub.typed_mono sub.constant_mono sub.constDepth_le
              d (fun d' hlt => ih d' hlt) hFree hEnv hb
          exact ⟨r2, h2', ext2, hrr, .intro hp2 evB2⟩
        | returned hp hb =>
          obtain ⟨hFree, loc2, hEnv, hp2⟩ :=
            sub.prepare_unbound_rel nm h1 h2 args1 args2 _ _ _ hmem hArgs hp
          obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
            evalExitN_exact_rel_aux sub.typed_mono sub.constant_mono sub.constDepth_le
              d (fun d' hlt => ih d' hlt) hFree hEnv hb
          exact ⟨r2, h2', ext2, hrr, .returned hp2 evB2⟩
  exact hgo d hArgs evN

/-! ### 1.3 Connecting `LinkPasses.certifiedLinkFns` to `WorldFwdSubExact` -/

/-- Any `SourceForward.BoundFnFwdSpec` targeting a `checkSourcePtrEqFree` world `sRun` lifts
immediately to `BoundFnFwdSpecExact`. -/
theorem boundFnFwdSpecExact_of_ptrEqFree {wOrig : World F} {sRun : Generic.Source F}
    {nm : String} (hRunFree : checkSourcePtrEqFree sRun = true)
    (hspec : BoundFnFwdSpec wOrig sRun.world nm) :
    BoundFnFwdSpecExact wOrig sRun.world nm := by
  intro args1 args2 h1 h1' h2 r1 hArgs ev
  obtain ⟨_, r2, h2', ext2, hRel, evN⟩ := hspec args1 args2 h1 h1' h2 r1 hArgs ev
  exact ⟨r2, h2', ext2, hRel, exactEvalFn_of_evalFn_checkSourcePtrEqFree hRunFree evN.toEvalFn⟩

/-- Build `WorldFwdSubExact` directly from `checkSourcePtrEqFree sOrig = true`,
`LinkedSourceCompat`, `hRunSub`, and `BoundFnFwdSpecExact` for bound functions (ZERO
`ptrEqFree` assumption on `sRun`!). -/
theorem worldFwdSubExact_of_runSub {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName boundFids g.name → g ∈ lpRun.program.functions)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpecExact sOrig.world sRun.world nm) :
    WorldFwdSubExact sOrig.world sRun.world (boundQualifiedNames boundFids) := by
  have hSubBase : WorldFwdSub sOrig.world sRun.world (boundQualifiedNames boundFids) :=
    SourceForward.worldFwdSub_of_runSub hCompat hRunSub (fun nm hnm => by
      intro args1 args2 h1 h1' h2 r1 hArgs ev
      obtain ⟨r2, h2', ext2, hRel, evEx⟩ := hBound nm hnm args1 args2 h1 h1' h2 r1 hArgs ev
      obtain ⟨d2, evN⟩ := EvalFnN.ofEvalFn evEx.toEvalFn
      exact ⟨d2, r2, h2', ext2, hRel, evN⟩)
  refine
    { typed_mono := hSubBase.typed_mono
      constant_mono := hSubBase.constant_mono
      constDepth_le := hSubBase.constDepth_le
      prepare_unbound_rel := fun nm h1 h2 args1 args2 types loc1 body hnb hArgs hp =>
        ⟨world_prepare_genericPtrEqFree_of_check hOrigFree nm args1 types loc1 body hp,
         hSubBase.prepare_unbound_rel nm h1 h2 args1 args2 types loc1 body hnb hArgs hp⟩
      boundSpec := ?_ }
  intro nm hb
  unfold isBoundSymbol at hb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hmem | hinst
  · exact hBound nm hmem
  · cases hof : Instance.ofSymbol nm with
    | error _ => rw [hof] at hinst; cases hinst
    | ok inst =>
      rw [hof] at hinst
      simp only [decide_eq_true_eq] at hinst
      intro args1 args2 h1 h1' h2 r1 hArgs ev
      cases ev with
      | intro hp hbody =>
        obtain ⟨hpInst, hRunP⟩ := hCompat.bound_sym_equiv nm inst args1 _ hof hinst hp
        obtain ⟨r2, h2', ext2, hrr, evRunInst⟩ :=
          hBound inst.name hinst args1 args2 h1 h1' h2 r1 hArgs (.intro hpInst hbody)
        have evRunNm : SourceSemantics.ExactEvalFn sRun.world nm args2 h2 r2 h2' := by
          cases evRunInst with
          | intro hp2 hb2 => exact .intro (hRunP _ _ hp2) hb2
          | returned hp2 hb2 => exact .returned (hRunP _ _ hp2) hb2
        exact ⟨r2, h2', ext2, hrr, evRunNm⟩
      | returned hp hbody =>
        obtain ⟨hpInst, hRunP⟩ := hCompat.bound_sym_equiv nm inst args1 _ hof hinst hp
        obtain ⟨r2, h2', ext2, hrr, evRunInst⟩ :=
          hBound inst.name hinst args1 args2 h1 h1' h2 r1 hArgs (.returned hpInst hbody)
        have evRunNm : SourceSemantics.ExactEvalFn sRun.world nm args2 h2 r2 h2' := by
          cases evRunInst with
          | intro hp2 hb2 => exact .intro (hRunP _ _ hp2) hb2
          | returned hp2 hb2 => exact .returned (hRunP _ _ hp2) hb2
        exact ⟨r2, h2', ext2, hrr, evRunNm⟩

/-- Exact-address 5-pass Square 5 certified linker forward simulation:
transports ANY `EvalFn sOrig.world` into `SourceSemantics.ExactEvalFn sRun.world`, preserving
`HeapValRel` up to heap extension, with ZERO `ptrEqFree` restriction on `sRun`! -/
theorem evalFn_certifiedLinkFns_forward_exact
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpecExact sOrig.world sRun.world nm)
    {nm : String} {args1 args2 : List (SourceValue F)} {h1 h1' h2 : Heap F} {r1 : SourceValue F}
    (hArgs : List.Forall₂ (HeapValRel h1 h2) args1 args2)
    (ev : EvalFn sOrig.world nm args1 h1 r1 h1') :
    ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
      SourceSemantics.ExactEvalFn sRun.world nm args2 h2 r2 h2' :=
  evalFn_worldFwdSubExact
    (worldFwdSubExact_of_runSub hOrigFree hCompat
      (fun g hg hunb => by
        rw [hLinked]
        exact certifiedLinkFns_hRunSub hComp hKern hBytes hCodec hCont g hg hunb)
      hBound)
    hArgs ev

/-! ### 1.4 Exact Semantics of `TypedLower.ptrEqWrapperBody` & Lifting to `PtrEqReflect`-Wrapped Worlds -/

private theorem exactEvalArgs_map_var {world : World F} {locals : Environment F Nat}
    {h : Heap F} :
    ∀ {ks : List String} {ws : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      SourceSemantics.ExactEvalArgs world [] locals (ks.map Generic.Expr.var) h ws h
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | k :: ks, w :: ws, hlen, hloc =>
    .cons (.var (hloc (k, w) (by simp)))
      (exactEvalArgs_map_var (Nat.succ.inj hlen) (fun p hp => hloc p (by simp [hp])))

omit [DecidableEq F] in
private theorem map_cast_qualifyExpr_vE (ks : List String) :
    ((ks.map Lower.vE).map qualifyExpr).map (Generic.Expr.map (Nat.cast : Nat → F)) =
      ks.map Generic.Expr.var := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [Lower.vE, qualifyExpr, Generic.Expr.map]

/-- **Exact-Address Operational Semantics of `TypedLower.ptrEqWrapperBody` (`evalExpr_ptrEqWrapper_exact`)**:
evaluates the `PtrEqReflect` wrapper body (which directly invokes `.builtin .ptrEq`) under
`SourceSemantics.ExactEvalExpr`:
* When `a1 = a2` (literal heap-address equality): `.builtin .ptrEq` evaluates to `1`, matching arm 1
  and returning `.construct (enumQName w.retEnumId) w.trueNm []` on unchanged heap `h` in O(1);
* When `a1 ≠ a2` (distinct heap addresses): `.builtin .ptrEq` evaluates to `0` (`0 ≠ 1` in any
  field `F`), matching the wildcard arm and delegating to `qualified (slowFunName w.fid)` via
  `hSlow`. -/
theorem evalExpr_ptrEqWrapper_exact
    {world : World F} {w : PtrEqWrapSpec}
    {pfxNames : List String} {p0 p1 : String}
    {target : Aiur.Ty} {a1 a2 : Nat}
    {pfxWs : List (SourceValue F)} {h : Heap F}
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxLen : pfxNames.length = pfxWs.length)
    (ha1 : a1 < h.length) (ha2 : a2 < h.length)
    {rSlow : SourceValue F} {hSlow' : Heap F}
    (hSlow : a1 ≠ a2 →
      SourceSemantics.ExactEvalFn world (qualified (slowFunName w.fid))
        (pfxWs ++ [.ptr target a1, .ptr target a2]) h rSlow hSlow') :
    SourceSemantics.ExactEvalExpr world []
      ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [.ptr target a1, .ptr target a2]))
      (qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1))
      h
      (if a1 = a2 then .construct (enumQName w.retEnumId) w.trueNm [] else rSlow)
      (if a1 = a2 then h else hSlow') := by
  let allParams := pfxNames ++ [p0, p1]
  let allArgs : List (SourceValue F) := pfxWs ++ [.ptr target a1, .ptr target a2]
  let loc := allParams.zip allArgs
  have hzipEq : allParams.zip allArgs = pfxNames.zip pfxWs ++ [(p0, .ptr target a1), (p1, .ptr target a2)] := by
    simp only [allParams, allArgs]
    rw [List.zip_append hpfxLen]; rfl
  have hfind0 : loc.find? (·.1 == p0) = some (p0, .ptr target a1) :=
    find?_zip_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : loc.find? (·.1 == p1) = some (p1, .ptr target a2) :=
    find?_zip_nodup hpnsNd (by rw [hzipEq]; simp)
  have hbodyEq : qualifyExprF F (ptrEqWrapperBody w allParams p0 p1) =
      .matchValue (.builtin .ptrEq [.var p0, .var p1])
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) (allParams.map .var)) ] := by
    simp only [ptrEqWrapperBody, Lower.matchE, Lower.callE, Lower.vE, qualifyExprF, qualifyExpr,
      qualifyPat, TypedBackward.qualifyName_enumName, TypedBackward.qualifyName_slowFunName,
      Option.map_some, List.map_cons, List.map_nil, Generic.Expr.map, Generic.Pattern.map,
      map_cast_qualifyExpr_vE]
  change SourceSemantics.ExactEvalExpr world [] loc
    (qualifyExprF F (ptrEqWrapperBody w allParams p0 p1)) h _ _
  rw [hbodyEq]
  by_cases ha : a1 = a2
  · subst ha
    simp only [↓reduceIte]
    have evPtr : SourceSemantics.ExactEvalExpr world [] loc (.builtin .ptrEq [.var p0, .var p1]) h (.field (1 : F)) h := by
      refine .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil)) ?_
      exact ⟨rfl, ha1, ha1, by simp⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (1 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) (allParams.map .var)) ] =
        .ok (some ([], .construct (enumQName w.retEnumId) (some []) w.trueNm [])) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have evArm1 : SourceSemantics.ExactEvalExpr world [] ([] ++ loc)
        (.construct (enumQName w.retEnumId) (some []) w.trueNm []) h
        (.construct (enumQName w.retEnumId) w.trueNm []) h := by
      simpa [instanceName, Instance.symbol] using
        (SourceSemantics.ExactEvalExpr.construct (world := world) (types := []) (locals := loc)
          (name := enumQName w.retEnumId) (args := some []) (ctor := w.trueNm) (before := h) .nil)
    exact .matchValue evPtr hsel evArm1
  · simp only [ha, ↓reduceIte]
    have evPtr : SourceSemantics.ExactEvalExpr world [] loc (.builtin .ptrEq [.var p0, .var p1]) h (.field (0 : F)) h := by
      refine .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil)) ?_
      exact ⟨rfl, ha1, ha2, by simp [ha]⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (0 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) (allParams.map .var)) ] =
        .ok (some ([], .call (qualified (slowFunName w.fid)) (some []) (allParams.map .var))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have hlenAll : allParams.length = allArgs.length := by
      simp [allParams, allArgs, hpfxLen]
    have evArgs : SourceSemantics.ExactEvalArgs world [] loc (allParams.map .var) h allArgs h :=
      exactEvalArgs_map_var hlenAll (fun p hp => find?_zip_nodup hpnsNd hp)
    have evArm2 : SourceSemantics.ExactEvalExpr world [] ([] ++ loc)
        (.call (qualified (slowFunName w.fid)) (some []) (allParams.map .var)) h rSlow hSlow' := by
      simpa [instanceName, Instance.symbol] using
        SourceSemantics.ExactEvalExpr.call evArgs (by simpa [instanceName, Instance.symbol] using hSlow ha)
    exact .matchValue evPtr hsel evArm2

/-- Function-level exact-address wrapper evaluation (`SourceSemantics.ExactEvalFn`) for
`TypedLower.ptrEqWrapperBody`. -/
theorem evalFn_ptrEqWrapper_exact
    {world : World F} {w : PtrEqWrapSpec}
    {pfxNames : List String} {p0 p1 : String}
    {target : Aiur.Ty} {a1 a2 : Nat}
    {pfxWs : List (SourceValue F)} {h : Heap F}
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxLen : pfxNames.length = pfxWs.length)
    (ha1 : a1 < h.length) (ha2 : a2 < h.length)
    (hPrep : world.prepare (qualified (funName w.fid)) (pfxWs ++ [.ptr target a1, .ptr target a2]) =
      .ok ([], (pfxNames ++ [p0, p1]).zip (pfxWs ++ [.ptr target a1, .ptr target a2]),
        qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)))
    {rSlow : SourceValue F} {hSlow' : Heap F}
    (hSlow : a1 ≠ a2 →
      SourceSemantics.ExactEvalFn world (qualified (slowFunName w.fid))
        (pfxWs ++ [.ptr target a1, .ptr target a2]) h rSlow hSlow') :
    SourceSemantics.ExactEvalFn world (qualified (funName w.fid))
      (pfxWs ++ [.ptr target a1, .ptr target a2]) h
      (if a1 = a2 then .construct (enumQName w.retEnumId) w.trueNm [] else rSlow)
      (if a1 = a2 then h else hSlow') :=
  .intro hPrep (evalExpr_ptrEqWrapper_exact hpnsNd hpfxLen ha1 ha2 hSlow)

/-- Certified `PtrEqReflect` wrapper specification relating an unwrapped `ptr_eq`-free world
`wOrig` to a `PtrEqReflect`-wrapped world `wWrap` where `nm = qualified (funName spec.fid)`
executes `TypedLower.ptrEqWrapperBody` (`.builtin .ptrEq` fastpath + fallback to
`qualified (slowFunName spec.fid)` carrying `wOrig`'s original body). -/
structure PtrEqWrapSpecBridge (wOrig wWrap : World F) (nm : String)
    (spec : PtrEqWrapSpec) (pfxNames : List String) (p0 p1 : String) : Prop where
  params_nodup : (pfxNames ++ [p0, p1]).Nodup
  pfx_len : pfxNames.length = spec.prefixLen
  /-- On `HeapValRel`-related arguments, `args2` ends with two in-bounds pointers of equal target
      type, `wWrap` prepares `nm` with `ptrEqWrapperBody`, and `wWrap` prepares `slowFunName` with
      `wOrig`'s exact `ptr_eq`-free body. -/
  prepare_wrap : ∀ h1 h2 args1 args2 types locals1 body,
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    wOrig.prepare nm args1 = .ok (types, locals1, body) →
    body.genericPtrEqFree = true ∧
    (∃ (pfxWs : List (SourceValue F)) (target : Aiur.Ty) (a1 a2 : Nat),
      pfxWs.length = spec.prefixLen ∧
      a1 < h2.length ∧ a2 < h2.length ∧
      args2 = pfxWs ++ [.ptr target a1, .ptr target a2] ∧
      wWrap.prepare nm args2 =
        .ok ([], (pfxNames ++ [p0, p1]).zip args2,
          qualifyExprF F (ptrEqWrapperBody spec (pfxNames ++ [p0, p1]) p0 p1))) ∧
    (∃ locals2,
      EnvRel h1 h2 locals1 locals2 ∧
      wWrap.prepare (qualified (slowFunName spec.fid)) args2 =
        .ok (types, locals2, body))
  /-- Certified reflexivity of the original function in `wOrig`: whenever the two pointer arguments
      are `HeapValueEq`-equal in `h1`, `wOrig` evaluates `nm` to `spec.trueNm` of
      `enumQName spec.retEnumId`. -/
  refl_sound : ∀ h1 h1' pfx1 u1 u2 r1,
    pfx1.length = spec.prefixLen →
    HeapValueEq h1 u1 u2 →
    EvalFn wOrig nm (pfx1 ++ [u1, u2]) h1 r1 h1' →
    r1 = .construct (enumQName spec.retEnumId) spec.trueNm []

/-- Existential `Prop`-level packaging of `PtrEqWrapSpecBridge`. -/
def PtrEqWrapBridge (wOrig wWrap : World F) (nm : String) : Prop :=
  ∃ spec pfxNames p0 p1, PtrEqWrapSpecBridge wOrig wWrap nm spec pfxNames p0 p1

private theorem forall₂_append_two_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {pfx : List β} {b1 b2 : β}
    (h : List.Forall₂ R xs (pfx ++ [b1, b2])) :
    ∃ pfx1 a1 a2, xs = pfx1 ++ [a1, a2] ∧ pfx1.length = pfx.length ∧
      List.Forall₂ R pfx1 pfx ∧ R a1 b1 ∧ R a2 b2 := by
  induction pfx generalizing xs with
  | nil =>
    cases h with
    | cons h1 hr1 =>
      cases hr1 with
      | cons h2 hr2 =>
        cases hr2
        exact ⟨[], _, _, rfl, rfl, .nil, h1, h2⟩
  | cons y ys ih =>
    cases h with
    | cons hhd htl =>
      obtain ⟨pfx1, a1, a2, rfl, hlen, hpfx, ha1, ha2⟩ := ih htl
      exact ⟨_ :: pfx1, a1, a2, rfl, congrArg Nat.succ hlen, .cons hhd hpfx, ha1, ha2⟩

/-- **Lifting `EvalFn` on an Unwrapped `ptr_eq`-Free World to `SourceSemantics.ExactEvalFn` on a
`PtrEqReflect`-Wrapped World (`evalFn_lift_to_exact_with_ptrEqWraps`)**:
handles recursive & mutually recursive `PtrEqReflect`-wrapped functions (whose bodies call
`.builtin .ptrEq`, so `ptrEqFree = false`!), arbitrary heap-address shifts from fast-path
short-circuiting, AND optional additional bound precompiles in `boundNames`! -/
theorem evalFn_lift_to_exact_with_ptrEqWraps
    {wOrig wWrap : World F} {wrapNames boundNames : List String}
    (htyped : ∀ t c, wOrig.typed t c = true → wWrap.typed t c = true)
    (hconst : ∀ nm t pat, wOrig.constant nm t = .ok pat → wWrap.constant nm t = .ok pat)
    (hdepth : wOrig.constDepth ≤ wWrap.constDepth)
    (hUnbound : ∀ nm h1 h2 args1 args2 types locals1 body,
      isBoundSymbol wrapNames nm = false →
      isBoundSymbol boundNames nm = false →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      wOrig.prepare nm args1 = .ok (types, locals1, body) →
      body.genericPtrEqFree = true ∧
      ∃ locals2,
        EnvRel h1 h2 locals1 locals2 ∧
        wWrap.prepare nm args2 = .ok (types, locals2, body))
    (hWraps : ∀ nm, isBoundSymbol wrapNames nm = true → PtrEqWrapBridge wOrig wWrap nm)
    (hBounds : ∀ nm, isBoundSymbol wrapNames nm = false →
      isBoundSymbol boundNames nm = true → BoundFnFwdSpecExact wOrig wWrap nm)
    {nm : String} {args1 args2 : List (SourceValue F)}
    {h1 h1' h2 : Heap F} {r1 : SourceValue F}
    (hArgs : List.Forall₂ (HeapValRel h1 h2) args1 args2)
    (ev : EvalFn wOrig nm args1 h1 r1 h1') :
    ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
      SourceSemantics.ExactEvalFn wWrap nm args2 h2 r2 h2' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hgo : ∀ (d : Nat) {nm : String} {args1 args2 : List (SourceValue F)}
      {h1 h1' h2 : Heap F} {r1 : SourceValue F},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        SourceSemantics.ExactEvalFn wWrap nm args2 h2 r2 h2' := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro nm args1 args2 h1 h1' h2 r1 hArgs ev
      cases hwrap : isBoundSymbol wrapNames nm with
      | true =>
        obtain ⟨spec, pfxNames, p0, p1, wb⟩ := hWraps nm hwrap
        have hstep : ∀ (types : Types) (loc1 : Environment F Nat) (body : Generic.Expr F)
            (hpOrig : wOrig.prepare nm args1 = .ok (types, loc1, body)),
            (∀ loc2, body.genericPtrEqFree = true → EnvRel h1 h2 loc1 loc2 →
              wWrap.prepare (qualified (slowFunName spec.fid)) args2 = .ok (types, loc2, body) →
              ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
                SourceSemantics.ExactEvalFn wWrap (qualified (slowFunName spec.fid)) args2 h2 r2 h2') →
            ∃ r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
              SourceSemantics.ExactEvalFn wWrap nm args2 h2 r2 h2' := by
          intro types loc1 body hpOrig hSlowRun
          obtain ⟨hFree, ⟨pfxWs, target, a1, a2, hpfxWLen, ha1, ha2, hargs2Eq, hprepWrap⟩,
            ⟨loc2, hEnv2, hprepSlow⟩⟩ := wb.prepare_wrap h1 h2 args1 args2 types loc1 body hArgs hpOrig
          by_cases ha : a1 = a2
          · subst ha
            have hArgs' : List.Forall₂ (HeapValRel h1 h2) args1
                (pfxWs ++ [.ptr target a1, .ptr target a1]) := hargs2Eq ▸ hArgs
            obtain ⟨pfx1, u1, u2, hargs1Eq, hpfx1Len, _, hu1, hu2⟩ := forall₂_append_two_inv hArgs'
            have hveq : HeapValueEq h1 u1 u2 := heapValRel_heapValueEq_of_same_right hu1 hu2
            have hr1Eq : r1 = .construct (enumQName spec.retEnumId) spec.trueNm [] :=
              wb.refl_sound h1 h1' pfx1 u1 u2 r1 (hpfx1Len.trans hpfxWLen) hveq (hargs1Eq ▸ ev.toEvalFn)
            have evBody := evalExpr_ptrEqWrapper_exact (world := wWrap) (w := spec) (target := target)
              wb.params_nodup (wb.pfx_len.trans hpfxWLen.symm) ha1 ha1
              (rSlow := .tuple []) (hSlow' := h2) (fun hne => absurd rfl hne)
            simp only [↓reduceIte] at evBody
            refine ⟨.construct (enumQName spec.retEnumId) spec.trueNm [], h2,
              Heap.Extends.refl h2, ?_, .intro hprepWrap (hargs2Eq ▸ evBody)⟩
            rw [hr1Eq]; exact .construct .nil
          · obtain ⟨r2, h2', ext2, hRel2, evSlow⟩ := hSlowRun loc2 hFree hEnv2 hprepSlow
            have evBody := evalExpr_ptrEqWrapper_exact (world := wWrap) (w := spec) (target := target)
              wb.params_nodup (wb.pfx_len.trans hpfxWLen.symm) ha1 ha2 (fun _ => hargs2Eq ▸ evSlow)
            simp only [ha, ↓reduceIte] at evBody
            exact ⟨r2, h2', ext2, hRel2, .intro hprepWrap (hargs2Eq ▸ evBody)⟩
        cases ev with
        | intro hpOrig hBody =>
          exact hstep _ _ _ hpOrig fun loc2 hFree hEnv2 hprepSlow => by
            obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
              evalExprN_exact_rel_aux htyped hconst hdepth d (fun d' hlt => ih d' hlt) hFree hEnv2 hBody
            exact ⟨r2, h2', ext2, hrr, .intro hprepSlow evB2⟩
        | returned hpOrig hExit =>
          exact hstep _ _ _ hpOrig fun loc2 hFree hEnv2 hprepSlow => by
            obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
              evalExitN_exact_rel_aux htyped hconst hdepth d (fun d' hlt => ih d' hlt) hFree hEnv2 hExit
            exact ⟨r2, h2', ext2, hrr, .returned hprepSlow evB2⟩
      | false =>
        cases hbound : isBoundSymbol boundNames nm with
        | true => exact hBounds nm hwrap hbound args1 args2 h1 h1' h2 r1 hArgs ev.toEvalFn
        | false =>
          cases ev with
          | intro hp hb =>
            obtain ⟨hFree, loc2, hEnv, hp2⟩ :=
              hUnbound nm h1 h2 args1 args2 _ _ _ hwrap hbound hArgs hp
            obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
              evalExprN_exact_rel_aux htyped hconst hdepth d (fun d' hlt => ih d' hlt) hFree hEnv hb
            exact ⟨r2, h2', ext2, hrr, .intro hp2 evB2⟩
          | returned hp hb =>
            obtain ⟨hFree, loc2, hEnv, hp2⟩ :=
              hUnbound nm h1 h2 args1 args2 _ _ _ hwrap hbound hArgs hp
            obtain ⟨r2, h2', ext2, hrr, evB2⟩ :=
              evalExitN_exact_rel_aux htyped hconst hdepth d (fun d' hlt => ih d' hlt) hFree hEnv hb
            exact ⟨r2, h2', ext2, hrr, .returned hp2 evB2⟩
  exact hgo d hArgs evN

end ExactSemanticsBridge

/-! ## Section 2: Bridging `S6-04` (`World.checkTypedWorldBase` / `TypedWorld.checkTypedWorldFull`) → `TypedForwardWorld` -/

section S604TypedForwardBridge

variable {F : Type} [Field F] [DecidableEq F]

/-- Syntactic predicate that a `Lower.Ty` does not reference the three internal library-only
type aliases (`UInt8::Parts4`, `UInt8::Parts7`, `UInt32::Compact`) that `World.qualifyTyToCore`
additionally expands beyond `TypedForward.tyToCore`. Every `TypedLower` function/enum type
satisfies this automatically. -/
def noLibInternalAlias : Lower.Ty → Bool
  | .field | .param _ => true
  | .tuple ts => (ts.map noLibInternalAlias).all id
  | .array t _ | .ptr t => noLibInternalAlias t
  | .named nm args =>
    !(nm == "UInt8::Parts4" || nm == "UInt8::Parts7" || nm == "UInt32::Compact") &&
    (args.map noLibInternalAlias).all id
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- On any `Lower.Ty` passing `noLibInternalAlias`, `World.qualifyTyToCore` coincides
verbatim with `TypedForward.tyToCore`. -/
theorem qualifyTyToCore_eq_tyToCore :
    ∀ (t : Lower.Ty), noLibInternalAlias t = true →
      World.qualifyTyToCore t = TypedForward.tyToCore t
  | .field, _ => by simp [World.qualifyTyToCore, TypedForward.tyToCore]
  | .param _, _ => by simp [World.qualifyTyToCore, TypedForward.tyToCore]
  | .array t n, h => by
    simp only [noLibInternalAlias] at h
    simp only [World.qualifyTyToCore, TypedForward.tyToCore, qualifyTyToCore_eq_tyToCore t h]
  | .ptr t, h => by
    simp only [noLibInternalAlias] at h
    simp only [World.qualifyTyToCore, TypedForward.tyToCore, qualifyTyToCore_eq_tyToCore t h]
  | .tuple ts, h => by
    simp only [noLibInternalAlias, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at h
    simp only [World.qualifyTyToCore, TypedForward.tyToCore]
    congr 1
    exact List.map_congr_left fun x hx => qualifyTyToCore_eq_tyToCore x (h x hx)
  | .named nm args, h => by
    simp only [noLibInternalAlias, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨hp4, hp7⟩, hcmp⟩, _⟩ := h
    simp only [World.qualifyTyToCore, TypedForward.tyToCore, hp4, hp7, hcmp,
      Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hx; omega)

/-- **`S6-04` Function Bridge (`worldProvidesFnWellFormed_of_checkTypedFunction`)**:
`World.checkTypedFunction s g = true` directly discharges
`TypedForward.WorldProvidesFnWellFormed s.program.enum? s.world (qualified g.name) ...`! -/
theorem worldProvidesFnWellFormed_of_checkTypedFunction
    {s : Generic.Source F} {g : Fn}
    (h : World.checkTypedFunction s g = true) :
    WorldProvidesFnWellFormed s.program.enum? s.world (qualified g.name)
      (g.params.map fun (n, t) => (n, World.qualifyTyToCore t))
      (qualifyExprF F g.body) :=
  World.worldHasTypedFn_of_checkTypedFunction h

/-- `TypedForward.tyToCore` specialization of `worldProvidesFnWellFormed_of_checkTypedFunction`
when all parameter types satisfy `noLibInternalAlias`. -/
theorem worldProvidesFnWellFormed_tyToCore_of_checkTypedFunction
    {s : Generic.Source F} {g : Fn}
    (h : World.checkTypedFunction s g = true)
    (hnoAlias : g.params.all (fun p => noLibInternalAlias p.2) = true) :
    WorldProvidesFnWellFormed s.program.enum? s.world (qualified g.name)
      (g.params.map fun (n, t) => (n, TypedForward.tyToCore t))
      (qualifyExprF F g.body) := by
  have heq : (g.params.map fun (n, t) => (n, World.qualifyTyToCore t)) =
      (g.params.map fun (n, t) => (n, TypedForward.tyToCore t)) := by
    apply List.map_congr_left
    intro p hp
    simp only [Prod.mk.injEq, true_and]
    exact qualifyTyToCore_eq_tyToCore p.2 (List.all_eq_true.mp hnoAlias p hp)
  rw [← heq]
  exact worldProvidesFnWellFormed_of_checkTypedFunction h

private theorem noLibInternalAlias_rep_aiurTyOf (P : Program) (cert : ShapeCert)
    (feat : Features) (r : Rep) :
    noLibInternalAlias (r.aiurTyOf P cert feat) = true := by
  cases r with
  | irr => simp [Rep.aiurTyOf, Rep.aiurTy, noLibInternalAlias]
  | nat _ | w8 | w16 => simp [Rep.aiurTyOf, Rep.aiurTy, noLibInternalAlias]
  | w32 => simp [Rep.aiurTyOf, Rep.aiurTy, TypedRep.u32Ty, noLibInternalAlias]
  | w64 => simp [Rep.aiurTyOf, Rep.aiurTy, TypedRep.u64Ty, noLibInternalAlias]
  | «enum» ind =>
    have h1 : TypedRep.enumName ind ≠ "UInt8::Parts4" := by
      intro h; have := congrArg (fun s => s.toList.head?) h; simp [TypedRep.enumName] at this
    have h2 : TypedRep.enumName ind ≠ "UInt8::Parts7" := by
      intro h; have := congrArg (fun s => s.toList.head?) h; simp [TypedRep.enumName] at this
    have h3 : TypedRep.enumName ind ≠ "UInt32::Compact" := by
      intro h; have := congrArg (fun s => s.toList.head?) h; simp [TypedRep.enumName] at this
    simp [Rep.aiurTyOf, Rep.aiurTy, noLibInternalAlias, h1, h2, h3]
  | data d =>
    have h1 : TypedRep.dataName d ≠ "UInt8::Parts4" := by
      intro h; have := congrArg (fun s => s.toList.head?) h; simp [TypedRep.dataName] at this
    have h2 : TypedRep.dataName d ≠ "UInt8::Parts7" := by
      intro h; have := congrArg (fun s => s.toList.head?) h; simp [TypedRep.dataName] at this
    have h3 : TypedRep.dataName d ≠ "UInt32::Compact" := by
      intro h; have := congrArg (fun s => s.toList.head?) h; simp [TypedRep.dataName] at this
    simp only [Rep.aiurTyOf]
    split <;> simp [noLibInternalAlias, h1, h2, h3]
  | obj => simp [Rep.aiurTyOf, Rep.aiurTy, Lower.objTy, Lower.objName, noLibInternalAlias]

private theorem lowerProgram_enums_eq {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} (hlow : TypedLower.lowerProgram P cert sched = .ok lp) :
    let cx : TypedLower.TCx := { P, cert, feat := scanFeatures P, sched }
    lp.program.enums =
      TypedLower.enumDecls cx ++
      TypedLower.dataDecls cx ++
      (if lp.demand.needBytes || lp.demand.needObj then [Lower.bytesEnumDecl] else []) ++
      (if lp.demand.needObj then [Lower.objEnumDecl P] else []) := by
  unfold TypedLower.lowerProgram at hlow
  simp only [bind, Except.bind, pure, Except.pure] at hlow
  by_cases h1 : Lower.allDistinct (P.ctors.map (·.key)) = true
  · simp only [h1, ↓reduceIte] at hlow
    by_cases h2 : Lower.allDistinct (Lower.objCtorNames P) = true
    · simp only [h2, ↓reduceIte] at hlow
      generalize hrun : StateT.run _ ({} : TypedLower.TState) = res at hlow
      cases res with
      | error _ => cases hlow
      | ok v =>
        simp only [Except.ok.injEq] at hlow
        subst hlow
        rfl
    · simp [h2] at hlow
  · simp [h1] at hlow

private theorem find?_of_nodup_name {xs : List Aiur.ConstructorDecl}
    {name : String} {a : Aiur.ConstructorDecl}
    (hnd : (xs.map (·.name)).Nodup)
    (hmem : a ∈ xs) (hnm : a.name = name) :
    xs.find? (·.name == name) = some a := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [hnm]
    · have hne : x.name ≠ name := fun heq => hnd.1 ⟨a, htl, hnm.trans heq.symm⟩
      simp [beq_false_of_ne hne, ih hnd.2 htl]

private theorem find?_filterMap_of_uniq {α : Type} {f : α → Option Aiur.ConstructorDecl}
    {xs : List α} {name : String} {c : Aiur.ConstructorDecl}
    (huniq : ∀ x ∈ xs, ∀ y ∈ xs, ∀ cx cy, f x = some cx → f y = some cy → cx.name = cy.name → cx = cy)
    (hmem : ∃ x ∈ xs, f x = some c ∧ c.name = name) :
    (xs.filterMap f).find? (·.name == name) = some c := by
  induction xs with
  | nil => obtain ⟨_, hx, _⟩ := hmem; cases hx
  | cons x rest ih =>
    obtain ⟨y, hy, hfy, hnm⟩ := hmem
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none =>
      rcases List.mem_cons.mp hy with rfl | htl
      · rw [hfx] at hfy; cases hfy
      · exact ih (fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
          ⟨y, htl, hfy, hnm⟩
    | some cx =>
      simp only [List.find?]
      by_cases heq : cx.name = name
      · have hcxEq : cx = c :=
          huniq x List.mem_cons_self y hy cx c hfx hfy (heq.trans hnm.symm)
        subst hcxEq
        simp [heq]
      · simp only [beq_false_of_ne heq]
        rcases List.mem_cons.mp hy with rfl | htl
        · rw [hfx] at hfy; injection hfy with he; subst he; exact absurd hnm heq
        · exact ih (fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
            ⟨y, htl, hfy, hnm⟩

/-- **`S6-04` Enum Bridge (`enumsMatchLowered_of_checkTypedWorldFull`)**:
`TypedWorld.checkTypedWorldFull s lp = true` (which enforces `World.checkEnumDecls s lp.program`)
directly discharges `TypedForward.EnumsMatchLowered P cert (scanFeatures P) lp.demand s.program.enum?`! -/
theorem enumsMatchLowered_of_checkTypedWorldFull
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
    {s : Generic.Source F}
    (hfull : TypedWorld.checkTypedWorldFull s lp = true)
    (hValidEnums : ∀ ind ks, cert.enum? ind = some ks → validEnum P cert ind = true)
    (hValidDatas : ∀ did D, cert.data? did = some D → validData P cert did = true)
    (hdn : dataCtorsNodup cert = true) :
    EnumsMatchLowered P cert (scanFeatures P) lp.demand s.program.enum? := by
  have hkeys : (P.ctors.map (·.key)).Nodup := (typedLowerProgram_inv hlow).1
  have hobjNd : (Lower.objCtorNames P).Nodup := (typedLowerProgram_inv hlow).2.1
  have hEnumsChk := TypedWorld.checkTypedWorldFull_enumDecls hfull
  have hEnumsEq := lowerProgram_enums_eq hlow
  set cx : TypedLower.TCx := { P, cert, feat := scanFeatures P, sched }
  refine { enumOk := ?_, dataOk := ?_, bytesOk := ?_, objOk := ?_ }
  · intro ind ks k idx entry henum hkMem hatIdx hkey har0
    have hval := hValidEnums ind ks henum
    have hmemCert : (ind, ks) ∈ cert.enums := by
      unfold ShapeCert.enum? at henum
      cases hf : cert.enums.find? (·.1 == ind) with
      | none => rw [hf] at henum; cases henum
      | some pair =>
        rw [hf] at henum
        simp only [Option.map_some, Option.some.injEq] at henum
        have h1 : pair.1 = ind := beq_iff_eq.mp (by simpa using List.find?_some hf)
        rcases pair with ⟨p1, p2⟩
        dsimp only at h1 henum
        subst h1; subst henum
        exact List.mem_of_find?_eq_some hf
    let ed : Generic.EnumDecl :=
      { name := TypedRep.enumName ind
        constructors := ks.filterMap fun k' =>
          (cx.ctorEntry? k').map fun (idx', e') =>
            ({ name := Lower.ctorNameOf idx' e'.key, fields := [] } : Generic.ConstructorDecl) }
    have hedMem : ed ∈ lp.program.enums := by
      rw [hEnumsEq]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      unfold TypedLower.enumDecls
      rw [List.mem_filterMap]
      exact ⟨(ind, ks), hmemCert, by simp [cx, hval, ed]⟩
    have hdeclEq := (hEnumsChk ed hedMem).2
    have hqEq : qualified ed.name = enumQName ind := rfl
    rw [hqEq] at hdeclEq
    refine ⟨World.expectedCoreEnumDecl ed, { name := Lower.ctorNameOf idx k, fields := [] }, hdeclEq, ?_, rfl⟩
    have hce : cx.ctorEntry? k = some (idx, entry) := by
      have h0 := Lower.ctorEntry?_complete hkeys hatIdx
      rw [hkey] at h0
      exact h0
    have huniq : ∀ x ∈ ks, ∀ y ∈ ks, ∀ cx' cy',
        ((cx.ctorEntry? x).map fun (idx', e') =>
          ({ name := Lower.ctorNameOf idx' e'.key, fields := [] } : Aiur.ConstructorDecl)) = some cx' →
        ((cx.ctorEntry? y).map fun (idx', e') =>
          ({ name := Lower.ctorNameOf idx' e'.key, fields := [] } : Aiur.ConstructorDecl)) = some cy' →
        cx'.name = cy'.name → cx' = cy' := by
      intro x _ y _ cx' cy' hfx hfy hnm
      cases h1 : cx.ctorEntry? x with
      | none => simp [h1] at hfx
      | some p1 =>
        cases h2 : cx.ctorEntry? y with
        | none => simp [h2] at hfy
        | some p2 =>
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hfx hfy
          subst hfx; subst hfy
          simp only at hnm
          exact congrArg (fun nm => ({ name := nm, fields := [] } : Aiur.ConstructorDecl)) hnm
    have hmapFM : (World.expectedCoreEnumDecl ed).constructors =
        ks.filterMap fun k' =>
          (cx.ctorEntry? k').map fun (idx', e') =>
            ({ name := Lower.ctorNameOf idx' e'.key, fields := [] } : Aiur.ConstructorDecl) := by
      simp only [World.expectedCoreEnumDecl, ed, List.map_filterMap, Option.map_map,
        Function.comp_def, List.map_nil]
    rw [hmapFM]
    exact find?_filterMap_of_uniq huniq ⟨k, hkMem, by simp [hce, hkey], rfl⟩
  · intro did D k fl idx entry hdata hctor hatIdx hkey hflen
    have hval := hValidDatas did D hdata
    have hmemZip : (D, did) ∈ cert.datas.zipIdx := by
      unfold ShapeCert.data? at hdata
      have hlt : did < cert.datas.length := (List.getElem?_eq_some_iff.mp hdata).1
      have hget : cert.datas[did] = D := (List.getElem?_eq_some_iff.mp hdata).2
      have hgetZ : (cert.datas.zipIdx)[did]'(by simp [hlt]) = (D, did) := by simp [hget]
      rw [← hgetZ]
      exact List.getElem_mem (by simp [hlt])
    let ed : Generic.EnumDecl :=
      { name := TypedRep.dataName did
        constructors := D.ctors.filterMap fun (k', fl') =>
          (cx.ctorEntry? k').map fun (idx', e') =>
            let fieldTys := fl'.map fun sh =>
              let fr := cx.rep sh
              if TypedRep.dataFieldNeedsPtr cx.P cx.cert cx.feat did fr then .ptr (cx.aiurTy fr)
              else cx.aiurTy fr
            ({ name := Lower.ctorNameOf idx' e'.key, fields := fieldTys } : Generic.ConstructorDecl) }
    have hedMem : ed ∈ lp.program.enums := by
      rw [hEnumsEq]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      unfold TypedLower.dataDecls
      rw [List.mem_filterMap]
      exact ⟨(D, did), hmemZip, by simp [cx, hval, ed]⟩
    have hdeclEq := (hEnumsChk ed hedMem).2
    have hqEq : qualified ed.name = dataQName did := rfl
    rw [hqEq] at hdeclEq
    have hce : cx.ctorEntry? k = some (idx, entry) := by
      have h0 := Lower.ctorEntry?_complete hkeys hatIdx
      rw [hkey] at h0
      exact h0
    let fieldCore : Shape → Aiur.Ty := fun sh =>
      let fr := repOf P cert (scanFeatures P) sh
      if TypedRep.dataFieldNeedsPtr P cert (scanFeatures P) did fr then
        .ptr (TypedForward.repCoreTy P cert (scanFeatures P) fr)
      else TypedForward.repCoreTy P cert (scanFeatures P) fr
    have hfieldEq : ∀ (sh : Shape),
        World.qualifyTyToCore
          (if TypedRep.dataFieldNeedsPtr cx.P cx.cert cx.feat did (cx.rep sh) then
            .ptr (cx.aiurTy (cx.rep sh)) else cx.aiurTy (cx.rep sh)) = fieldCore sh := by
      intro sh
      have hna := noLibInternalAlias_rep_aiurTyOf P cert (scanFeatures P) (repOf P cert (scanFeatures P) sh)
      have hcoreEq : World.qualifyTyToCore ((repOf P cert (scanFeatures P) sh).aiurTyOf P cert (scanFeatures P)) =
          TypedForward.repCoreTy P cert (scanFeatures P) (repOf P cert (scanFeatures P) sh) := by
        rw [qualifyTyToCore_eq_tyToCore _ hna, TypedForward.tyToCore_aiurTyOf]
      by_cases hptr : TypedRep.dataFieldNeedsPtr P cert (scanFeatures P) did (repOf P cert (scanFeatures P) sh) = true
      · simp only [fieldCore, TypedLower.TCx.aiurTy, TypedLower.TCx.rep, cx, hptr, ↓reduceIte,
          World.qualifyTyToCore, hcoreEq]
      · have hptrF := Bool.eq_false_iff.mpr hptr
        simp only [fieldCore, TypedLower.TCx.aiurTy, TypedLower.TCx.rep, cx, hptrF,
          Bool.false_eq_true, ↓reduceIte, hcoreEq]
    refine ⟨World.expectedCoreEnumDecl ed,
      { name := Lower.ctorNameOf idx k, fields := fl.map fieldCore }, hdeclEq, ?_, rfl⟩
    have hmapFM : (World.expectedCoreEnumDecl ed).constructors =
        D.ctors.filterMap fun (k', fl') =>
          (cx.ctorEntry? k').map fun (idx', e') =>
            ({ name := Lower.ctorNameOf idx' e'.key, fields := fl'.map fieldCore } : Aiur.ConstructorDecl) := by
      simp only [World.expectedCoreEnumDecl, ed, List.map_filterMap, Option.map_map]
      congr 1; funext ⟨k', fl'⟩
      cases cx.ctorEntry? k' with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Function.comp_def, List.map_map]
        congr 1; congr 1; exact List.map_congr_left fun sh _ => hfieldEq sh
    have huniq : ∀ x ∈ D.ctors, ∀ y ∈ D.ctors, ∀ cx' cy',
        ((cx.ctorEntry? x.1).map fun (idx', e') =>
          ({ name := Lower.ctorNameOf idx' e'.key, fields := x.2.map fieldCore } : Aiur.ConstructorDecl)) = some cx' →
        ((cx.ctorEntry? y.1).map fun (idx', e') =>
          ({ name := Lower.ctorNameOf idx' e'.key, fields := y.2.map fieldCore } : Aiur.ConstructorDecl)) = some cy' →
        cx'.name = cy'.name → cx' = cy' := by
      intro ⟨kx, flx⟩ hx ⟨ky, fly⟩ hy cx' cy' hfx hfy hnm
      cases h1 : cx.ctorEntry? kx with
      | none => simp [h1] at hfx
      | some p1 =>
        cases h2 : cx.ctorEntry? ky with
        | none => simp [h2] at hfy
        | some p2 =>
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hfx hfy
          subst hfx; subst hfy
          simp only at hnm
          obtain ⟨hat1, hk1⟩ := Lower.ctorEntry?_sound h1
          obtain ⟨hat2, hk2⟩ := Lower.ctorEntry?_sound h2
          have hidxEq := Lower.ctorNameOf_inj_of_nodup hobjNd hat1 hat2 hnm
          have hpEq : p1 = p2 := Prod.ext hidxEq.1 hidxEq.2
          have hkEq : kx = ky := hk1.symm.trans ((congrArg (fun p => p.2.key) hpEq).trans hk2)
          subst hkEq
          obtain ⟨ix, hix, hgetx⟩ := List.getElem_of_mem hx
          obtain ⟨iy, hiy, hgety⟩ := List.getElem_of_mem hy
          have hflEq : flx = fly :=
            (BigNatWholeProof.dataCtorsNodup_idx_eq hdn hdata
              ((List.getElem?_eq_getElem hix).trans (congrArg some hgetx))
              ((List.getElem?_eq_getElem hiy).trans (congrArg some hgety))).2
          rw [hnm, hflEq]
    rw [hmapFM]
    exact find?_filterMap_of_uniq huniq ⟨(k, fl), hctor, by simp [hce, hkey], rfl⟩
  · intro hb
    have hcond : (lp.demand.needBytes || lp.demand.needObj) = true := by
      rcases hb with h | h <;> simp [h]
    have hedMem : Lower.bytesEnumDecl ∈ lp.program.enums := by
      rw [hEnumsEq]
      apply List.mem_append_left
      apply List.mem_append_right
      simp [hcond]
    have hdeclEq := (hEnumsChk Lower.bytesEnumDecl hedMem).2
    refine ⟨World.expectedCoreEnumDecl Lower.bytesEnumDecl,
      { name := "Nil", fields := [] },
      { name := "Cons", fields := [.field, .ptr (.enum Lower.bytesQName)] },
      hdeclEq, ?_, rfl, ?_, rfl⟩
    · simp [World.expectedCoreEnumDecl, Lower.bytesEnumDecl, World.qualifyTyToCore]
    · simp [World.expectedCoreEnumDecl, Lower.bytesEnumDecl, World.qualifyTyToCore,
        Lower.ptrBytesTy, Lower.bytesTy, Lower.bytesName, Lower.bytesQName, Lower.qualifyName,
        Lower.qualified, Lower.moduleName, Lower.hasDoubleColon, Instance.symbol]
  · intro hobj
    have hedMem : Lower.objEnumDecl P ∈ lp.program.enums := by
      rw [hEnumsEq]
      apply List.mem_append_right
      simp [hobj]
    have hdeclEq := (hEnumsChk (Lower.objEnumDecl P) hedMem).2
    refine ⟨World.expectedCoreEnumDecl (Lower.objEnumDecl P),
      { name := "N", fields := [.field] },
      { name := "E", fields := [] },
      { name := "S", fields := [.enum Lower.bytesQName] },
      hdeclEq, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
    · simp [World.expectedCoreEnumDecl, Lower.objEnumDecl, World.qualifyTyToCore]
    · simp [World.expectedCoreEnumDecl, Lower.objEnumDecl, World.qualifyTyToCore]
    · simp [World.expectedCoreEnumDecl, Lower.objEnumDecl, World.qualifyTyToCore,
        Lower.bytesTy, Lower.bytesName, Lower.bytesQName, Lower.qualifyName, Lower.qualified,
        Lower.moduleName, Lower.hasDoubleColon, Instance.symbol]
    · intro idx entry hatIdx
      refine ⟨{ name := Lower.ctorNameOf idx entry.key,
                fields := List.replicate entry.arity (.ptr (.enum Lower.objQName)) }, ?_, rfl⟩
      have hctorNamesEq :
          ((World.expectedCoreEnumDecl (Lower.objEnumDecl P)).constructors.map (·.name)) =
          "N" :: "E" :: "S" :: Lower.objCtorNames P := by
        simp [World.expectedCoreEnumDecl, Lower.objEnumDecl, Lower.objCtorNames,
          List.map_map, Function.comp_def]
      have hndCtors :
          ((World.expectedCoreEnumDecl (Lower.objEnumDecl P)).constructors.map (·.name)).Nodup := by
        rw [hctorNamesEq]
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hobjNd⟩⟩⟩
        · simp only [List.mem_cons, Lower.objCtorNames, List.mem_map, not_or]
          exact ⟨by decide, by decide, fun ⟨⟨e, i⟩, _, h⟩ => Lower.ctorNameOf_ne_N i e.key h⟩
        · simp only [List.mem_cons, Lower.objCtorNames, List.mem_map, not_or]
          exact ⟨by decide, fun ⟨⟨e, i⟩, _, h⟩ => Lower.ctorNameOf_ne_E i e.key h⟩
        · simp only [Lower.objCtorNames, List.mem_map]
          exact fun ⟨⟨e, i⟩, _, h⟩ => Lower.ctorNameOf_ne_S i e.key h
      have hmemZip : (entry, idx) ∈ P.ctors.zipIdx := by
        have hlt : idx < P.ctors.length := (List.getElem?_eq_some_iff.mp hatIdx).1
        have hget : P.ctors[idx] = entry := (List.getElem?_eq_some_iff.mp hatIdx).2
        have hgetZ : (P.ctors.zipIdx)[idx]'(by simp [hlt]) = (entry, idx) := by simp [hget]
        rw [← hgetZ]; exact List.getElem_mem (by simp [hlt])
      have hptrObjTyEq : World.qualifyTyToCore Lower.ptrObjTy = .ptr (.enum Lower.objQName) := by
        simp [World.qualifyTyToCore, Lower.ptrObjTy, Lower.objTy, Lower.objName, Lower.objQName,
          Lower.qualifyName, Lower.qualified, Lower.moduleName, Lower.hasDoubleColon, Instance.symbol]
      have hctMem :
          ({ name := Lower.ctorNameOf idx entry.key,
             fields := List.replicate entry.arity (.ptr (.enum Lower.objQName)) } : Aiur.ConstructorDecl) ∈
          (World.expectedCoreEnumDecl (Lower.objEnumDecl P)).constructors := by
        simp only [World.expectedCoreEnumDecl, Lower.objEnumDecl, List.map_append, List.map_cons,
          List.map_nil, List.mem_append, List.mem_cons]
        right
        rw [List.mem_map]
        refine ⟨{ name := Lower.ctorNameOf idx entry.key,
                  fields := List.replicate entry.arity Lower.ptrObjTy }, ?_, ?_⟩
        · rw [List.mem_map]
          exact ⟨(entry, idx), hmemZip, rfl⟩
        · simp [hptrObjTyEq, List.map_replicate]
      exact find?_of_nodup_name hndCtors hctMem rfl

/-- **`S6-04` Full Obligation Bridge (`typedForwardWorld_provides_of_checkTypedWorldFull`)**:
links `TypedWorld.checkTypedWorldFull s lp = true` directly to `HintTypesOk`, `ByteCheckFwd`,
`EnumsMatchLowered`, and `WorldProvidesFnWellFormed` for every function in `lp.program.functions`! -/
theorem typedForwardWorld_provides_of_checkTypedWorldFull
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
    {s : Generic.Source F}
    (hfull : TypedWorld.checkTypedWorldFull s lp = true)
    (hValidEnums : ∀ ind ks, cert.enum? ind = some ks → validEnum P cert ind = true)
    (hValidDatas : ∀ did D, cert.data? did = some D → validData P cert did = true)
    (hdn : dataCtorsNodup cert = true) :
    TypedForward.HintTypesOk s.world ∧
    (lp.tier ≠ .none → TypedForward.ByteCheckFwd s.world (lp.tier == .u32 || lp.tier == .u64)) ∧
    EnumsMatchLowered P cert (scanFeatures P) lp.demand s.program.enum? ∧
    (∀ g ∈ lp.program.functions,
      WorldProvidesFnWellFormed s.program.enum? s.world (qualified g.name)
        (g.params.map fun (n, t) => (n, World.qualifyTyToCore t))
        (qualifyExprF F g.body)) := by
  refine ⟨TypedForward.hintTypesOk_of_source s, ?_,
    enumsMatchLowered_of_checkTypedWorldFull hlow hfull hValidEnums hValidDatas hdn,
    fun g hg => TypedWorld.checkTypedWorldFull_typedFn hfull hg⟩
  intro hne
  have hfull' := hfull
  unfold TypedWorld.checkTypedWorldFull at hfull'
  simp only [Bool.and_eq_true] at hfull'
  cases htier : lp.tier with
  | none => exact absurd htier hne
  | byte256 =>
    have htab : TypedWorld.checkU8ByteTable s = true := by simpa [htier] using hfull'.1.1
    exact TypedForward.byteCheckFwd_false_of_check htab
  | u32 =>
    have htab : World.checkTables s = true := by
      have h1 := hfull'.1.1; simp only [htier, Bool.and_eq_true] at h1; exact h1.1
    have hlib := TypedWorld.checkTypedWorldFull_u32TypedLibraryWorld (Or.inl htier) hfull
    have hprov : InlineFuseProof.WorldProvidesFnTyped s.world "UInt8::from_fields"
        [("a", .field), ("b", .field)] TypedWorld.u8FromFieldsExpr :=
      WorldProvidesFnWellFormed.toTyped (by decide) hlib.u8_from_fields
    exact TypedForward.byteCheckFwd_true_of_provides
      (fun _ _ ha hb h => InlineFuseDriverBridge.evalFnN_u8_range_pair_source
        (World.u8TablesMatch_of_check htab) ha hb h) hprov
  | u64 =>
    have htab : World.checkTables s = true := by
      have h1 := hfull'.1.1; simp only [htier, Bool.and_eq_true] at h1; exact h1.1.1
    have hlib := TypedWorld.checkTypedWorldFull_u32TypedLibraryWorld (Or.inr htier) hfull
    have hprov : InlineFuseProof.WorldProvidesFnTyped s.world "UInt8::from_fields"
        [("a", .field), ("b", .field)] TypedWorld.u8FromFieldsExpr :=
      WorldProvidesFnWellFormed.toTyped (by decide) hlib.u8_from_fields
    exact TypedForward.byteCheckFwd_true_of_provides
      (fun _ _ ha hb h => InlineFuseDriverBridge.evalFnN_u8_range_pair_source
        (World.u8TablesMatch_of_check htab) ha hb h) hprov

/-- Complete `TypedForwardWorld` constructor directly from `TypedWorld.checkTypedWorldFull`. -/
theorem typedForwardWorld_of_checkTypedWorldFull (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
    {s : Generic.Source F}
    (hfull : TypedWorld.checkTypedWorldFull s lp = true)
    (hValidEnums : ∀ ind ks, cert.enum? ind = some ks → validEnum P cert ind = true)
    (hValidDatas : ∀ did D, cert.data? did = some D → validData P cert did = true)
    (hdn : dataCtorsNodup cert = true)
    (hnoAlias : ∀ g ∈ lp.program.functions, g.params.all (fun p => noLibInternalAlias p.2) = true)
    (hu64 : lp.tier = .u64 → TypedForward.checkU8U64LibFwd s = true) :
    TypedForwardWorld P cert sched lp s.program.enum? s.world := by
  obtain ⟨hhints, hbyte, henums, hfns⟩ :=
    typedForwardWorld_provides_of_checkTypedWorldFull hlow hfull hValidEnums hValidDatas hdn
  refine
    { lowered := hlow
      enumsOk := henums
      hints := hhints
      byteCheck := hbyte
      u8u64 := ?_
      providesFn := ?_ }
  · intro h64
    have htab : World.checkTables s = true := by
      unfold TypedWorld.checkTypedWorldFull at hfull
      simp only [h64, Bool.and_eq_true] at hfull
      exact hfull.1.1.1.1
    exact TypedForward.u8u64FwdContracts_of_check fc htab (hu64 h64)
  · intro g hg
    have hchk : World.checkTypedFunction s g = true := by
      unfold TypedWorld.checkTypedWorldFull World.checkTypedFunctions at hfull
      simp only [Bool.and_eq_true] at hfull
      exact List.all_eq_true.mp hfull.2 g hg
    exact worldProvidesFnWellFormed_tyToCore_of_checkTypedFunction hchk (hnoAlias g hg)

end S604TypedForwardBridge

/-! ## Section 3: End-to-End Squares 1 → 6 Forward Simulation Headlines (Zero `ptrEqFree` Restriction!) -/

section EndToEndSq1ToSq6Forward

open IxCC.Fir IxCC.AiurBackend.TypedRep IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.BigNatLower
open IxCC.AiurBackend.BigNatWholeProof IxCC.AiurBackend.BigNatForward
open IxCC.AiurBackend.TypedForward IxCC.AiurBackend.LinkPasses
open IxCC.AiurBackend.FirPassCompose IxCC.AiurBackend.GroundCompose

private theorem heapValRel_fieldList {F : Type} [Field F] (h1 h2 : Heap F) (ns : List Nat) :
    List.Forall₂ (HeapValRel h1 h2)
      (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))
      (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F)) := by
  induction ns with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.field _) ih

/-- Unified Square 6 physical + `checkMemo` + `Grouping.Plan` completeness helper for
`ModulesArtifact`, producing a single shared `(encode, wires, output, rows)` witness satisfying
`wrom.Valid`, `Erasure.Signed`, `Circuit.Derives physical.system`, `physical.checkMemo = .ok ()`,
`Grouping.Plan.Derives`, `HeapCells`, and `Represents` — with ZERO `ptrEqFree` restriction! -/
theorem modulesArtifact_physical_all_complete_exact
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn prepared.environment.source.world
      entry.resolved.name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
        physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
        (∀ (id : String → Except String Nat) (plan : Grouping.Plan physical.system id),
          plan.Derives (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)) ∧
        HeapCells
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          encode heap ∧
        Represents
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          heap value (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := Aiur.heap_address_embedding heap capacity
  have hEntryMem := Modules.Prepared.entry_mem hFind
  obtain ⟨wires, output, arguments, decoded, _, _, _, derived, cells, represents⟩ :=
    compiled.circuit.heap_complete_exact hEntryMem evaluated encode distinct
  have hEnums : compiled.circuit.artifact.system.enums = compiled.specialized.program.enums :=
    compiled.circuit.enums_eq
  have hArtEntry : entry.resolved.name ∈ compiled.circuit.artifact.entries := by
    simpa only [compiled.circuit.valid.entries_eq] using hEntryMem
  have derived' :
      Circuit.Derives compiled.circuit.artifact.system
        ((ROM.ofHeap heap encode).encode compiled.circuit.artifact.system.enums)
        ⟨entry.resolved.name, wires, output⟩ := by
    simpa only [GenericArtifact.system, hEnums] using derived
  obtain ⟨hSigned, hPhys, hPlan⟩ := physical.derives_of_ofHeap heap encode hArtEntry derived'
  obtain ⟨rows, hCheck⟩ := Physical.Prepared.checkMemo_of_ofHeap_of_valid
    compiled.circuit.valid physical heap encode distinct hEntryMem derived'
  refine ⟨encode, wires, output, rows, arguments, decoded,
    WidthROM.ofHeapEncode_valid heap encode compiled.specialized.program.enums distinct,
    hSigned, ?_, ?_, ?_, cells, represents⟩
  · simpa only [GenericArtifact.system, hEnums] using hPhys
  · simpa only [GenericArtifact.system, hEnums] using hCheck
  · intro id plan
    simpa only [GenericArtifact.system, hEnums] using hPlan id plan

/-- **Headline End-to-End Squares 1 → 6 Forward Simulation into `ModulesArtifact.checkMemo`
(`ix_to_aiur_forward_sq1_to_sq6_checkMemo`)** — ZERO `ptrEqFree` restriction on `compiled`! -/
theorem ix_to_aiur_forward_sq1_to_sq6_checkMemo (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          rom.Valid ∧
          compiled.checkMemo rom entryNm wires output rows = .ok () ∧
          HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
          Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  have hModEval : prepared.ExactEvalFn entryNm (ns.map fun (m : Nat) => .field (m : F)) w2 h2' :=
    ⟨entry, hFind, hRes.symm ▸ ev2Exact⟩
  obtain ⟨encode, wires, output, rows, hDec, hOut, hValid, hMemo, hCells, hRep⟩ :=
    compiled.checkMemo_complete_exact hModEval (hCap w2 h2' ev2Exact)
  exact ⟨w2, h2', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvr1 hRel,
    encode, wires, output, rows, hDec, hOut, hValid, hMemo, hCells, hRep⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq6_checkMemo`. -/
theorem ix_to_aiur_forward_sq1_to_sq6_checkMemo_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          rom.Valid ∧
          compiled.checkMemo rom entryNm wires output rows = .ok () ∧
          HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
          Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq6_checkMemo Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock compiled hFind hRes fw dom hstd hne hexpOk hns
    hOrigFree hLinked hComp hKern hBytes hCodec hCont hCompat hBound hCap

/-- **56-Bit `TypedForward` End-to-End Squares 1 → 6 Forward Simulation into `ModulesArtifact.checkMemo`
(`ix_to_aiur_forward_sq1_to_sq6_checkMemo_typed`)** — ZERO `ptrEqFree` restriction on `compiled`! -/
theorem ix_to_aiur_forward_sq1_to_sq6_checkMemo_typed (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : TypedForwardWorld P4 cert sched lpOrig sOrig.program.enum? sOrig.world)
    (hdom : TypedForwardDom P4 cert)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (TypedRep.scanFeatures P4) heap
        (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          rom.Valid ∧
          compiled.checkMemo rom entryNm wires output rows = .ok () ∧
          HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
          Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨_, w1, h1', hexpRep, _, ev1, htvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4_typed V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw hdom hns
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  have hModEval : prepared.ExactEvalFn entryNm (ns.map fun (m : Nat) => .field (m : F)) w2 h2' :=
    ⟨entry, hFind, hRes.symm ▸ ev2Exact⟩
  obtain ⟨encode, wires, output, rows, hDec, hOut, hValid, hMemo, hCells, hRep⟩ :=
    compiled.checkMemo_complete_exact hModEval (hCap w2 h2' ev2Exact)
  exact ⟨w2, h2', hexpRep, SourceForward.TVR.of_heapValRel htvr1 hRel,
    encode, wires, output, rows, hDec, hOut, hValid, hMemo, hCells, hRep⟩

/-- **Arbitrary-Precision `BigNat` Limb-Entry End-to-End Squares 1 → 6 Forward Simulation into
`ModulesArtifact.checkMemo` (`ix_to_aiur_forward_sq1_to_sq6_checkMemo_limb`)** — supports `≥ 2^56`
`BigNat` outputs allocated onto `heap` (starting from empty initial heap `[]` per Aiur's
pointer-free public-argument entrypoint ABI) with ZERO `ptrEqFree` restriction on `compiled`! -/
theorem ix_to_aiur_forward_sq1_to_sq6_checkMemo_limb (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hlimb : lowerProgramWithBigNatPlanLimbEntry P4 cert bigPlan sched = .ok (lpOrig, bigPlan))
    {fd : Fun} (hfun : P4.fun? g = some fd)
    {entryWs : List (SourceValue F)}
    (hargs : BigLimbEntryArgs [] ((fd.params.map Prod.fst).map fun p => varBigRep P4 cert bigPlan g p) ns entryWs)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params (ns.map fun m => .lit (.nat m)))
    (hFieldParamsOk : ∀ p ∈ fd.params.map Prod.fst,
      varBigRep P4 cert bigPlan g p ≠ .bigNat →
      varBigRep P4 cert bigPlan g p ≠ .base .w64 →
      varBigRep P4 cert bigPlan g p ≠ .base .w32 →
      (IxCC.Shape.Shape.natLt natLimit).le ((cert.fn g).var p) = true)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        entryWs [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires (entryValues entryWs) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          rom.Valid ∧
          compiled.checkMemo rom entryNm wires output rows = .ok () ∧
          HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
          Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨_, w1, h1', _, hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4_limb V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hlimb hfun hargs hvsOk hFieldParamsOk (fun _ => rfl)
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (SourceForward.BigLimbEntryArgs.heapValRel_self hargs) ev1
  have hModEval : prepared.ExactEvalFn entryNm entryWs w2 h2' :=
    ⟨entry, hFind, hRes.symm ▸ ev2Exact⟩
  obtain ⟨encode, wires, output, rows, hDec, hOut, hValid, hMemo, hCells, hRep⟩ :=
    compiled.checkMemo_complete_exact hModEval (hCap w2 h2' ev2Exact)
  exact ⟨w2, h2', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvr1 hRel,
    encode, wires, output, rows, hDec, hOut, hValid, hMemo, hCells, hRep⟩

/-- **Headline End-to-End Squares 1 → 6 Forward Simulation into `Physical.Prepared`
(`ix_to_aiur_forward_sq1_to_sq6_physical`)** — ZERO `ptrEqFree` restriction on `compiled`!
Produces `wrom := WidthROM.ofHeapEncode heap encode ...`, `wrom.Valid`, `Erasure.Signed`,
`Circuit.Derives physical.system (Erasure.rawROM wrom) ...`, `physical.checkMemo = .ok ()`,
`HeapCells`, `Represents`, and `BTVR`! -/
theorem ix_to_aiur_forward_sq1_to_sq6_physical (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
          physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  obtain ⟨encode, wires, output, rows, hDec, hOut, hValid, hSigned, hDer, hMemo, _, hCells, hRep⟩ :=
    modulesArtifact_physical_all_complete_exact compiled physical hFind
      (hRes.symm ▸ ev2Exact) (hCap w2 h2' ev2Exact)
  exact ⟨w2, h2', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvr1 hRel,
    encode, wires, output, rows, hDec, hOut, hValid, hSigned, hDer, hMemo, hCells, hRep⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq6_physical`. -/
theorem ix_to_aiur_forward_sq1_to_sq6_physical_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
          physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq6_physical Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock compiled physical hFind hRes fw dom hstd hne hexpOk hns
    hOrigFree hLinked hComp hKern hBytes hCodec hCont hCompat hBound hCap

/-- **Headline End-to-End Squares 1 → 6 Forward Simulation into Certified Chip Grouping
(`ix_to_aiur_forward_sq1_to_sq6_grouped`)**: all the way to
`Grouping.Plan.Derives (Circuit.Erasure.rawROM wrom) ...` with ZERO `ptrEqFree` restriction! -/
theorem ix_to_aiur_forward_sq1_to_sq6_grouped (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {id : String → Except String Nat} (plan : Grouping.Plan physical.system id)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          plan.Derives (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  obtain ⟨encode, wires, output, _, hDec, hOut, hValid, hSigned, _, _, hGrouped, hCells, hRep⟩ :=
    modulesArtifact_physical_all_complete_exact compiled physical hFind
      (hRes.symm ▸ ev2Exact) (hCap w2 h2' ev2Exact)
  exact ⟨w2, h2', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvr1 hRel,
    encode, wires, output, hDec, hOut, hValid, hSigned, hGrouped id plan, hCells, hRep⟩

/-- **Headline End-to-End Squares 1 → 6 Forward Simulation WITH `PtrEqReflect` Wrappers
(`ptrEqFree = false`!) (`ix_to_aiur_forward_sq1_to_sq6_ptrEq`)**:
composes `SourceForward.ix_to_aiur_forward_sq1_to_sq5` (Squares 1 → 5 on unwrapped `sRun`),
lifts via `evalFn_lift_to_exact_with_ptrEqWraps` into a `PtrEqReflect`-wrapped `Modules.Prepared`
(where wrapped functions execute `TypedLower.ptrEqWrapperBody` calling `.builtin .ptrEq`, so
`compiled.specialized.program.ptrEqFree = false`!), and drives it all the way to
`Physical.Prepared.checkMemo = .ok ()`, `wrom.Valid`, `HeapCells`, `Represents`, and `BTVR`! -/
theorem ix_to_aiur_forward_sq1_to_sq6_ptrEq (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig sRun : Generic.Source F}
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm)
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    {wrapNames : List String}
    (htyped : ∀ t c, sRun.world.typed t c = true → prepared.environment.source.world.typed t c = true)
    (hconst : ∀ nm t pat, sRun.world.constant nm t = .ok pat →
      prepared.environment.source.world.constant nm t = .ok pat)
    (hdepth : sRun.world.constDepth ≤ prepared.environment.source.world.constDepth)
    (hUnboundWrap : ∀ nm h1 h2 args1 args2 types locals1 body,
      isBoundSymbol wrapNames nm = false →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      sRun.world.prepare nm args1 = .ok (types, locals1, body) →
      body.genericPtrEqFree = true ∧
      ∃ locals2,
        EnvRel h1 h2 locals1 locals2 ∧
        prepared.environment.source.world.prepare nm args2 = .ok (types, locals2, body))
    (hWraps : ∀ nm, isBoundSymbol wrapNames nm = true →
      PtrEqWrapBridge sRun.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep P4 cert bigPlan g) (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
          physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨_, wRun, hRun', hexpRep, hexpBN, _, evRun, hbtvrRun⟩ :=
    ix_to_aiur_forward_sq1_to_sq5 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
      hLinked hComp hKern hBytes hCodec hCont hCompat hBound
  obtain ⟨wWrap, hWrap', _, hRelWrap, evWrapExact⟩ :=
    evalFn_lift_to_exact_with_ptrEqWraps (wrapNames := wrapNames) (boundNames := [])
      htyped hconst hdepth
      (fun nm h1 h2 a1 a2 ts l1 b hnw _ hArgs hp => hUnboundWrap nm h1 h2 a1 a2 ts l1 b hnw hArgs hp)
      hWraps (fun _ _ hb => by simp [isBoundSymbol_nil] at hb)
      (heapValRel_fieldList [] [] ns) evRun
  obtain ⟨encode, wires, output, rows, hDec, hOut, hValid, hSigned, hDer, hMemo, _, hCells, hRep⟩ :=
    modulesArtifact_physical_all_complete_exact compiled physical hFind
      (hRes.symm ▸ evWrapExact) (hCap wWrap hWrap' evWrapExact)
  exact ⟨wWrap, hWrap', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvrRun hRelWrap,
    encode, wires, output, rows, hDec, hOut, hValid, hSigned, hDer, hMemo, hCells, hRep⟩

end EndToEndSq1ToSq6Forward

/-! ## 4. Concrete Goldilocks Non-Vacuity Witness (`sq6_forward_nonvacuous`) -/

section GoldilocksNonVacuityWitness

open Aiur.Optimized

private abbrev WitnessF := Aiur.Library.U32.Goldilocks.F

/-- Minimal optimizer config retaining the certified compiler + identity layout +
identity deduplication path so all certificates verify directly in the kernel
without `native_decide`. -/
private def sq6BridgeConfig : Aiur.Optimized.Config := {
  maxDegree := 3
  shareAuxiliaries := false
  eliminateSelectors := false
  propagateScopes := false
  simplifyConstraints := false
  propagateValues := false
  mergeLookups := false
  deduplicate := false
}

/-- Concrete `PtrEqWrapSpec` targeting `Prog::f1` (fid 1, 0 prefix params, returning `Prog::E0::C0`). -/
def sq6BridgeWrapSpec : PtrEqWrapSpec := {
  fid := 1
  prefixLen := 0
  dataId := 0
  retEnumId := 0
  trueCtor := default
  trueIdx := 0
  trueNm := "C0"
}

private def sq6E0DeclUnqual : Generic.EnumDecl :=
  { name := "E0", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }

private def sq6E0DeclQual : Generic.EnumDecl :=
  { name := "Prog::E0", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }

private def sq6E0Core : Aiur.EnumDecl :=
  { name := "Prog::E0", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }

private def sq6F0BodyUnqual : Generic.Expr WitnessF :=
  .letValue (.bind "p") (.store (.literal 42))
    (.letValue .wildcard (.call "f1" (some []) [.var "p", .var "p"])
      (.var "p"))

private def sq6F0BodyQual : Generic.Expr WitnessF :=
  .letValue (.bind "p") (.store (.literal 42))
    (.letValue .wildcard (.call "Prog::f1" (some []) [.var "p", .var "p"])
      (.var "p"))

private def sq6F0Unqual : Generic.Function WitnessF := {
  name := "f0"
  params := []
  result := .ptr .field
  body := sq6F0BodyUnqual
}

private def sq6F1WrapUnqual : Generic.Function WitnessF := {
  name := "f1"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .named "E0" []
  body := (ptrEqWrapperBody sq6BridgeWrapSpec ["p0", "p1"] "p0" "p1").map (Nat.cast : Nat → WitnessF)
}

private def sq6F1SlowUnqual : Generic.Function WitnessF := {
  name := "f1_slow"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .named "E0" []
  body := .construct "E0" (some []) "C0" []
}

private def sq6F0Gen : Generic.Function WitnessF := {
  name := "Prog::f0"
  params := []
  result := .ptr .field
  body := sq6F0BodyQual
}

private def sq6F1OrigGen : Generic.Function WitnessF := {
  name := "Prog::f1"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .named "Prog::E0" []
  body := .construct "Prog::E0" (some []) "C0" []
}

private def sq6F1WrapGen : Generic.Function WitnessF := {
  name := "Prog::f1"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .named "Prog::E0" []
  body := qualifyExprF WitnessF (ptrEqWrapperBody sq6BridgeWrapSpec ["p0", "p1"] "p0" "p1")
}

private def sq6F1SlowGen : Generic.Function WitnessF := {
  name := "Prog::f1_slow"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .named "Prog::E0" []
  body := .construct "Prog::E0" (some []) "C0" []
}

/-- Concrete `IxCC.AiurBackend.Lower.Fn` witness for `Prog::f1` (`PtrEqReflect` wrapper),
exercising S6-04 `World.checkTypedFunction` → `TypedForward.WorldProvidesFnWellFormed`. -/
def sq6F1WrapLowerFn : Lower.Fn := {
  name := "f1"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .named "E0" []
  body := ptrEqWrapperBody sq6BridgeWrapSpec ["p0", "p1"] "p0" "p1"
}

/-- Pre-wrap (`ptrEqFree = true`) generic program: `Prog::f0` stores `42`, calls `Prog::f1(p, p)`,
and returns `p`. -/
def sq6BridgeOrigGenericProgram : Generic.Program WitnessF := {
  enums := [sq6E0DeclQual]
  functions := [sq6F0Gen, sq6F1OrigGen]
}

/-- Post-wrap (`ptrEqFree = false`) generic program where `Prog::f1` uses
`TypedLower.ptrEqWrapperBody` (`.builtin .ptrEq` fastpath + fallback to `Prog::f1_slow`). -/
def sq6BridgeWrapGenericProgram : Generic.Program WitnessF := {
  enums := [sq6E0DeclQual]
  functions := [sq6F0Gen, sq6F1WrapGen, sq6F1SlowGen]
}

/-- Concrete Goldilocks `Modules.Program` containing `"Prog::E0"`, `"Prog::f0"`,
the `PtrEqReflect`-wrapped `"Prog::f1"`, and `"Prog::f1_slow"`. -/
def sq6BridgeProgram : Modules.Program WitnessF := {
  signatures := []
  modules := [{
    name := "Prog"
    body := .definitions {
      program := {
        enums := [sq6E0DeclUnqual]
        functions := [sq6F0Unqual, sq6F1WrapUnqual, sq6F1SlowUnqual]
      }
    }
  }]
}

private theorem sq6Bridge_emptyTablesChecked :
    typecheck ({ functions := [] } : Aiur.Program WitnessF) = .ok () := by
  simp [typecheck, checkDeclarations, duplicateName, findDuplicate, checkTables,
    Except.mapError, pure, Except.pure, bind, Except.bind]

/-- Pre-wrap checked generic source (`checkSourcePtrEqFree = true`). -/
def sq6BridgeOrigSource : Generic.Source WitnessF := {
  program := sq6BridgeOrigGenericProgram
  tables := { functions := [] }
  tablesChecked := sq6Bridge_emptyTablesChecked
}

/-- Post-wrap checked generic source (`ptrEqFree = false`). -/
def sq6BridgeWrapSource : Generic.Source WitnessF := {
  program := sq6BridgeWrapGenericProgram
  tables := { functions := [] }
  tablesChecked := sq6Bridge_emptyTablesChecked
}

private theorem sq6_natDigits_0 : natDigits 0 = ['0'] := by rw [natDigits]; rfl
private theorem sq6_natDigits_1 : natDigits 1 = ['1'] := by rw [natDigits]; rfl
private theorem sq6_enumQName_0 : enumQName 0 = "Prog::E0" := by
  simp [enumQName, qualified, moduleName, TypedRep.enumName, sq6_natDigits_0]
private theorem sq6_qual_funName_1 : qualified (funName 1) = "Prog::f1" := by
  simp [qualified, moduleName, funName, sq6_natDigits_1]
private theorem sq6_qual_slowFunName_1 : qualified (slowFunName 1) = "Prog::f1_slow" := by
  simp [qualified, moduleName, slowFunName, sq6_natDigits_1]

private theorem sq6F1WrapGen_body_eq :
    sq6F1WrapGen.body =
      .matchValue (.builtin .ptrEq [.var "p0", .var "p1"])
        [ (.literal 1, .construct "Prog::E0" (some []) "C0" [])
        , (.wildcard, .call "Prog::f1_slow" (some []) [.var "p0", .var "p1"]) ] := by
  simp only [sq6F1WrapGen, ptrEqWrapperBody, sq6BridgeWrapSpec, Lower.matchE, Lower.callE, Lower.vE,
    qualifyExprF, qualifyExpr, qualifyPat, Generic.Expr.map, Generic.Pattern.map,
    TypedBackward.qualifyName_enumName, TypedBackward.qualifyName_slowFunName,
    sq6_enumQName_0, sq6_qual_slowFunName_1,
    Option.map_some, List.map_cons, List.map_nil, Nat.cast_one]

private theorem sq6_ofSymbol_f0 : Generic.Instance.ofSymbol "Prog::f0" = .ok ⟨"Prog::f0", []⟩ := by
  simp [Generic.Instance.ofSymbol]

private theorem sq6_ofSymbol_f1 : Generic.Instance.ofSymbol "Prog::f1" = .ok ⟨"Prog::f1", []⟩ := by
  simp [Generic.Instance.ofSymbol]

private theorem sq6_ofSymbol_f1Slow :
    Generic.Instance.ofSymbol "Prog::f1_slow" = .ok ⟨"Prog::f1_slow", []⟩ := by
  simp [Generic.Instance.ofSymbol]

private theorem sq6_ofSymbol_E0 : Generic.Instance.ofSymbol "Prog::E0" = .ok ⟨"Prog::E0", []⟩ := by
  simp [Generic.Instance.ofSymbol]

private theorem sq6_wrap_enum?_E0 :
    sq6BridgeWrapGenericProgram.enum? "Prog::E0" = some sq6E0Core := by
  unfold Generic.Program.enum?
  rw [sq6_ofSymbol_E0]
  simp [sq6BridgeWrapGenericProgram, Generic.resolveEnum, Generic.Program.findEnum?,
    Generic.Program.nominals, Generic.arguments, sq6E0DeclQual, sq6E0Core,
    Generic.Instance.symbol, Except.toOption, bind, Except.bind, pure, Except.pure]

private theorem sq6_orig_enum?_E0 :
    sq6BridgeOrigGenericProgram.enum? "Prog::E0" = some sq6E0Core := by
  unfold Generic.Program.enum?
  rw [sq6_ofSymbol_E0]
  simp [sq6BridgeOrigGenericProgram, Generic.resolveEnum, Generic.Program.findEnum?,
    Generic.Program.nominals, Generic.arguments, sq6E0DeclQual, sq6E0Core,
    Generic.Instance.symbol, Except.toOption, bind, Except.bind, pure, Except.pure]

private theorem sq6_orig_sourceFn_f0 :
    sq6BridgeOrigGenericProgram.sourceFunction? "Prog::f0" =
      some ⟨[], [], sq6F0Gen.body⟩ := by
  unfold Generic.Program.sourceFunction?
  rw [sq6_ofSymbol_f0]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  simp [sq6BridgeOrigGenericProgram, Generic.Program.findFunction?, sq6F0Gen, harg,
    Except.toOption, bind, Option.bind, pure]

private theorem sq6_orig_sourceFn_f1 :
    sq6BridgeOrigGenericProgram.sourceFunction? "Prog::f1" =
      some ⟨[], [("p0", .ptr .field), ("p1", .ptr .field)], sq6F1OrigGen.body⟩ := by
  unfold Generic.Program.sourceFunction?
  rw [sq6_ofSymbol_f1]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  simp [sq6BridgeOrigGenericProgram, Generic.Program.findFunction?, sq6F1OrigGen, sq6F0Gen, harg,
    Generic.Ty.subst, Generic.Ty.toCore, Except.toOption, bind, Option.bind, pure]

private theorem sq6_wrap_sourceFn_f0 :
    sq6BridgeWrapGenericProgram.sourceFunction? "Prog::f0" =
      some ⟨[], [], sq6F0Gen.body⟩ := by
  unfold Generic.Program.sourceFunction?
  rw [sq6_ofSymbol_f0]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  simp [sq6BridgeWrapGenericProgram, Generic.Program.findFunction?, sq6F0Gen, harg,
    Except.toOption, bind, Option.bind, pure]

private theorem sq6_wrap_sourceFn_f1 :
    sq6BridgeWrapGenericProgram.sourceFunction? "Prog::f1" =
      some ⟨[], [("p0", .ptr .field), ("p1", .ptr .field)], sq6F1WrapGen.body⟩ := by
  unfold Generic.Program.sourceFunction?
  rw [sq6_ofSymbol_f1]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  simp [sq6BridgeWrapGenericProgram, Generic.Program.findFunction?, sq6F1WrapGen, sq6F0Gen, harg,
    Generic.Ty.subst, Generic.Ty.toCore, Except.toOption, bind, Option.bind, pure]

private theorem sq6_wrap_sourceFn_f1Slow :
    sq6BridgeWrapGenericProgram.sourceFunction? "Prog::f1_slow" =
      some ⟨[], [("p0", .ptr .field), ("p1", .ptr .field)], sq6F1SlowGen.body⟩ := by
  unfold Generic.Program.sourceFunction?
  rw [sq6_ofSymbol_f1Slow]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  simp [sq6BridgeWrapGenericProgram, Generic.Program.findFunction?, sq6F1SlowGen, sq6F1WrapGen,
    sq6F0Gen, harg, Generic.Ty.subst, Generic.Ty.toCore, Except.toOption, bind, Option.bind, pure]

/-- Pre-wrap source passes the computable `checkSourcePtrEqFree` checker. -/
theorem sq6BridgeOrig_checkPtrEqFree : checkSourcePtrEqFree sq6BridgeOrigSource = true := by
  simp [checkSourcePtrEqFree, sq6BridgeOrigSource, sq6BridgeOrigGenericProgram,
    sq6F0Gen, sq6F0BodyQual, sq6F1OrigGen, Generic.Expr.genericPtrEqFree]

/-- S6-04 positive control: `World.checkTypedFunction` accepts the `PtrEqReflect`-wrapped
`Prog::f1` function, discharging `TypedForward.WorldProvidesFnWellFormed` via
`worldProvidesFnWellFormed_of_checkTypedFunction`. -/
theorem sq6Bridge_checkTypedFunction_f1 :
    World.checkTypedFunction sq6BridgeWrapSource sq6F1WrapLowerFn = true := by
  have hqE0 : qualifyName "E0" = "Prog::E0" := by
    simp [qualifyName, Lower.hasDoubleColon, qualified, moduleName]
  simp [World.checkTypedFunction, World.checkTypedFn, World.qualifyTyToCore,
    sq6BridgeWrapSource, sq6F1WrapLowerFn, sq6BridgeWrapGenericProgram,
    Generic.Program.findFunction?, sq6F0Gen, sq6F1WrapGen, qualified, moduleName,
    qualifyExprF, Generic.Ty.toCore, Generic.Instance.symbol, hqE0]

/-- Pre-wrap Square 5 `EvalFn` derivation on `sq6BridgeOrigSource` for `"Prog::f0"`. -/
theorem sq6BridgeOrig_evalFn :
    EvalFn sq6BridgeOrigSource.world "Prog::f0" [] [] (.ptr .field 0) [.field 42] := by
  have hp0 : sq6BridgeOrigSource.world.prepare "Prog::f0" [] = .ok ([], [], sq6F0Gen.body) := by
    unfold Generic.Source.world Generic.sourceWorld
    simp only [sq6BridgeOrigSource, sq6_orig_sourceFn_f0]
    simp [Generic.SourceFunction.prepare]
  have hp1 : sq6BridgeOrigSource.world.prepare "Prog::f1" [.ptr .field 0, .ptr .field 0] =
      .ok ([], [("p0", .ptr .field 0), ("p1", .ptr .field 0)], sq6F1OrigGen.body) := by
    unfold Generic.Source.world Generic.sourceWorld
    simp only [sq6BridgeOrigSource, sq6_orig_sourceFn_f1]
    simp [Generic.SourceFunction.prepare, Generic.wellFormed, Value.type]
  have ev1 : EvalFn sq6BridgeOrigSource.world "Prog::f1" [.ptr .field 0, .ptr .field 0]
      [.field 42] (.construct "Prog::E0" "C0" []) [.field 42] := by
    refine .intro hp1 ?_
    simpa [sq6F1OrigGen, instanceName, Instance.symbol] using
      (EvalExpr.construct (world := sq6BridgeOrigSource.world) (types := [])
        (locals := [("p0", .ptr .field 0), ("p1", .ptr .field 0)])
        (name := "Prog::E0") (args := some []) (ctor := "C0") (before := [.field 42]) .nil)
  have evStore : EvalExpr sq6BridgeOrigSource.world [] [] (.store (.literal 42)) []
      (.ptr .field 0) [.field 42] := by
    simpa [Value.type] using
      (EvalExpr.store (world := sq6BridgeOrigSource.world) (types := []) (locals := [])
        (before := []) EvalExpr.literal : EvalExpr sq6BridgeOrigSource.world [] []
          (.store (.literal 42)) [] (Value.ptr (Value.field (42 : WitnessF)).type 0) [.field 42])
  have hmStore : sq6BridgeOrigSource.world.matchPattern [] [.field 42] (.bind "p")
      (Value.ptr .field 0) = .ok (some [("p", Value.ptr .field 0)]) := by
    simp [World.matchPattern, matchPatternWith]
  have evCall : EvalExpr sq6BridgeOrigSource.world [] [("p", .ptr .field 0)]
      (.call "Prog::f1" (some []) [.var "p", .var "p"]) [.field 42]
      (.construct "Prog::E0" "C0" []) [.field 42] := by
    refine .call (.cons (.var rfl) (.cons (.var rfl) .nil)) ?_
    simpa [instanceName, Instance.symbol] using ev1
  have hmCall : sq6BridgeOrigSource.world.matchPattern [] [.field 42] .wildcard
      (.construct "Prog::E0" "C0" []) = .ok (some []) := by
    simp [World.matchPattern, matchPatternWith]
  have evVar : EvalExpr sq6BridgeOrigSource.world [] [("p", .ptr .field 0)]
      (.var "p") [.field 42] (.ptr .field 0) [.field 42] := .var rfl
  exact .intro hp0 (.letValue evStore hmStore (.letValue evCall hmCall evVar))

/-- Genuine `PtrEqWrapBridge` linking unwrapped `sq6BridgeOrigSource` to the
`PtrEqReflect`-wrapped `sq6BridgeWrapSource` for any symbol denoting `"Prog::f1"`. -/
theorem sq6Bridge_ptrEqWrapBridge_of_bound (nm : String)
    (hb : isBoundSymbol ["Prog::f1"] nm = true) :
    PtrEqWrapBridge sq6BridgeOrigSource.world sq6BridgeWrapSource.world nm := by
  have hsfEquiv : ∀ sf, sq6BridgeOrigGenericProgram.sourceFunction? nm = some sf →
      sf = ⟨[], [("p0", .ptr .field), ("p1", .ptr .field)], sq6F1OrigGen.body⟩ ∧
      sq6BridgeWrapGenericProgram.sourceFunction? nm =
        some ⟨[], [("p0", .ptr .field), ("p1", .ptr .field)], sq6F1WrapGen.body⟩ := by
    intro sf hsf
    unfold Generic.Program.sourceFunction? at hsf ⊢
    cases hof : Instance.ofSymbol nm with
    | error _ => rw [hof] at hsf; simp [Except.toOption] at hsf
    | ok key =>
      have hkName : key.name = "Prog::f1" := by
        unfold isBoundSymbol at hb
        simp only [Bool.or_eq_true, List.mem_singleton, decide_eq_true_eq] at hb
        rcases hb with rfl | hinst
        · rw [sq6_ofSymbol_f1] at hof; injection hof with hk; cases hk; rfl
        · rw [hof] at hinst; simpa using hinst
      rw [hof] at hsf
      simp only [Except.toOption, bind, Option.bind] at hsf ⊢
      have hffO : sq6BridgeOrigGenericProgram.findFunction? key.name = some sq6F1OrigGen := by
        rw [hkName]; simp [sq6BridgeOrigGenericProgram, Generic.Program.findFunction?, sq6F0Gen, sq6F1OrigGen]
      have hffW : sq6BridgeWrapGenericProgram.findFunction? key.name = some sq6F1WrapGen := by
        rw [hkName]; simp [sq6BridgeWrapGenericProgram, Generic.Program.findFunction?, sq6F0Gen, sq6F1WrapGen]
      rw [hffO] at hsf; rw [hffW]
      cases key with
      | mk kn kt =>
        cases kt with
        | nil =>
          have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
          simp only [sq6F1OrigGen, sq6F1WrapGen, harg, List.map_cons, List.map_nil,
            Generic.Ty.subst, Generic.Ty.toCore, pure, Option.some.injEq] at hsf ⊢
          exact ⟨hsf.symm, trivial⟩
        | cons _ _ =>
          simp [sq6F1OrigGen, Generic.arguments] at hsf
  refine ⟨sq6BridgeWrapSpec, [], "p0", "p1", by decide, rfl, ?_, ?_⟩
  · intro h1 h2 args1 args2 types locals1 body hArgs hp
    have hFree := world_prepare_genericPtrEqFree_of_check sq6BridgeOrig_checkPtrEqFree
      nm args1 types locals1 body hp
    unfold Generic.Source.world Generic.sourceWorld at hp
    dsimp only [sq6BridgeOrigSource] at hp
    cases hsf : sq6BridgeOrigGenericProgram.sourceFunction? nm with
    | none =>
      rw [hsf] at hp
      simp [Aiur.lookupMap, Aiur.Program.findMap?, bind, Except.bind] at hp
    | some sf =>
      obtain ⟨rfl, hsfW⟩ := hsfEquiv sf hsf
      rw [hsf] at hp
      simp only [Generic.SourceFunction.prepare] at hp
      split at hp
      · next hchk =>
        injection hp with hok
        have hts : types = [] := by cases hok; rfl
        have hloc : locals1 = ["p0", "p1"].zip args1 := by cases hok; rfl
        have hbd : body = sq6F1OrigGen.body := by cases hok; rfl
        subst hts; subst hloc; subst hbd
        have htyMap := hchk.1
        cases args1 with
        | nil => simp at htyMap
        | cons u1 rest1 =>
          cases rest1 with
          | nil => simp at htyMap
          | cons u2 rest2 =>
            cases rest2 with
            | cons _ _ => simp at htyMap
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at htyMap
              obtain ⟨ht1, ht2⟩ := htyMap
              cases u1 with
              | field _ | tuple _ | construct _ _ _ => simp [Value.type] at ht1
              | ptr ty1 b1 =>
                simp only [Value.type, Aiur.Ty.ptr.injEq] at ht1; subst ht1
                cases u2 with
                | field _ | tuple _ | construct _ _ _ => simp [Value.type] at ht2
                | ptr ty2 b2 =>
                  simp only [Value.type, Aiur.Ty.ptr.injEq] at ht2; subst ht2
                  cases hArgs with
                  | cons hr1 hrest =>
                    cases hrest with
                    | cons hr2 hnil =>
                      cases hnil with
                      | nil =>
                        cases hr1 with
                        | ptr h1b1 h2a1 hty1 hty2 hv1 =>
                          rename_i a1 _ _
                          cases hr2 with
                          | ptr h1b2 h2a2 hty3 hty4 hv2 =>
                            rename_i a2 _ _
                            have ha1 := (List.getElem?_eq_some_iff.mp h2a1).1
                            have ha2 := (List.getElem?_eq_some_iff.mp h2a2).1
                            refine ⟨hFree, ⟨[], .field, a1, a2, rfl, ha1, ha2, rfl, ?_⟩,
                              ⟨[("p0", .ptr .field a1), ("p1", .ptr .field a2)], ?_, ?_⟩⟩
                            · unfold Generic.Source.world Generic.sourceWorld
                              dsimp only [sq6BridgeWrapSource]
                              rw [hsfW]
                              simp only [Generic.SourceFunction.prepare, sq6F1WrapGen,
                                Generic.wellFormed, Value.type, List.map_cons, List.map_nil,
                                List.all_cons, List.all_nil, id_eq, Bool.and_self, and_self,
                                ↓reduceIte, List.nil_append, List.zip_cons_cons, List.zip_nil_right]
                            · exact .cons ⟨rfl, .ptr h1b1 h2a1 hty1 hty2 hv1⟩
                                (.cons ⟨rfl, .ptr h1b2 h2a2 hty3 hty4 hv2⟩ .nil)
                            · unfold Generic.Source.world Generic.sourceWorld
                              simp only [sq6BridgeWrapSource, sq6BridgeWrapSpec,
                                sq6_qual_slowFunName_1, sq6_wrap_sourceFn_f1Slow,
                                Generic.SourceFunction.prepare, sq6F1SlowGen, sq6F1OrigGen,
                                Generic.wellFormed, Value.type, List.map_cons, List.map_nil,
                                List.all_cons, List.all_nil, id_eq, Bool.and_self, and_self,
                                ↓reduceIte, List.zip_cons_cons, List.zip_nil_right]
      · cases hp
  · intro h1 h1' pfx1 u1 u2 r1 hpfx _ ev
    cases pfx1 with
    | cons _ _ => cases hpfx
    | nil =>
      cases ev with
      | intro hp hb =>
        unfold Generic.Source.world Generic.sourceWorld at hp
        dsimp only [sq6BridgeOrigSource] at hp
        cases hsf : sq6BridgeOrigGenericProgram.sourceFunction? nm with
        | none =>
          rw [hsf] at hp
          simp [Aiur.lookupMap, Aiur.Program.findMap?, bind, Except.bind] at hp
        | some sf =>
          obtain ⟨rfl, _⟩ := hsfEquiv sf hsf
          rw [hsf] at hp
          simp only [Generic.SourceFunction.prepare] at hp
          split at hp
          · injection hp with hok
            cases hok
            cases hb with
            | construct hxs =>
              cases hxs
              simp [sq6_enumQName_0, sq6BridgeWrapSpec, instanceName, Instance.symbol]
          · cases hp
      | returned hp hb =>
        unfold Generic.Source.world Generic.sourceWorld at hp
        dsimp only [sq6BridgeOrigSource] at hp
        cases hsf : sq6BridgeOrigGenericProgram.sourceFunction? nm with
        | none =>
          rw [hsf] at hp
          simp [Aiur.lookupMap, Aiur.Program.findMap?, bind, Except.bind] at hp
        | some sf =>
          obtain ⟨rfl, _⟩ := hsfEquiv sf hsf
          rw [hsf] at hp
          simp only [Generic.SourceFunction.prepare] at hp
          split at hp
          · injection hp with hok
            cases hok
            cases hb with
            | fromConstruct hxs => cases hxs
          · cases hp

/-- Concrete `PtrEqWrapBridge` at `"Prog::f1"`. -/
theorem sq6Bridge_ptrEqWrapBridge :
    PtrEqWrapBridge sq6BridgeOrigSource.world sq6BridgeWrapSource.world "Prog::f1" :=
  sq6Bridge_ptrEqWrapBridge_of_bound "Prog::f1" (by simp [isBoundSymbol])

/-- Lifting `sq6BridgeOrig_evalFn` across `PtrEqWrapBridge` using OUR
`evalFn_lift_to_exact_with_ptrEqWraps` yields an exact-address `SourceSemantics.ExactEvalFn`
derivation on the `PtrEqReflect`-wrapped world `sq6BridgeWrapSource`. -/
theorem sq6BridgeWrap_exactEvalFn_lift :
    ∃ r2 h2', Heap.Extends [] h2' ∧ HeapValRel [.field 42] h2' (.ptr .field 0) r2 ∧
      SourceSemantics.ExactEvalFn sq6BridgeWrapSource.world "Prog::f0" [] [] r2 h2' := by
  refine evalFn_lift_to_exact_with_ptrEqWraps
    (wOrig := sq6BridgeOrigSource.world) (wWrap := sq6BridgeWrapSource.world)
    (wrapNames := ["Prog::f1"]) (boundNames := [])
    ?_ ?_ (Nat.le_refl _) ?_ ?_ (fun _ _ hb => by simp [isBoundSymbol_nil] at hb)
    .nil sq6BridgeOrig_evalFn
  · intro t c ht
    have henum : sq6BridgeOrigGenericProgram.enum? = sq6BridgeWrapGenericProgram.enum? := by
      funext nm; rfl
    unfold Generic.Source.world Generic.sourceWorld Generic.hasType at ht ⊢
    simpa [sq6BridgeOrigSource, sq6BridgeWrapSource, henum] using ht
  · intro nm t pat hc
    unfold Generic.Source.world Generic.sourceWorld at hc
    simp [sq6BridgeOrigSource, sq6BridgeOrigGenericProgram, Generic.elaborateConst,
      Generic.Consts.lookup, Except.mapError, bind, Except.bind] at hc
  · intro nm h1 h2 args1 args2 types loc1 body hnw _ hArgs hp
    have hFree := world_prepare_genericPtrEqFree_of_check sq6BridgeOrig_checkPtrEqFree
      nm args1 types loc1 body hp
    unfold Generic.Source.world Generic.sourceWorld at hp
    dsimp only [sq6BridgeOrigSource] at hp
    cases hsf : sq6BridgeOrigGenericProgram.sourceFunction? nm with
    | none =>
      rw [hsf] at hp
      simp [Aiur.lookupMap, Aiur.Program.findMap?, bind, Except.bind] at hp
    | some sf =>
      have hsf0 : sf = ⟨[], [], sq6F0Gen.body⟩ ∧
          sq6BridgeWrapGenericProgram.sourceFunction? nm = some ⟨[], [], sq6F0Gen.body⟩ := by
        unfold Generic.Program.sourceFunction? at hsf ⊢
        cases hof : Instance.ofSymbol nm with
        | error _ => rw [hof] at hsf; simp [Except.toOption] at hsf
        | ok key =>
          rw [hof] at hsf
          simp only [Except.toOption, bind, Option.bind] at hsf ⊢
          cases hff : sq6BridgeOrigGenericProgram.findFunction? key.name with
          | none => rw [hff] at hsf; simp at hsf
          | some f =>
            simp only [sq6BridgeOrigGenericProgram, Generic.Program.findFunction?,
              List.find?, sq6F0Gen, sq6F1OrigGen] at hff
            cases hk0 : ("Prog::f0" == key.name) with
            | true =>
              have hk0' : key.name = "Prog::f0" := (beq_iff_eq.mp hk0).symm
              simp only [hk0, Option.some.injEq] at hff; subst hff
              have hffO : sq6BridgeOrigGenericProgram.findFunction? key.name = some sq6F0Gen := by
                rw [hk0']; simp [sq6BridgeOrigGenericProgram, Generic.Program.findFunction?, sq6F0Gen]
              have hffW : sq6BridgeWrapGenericProgram.findFunction? key.name = some sq6F0Gen := by
                rw [hk0']; simp [sq6BridgeWrapGenericProgram, Generic.Program.findFunction?, sq6F0Gen]
              rw [hffO] at hsf; rw [hffW]
              cases key with
              | mk kn kt =>
                cases kt with
                | nil =>
                  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
                  simp only [sq6F0Gen, harg, List.map_nil, pure, Option.some.injEq] at hsf ⊢
                  exact ⟨hsf.symm, trivial⟩
                | cons _ _ => simp [sq6F0Gen, Generic.arguments] at hsf
            | false =>
              simp only [hk0] at hff
              cases hk1 : ("Prog::f1" == key.name) with
              | true =>
                have hk1' : key.name = "Prog::f1" := (beq_iff_eq.mp hk1).symm
                exfalso
                unfold isBoundSymbol at hnw
                rw [hof] at hnw
                simp [hk1'] at hnw
              | false => simp [hk1] at hff
      obtain ⟨rfl, hsfW⟩ := hsf0
      rw [hsf] at hp
      simp only [Generic.SourceFunction.prepare] at hp
      split at hp
      · next hchk =>
        injection hp with hok
        have hts : types = [] := by cases hok; rfl
        have hloc : loc1 = [] := by cases hok; rfl
        have hbd : body = sq6F0Gen.body := by cases hok; rfl
        subst hts; subst hloc; subst hbd
        have ha1 : args1 = [] := by cases args1 <;> simp_all
        subst ha1
        cases hArgs
        refine ⟨hFree, [], .nil, ?_⟩
        unfold Generic.Source.world Generic.sourceWorld
        dsimp only [sq6BridgeWrapSource]
        rw [hsfW]
        simp [Generic.SourceFunction.prepare]
      · cases hp
  · intro nm hmem
    exact sq6Bridge_ptrEqWrapBridge_of_bound nm hmem

/-- Direct exact-address evaluation of `"Prog::f0"` on the `PtrEqReflect`-wrapped world
`sq6BridgeWrapSource` via OUR `evalFn_ptrEqWrapper_exact`, witnessing exact output
`.ptr .field 0` and heap `[.field 42]`. -/
theorem sq6BridgeWrap_exactEvalFn :
    SourceSemantics.ExactEvalFn sq6BridgeWrapSource.world "Prog::f0" [] []
      (.ptr .field 0) [.field 42] := by
  have hp0 : sq6BridgeWrapSource.world.prepare "Prog::f0" [] = .ok ([], [], sq6F0Gen.body) := by
    unfold Generic.Source.world Generic.sourceWorld
    simp [sq6BridgeWrapSource, sq6_wrap_sourceFn_f0, Generic.SourceFunction.prepare]
  have hp1 : sq6BridgeWrapSource.world.prepare "Prog::f1" [.ptr .field 0, .ptr .field 0] =
      .ok ([], [("p0", .ptr .field 0), ("p1", .ptr .field 0)], sq6F1WrapGen.body) := by
    unfold Generic.Source.world Generic.sourceWorld
    simp [sq6BridgeWrapSource, sq6_wrap_sourceFn_f1, Generic.SourceFunction.prepare,
      Generic.wellFormed, Value.type]
  have ev1 : SourceSemantics.ExactEvalFn sq6BridgeWrapSource.world "Prog::f1"
      [.ptr .field 0, .ptr .field 0] [.field 42] (.construct "Prog::E0" "C0" []) [.field 42] := by
    have hW := evalFn_ptrEqWrapper_exact
      (world := sq6BridgeWrapSource.world) (w := sq6BridgeWrapSpec)
      (pfxNames := []) (p0 := "p0") (p1 := "p1") (target := .field) (a1 := 0) (a2 := 0)
      (pfxWs := []) (h := [.field 42]) (by decide) rfl (by simp) (by simp)
      (by simpa [sq6BridgeWrapSpec, sq6_qual_funName_1, sq6F1WrapGen] using hp1)
      (rSlow := .construct "Prog::E0" "C0" []) (hSlow' := [.field 42])
      (fun hne => absurd rfl hne)
    simpa [sq6BridgeWrapSpec, sq6_qual_funName_1, sq6_enumQName_0] using hW
  have evStore : SourceSemantics.ExactEvalExpr sq6BridgeWrapSource.world [] []
      (.store (.literal 42)) [] (.ptr .field 0) [.field 42] := by
    simpa [Value.type] using
      (SourceSemantics.ExactEvalExpr.store (world := sq6BridgeWrapSource.world)
        (types := []) (locals := []) (before := []) .literal :
        SourceSemantics.ExactEvalExpr sq6BridgeWrapSource.world [] []
          (.store (.literal 42)) [] (Value.ptr (Value.field (42 : WitnessF)).type 0) [.field 42])
  have hmStore : sq6BridgeWrapSource.world.matchPattern [] [.field 42] (.bind "p")
      (Value.ptr .field 0) = .ok (some [("p", Value.ptr .field 0)]) := by
    simp [World.matchPattern, matchPatternWith]
  have evCall : SourceSemantics.ExactEvalExpr sq6BridgeWrapSource.world [] [("p", .ptr .field 0)]
      (.call "Prog::f1" (some []) [.var "p", .var "p"]) [.field 42]
      (.construct "Prog::E0" "C0" []) [.field 42] := by
    refine .call (.cons (.var rfl) (.cons (.var rfl) .nil)) ?_
    simpa [instanceName, Instance.symbol] using ev1
  have hmCall : sq6BridgeWrapSource.world.matchPattern [] [.field 42] .wildcard
      (.construct "Prog::E0" "C0" []) = .ok (some []) := by
    simp [World.matchPattern, matchPatternWith]
  have evVar : SourceSemantics.ExactEvalExpr sq6BridgeWrapSource.world [] [("p", .ptr .field 0)]
      (.var "p") [.field 42] (.ptr .field 0) [.field 42] := .var rfl
  exact .intro hp0 (.letValue evStore hmStore (.letValue evCall hmCall evVar))

-- Lowered core functions & program for `sq6BridgeWrapGenericProgram`.

private def sq6F0Core : Aiur.Function WitnessF := {
  name := "Prog::f0"
  params := []
  result := .ptr .field
  body :=
    .letValue (.bind "p") (.store (.literal 42))
      (.letValue .wildcard (.call "Prog::f1" [.var "p", .var "p"])
        (.var "p"))
}

private def sq6F1Core : Aiur.Function WitnessF := {
  name := "Prog::f1"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .enum "Prog::E0"
  body :=
    .matchValue
      (.letValue (.tuple [.bind "$ptrEqLeft", .bind "$ptrEqRight"])
        (.tuple [.var "p0", .var "p1"])
        (.ptrEq (.var "$ptrEqLeft") (.var "$ptrEqRight")))
      [ (.literal 1, .construct "Prog::E0" "C0" [])
      , (.wildcard, .call "Prog::f1_slow" [.var "p0", .var "p1"]) ]
}

private def sq6F1SlowCore : Aiur.Function WitnessF := {
  name := "Prog::f1_slow"
  params := [("p0", .ptr .field), ("p1", .ptr .field)]
  result := .enum "Prog::E0"
  body := .construct "Prog::E0" "C0" []
}

private def sq6BridgeCoreProgram : Aiur.Program WitnessF := {
  enums := [sq6E0Core]
  functions := [sq6F0Core, sq6F1Core, sq6F1SlowCore]
}

private theorem sq6Bridge_typecheck_core : typecheck sq6BridgeCoreProgram = .ok () := by
  simp [typecheck, sq6BridgeCoreProgram, sq6E0Core, sq6F0Core, sq6F1Core, sq6F1SlowCore,
    checkDeclarations, checkEnum, duplicateName, findDuplicate, checkTables, checkFunction,
    inferType, inferTypes, checkArms, checkPattern, patternTypes, patternTypesList, requireType,
    Ty.checkNames, Declarations.layout, Declarations.expand, Ty.layoutWith,
    Aiur.Program.findFunction?, Aiur.Program.findSignature?,
    Declarations.findEnum?, Declarations.findConstructor?,
    Except.mapError, pure, Except.pure, bind, Except.bind]

private theorem sq6_prep_expr_f0 :
    Generic.Preparation.expression sq6BridgeWrapGenericProgram 1 [] sq6F0Gen.body =
      .ok sq6F0Gen.body := by
  simp [sq6BridgeWrapGenericProgram, sq6F0Gen, sq6F0BodyQual, Generic.Preparation.expression,
    Generic.Preparation.pattern, pure, Except.pure, bind, Except.bind]

private theorem sq6_prep_expr_f1 :
    Generic.Preparation.expression sq6BridgeWrapGenericProgram 1 [] sq6F1WrapGen.body =
      .ok sq6F1WrapGen.body := by
  rw [sq6F1WrapGen_body_eq]
  simp [sq6BridgeWrapGenericProgram, Generic.Preparation.expression,
    Generic.Preparation.pattern, Generic.Builtin.subst, pure, Except.pure, bind, Except.bind]

private theorem sq6_prep_expr_f1Slow :
    Generic.Preparation.expression sq6BridgeWrapGenericProgram 1 [] sq6F1SlowGen.body =
      .ok sq6F1SlowGen.body := by
  simp [sq6BridgeWrapGenericProgram, sq6F1SlowGen, Generic.Preparation.expression,
    pure, Except.pure, bind, Except.bind]

private theorem sq6_ctrl_f0 :
    Generic.ControlLower.function sq6F0Gen.body [] = .ok sq6F0Gen.body := by
  simp [sq6F0Gen, sq6F0BodyQual, Generic.ControlLower.function, Generic.ControlLower.hasControl,
    pure, Except.pure]

private theorem sq6_ctrl_f1 :
    Generic.ControlLower.function sq6F1WrapGen.body ["p0", "p1"] = .ok sq6F1WrapGen.body := by
  rw [sq6F1WrapGen_body_eq]
  simp [Generic.ControlLower.function, Generic.ControlLower.hasControl, pure, Except.pure]

private theorem sq6_ctrl_f1Slow :
    Generic.ControlLower.function sq6F1SlowGen.body ["p0", "p1"] = .ok sq6F1SlowGen.body := by
  simp [sq6F1SlowGen, Generic.ControlLower.function, Generic.ControlLower.hasControl,
    pure, Except.pure]

private theorem sq6_lowerSafe_f0 : sq6F0Gen.body.lowerSafe [] := by
  simp [sq6F0Gen, sq6F0BodyQual, Generic.Expr.lowerSafe, Generic.PatternLowering.LetSafe,
    Generic.Pattern.toCore?]

private theorem sq6_lowerSafe_f1 : sq6F1WrapGen.body.lowerSafe [] := by
  rw [sq6F1WrapGen_body_eq]
  simp [Generic.Expr.lowerSafe, Generic.PatternLowering.MatchSafe, Generic.Pattern.toCore?]

private theorem sq6_lowerSafe_f1Slow : sq6F1SlowGen.body.lowerSafe [] := by
  simp [sq6F1SlowGen, Generic.Expr.lowerSafe]

private theorem sq6_lowerBody_f0 : sq6F0Gen.body.lower [] = sq6F0Core.body := by
  simp [sq6F0Gen, sq6F0BodyQual, sq6F0Core, Generic.Expr.lower,
    Generic.PatternLowering.lowerLet, Generic.Pattern.toCore?, Generic.Instance.symbol]

private theorem sq6_lowerBody_f1 : sq6F1WrapGen.body.lower [] = sq6F1Core.body := by
  rw [sq6F1WrapGen_body_eq]
  simp [sq6F1Core, Generic.Expr.lower, Generic.PatternLowering.lowerMatch,
    Generic.Pattern.toCore?, Generic.BuiltinLowering.expression, Generic.Instance.symbol]

private theorem sq6_lowerBody_f1Slow : sq6F1SlowGen.body.lower [] = sq6F1SlowCore.body := by
  simp [sq6F1SlowGen, sq6F1SlowCore, Generic.Expr.lower, Generic.Instance.symbol]

private theorem sq6_compilerFunction_f0 :
    sq6BridgeWrapSource.compilerFunction? "Prog::f0" = some sq6F0Core := by
  unfold Generic.Source.compilerFunction?
  rw [sq6_ofSymbol_f0]
  have hfind : sq6BridgeWrapGenericProgram.findFunction? "Prog::f0" = some sq6F0Gen := by
    simp [sq6BridgeWrapGenericProgram, sq6F0Gen, Generic.Program.findFunction?]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  have hfn : Generic.Preparation.function sq6BridgeWrapGenericProgram ⟨"Prog::f0", []⟩ =
      .ok sq6F0Core := by
    unfold Generic.Preparation.function
    rw [hfind]
    have htp : sq6F0Gen.typeParams = [] := rfl
    have hc : sq6BridgeWrapGenericProgram.consts.length + 1 = 1 := rfl
    have hp : sq6F0Gen.params = [] := rfl
    have hr : sq6F0Gen.result = .ptr .field := rfl
    simp only [htp, harg, hc, hp, bind, Except.bind, List.map_nil]
    rw [sq6_prep_expr_f0]; dsimp only
    rw [sq6_ctrl_f0]; dsimp only
    rw [decide_eq_true sq6_lowerSafe_f0]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sq6_lowerBody_f0, hr,
      Generic.Instance.symbol, Generic.Ty.subst, Generic.Ty.toCore, sq6F0Core,
      pure, Except.pure, List.isEmpty_nil]
  change (Except.ok ⟨"Prog::f0", []⟩ >>=
    Generic.Preparation.function sq6BridgeWrapGenericProgram).toOption = some sq6F0Core
  simp only [bind, Except.bind, hfn, Except.toOption]

private theorem sq6_compilerFunction_f1 :
    sq6BridgeWrapSource.compilerFunction? "Prog::f1" = some sq6F1Core := by
  unfold Generic.Source.compilerFunction?
  rw [sq6_ofSymbol_f1]
  have hfind : sq6BridgeWrapGenericProgram.findFunction? "Prog::f1" = some sq6F1WrapGen := by
    simp [sq6BridgeWrapGenericProgram, sq6F0Gen, sq6F1WrapGen, Generic.Program.findFunction?]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  have hfn : Generic.Preparation.function sq6BridgeWrapGenericProgram ⟨"Prog::f1", []⟩ =
      .ok sq6F1Core := by
    unfold Generic.Preparation.function
    rw [hfind]
    have htp : sq6F1WrapGen.typeParams = [] := rfl
    have hc : sq6BridgeWrapGenericProgram.consts.length + 1 = 1 := rfl
    have hp : sq6F1WrapGen.params = [("p0", .ptr .field), ("p1", .ptr .field)] := rfl
    have hr : sq6F1WrapGen.result = .named "Prog::E0" [] := rfl
    simp only [htp, harg, hc, hp, bind, Except.bind, List.map_cons, List.map_nil]
    rw [sq6_prep_expr_f1]; dsimp only
    rw [sq6_ctrl_f1]; dsimp only
    rw [decide_eq_true sq6_lowerSafe_f1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sq6_lowerBody_f1, hr,
      Generic.Instance.symbol, Generic.Ty.subst, Generic.Ty.toCore, sq6F1Core,
      pure, Except.pure, List.map_nil, List.isEmpty_nil]
  change (Except.ok ⟨"Prog::f1", []⟩ >>=
    Generic.Preparation.function sq6BridgeWrapGenericProgram).toOption = some sq6F1Core
  simp only [bind, Except.bind, hfn, Except.toOption]

private theorem sq6_compilerFunction_f1Slow :
    sq6BridgeWrapSource.compilerFunction? "Prog::f1_slow" = some sq6F1SlowCore := by
  unfold Generic.Source.compilerFunction?
  rw [sq6_ofSymbol_f1Slow]
  have hfind : sq6BridgeWrapGenericProgram.findFunction? "Prog::f1_slow" = some sq6F1SlowGen := by
    simp [sq6BridgeWrapGenericProgram, sq6F0Gen, sq6F1WrapGen, sq6F1SlowGen,
      Generic.Program.findFunction?]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  have hfn : Generic.Preparation.function sq6BridgeWrapGenericProgram ⟨"Prog::f1_slow", []⟩ =
      .ok sq6F1SlowCore := by
    unfold Generic.Preparation.function
    rw [hfind]
    have htp : sq6F1SlowGen.typeParams = [] := rfl
    have hc : sq6BridgeWrapGenericProgram.consts.length + 1 = 1 := rfl
    have hp : sq6F1SlowGen.params = [("p0", .ptr .field), ("p1", .ptr .field)] := rfl
    have hr : sq6F1SlowGen.result = .named "Prog::E0" [] := rfl
    simp only [htp, harg, hc, hp, bind, Except.bind, List.map_cons, List.map_nil]
    rw [sq6_prep_expr_f1Slow]; dsimp only
    rw [sq6_ctrl_f1Slow]; dsimp only
    rw [decide_eq_true sq6_lowerSafe_f1Slow]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sq6_lowerBody_f1Slow, hr,
      Generic.Instance.symbol, Generic.Ty.subst, Generic.Ty.toCore, sq6F1SlowCore,
      pure, Except.pure, List.map_nil, List.isEmpty_nil]
  change (Except.ok ⟨"Prog::f1_slow", []⟩ >>=
    Generic.Preparation.function sq6BridgeWrapGenericProgram).toOption = some sq6F1SlowCore
  simp only [bind, Except.bind, hfn, Except.toOption]

private theorem sq6Bridge_source_checkEntry :
    sq6BridgeWrapSource.checkEntry "Prog::f0" = .ok () := by
  unfold Generic.Source.checkEntry
  have hfind : sq6BridgeWrapGenericProgram.findFunction? "Prog::f0" = some sq6F0Gen := by
    simp [sq6BridgeWrapGenericProgram, sq6F0Gen, Generic.Program.findFunction?]
  have hcol : Generic.collectEnums sq6BridgeWrapGenericProgram [] 1024 [] [] = .ok [] := rfl
  simp only [sq6BridgeWrapSource]
  rw [hfind]
  have hisInline : sq6F0Gen.isInline = false := rfl
  have htparams : sq6F0Gen.typeParams = [] := rfl
  have hparams : sq6F0Gen.params = [] := rfl
  have hres : sq6F0Gen.result = .ptr .field := rfl
  simp only [hisInline, htparams, hparams, hres, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, Bool.not_true, List.map_nil, List.flatMap_nil,
    bind, Except.bind, pure, Except.pure]
  rw [hcol]
  simp [Aiur.checkEntry, Aiur.Program.findSignature?, Aiur.Program.findFunction?,
    Aiur.checkEntryTypes, Except.mapError, pure, Except.pure]

private theorem sq6Bridge_core_checkEntry :
    Aiur.checkEntry sq6BridgeCoreProgram "Prog::f0" = .ok () := by
  simp [Aiur.checkEntry, Aiur.Program.findSignature?, Aiur.Program.findFunction?,
    Aiur.checkEntryTypes, sq6BridgeCoreProgram, sq6F0Core]

private theorem sq6Bridge_checkLowerTypes_f0 :
    (sq6F0Gen.body.checkLowerTypes sq6BridgeCoreProgram [] []).isSome = true := by
  have hp :
      Generic.Pattern.lowerBindingTypes [sq6E0Core] ([] : SourceSemantics.Types)
        (.bind "p" : Generic.Pattern WitnessF) (.ptr .field) = some [("p", .ptr .field)] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  have hw :
      Generic.Pattern.lowerBindingTypes [sq6E0Core] ([] : SourceSemantics.Types)
        (.wildcard : Generic.Pattern WitnessF) (.enum "Prog::E0") = some [] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  have h1 :
      sq6F0Gen.body.checkLowerTypes sq6BridgeCoreProgram [] [] = some (.ptr .field) := by
    simp [sq6F0Gen, sq6F0BodyQual, Generic.Expr.checkLowerTypes, Generic.Expr.lower,
      Generic.PatternLowering.lowerLet, Generic.Pattern.toCore?,
      Generic.Instance.symbol, hp, hw, Generic.Engine.inScope,
      Aiur.inferType, Aiur.inferTypes, Aiur.checkPattern, Aiur.patternTypes,
      Aiur.findDuplicate, Aiur.requireType,
      Aiur.Program.findSignature?, Aiur.Program.findFunction?,
      sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
      Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure]
  rw [h1]; rfl

private theorem sq6Bridge_checkLowerTypes_f1 :
    (sq6F1WrapGen.body.checkLowerTypes sq6BridgeCoreProgram []
      [("p0", .ptr .field), ("p1", .ptr .field)]).isSome = true := by
  have hl1 :
      Generic.Pattern.lowerBindingTypes [sq6E0Core] ([] : SourceSemantics.Types)
        (.literal (1 : WitnessF)) .field = some [] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  have hw :
      Generic.Pattern.lowerBindingTypes [sq6E0Core] ([] : SourceSemantics.Types)
        (.wildcard : Generic.Pattern WitnessF) .field = some [] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  rw [sq6F1WrapGen_body_eq]
  have h1 :
      (Generic.Expr.matchValue (.builtin .ptrEq [.var "p0", .var "p1"])
        [ (.literal (1 : WitnessF), .construct "Prog::E0" (some []) "C0" [])
        , (.wildcard, .call "Prog::f1_slow" (some []) [.var "p0", .var "p1"]) ]).checkLowerTypes
        sq6BridgeCoreProgram [] [("p0", .ptr .field), ("p1", .ptr .field)] =
      some (.enum "Prog::E0") := by
    simp [Generic.Expr.checkLowerTypes, Generic.Expr.lower,
      Generic.PatternLowering.lowerMatch, Generic.Pattern.toCore?,
      Generic.BuiltinLowering.expression, Generic.Instance.symbol,
      hl1, hw, Generic.Engine.inScope,
      Aiur.inferType, Aiur.inferTypes, Aiur.checkArms, Aiur.checkPattern,
      Aiur.patternTypes, Aiur.patternTypesList,
      Aiur.findDuplicate, Aiur.requireType,
      Aiur.Declarations.findEnum?, Aiur.Declarations.findConstructor?,
      Aiur.Program.findSignature?, Aiur.Program.findFunction?,
      sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
      Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure]
    simp [sq6E0Core]
  rw [h1]; rfl

private theorem sq6Bridge_checkLowerTypes_f1Slow :
    (sq6F1SlowGen.body.checkLowerTypes sq6BridgeCoreProgram []
      [("p0", .ptr .field), ("p1", .ptr .field)]).isSome = true := by
  have h1 :
      sq6F1SlowGen.body.checkLowerTypes sq6BridgeCoreProgram []
        [("p0", .ptr .field), ("p1", .ptr .field)] = some (.enum "Prog::E0") := by
    simp [sq6F1SlowGen, Generic.Expr.checkLowerTypes, Generic.Expr.lower,
      Generic.Instance.symbol, Generic.Engine.inScope,
      Aiur.inferType, Aiur.inferTypes, Aiur.requireType,
      Aiur.Declarations.findEnum?, Aiur.Declarations.findConstructor?,
      sq6BridgeCoreProgram, sq6E0Core,
      Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure]
  rw [h1]; rfl

/-- Concrete specialized artifact for `sq6BridgeWrapSource` (entry `"Prog::f0"`). -/
def sq6BridgeSpecialized : Generic.Specialized sq6BridgeWrapSource ["Prog::f0"] where
  program := sq6BridgeCoreProgram
  valid := by
    refine ⟨sq6Bridge_typecheck_core, rfl, rfl, ?_, ?_, by decide, ?_, ?_⟩
    · intro n hn
      simp only [Generic.callableNames, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
        List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · rw [sq6_compilerFunction_f0]
        simp [sq6BridgeCoreProgram, sq6F0Core, Aiur.Program.findFunction?]
      · rw [sq6_compilerFunction_f1]
        simp [sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, Aiur.Program.findFunction?]
      · rw [sq6_compilerFunction_f1Slow]
        simp [sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, Aiur.Program.findFunction?]
    · intro d hd
      simp only [sq6BridgeCoreProgram, List.mem_singleton] at hd; subst hd
      exact sq6_wrap_enum?_E0
    · intro f hf
      simp only [sq6BridgeCoreProgram, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · refine ⟨by simp [sq6F0Core], ?_⟩
        simp [Generic.Engine.inScope, Generic.callableNames,
          sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core]
      · refine ⟨by simp [sq6F1Core, Generic.knownType], ?_⟩
        simp [Generic.Engine.inScope, Generic.callableNames,
          sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core]
      · refine ⟨by simp [sq6F1SlowCore, Generic.knownType], ?_⟩
        simp [Generic.Engine.inScope, Generic.callableNames,
          sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core]
    · intro n hn
      simp only [List.mem_singleton] at hn; subst hn
      exact ⟨by simp [Generic.callableNames, sq6BridgeCoreProgram, sq6F0Core],
        sq6Bridge_source_checkEntry, sq6Bridge_core_checkEntry⟩
  sourceClosed := by
    intro n hn
    simp only [Generic.callableNames, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
      List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    dsimp only [sq6BridgeWrapSource]
    rcases hn with rfl | rfl | rfl
    · rw [sq6_wrap_sourceFn_f0]
      simp [Generic.SourceSemantics.inScope, Generic.callableNames, sq6F0Gen, sq6F0BodyQual,
        sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore]
    · rw [sq6_wrap_sourceFn_f1, sq6F1WrapGen_body_eq]
      simp [Generic.SourceSemantics.inScope, Generic.callableNames,
        sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore]
    · rw [sq6_wrap_sourceFn_f1Slow]
      simp [Generic.SourceSemantics.inScope, Generic.callableNames, sq6F1SlowGen,
        sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore]
  loweringReady := by
    intro n hn
    simp only [Generic.callableNames, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
      List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · dsimp only [sq6BridgeWrapSource]; rw [sq6_wrap_sourceFn_f0]
      change (some _).isSome = (sq6BridgeWrapSource.compilerFunction? "Prog::f0").isSome
      rw [sq6_compilerFunction_f0]; rfl
    · dsimp only [sq6BridgeWrapSource]; rw [sq6_wrap_sourceFn_f1]
      change (some _).isSome = (sq6BridgeWrapSource.compilerFunction? "Prog::f1").isSome
      rw [sq6_compilerFunction_f1]; rfl
    · dsimp only [sq6BridgeWrapSource]; rw [sq6_wrap_sourceFn_f1Slow]
      change (some _).isSome = (sq6BridgeWrapSource.compilerFunction? "Prog::f1_slow").isSome
      rw [sq6_compilerFunction_f1Slow]; rfl
  typedLowering := by
    intro n hn
    simp only [Generic.callableNames, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
      List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    have hlen : sq6BridgeWrapGenericProgram.consts.length + 1 = 1 := rfl
    dsimp only [sq6BridgeWrapSource]
    rcases hn with rfl | rfl | rfl
    · rw [sq6_wrap_sourceFn_f0]
      simp only [Option.all_some, hlen, List.map_nil]
      rw [sq6_prep_expr_f0]; dsimp only
      rw [sq6_ctrl_f0]; exact sq6Bridge_checkLowerTypes_f0
    · rw [sq6_wrap_sourceFn_f1]
      simp only [Option.all_some, hlen, List.map_cons, List.map_nil]
      rw [sq6_prep_expr_f1]; dsimp only
      rw [sq6_ctrl_f1]; exact sq6Bridge_checkLowerTypes_f1
    · rw [sq6_wrap_sourceFn_f1Slow]
      simp only [Option.all_some, hlen, List.map_cons, List.map_nil]
      rw [sq6_prep_expr_f1Slow]; dsimp only
      rw [sq6_ctrl_f1Slow]; exact sq6Bridge_checkLowerTypes_f1Slow

/-- The specialized program genuinely uses `.ptrEq` (inside the `PtrEqReflect` wrapper `Prog::f1`),
so `ptrEqFree = false` and legacy `ptrEqFree`-gated completeness theorems cannot apply to it. -/
theorem sq6Bridge_ptrEqFree_false : sq6BridgeSpecialized.program.ptrEqFree = false := by
  simp [sq6BridgeSpecialized, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
    Aiur.Program.ptrEqFree, Aiur.Expr.ptrEqFree]

private def sq6F0Tree : Inlining.Tree WitnessF :=
  .letValue (.bind "p") (.store (.literal 42))
    (.letValue .wildcard (.call "Prog::f1" [.var "p", .var "p"])
      (.var "p"))

private def sq6F1Tree : Inlining.Tree WitnessF :=
  .matchValue
    (.letValue (.tuple [.bind "$ptrEqLeft", .bind "$ptrEqRight"])
      (.tuple [.var "p0", .var "p1"])
      (.ptrEq (.var "$ptrEqLeft") (.var "$ptrEqRight")))
    [ (.literal 1, .construct "Prog::E0" "C0" [])
    , (.wildcard, .call "Prog::f1_slow" [.var "p0", .var "p1"]) ]

private def sq6F1SlowTree : Inlining.Tree WitnessF :=
  .construct "Prog::E0" "C0" []

private theorem sq6Bridge_inlineNames_eq : sq6BridgeSpecialized.inlineNames = [] := by
  unfold Generic.Specialized.inlineNames
  simp [sq6BridgeSpecialized, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
    sq6_ofSymbol_f0, sq6_ofSymbol_f1, sq6_ofSymbol_f1Slow,
    sq6BridgeWrapSource, sq6BridgeWrapGenericProgram,
    sq6F0Gen, sq6F1WrapGen, sq6F1SlowGen, Generic.Program.findFunction?]

private theorem sq6F0Tree_checkTypes :
    sq6F0Tree.checkTypes sq6BridgeCoreProgram [] = some (.ptr .field) := by
  simp [sq6F0Tree, Inlining.Tree.checkTypes, Inlining.Tree.target,
    sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core,
    Aiur.inferType, Aiur.inferTypes, Aiur.checkPattern, Aiur.patternTypes,
    Aiur.findDuplicate, Aiur.requireType,
    Aiur.Program.findSignature?, Aiur.Program.findFunction?,
    Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure]

private theorem sq6F1Tree_checkTypes :
    sq6F1Tree.checkTypes sq6BridgeCoreProgram [("p0", .ptr .field), ("p1", .ptr .field)] =
      some (.enum "Prog::E0") := by
  simp [sq6F1Tree, Inlining.Tree.checkTypes, Inlining.Tree.target,
    sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core,
    Aiur.inferType, Aiur.inferTypes, Aiur.checkArms, Aiur.checkPattern,
    Aiur.patternTypes, Aiur.patternTypesList,
    Aiur.findDuplicate, Aiur.requireType,
    Aiur.Declarations.findEnum?, Aiur.Declarations.findConstructor?,
    Aiur.Program.findSignature?, Aiur.Program.findFunction?,
    Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure]

private theorem sq6F1SlowTree_checkTypes :
    sq6F1SlowTree.checkTypes sq6BridgeCoreProgram [("p0", .ptr .field), ("p1", .ptr .field)] =
      some (.enum "Prog::E0") := by
  simp [sq6F1SlowTree, Inlining.Tree.checkTypes, Inlining.Tree.target,
    sq6BridgeCoreProgram, sq6E0Core, Aiur.inferType, Aiur.inferTypes, Aiur.requireType,
    Aiur.Declarations.findEnum?, Aiur.Declarations.findConstructor?,
    Except.toOption, bind, Option.bind, Except.bind, pure, Except.pure]

private def sq6BridgeInlined :
    Inlining.Prepared sq6BridgeSpecialized.program sq6BridgeSpecialized.inlineNames ["Prog::f0"] where
  bodies := [("Prog::f0", sq6F0Tree), ("Prog::f1", sq6F1Tree), ("Prog::f1_slow", sq6F1SlowTree)]
  checked := sq6Bridge_typecheck_core
  valid := by
    have hprog :
        Inlining.Bodies.program
          [("Prog::f0", sq6F0Tree), ("Prog::f1", sq6F1Tree), ("Prog::f1_slow", sq6F1SlowTree)]
          sq6BridgeSpecialized.program sq6BridgeSpecialized.inlineNames =
        sq6BridgeCoreProgram := by
      rw [sq6Bridge_inlineNames_eq]
      simp [Inlining.Bodies.program, Inlining.Bodies.function, Inlining.Bodies.body,
        sq6BridgeSpecialized, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
        sq6F0Tree, sq6F1Tree, sq6F1SlowTree, Inlining.Tree.target]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hprog] using sq6Bridge_typecheck_core
    · intro f hf
      simp only [sq6BridgeSpecialized, sq6BridgeCoreProgram,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hprog]
      rcases hf with rfl | rfl | rfl
      · have hb : Inlining.Bodies.body
            [("Prog::f0", sq6F0Tree), ("Prog::f1", sq6F1Tree), ("Prog::f1_slow", sq6F1SlowTree)]
            sq6F0Core.name = sq6F0Tree := by
          simp [Inlining.Bodies.body, sq6F0Core]
        rw [hb]
        refine ⟨by simp [sq6F0Tree, sq6F0Core, Inlining.Tree.source],
          by rw [sq6Bridge_inlineNames_eq]; simp [sq6F0Tree, Inlining.Tree.Safe], sq6F0Tree_checkTypes,
          by simp [sq6F0Tree, sq6BridgeCoreProgram, Inlining.Tree.target, Generic.Engine.inScope,
            Generic.callableNames, sq6F0Core, sq6F1Core, sq6F1SlowCore]⟩
      · have hb : Inlining.Bodies.body
            [("Prog::f0", sq6F0Tree), ("Prog::f1", sq6F1Tree), ("Prog::f1_slow", sq6F1SlowTree)]
            sq6F1Core.name = sq6F1Tree := by
          simp [Inlining.Bodies.body, sq6F1Core]
        rw [hb]
        refine ⟨by simp [sq6F1Tree, sq6F1Core, Inlining.Tree.source],
          by rw [sq6Bridge_inlineNames_eq]; simp [sq6F1Tree, Inlining.Tree.Safe], sq6F1Tree_checkTypes,
          by simp [sq6F1Tree, sq6BridgeCoreProgram, Inlining.Tree.target, Generic.Engine.inScope,
            Generic.callableNames, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core]⟩
      · have hb : Inlining.Bodies.body
            [("Prog::f0", sq6F0Tree), ("Prog::f1", sq6F1Tree), ("Prog::f1_slow", sq6F1SlowTree)]
            sq6F1SlowCore.name = sq6F1SlowTree := by
          simp [Inlining.Bodies.body, sq6F1SlowCore]
        rw [hb]
        refine ⟨by simp [sq6F1SlowTree, sq6F1SlowCore, Inlining.Tree.source],
          by simp [sq6F1SlowTree, Inlining.Tree.Safe], sq6F1SlowTree_checkTypes,
          by simp [sq6F1SlowTree, sq6BridgeCoreProgram, Inlining.Tree.target, Generic.Engine.inScope,
            Generic.callableNames, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core]⟩
    · intro n hn
      simp only [List.mem_singleton] at hn; subst hn
      rw [hprog]
      exact ⟨by rw [sq6Bridge_inlineNames_eq]; simp, sq6Bridge_core_checkEntry⟩

-- Exact `ScopedChip`s emitted by `Compiler.function` under `sq6BridgeConfig`.

private def sq6F0Logical : ScopedChip WitnessF := {
  name := "Prog::f0"
  inputs := []
  output := { type := .ptr .field, words := [0] }
  roles := #[.output, .auxiliary 0, .auxiliary 0]
  aliases := #[none, none, none]
  scopes := #[{ activation := .const 1, path := [] }]
  equations := #[
    { scope := 0, polynomial := .sub (.var 0) (.var 1) },
    { scope := 0, polynomial := .sub (.var 0) (.var 0) },
    { scope := 0, polynomial := .sub (.var 0) (.var 0) }]
  calls := #[{
    scope := 0
    channel := "Prog::f1"
    args := [{ type := .ptr .field, words := [.var 1] },
             { type := .ptr .field, words := [.var 1] }]
    result := { type := .enum "Prog::E0", words := [2] } }]
  cells := #[{ scope := 0, address := .var 1, value := { type := .field, words := [.const 42] } }]
  choices := #[]
}

private def sq6F1Logical : ScopedChip WitnessF := {
  name := "Prog::f1"
  inputs := [{ type := .ptr .field, words := [0] },
             { type := .ptr .field, words := [1] }]
  output := { type := .enum "Prog::E0", words := [2] }
  roles := #[.input, .input, .output, .selector, .selector, .auxiliary 2,
             .selector, .selector, .auxiliary 4]
  aliases := #[none, none, none, none, none, none, none, none, none]
  scopes := #[
    { activation := .const 1, path := [] },
    { activation := .var 3, path := [(0, 0)] },
    { activation := .var 4, path := [(0, 1)] },
    { activation := .var 6, path := [(1, 0)] },
    { activation := .var 7, path := [(1, 1)] }]
  equations := #[
    { scope := 0, polynomial := .mul (.var 3) (.sub (.var 3) (.const 1)) },
    { scope := 0, polynomial := .mul (.var 4) (.sub (.var 4) (.const 1)) },
    { scope := 0, polynomial := .mul (.var 4) (.add (.const 0) (.var 3)) },
    { scope := 0, polynomial := .sub (.add (.add (.const 0) (.var 3)) (.var 4)) (.const 1) },
    { scope := 1, polynomial := .sub (.var 0) (.var 1) },
    { scope := 2, polynomial := .sub (.add (.const 0) (.mul (.sub (.var 0) (.var 1)) (.var 5))) (.const 1) },
    { scope := 0, polynomial := .mul (.var 6) (.sub (.var 6) (.const 1)) },
    { scope := 0, polynomial := .mul (.var 7) (.sub (.var 7) (.const 1)) },
    { scope := 0, polynomial := .mul (.var 7) (.add (.const 0) (.var 6)) },
    { scope := 0, polynomial := .sub (.add (.add (.const 0) (.var 6)) (.var 7)) (.const 1) },
    { scope := 3, polynomial := .sub (.var 3) (.const 1) },
    { scope := 3, polynomial := .sub (.var 2) (.const 0) },
    { scope := 4, polynomial := .sub (.add (.const 0) (.mul (.sub (.var 3) (.const 1)) (.var 8))) (.const 1) },
    { scope := 4, polynomial := .sub (.var 2) (.var 2) },
    { scope := 0, polynomial := .sub (.var 2) (.var 2) }]
  calls := #[{
    scope := 4
    channel := "Prog::f1_slow"
    args := [{ type := .ptr .field, words := [.var 0] },
             { type := .ptr .field, words := [.var 1] }]
    result := { type := .enum "Prog::E0", words := [2] } }]
  cells := #[]
  choices := #[{ parent := 0, children := [1, 2] }, { parent := 0, children := [3, 4] }]
}

private def sq6F1SlowLogical : ScopedChip WitnessF := {
  name := "Prog::f1_slow"
  inputs := [{ type := .ptr .field, words := [0] },
             { type := .ptr .field, words := [1] }]
  output := { type := .enum "Prog::E0", words := [2] }
  roles := #[.input, .input, .output]
  aliases := #[none, none, none]
  scopes := #[{ activation := .const 1, path := [] }]
  equations := #[{ scope := 0, polynomial := .sub (.var 2) (.const 0) }]
  calls := #[]
  cells := #[]
  choices := #[]
}

private def sq6Layout3 : ColumnLayout := {
  columnOf := #[some 0, some 1, some 2]
  occupants := #[[0], [1], [2]]
}

private def sq6Layout9 : ColumnLayout := {
  columnOf := #[some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8]
  occupants := #[[0], [1], [2], [3], [4], [5], [6], [7], [8]]
}

private def sq6F0Chip : Circuit.Chip WitnessF := emitChip sq6F0Logical sq6Layout3
private def sq6F1Chip : Circuit.Chip WitnessF := emitChip sq6F1Logical sq6Layout9
private def sq6F1SlowChip : Circuit.Chip WitnessF := emitChip sq6F1SlowLogical sq6Layout3

private def sq6BridgeSystem : Circuit.System WitnessF :=
  ⟨[sq6F0Chip, sq6F1Chip, sq6F1SlowChip], [sq6E0Core], [], []⟩

private theorem sq6_compiler_f0_ok :
    Compiler.function sq6BridgeCoreProgram sq6BridgeConfig sq6F0Core true = .ok sq6F0Logical := by
  unfold Compiler.function
  simp [sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core,
    sq6BridgeConfig, sq6F0Logical,
    Compiler.freshValue, Compiler.getLayout, Compiler.fresh, Compiler.equation,
    Compiler.validateParameters, Compiler.lower, Compiler.lowerArgs,
    Compiler.pattern, Compiler.equalValue, Compiler.destination,
    Aiur.Program.findFunction?, Aiur.Program.findSignature?,
    Declarations.layout, Declarations.expand, Declarations.findEnum?,
    Ty.checkNames, Ty.layoutWith, Layout.width, Layout.tagWidth,
    WireValue.field, WireValue.map,
    List.range_succ, bind, Except.bind, pure, Except.pure, StateT.bind, StateT.pure,
    StateT.run, StateT.lift, modify, modifyGet,
    MonadState.modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    Except.mapError]

private theorem sq6_compiler_f1_ok :
    Compiler.function sq6BridgeCoreProgram sq6BridgeConfig sq6F1Core false = .ok sq6F1Logical := by
  unfold Compiler.function
  simp [sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core,
    sq6BridgeConfig, sq6F1Logical,
    Compiler.freshValue, Compiler.getLayout, Compiler.fresh, Compiler.equation,
    Compiler.getScope, Compiler.validateParameters, Compiler.lower, Compiler.lowerArgs,
    Compiler.lowerArms, Compiler.retainArms, Compiler.pattern, Compiler.patternList,
    Compiler.equalValue, Compiler.failure, Compiler.compileArmFailures,
    Compiler.enumComplement?, Compiler.compileFailures,
    Compiler.choice, Compiler.choiceState, Compiler.choiceAliases, Compiler.choiceEquations,
    Compiler.choiceChildren, Compiler.choicePrefix, Compiler.choiceSelectors,
    Compiler.destination, Compiler.splitValues,
    Circuit.Compiler.checkPatterns, Aiur.Pattern.irrefutable, Aiur.Pattern.condition,
    List.findIdx, List.findIdx.go,
    Aiur.inferType, Aiur.inferTypes, Aiur.checkArms, Aiur.checkPattern,
    Aiur.patternTypes, Aiur.patternTypesList, Aiur.findDuplicate, Aiur.requireType,
    Aiur.Program.findFunction?, Aiur.Program.findSignature?,
    Declarations.layout, Declarations.expand, Declarations.findEnum?,
    Declarations.findConstructor?,
    Ty.checkNames, Ty.layoutWith, Layout.width, Layout.tagWidth, Layout.enumWords,
    WireValue.field, WireValue.tuple, WireValue.map,
    List.range_succ, bind, Except.bind, pure, Except.pure, StateT.bind, StateT.pure,
    StateT.run, StateT.lift, get, set, modify, modifyGet, getThe,
    MonadState.get, MonadState.modifyGet,
    MonadStateOf.get, MonadStateOf.set, MonadStateOf.modifyGet,
    StateT.get, StateT.set, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    Except.mapError]

private theorem sq6_compiler_f1Slow_ok :
    Compiler.function sq6BridgeCoreProgram sq6BridgeConfig sq6F1SlowCore false =
      .ok sq6F1SlowLogical := by
  unfold Compiler.function
  simp [sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore, sq6E0Core,
    sq6BridgeConfig, sq6F1SlowLogical,
    Compiler.freshValue, Compiler.getLayout, Compiler.fresh, Compiler.equation,
    Compiler.validateParameters, Compiler.lower, Compiler.lowerArgs,
    Compiler.equalValue,
    Declarations.layout, Declarations.expand, Declarations.findEnum?,
    Ty.checkNames, Ty.layoutWith, Layout.width, Layout.tagWidth, Layout.enumWords,
    List.findIdx, List.findIdx.go,
    WireValue.map,
    List.range_succ, bind, Except.bind, pure, Except.pure, StateT.bind, StateT.pure,
    StateT.run, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Except.mapError]

private theorem sq6_alloc_f0 : Allocation.Certificate sq6F0Logical sq6Layout3 := by
  refine ⟨⟨rfl, by simp [sq6F0Logical], by decide⟩, by decide, ?_⟩
  have hlt : ∀ i ∈ Allocation.usedIds sq6F0Logical, i < 3 := by decide
  intro i hi j hj hcol
  have hi' := hlt i hi; have hj' := hlt j hj
  have h1 : sq6Layout3.column i = i := by match i, hi' with | 0, _ | 1, _ | 2, _ => rfl
  have h2 : sq6Layout3.column j = j := by match j, hj' with | 0, _ | 1, _ | 2, _ => rfl
  rw [h1, h2] at hcol; exact Or.inl hcol

private theorem sq6_alloc_f1 : Allocation.Certificate sq6F1Logical sq6Layout9 := by
  refine ⟨⟨rfl, ?_, by decide⟩, by decide, ?_⟩
  · intro choice hc
    simp only [sq6F1Logical, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨Or.inr ⟨⟨0, .sub (.add (.add (.const 0) (.var 3)) (.var 4)) (.const 1)⟩,
          by simp [sq6F1Logical], rfl, rfl⟩, Or.inl ?_⟩
      intro ⟨i, hi⟩
      match i with
      | 0 =>
        refine ⟨Or.inr ⟨⟨0, .mul (.var 3) (.sub (.var 3) (.const 1))⟩,
          by simp [sq6F1Logical], rfl, rfl⟩, Or.inl rfl⟩
      | 1 =>
        refine ⟨Or.inr ⟨⟨0, .mul (.var 4) (.sub (.var 4) (.const 1))⟩,
          by simp [sq6F1Logical], rfl, rfl⟩,
          Or.inr (Or.inr ⟨⟨0, .mul (.var 4) (.add (.const 0) (.var 3))⟩,
            by simp [sq6F1Logical], rfl, rfl⟩)⟩
    · refine ⟨Or.inr ⟨⟨0, .sub (.add (.add (.const 0) (.var 6)) (.var 7)) (.const 1)⟩,
          by simp [sq6F1Logical], rfl, rfl⟩, Or.inl ?_⟩
      intro ⟨i, hi⟩
      match i with
      | 0 =>
        refine ⟨Or.inr ⟨⟨0, .mul (.var 6) (.sub (.var 6) (.const 1))⟩,
          by simp [sq6F1Logical], rfl, rfl⟩, Or.inl rfl⟩
      | 1 =>
        refine ⟨Or.inr ⟨⟨0, .mul (.var 7) (.sub (.var 7) (.const 1))⟩,
          by simp [sq6F1Logical], rfl, rfl⟩,
          Or.inr (Or.inr ⟨⟨0, .mul (.var 7) (.add (.const 0) (.var 6))⟩,
            by simp [sq6F1Logical], rfl, rfl⟩)⟩
  · have hlt : ∀ i ∈ Allocation.usedIds sq6F1Logical, i < 9 := by decide
    intro i hi j hj hcol
    have hi' := hlt i hi; have hj' := hlt j hj
    have h1 : sq6Layout9.column i = i := by
      match i, hi' with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    have h2 : sq6Layout9.column j = j := by
      match j, hj' with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    rw [h1, h2] at hcol; exact Or.inl hcol

private theorem sq6_alloc_f1Slow : Allocation.Certificate sq6F1SlowLogical sq6Layout3 := by
  refine ⟨⟨rfl, by simp [sq6F1SlowLogical], by decide⟩, by decide, ?_⟩
  have hlt : ∀ i ∈ Allocation.usedIds sq6F1SlowLogical, i < 3 := by decide
  intro i hi j hj hcol
  have hi' := hlt i hi; have hj' := hlt j hj
  have h1 : sq6Layout3.column i = i := by match i, hi' with | 0, _ | 1, _ | 2, _ => rfl
  have h2 : sq6Layout3.column j = j := by match j, hj' with | 0, _ | 1, _ | 2, _ => rfl
  rw [h1, h2] at hcol; exact Or.inl hcol

private theorem sq6_wf_f0 : sq6F0Chip.wellFormed = true := by decide
private theorem sq6_wf_f1 : sq6F1Chip.wellFormed = true := by decide
private theorem sq6_wf_f1Slow : sq6F1SlowChip.wellFormed = true := by decide

private theorem sq6_deg_f0 :
    sq6F0Chip.stats.maxConstraintDegree ≤ 3 ∧
    sq6F0Chip.stats.maxLookupDegree ≤ 2 ∧
    sq6F0Chip.maxLookupGuardDegree ≤ 1 := by decide

private theorem sq6_deg_f1 :
    sq6F1Chip.stats.maxConstraintDegree ≤ 3 ∧
    sq6F1Chip.stats.maxLookupDegree ≤ 2 ∧
    sq6F1Chip.maxLookupGuardDegree ≤ 1 := by decide

private theorem sq6_deg_f1Slow :
    sq6F1SlowChip.stats.maxConstraintDegree ≤ 3 ∧
    sq6F1SlowChip.stats.maxLookupDegree ≤ 2 ∧
    sq6F1SlowChip.maxLookupGuardDegree ≤ 1 := by decide

private def sq6CheckedF0 : CheckedLayout sq6F0Logical where
  logical := sq6F0Logical
  layout := sq6Layout3
  chip := sq6F0Chip
  equivalent := realizes_emit
    ⟨fun _ a h => ⟨a, h, rfl, rfl⟩, fun _ a h => ⟨a, h, rfl, rfl⟩⟩
    sq6_alloc_f0 sq6_wf_f0
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

private def sq6CheckedF1 : CheckedLayout sq6F1Logical where
  logical := sq6F1Logical
  layout := sq6Layout9
  chip := sq6F1Chip
  equivalent := realizes_emit
    ⟨fun _ a h => ⟨a, h, rfl, rfl⟩, fun _ a h => ⟨a, h, rfl, rfl⟩⟩
    sq6_alloc_f1 sq6_wf_f1
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

private def sq6CheckedF1Slow : CheckedLayout sq6F1SlowLogical where
  logical := sq6F1SlowLogical
  layout := sq6Layout3
  chip := sq6F1SlowChip
  equivalent := realizes_emit
    ⟨fun _ a h => ⟨a, h, rfl, rfl⟩, fun _ a h => ⟨a, h, rfl, rfl⟩⟩
    sq6_alloc_f1Slow sq6_wf_f1Slow
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

private theorem sq6Bridge_dedup_cert :
    Dedup.Certificate sq6BridgeSystem sq6BridgeSystem [] ["Prog::f0"] := by
  have hn0 : sq6F0Chip.name = "Prog::f0" := rfl
  have hn1 : sq6F1Chip.name = "Prog::f1" := rfl
  have hnS : sq6F1SlowChip.name = "Prog::f1_slow" := rfl
  have hchk : Circuit.checkChips [] [sq6F0Chip, sq6F1Chip, sq6F1SlowChip] = .ok () := by
    simp only [Circuit.checkChips, hn0, hn1, hnS, sq6_wf_f0, sq6_wf_f1, sq6_wf_f1Slow,
      List.not_mem_nil, List.mem_cons, or_false,
      show "Prog::f1" ≠ "Prog::f0" from by decide,
      show "Prog::f1_slow" ≠ "Prog::f1" from by decide,
      show "Prog::f1_slow" ≠ "Prog::f0" from by decide,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
  have hrename_id : ∀ s, Dedup.rename [] s = s := fun s => by simp [Dedup.rename]
  have hren0 : sq6F0Chip.rename (Dedup.rename []) = sq6F0Chip := by
    simp [sq6F0Chip, emitChip, sq6F0Logical, Circuit.Chip.rename, Dedup.rename]
  have hren1 : sq6F1Chip.rename (Dedup.rename []) = sq6F1Chip := by
    simp [sq6F1Chip, emitChip, sq6F1Logical, Circuit.Chip.rename, Dedup.rename]
  have hrenS : sq6F1SlowChip.rename (Dedup.rename []) = sq6F1SlowChip := by
    simp [sq6F1SlowChip, emitChip, sq6F1SlowLogical, Circuit.Chip.rename, Dedup.rename]
  refine ⟨by simp, ?_, ?_, rfl, by simp [sq6BridgeSystem, Circuit.System.mapClaims],
    rfl, hchk, hchk, by simp [Dedup.rename]⟩
  · intro c hc
    simp only [sq6BridgeSystem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [Circuit.System.findChip?]; simp only [sq6BridgeSystem, hrename_id, hren0, List.find?, hn0, beq_self_eq_true]
    · rw [Circuit.System.findChip?]; simp only [sq6BridgeSystem, hrename_id, hren1, List.find?, hn0, hn1,
        beq_self_eq_true, show ("Prog::f0" == "Prog::f1") = false from rfl]
    · rw [Circuit.System.findChip?]; simp only [sq6BridgeSystem, hrename_id, hrenS, List.find?, hn0, hn1, hnS,
        beq_self_eq_true, show ("Prog::f0" == "Prog::f1_slow") = false from rfl,
        show ("Prog::f1" == "Prog::f1_slow") = false from rfl]
  · intro c hc
    simp only [sq6BridgeSystem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [Circuit.System.findChip?]; simp only [sq6BridgeSystem, List.find?, hn0, beq_self_eq_true, Option.isSome_some]
    · rw [Circuit.System.findChip?]; simp only [sq6BridgeSystem, List.find?, hn0, hn1, beq_self_eq_true,
        show ("Prog::f0" == "Prog::f1") = false from rfl, Option.isSome_some]
    · rw [Circuit.System.findChip?]; simp only [sq6BridgeSystem, List.find?, hn0, hn1, hnS, beq_self_eq_true,
        show ("Prog::f0" == "Prog::f1_slow") = false from rfl,
        show ("Prog::f1" == "Prog::f1_slow") = false from rfl, Option.isSome_some]

private def sq6BridgeArtifact : Artifact WitnessF where
  config := sq6BridgeConfig
  entries := ["Prog::f0"]
  layouts := [sq6CheckedF0.toLaidOutChip, sq6CheckedF1.toLaidOutChip, sq6CheckedF1Slow.toLaidOutChip]
  system := sq6BridgeSystem
  representatives := []
  unmerged := sq6BridgeSystem
  deduplication := sq6Bridge_dedup_cert
  degreeBound := by
    intro chip hmem
    simp only [sq6BridgeSystem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact sq6_deg_f0
    · exact sq6_deg_f1
    · exact sq6_deg_f1Slow

/-- Concrete optimized `GenericArtifact` for `sq6BridgeSpecialized`. -/
def sq6BridgeGenericArtifact : GenericArtifact sq6BridgeSpecialized where
  inlined := sq6BridgeInlined
  artifact := sq6BridgeArtifact
  config := sq6BridgeConfig
  valid := by
    have hinl : sq6BridgeInlined.program = sq6BridgeCoreProgram := by
      change Inlining.Bodies.program
        [("Prog::f0", sq6F0Tree), ("Prog::f1", sq6F1Tree), ("Prog::f1_slow", sq6F1SlowTree)]
        sq6BridgeSpecialized.program sq6BridgeSpecialized.inlineNames = sq6BridgeCoreProgram
      rw [sq6Bridge_inlineNames_eq]
      simp [Inlining.Bodies.program, Inlining.Bodies.function, Inlining.Bodies.body,
        sq6BridgeSpecialized, sq6BridgeCoreProgram, sq6F0Core, sq6F1Core, sq6F1SlowCore,
        sq6F0Tree, sq6F1Tree, sq6F1SlowTree, Inlining.Tree.target]
    rw [hinl]
    refine ⟨sq6Bridge_typecheck_core, rfl, rfl, ?_, ?_, rfl⟩
    · intro n hn
      simp only [List.mem_singleton] at hn; subst hn
      simp [sq6BridgeCoreProgram, sq6F0Core, Aiur.Program.findFunction?]
    · refine List.Forall₂.cons
        ⟨sq6BridgeConfig, sq6F0Logical, sq6CheckedF0, Nat.le_refl 3, Nat.le_refl 3,
          sq6_compiler_f0_ok, rfl⟩
        (List.Forall₂.cons
          ⟨sq6BridgeConfig, sq6F1Logical, sq6CheckedF1, Nat.le_refl 3, Nat.le_refl 3,
            sq6_compiler_f1_ok, rfl⟩
          (List.Forall₂.cons
            ⟨sq6BridgeConfig, sq6F1SlowLogical, sq6CheckedF1Slow, Nat.le_refl 3, Nat.le_refl 3,
              sq6_compiler_f1Slow_ok, rfl⟩
            List.Forall₂.nil))

private theorem sq6Bridge_erasure_compat : Circuit.Erasure.Compatible sq6BridgeSystem := by
  have hn0 : sq6F0Chip.name = "Prog::f0" := rfl
  have hn1 : sq6F1Chip.name = "Prog::f1" := rfl
  have hnS : sq6F1SlowChip.name = "Prog::f1_slow" := rfl
  have hsends0 : sq6F0Chip.sends =
      [{ channel := "Prog::f1"
         args := [{ type := .ptr .field, words := [.var 1] },
                  { type := .ptr .field, words := [.var 1] }]
         result := { type := .enum "Prog::E0", words := [2] }
         enable := .const 1 }] := by
    simp [sq6F0Chip, emitChip, sq6F0Logical, sq6Layout3,
      ColumnLayout.expression, ColumnLayout.column, ScopedChip.activation,
      WireValue.map, Polynomial.subst, Polynomial.simplify]
  have hsends1 : sq6F1Chip.sends =
      [{ channel := "Prog::f1_slow"
         args := [{ type := .ptr .field, words := [.var 0] },
                  { type := .ptr .field, words := [.var 1] }]
         result := { type := .enum "Prog::E0", words := [2] }
         enable := .var 7 }] := by
    simp [sq6F1Chip, emitChip, sq6F1Logical, sq6Layout9,
      ColumnLayout.expression, ColumnLayout.column, ScopedChip.activation,
      WireValue.map, Polynomial.subst, Polynomial.simplify]
  have hsendsS : sq6F1SlowChip.sends = [] := by
    simp [sq6F1SlowChip, emitChip, sq6F1SlowLogical]
  have hmem0 : sq6F0Chip.memory =
      [{ address := .var 1
         value := { type := .field, words := [.const 42] }
         enable := .const 1 }] := by
    simp [sq6F0Chip, emitChip, sq6F0Logical, sq6Layout3,
      ColumnLayout.expression, ColumnLayout.column, ScopedChip.activation,
      WireValue.map, Polynomial.subst, Polynomial.simplify]
  have hmem1 : sq6F1Chip.memory = [] := by
    simp [sq6F1Chip, emitChip, sq6F1Logical]
  have hmemS : sq6F1SlowChip.memory = [] := by
    simp [sq6F1SlowChip, emitChip, sq6F1SlowLogical]
  refine ⟨?_, ?_⟩
  · intro c hc send hs target ht
    simp only [sq6BridgeSystem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [hsends0] at hs; simp only [List.mem_singleton] at hs; subst hs
      rw [Circuit.System.findChip?] at ht
      simp only [sq6BridgeSystem, List.find?, hn0, hn1,
        show ("Prog::f0" == "Prog::f1") = false from rfl,
        beq_self_eq_true, Option.some.injEq] at ht
      subst ht; rfl
    · rw [hsends1] at hs; simp only [List.mem_singleton] at hs; subst hs
      rw [Circuit.System.findChip?] at ht
      simp only [sq6BridgeSystem, List.find?, hn0, hn1, hnS,
        show ("Prog::f0" == "Prog::f1_slow") = false from rfl,
        show ("Prog::f1" == "Prog::f1_slow") = false from rfl,
        beq_self_eq_true, Option.some.injEq] at ht
      subst ht; rfl
    · rw [hsendsS] at hs; cases hs
  · intro c hc lookup hmem
    simp only [sq6BridgeSystem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [hmem0] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      simp [sq6BridgeSystem, Declarations.layout, Declarations.expand, Ty.checkNames, Ty.layoutWith,
        Layout.width, Except.toOption, bind, Except.bind, pure, Except.pure]
    · rw [hmem1] at hmem; cases hmem
    · rw [hmemS] at hmem; cases hmem

private theorem sq6Bridge_phys_dedup_cert :
    Dedup.Certificate (Circuit.Erasure.system sq6BridgeSystem)
      (Circuit.Erasure.system sq6BridgeSystem) [] ["Prog::f0"] := by
  let ec0 := Circuit.Erasure.chip sq6BridgeSystem sq6F0Chip
  let ec1 := Circuit.Erasure.chip sq6BridgeSystem sq6F1Chip
  let ecS := Circuit.Erasure.chip sq6BridgeSystem sq6F1SlowChip
  have hwf0 : ec0.wellFormed = true := by decide
  have hwf1 : ec1.wellFormed = true := by decide
  have hwfS : ecS.wellFormed = true := by decide
  have hchk : Circuit.checkChips [] (Circuit.Erasure.system sq6BridgeSystem).chips = .ok () := by
    change Circuit.checkChips [] [ec0, ec1, ecS] = .ok ()
    have hn0 : ec0.name = "Prog::f0" := rfl
    have hn1 : ec1.name = "Prog::f1" := rfl
    have hnS : ecS.name = "Prog::f1_slow" := rfl
    simp only [Circuit.checkChips, hn0, hn1, hnS, hwf0, hwf1, hwfS,
      List.not_mem_nil, List.mem_cons, or_false,
      show "Prog::f1" ≠ "Prog::f0" from by decide,
      show "Prog::f1_slow" ≠ "Prog::f1" from by decide,
      show "Prog::f1_slow" ≠ "Prog::f0" from by decide,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
  have hrename_id : ∀ s, Dedup.rename [] s = s := fun s => by simp [Dedup.rename]
  have hren0 : ec0.rename (Dedup.rename []) = ec0 := by
    simp [ec0, Circuit.Erasure.chip, Circuit.Chip.rename, sq6F0Chip, emitChip, sq6F0Logical, Dedup.rename]
  have hren1 : ec1.rename (Dedup.rename []) = ec1 := by
    simp [ec1, Circuit.Erasure.chip, Circuit.Chip.rename, sq6F1Chip, emitChip, sq6F1Logical, Dedup.rename]
  have hrenS : ecS.rename (Dedup.rename []) = ecS := by
    simp [ecS, Circuit.Erasure.chip, Circuit.Chip.rename, sq6F1SlowChip, emitChip, sq6F1SlowLogical, Dedup.rename]
  have hchips : (Circuit.Erasure.system sq6BridgeSystem).chips = [ec0, ec1, ecS] := rfl
  have hn0 : ec0.name = "Prog::f0" := rfl
  have hn1 : ec1.name = "Prog::f1" := rfl
  have hnS : ecS.name = "Prog::f1_slow" := rfl
  refine ⟨by simp, ?_, ?_, rfl,
    by simp [Circuit.Erasure.system, sq6BridgeSystem, Circuit.System.mapClaims],
    rfl, hchk, hchk, by simp [Dedup.rename]⟩
  · intro c hc
    rw [hchips] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [Circuit.System.findChip?, hchips, hrename_id, hren0]
      simp only [List.find?, hn0, beq_self_eq_true]
    · rw [Circuit.System.findChip?, hchips, hrename_id, hren1]
      simp only [List.find?, hn0, hn1, beq_self_eq_true,
        show ("Prog::f0" == "Prog::f1") = false from rfl]
    · rw [Circuit.System.findChip?, hchips, hrename_id, hrenS]
      simp only [List.find?, hn0, hn1, hnS, beq_self_eq_true,
        show ("Prog::f0" == "Prog::f1_slow") = false from rfl,
        show ("Prog::f1" == "Prog::f1_slow") = false from rfl]
  · intro c hc
    rw [hchips] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [Circuit.System.findChip?, hchips]
      simp only [List.find?, hn0, beq_self_eq_true, Option.isSome_some]
    · rw [Circuit.System.findChip?, hchips]
      simp only [List.find?, hn0, hn1, beq_self_eq_true,
        show ("Prog::f0" == "Prog::f1") = false from rfl, Option.isSome_some]
    · rw [Circuit.System.findChip?, hchips]
      simp only [List.find?, hn0, hn1, hnS, beq_self_eq_true,
        show ("Prog::f0" == "Prog::f1_slow") = false from rfl,
        show ("Prog::f1" == "Prog::f1_slow") = false from rfl, Option.isSome_some]

private theorem sq6Bridge_mapShaped : Physical.MapShaped sq6BridgeSystem := by decide

private theorem sq6Bridge_phys_faithful :
    ∀ chip ∈ (Circuit.Erasure.system sq6BridgeSystem).chips,
      ((Circuit.Erasure.system sq6BridgeSystem).findChip? chip.name).map
        (Circuit.Chip.rename (Dedup.rename [])) = some chip := by
  let ec0 := Circuit.Erasure.chip sq6BridgeSystem sq6F0Chip
  let ec1 := Circuit.Erasure.chip sq6BridgeSystem sq6F1Chip
  let ecS := Circuit.Erasure.chip sq6BridgeSystem sq6F1SlowChip
  have hchips : (Circuit.Erasure.system sq6BridgeSystem).chips = [ec0, ec1, ecS] := rfl
  have hn0 : ec0.name = "Prog::f0" := rfl
  have hn1 : ec1.name = "Prog::f1" := rfl
  have hnS : ecS.name = "Prog::f1_slow" := rfl
  have hren0 : ec0.rename (Dedup.rename []) = ec0 := by
    simp [ec0, Circuit.Erasure.chip, Circuit.Chip.rename, sq6F0Chip, emitChip, sq6F0Logical, Dedup.rename]
  have hren1 : ec1.rename (Dedup.rename []) = ec1 := by
    simp [ec1, Circuit.Erasure.chip, Circuit.Chip.rename, sq6F1Chip, emitChip, sq6F1Logical, Dedup.rename]
  have hrenS : ecS.rename (Dedup.rename []) = ecS := by
    simp [ecS, Circuit.Erasure.chip, Circuit.Chip.rename, sq6F1SlowChip, emitChip, sq6F1SlowLogical, Dedup.rename]
  intro chip hmem
  rw [hchips] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · rw [Circuit.System.findChip?, hchips]
    simp only [List.find?, hn0, beq_self_eq_true, Option.map_some, hren0]
  · rw [Circuit.System.findChip?, hchips]
    simp only [List.find?, hn0, hn1, beq_self_eq_true,
      show ("Prog::f0" == "Prog::f1") = false from rfl, Option.map_some, hren1]
  · rw [Circuit.System.findChip?, hchips]
    simp only [List.find?, hn0, hn1, hnS, beq_self_eq_true,
      show ("Prog::f0" == "Prog::f1_slow") = false from rfl,
      show ("Prog::f1" == "Prog::f1_slow") = false from rfl, Option.map_some, hrenS]

/-- Concrete `Physical.Prepared` certificate for `sq6BridgeGenericArtifact.artifact`. -/
def sq6BridgePhysical : Physical.Prepared sq6BridgeGenericArtifact.artifact where
  compatible := sq6Bridge_erasure_compat
  merged := { toResult := Dedup.identity (Circuit.Erasure.system sq6BridgeSystem)
              certificate := sq6Bridge_phys_dedup_cert }
  faithful := sq6Bridge_phys_faithful
  mapShaped := sq6Bridge_mapShaped

/-- `Physical.prepare` literally succeeds on `sq6BridgeGenericArtifact.artifact` and returns
`sq6BridgePhysical`. -/
theorem sq6Bridge_physical_prepare_ok :
    Physical.prepare sq6BridgeGenericArtifact.artifact = .ok sq6BridgePhysical := by
  unfold Physical.prepare
  have hcomp : Circuit.Erasure.Compatible sq6BridgeSystem := sq6Bridge_erasure_compat
  have hdedup :
      Dedup.certify (Circuit.Erasure.system sq6BridgeSystem) ["Prog::f0"]
        (Dedup.identity (Circuit.Erasure.system sq6BridgeSystem)) =
      .ok sq6BridgePhysical.merged := by
    unfold Dedup.certify
    split_ifs with h
    · rfl
    · exact absurd sq6Bridge_phys_dedup_cert h
  have hfaith :
      (Dedup.identity (Circuit.Erasure.system sq6BridgeSystem)).system.chips.all (fun chip =>
        decide (((Circuit.Erasure.buildChipMap
          (Circuit.Erasure.system sq6BridgeSystem).chips)[chip.name]?).map
          (Circuit.Chip.rename (Dedup.rename
            (Dedup.identity (Circuit.Erasure.system sq6BridgeSystem)).representatives)) =
          some chip)) = true := by
    apply List.all_eq_true.mpr
    intro chip hmem
    rw [Circuit.Erasure.buildChipMap_getElem?]
    exact decide_eq_true (sq6Bridge_phys_faithful chip hmem)
  have hmap : Physical.MapShaped sq6BridgeSystem := sq6Bridge_mapShaped
  simp only [sq6BridgeGenericArtifact, sq6BridgeArtifact, sq6BridgeConfig,
    Bool.false_eq_true, ↓reduceIte, hcomp, ↓reduceDIte, hdedup, bind, Except.bind,
    hmap, pure, Except.pure, sq6BridgePhysical]
  split_ifs with h
  · rfl
  · exact absurd hfaith h

/-- **Unconditional Goldilocks Squares 5 → 6 Non-Vacuity Witness (`sq6_forward_nonvacuous`)**:
1. `checkSourcePtrEqFree sq6BridgeOrigSource = true` on the unwrapped source;
2. `World.checkTypedFunction sq6BridgeWrapSource sq6F1WrapLowerFn = true` (S6-04);
3. `sq6BridgeSpecialized.program.ptrEqFree = false` because `Prog::f1` executes the real
   `TypedLower.ptrEqWrapperBody` (`.builtin .ptrEq`);
4. `evalFn_lift_to_exact_with_ptrEqWraps` transports `EvalFn` on `sq6BridgeOrigSource` into
   `SourceSemantics.ExactEvalFn sq6BridgeWrapSource.world "Prog::f0" [] [] (.ptr .field 0) [.field 42]`;
5. `Physical.prepare sq6BridgeGenericArtifact.artifact = .ok sq6BridgePhysical`;
6. `GenericArtifact.physical_checkMemo_complete_exact` + `physical_heap_complete_exact` deliver
   `encode`, `wires`, `output`, `wrom`, `rows` with `DecodesValues`, `output.decode`,
   `wrom.Valid`, `Circuit.Erasure.Signed`, `Circuit.Derives`,
   `sq6BridgePhysical.checkMemo wrom ⟨"Prog::f0", wires, output⟩ rows = .ok ()`,
   `HeapCells`, and `Represents` for the pointer-bearing return value `.ptr .field 0`! -/
theorem sq6_forward_nonvacuous :
    checkSourcePtrEqFree sq6BridgeOrigSource = true ∧
    World.checkTypedFunction sq6BridgeWrapSource sq6F1WrapLowerFn = true ∧
    sq6BridgeSpecialized.program.ptrEqFree = false ∧
    Physical.prepare sq6BridgeGenericArtifact.artifact = .ok sq6BridgePhysical ∧
    SourceSemantics.ExactEvalFn sq6BridgeWrapSource.world "Prog::f0" [] []
      (.ptr .field 0) [.field 42] ∧
    ∃ (encode : Nat → WitnessF)
      (wires : List (WireValue WitnessF))
      (output : WireValue WitnessF)
      (rows : List (Circuit.WeightedRow WitnessF)),
      let wrom := WidthROM.ofHeapEncode [(.field 42 : SourceValue WitnessF)]
        encode sq6BridgeSpecialized.program.enums
      let decodedRom :=
        ((ROM.ofHeap [(.field 42 : SourceValue WitnessF)] encode).encode
          sq6BridgeSpecialized.program.enums).decode sq6BridgeSpecialized.program.enums
      DecodesValues sq6BridgeGenericArtifact.system.enums wires [] ∧
      output.decode sq6BridgeGenericArtifact.system.enums = some (.ptr .field (encode 0)) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed sq6BridgeGenericArtifact.system ⟨"Prog::f0", wires, output⟩ ∧
      Circuit.Derives sq6BridgePhysical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message sq6BridgeGenericArtifact.system ⟨"Prog::f0", wires, output⟩) ∧
      sq6BridgePhysical.checkMemo wrom ⟨"Prog::f0", wires, output⟩ rows = .ok () ∧
      HeapCells decodedRom encode [.field 42] ∧
      Represents decodedRom [.field 42] (.ptr .field 0) (.ptr .field (encode 0)) := by
  have hCap : ([(.field 42 : SourceValue WitnessF)]).length ≤ Fintype.card WitnessF := by
    simp [WitnessF, Aiur.Library.U32.Goldilocks.F, Aiur.Library.U32.Goldilocks.modulus]
  obtain ⟨encode, distinct⟩ := Aiur.heap_address_embedding [(.field 42 : SourceValue WitnessF)] hCap
  obtain ⟨wires, output, hArgs, hOut, _, _, _, derived, hCells, hRep⟩ :=
    sq6BridgeGenericArtifact.heap_complete_exact (by simp) sq6BridgeWrap_exactEvalFn encode distinct
  have hEnums : sq6BridgeGenericArtifact.artifact.system.enums =
      sq6BridgeSpecialized.program.enums := sq6BridgeGenericArtifact.enums_eq
  have derived' :
      Circuit.Derives sq6BridgeGenericArtifact.artifact.system
        ((ROM.ofHeap [(.field 42 : SourceValue WitnessF)] encode).encode
          sq6BridgeGenericArtifact.artifact.system.enums)
        ⟨"Prog::f0", wires, output⟩ := by
    simpa only [GenericArtifact.system, hEnums] using derived
  obtain ⟨hSigned, hDer, _⟩ :=
    sq6BridgePhysical.derives_of_ofHeap [(.field 42 : SourceValue WitnessF)] encode
      (by simp [sq6BridgeGenericArtifact, sq6BridgeArtifact]) derived'
  obtain ⟨rows, hCheck⟩ := Physical.Prepared.checkMemo_of_ofHeap_of_valid
    sq6BridgeGenericArtifact.valid sq6BridgePhysical [(.field 42 : SourceValue WitnessF)]
    encode distinct (by simp) derived'
  have hValid := WidthROM.ofHeapEncode_valid [(.field 42 : SourceValue WitnessF)]
    encode sq6BridgeSpecialized.program.enums distinct
  simp only [Value.mapAddress] at hOut hRep
  exact ⟨sq6BridgeOrig_checkPtrEqFree, sq6Bridge_checkTypedFunction_f1,
    sq6Bridge_ptrEqFree_false, sq6Bridge_physical_prepare_ok, sq6BridgeWrap_exactEvalFn,
    encode, wires, output, rows, hArgs, hOut, hValid, hSigned,
    by simpa only [GenericArtifact.system, hEnums] using hDer,
    by simpa only [GenericArtifact.system, hEnums] using hCheck, hCells, hRep⟩

private theorem sq6_splitPath_Progf0 : Modules.splitPath "Prog::f0" = ["Prog", "f0"] := by
  unfold Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem sq6_splitPath_E0 : Modules.splitPath "E0" = ["E0"] := by
  unfold Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem sq6_splitPath_f1 : Modules.splitPath "f1" = ["f1"] := by
  unfold Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem sq6_splitPath_f1Slow : Modules.splitPath "f1_slow" = ["f1_slow"] := by
  unfold Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

/-- Concrete `Modules.Assembly` for `sq6BridgeProgram`. -/
def sq6BridgeAssembly : Modules.Assembly sq6BridgeProgram where
  instances := [.mk "Prog" []]
  fragments := {
    values := [{
      key := .mk "Prog" []
      decl := {
        name := "Prog"
        body := .definitions {
          program := {
            enums := [sq6E0DeclUnqual]
            functions := [sq6F0Unqual, sq6F1WrapUnqual, sq6F1SlowUnqual]
          }
        }
      }
      definitions := {
        program := {
          enums := [sq6E0DeclUnqual]
          functions := [sq6F0Unqual, sq6F1WrapUnqual, sq6F1SlowUnqual]
        }
      }
      found := rfl
      body := rfl
      arity := rfl
      names := {
        lookup := fun _ path =>
          if path == "E0" then .ok "Prog::E0"
          else if path == "f1" then .ok "Prog::f1"
          else if path == "f1_slow" then .ok "Prog::f1_slow"
          else .error "unused"
        valid := fun _ path name hok => by
          have hsym : (Modules.Ref.mk "Prog" []).symbol = "Prog" := by simp [Modules.Ref.symbol]
          have hclosed : ([Modules.Ref.mk "Prog" []]).contains (.mk "Prog" []) = true := by
            simp only [List.contains_cons, Modules.Ref.beq_refl, Bool.true_or]
          cases hE0 : (path == "E0") with
          | true =>
            have hpath : path = "E0" := beq_iff_eq.mp hE0
            subst hpath; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            refine ⟨.mk "Prog" [], ?_, hclosed⟩
            have hd := Modules.NameDenotes.local (p := sq6BridgeProgram)
              (owner := .mk "Prog" []) (bindings := []) sq6_splitPath_E0
            simpa [Modules.rename, hsym] using hd
          | false =>
            simp only [hE0, Bool.false_eq_true, ↓reduceIte] at hok
            cases hf1 : (path == "f1") with
            | true =>
              have hpath : path = "f1" := beq_iff_eq.mp hf1
              subst hpath; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              refine ⟨.mk "Prog" [], ?_, hclosed⟩
              have hd := Modules.NameDenotes.local (p := sq6BridgeProgram)
                (owner := .mk "Prog" []) (bindings := []) sq6_splitPath_f1
              simpa [Modules.rename, hsym] using hd
            | false =>
              simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hok
              cases hf1s : (path == "f1_slow") with
              | true =>
                have hpath : path = "f1_slow" := beq_iff_eq.mp hf1s
                subst hpath; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
                refine ⟨.mk "Prog" [], ?_, hclosed⟩
                have hd := Modules.NameDenotes.local (p := sq6BridgeProgram)
                  (owner := .mk "Prog" []) (bindings := []) sq6_splitPath_f1Slow
                simpa [Modules.rename, hsym] using hd
              | false => simp [hf1s] at hok
      }
      program := sq6BridgeWrapGenericProgram
      relocated := by
        have hf1u : sq6F1WrapUnqual = {
            name := "f1"
            params := [("p0", .ptr .field), ("p1", .ptr .field)]
            result := .named "E0" []
            body := .matchValue (.builtin .ptrEq [.var "p0", .var "p1"])
              [ (.literal 1, .construct "E0" (some []) "C0" [])
              , (.wildcard, .call "f1_slow" (some []) [.var "p0", .var "p1"]) ] } := by
          simp [sq6F1WrapUnqual, ptrEqWrapperBody, sq6BridgeWrapSpec,
            Lower.matchE, Lower.callE, Lower.vE, TypedRep.enumName, slowFunName,
            sq6_natDigits_0, sq6_natDigits_1, Generic.Expr.map, Generic.Pattern.map]
        have hf1g : sq6F1WrapGen = {
            name := "Prog::f1"
            params := [("p0", .ptr .field), ("p1", .ptr .field)]
            result := .named "Prog::E0" []
            body := .matchValue (.builtin .ptrEq [.var "p0", .var "p1"])
              [ (.literal 1, .construct "Prog::E0" (some []) "C0" [])
              , (.wildcard, .call "Prog::f1_slow" (some []) [.var "p0", .var "p1"]) ] } :=
          congrArg (fun b => { sq6F1WrapGen with body := b }) sq6F1WrapGen_body_eq
        dsimp only [sq6BridgeWrapGenericProgram]
        rw [hf1u, hf1g]
        simp [Modules.rewrite, Modules.rename, Modules.reexpr, Modules.repattern,
          Modules.retype, Generic.Builtin.mapTypesM, Generic.Pattern.bindingNames,
          Modules.Ref.symbol, sq6E0DeclUnqual, sq6E0DeclQual,
          sq6F0Unqual, sq6F0BodyUnqual, sq6F0Gen, sq6F0BodyQual,
          sq6F1SlowUnqual, sq6F1SlowGen,
          pure, Except.pure, bind, Except.bind]
    }]
    covers := rfl
  }
  program := sq6BridgeWrapGenericProgram
  assembled := by
    simp [Modules.combine, Modules.append, sq6BridgeWrapGenericProgram]

/-- Concrete `Modules.Selection` resolving `"Prog::f0"` via `NameDenotes.qualified`. -/
def sq6BridgeSelection :
    Modules.Selection sq6BridgeProgram sq6BridgeAssembly.instances where
  external := "Prog::f0"
  resolved := {
    target := .mk "Prog" []
    name := "Prog::f0"
    denotes := by
      have hsym : (Modules.Ref.mk "Prog" []).symbol = "Prog" := by simp [Modules.Ref.symbol]
      have hren : Modules.rename (Modules.Ref.mk "Prog" []).symbol "f0" = "Prog::f0" := by
        simp [Modules.rename, hsym]
      have hq : Modules.NameDenotes sq6BridgeProgram (.mk "" []) [] "Prog::f0"
          (.mk "Prog" []) (Modules.rename (Modules.Ref.mk "Prog" []).symbol "f0") :=
        .qualified (ref := .mk "Prog" []) (member := "f0")
          (by simpa [hsym] using sq6_splitPath_Progf0)
          (.definitions (decl := {
            name := "Prog"
            body := .definitions {
              program := {
                enums := [sq6E0DeclUnqual]
                functions := [sq6F0Unqual, sq6F1WrapUnqual, sq6F1SlowUnqual]
              }
            }
          }) (definitions := {
            program := {
              enums := [sq6E0DeclUnqual]
              functions := [sq6F0Unqual, sq6F1WrapUnqual, sq6F1SlowUnqual]
            }
          }) rfl rfl .nil rfl)
      rwa [hren] at hq
    closed := by
      change ([Modules.Ref.mk "Prog" []]).contains (.mk "Prog" []) = true
      simp only [List.contains_cons, Modules.Ref.beq_refl, Bool.true_or]
  }

/-- Module-level Squares 5 → 6 non-vacuity corollary exercising
`modulesArtifact_physical_all_complete_exact` directly on `sq6BridgeProgram`
(the real Goldilocks `Modules.Program` containing `"Prog::f0"` + `PtrEqReflect`-wrapped `"Prog::f1"`). -/
theorem sq6_forward_modules_nonvacuous
    (hprep : Generic.prepare sq6BridgeAssembly.program = .ok sq6BridgeWrapSource) :
    let prepared : Modules.Prepared sq6BridgeProgram :=
      ⟨⟨sq6BridgeAssembly, sq6BridgeWrapSource, hprep⟩, [sq6BridgeSelection]⟩
    let compiled : ModulesArtifact prepared :=
      ⟨sq6BridgeSpecialized, sq6BridgeGenericArtifact⟩
    let physical : Physical.Prepared compiled.circuit.artifact := sq6BridgePhysical
    compiled.specialized.program.ptrEqFree = false ∧
    Physical.prepare compiled.circuit.artifact = .ok physical ∧
    ∃ (encode : Nat → WitnessF)
      (wires : List (WireValue WitnessF))
      (output : WireValue WitnessF)
      (rows : List (Circuit.WeightedRow WitnessF)),
      let wrom := WidthROM.ofHeapEncode [(.field 42 : SourceValue WitnessF)]
        encode compiled.specialized.program.enums
      let decodedRom :=
        ((ROM.ofHeap [(.field 42 : SourceValue WitnessF)] encode).encode
          compiled.specialized.program.enums).decode compiled.specialized.program.enums
      DecodesValues compiled.circuit.system.enums wires [] ∧
      output.decode compiled.circuit.system.enums = some (.ptr .field (encode 0)) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed compiled.circuit.system ⟨"Prog::f0", wires, output⟩ ∧
      Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨"Prog::f0", wires, output⟩) ∧
      physical.checkMemo wrom ⟨"Prog::f0", wires, output⟩ rows = .ok () ∧
      HeapCells decodedRom encode [.field 42] ∧
      Represents decodedRom [.field 42] (.ptr .field 0) (.ptr .field (encode 0)) := by
  intro prepared compiled physical
  have hFind : prepared.find? "Prog::f0" = some sq6BridgeSelection := by
    simp [prepared, Modules.Prepared.find?, sq6BridgeSelection]
  have hCap : ([(.field 42 : SourceValue WitnessF)]).length ≤ Fintype.card WitnessF := by
    simp [WitnessF, Aiur.Library.U32.Goldilocks.F, Aiur.Library.U32.Goldilocks.modulus]
  obtain ⟨encode, wires, output, rows, hArgs, hOut, hValid, hSigned, hDer, hMemo, _, hCells, hRep⟩ :=
    modulesArtifact_physical_all_complete_exact compiled physical hFind
      sq6BridgeWrap_exactEvalFn hCap
  simp only [Value.mapAddress, sq6BridgeSelection] at hOut hRep hSigned hDer hMemo
  exact ⟨sq6Bridge_ptrEqFree_false, sq6Bridge_physical_prepare_ok,
    encode, wires, output, rows, hArgs, hOut, hValid, hSigned, hDer, hMemo, hCells, hRep⟩

end GoldilocksNonVacuityWitness

end IxCC.AiurBackend.OptimizedForwardBridge

/-! ## 5. Axiom Hygiene Fences -/

section Sq6BridgeAxiomAudit

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.exactEvalFn_of_evalFn_checkSourcePtrEqFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.exactEvalFn_of_evalFn_checkSourcePtrEqFree

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.evalFn_worldFwdSubExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.evalFn_worldFwdSubExact

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.evalFn_certifiedLinkFns_forward_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.evalFn_certifiedLinkFns_forward_exact

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.evalExpr_ptrEqWrapper_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.evalExpr_ptrEqWrapper_exact

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.evalFn_lift_to_exact_with_ptrEqWraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.evalFn_lift_to_exact_with_ptrEqWraps

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.worldProvidesFnWellFormed_of_checkTypedFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.worldProvidesFnWellFormed_of_checkTypedFunction

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.typedForwardWorld_provides_of_checkTypedWorldFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.typedForwardWorld_provides_of_checkTypedWorldFull

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.typedForwardWorld_of_checkTypedWorldFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.typedForwardWorld_of_checkTypedWorldFull

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_VSet

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_typed

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_limb

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical_VSet

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_grouped

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_ptrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_ptrEq

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.sq6_forward_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.sq6_forward_nonvacuous

/-- info: 'IxCC.AiurBackend.OptimizedForwardBridge.sq6_forward_modules_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.OptimizedForwardBridge.sq6_forward_modules_nonvacuous

end Sq6BridgeAxiomAudit
