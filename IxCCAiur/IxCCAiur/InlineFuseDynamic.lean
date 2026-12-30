import IxCCAiur.InlineFuseCheck
import IxCCAiur.InlineFuseDriverBridge

/-! # Square 5 `InlineFuse` Dynamic Driver Bridge & Non-Vacuity (`S5-04`)

Closes the double-vacuity of the fused `InlineFuse` / `IxVMCertChain` driver gate (`S5-04`):
1. **Dynamic Driver Checkers (`checkInlineFuseDriverDynamic`, `checkInlineFuseDriverExceptDynamic`)**:
   combine `checkInlineFuseSideCond(Except)Dynamic` (parameterized by `fnSigsOfSource sPruned`,
   automatically covering `IxVMIO::*`, `Blake3::*`, `KernelPrim::*`, `BytesPrim::*`,
   `CodecPrim::*`, `ContainerPrim::*`, `Fields::*`, `Goldilocks::*`, `UInt8::*`, `UInt32::*`,
   `UInt64::*`, `U8Byte::*`, plus `UInt64::U64` 8-byte `.index`/`.array` for `u64ShrFn`/
   `u64ShlFn`), `checkEmittedHelpersSelfContained` (without demanding unused `UInt32` helpers),
   core/pass-through partition validation, and source-level world checks.
2. **End-to-End Sound Backward Simulation (`inlineFuse_driver_except_dynamic_backward`,
   `inlineFuse_driver_except_dynamic_backward_N`)**:
   lifts any `EvalFn` / depth-bounded `EvalFnN` in the fused & pruned source `sPruned.world`
   into `unfusedWorldExcept skip sPruned.world lpOrig.program.functions` at the exact same
   call-depth bound `inlineFuseDepthBound u32D d = 8 * d + 15 * u32D + 22`, supporting
   programs containing `ParamsEntry` / `IxVMIO::*` / `Blake3::*` / `*Prim::*` / `u64_shr` /
   `u64_shl` and partial `UInt32` helper sets.
3. **Compile-Time Goldilocks Non-Vacuity Witness (`inlineFuseDriver_nonvacuous_with_ixvmio`)**:
   constructs a real `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` containing BOTH
   an `IxVMIO::read_tag` reader (invoked by a `ParamsEntry`-style entrypoint), an outer
   skipped wrapper `"IxVM::verify_claim"`, and a genuinely inlined & `Peephole`-fused
   `UInt32::add3` function using only `u32_of_field` (without `u32_shr`/`u32_shl`/`u32_mul`),
   and proves `checkInlineFuseDriverExceptDynamic ... = true` + constructive
   `U32WorldSpecBounded` + negative controls confirming the old static gate returns `false`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. Strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.InlineFuseNonVac

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Expr Pat Fn qualified qualifyName qualifyPat qualifyPatF qualifyExpr qualifyExprF isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (no_evalExit_of_plain)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty)
open IxCC.AiurBackend.TypedLower
  (LoweredProgram checkU24Fn checkU56Fn split32_24Fn subBorrow56Fn mul56Fn divmod56Fn
   pow56LoopFn pow56Fn u32MulFn u32OfFieldFn u32ShrFn u32ShlFn u64ShrFn u64ShlFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof
open IxCC.AiurBackend.InlineFuseDriverBridge

/-! ## Section 1: Core/Pass-Through Partition & Dynamic Driver Checkers -/

section DynamicDriverDefs

/-- Standard 12 `Prog::` arithmetic & `UInt32` helpers used to constructively inhabit
`U32WorldSpecBounded` even when `fns` only emits a subset of the 4 `UInt32` helpers. -/
def standardU32HelperFns : List Fn :=
  [ checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
    mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn,
    u32MulFn, u32OfFieldFn, u32ShrFn, u32ShlFn ]

/-- Missing standard `UInt32` helpers not already present in `fns` (used purely at the proof
layer to discharge `U32WorldSpecBounded` / `HelpersSelfContainedN` on `coreFnsAug`). -/
def missingStdU32Helpers (fns : List Fn) : List Fn :=
  let names := fns.map (·.name)
  standardU32HelperFns.filter fun h => !names.contains h.name

/-- Lawful structural Boolean equality on `Lower.Fn`. -/
def fnEqB (a b : Fn) : Bool :=
  a.name == b.name && a.typeParams == b.typeParams && a.params == b.params &&
  a.result == b.result && a.body == b.body && a.isInline == b.isInline

private theorem fnEqB_eq {a b : Fn} (h : fnEqB a b = true) : a = b := by
  cases a; cases b
  simp only [fnEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- Helper taking precomputed `inlNames = (buildInlineMap fns).map Prod.fst` and
`optFull = optimizeFns fns` so callers looping over `fns` compute `optimizeFns fns`
once instead of `O(|fns|)` times. -/
def isVerbatimUnderOptimizePre (inlNames : List String) (optFull : List Fn) (f : Fn) : Bool :=
  !inlNames.contains f.name &&
    match optFull.find? (fun g => g.name == f.name) with
    | some g => fnEqB g f
    | none => false

/-- Whether `f` is never inlined by `buildInlineMap fns (profileRows := profileRows)` and is kept
verbatim unchanged by `optimizeFns fns profileRows`. -/
def isVerbatimUnderOptimize (fns : List Fn) (f : Fn)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  isVerbatimUnderOptimizePre ((buildInlineMap fns (profileRows := profileRows)).map Prod.fst)
    (optimizeFns fns profileRows) f

mutual

/-- Collect all unqualified `Prog` callee names occurring inside `e`. -/
def progCalleesOf : Expr → List String
  | .call nm _ xs =>
    (if Lower.hasDoubleColon nm.toList then [] else [nm]) ++ progCalleesOfList xs
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => progCalleesOfList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => progCalleesOf x
  | .binary _ l r => progCalleesOf l ++ progCalleesOf r
  | .letValue _ x b => progCalleesOf x ++ progCalleesOf b
  | .matchValue s arms => progCalleesOf s ++ progCalleesOfArms arms
  | .literal _ | .var _ | .global _ _ => []

def progCalleesOfList : List Expr → List String
  | [] => []
  | x :: xs => progCalleesOf x ++ progCalleesOfList xs

def progCalleesOfArms : List (Pat × Expr) → List String
  | [] => []
  | (_, b) :: rest => progCalleesOf b ++ progCalleesOfArms rest

end

/-- Bounded fixpoint closing a set of function names downward under `Prog` calls within `fns`. -/
def closeNamesDown (fns : List Fn) : Nat → List String → List String
  | 0, acc => acc
  | fuel + 1, acc =>
    let added := (fns.filter fun f => acc.contains f.name).flatMap fun f =>
      (progCalleesOf f.body).filter fun c => !acc.contains c
    if added.isEmpty then acc
    else closeNamesDown fns fuel (acc ++ added.eraseDups)

/-- Active `InlineFuse`-optimized core subset of `fns`: every function in `fns` that is either
inlined or modified by `optimizeFns fns profileRows`, closed downward under `Prog` calls in `fns`. -/
def coreFns (fns : List Fn) (profileRows : Std.HashMap String Nat := {}) : List Fn :=
  let inlNames := (buildInlineMap fns (profileRows := profileRows)).map Prod.fst
  let optFull := optimizeFns fns profileRows
  let seeds := (fns.filter fun f => !isVerbatimUnderOptimizePre inlNames optFull f).map (·.name)
  let closed := closeNamesDown fns (fns.length + 1) seeds
  fns.filter fun f => closed.contains f.name

/-- Proof-level augmented core function list appending any unused standard `UInt32` helpers. -/
def coreFnsAug (fns : List Fn) (profileRows : Std.HashMap String Nat := {}) : List Fn :=
  let core := coreFns fns profileRows
  core ++ missingStdU32Helpers core

/-- Greatest-fixpoint shrinking of a verbatim function list so every retained function calls
only non-`"Prog::"` functions or other functions in the retained list. -/
def shrinkVerbatimClosed : Nat → List Fn → List Fn
  | 0, cur => cur
  | fuel + 1, cur =>
    let qnames := cur.map fun f => qualified f.name
    let next := cur.filter fun f =>
      exprCallsBool (fun nm => !isProgQName nm || qnames.contains nm) (qualifyExpr f.body)
    if next.length == cur.length then cur
    else shrinkVerbatimClosed fuel next

/-- Largest subset of `fns` that is both verbatim unchanged by `optimizeFns fns profileRows` and
closed under `"Prog::"` calls (automatically capturing `u64ShrFn`, `u64ShlFn`, and fixed helpers). -/
def verbatimClosedFns (fns : List Fn) (profileRows : Std.HashMap String Nat := {}) : List Fn :=
  let inlNames := (buildInlineMap fns (profileRows := profileRows)).map Prod.fst
  let optFull := optimizeFns fns profileRows
  let init := fns.filter (isVerbatimUnderOptimizePre inlNames optFull)
  shrinkVerbatimClosed (init.length + 1) init

/-- Check that `fnsCore` is a call-closed subset of `fns` (both before and after `optimizeFns`). -/
def checkCoreClosed (fns fnsCore : List Fn)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  let coreQNames := fnsCore.map fun f => qualified f.name
  let optFull := optimizeFns fns profileRows
  fnsCore.all (fun f =>
    exprCallsBool (fun nm => !isProgQName nm || coreQNames.contains nm) (qualifyExpr f.body) &&
    match optFull.find? (fun g => g.name == f.name) with
    | some gf =>
      exprCallsBool (fun nm => !isProgQName nm || coreQNames.contains nm) (qualifyExpr gf.body)
    | none => false)

/-- Check that `optimizeFns fns profileRows` and `optimizeFns fnsCoreAug profileRows` agree
verbatim on every `f ∈ fnsCore` and that `optimizeFns fnsCoreAug profileRows` has distinct
function names. -/
def checkCoreOptAgrees (fns fnsCore fnsCoreAug : List Fn)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  let optFull := optimizeFns fns profileRows
  let optCore := optimizeFns fnsCoreAug profileRows
  decide ((optCore.map (·.name)).Nodup) &&
  fnsCore.all fun f =>
    match optFull.find? (fun g => g.name == f.name),
          optCore.find? (fun g => g.name == f.name) with
    | some gf, some gc => fnEqB gf gc
    | _, _ => false

/-- Check that `verbatimClosedFns fns profileRows` is indeed closed under `"Prog::"` calls and
verbatim under `optimizeFns fns profileRows`. -/
def checkVerbatimClosedOk (fns : List Fn)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  let inlNames := (buildInlineMap fns (profileRows := profileRows)).map Prod.fst
  let optFull := optimizeFns fns profileRows
  let vc := verbatimClosedFns fns profileRows
  let vcQNames := vc.map fun f => qualified f.name
  vc.all fun f =>
    isVerbatimUnderOptimizePre inlNames optFull f &&
    exprCallsBool (fun nm => !isProgQName nm || vcQNames.contains nm) (qualifyExpr f.body)

/-- **Wrapper-Exempt Dynamic Driver Check (`S5-04`):**
combines `checkInlineFuseSideCondExceptDynamic` (parameterized by `fnSigsOfSource sPruned`),
`checkEmittedHelpersSelfContained`, core/pass-through partition verification, and all
source-level world hygiene checks. -/
def checkInlineFuseDriverExceptDynamic {F : Type} [Field F] [DecidableEq F]
    (skip : List String) (sPruned : Generic.Source F)
    (roots : List String) (lpOrig : LoweredProgram)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  let enums := lpOrig.program.enums
  let fns := lpOrig.program.functions
  let extraSigs := fnSigsOfSource sPruned
  let extraTrivial := extraSigs.filter fun e => !skip.contains e.1 && isValOkTrivial enums e.2.2
  let fnsCore := coreFns fns profileRows
  let fnsCoreAug := coreFnsAug fns profileRows
  let coreNames := fnsCore.map (·.name)
  let vcNames := (verbatimClosedFns fns profileRows).map (·.name)
  let inlNames := (buildInlineMap fns (profileRows := profileRows)).map Prod.fst
  let optFull := optimizeFns fns profileRows
  let sigsWith := fnSigsOfWith extraTrivial fns
  skip.all (fun nm => !isProgQName nm) &&
  checkInlineFuseSideCondExceptDynamic skip extraSigs enums fns &&
  checkTypedTier sPruned lpOrig.tier &&
  checkPrunedFunctions sPruned roots fns profileRows &&
  checkOnlyPruned sPruned roots fns profileRows &&
  checkNoDollarCalls sPruned &&
  checkNoCallsTo skip sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned &&
  checkLibNoProgCallsExcept skip sPruned &&
  checkEmittedHelpersSelfContained sPruned fns &&
  checkInlineFuseSideCondExt extraTrivial enums fnsCoreAug &&
  checkHelpersSelfContained fnsCoreAug &&
  checkCoreClosed fns fnsCore profileRows &&
  checkCoreOptAgrees fns fnsCore fnsCoreAug profileRows &&
  checkVerbatimClosedOk fns profileRows &&
  fns.all fun f =>
    coreNames.contains f.name ||
    (isVerbatimUnderOptimizePre inlNames optFull f &&
      (tcCheck sigsWith enums f.params f.body f.result ||
       (vcNames.contains f.name && isValOkTrivial enums f.result)))

/-- **Dynamic Driver Check (`skip := []`, `S5-04`).** -/
def checkInlineFuseDriverDynamic {F : Type} [Field F] [DecidableEq F]
    (sPruned : Generic.Source F) (roots : List String) (lpOrig : LoweredProgram)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  checkInlineFuseDriverExceptDynamic [] sPruned roots lpOrig profileRows

end DynamicDriverDefs

/-! ## Section 2: Generic Depth-Bounded Typed Expression Transfer -/

section GenericTypedTransfer

variable {F : Type} [Field F] [DecidableEq F]

private theorem mem_zip_of_getElem?' {α β : Type} {xs : List α} {ys : List β} {i : Nat}
    {a : α} {b : β} (hx : xs[i]? = some a) (hy : ys[i]? = some b) :
    (a, b) ∈ xs.zip ys := by
  obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hi2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp [hi1, hi2], by simp⟩

variable {w1 w2 : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {d D : Nat}

mutual

/-- Polymorphic depth-bounded typed transfer for `HasTy` under ANY signature table `sigs`
(including `fnSigsOfWith extraTrivial fns`). -/
theorem evalExprN_transfer_typed_N_gen
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d, ∀ qnm ptys rty args h r h',
      sigs qnm = some (ptys, rty) →
      List.Forall₂ (ValOk enums h h.length) ptys args →
      EvalFnN w1 d' qnm args h r h' →
      ∃ d2 < D, EvalFnN w2 d2 qnm args h r h' ∧ ValOk enums h' h'.length rty r) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty}
      {h h' : Heap F} {r : SourceValue F},
      HasTy sigs enums Γ e t →
      EnvOk enums h h.length Γ locals →
      EvalExprN w1 d [] locals (qualifyExprF F e) h r h' →
      EvalExprN w2 D [] locals (qualifyExprF F e) h r h' ∧ ValOk enums h' h'.length t r
  | _, _, _, _, _, _, _, .literal, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact ⟨.literal, by simp⟩
  | _, _, _, _, _, _, _, .var hl, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hfound =>
      obtain ⟨v, hv, hok⟩ := henv _ _ hl
      rw [hfound, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨_, rfl⟩ := hv
      exact ⟨.var hfound, hok⟩
  | _, _, _, _, _, _, _, .tuple items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N_gen haux hcall items henv xs
      refine ⟨.tuple xs2, ?_⟩
      unfold ValOk
      intro p hp
      obtain ⟨i, hi1, hpi⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zip] at hpi; rw [← hpi]
      have hget := (List.forall₂_iff_get.mp hvals).2 i (by simp at hi1; omega) (by simp at hi1; omega)
      simpa [List.get_eq_getElem] using hget
  | _, _, _, _, _, _, _, .array (t := t) (n := n) _ items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | array xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N_gen haux hcall items henv xs
      refine ⟨.array xs2, ValOk_array_of_elems ?_ ?_⟩
      · have := hvals.length_eq; simp at this; exact this.symm
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlenEq := hvals.length_eq
        have hi' : i < (List.replicate n t).length := by omega
        have hget := (List.forall₂_iff_get.mp hvals).2 i hi' hi
        simpa [List.get_eq_getElem, List.getElem_replicate] using hget
  | _, _, _, _, _, _, _, .repeat hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      refine ⟨.repeat item2, ValOk_array_of_elems List.length_replicate ?_⟩
      intro x hxMem; rw [List.eq_of_mem_replicate hxMem]; exact hok
  | _, _, _, _, _, _, _, .index (i := idx) hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      refine ⟨.index item2 hproj, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [projectValue] at hproj
        cases hget : vs[idx]? with
        | none => rw [hget] at hproj; cases hproj
        | some res =>
          rw [hget] at hproj
          simp only [pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          exact ValOk_array_elem hok _ (List.mem_of_getElem? hget)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .project (i := idx) hx hget, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      refine ⟨.project item2 hproj, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [projectValue] at hproj
        cases hgv : vs[idx]? with
        | none => rw [hgv] at hproj; cases hproj
        | some res =>
          rw [hgv] at hproj
          simp only [pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          unfold ValOk at hok
          exact hok (_, _) (mem_zip_of_getElem?' hget hgv)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .slice (t := t) (m := m) hnot hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice item hsliced =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      refine ⟨.slice item2 hsliced, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [sliceValue, bind, Except.bind, pure, Except.pure] at hsliced
        split at hsliced
        · cases hsliced
        · simp only [Except.ok.injEq] at hsliced
          subst hsliced
          unfold ValOk
          have hne : (t == u8Ty && m == 4) = false := by simp [beq_false_of_ne hnot]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          intro x hxMem
          exact ValOk_array_elem hok x (List.mem_of_mem_drop (List.mem_of_mem_take hxMem))
      | field _ | ptr _ _ | construct _ _ _ => simp [sliceValue] at hsliced
  | _, _, _, _, _, _, _, .construct h1 h2 h3 h4 hctor items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | construct xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N_gen haux hcall items henv xs
      refine ⟨.construct xs2, ?_⟩
      unfold ValOk
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
        beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
      intro _
      rw [hctor]
      intro p hp
      obtain ⟨i, hi1, hpi⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zip] at hpi; rw [← hpi]
      have hget := (List.forall₂_iff_get.mp hvals).2 i (by simp at hi1; omega) (by simp at hi1; omega)
      simpa [List.get_eq_getElem] using hget
  | _, _, _, _, _, _, r, .builtin (op := op) items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin xs ha =>
      obtain ⟨xs2, _⟩ := evalArgsN_transfer_typed_N_gen haux hcall items henv xs
      refine ⟨.builtin xs2 ha, ?_⟩
      cases op <;> (unfold builtinResultTy ValOk; cases r <;> simp)
  | _, _, _, _, _, _, _, .store hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      refine ⟨.store item2, ?_⟩
      unfold ValOk
      exact ⟨by simp, _, by simp, hok.mono (Heap.Extends.snoc _ _) (Nat.le_refl _)⟩
  | _, _, _, _, _, _, _, .load hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load item hload =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      refine ⟨.load item2 hload, ?_⟩
      rename_i val
      cases val with
      | ptr pt addr =>
        unfold ValOk at hok
        obtain ⟨hlt, w, hget, hw⟩ := hok
        simp only [loadValue, hget, pure, Except.pure] at hload
        split at hload
        · cases hload
        · simp only [bind, Except.bind, Except.ok.injEq] at hload
          subst hload
          exact hw.mono (Heap.Extends.refl _) (Nat.le_of_lt hlt)
      | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
  | _, _, _, _, _, _, _, .hint hfo hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint item ht =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      exact ⟨.hint item2 (by rw [← haux.typed_eq]; exact ht), ValOk_of_isFieldOnlyTy _ hfo⟩
  | _, _, _, _, _, _, _, .neg hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg item hop =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv item
      exact ⟨.neg item2 hop, by simp⟩
  | _, _, _, _, _, _, _, .binary hl hr, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      obtain ⟨el2, _⟩ := evalExprN_transfer_typed_N_gen haux hcall hl henv el
      have hext := el2.toEvalExpr.heap_extends
      obtain ⟨er2, _⟩ := evalExprN_transfer_typed_N_gen haux hcall hr (henv.mono hext hext.length_le) er
      exact ⟨.binary el2 er2 hop, by simp⟩
  | _, _, _, _, _, _, _, .call (nm := nm) hsig items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | call hlt xs cal =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N_gen haux hcall items henv xs
      have hinst : instanceName [] (qualifyName nm) (Option.map (List.map Lower.qualifyTy) (some [])) =
          qualifyName nm := by
        simp [instanceName, Instance.symbol]
      rw [hinst] at cal
      obtain ⟨d2, hd2, cal2, hok⟩ := hcall _ hlt _ _ _ _ _ _ _ hsig hvals cal
      exact ⟨.call hd2 xs2 (by rw [hinst]; exact cal2), hok⟩
  | _, _, _, _, _, _, _, .letValue hx hp hb, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      obtain ⟨evX2, hokX⟩ := evalExprN_transfer_typed_N_gen haux hcall hx henv evX
      have hext := evX2.toEvalExpr.heap_extends
      have hm2 := hm
      rw [haux.matchPattern_eq] at hm2
      have hbs := patHasTy_matchPattern hp hokX hm2
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed_N_gen haux hcall hb henvB evB
      exact ⟨.letValue evX2 hm2 evB2, hokB⟩
  | _, _, _, _, _, _, _, .matchValue hs harms, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      obtain ⟨evS2, hokS⟩ := evalExprN_transfer_typed_N_gen haux hcall hs henv evS
      have hext := evS2.toEvalExpr.heap_extends
      have hsel2 := hsel
      rw [haux.selectArm_eq] at hsel2
      have hsel2' := hsel2
      rw [map_qualifyArmsF] at hsel2'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel2'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed_N_gen haux hcall hb henvB evB
      exact ⟨.matchValue evS2 hsel2 evB2, hokB⟩
termination_by _ _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_transfer_typed_N_gen
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d, ∀ qnm ptys rty args h r h',
      sigs qnm = some (ptys, rty) →
      List.Forall₂ (ValOk enums h h.length) ptys args →
      EvalFnN w1 d' qnm args h r h' →
      ∃ d2 < D, EvalFnN w2 d2 qnm args h r h' ∧ ValOk enums h' h'.length rty r) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Expr} {ts : List Lower.Ty}
      {h h' : Heap F} {vs : List (SourceValue F)},
      HasTyList sigs enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      EvalArgsN w1 d [] locals (xs.map (qualifyExprF F)) h vs h' →
      EvalArgsN w2 D [] locals (xs.map (qualifyExprF F)) h vs h' ∧
        List.Forall₂ (ValOk enums h' h'.length) ts vs
  | _, _, _, _, _, _, _, .nil, _, ev => by cases ev; exact ⟨.nil, .nil⟩
  | _, _, _, _, _, _, _, .cons hd tl, henv, ev => by
    cases ev with
    | cons evH evT =>
      obtain ⟨evH2, hokH⟩ := evalExprN_transfer_typed_N_gen haux hcall hd henv evH
      have hext1 := evH2.toEvalExpr.heap_extends
      obtain ⟨evT2, hokT⟩ := evalArgsN_transfer_typed_N_gen haux hcall tl (henv.mono hext1 hext1.length_le) evT
      have hext2 := evT2.heap_extends
      exact ⟨.cons evH2 evT2, .cons (hokH.mono hext2 hext2.length_le) hokT⟩
termination_by _ _ xs _ _ _ _ _ _ _ => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

end

end GenericTypedTransfer

/-! ## Section 3: Dynamic `InlineFuse` Backward Simulation (`S5-04`) -/

section DynamicBackward

variable {F : Type} [Field F] [DecidableEq F]

private theorem qualified_beq_iff (a b : String) :
    (qualified a == qualified b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hq : qualified a ≠ qualified b := fun heq => h (qualified_inj heq)
    simp [beq_false_of_ne h, beq_false_of_ne hq]

private theorem find?_qualified_eq_find?_name (fns : List Fn) (nm : String) :
    fns.find? (fun f => qualified f.name == qualified nm) =
      fns.find? (fun f => f.name == nm) := by
  simp only [qualified_beq_iff]

private theorem find?_name_eq_of_nodup {fns : List Fn} (hnd : (fns.map (·.name)).Nodup)
    {f : Fn} (hf : f ∈ fns) :
    fns.find? (fun g => g.name == f.name) = some f := by
  induction fns with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | htl
    · simp
    · have hne : hd.name ≠ f.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [beq_false_of_ne hne]
      exact ih hnd.2 htl

private theorem eq_of_name_eq_nodup {fns : List Fn} (hnd : (fns.map (·.name)).Nodup)
    {f g : Fn} (hf : f ∈ fns) (hg : g ∈ fns) (hnm : f.name = g.name) : f = g := by
  have h1 := find?_name_eq_of_nodup hnd hf
  have h2 := find?_name_eq_of_nodup hnd hg
  rw [hnm, h2, Option.some.injEq] at h1
  exact h1.symm

omit [Field F] in
private theorem stripProgAndSkipWorld_calls_nonProg {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hprep : (stripProgAndSkipWorld skip s.world).prepare m a = .ok (ts, locs, body)) :
    exprCallsSatisfy (fun x => isProgQName x = false) ts body := by
  simp only [stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok cv =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      exact exprCallsSatisfy_constantExpr _ [] cv
  | some key =>
    rw [hof] at hprep
    dsimp only at hprep
    cases hcond : (isProgQName key.name || skip.contains key.name) with
    | true =>
      rw [hcond] at hprep
      simp only [↓reduceIte] at hprep
      cases hprep
    | false =>
      rw [hcond] at hprep
      simp only [Bool.false_eq_true, ↓reduceIte] at hprep
      simp only [Bool.or_eq_false_iff] at hcond
      obtain ⟨hpf, hns⟩ := hcond
      simp only [Source.world, sourceWorld] at hprep
      cases hsf : s.program.sourceFunction? m with
      | none =>
        rw [hsf] at hprep
        simp only [bind, Except.bind] at hprep
        cases hlm : lookupMap s.tables m a with
        | error _ => rw [hlm] at hprep; cases hprep
        | ok cv =>
          rw [hlm] at hprep
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, _, rfl⟩ := hprep
          exact exprCallsSatisfy_constantExpr _ [] cv
      | some sf =>
        rw [hsf] at hprep
        simp only [SourceFunction.prepare] at hprep
        split at hprep
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, _, rfl⟩ := hprep
          obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
          rw [hof] at hof'; cases hof'; subst hsfEq
          have hmem := List.mem_of_find?_eq_some hfn
          have hname : sfn.name = key.name := by simpa using List.find?_some hfn
          have hall := List.all_eq_true.mp hlib sfn hmem
          rw [hname, hpf, hns] at hall
          simp only [Bool.false_or] at hall
          exact exprCallsSatisfy_of_bool
            (fun _ cts hcb => by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
              exact isProgQName_instanceName_false tenv cts hcb.1)
            hall
        · cases hprep

omit [DecidableEq F] in
private theorem stripBogusProgDollarAndSkip_eq_stripProgAndSkip_nonProg
    (skip : List String) (w : World F) {m : String} (hnp : isProgQName m = false)
    (a : List (SourceValue F)) :
    (stripBogusProgDollarAndSkip skip w).prepare m a =
      (stripProgAndSkipWorld skip w).prepare m a := by
  have h1 := stripBogusProgDollarAndSkip_prepare_nonProg skip w [] hnp a
  simpa [unfusedWorldExcept, overlayWorld] using h1

omit [DecidableEq F] in
private theorem exprCallsSatisfy_of_qualifyBool {P : String → Prop} {qnames : List String}
    (hq : ∀ nm, qnames.contains nm = true → P nm)
    (hnp : ∀ nm, isProgQName nm = false → P nm)
    {body : Expr}
    (hb : exprCallsBool (fun nm => !isProgQName nm || qnames.contains nm) (qualifyExpr body) = true) :
    exprCallsSatisfy P [] (qualifyExprF F body) := by
  have hbF : exprCallsBool (fun nm => !isProgQName nm || qnames.contains nm) (qualifyExprF F body) = true := by
    rw [qualifyExprF, exprCallsBool_map]; exact hb
  refine exprCallsSatisfy_of_bool (fun cname _ hcb => ?_) hbF
  unfold instanceName Instance.symbol
  split
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcb
    rcases hcb with h1 | h2
    · exact hnp cname h1
    · exact hq cname h2
  · exact hnp _ (by simp [isProgQName, String.toList_ofList])

omit [Field F] in
private theorem checkOnlyPruned_nodup {s : Generic.Source F} {roots : List String} {fns : List Fn}
    {profileRows : Std.HashMap String Nat}
    (h : checkOnlyPruned s roots fns profileRows = true) :
    ((optimizeFns fns profileRows).map (·.name)).Nodup := by
  unfold checkOnlyPruned at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem unpack_checkInlineFuseDriverExceptDynamic {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpOrig : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (h : checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig profileRows = true) :
    let enums := lpOrig.program.enums
    let fns := lpOrig.program.functions
    let extraSigs := fnSigsOfSource sPruned
    let extraTrivial := extraSigs.filter fun e => !skip.contains e.1 && isValOkTrivial enums e.2.2
    let fnsCore := coreFns fns profileRows
    let fnsCoreAug := coreFnsAug fns profileRows
    let coreNames := fnsCore.map (·.name)
    let vcNames := (verbatimClosedFns fns profileRows).map (·.name)
    skip.all (fun nm => !isProgQName nm) = true ∧
    checkInlineFuseSideCondExceptDynamic skip extraSigs enums fns = true ∧
    checkTypedTier sPruned lpOrig.tier = true ∧
    checkPrunedFunctions sPruned roots fns profileRows = true ∧
    checkOnlyPruned sPruned roots fns profileRows = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkNoCallsTo skip sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCallsExcept skip sPruned = true ∧
    checkEmittedHelpersSelfContained sPruned fns = true ∧
    checkInlineFuseSideCondExt extraTrivial enums fnsCoreAug = true ∧
    checkHelpersSelfContained fnsCoreAug = true ∧
    checkCoreClosed fns fnsCore profileRows = true ∧
    checkCoreOptAgrees fns fnsCore fnsCoreAug profileRows = true ∧
    checkVerbatimClosedOk fns profileRows = true ∧
    fns.all (fun f =>
      coreNames.contains f.name ||
      (isVerbatimUnderOptimize fns f profileRows &&
        (tcCheck (fnSigsOfWith extraTrivial fns) enums f.params f.body f.result ||
         (vcNames.contains f.name && isValOkTrivial enums f.result)))) = true := by
  unfold checkInlineFuseDriverExceptDynamic at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2,
    h.1.1.1.1.2,
    h.1.1.1.2,
    h.1.1.2,
    h.1.2,
    h.2⟩

private theorem isVerbatimUnderOptimize_find {fns : List Fn} {f : Fn}
    {profileRows : Std.HashMap String Nat}
    (h : isVerbatimUnderOptimize fns f profileRows = true) :
    (optimizeFns fns profileRows).find? (fun g => g.name == f.name) = some f := by
  unfold isVerbatimUnderOptimize isVerbatimUnderOptimizePre at h
  simp only [Bool.and_eq_true] at h
  cases hfd : (optimizeFns fns profileRows).find? (fun g => g.name == f.name) with
  | none => rw [hfd] at h; cases h.2
  | some g =>
    rw [hfd] at h
    rw [fnEqB_eq h.2]

/-- Core-subset backward lift: lifts any `EvalFnN` on `f ∈ coreFns fns profileRows` from
`wOptFull` through `optimizeFns_backward_N` on `coreFnsAug fns profileRows` back into `wOrigFull`
at depth `inlineFuseDepthBound u32D d`. -/
private theorem coreFns_evalFnN_backward {skip : List String} {sPruned : Generic.Source F}
    {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs} {fns : List Fn} {u32D d : Nat}
    {profileRows : Std.HashMap String Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hlib : checkLibNoProgCallsExcept skip sPruned = true)
    (hCoreSide : checkInlineFuseSideCondExt extra enums (coreFnsAug fns profileRows) = true)
    (hCoreHelp : checkHelpersSelfContained (coreFnsAug fns profileRows) = true)
    (hCoreClosed : checkCoreClosed fns (coreFns fns profileRows) profileRows = true)
    (hCoreAgrees : checkCoreOptAgrees fns (coreFns fns profileRows) (coreFnsAug fns profileRows) profileRows = true)
    (specCore : U32WorldSpecBounded (unfusedWorldExcept skip sPruned.world (coreFnsAug fns profileRows)) u32D)
    {f : Fn} (hfCore : f ∈ coreFns fns profileRows)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args)
    (ev : EvalFnN (overlayWorld (stripBogusProgDollarAndSkip skip sPruned.world) (optimizeFns fns profileRows))
      d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world fns)
      (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' ∧
      ValOk enums h' h'.length f.result r := by
  let wClean := stripBogusProgDollarAndSkip skip sPruned.world
  let wBase := stripProgAndSkipWorld skip sPruned.world
  let wOptFull := overlayWorld wClean (optimizeFns fns profileRows)
  let wOptCore := overlayWorld wBase (optimizeFns (coreFnsAug fns profileRows) profileRows)
  let wOrigCore := unfusedWorldExcept skip sPruned.world (coreFnsAug fns profileRows)
  let wOrigFull := unfusedWorldExcept skip sPruned.world fns
  have hokCore := checkInlineFuseSideCondExt_sound hCoreSide
  unfold checkCoreOptAgrees at hCoreAgrees
  dsimp only at hCoreAgrees
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCoreAgrees
  obtain ⟨hndOptCore, hAgreesAll⟩ := hCoreAgrees
  unfold checkCoreClosed at hCoreClosed
  dsimp only at hCoreClosed
  let Pcore : String → Prop :=
    fun m => isProgQName m = false ∨ ∃ g ∈ coreFns fns profileRows, m = qualified g.name
  have hmemCore : ∀ nm, ((coreFns fns profileRows).map fun g => qualified g.name).contains nm = true →
      ∃ g ∈ coreFns fns profileRows, nm = qualified g.name := by
    intro nm hm
    have hm' : nm ∈ (coreFns fns profileRows).map fun g => qualified g.name := by simpa using hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm'
    exact ⟨g, hg, rfl⟩
  -- Step 1: Transfer `wOptFull → wOptCore` on call-closed `Pcore` at exact depth `d`
  have evOptCore : EvalFnN wOptCore d (qualified f.name) args h r h' := by
    refine evalFnN_transfer_closed (P := Pcore)
      (((sameAuxWorld_overlayWorld wClean _).trans
        (sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world)).trans
        ((sameAuxWorld_overlayWorld wBase _).trans
          (sameAuxWorld_stripProgAndSkipWorld skip sPruned.world)).symm)
      (fun m a res hP hp => ?_) (fun m a ts locs body hP hp => ?_)
      (Or.inr ⟨f, hfCore, rfl⟩) ev
    · rcases hP with hnp | ⟨g, hg, rfl⟩
      · rw [overlayWorld_prepare_nonProg wClean _ hnp a,
            stripBogusProgDollarAndSkip_eq_stripProgAndSkip_nonProg skip sPruned.world hnp a] at hp
        rw [overlayWorld_prepare_nonProg wBase _ hnp a]
        exact hp
      · have hag := List.all_eq_true.mp hAgreesAll g hg
        cases h1 : (optimizeFns fns profileRows).find? (fun h => h.name == g.name) with
        | none => rw [h1] at hag; cases hag
        | some gf =>
          rw [h1] at hag
          cases h2 : (optimizeFns (coreFnsAug fns profileRows) profileRows).find? (fun h => h.name == g.name) with
          | none => rw [h2] at hag; cases hag
          | some gc =>
            rw [h2] at hag
            have hgf : gf = gc := fnEqB_eq hag
            subst hgf
            simp only [overlayWorld, find?_qualified_eq_find?_name, h1, h2] at hp ⊢
            exact hp
    · rcases hP with hnp | ⟨g, hg, rfl⟩
      · rw [overlayWorld_prepare_nonProg wClean _ hnp a,
            stripBogusProgDollarAndSkip_eq_stripProgAndSkip_nonProg skip sPruned.world hnp a] at hp
        exact exprCallsSatisfy_mono (fun _ hx => Or.inl hx)
          (stripProgAndSkipWorld_calls_nonProg hlib hp)
      · have hcl := List.all_eq_true.mp hCoreClosed g hg
        simp only [Bool.and_eq_true] at hcl
        cases h1 : (optimizeFns fns profileRows).find? (fun h => h.name == g.name) with
        | none => rw [h1] at hcl; cases hcl.2
        | some gf =>
          rw [h1] at hcl
          simp only [overlayWorld, find?_qualified_eq_find?_name, h1] at hp
          split at hp
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, _, rfl⟩ := hp
            exact exprCallsSatisfy_of_qualifyBool (fun nm hm => Or.inr (hmemCore nm hm))
              (fun _ hx => Or.inl hx) hcl.2
          · cases hp
  -- Step 2: Apply `InlineFuseDriverBridge.optimizeFns_backward_N` on `coreFnsAug fns profileRows`
  have hfCoreAug : f ∈ coreFnsAug fns profileRows := List.mem_append_left _ hfCore
  have hsigCore : fnSigsOfExt enums extra (coreFnsAug fns profileRows) (qualified f.name) =
      some (f.params.map Prod.snd, f.result) := by
    unfold fnSigsOfExt
    rw [find?_qualified_eq_find?_name, find?_name_eq_of_nodup hokCore.nodup hfCoreAug]
  obtain ⟨evOrigCore, hokRes⟩ := optimizeFns_backward_N
    (wOpt := wOptCore) (wOrig := wOrigCore)
    hokCore
    (((sameAuxWorld_overlayWorld wBase _).trans
      (sameAuxWorld_stripProgAndSkipWorld skip sPruned.world)).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world _).symm)
    (overlayWorld_hasFns wBase hndOptCore)
    (overlayWorld_hasFns wBase hokCore.nodup)
    (overlayWorld_providesFns wBase hokCore.nodup)
    (fun m a hm => by
      dsimp only [wOptCore, wOrigCore]
      rw [overlayWorld_prepare_nonProg wBase _ hm a,
          unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hm a])
    (libSelfContainedN_unfusedWorldExcept hlib (coreFnsAug fns profileRows))
    (helpersSelfContainedN_unfusedWorldExcept hlib hokCore.nodup hCoreHelp)
    specCore hsigCore hargs evOptCore
  -- Step 3: Transfer `wOrigCore → wOrigFull` on call-closed `Pcore` at exact depth `D`
  have evOrigFull : EvalFnN wOrigFull (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
    refine evalFnN_transfer_closed (P := Pcore)
      ((sameAuxWorld_unfusedWorldExcept skip sPruned.world _).trans
        (sameAuxWorld_unfusedWorldExcept skip sPruned.world _).symm)
      (fun m a res hP hp => ?_) (fun m a ts locs body hP hp => ?_)
      (Or.inr ⟨f, hfCore, rfl⟩) evOrigCore
    · rcases hP with hnp | ⟨g, hg, rfl⟩
      · rw [unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hnp a] at hp ⊢
        exact hp
      · have hgFull : g ∈ fns := (List.mem_filter.mp hg).1
        have hgAug : g ∈ coreFnsAug fns profileRows := List.mem_append_left _ hg
        simp only [unfusedWorldExcept, overlayWorld,
          find?_qualified_eq_find?_name,
          find?_name_eq_of_nodup hokCore.nodup hgAug,
          find?_name_eq_of_nodup hnd hgFull] at hp ⊢
        exact hp
    · rcases hP with hnp | ⟨g, hg, rfl⟩
      · rw [unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hnp a] at hp
        exact exprCallsSatisfy_mono (fun _ hx => Or.inl hx)
          (stripProgAndSkipWorld_calls_nonProg hlib hp)
      · have hcl := List.all_eq_true.mp hCoreClosed g hg
        simp only [Bool.and_eq_true] at hcl
        have hgAug : g ∈ coreFnsAug fns profileRows := List.mem_append_left _ hg
        simp only [unfusedWorldExcept, overlayWorld,
          find?_qualified_eq_find?_name, find?_name_eq_of_nodup hokCore.nodup hgAug] at hp
        split at hp
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, _, rfl⟩ := hp
          exact exprCallsSatisfy_of_qualifyBool (fun nm hm => Or.inr (hmemCore nm hm))
            (fun _ hx => Or.inl hx) hcl.1
        · cases hp
  exact ⟨evOrigFull, hokRes⟩

/-- Verbatim-closed subset transfer: lifts any `EvalFnN` on `f ∈ verbatimClosedFns fns profileRows`
(such as `u64ShrFn` / `u64ShlFn`) directly from `wOptFull` to `wOrigFull` at exact depth `d`. -/
private theorem verbatimClosed_evalFnN_backward {skip : List String} {sPruned : Generic.Source F}
    {fns : List Fn} {d : Nat} {profileRows : Std.HashMap String Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hlib : checkLibNoProgCallsExcept skip sPruned = true)
    (hvc : checkVerbatimClosedOk fns profileRows = true)
    {f : Fn} (hfVC : f ∈ verbatimClosedFns fns profileRows)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN (overlayWorld (stripBogusProgDollarAndSkip skip sPruned.world) (optimizeFns fns profileRows))
      d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world fns) d (qualified f.name) args h r h' := by
  let wClean := stripBogusProgDollarAndSkip skip sPruned.world
  let wBase := stripProgAndSkipWorld skip sPruned.world
  let wOptFull := overlayWorld wClean (optimizeFns fns profileRows)
  let wOrigFull := unfusedWorldExcept skip sPruned.world fns
  unfold checkVerbatimClosedOk at hvc
  dsimp only at hvc
  have hvcSub : ∀ g ∈ verbatimClosedFns fns profileRows, g ∈ fns := by
    have hshr : ∀ fuel cur, ∀ g ∈ shrinkVerbatimClosed fuel cur, g ∈ cur := by
      intro fuel
      induction fuel with
      | zero => intro _ _ hg; exact hg
      | succ n ih =>
        intro cur g hg
        unfold shrinkVerbatimClosed at hg
        dsimp only at hg
        split at hg
        · exact hg
        · exact (List.mem_filter.mp (ih _ g hg)).1
    intro g hg
    exact (List.mem_filter.mp (hshr _ _ g hg)).1
  let Pvc : String → Prop :=
    fun m => isProgQName m = false ∨ ∃ g ∈ verbatimClosedFns fns profileRows, m = qualified g.name
  have hmemVC : ∀ nm, ((verbatimClosedFns fns profileRows).map fun g => qualified g.name).contains nm = true →
      ∃ g ∈ verbatimClosedFns fns profileRows, nm = qualified g.name := by
    intro nm hm
    have hm' : nm ∈ (verbatimClosedFns fns profileRows).map fun g => qualified g.name := by simpa using hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm'
    exact ⟨g, hg, rfl⟩
  refine evalFnN_transfer_closed (P := Pvc)
    (((sameAuxWorld_overlayWorld wClean _).trans
      (sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world)).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world fns).symm)
    (fun m a res hP hp => ?_) (fun m a ts locs body hP hp => ?_)
    (Or.inr ⟨f, hfVC, rfl⟩) ev
  · rcases hP with hnp | ⟨g, hg, rfl⟩
    · rw [overlayWorld_prepare_nonProg wClean _ hnp a,
          stripBogusProgDollarAndSkip_eq_stripProgAndSkip_nonProg skip sPruned.world hnp a] at hp
      rw [unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hnp a]
      exact hp
    · have h1 := List.all_eq_true.mp hvc g hg
      simp only [Bool.and_eq_true] at h1
      have hfindOpt : (optimizeFns fns profileRows).find? (fun k => k.name == g.name) = some g :=
        isVerbatimUnderOptimize_find (profileRows := profileRows) h1.1
      have hgFull : g ∈ fns := hvcSub g hg
      simp only [unfusedWorldExcept, overlayWorld,
        find?_qualified_eq_find?_name, hfindOpt, find?_name_eq_of_nodup hnd hgFull] at hp ⊢
      exact hp
  · rcases hP with hnp | ⟨g, hg, rfl⟩
    · rw [overlayWorld_prepare_nonProg wClean _ hnp a,
          stripBogusProgDollarAndSkip_eq_stripProgAndSkip_nonProg skip sPruned.world hnp a] at hp
      exact exprCallsSatisfy_mono (fun _ hx => Or.inl hx)
        (stripProgAndSkipWorld_calls_nonProg hlib hp)
    · have h1 := List.all_eq_true.mp hvc g hg
      simp only [Bool.and_eq_true] at h1
      have hfindOpt : (optimizeFns fns profileRows).find? (fun k => k.name == g.name) = some g :=
        isVerbatimUnderOptimize_find (profileRows := profileRows) h1.1
      simp only [overlayWorld, find?_qualified_eq_find?_name, hfindOpt] at hp
      split at hp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, _, rfl⟩ := hp
        exact exprCallsSatisfy_of_qualifyBool (fun nm hm => Or.inr (hmemVC nm hm))
          (fun _ hx => Or.inl hx) h1.2
      · cases hp

/-- **Depth-Bounded Dynamic `InlineFuse` Backward Simulation (`S5-04`):**
lifts any `EvalFnN sPruned.world d` on a function in `lpOrig.program.functions` (or any
non-skipped non-`"Prog::"` function in `fnSigsOfWith extraTrivial fns`) into
`unfusedWorldExcept skip sPruned.world lpOrig.program.functions` at exact depth
`inlineFuseDepthBound u32D d = 8 * d + 15 * u32D + 22`, supporting `ParamsEntry` /
`IxVMIO::*` / `Blake3::*` / `*Prim::*` / `u64ShrFn` / `u64ShlFn` and partial `UInt32` helpers. -/
theorem inlineFuse_driver_except_dynamic_backward_N {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpOrig : LoweredProgram} {u32D d : Nat}
    {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig profileRows = true)
    (specCore : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world (coreFnsAug lpOrig.program.functions profileRows)) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hqns : skip.contains qnm = false)
    (hsig : fnSigsOfWith
      ((fnSigsOfSource sPruned).filter fun e =>
        !skip.contains e.1 && isValOkTrivial lpOrig.program.enums e.2.2)
      lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  let enums := lpOrig.program.enums
  let fns := lpOrig.program.functions
  let extraTrivial := (fnSigsOfSource sPruned).filter fun e =>
    !skip.contains e.1 && isValOkTrivial enums e.2.2
  obtain ⟨hskipNP, hdynSide, _, hpruned, honly, hndCalls, hnoSkip, hng, hmaps, hlib,
    _, hCoreSide, hCoreHelp, hCoreClosed, hCoreAgrees, hvc, hPassAll⟩ :=
    unpack_checkInlineFuseDriverExceptDynamic hdrv
  have hnd : (fns.map (·.name)).Nodup := (checkInlineFuseSideCondExceptDynamic_sound hdynSide).nodup
  have hndOpt : ((optimizeFns fns profileRows).map (·.name)).Nodup := checkOnlyPruned_nodup honly
  -- Step 1: Strip `$`-prefixed bogus calls & skipped wrappers, then lift out of `pruneUnreachable`
  have evClean : EvalFnN (stripBogusProgDollarAndSkip skip sPruned.world) d qnm args h r h' :=
    evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps hqnd hqns ev
  have evOptFull : EvalFnN (overlayWorld (stripBogusProgDollarAndSkip skip sPruned.world)
      (optimizeFns fns profileRows)) d qnm args h r h' :=
    pruneUnreachable_overlay_backward_N hndOpt
      (stripBogusProgDollarAndSkip_worldHasFns sPruned.world hskipNP
        (worldHasFns_of_checkPrunedFunctions hpruned))
      (onlyPruned_of_checkOnlyPruned_skip hskipNP honly) evClean
  -- Step 2: Strong induction on call depth `d` over `wOptFull → wOrigFull`
  let wClean := stripBogusProgDollarAndSkip skip sPruned.world
  let wBase := stripProgAndSkipWorld skip sPruned.world
  let wOptFull := overlayWorld wClean (optimizeFns fns profileRows)
  let wOrigFull := unfusedWorldExcept skip sPruned.world fns
  let wOrigCore := unfusedWorldExcept skip sPruned.world (coreFnsAug fns profileRows)
  have hauxOptOrig : SameAuxWorld wOptFull wOrigFull :=
    ((sameAuxWorld_overlayWorld wClean (optimizeFns fns profileRows)).trans
      (sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world)).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world fns).symm
  have hnpOptOrig : ∀ m a, isProgQName m = false → wOptFull.prepare m a = wOrigFull.prepare m a := by
    intro m a hnp
    dsimp only [wOptFull, wOrigFull]
    rw [overlayWorld_prepare_nonProg wClean _ hnp a,
        stripBogusProgDollarAndSkip_eq_stripProgAndSkip_nonProg skip sPruned.world hnp a,
        unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hnp a]
  have hLibOrig := libSelfContainedN_unfusedWorldExcept hlib fns
  have hLibCore := libSelfContainedN_unfusedWorldExcept hlib (coreFnsAug fns profileRows)
  clear ev evClean hqnd hqns
  revert qnm ptys rty hsig args h h' r hargs evOptFull
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro qnm ptys rty hsig args h h' r hargs evOptFull
    by_cases hex : ∃ f ∈ fns, qualified f.name = qnm
    · obtain ⟨f, hf, rfl⟩ := hex
      have hsigEq : fnSigsOfWith extraTrivial fns (qualified f.name) =
          some (f.params.map Prod.snd, f.result) := by
        rw [fnSigsOfWith_prog _ _ (isProgQName_qualified f.name)]
        unfold fnSigsOf
        rw [find?_qualified_eq_find?_name, find?_name_eq_of_nodup hnd hf]
      rw [hsigEq, Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      have hfCase := List.all_eq_true.mp hPassAll f hf
      simp only [Bool.or_eq_true] at hfCase
      rcases hfCase with hInCore | hPass
      · -- Case 1: `f ∈ coreFns fns profileRows` (inlined / peephole-fused core)
        have hmemName : f.name ∈ (coreFns fns profileRows).map (·.name) := by simpa using hInCore
        obtain ⟨g, hgCore, hgnm⟩ := List.mem_map.mp hmemName
        have hgInFns : g ∈ fns := (List.mem_filter.mp hgCore).1
        have hfg : g = f := eq_of_name_eq_nodup hnd hgInFns hf hgnm
        subst hfg
        exact coreFns_evalFnN_backward hnd hlib hCoreSide hCoreHelp hCoreClosed hCoreAgrees
          specCore hgCore hargs evOptFull
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hPass
        obtain ⟨hVerb, hTypedOrOpaque⟩ := hPass
        rcases hTypedOrOpaque with hTC | ⟨hInVC, hTrivRes⟩
        · -- Case 3: `f` is verbatim pass-through & typed under `fnSigsOfWith extraTrivial fns`
          have hty : HasTy (fnSigsOfWith extraTrivial fns) enums f.params f.body f.result :=
            tcCheck_sound _ _ _ hTC
          have hfindOpt : (optimizeFns fns profileRows).find? (fun g => g.name == f.name) = some f :=
            isVerbatimUnderOptimize_find (profileRows := profileRows) hVerb
          have hcall : ∀ d' < d, ∀ qnm' ptys' rty' args' h1 r1 h2,
              fnSigsOfWith extraTrivial fns qnm' = some (ptys', rty') →
              List.Forall₂ (ValOk enums h1 h1.length) ptys' args' →
              EvalFnN wOptFull d' qnm' args' h1 r1 h2 →
              ∃ d2 < inlineFuseDepthBound u32D d,
                EvalFnN wOrigFull d2 qnm' args' h1 r1 h2 ∧ ValOk enums h2 h2.length rty' r1 := by
            intro d' hlt qnm' ptys' rty' args' h1 r1 h2 hs' ha' ev'
            obtain ⟨ev2, hok2⟩ := ih d' hlt hs' ha' ev'
            exact ⟨inlineFuseDepthBound u32D d',
              by unfold inlineFuseDepthBound; omega, ev2, hok2⟩
          cases evOptFull with
          | intro prep bodyEv =>
            simp only [overlayWorld, find?_qualified_eq_find?_name, hfindOpt] at prep
            split at prep
            · next hlen =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at prep
              obtain ⟨rfl, rfl, rfl⟩ := prep
              have ⟨bodyOrig, hokRes⟩ :=
                evalExprN_transfer_typed_N_gen hauxOptOrig hcall hty (envOk_zip hargs) bodyEv
              have prepOrig : wOrigFull.prepare (qualified f.name) args =
                  .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
                simp only [wOrigFull, unfusedWorldExcept, overlayWorld,
                  find?_qualified_eq_find?_name, find?_name_eq_of_nodup hnd hf, hlen, ↓reduceIte]
              exact ⟨.intro prepOrig bodyOrig, hokRes⟩
            · cases prep
          | returned prep bodyExit =>
            simp only [overlayWorld, find?_qualified_eq_find?_name, hfindOpt] at prep
            split at prep
            · simp only [Except.ok.injEq, Prod.mk.injEq] at prep
              obtain ⟨rfl, rfl, rfl⟩ := prep
              exact False.elim (no_evalExit_of_plain
                (by rw [isPlainExpr_qualifyExprF]; exact hty.isPlain) bodyExit.toEvalExit)
            · cases prep
        · -- Case 2: `f ∈ verbatimClosedFns fns profileRows` with `ValOk`-trivial result (e.g., `u64ShrFn`/`u64ShlFn`)
          have hmemName : f.name ∈ (verbatimClosedFns fns profileRows).map (·.name) := by simpa using hInVC
          obtain ⟨g, hgVC, hgnm⟩ := List.mem_map.mp hmemName
          have hshr : ∀ fuel cur, ∀ k ∈ shrinkVerbatimClosed fuel cur, k ∈ cur := by
            intro fuel
            induction fuel with
            | zero => intro _ _ hk; exact hk
            | succ n ih' =>
              intro cur k hk
              unfold shrinkVerbatimClosed at hk; dsimp only at hk
              split at hk
              · exact hk
              · exact (List.mem_filter.mp (ih' _ k hk)).1
          have hgInFns : g ∈ fns := (List.mem_filter.mp (hshr _ _ g hgVC)).1
          have hfg : g = f := eq_of_name_eq_nodup hnd hgInFns hf hgnm
          subst hfg
          have evOrig := verbatimClosed_evalFnN_backward hnd hlib hvc hgVC evOptFull
          exact ⟨evOrig.mono (by unfold inlineFuseDepthBound; omega),
            valOk_of_isValOkTrivial r hTrivRes⟩
    · -- Case 4: non-`"Prog::"` library/IO call (`libFnSig` OR `extraTrivial`)
      have hfindNone : fns.find? (fun f => qualified f.name == qnm) = none := by
        rw [List.find?_eq_none]
        intro f hf
        simp [beq_false_of_ne (fun heq => hex ⟨f, hf, heq⟩)]
      unfold fnSigsOfWith resolveSig fnSigsOf at hsig
      rw [hfindNone] at hsig
      cases hlibSig : libFnSig qnm with
      | some sig0 =>
        rw [hlibSig] at hsig
        simp only [Option.some.injEq] at hsig
        subst hsig
        have hnp := libFnSig_nonProg hlibSig
        have evOrig : EvalFnN wOrigFull d qnm args h r h' :=
          hLibOrig wOptFull wOrigFull d qnm args h h' r hauxOptOrig (.refl wOrigFull)
            hnpOptOrig (fun _ _ _ => rfl) hnp evOptFull
        have evCore : EvalFnN wOrigCore d qnm args h r h' :=
          hLibCore wOptFull wOrigCore d qnm args h h' r
            (hauxOptOrig.trans ((sameAuxWorld_unfusedWorldExcept skip sPruned.world fns).trans
              (sameAuxWorld_unfusedWorldExcept skip sPruned.world (coreFnsAug fns profileRows)).symm))
            (.refl wOrigCore)
            (fun m a hm => (hnpOptOrig m a hm).trans (by
              dsimp only [wOrigFull, wOrigCore]
              rw [unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hm a,
                  unfusedWorldExcept, overlayWorld_prepare_nonProg wBase _ hm a]))
            (fun _ _ _ => rfl) hnp evOptFull
        exact ⟨evOrig.mono (by unfold inlineFuseDepthBound; omega),
          libFnSig_valOk specCore.toU32WorldSpec hlibSig hargs evCore.toEvalFn⟩
      | none =>
        rw [hlibSig] at hsig
        by_cases hp : isProgQName qnm = true
        · simp [hp] at hsig
        · have hnp : isProgQName qnm = false := Bool.eq_false_iff.mpr hp
          simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hsig
          have hmemExtra : (qnm, ptys, rty) ∈ extraTrivial := mem_of_lookup_eq_some hsig
          have htriv : isValOkTrivial enums rty = true := by
            have hf := (List.mem_filter.mp hmemExtra).2
            simp only [Bool.and_eq_true] at hf
            exact hf.2
          have evOrig : EvalFnN wOrigFull d qnm args h r h' :=
            hLibOrig wOptFull wOrigFull d qnm args h h' r hauxOptOrig (.refl wOrigFull)
              hnpOptOrig (fun _ _ _ => rfl) hnp evOptFull
          exact ⟨evOrig.mono (by unfold inlineFuseDepthBound; omega),
            valOk_of_isValOkTrivial r htriv⟩

/-- **Unbounded Dynamic `InlineFuse` Backward Simulation (`S5-04`):**
unbounded `EvalFn` corollary of `inlineFuse_driver_except_dynamic_backward_N`. -/
theorem inlineFuse_driver_except_dynamic_backward {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpOrig : LoweredProgram} {u32D : Nat}
    {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig profileRows = true)
    (specCore : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world (coreFnsAug lpOrig.program.functions profileRows)) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hqns : skip.contains qnm = false)
    (hsig : fnSigsOfWith
      ((fnSigsOfSource sPruned).filter fun e =>
        !skip.contains e.1 && isValOkTrivial lpOrig.program.enums e.2.2)
      lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFn sPruned.world qnm args h r h') :
    EvalFn (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨evOrigN, hok⟩ :=
    inlineFuse_driver_except_dynamic_backward_N hdrv specCore hqnd hqns hsig hargs evN
  exact ⟨evOrigN.toEvalFn, hok⟩

/-- **Entrypoint Specialization (`inlineFuse_driver_except_dynamic_entry_backward_N`):**
for any `ValOk`-trivial entrypoint `f ∈ lpOrig.program.functions` (e.g. `params_entry` or any
`Field`-only entrypoint), discharges `hargs` automatically and lifts `EvalFnN sPruned.world d`
straight to `EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
(inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_driver_except_dynamic_entry_backward_N {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpOrig : LoweredProgram} {u32D d : Nat}
    {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig profileRows = true)
    (specCore : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world (coreFnsAug lpOrig.program.functions profileRows)) u32D)
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (htriv : ∀ p ∈ f.params, isValOkTrivial lpOrig.program.enums p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN sPruned.world d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  obtain ⟨hskipNP, hdynSide, _⟩ := unpack_checkInlineFuseDriverExceptDynamic hdrv
  have hnd := (checkInlineFuseSideCondExceptDynamic_sound hdynSide).nodup
  have hns : skip.contains (qualified f.name) = false := by
    cases hc : skip.contains (qualified f.name) with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have h1 := List.all_eq_true.mp hskipNP (qualified f.name) hm
      rw [isProgQName_qualified] at h1; cases h1
  have hsig : fnSigsOfWith
      ((fnSigsOfSource sPruned).filter fun e =>
        !skip.contains e.1 && isValOkTrivial lpOrig.program.enums e.2.2)
      lpOrig.program.functions (qualified f.name) = some (f.params.map Prod.snd, f.result) := by
    rw [fnSigsOfWith_prog _ _ (isProgQName_qualified f.name)]
    unfold fnSigsOf
    rw [find?_qualified_eq_find?_name, find?_name_eq_of_nodup hnd hf]
  have hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) (f.params.map Prod.snd) args := by
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact valOk_of_isValOkTrivial args[i] (htriv f.params[i] (List.getElem_mem _))
  exact (inlineFuse_driver_except_dynamic_backward_N hdrv specCore
    (head?_ne_dollar_of_qualified f.name) hns hsig hargs ev).1

/-- Unbounded entrypoint specialization (`inlineFuse_driver_except_dynamic_entry_backward`). -/
theorem inlineFuse_driver_except_dynamic_entry_backward {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpOrig : LoweredProgram} {u32D : Nat}
    {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig profileRows = true)
    (specCore : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world (coreFnsAug lpOrig.program.functions profileRows)) u32D)
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (htriv : ∀ p ∈ f.params, isValOkTrivial lpOrig.program.enums p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFn sPruned.world (qualified f.name) args h r h') :
    EvalFn (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (qualified f.name) args h r h' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (inlineFuse_driver_except_dynamic_entry_backward_N hdrv specCore hf htriv hlen evN).toEvalFn

/-- Non-exempt (`skip := []`) depth-bounded dynamic backward bridge. -/
theorem inlineFuse_driver_dynamic_backward_N {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverDynamic sPruned roots lpOrig profileRows = true)
    (specCore : U32WorldSpecBounded
      (unfusedWorldExcept [] sPruned.world (coreFnsAug lpOrig.program.functions profileRows)) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOfWith
      ((fnSigsOfSource sPruned).filter fun e => isValOkTrivial lpOrig.program.enums e.2.2)
      lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorldExcept [] sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r :=
  inlineFuse_driver_except_dynamic_backward_N hdrv specCore hqnd rfl (by simpa using hsig) hargs ev

/-- Non-exempt (`skip := []`) unbounded dynamic backward bridge. -/
theorem inlineFuse_driver_dynamic_backward {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverDynamic sPruned roots lpOrig profileRows = true)
    (specCore : U32WorldSpecBounded
      (unfusedWorldExcept [] sPruned.world (coreFnsAug lpOrig.program.functions profileRows)) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOfWith
      ((fnSigsOfSource sPruned).filter fun e => isValOkTrivial lpOrig.program.enums e.2.2)
      lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFn sPruned.world qnm args h r h') :
    EvalFn (unfusedWorldExcept [] sPruned.world lpOrig.program.functions) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r :=
  inlineFuse_driver_except_dynamic_backward hdrv specCore hqnd rfl (by simpa using hsig) hargs ev

end DynamicBackward


end IxCC.AiurBackend.InlineFuseNonVac
