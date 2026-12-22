import IxCCAiur.InlineFuseCheck
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.ParamsEntrySound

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

/-! ## Section 4: Concrete Goldilocks Non-Vacuity Witness (`S5-04`) -/

section NonVacuityWitness

/-- Concrete `IxVMIO::read_tag(channel: Field, key: [Field; 32]) -> Field` reader using
`"ixvm.io.tag"`, `"bytes_le"`, and `UInt8::from_fields` (reusing `u32SpecWitnessTables`'s
`UInt8::range_pair` map). -/
def witnessIxVMReadTagFn (F : Type) [Field F] : Aiur.Generic.Function F :=
  { name := "IxVMIO::read_tag"
    params := [("channel", .field), ("key", .array .field 32)]
    result := .field
    isInline := false
    body :=
      .letValue (.bind "tag")
        (.hint .field (.tuple [.var "channel", .var "key"]) "ixvm.io.tag") <|
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "tag") "bytes_le") <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"]) <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"]) <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"]) <|
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .var "b7"]) <|
      .letValue .wildcard
        (.builtin (.assertEq (Lower.assertion "ixvm.io.tag top byte")) [.var "b7", .literal 0]) <|
      .var "tag" }

/-- Concrete outer wrapper `"IxVM::verify_claim"` exempted by `skip := ["IxVM::verify_claim"]`. -/
def witnessVerifyClaimFn (F : Type) [NatCast F] : Aiur.Generic.Function F :=
  { name := "IxVM::verify_claim"
    params := [("ch", .field), ("key", .array .field 32), ("a", .field), ("b", .field)]
    result := .field
    isInline := false
    body := .call "Prog::params_entry" (some []) [.var "ch", .var "key", .var "a", .var "b"] }

/-- `ParamsEntry`-style lowered function calling BOTH `IxVMIO::read_tag` and fused `f0`. -/
def witnessParamsEntryFn : Fn :=
  { name := "params_entry"
    params := [("ch", .field), ("key", .array .field 32), ("a", .field), ("b", .field)]
    result := .field
    isInline := false
    body :=
      Lower.letE "t" (Lower.callE "IxVMIO::read_tag" [Lower.vE "ch", Lower.vE "key"]) <|
      Lower.callE "f0" [Lower.vE "t", Lower.vE "a", Lower.vE "b"] }

/-- Inlinable `UInt32` helper `f1(a, b, c) = UInt32::add(UInt32::add(a, b), c)` that
`InlineFuse` inlines into `f0`, peephole-fuses into `UInt32::add3`, and prunes. -/
def witnessInlineAddFn : Fn :=
  { name := "f1"
    params := [("a", u32Ty), ("b", u32Ty), ("c", u32Ty)]
    result := u32Ty
    isInline := true
    body := Lower.callE "UInt32::add"
      [Lower.callE "UInt32::add" [Lower.vE "a", Lower.vE "b"], Lower.vE "c"] }

/-- Lowered `f0(x, y, z)` converting fields via `u32_of_field`, invoking `f1`, and returning
the compacted word. -/
def witnessFusedRootFn : Fn :=
  { name := "f0"
    params := [("x", .field), ("y", .field), ("z", .field)]
    result := .field
    isInline := false
    body :=
      Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
      Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
      Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
      Lower.letE "s" (Lower.callE "f1" [Lower.vE "ux", Lower.vE "uy", Lower.vE "uz"]) <|
      Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]] }

/-- Exact `InlineFuse` + `Peephole` result for `witnessFusedRootFn` (`f1` inlined and
fused into `UInt32::add3`). -/
def witnessOptF0 : Fn :=
  { witnessFusedRootFn with
    body :=
      Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
      Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
      Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
      Lower.letE "s" (Lower.callE "UInt32::add3" [Lower.vE "ux", Lower.vE "uy", Lower.vE "uz"]) <|
      Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]] }

/-- Exact `InlineFuse` + `Peephole` result for `witnessInlineAddFn` (fused into `UInt32::add3`,
then pruned as unreachable from `["params_entry"]`). -/
def witnessOptF1 : Fn :=
  { witnessInlineAddFn with
    body := Lower.callE "UInt32::add3" [Lower.vE "a", Lower.vE "b", Lower.vE "c"] }

/-- Unfused witness function list: `params_entry` (calling `IxVMIO::read_tag`), `f0`, `f1`,
and ONLY `u32_of_field` (omitting unused `u32_shr`, `u32_shl`, `u32_mul`!). -/
def witnessOrigFns : List Fn :=
  [witnessParamsEntryFn, witnessFusedRootFn, witnessInlineAddFn, u32OfFieldFn]

/-- Concrete post-`optimizeFns` function list for `witnessOrigFns`. -/
def witnessOptFns : List Fn :=
  [witnessParamsEntryFn, witnessOptF0, witnessOptF1, u32OfFieldFn]

/-- Concrete post-`pruneUnreachable ["params_entry"]` function list (dropping dead `f1`). -/
def witnessPrunedFns : List Fn :=
  [witnessParamsEntryFn, witnessOptF0, u32OfFieldFn]

/-- Unfused witness `LoweredProgram` at tier `.u32`. -/
def witnessLpOrig : LoweredProgram :=
  { program := { functions := witnessOrigFns }
    tier := .u32
    exportReps := [.nat 56]
    demand := {}
    cert := {} }

def witnessSkip : List String := ["IxVM::verify_claim"]
def witnessRoots : List String := ["params_entry"]

private def witnessU32ArrTy : Aiur.Generic.Ty := .array .field 4

private def mkWitnessProgFn' (F : Type) [NatCast F] (f : Fn) : Aiur.Generic.Function F :=
  { name := qualified f.name
    params := f.params.map fun (n, t) => (n, if t == u32Ty then witnessU32ArrTy else t)
    result := if f.result == u32Ty then witnessU32ArrTy else f.result
    body := qualifyExprF F f.body
    isInline := f.isInline }

/-- Elaborated `Generic.Program F` combining the 32 `UInt8`/`UInt32` library functions,
`IxVMIO::read_tag`, outer wrapper `IxVM::verify_claim`, and the fused & pruned `Prog::`
functions `witnessPrunedFns` (proved below to equal `pruneUnreachable witnessRoots (optimizeFns witnessOrigFns)`). -/
def witnessPrunedProgram (F : Type) [Field F] : Aiur.Generic.Program F :=
  let u32Libs := (u32SpecWitnessProgram F).functions.take 32
  let progFns := witnessPrunedFns.map (mkWitnessProgFn' F)
  { functions := u32Libs ++ [witnessIxVMReadTagFn F, witnessVerifyClaimFn F] ++ progFns }

/-- Real concrete `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` witnessing
`checkInlineFuseDriverExceptDynamic` + `U32WorldSpecBounded` with `IxVMIO::read_tag`,
outer wrapper `IxVM::verify_claim`, `InlineFuse` + `Peephole` `UInt32::add3` fusion,
and partial `UInt32` helpers (`u32_of_field` only). -/
def witnessSourceGoldilocks : Generic.Source U32.Goldilocks.F :=
  ⟨witnessPrunedProgram U32.Goldilocks.F,
   u32SpecWitnessTables U32.Goldilocks.F,
   u32SpecWitnessTables_typecheck fieldCompatible64_goldilocks⟩

-- Confirm `f1` is genuinely inlined, `UInt32::add3` is fused in `f0`, and `f1` is pruned:
#guard (pruneUnreachable witnessRoots (optimizeFns witnessOrigFns)).map (·.name) ==
  ["params_entry", "f0", "u32_of_field"]
#guard (coreFns witnessOrigFns).map (·.name) == ["f0", "f1", "u32_of_field"]

-- Confirm `u64ShrFn` and `u64ShlFn` pass `checkInlineFuseSideCondDynamic` and are verbatim
-- fixpoints under `optimizeFns`:
private def u64ShrShlTestFns : List Fn :=
  [ checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
    mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn, u32MulFn, u64ShrFn, u64ShlFn ]

#guard !checkInlineFuseSideCond [] u64ShrShlTestFns
#guard checkInlineFuseSideCondDynamic [] [] u64ShrShlTestFns
#guard isVerbatimUnderOptimize u64ShrShlTestFns u64ShrFn
#guard isVerbatimUnderOptimize u64ShrShlTestFns u64ShlFn

/-! ### Symbolic Kernel Reduction Helpers (Zero `opaque String.hash` / `Acc.rec` Unfolding) -/

/-- HashMap-free mirror of `buildInlineMap` for functions whose inline candidates have `≤ 256` nodes. -/
private def buildInlineMapPure (fns : List Fn) : List (String × Fn) :=
  fns.filterMap fun f =>
    if f.isInline && f.typeParams.isEmpty &&
        (f.name.startsWith "f" || f.name.startsWith "j") &&
        !Lower.hasDoubleColon f.name.toList &&
        Lower.allDistinct (f.params.map Prod.fst) &&
        !callsAny [f.name] f.body then
      some (f.name, f)
    else none

private def inlineAndFoldOncePure (fns : List Fn) (counter : Nat) : List Fn × Nat :=
  let imap := buildInlineMapPure fns
  if imap.isEmpty then
    (fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body }, counter)
  else
    let (fns', counter') := fns.foldl (init := ([], counter)) fun (acc, c) f =>
      let imapHere := imap.filter fun p => p.1 != f.name
      let (inlined, c') := (inlineCallsM imapHere f.body).run c
      let folded := simpExpr 32 [] [] [] inlined
      (acc ++ [{ f with body := folded }], c')
    (fns', counter')

private def optimizeFnsPure (fns : List Fn) : List Fn :=
  let (r1, c1) := inlineAndFoldOncePure fns 0
  let (r2, c2) := inlineAndFoldOncePure r1 c1
  let (r3, _) := inlineAndFoldOncePure r2 c2
  r3.map fun f =>
    let flat := flattenLets 4096 (simpExpr 32 [] [] [] f.body)
    { f with body := foldConstU32OfField (Peephole.rewriteExpr (simpExpr 32 [] [] [] flat)) }

private def smallInlineCandB (fns : List Fn) : Bool :=
  fns.all fun f =>
    (f.isInline || (!f.name.startsWith "j" && (!f.name.startsWith "f" || f.name == "f0"))) &&
    (!(f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
      !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
      !callsAny [f.name] f.body) || decide (exprNodes f.body ≤ 256))

private def noFJName (fns : List Fn) : Bool :=
  fns.all fun f => !(f.name.startsWith "f" || f.name.startsWith "j")

private theorem decide_le_inlineNodeLimit {n m1 m2 m3 : Nat} {cc : Std.HashMap String Nat}
    {f : Fn} {pr : Std.HashMap String Nat}
    (h : n ≤ m1) : decide (n ≤ inlineNodeLimit m1 m2 m3 cc f pr) = true := by
  unfold inlineNodeLimit
  dsimp only
  split
  · split
    · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
    · split
      · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
      · exact decide_eq_true h
  · split
    · exact decide_eq_true (Nat.le_trans h (Nat.le_max_left _ _))
    · exact decide_eq_true h

private theorem buildInlineMap_eq_pure {fns : List Fn} (h : smallInlineCandB fns = true) :
    buildInlineMap fns = buildInlineMapPure fns := by
  unfold buildInlineMap buildInlineMapPure
  have hcongr : ∀ {α β : Type} (l : List α) (f g : α → Option β),
      (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filterMap_cons, hfg a List.mem_cons_self,
        ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
  apply hcongr
  intro f hf
  have h1 := List.all_eq_true.mp h f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  have hjp : ∀ cc mc wm pr, (f.isInline || jpFuseEligible cc mc wm f pr) = f.isInline := by
    intro cc mc wm pr
    rcases h1.1 with hinl | ⟨hnotj, hnotf⟩
    · simp [hinl]
    · unfold jpFuseEligible unmarkedFunCandidateName
      rcases hnotf with hnotf | hf0
      · simp [hnotj, hnotf]
      · simp [bne, hnotj, hf0]
  simp only [hjp]
  rcases h1.2 with h0 | hle
  · simp [h0]
  · rw [decide_le_inlineNodeLimit hle, Bool.and_true]

private theorem inlineAndFoldOnce_eq_pure {fns : List Fn} {c : Nat} (h : smallInlineCandB fns = true) :
    inlineAndFoldOnce fns c = inlineAndFoldOncePure fns c := by
  unfold inlineAndFoldOnce inlineAndFoldOncePure
  dsimp only
  rw [buildInlineMap_eq_pure h]
  rfl

private theorem optimizeFns_eq_pure {fns : List Fn}
    (h1 : smallInlineCandB fns = true)
    (h2 : smallInlineCandB (inlineAndFoldOncePure fns 0).1 = true)
    (h3 : smallInlineCandB
      (inlineAndFoldOncePure (inlineAndFoldOncePure fns 0).1 (inlineAndFoldOncePure fns 0).2).1 = true) :
    optimizeFns fns = optimizeFnsPure fns := by
  unfold optimizeFns optimizeFnsPure
  dsimp only
  rw [inlineAndFoldOnce_eq_pure h1, inlineAndFoldOnce_eq_pure h2, inlineAndFoldOnce_eq_pure h3]

private theorem smallInlineCandB_of_noFJName {ys : List Fn} (h : noFJName ys = true) :
    smallInlineCandB ys = true := by
  rw [smallInlineCandB, List.all_eq_true]
  intro f hf
  have hfj := List.all_eq_true.mp h f hf
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hfj
  simp [hfj.1, hfj.2]

private theorem buildInlineMapPure_eq_nil_of_noFJName {ys : List Fn} (h : noFJName ys = true) :
    buildInlineMapPure ys = [] := by
  induction ys with
  | nil => rfl
  | cons hd tl ih =>
    simp only [noFJName, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [buildInlineMapPure, List.filterMap_cons, h.1, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

private theorem smallInlineCandB_append {xs ys : List Fn}
    (hx : smallInlineCandB xs = true) (hy : smallInlineCandB ys = true) :
    smallInlineCandB (xs ++ ys) = true := by
  simp only [smallInlineCandB, List.all_append, Bool.and_eq_true]
  exact ⟨hx, hy⟩

private theorem foldl_append_shift (step : List Fn × Nat → Fn → List Fn × Nat)
    (hshift : ∀ a1 a2 c f,
      step (a1 ++ a2, c) f = (a1 ++ (step (a2, c) f).1, (step (a2, c) f).2))
    (ys : List Fn) (a1 a2 : List Fn) (c : Nat) :
    ys.foldl step (a1 ++ a2, c) = (a1 ++ (ys.foldl step (a2, c)).1, (ys.foldl step (a2, c)).2) := by
  induction ys generalizing a2 c with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons, hshift]
    exact ih (step (a2, c) f).1 (step (a2, c) f).2

private theorem inlineAndFoldOncePure_append_noFJ {xs ys : List Fn} {c : Nat}
    (hno : noFJName ys = true) :
    ∃ ys' c', inlineAndFoldOncePure (xs ++ ys) c = ((inlineAndFoldOncePure xs c).1 ++ ys', c') ∧
      ys'.map (·.name) = ys.map (·.name) ∧ noFJName ys' = true := by
  unfold inlineAndFoldOncePure
  have hbm : buildInlineMapPure (xs ++ ys) = buildInlineMapPure xs := by
    simp only [buildInlineMapPure, List.filterMap_append]
    rw [show List.filterMap _ ys = [] from buildInlineMapPure_eq_nil_of_noFJName hno, List.append_nil]
  rw [hbm]
  dsimp only
  split
  · refine ⟨ys.map fun f => { f with body := simpExpr 16 [] [] [] f.body }, c, ?_, ?_, ?_⟩
    · simp [List.map_append]
    · simp [List.map_map]
    · simp only [noFJName, List.all_map]
      exact hno
  · set imap := buildInlineMapPure xs
    let step : List Fn × Nat → Fn → List Fn × Nat := fun (acc, c) f =>
      let imapHere := imap.filter fun p => p.1 != f.name
      let (inlined, c') := (inlineCallsM imapHere f.body).run c
      let folded := simpExpr 32 [] [] [] inlined
      (acc ++ [{ f with body := folded }], c')
    have hshift : ∀ a1 a2 c0 f,
        step (a1 ++ a2, c0) f = (a1 ++ (step (a2, c0) f).1, (step (a2, c0) f).2) := by
      intro a1 a2 c0 f
      simp only [step]
      cases hrun : (inlineCallsM (imap.filter fun p => p.1 != f.name) f.body).run c0 with
      | mk inlined c' => simp [List.append_assoc]
    have hfold : (xs ++ ys).foldl step ([], c) =
        ((xs.foldl step ([], c)).1 ++ (ys.foldl step ([], (xs.foldl step ([], c)).2)).1,
         (ys.foldl step ([], (xs.foldl step ([], c)).2)).2) := by
      rw [List.foldl_append]
      have hfst : xs.foldl step ([], c) = ((xs.foldl step ([], c)).1 ++ [], (xs.foldl step ([], c)).2) := by
        simp
      conv_lhs => rw [hfst]
      exact foldl_append_shift step hshift ys (xs.foldl step ([], c)).1 [] (xs.foldl step ([], c)).2
    have hnamesY : ∀ (l : List Fn) (acc : List Fn) (c0 : Nat),
        (l.foldl step (acc, c0)).1.map (·.name) = acc.map (·.name) ++ l.map (·.name) := by
      intro l
      induction l with
      | nil => intro acc c0; simp
      | cons f rest ih =>
        intro acc c0
        simp only [List.foldl_cons, ih]
        cases hrun : (inlineCallsM (imap.filter fun p => p.1 != f.name) f.body).run c0 with
        | mk inlined c' =>
          simp only [step, hrun, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.singleton_append]
    have hnames := hnamesY ys [] (xs.foldl step ([], c)).2
    simp only [List.map_nil, List.nil_append] at hnames
    have hnoEq : noFJName (ys.foldl step ([], (xs.foldl step ([], c)).2)).1 = true := by
      have hmap : ∀ (l : List Fn), noFJName l = (l.map (·.name)).all fun nm => !(nm.startsWith "f" || nm.startsWith "j") := by
        intro l; simp [noFJName, List.all_map]; rfl
      rw [hmap, hnames, ← hmap]; exact hno
    exact ⟨(ys.foldl step ([], (xs.foldl step ([], c)).2)).1,
      (ys.foldl step ([], (xs.foldl step ([], c)).2)).2,
      hfold, hnames, hnoEq⟩

/-! ### Structural Fixpoint Checkers for `simpExpr` and `flattenLets` -/

mutual

/-- Structurally recursive sufficient condition ensuring `simpExpr fuel [] [] compacts e = e`
for all `fuel` (eliminating `WellFounded.fix` / `Acc.rec` from kernel proofs). -/
private def isSimpFixed (hasCompacts : Bool) : Expr → Bool
  | .var _ | .literal _ | .global _ _ | .control _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => isSimpFixedList hasCompacts xs
  | .call nm targs xs =>
    isSimpFixedList hasCompacts xs &&
    !((nm == "u32_of_field" || nm == "UInt32::from_field") && targs == some [] &&
      (hasCompacts || match xs with | [arg] => (matchCompactU32 arg).isSome | _ => false))
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isSimpFixed hasCompacts x
  | .binary _ x y => isSimpFixed hasCompacts x && isSimpFixed hasCompacts y
  | .letValue p x b =>
    let hc' := hasCompacts ||
      (match p, matchCompactU32 x with | .bind _, some (.var _) => true | _, _ => false)
    isSimpFixed hasCompacts x && isSimpFixed hc' b &&
    match p with
    | .bind v =>
      match x with
      | .var _ => false
      | .construct _ _ _ _ => false
      | _ => match b with
        | .var w => w != v
        | _ => !(isPureCtorOrVar x && !hasFreeVar v b)
    | _ => true
  | .matchValue s arms =>
    isSimpFixed hasCompacts s && isSimpFixedArms hasCompacts arms &&
    match s with | .construct _ (some []) _ _ => false | _ => true

private def isSimpFixedList (hasCompacts : Bool) : List Expr → Bool
  | [] => true
  | x :: xs => isSimpFixed hasCompacts x && isSimpFixedList hasCompacts xs

private def isSimpFixedArms (hasCompacts : Bool) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => isSimpFixed hasCompacts b && isSimpFixedArms hasCompacts rest

end

mutual

private theorem simpExpr_eq_self_of_isSimpFixed (fuel : Nat) :
    ∀ (e : Expr) (compacts : AliasMap) (hc : Bool),
      (hc = false → compacts = []) →
      isSimpFixed hc e = true →
      simpExpr fuel [] [] compacts e = e
  | .var _, _, _, _, _ => by simp [simpExpr, resolveAlias]
  | .literal _, _, _, _, _ => by simp [simpExpr]
  | .global _ _, _, _, _, _ => by simp [simpExpr]
  | .control _ _, _, _, _, _ => by simp [simpExpr]
  | .tuple xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .array xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .construct _ _ _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .constructAs _ _ _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .record _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .update _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .builtin _ xs, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h]
  | .repeat x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .index x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .slice x _ _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .member x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .project x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .store x, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .load x, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .hint _ x _, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .neg x, compacts, hc, hhc, h => by
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h]
  | .binary _ x y, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true] at h
    simp only [simpExpr, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h.1,
      simpExpr_eq_self_of_isSimpFixed fuel y compacts hc hhc h.2]
  | .call nm targs xs, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hxs := simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h.1
    rw [simpExpr, hxs]
    by_cases hnm : ((nm == "u32_of_field" || nm == "UInt32::from_field") && targs == some []) = true
    · simp only [hnm, Bool.true_and, Bool.or_eq_false_iff] at h
      obtain ⟨hhcf, hmc⟩ := h.2
      have hcompNil : compacts = [] := hhc hhcf
      subst hcompNil
      simp only [hnm, ↓reduceIte]
      cases xs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | cons _ _ => simp
        | nil =>
          have hnone : matchCompactU32 a = none := by
            cases hm : matchCompactU32 a with
            | none => rfl
            | some _ => simp [hm] at hmc
          cases a with
          | var _ => simp
          | _ => simp [hnone]
    · simp [hnm]
  | .letValue p x b, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true] at h
    obtain ⟨⟨hxF, hbF⟩, hpat⟩ := h
    have hxEq := simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc hxF
    have hsh : shadowMaps (patBoundVars p) [] [] compacts =
        ([], [], compacts.filter fun q => !(patBoundVars p).contains q.1 && !(patBoundVars p).contains q.2) := by
      simp [shadowMaps]
    rw [simpExpr, hxEq]; dsimp only; rw [hsh]
    dsimp only
    let compacts0 : AliasMap := compacts.filter fun q =>
      !(patBoundVars p).contains q.1 && !(patBoundVars p).contains q.2
    have hxb : ∀ (c1 : AliasMap) (hc1 : Bool),
        (hc1 = false → c1 = []) → isSimpFixed hc1 b = true → simpExpr fuel [] [] c1 b = b :=
      fun c1 hc1 h1 h2 => simpExpr_eq_self_of_isSimpFixed fuel b c1 hc1 h1 h2
    have h0 : hc = false → compacts0 = [] := fun hf => by simp [compacts0, hhc hf]
    cases p with
    | bind v =>
      cases x with
      | var _ => simp at hpat
      | construct _ _ _ _ => simp at hpat
      | call nm targs xs =>
        dsimp only
        cases hm : matchCompactU32 (.call nm targs xs) with
        | none =>
          simp only [hm, Bool.or_false] at hbF ⊢
          rw [hxb compacts0 hc h0 hbF]
          cases b with
          | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
          | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
        | some e' =>
          cases e' with
          | var u =>
            simp only [hm, Bool.or_true] at hbF ⊢
            rw [hxb _ true (fun h => by cases h) hbF]
            cases b with
            | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
            | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
          | _ =>
            simp only [hm, Bool.or_false] at hbF ⊢
            rw [hxb compacts0 hc h0 hbF]
            cases b with
            | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
            | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
      | _ =>
        simp only [matchCompactU32, Bool.or_false] at hbF ⊢
        have hbEq := hxb compacts0 hc h0 hbF
        dsimp only [compacts0] at hbEq ⊢
        simp only [hbEq]
        cases b with
        | var w => simp only [bne_iff_ne] at hpat; simp [beq_false_of_ne hpat]
        | _ => simp only [Bool.not_eq_true'] at hpat; simp [hpat]
    | _ =>
      simp only [Bool.or_false] at hbF
      have hbEq := hxb compacts0 hc h0 hbF
      dsimp only [compacts0] at hbEq ⊢
      simp only [hbEq]
  | .matchValue s arms, compacts, hc, hhc, h => by
    simp only [isSimpFixed, Bool.and_eq_true] at h
    obtain ⟨⟨hsF, haF⟩, hsc⟩ := h
    have hsEq := simpExpr_eq_self_of_isSimpFixed fuel s compacts hc hhc hsF
    have haEq := simpArms_eq_self_of_isSimpFixed fuel arms compacts hc hhc haF
    rw [simpExpr.eq_def]
    dsimp only
    rw [hsEq]
    cases fuel with
    | zero => simp only [haEq]
    | succ fuel' =>
      cases s with
      | var _ => simp [haEq]
      | construct _ targs _ _ =>
        cases targs with
        | none => simp [haEq]
        | some ts =>
          cases ts with
          | nil => simp at hsc
          | cons _ _ => simp [haEq]
      | _ => simp [haEq]

private theorem simpExprList_eq_self_of_isSimpFixed (fuel : Nat) :
    ∀ (xs : List Expr) (compacts : AliasMap) (hc : Bool),
      (hc = false → compacts = []) →
      isSimpFixedList hc xs = true →
      simpExprList fuel [] [] compacts xs = xs
  | [], _, _, _, _ => by simp [simpExprList]
  | x :: xs, compacts, hc, hhc, h => by
    simp only [isSimpFixedList, Bool.and_eq_true] at h
    simp only [simpExprList, simpExpr_eq_self_of_isSimpFixed fuel x compacts hc hhc h.1,
      simpExprList_eq_self_of_isSimpFixed fuel xs compacts hc hhc h.2]

private theorem simpArms_eq_self_of_isSimpFixed (fuel : Nat) :
    ∀ (arms : List (Pat × Expr)) (compacts : AliasMap) (hc : Bool),
      (hc = false → compacts = []) →
      isSimpFixedArms hc arms = true →
      simpArms fuel [] [] compacts arms = arms
  | [], _, _, _, _ => by simp [simpArms]
  | (p, b) :: rest, compacts, hc, hhc, h => by
    simp only [isSimpFixedArms, Bool.and_eq_true] at h
    have hsh : shadowMaps (patBoundVars p) [] [] compacts =
        ([], [], compacts.filter fun q => !(patBoundVars p).contains q.1 && !(patBoundVars p).contains q.2) := by
      simp [shadowMaps]
    rw [simpArms, hsh]
    dsimp only
    rw [simpExpr_eq_self_of_isSimpFixed fuel b _ hc (fun hf => by rw [hhc hf]; rfl) h.1,
      simpArms_eq_self_of_isSimpFixed fuel rest compacts hc hhc h.2]

end

private theorem isFixedHelperB_eq_of_isSimpFixed {f : Fn} (h : isSimpFixed false f.body = true) :
    isFixedHelperB f = noInlinableCalls f.body := by
  unfold isFixedHelperB
  rw [simpExpr_eq_self_of_isSimpFixed 16 f.body [] false (fun _ => rfl) h,
      simpExpr_eq_self_of_isSimpFixed 32 f.body [] false (fun _ => rfl) h]
  simp

private theorem isFixedHelperCheck_eq_of_isSimpFixed {f : Fn} (h : isSimpFixed false f.body = true) :
    isFixedHelperCheck f = noInlinableCalls f.body := by
  unfold isFixedHelperCheck
  rw [simpExpr_eq_self_of_isSimpFixed 16 f.body [] false (fun _ => rfl) h,
      simpExpr_eq_self_of_isSimpFixed 32 f.body [] false (fun _ => rfl) h]
  simp

mutual

/-- Structurally recursive predicate guaranteeing `flattenLets fuel e = e` for all `fuel`. -/
private def noNestedLet : Expr → Bool
  | .letValue _ (.letValue _ _ _) _ => false
  | .letValue _ x b => noNestedLet x && noNestedLet b
  | .matchValue s arms => noNestedLet s && noNestedLetArms arms
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => noNestedLetList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => noNestedLet x
  | .binary _ x y => noNestedLet x && noNestedLet y
  | .literal _ | .var _ | .global _ _ | .control _ _ => true

private def noNestedLetList : List Expr → Bool
  | [] => true
  | x :: xs => noNestedLet x && noNestedLetList xs

private def noNestedLetArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => noNestedLet b && noNestedLetArms rest

end

mutual

private theorem flattenLets_eq_self_of_noNestedLet (fuel : Nat) :
    ∀ e : Expr, noNestedLet e = true → flattenLets fuel e = e
  | .letValue _ (.letValue _ _ _) _, h => by simp [noNestedLet] at h
  | .letValue p x b, h => by
    have hne : ∀ p1 x1 b1, x ≠ .letValue p1 x1 b1 := by
      rintro p1 x1 b1 rfl; simp [noNestedLet] at h
    have hx : noNestedLet x = true := by
      cases x <;> simp_all [noNestedLet]
    have hb : noNestedLet b = true := by
      cases x <;> simp_all [noNestedLet]
    have hfl : flattenLets fuel (.letValue p x b) = .letValue p (flattenLets fuel x) (flattenLets fuel b) := by
      cases x with
      | letValue p1 x1 b1 => exact False.elim (hne p1 x1 b1 rfl)
      | _ => rw [flattenLets.eq_def]
    rw [hfl, flattenLets_eq_self_of_noNestedLet fuel x hx, flattenLets_eq_self_of_noNestedLet fuel b hb]
  | .matchValue s arms, h => by
    simp only [noNestedLet, Bool.and_eq_true] at h
    rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel s h.1,
      flattenLetsArms_eq_self_of_noNestedLet fuel arms h.2]
  | .tuple xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .array xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .construct _ _ _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .constructAs _ _ _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .record _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .update _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .builtin _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .call _ _ xs, h => by rw [flattenLets, flattenLetsList_eq_self_of_noNestedLet fuel xs h]
  | .repeat x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .index x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .slice x _ _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .member x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .project x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .store x, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .load x, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .hint _ x _, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .neg x, h => by rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h]
  | .binary _ x y, h => by
    simp only [noNestedLet, Bool.and_eq_true] at h
    rw [flattenLets, flattenLets_eq_self_of_noNestedLet fuel x h.1,
      flattenLets_eq_self_of_noNestedLet fuel y h.2]
  | .literal _, _ => by simp [flattenLets]
  | .var _, _ => by simp [flattenLets]
  | .global _ _, _ => by simp [flattenLets]
  | .control _ _, _ => by simp [flattenLets]

private theorem flattenLetsList_eq_self_of_noNestedLet (fuel : Nat) :
    ∀ xs : List Expr, noNestedLetList xs = true → flattenLetsList fuel xs = xs
  | [], _ => by rw [flattenLetsList]
  | x :: xs, h => by
    simp only [noNestedLetList, Bool.and_eq_true] at h
    rw [flattenLetsList, flattenLets_eq_self_of_noNestedLet fuel x h.1,
      flattenLetsList_eq_self_of_noNestedLet fuel xs h.2]

private theorem flattenLetsArms_eq_self_of_noNestedLet (fuel : Nat) :
    ∀ arms : List (Pat × Expr), noNestedLetArms arms = true → flattenLetsArms fuel arms = arms
  | [], _ => by rw [flattenLetsArms]
  | (_, b) :: rest, h => by
    simp only [noNestedLetArms, Bool.and_eq_true] at h
    rw [flattenLetsArms, flattenLets_eq_self_of_noNestedLet fuel b h.1,
      flattenLetsArms_eq_self_of_noNestedLet fuel rest h.2]

end

/-! ### Symbolic `optimizeFns` & `pruneUnreachable` Reduction for the Concrete Witness -/

private def witnessF0Inlined : Fn :=
  { witnessFusedRootFn with
    body :=
      Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
      Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
      Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
      Lower.letE "s"
        (Lower.callE "UInt32::add"
          [Lower.callE "UInt32::add" [Lower.vE "ux", Lower.vE "uy"], Lower.vE "uz"]) <|
      Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]] }

private def witnessF0RawBody : Expr :=
  Lower.letE "ux" (Lower.callE "u32_of_field" [Lower.vE "x"]) <|
  Lower.letE "uy" (Lower.callE "u32_of_field" [Lower.vE "y"]) <|
  Lower.letE "uz" (Lower.callE "u32_of_field" [Lower.vE "z"]) <|
  Lower.letE "s"
    (Lower.letE "_i0_a" (Lower.vE "ux") <|
     Lower.letE "_i0_b" (Lower.vE "uy") <|
     Lower.letE "_i0_c" (Lower.vE "uz") <|
     Lower.callE "UInt32::add"
       [Lower.callE "UInt32::add" [Lower.vE "_i0_a", Lower.vE "_i0_b"],
        Lower.vE "_i0_c"]) <|
  Lower.callE "UInt32::compact_field" [Lower.callE "UInt32::compact" [Lower.vE "s"]]

private theorem witnessF0_raw_simp :
    simpExpr 32 [] [] [] witnessF0RawBody = witnessF0Inlined.body := by
  simp [witnessF0RawBody, witnessF0Inlined, witnessFusedRootFn, Lower.letE, Lower.callE, Lower.vE,
    simpExpr, simpExprList, resolveAlias, shadowMaps, patBoundVars, matchCompactU32,
    isPureCtorOrVar, hasBoundVar, hasBoundVarList, hasFreeVar, hasFreeVarList]
  decide

private theorem buildInlineMapPure_cons_true (f : Fn) (tl : List Fn)
    (h : (f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
          !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
          !callsAny [f.name] f.body) = true) :
    buildInlineMapPure (f :: tl) = (f.name, f) :: buildInlineMapPure tl := by
  unfold buildInlineMapPure
  rw [List.filterMap_cons, h]
  rfl

private theorem buildInlineMapPure_cons_false (f : Fn) (tl : List Fn)
    (h : (f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
          !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
          !callsAny [f.name] f.body) = false) :
    buildInlineMapPure (f :: tl) = buildInlineMapPure tl := by
  unfold buildInlineMapPure
  rw [List.filterMap_cons, h]
  rfl

private theorem buildInlineMapPure_witnessOrig :
    buildInlineMapPure witnessOrigFns = [("f1", witnessInlineAddFn)] := by
  unfold witnessOrigFns
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem buildInlineMapPure_witnessR1 :
    buildInlineMapPure [witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] =
      [("f1", witnessInlineAddFn)] := by
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem witness_bim_eq : buildInlineMap witnessOrigFns = [("f1", witnessInlineAddFn)] := by
  rw [buildInlineMap_eq_pure (by decide +kernel), buildInlineMapPure_witnessOrig]

private theorem witness_round1_pure :
    inlineAndFoldOncePure witnessOrigFns 0 =
      ([witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], 1) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessOrig]
  dsimp only [witnessOrigFns, List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hP : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessParamsEntryFn.name)
      [("f1", witnessInlineAddFn)]) witnessParamsEntryFn.body).run 0 =
      (witnessParamsEntryFn.body, 0) := rfl
  have hF0run : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessFusedRootFn.name)
      [("f1", witnessInlineAddFn)]) witnessFusedRootFn.body).run 0 =
      (witnessF0RawBody, 1) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run 1 =
      (witnessInlineAddFn.body, 1) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run 1 =
      (u32OfFieldFn.body, 1) := rfl
  have hPsimp : simpExpr 32 [] [] [] witnessParamsEntryFn.body = witnessParamsEntryFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hP]; dsimp only
  rw [hF0run]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [hPsimp, witnessF0_raw_simp, hF1simp, hU32simp]
  rfl

private theorem witness_round2_pure (c : Nat) :
    inlineAndFoldOncePure [witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] c =
      ([witnessParamsEntryFn, witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], c) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessR1]
  dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hP : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessParamsEntryFn.name)
      [("f1", witnessInlineAddFn)]) witnessParamsEntryFn.body).run c =
      (witnessParamsEntryFn.body, c) := rfl
  have hF0 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessF0Inlined.name)
      [("f1", witnessInlineAddFn)]) witnessF0Inlined.body).run c =
      (witnessF0Inlined.body, c) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run c =
      (witnessInlineAddFn.body, c) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run c =
      (u32OfFieldFn.body, c) := rfl
  have hPsimp : simpExpr 32 [] [] [] witnessParamsEntryFn.body = witnessParamsEntryFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF0simp : simpExpr 32 [] [] [] witnessF0Inlined.body = witnessF0Inlined.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hP]; dsimp only
  rw [hF0]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [hPsimp, hF0simp, hF1simp, hU32simp]
  rfl

private theorem witness_final_step_P :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] witnessParamsEntryFn.body)))) =
      witnessParamsEntryFn.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 witnessParamsEntryFn.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 witnessParamsEntryFn.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_final_step_F0 :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] witnessF0Inlined.body)))) =
      witnessOptF0.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 witnessF0Inlined.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 witnessF0Inlined.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_final_step_F1 :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] witnessInlineAddFn.body)))) =
      witnessOptF1.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 witnessInlineAddFn.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 witnessInlineAddFn.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_final_step_U32 :
    foldConstU32OfField (Peephole.rewriteExpr
      (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] u32OfFieldFn.body)))) =
      u32OfFieldFn.body := by
  have hs := simpExpr_eq_self_of_isSimpFixed 32 u32OfFieldFn.body [] false (fun _ => rfl) (by decide +kernel)
  have hf := flattenLets_eq_self_of_noNestedLet 4096 u32OfFieldFn.body (by decide +kernel)
  rw [hs, hf, hs]; rfl

private theorem witness_opt_eq : optimizeFns witnessOrigFns = witnessOptFns := by
  have hp : optimizeFns witnessOrigFns = optimizeFnsPure witnessOrigFns :=
    optimizeFns_eq_pure
      (by decide +kernel)
      (by rw [witness_round1_pure]; decide +kernel)
      (by rw [witness_round1_pure]; dsimp only; rw [witness_round2_pure]; decide +kernel)
  rw [hp]
  unfold optimizeFnsPure
  rw [witness_round1_pure]; dsimp only
  rw [witness_round2_pure]; dsimp only
  rw [witness_round2_pure]; dsimp only [List.map]
  rw [witness_final_step_P, witness_final_step_F0, witness_final_step_F1, witness_final_step_U32]
  rfl

-- Exact same optimization on the 3-fn core `[f0, f1, u32_of_field]`:
private def witnessCore3 : List Fn :=
  [witnessFusedRootFn, witnessInlineAddFn, u32OfFieldFn]

private theorem buildInlineMapPure_witnessCore3 :
    buildInlineMapPure witnessCore3 = [("f1", witnessInlineAddFn)] := by
  unfold witnessCore3
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem buildInlineMapPure_witnessCore3R1 :
    buildInlineMapPure [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] =
      [("f1", witnessInlineAddFn)] := by
  rw [buildInlineMapPure_cons_false _ _ (by decide +kernel),
      buildInlineMapPure_cons_true _ _ (by decide +kernel),
      buildInlineMapPure_cons_false _ _ (by decide +kernel)]
  rfl

private theorem witnessCore3_round1_pure :
    inlineAndFoldOncePure witnessCore3 0 =
      ([witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], 1) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessCore3]
  dsimp only [witnessCore3, List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hF0run : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessFusedRootFn.name)
      [("f1", witnessInlineAddFn)]) witnessFusedRootFn.body).run 0 =
      (witnessF0RawBody, 1) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run 1 =
      (witnessInlineAddFn.body, 1) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run 1 =
      (u32OfFieldFn.body, 1) := rfl
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hF0run]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [witnessF0_raw_simp, hF1simp, hU32simp]
  rfl

private theorem witnessCore3_round2_pure (c : Nat) :
    inlineAndFoldOncePure [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn] c =
      ([witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn], c) := by
  unfold inlineAndFoldOncePure
  rw [buildInlineMapPure_witnessCore3R1]
  dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, List.foldl]
  have hF0 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessF0Inlined.name)
      [("f1", witnessInlineAddFn)]) witnessF0Inlined.body).run c =
      (witnessF0Inlined.body, c) := rfl
  have hF1 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != witnessInlineAddFn.name)
      [("f1", witnessInlineAddFn)]) witnessInlineAddFn.body).run c =
      (witnessInlineAddFn.body, c) := rfl
  have hU32 : (inlineCallsM (List.filter (fun p : String × Fn => p.1 != u32OfFieldFn.name)
      [("f1", witnessInlineAddFn)]) u32OfFieldFn.body).run c =
      (u32OfFieldFn.body, c) := rfl
  have hF0simp : simpExpr 32 [] [] [] witnessF0Inlined.body = witnessF0Inlined.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hF1simp : simpExpr 32 [] [] [] witnessInlineAddFn.body = witnessInlineAddFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  have hU32simp : simpExpr 32 [] [] [] u32OfFieldFn.body = u32OfFieldFn.body :=
    simpExpr_eq_self_of_isSimpFixed 32 _ [] false (fun _ => rfl) (by decide +kernel)
  rw [hF0]; dsimp only
  rw [hF1]; dsimp only
  rw [hU32]; dsimp only
  rw [hF0simp, hF1simp, hU32simp]
  rfl

private theorem witness_core_eq : coreFns witnessOrigFns = witnessCore3 := by
  unfold coreFns isVerbatimUnderOptimizePre
  rw [witness_bim_eq, witness_opt_eq]
  have hclosed : closeNamesDown witnessOrigFns (witnessOrigFns.length + 1)
      ((witnessOrigFns.filter fun f =>
        !(!((([("f1", witnessInlineAddFn)] : List (String × Fn)).map Prod.fst).contains f.name) &&
          match witnessOptFns.find? (fun g => g.name == f.name) with
          | some g => fnEqB g f
          | none => false)).map (·.name)) =
      ["f0", "f1", "u32_of_field"] := by
    decide +kernel
  dsimp only
  rw [hclosed]
  rfl

private def witnessMissingHelpers : List Fn :=
  [ checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
    mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn, u32MulFn, u32ShrFn, u32ShlFn ]

private theorem witness_coreAug_eq :
    coreFnsAug witnessOrigFns = witnessCore3 ++ witnessMissingHelpers := by
  unfold coreFnsAug
  rw [witness_core_eq]
  rfl

private theorem witness_coreAug_opt_prefix :
    ∃ tail, optimizeFns (coreFnsAug witnessOrigFns) =
      [witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail ∧
      tail.map (·.name) = witnessMissingHelpers.map (·.name) := by
  rw [witness_coreAug_eq]
  have hno0 : noFJName witnessMissingHelpers = true := by decide +kernel
  obtain ⟨y1, c1, hr1, hnm1, hno1⟩ := inlineAndFoldOncePure_append_noFJ (xs := witnessCore3) (c := 0) hno0
  rw [witnessCore3_round1_pure] at hr1
  dsimp only at hr1
  obtain ⟨y2, c2, hr2, hnm2, hno2⟩ := inlineAndFoldOncePure_append_noFJ
    (xs := [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn]) (c := c1) hno1
  rw [witnessCore3_round2_pure c1] at hr2
  dsimp only at hr2
  obtain ⟨y3, c3, hr3, hnm3, _⟩ := inlineAndFoldOncePure_append_noFJ
    (xs := [witnessF0Inlined, witnessInlineAddFn, u32OfFieldFn]) (c := c2) hno2
  rw [witnessCore3_round2_pure c2] at hr3
  dsimp only at hr3
  have hs1 : smallInlineCandB (witnessCore3 ++ witnessMissingHelpers) = true :=
    smallInlineCandB_append (by decide +kernel) (smallInlineCandB_of_noFJName hno0)
  have hs2 : smallInlineCandB (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1 = true := by
    rw [hr1]; exact smallInlineCandB_append (by decide +kernel) (smallInlineCandB_of_noFJName hno1)
  have hs3 : smallInlineCandB (inlineAndFoldOncePure
      (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).1
      (inlineAndFoldOncePure (witnessCore3 ++ witnessMissingHelpers) 0).2).1 = true := by
    rw [hr1]; dsimp only; rw [hr2]; exact smallInlineCandB_append (by decide +kernel) (smallInlineCandB_of_noFJName hno2)
  rw [optimizeFns_eq_pure hs1 hs2 hs3]
  unfold optimizeFnsPure
  rw [hr1]; dsimp only
  rw [hr2]; dsimp only
  rw [hr3]; simp only [List.map_append, List.map]
  rw [witness_final_step_F0, witness_final_step_F1, witness_final_step_U32]
  refine ⟨_, rfl, ?_⟩
  simp only [List.map_map]
  have hcomp : ((fun x : Fn => x.name) ∘ fun f : Fn =>
      { f with body := foldConstU32OfField (Peephole.rewriteExpr
          (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] f.body)))) }) =
      fun x : Fn => x.name := rfl
  rw [hcomp, hnm3, hnm2, hnm1]

-- Symbolic `pruneUnreachable` proof avoiding `opaque String.hash`:
private theorem foldl_step_noop {fnMap : Std.HashMap String Fn}
    {vis : Std.HashSet String} {w : List String} {l : List String}
    (h : ∀ g ∈ l, (vis.contains g || !fnMap.contains g) = true) :
    l.foldl (fun (x : Std.HashSet String × List String) g =>
      if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
      (vis, w) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, h hd List.mem_cons_self, ↓reduceIte]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

private theorem foldl_step_unique {fnMap : Std.HashMap String Fn}
    {vis : Std.HashSet String} {w : List String} {l : List String} {g0 : String}
    (hdist : l.Pairwise (fun a b => (a == b) = false))
    (hmem : g0 ∈ l) (hnv : vis.contains g0 = false) (hfn : fnMap.contains g0 = true)
    (hoth : ∀ g ∈ l, g ≠ g0 → (vis.contains g || !fnMap.contains g) = true) :
    l.foldl (fun (x : Std.HashSet String × List String) g =>
      if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
      (vis.insert g0, g0 :: w) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hdist
    simp only [List.foldl_cons]
    by_cases hhd : hd = g0
    · subst hhd
      simp only [hnv, hfn, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      apply foldl_step_noop
      intro g hg
      have hne : g ≠ hd := fun heq => by
        have := hdist.1 g hg; simp [heq] at this
      have ho := hoth g (List.mem_cons_of_mem _ hg) hne
      simp only [Std.HashSet.contains_insert]
      rcases Bool.or_eq_true_iff.mp ho with h1 | h2
      · simp [h1]
      · simp [h2]
    · have ho := hoth hd List.mem_cons_self hhd
      simp only [ho, ↓reduceIte]
      have hmem2 : g0 ∈ tl := (List.mem_cons.mp hmem).resolve_left (Ne.symm hhd)
      exact ih hdist.2 hmem2 (fun g hg hne => hoth g (List.mem_cons_of_mem _ hg) hne)

private theorem witness_pruned_eq :
    pruneUnreachable witnessRoots (optimizeFns witnessOrigFns) = witnessPrunedFns := by
  rw [witness_opt_eq]
  unfold pruneUnreachable witnessRoots witnessOptFns
  dsimp only [List.foldl, List.length]
  have hempty : ∀ k : String, (({} : Std.HashMap String Fn).contains k) = false := fun _ =>
    Std.HashMap.contains_emptyWithCapacity
  have hnmP : witnessParamsEntryFn.name = "params_entry" := rfl
  have hnmF0 : witnessOptF0.name = "f0" := rfl
  have hnmF1 : witnessOptF1.name = "f1" := rfl
  have hnmU32 : u32OfFieldFn.name = "u32_of_field" := rfl
  simp only [hnmP, hnmF0, hnmF1, hnmU32, hempty, Std.HashMap.contains_insert,
    Bool.false_eq_true, Bool.or_false, ↓reduceIte, String.reduceBEq]
  -- Step 1: pop "params_entry" → pushes "f0"
  unfold pruneUnreachable.go
  simp only [Std.HashMap.getElem?_insert, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [Std.HashSet.fold_eq_foldl_toList]
  have hstep1 :
      ∀ (fnMap : Std.HashMap String Fn) (vis : Std.HashSet String) (w : List String)
        (calls : Std.HashSet String),
        calls = ((({} : Std.HashSet String).insert "IxVMIO::read_tag").insert "f0") →
        vis.contains "f0" = false → fnMap.contains "f0" = true →
        fnMap.contains "IxVMIO::read_tag" = false →
        calls.toList.foldl (fun (x : Std.HashSet String × List String) g =>
          if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
          (vis.insert "f0", "f0" :: w) := by
    intro fnMap vis w calls hc hnv hfn hnr
    subst hc
    refine foldl_step_unique Std.HashSet.distinct_toList ?_ hnv hfn ?_
    · rw [Std.HashSet.mem_toList]; simp
    · intro g hg hne
      rw [Std.HashSet.mem_toList] at hg
      simp only [Std.HashSet.mem_insert, EmptyCollection.emptyCollection,
        Std.HashSet.not_mem_emptyWithCapacity, beq_iff_eq, or_false] at hg
      rcases hg with rfl | rfl
      · exact False.elim (hne rfl)
      · simp [hnr]
  rw [hstep1]
  · -- Step 2: pop "f0" → pushes "u32_of_field"
    unfold pruneUnreachable.go
    simp only [Std.HashMap.getElem?_insert, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [Std.HashSet.fold_eq_foldl_toList]
    have hstep2 :
        ∀ (fnMap : Std.HashMap String Fn) (vis : Std.HashSet String) (w : List String)
          (calls : Std.HashSet String),
          calls = (((((({} : Std.HashSet String).insert "u32_of_field").insert "u32_of_field").insert
            "u32_of_field").insert "UInt32::add3").insert "UInt32::compact_field").insert "UInt32::compact" →
          vis.contains "u32_of_field" = false → fnMap.contains "u32_of_field" = true →
          fnMap.contains "UInt32::add3" = false →
          fnMap.contains "UInt32::compact_field" = false →
          fnMap.contains "UInt32::compact" = false →
          calls.toList.foldl (fun (x : Std.HashSet String × List String) g =>
            if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
            (vis.insert "u32_of_field", "u32_of_field" :: w) := by
      intro fnMap vis w calls hc hnv hfn ha hcf hcm
      subst hc
      refine foldl_step_unique Std.HashSet.distinct_toList ?_ hnv hfn ?_
      · rw [Std.HashSet.mem_toList]; simp
      · intro g hg hne
        rw [Std.HashSet.mem_toList] at hg
        simp only [Std.HashSet.mem_insert, EmptyCollection.emptyCollection,
          Std.HashSet.not_mem_emptyWithCapacity, beq_iff_eq, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hcm]
        · simp [hcf]
        · simp [ha]
        · exact False.elim (hne rfl)
        · exact False.elim (hne rfl)
        · exact False.elim (hne rfl)
    rw [hstep2]
    · -- Step 3: pop "u32_of_field" → pushes nothing
      unfold pruneUnreachable.go
      simp only [Std.HashMap.getElem?_insert, String.reduceBEq, ↓reduceIte]
      rw [Std.HashSet.fold_eq_foldl_toList]
      have hstep3 :
          ∀ (fnMap : Std.HashMap String Fn) (vis : Std.HashSet String) (w : List String)
            (calls : Std.HashSet String),
            calls = (((((({} : Std.HashSet String).insert "UInt32::from_fields").insert
              "UInt32::from_fields").insert "UInt32::compact_field").insert
              "UInt32::compact").insert "UInt32::compact_field").insert "UInt32::compact" →
            fnMap.contains "UInt32::from_fields" = false →
            fnMap.contains "UInt32::compact_field" = false →
            fnMap.contains "UInt32::compact" = false →
            calls.toList.foldl (fun (x : Std.HashSet String × List String) g =>
              if x.1.contains g || !fnMap.contains g then (x.1, x.2) else (x.1.insert g, g :: x.2)) (vis, w) =
              (vis, w) := by
        intro fnMap vis w calls hc hff hcf hcm
        subst hc
        refine foldl_step_noop fun g hg => ?_
        rw [Std.HashSet.mem_toList] at hg
        simp only [Std.HashSet.mem_insert, EmptyCollection.emptyCollection,
          Std.HashSet.not_mem_emptyWithCapacity, beq_iff_eq, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hff, hcf, hcm]
      rw [hstep3]
      · -- Step 4: work = [] → terminate & filter!
        unfold pruneUnreachable.go
        simp only [List.filter, hnmP, hnmF0, hnmF1, hnmU32, Std.HashSet.contains_insert,
          EmptyCollection.emptyCollection, Std.HashSet.contains_emptyWithCapacity,
          String.reduceBEq, Bool.or_false, Bool.false_or]
        rfl
      · rfl
      · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
          Std.HashMap.contains_emptyWithCapacity]
      · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
          Std.HashMap.contains_emptyWithCapacity]
      · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
          Std.HashMap.contains_emptyWithCapacity]
    · rfl
    · simp [Std.HashSet.contains_insert, EmptyCollection.emptyCollection,
        Std.HashSet.contains_emptyWithCapacity]
    · simp [Std.HashMap.contains_insert]
    · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
        Std.HashMap.contains_emptyWithCapacity]
    · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
        Std.HashMap.contains_emptyWithCapacity]
    · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
        Std.HashMap.contains_emptyWithCapacity]
  · rfl
  · simp [Std.HashSet.contains_insert, EmptyCollection.emptyCollection,
      Std.HashSet.contains_emptyWithCapacity]
  · simp [Std.HashMap.contains_insert]
  · simp [Std.HashMap.contains_insert, EmptyCollection.emptyCollection,
      Std.HashMap.contains_emptyWithCapacity]

-- Symbolic transfer helpers avoiding 65,536-row table expansion during kernel proofs:
private theorem findFunction?_append_left {F : Type}
    (xs ys : List (Aiur.Generic.Function F)) (nm : String) {f : Aiur.Generic.Function F}
    (h : xs.find? (fun g => g.name == nm) = some f) :
    (xs ++ ys).find? (fun g => g.name == nm) = some f := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hhd : (hd.name == nm)
    · rw [hhd] at h; exact ih h
    · rw [hhd] at h; exact h

private theorem findFunction?_append_right {F : Type}
    (xs ys : List (Aiur.Generic.Function F)) (nm : String)
    (h : nm ∉ xs.map (·.name)) :
    (xs ++ ys).find? (fun g => g.name == nm) = ys.find? (fun g => g.name == nm) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm h.1)]
    exact ih h.2

private theorem findFunction?_none_of_not_mem {F : Type}
    {xs : List (Aiur.Generic.Function F)} {nm : String}
    (h : nm ∉ xs.map (·.name)) :
    xs.find? (fun g => g.name == nm) = none := by
  rw [List.find?_eq_none]
  intro g hg
  have hne : g.name ≠ nm := fun heq => h (heq ▸ List.mem_map_of_mem hg)
  simp [beq_false_of_ne hne]

private theorem checkNoFunction_eq_of_none {F : Type} [DecidableEq F]
    {s1 s2 : Generic.Source F} {nm : String}
    (hnd : nm.toList.head? ≠ some '$')
    (h1 : s1.program.findFunction? nm = none)
    (h2 : s2.program.findFunction? nm = none) :
    World.checkNoFunction s1 nm = World.checkNoFunction s2 nm := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  unfold World.checkNoFunction Program.sourceFunction?
  rw [hsym]
  simp [Except.toOption, bind, Option.bind, h1, h2]

private theorem checkNoFunction_of_none {F : Type} [DecidableEq F]
    {s : Generic.Source F} {nm : String}
    (hnd : nm.toList.head? ≠ some '$')
    (h1 : s.program.findFunction? nm = none) :
    World.checkNoFunction s nm = true := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  unfold World.checkNoFunction Program.sourceFunction?
  rw [hsym]
  simp [Except.toOption, bind, Option.bind, h1]

private theorem witness_u32Lib_findFunction? (nm : String)
    (hmem : nm ∈ ((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32).map (·.name)) :
    witnessSourceGoldilocks.program.findFunction? nm =
      (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.findFunction? nm := by
  let libs := (u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32
  have hsplit : (u32SpecWitnessProgram U32.Goldilocks.F).functions =
      libs ++ (u32SpecWitnessProgram U32.Goldilocks.F).functions.drop 32 :=
    (List.take_append_drop 32 _).symm
  obtain ⟨f, hfLibs, hfnm⟩ := List.mem_map.mp hmem
  have hsome : ∃ f0, libs.find? (fun g => g.name == nm) = some f0 := by
    cases hfd : libs.find? (fun g => g.name == nm) with
    | some f0 => exact ⟨f0, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfd f hfLibs
      simp [hfnm] at hnone
  obtain ⟨f0, hf0⟩ := hsome
  unfold Generic.Program.findFunction?
  change (libs ++ ([witnessIxVMReadTagFn U32.Goldilocks.F,
    witnessVerifyClaimFn U32.Goldilocks.F] ++ _)).find? (fun g => g.name == nm) = _
  rw [show (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.functions =
      libs ++ (u32SpecWitnessProgram U32.Goldilocks.F).functions.drop 32 from hsplit]
  rw [findFunction?_append_left libs _ nm hf0, findFunction?_append_left libs _ nm hf0]

private theorem witness_u32LibNames :
    ((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32).map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field"] := rfl

private theorem witnessSourceGoldilocks_fnNames :
    witnessSourceGoldilocks.program.functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "IxVMIO::read_tag", "IxVM::verify_claim",
       "Prog::params_entry", "Prog::f0", "Prog::u32_of_field"] := by
  change (((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32 ++
      [witnessIxVMReadTagFn U32.Goldilocks.F, witnessVerifyClaimFn U32.Goldilocks.F]) ++
      witnessPrunedFns.map (mkWitnessProgFn' U32.Goldilocks.F)).map (·.name) = _
  simp only [List.map_append, witness_u32LibNames]
  rfl

private theorem witnessSourceGoldilocks_tables_ok :
    World.checkTables witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, checkTypedTier, Bool.and_eq_true] at href
  have ht := href.1.1.1.1
  have hnames := witnessSourceGoldilocks_fnNames
  have hRefNames : (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "Prog::check_u24", "Prog::check_u56", "Prog::split_32_24", "Prog::sub_borrow_56",
       "Prog::mul_56", "Prog::divmod_56", "Prog::pow_56_loop", "Prog::pow_56",
       "Prog::u32_mul", "Prog::u32_of_field", "Prog::u32_shr", "Prog::u32_shl"] := rfl
  have hnf1 : World.checkNoFunction witnessSourceGoldilocks "UInt8::range_pair" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::range_pair" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  have hnf2 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_xor" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_xor" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  have hnf3 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_sum_byte" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_sum_byte" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  unfold World.checkTables at ht ⊢
  rw [hnf1, hnf2, hnf3]
  exact ht

private theorem witnessSourceGoldilocks_extraTables_ok :
    checkU32ExtraTables witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, Bool.and_eq_true] at href
  have he := href.1.1.2
  have hnames := witnessSourceGoldilocks_fnNames
  have hRefNames : (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "Prog::check_u24", "Prog::check_u56", "Prog::split_32_24", "Prog::sub_borrow_56",
       "Prog::mul_56", "Prog::divmod_56", "Prog::pow_56_loop", "Prog::pow_56",
       "Prog::u32_mul", "Prog::u32_of_field", "Prog::u32_shr", "Prog::u32_shl"] := rfl
  have hnf4 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_xor_split4" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_xor_split4" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  have hnf7 : World.checkNoFunction witnessSourceGoldilocks "UInt8::raw_xor_split7" =
      World.checkNoFunction (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks) "UInt8::raw_xor_split7" :=
    checkNoFunction_eq_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [hnames]; decide))
      (findFunction?_none_of_not_mem (by rw [hRefNames]; decide))
  unfold checkU32ExtraTables at he ⊢
  rw [hnf4, hnf7]
  exact he

private theorem witness_find_lib (nm : String)
    (h : nm ∈ ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field"]) :
    witnessSourceGoldilocks.program.findFunction? nm =
      (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).program.findFunction? nm :=
  witness_u32Lib_findFunction? nm (witness_u32LibNames.symm ▸ h)

private theorem witnessSourceGoldilocks_u32Fns_ok :
    TypedWorld.checkU32Functions witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, checkTypedTier, Bool.and_eq_true] at href
  have hu := href.1.1.1.2
  unfold TypedWorld.checkU32Functions at hu ⊢
  dsimp only at hu ⊢
  rw [witness_find_lib "UInt8::to_field" (by decide),
      witness_find_lib "UInt8::from_fields" (by decide),
      witness_find_lib "UInt8::raw_and" (by decide),
      witness_find_lib "UInt8::raw_or" (by decide),
      witness_find_lib "UInt8::and" (by decide),
      witness_find_lib "UInt8::or" (by decide),
      witness_find_lib "UInt8::xor" (by decide),
      witness_find_lib "UInt8::xor_split4" (by decide),
      witness_find_lib "UInt8::xor_split7" (by decide),
      witness_find_lib "UInt8::join4" (by decide),
      witness_find_lib "UInt8::join7" (by decide),
      witness_find_lib "UInt32::from_bytes" (by decide),
      witness_find_lib "UInt32::to_bytes" (by decide),
      witness_find_lib "UInt32::compact_field" (by decide),
      witness_find_lib "UInt32::compact" (by decide),
      witness_find_lib "UInt32::from_fields" (by decide),
      witness_find_lib "UInt32::from_field" (by decide),
      witness_find_lib "UInt32::add" (by decide),
      witness_find_lib "UInt32::add3" (by decide),
      witness_find_lib "UInt32::sub_borrow" (by decide),
      witness_find_lib "UInt32::sub" (by decide),
      witness_find_lib "UInt32::compact_less_than" (by decide),
      witness_find_lib "UInt32::less_than" (by decide),
      witness_find_lib "UInt32::xor" (by decide),
      witness_find_lib "UInt32::and" (by decide),
      witness_find_lib "UInt32::or" (by decide),
      witness_find_lib "UInt32::rotr8" (by decide),
      witness_find_lib "UInt32::rotr16" (by decide),
      witness_find_lib "UInt32::xor_rotr7" (by decide),
      witness_find_lib "UInt32::xor_rotr12" (by decide)]
  exact hu

private theorem witnessSourceGoldilocks_u32LibTyped_ok :
    checkU32LibTyped witnessSourceGoldilocks = true := by
  have href := u32SpecWitnessSource_check fieldCompatible64_goldilocks
  simp only [checkU32WorldSpec, Bool.and_eq_true] at href
  have hlt := href.1.2
  unfold checkU32LibTyped checkFnTyped at hlt ⊢
  rw [witness_find_lib "UInt8::to_field" (by decide),
      witness_find_lib "UInt8::from_fields" (by decide),
      witness_find_lib "UInt8::raw_or" (by decide),
      witness_find_lib "UInt8::or" (by decide),
      witness_find_lib "UInt8::xor" (by decide),
      witness_find_lib "UInt32::to_bytes" (by decide),
      witness_find_lib "UInt32::compact_field" (by decide),
      witness_find_lib "UInt32::compact" (by decide),
      witness_find_lib "UInt32::from_fields" (by decide),
      witness_find_lib "UInt32::from_field" (by decide),
      witness_find_lib "UInt32::add" (by decide),
      witness_find_lib "UInt32::sub_borrow" (by decide),
      witness_find_lib "UInt32::sub" (by decide),
      witness_find_lib "UInt32::xor" (by decide),
      witness_find_lib "UInt32::or" (by decide),
      witness_find_lib "UInt32::expand" (by decide),
      witness_find_lib "UInt32::compact_from_field" (by decide)]
  exact hlt

private theorem witnessSourceGoldilocks_checkTypedTier :
    checkTypedTier witnessSourceGoldilocks witnessLpOrig.tier = true := by
  simp [checkTypedTier, witnessLpOrig, witnessSourceGoldilocks_tables_ok,
    witnessSourceGoldilocks_u32Fns_ok]

private theorem witness_checkFunction_prog {f : Fn}
    (hf : (witnessPrunedFns.map (mkWitnessProgFn' U32.Goldilocks.F)).find?
      (fun g => g.name == qualified f.name) = some (mkWitnessProgFn' U32.Goldilocks.F f)) :
    World.checkFunction witnessSourceGoldilocks f = true := by
  have hnotL : qualified f.name ∉
      (((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32 ++
        [witnessIxVMReadTagFn U32.Goldilocks.F, witnessVerifyClaimFn U32.Goldilocks.F]).map (·.name)) := by
    simp only [List.map_append, witness_u32LibNames, List.map_cons, List.map_nil]
    intro hmem
    have hprog : isProgQName (qualified f.name) = true := isProgQName_qualified f.name
    have hall : ∀ nm ∈ (["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field"] ++ ["IxVMIO::read_tag", "IxVM::verify_claim"]),
       isProgQName nm = false := by decide +kernel
    rw [hall _ hmem] at hprog; cases hprog
  have hfind : witnessSourceGoldilocks.program.findFunction? (qualified f.name) =
      some (mkWitnessProgFn' U32.Goldilocks.F f) := by
    unfold Generic.Program.findFunction?
    change (((u32SpecWitnessProgram U32.Goldilocks.F).functions.take 32 ++
      [witnessIxVMReadTagFn U32.Goldilocks.F, witnessVerifyClaimFn U32.Goldilocks.F]) ++
      witnessPrunedFns.map (mkWitnessProgFn' U32.Goldilocks.F)).find? _ = _
    rw [findFunction?_append_right _ _ _ hnotL, hf]
  unfold World.checkFunction
  rw [hfind]
  simp [mkWitnessProgFn']

private theorem witness_checkPrunedFunctions :
    checkPrunedFunctions witnessSourceGoldilocks witnessRoots witnessOrigFns = true := by
  unfold checkPrunedFunctions
  rw [witness_pruned_eq]
  simp only [witnessPrunedFns, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · exact witness_checkFunction_prog (by simp [witnessPrunedFns, mkWitnessProgFn', witnessParamsEntryFn, qualified])
  · exact witness_checkFunction_prog (by simp [witnessPrunedFns, mkWitnessProgFn', witnessParamsEntryFn, witnessOptF0, witnessFusedRootFn, qualified])
  · exact witness_checkFunction_prog (by simp [witnessPrunedFns, mkWitnessProgFn', witnessParamsEntryFn, witnessOptF0, witnessFusedRootFn, u32OfFieldFn, qualified])

private theorem witness_checkOnlyPruned :
    checkOnlyPruned witnessSourceGoldilocks witnessRoots witnessOrigFns = true := by
  unfold checkOnlyPruned
  dsimp only
  rw [witness_pruned_eq, witness_opt_eq]
  have hnf : World.checkNoFunction witnessSourceGoldilocks (qualified witnessOptF1.name) = true :=
    checkNoFunction_of_none (by decide)
      (findFunction?_none_of_not_mem (by rw [witnessSourceGoldilocks_fnNames]; decide))
  have hmap : (witnessSourceGoldilocks.tables.findMap? (qualified witnessOptF1.name)).isNone = true := by
    decide +kernel
  simp only [witnessOptFns, witnessPrunedFns, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, hnf, hmap]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp, by decide +kernel⟩

private theorem filter_congr_fn {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, h hd List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem all_congr_fn {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, h hd List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem witness_checkHelpersCoreAug :
    checkHelpersSelfContained (coreFnsAug witnessOrigFns) = true := by
  rw [witness_coreAug_eq]
  unfold checkHelpersSelfContained
  have hF0 : isFixedHelperB witnessFusedRootFn = false := by
    unfold isFixedHelperB; decide +kernel
  have hFix : ∀ f ∈ [witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers,
      isFixedHelperB f = noInlinableCalls f.body := by
    intro f hf
    apply isFixedHelperB_eq_of_isSimpFixed
    have hall : (([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers).all
        fun g => isSimpFixed false g.body) = true := by decide +kernel
    exact List.all_eq_true.mp hall f hf
  dsimp only [witnessCore3]
  rw [List.cons_append, List.filter_cons, hF0, filter_congr_fn hFix, List.all_cons, hF0]
  have hallEq : (([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers).all fun f =>
      !isFixedHelperB f || exprCallsBool
        (fun nm => !isProgQName nm ||
          ((List.filter (fun f => noInlinableCalls f.body)
            ([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers)).map fun f => qualified f.name).contains nm)
        (qualifyExpr f.body)) =
      (([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers).all fun f =>
      !noInlinableCalls f.body || exprCallsBool
        (fun nm => !isProgQName nm ||
          ((List.filter (fun f => noInlinableCalls f.body)
            ([witnessInlineAddFn, u32OfFieldFn] ++ witnessMissingHelpers)).map fun f => qualified f.name).contains nm)
        (qualifyExpr f.body)) :=
    all_congr_fn fun f hf => by rw [hFix f hf]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.true_and]
  rw [hallEq]
  decide +kernel

private theorem witness_checkEmittedHelpers :
    checkEmittedHelpersSelfContained witnessSourceGoldilocks witnessOrigFns = true := by
  unfold checkEmittedHelpersSelfContained
  have hP : isFixedHelperCheck witnessParamsEntryFn = false := by
    unfold isFixedHelperCheck; decide +kernel
  have hF0 : isFixedHelperCheck witnessFusedRootFn = false := by
    unfold isFixedHelperCheck; decide +kernel
  have hF1 : isFixedHelperCheck witnessInlineAddFn = noInlinableCalls witnessInlineAddFn.body :=
    isFixedHelperCheck_eq_of_isSimpFixed (by decide +kernel)
  have hU32 : isFixedHelperCheck u32OfFieldFn = noInlinableCalls u32OfFieldFn.body :=
    isFixedHelperCheck_eq_of_isSimpFixed (by decide +kernel)
  dsimp only
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro h hh
    change h ∈ ["u32_of_field", "u32_shr", "u32_shl", "u32_mul"] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · have hf : witnessOrigFns.find? (fun f => f.name == "u32_of_field") = some u32OfFieldFn := rfl
      rw [hf]
      dsimp only
      rw [hU32]
      decide +kernel
    · rfl
    · rfl
    · rfl
  · simp only [witnessOrigFns, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil,
      hP, hF0, hF1, hU32]
    decide +kernel

private theorem witness_checkHelpersOrigFalse :
    checkHelpersSelfContained witnessOrigFns = false := by
  unfold checkHelpersSelfContained
  have hP : isFixedHelperB witnessParamsEntryFn = false := by
    unfold isFixedHelperB; decide +kernel
  have hF0 : isFixedHelperB witnessFusedRootFn = false := by
    unfold isFixedHelperB; decide +kernel
  have hF1 : isFixedHelperB witnessInlineAddFn = noInlinableCalls witnessInlineAddFn.body :=
    isFixedHelperB_eq_of_isSimpFixed (by decide +kernel)
  have hU32 : isFixedHelperB u32OfFieldFn = noInlinableCalls u32OfFieldFn.body :=
    isFixedHelperB_eq_of_isSimpFixed (by decide +kernel)
  simp only [witnessOrigFns, List.filter_cons, List.filter_nil, hP, hF0, hF1, hU32]
  decide +kernel

private theorem witness_checkCoreOptAgrees :
    checkCoreOptAgrees witnessOrigFns (coreFns witnessOrigFns) (coreFnsAug witnessOrigFns) = true := by
  obtain ⟨tail, htail, htailNames⟩ := witness_coreAug_opt_prefix
  unfold checkCoreOptAgrees
  dsimp only
  rw [witness_opt_eq, htail, witness_core_eq]
  have hfind0 : ([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).find?
      (fun g => g.name == witnessFusedRootFn.name) = some witnessOptF0 := by
    simp [witnessOptF0, witnessFusedRootFn]
  have hfind1 : ([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).find?
      (fun g => g.name == witnessInlineAddFn.name) = some witnessOptF1 := by
    simp [witnessOptF0, witnessOptF1, witnessFusedRootFn, witnessInlineAddFn]
  have hfind2 : ([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).find?
      (fun g => g.name == u32OfFieldFn.name) = some u32OfFieldFn := by
    simp [witnessOptF0, witnessOptF1, witnessFusedRootFn, witnessInlineAddFn, u32OfFieldFn]
  have hnodup : decide (([witnessOptF0, witnessOptF1, u32OfFieldFn] ++ tail).map (·.name)).Nodup = true := by
    rw [List.map_append, htailNames]
    decide +kernel
  simp only [witnessCore3, List.all_cons, List.all_nil, Bool.and_true, hfind0, hfind1, hfind2, hnodup]
  decide +kernel

private theorem witness_checkVerbatimClosedOk :
    checkVerbatimClosedOk witnessOrigFns = true := by
  unfold checkVerbatimClosedOk verbatimClosedFns isVerbatimUnderOptimizePre
  rw [witness_bim_eq, witness_opt_eq]
  decide +kernel

private theorem witness_checkCoreClosed :
    checkCoreClosed witnessOrigFns (coreFns witnessOrigFns) = true := by
  rw [witness_core_eq]
  unfold checkCoreClosed
  dsimp only
  rw [witness_opt_eq]
  decide +kernel

private theorem witness_checkPassAll :
    (let enums := witnessLpOrig.program.enums
     let fns := witnessLpOrig.program.functions
     let extraSigs := fnSigsOfSource witnessSourceGoldilocks
     let extraTrivial := extraSigs.filter fun e => !witnessSkip.contains e.1 && isValOkTrivial enums e.2.2
     let fnsCore := coreFns fns
     let coreNames := fnsCore.map (·.name)
     let vcNames := (verbatimClosedFns fns).map (·.name)
     fns.all fun f =>
       coreNames.contains f.name ||
       (isVerbatimUnderOptimize fns f &&
         (tcCheck (fnSigsOfWith extraTrivial fns) enums f.params f.body f.result ||
          (vcNames.contains f.name && isValOkTrivial enums f.result)))) = true := by
  dsimp only [witnessLpOrig]
  rw [witness_core_eq]
  unfold verbatimClosedFns isVerbatimUnderOptimize isVerbatimUnderOptimizePre
  rw [witness_bim_eq, witness_opt_eq]
  decide +kernel

private theorem witnessSourceGoldilocks_checkDriver :
    checkInlineFuseDriverExceptDynamic witnessSkip witnessSourceGoldilocks
      witnessRoots witnessLpOrig = true := by
  unfold checkInlineFuseDriverExceptDynamic
  have htier := witnessSourceGoldilocks_checkTypedTier
  dsimp only [witnessLpOrig] at htier ⊢
  rw [htier,
      witness_checkPrunedFunctions,
      witness_checkOnlyPruned,
      witness_checkEmittedHelpers,
      witness_checkHelpersCoreAug,
      witness_checkCoreClosed,
      witness_checkCoreOptAgrees,
      witness_checkVerbatimClosedOk]
  have hpass := witness_checkPassAll
  dsimp only [witnessLpOrig, isVerbatimUnderOptimize] at hpass
  rw [hpass]
  have h1 : (witnessSkip.all fun nm => !isProgQName nm) = true := by decide +kernel
  have h2 : checkInlineFuseSideCondExceptDynamic witnessSkip (fnSigsOfSource witnessSourceGoldilocks)
      [] witnessOrigFns = true := by decide +kernel
  have h3 : checkNoDollarCalls witnessSourceGoldilocks = true := by decide +kernel
  have h4 : checkNoCallsTo witnessSkip witnessSourceGoldilocks = true := by decide +kernel
  have h5 : checkProgNonGeneric witnessSourceGoldilocks = true := by decide +kernel
  have h6 : checkNoDollarMaps witnessSourceGoldilocks = true := by decide +kernel
  have h7 : checkLibNoProgCallsExcept witnessSkip witnessSourceGoldilocks = true := by decide +kernel
  have h8 : checkInlineFuseSideCondExt
      ((fnSigsOfSource witnessSourceGoldilocks).filter fun e =>
        !witnessSkip.contains e.1 && isValOkTrivial [] e.2.2)
      [] (coreFnsAug witnessOrigFns) = true := by
    rw [witness_coreAug_eq]; decide +kernel
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.and_true]

private theorem witnessSourceGoldilocks_specCore :
    U32WorldSpecBounded
      (unfusedWorldExcept witnessSkip witnessSourceGoldilocks.world
        (coreFnsAug witnessLpOrig.program.functions)) u32SpecDepth := by
  refine u32WorldSpecBounded_unfusedWorldExcept_of_check fieldCompatible64_goldilocks
    (by decide +kernel)
    witnessSourceGoldilocks_checkTypedTier
    witnessSourceGoldilocks_extraTables_ok
    witnessSourceGoldilocks_u32LibTyped_ok
    (by decide +kernel)
    (by dsimp only [witnessLpOrig]; rw [witness_coreAug_eq]; decide +kernel)
    (by dsimp only [witnessLpOrig]; rw [witness_coreAug_eq]; decide +kernel)

/-- **Compile-Time Goldilocks Non-Vacuity Witness (`S5-04`):**
constructs a REAL `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` containing BOTH
an `IxVMIO::read_tag` reader (called by a `ParamsEntry`-style entrypoint), an outer
skipped wrapper `"IxVM::verify_claim"`, and a fused `Prog::` function using only
`u32_of_field` (without unused `u32_shr`/`u32_shl`/`u32_mul`), proving:
1. `checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig = true`
2. `checkEmittedHelpersSelfContained sPruned lpOrig.program.functions = true`
3. Constructive `U32WorldSpecBounded` on `unfusedWorldExcept skip sPruned.world (coreFnsAug fns)`
4. Negative controls: the old static checks (`checkInlineFuseSideCond`,
   `checkHelpersSelfContained`, `checkInlineFuseDriverExcept`) ALL return `false` on this
   exact program! -/
theorem inlineFuseDriver_nonvacuous_with_ixvmio :
    ∃ (skip : List String) (sPruned : Generic.Source U32.Goldilocks.F)
      (roots : List String) (lpOrig : LoweredProgram),
      checkInlineFuseDriverExceptDynamic skip sPruned roots lpOrig = true ∧
      checkEmittedHelpersSelfContained sPruned lpOrig.program.functions = true ∧
      U32WorldSpecBounded
        (unfusedWorldExcept skip sPruned.world (coreFnsAug lpOrig.program.functions))
        u32SpecDepth ∧
      checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = false ∧
      checkHelpersSelfContained lpOrig.program.functions = false ∧
      checkInlineFuseDriverExcept skip sPruned roots lpOrig = false :=
  ⟨witnessSkip, witnessSourceGoldilocks, witnessRoots, witnessLpOrig,
   witnessSourceGoldilocks_checkDriver,
   witness_checkEmittedHelpers,
   witnessSourceGoldilocks_specCore,
   by decide +kernel,
   witness_checkHelpersOrigFalse,
   by
     unfold checkInlineFuseDriverExcept
     have h : checkInlineFuseSideCond witnessLpOrig.program.enums witnessLpOrig.program.functions = false := by
       decide +kernel
     simp [h]⟩

/-- Direct compile-time instantiation of `inlineFuse_driver_except_dynamic_entry_backward_N`
on the concrete Goldilocks `IxVMIO::read_tag` + fused `UInt32::add3` witness (`S5-04`). -/
example {d : Nat} {args : List (SourceValue U32.Goldilocks.F)}
    {h h' : Heap U32.Goldilocks.F} {r : SourceValue U32.Goldilocks.F}
    (hlen : args.length = witnessParamsEntryFn.params.length)
    (ev : EvalFnN witnessSourceGoldilocks.world d (qualified witnessParamsEntryFn.name) args h r h') :
    EvalFnN (unfusedWorldExcept witnessSkip witnessSourceGoldilocks.world
      witnessLpOrig.program.functions)
      (inlineFuseDepthBound u32SpecDepth d) (qualified witnessParamsEntryFn.name) args h r h' :=
  inlineFuse_driver_except_dynamic_entry_backward_N
    witnessSourceGoldilocks_checkDriver
    witnessSourceGoldilocks_specCore
    (by simp [witnessLpOrig, witnessOrigFns])
    (by intro p hp; simp [witnessParamsEntryFn] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel)
    hlen ev

end NonVacuityWitness

/-! ## Section 5: Axiom Fences -/

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_except_dynamic_backward

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_except_dynamic_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_entry_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_except_dynamic_entry_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuseDriver_nonvacuous_with_ixvmio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuseDriver_nonvacuous_with_ixvmio

end IxCC.AiurBackend.InlineFuseNonVac
