import IxCCAiur.LinkPasses
import IxCCAiur.PartialEvalProof

/-! # Square 5 Primitive Linker Bridges & Non-Vacuous Soundness (`S5-12`, `S5-13`, `S5-06`)

Thin modular satellite closing Square 5 findings `S5-12`, `S5-13`, and `S5-06` without bloating
`ContainerPrimLink.lean`, `KernelPrimLink.lean`, `BytesPrimLink.lean`, `CodecPrimLink.lean`, or
`CompressionIntrinsicsProof.lean`:

1. **Non-Vacuous `OpaqueContainerWorldBridgeSafe` + Composed Soundness (`S5-12`)**:
   - `OpaqueValRelSafe`: 5-constructor value relation (NO `opaqueVal` — opaque containers stay
     strictly boxed handles because `ContainerPrimLink.exprOpaqueSafe` rejects unguarded `.load`
     and `.builtin .ptrEq`).
   - `OpaqueContainerWorldBridgeSafe`: drops the false `ptrEq_backward` assumption as well as
     `rel_pf_eq` and `rel_copy`, and replaces untyped `WorldProvidesFn` with typed prepare transfer
     inhabitable on real `Aiur.Generic.Source F` worlds.
   - `rewriteContainerTypesProgram_safe_backward`, `rewriteContainerTypesProgram_safe_backward_fields`,
     and `lowerContainerPrimProgram_composed_backward` (composing opaque type-erasure with
     enum-preserving `ContainerPrim` op-lowering).

2. **Heap-Modulo `KernelPrimBindingSpecSafe` + Enum-Preserving (`cfg.enums ≠ []`) Linker Bridges
   Across All 4 `*PrimLink` Linkers (`S5-13`)**:
   - Unified guarded `ValEq` (heap-modulo) world-transfer and adapter-aware backward simulation
     engine reusing `PartialEvalProof.ValEq` (handling `ptrEq`, `assertEq`, `load`, `store`,
     `matchValue`, `letValue`, and synthesized adapter helpers with zero extra heap assumptions).
   - `KernelPrimBindingSpecSafe`: replaces the uninhabitable universal `∀ h', Heap.Extends h h'` in
     `KernelPrimLink.KernelPrimBindingSpec.scalarNat` with existential heap-preserving `EvalFn`.
   - `KernelPrimLowerBridgeGen`, `BytesPrimLowerBridgeGen`, `CodecPrimLowerBridgeGen`,
     `ContainerPrimLowerBridgeGen`: remove `noEnums : cfg.enums = []` across all 4 linkers and
     replace untyped `WorldProvidesFns` with `WorldProvidesFnSim` (constructively discharged for
     real `Aiur.Generic.Source F` worlds with arbitrary non-empty `enums`).
   - `downstreamPrimLinks_gen_backward` / `downstreamPrimLinks_gen_backward_fields`: composed 4-linker
     enum-preserving backward simulation.

3. **Non-Vacuous `CompressionBindingSpecExt` Covering `blake3.hash_words` and `ixvm.io.*` (`S5-06`)**:
   - `CompressionBindingSpecExt` / `CompressionIntrinsicWorldExt`: drops both `bop ≠ .hashWords`
     and `wop.isIxvm = false`, covering `blake3.hash_words` and all 8 `ixvm.io.*` ops with
     existential heap-preserving contracts.
   - `evalExpr_compressionOpBody_blake3_hashWords_sound`,
     `evalExpr_compressionOpBody_ixvm_canonical_sound`, and `CompressionLowerBridgeExt.backward`.

4. **Concrete Compile-Time Goldilocks Non-Vacuity Witness (`primLinks_nonvacuous_with_enums`)**:
   - Proves legacy `KernelPrimLink.KernelPrimBindingSpec` is uninhabitable (`→ False`) on a pure
     Goldilocks scalar function (`kernelPrimBindingSpec_legacy_false_on_pure`).
   - Constructively inhabits all new bridges on real `Generic.Source Aiur.Library.U32.Goldilocks.F`
     worlds with non-empty `enums` (`witnessEnums ≠ []`) and runs a concrete `EvalFn` backward.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Sq5PrimLinkBridges

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF vE litE letE callE matchE)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalExpr_call_inv evalExpr_call1_inv
   evalExpr_call2_inv evalExpr_var_inv evalExpr_let_bind_inv)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN evalFnN_plain_inv)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFn WorldProvidesFns WorldSub
   evalFn_of_worldSub)
open IxCC.AiurBackend.PartialEvalProof
  (ValEq ValEqList valEqList_iff_forall₂ EnvValEq
   evalNeg_valEq evalBinOp_valEq projectValue_valEq sliceValue_valEq memberValue_valEq
   loadValue_valEq builtin_apply_valEq recordHead_order_valEq update_value_valEq
   matchPattern_valEq selectArm_valEq Constant.toValue_pointerFree)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (notAdapterCall notAdapterCall_iff exprCallsOk exprListCallsOk exprArmsCallsOk
   WitnessOpResultRel evalFn_witnessOp_sound evalExpr_blake3_hashWords_stream_sound
   evalExpr_authStream_zeroCopy_sound evalExpr_ixvm_read_channel_stream_sound
   evalExpr_ixvm_read_tag_stream_sound)
open IxCC.AiurBackend.ContainerPrimSpec (loadValue_ptr_eq)
open IxCC.AiurBackend.ContainerPrimLink
  (OpaqueContainerKind OpaqueContainerSpec rewriteOpaqueTy rewriteOpaqueTyList
   rewriteOpaqueCoreTy rewriteOpaqueCoreTyList isOpaqueEnumName tyOpaqueSafeForHint
   patOpaqueSafe patOpaqueSafeList patRejectsOpaqueVal
   exprOpaqueSafe exprOpaqueSafeList exprOpaqueSafeArms exprOpaqueSafeLoadArms
   rewriteOpaqueExpr rewriteOpaqueExprList rewriteOpaqueArms rewriteOpaqueFn
   rewriteContainerTypesProgram rewriteOpaqueExpr_plain
   constructorName_not_opaque patOpaqueSafe_of_rejectsOpaqueVal
   exprOpaqueSafeArms_of_loadArms exprOpaqueSafe_matchValue_inv exprOpaqueSafe_letValue_inv
   selectArm_loadArms_opaque_false)

/-! ## Section 1: Non-Vacuous `OpaqueContainerWorldBridgeSafe` (`S5-12`) -/

section OpaqueContainerSafe

private theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  simp only [qualified, moduleName] at h
  have hlist := congrArg String.toList h
  simp only [String.toList_append] at hlist
  exact String.toList_inj.mp (List.append_cancel_left hlist)

private theorem qualifyName_eq_of_no_colon {s : String} (hno : hasDoubleColon s.toList = false) :
    qualifyName s = qualified s := by
  simp [qualifyName, hno]

private theorem find?_specs_qualified :
    ∀ {specs : List OpaqueContainerSpec} {s : OpaqueContainerSpec},
      (specs.map (·.enumName)).Nodup → s ∈ specs →
      specs.find? (fun s' => qualified s'.enumName == qualified s.enumName) = some s
  | [], _, _, hmem => nomatch hmem
  | s0 :: rest, s, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · have hne : (qualified s0.enumName == qualified s.enumName) = false := by
        apply beq_false_of_ne
        intro heq
        exact hnd.1 ⟨s, hrest, (qualified_inj heq).symm⟩
      simp only [List.find?_cons, hne]
      exact find?_specs_qualified hnd.2 hrest

private theorem find?_specs_none_of_ne :
    ∀ {specs : List OpaqueContainerSpec} {en : String},
      (∀ s ∈ specs, en ≠ qualified s.enumName) →
      specs.find? (fun s' => qualified s'.enumName == en) = none
  | [], _, _ => rfl
  | s0 :: rest, en, hne => by
    have h0 : (qualified s0.enumName == en) = false :=
      beq_false_of_ne (fun h => hne s0 List.mem_cons_self h.symm)
    simp only [List.find?_cons, h0]
    exact find?_specs_none_of_ne (fun s hs => hne s (List.mem_cons_of_mem _ hs))

private theorem rewriteOpaqueCoreTyList_eq_map (specs : List OpaqueContainerSpec) :
    ∀ (ts : List Aiur.Ty), rewriteOpaqueCoreTyList specs ts = ts.map (rewriteOpaqueCoreTy specs)
  | [] => rfl
  | t :: ts => by
    simp only [rewriteOpaqueCoreTyList, List.map_cons, rewriteOpaqueCoreTyList_eq_map specs ts]

private theorem list_forall2_iff_getElem {α β : Type*} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys ↔
      ∃ (hlen : xs.length = ys.length), ∀ (i : Nat) (hi : i < xs.length), P xs[i] (ys[i]'(hlen ▸ hi))
  | [], [] => ⟨fun _ => ⟨rfl, fun _ hi => nomatch hi⟩, fun _ => .nil⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), fun ⟨hl, _⟩ => by simp at hl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), fun ⟨hl, _⟩ => by simp at hl⟩
  | x :: xs, y :: ys => by
    constructor
    · intro h
      cases h with
      | cons hxy htl =>
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp htl
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact hxy
        | succ i' => exact hall i' (by simpa using hi)
    · rintro ⟨hlen, hall⟩
      have hlen' : xs.length = ys.length := by simpa using hlen
      exact .cons (hall 0 (by simp))
        (list_forall2_iff_getElem.mpr ⟨hlen', fun i hi => hall (i + 1) (by simpa using hi)⟩)

private theorem rewriteOpaqueExpr_store_of_not_empty {specs : List OpaqueContainerSpec}
    {e : Expr}
    (hne : ∀ nm targs ctor xs s, e = .construct nm targs ctor xs →
      specs.find? (·.enumName == nm) = some s → False) :
    rewriteOpaqueExpr specs (.store e) = .store (rewriteOpaqueExpr specs e) ∧
    exprOpaqueSafe specs (.store e) = exprOpaqueSafe specs e := by
  cases e with
  | construct nm targs ctor xs =>
    simp only [rewriteOpaqueExpr, exprOpaqueSafe]
    cases hf : specs.find? (·.enumName == nm) with
    | some s => exact False.elim (hne nm targs ctor xs s rfl hf)
    | none => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

variable {F : Type}

/-- Strict 5-constructor value-simulation relation for opaque container type elimination (`S5-12`).
Unlike `ContainerPrimLink.OpaqueValRel`, there is **NO `opaqueVal` constructor**: opaque containers
can only exist as boxed pointers (`opaquePtr`), never as dereferenced unboxed values. Consequently,
pointer-free equality (`assertEq`) and `.store` hold unconditionally without `rel_pf_eq` or `rel_copy`. -/
inductive OpaqueValRelSafe (specs : List OpaqueContainerSpec)
    (rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop)
    (hOpt hOrig : Heap F) : SourceValue F → SourceValue F → Prop where
  | field (x : F) :
      OpaqueValRelSafe specs rel hOpt hOrig (.field x) (.field x)
  | tuple {vsOpt vsOrig : List (SourceValue F)}
      (hlen : vsOpt.length = vsOrig.length)
      (hvs : ∀ (i : Nat) (hi : i < vsOpt.length),
        OpaqueValRelSafe specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi))) :
      OpaqueValRelSafe specs rel hOpt hOrig (.tuple vsOpt) (.tuple vsOrig)
  | construct {en ctor : String} {vsOpt vsOrig : List (SourceValue F)}
      (hNotOrig : ∀ s ∈ specs, en ≠ qualified s.enumName)
      (hNotTgt : ∀ s ∈ specs, en ≠ s.targetCoreEnum)
      (hlen : vsOpt.length = vsOrig.length)
      (hvs : ∀ (i : Nat) (hi : i < vsOpt.length),
        OpaqueValRelSafe specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi))) :
      OpaqueValRelSafe specs rel hOpt hOrig (.construct en ctor vsOpt) (.construct en ctor vsOrig)
  | ptr {tyOpt tyOrig : Aiur.Ty} {aOpt aOrig : Nat} {vOpt vOrig : SourceValue F}
      (hty : tyOpt = rewriteOpaqueCoreTy specs tyOrig)
      (hOptAt : hOpt[aOpt]? = some vOpt)
      (hOrigAt : hOrig[aOrig]? = some vOrig)
      (hOptTy : vOpt.type = tyOpt)
      (hOrigTy : vOrig.type = tyOrig)
      (hval : OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig) :
      OpaqueValRelSafe specs rel hOpt hOrig (.ptr tyOpt aOpt) (.ptr tyOrig aOrig)
  | opaquePtr (s : OpaqueContainerSpec) (hs : s ∈ specs) {aOpt aOrig : Nat}
      {vOpt vOrig : SourceValue F}
      (hOptAt : hOpt[aOpt]? = some vOpt)
      (hOrigAt : hOrig[aOrig]? = some vOrig)
      (hOptTy : vOpt.type = s.targetCoreTy)
      (hOrigTy : vOrig.type = .enum (qualified s.enumName))
      (hrel : rel s hs hOpt hOrig (.ptr s.targetCoreTy aOpt)
        (.ptr (.enum (qualified s.enumName)) aOrig)) :
      OpaqueValRelSafe specs rel hOpt hOrig (.ptr s.targetCoreTy aOpt)
        (.ptr (.enum (qualified s.enumName)) aOrig)

/-- Pointwise environment simulation under `OpaqueValRelSafe`. -/
def EnvOpaqueRelSafe (specs : List OpaqueContainerSpec)
    (rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop)
    (hOpt hOrig : Heap F) (locOpt locOrig : Environment F Nat) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ OpaqueValRelSafe specs rel hOpt hOrig p.2 q.2) locOpt locOrig

theorem OpaqueValRelSafe.mono {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hRelMono : ∀ s hs h1 h1' h2 h2' v1 v2,
      Heap.Extends h1 h1' → Heap.Extends h2 h2' →
      rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2)
    {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {vOpt vOrig : SourceValue F}
    (hr : OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig) :
    OpaqueValRelSafe specs rel hOpt' hOrig' vOpt vOrig := by
  induction hr with
  | field x => exact .field x
  | tuple hlen _ ih => exact .tuple hlen (fun i hi => ih i hi)
  | construct hno hnt hlen _ ih => exact .construct hno hnt hlen (fun i hi => ih i hi)
  | ptr hty h1 h2 ht1 ht2 _ ih =>
    exact .ptr hty (extOpt.getElem?_eq h1) (extOrig.getElem?_eq h2) ht1 ht2 ih
  | opaquePtr s hs h1 h2 ht1 ht2 hrel =>
    exact .opaquePtr s hs (extOpt.getElem?_eq h1) (extOrig.getElem?_eq h2) ht1 ht2
      (hRelMono s hs _ _ _ _ _ _ extOpt extOrig hrel)

theorem OpaqueValRelSafe.type_eq {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hNodup : (specs.map (·.enumName)).Nodup)
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig) :
    vOpt.type = rewriteOpaqueCoreTy specs vOrig.type := by
  induction hr with
  | field _ => simp only [Value.type, rewriteOpaqueCoreTy]
  | tuple hlen _ ih =>
    simp only [Value.type, rewriteOpaqueCoreTy, rewriteOpaqueCoreTyList_eq_map]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp only [List.getElem_map]
    exact ih i (by simpa using hi)
  | construct hno _ _ _ _ =>
    simp only [Value.type, rewriteOpaqueCoreTy, find?_specs_none_of_ne hno]
  | ptr hty _ _ _ _ _ =>
    simp only [Value.type, rewriteOpaqueCoreTy, hty]
  | opaquePtr s hs _ _ _ _ _ =>
    simp only [Value.type, rewriteOpaqueCoreTy, find?_specs_qualified hNodup hs]

/-- Any value related by `OpaqueValRelSafe` never has original type `.enum (qualified s.enumName)`
or `s.targetCoreTy` (so ordinary `.ptr` values can never collide with opaque container pointers). -/
theorem OpaqueValRelSafe.type_ne_target {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig)
    {s : OpaqueContainerSpec} (hs : s ∈ specs) :
    vOrig.type ≠ .enum (qualified s.enumName) ∧ vOrig.type ≠ s.targetCoreTy := by
  cases hr with
  | field _ | tuple _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
    simp [Value.type, OpaqueContainerSpec.targetCoreTy]
  | construct hno hnt _ _ =>
    simp [OpaqueContainerSpec.targetCoreTy, hno s hs, hnt s hs]

/-- **Unconditional pointer-free equality for `OpaqueValRelSafe`** (ZERO `rel_pf_eq` assumption!):
because `OpaqueValRelSafe` has no `opaqueVal` constructor and pointers have `pointerFree = false`,
any pointer-free value related on the left is bit-identical on both sides. -/
theorem OpaqueValRelSafe.pointerFree_eq {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} :
    ∀ {v1Opt v1Orig v2Orig : SourceValue F},
      OpaqueValRelSafe specs rel hOpt hOrig v1Opt v1Orig →
      OpaqueValRelSafe specs rel hOpt hOrig v1Opt v2Orig →
      v1Opt.pointerFree = true →
      v1Orig.pointerFree = true ∧ v2Orig.pointerFree = true ∧ v1Orig = v2Orig := by
  intro v1Opt v1Orig v2Orig h1
  induction h1 generalizing v2Orig with
  | field x =>
    intro h2 _
    cases h2
    exact ⟨by simp [Value.pointerFree], by simp [Value.pointerFree], rfl⟩
  | @tuple vs1 vs2 hlen _ ih =>
    intro h2 hpf
    cases h2 with
    | @tuple _ vsOrig2 hlen2 hvs2 =>
      have hpfElem : ∀ v ∈ vs1, v.pointerFree = true := by
        intro v hv
        simp only [Value.pointerFree, List.all_eq_true] at hpf
        exact hpf _ (List.mem_map_of_mem hv)
      have hEqList : vs2 = vsOrig2 := by
        apply List.ext_getElem (hlen.symm.trans hlen2)
        intro i hi _
        have hi1 : i < vs1.length := hlen ▸ hi
        exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).2.2
      subst hEqList
      refine ⟨?_, ?_, rfl⟩ <;> (
        simp only [Value.pointerFree, List.all_eq_true, List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hi1 : i < vs1.length := hlen ▸ hi
        exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).1)
  | @construct _ _ vs1 vs2 _ _ hlen _ ih =>
    intro h2 hpf
    cases h2 with
    | @construct _ _ _ vsOrig2 _ _ hlen2 hvs2 =>
      have hpfElem : ∀ v ∈ vs1, v.pointerFree = true := by
        intro v hv
        simp only [Value.pointerFree, List.all_eq_true] at hpf
        exact hpf _ (List.mem_map_of_mem hv)
      have hEqList : vs2 = vsOrig2 := by
        apply List.ext_getElem (hlen.symm.trans hlen2)
        intro i hi _
        have hi1 : i < vs1.length := hlen ▸ hi
        exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).2.2
      subst hEqList
      refine ⟨?_, ?_, rfl⟩ <;> (
        simp only [Value.pointerFree, List.all_eq_true, List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hi1 : i < vs1.length := hlen ▸ hi
        exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).1)
  | ptr _ _ _ _ _ _ => intro _ hpf; simp [Value.pointerFree] at hpf
  | opaquePtr _ _ _ _ _ _ _ => intro _ hpf; simp [Value.pointerFree] at hpf

/-- **Unconditional `.store` preservation for `OpaqueValRelSafe`** (ZERO `rel_copy` assumption!). -/
theorem store_opaqueValRelSafe {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hNodup : (specs.map (·.enumName)).Nodup)
    (hRelMono : ∀ s hs h1 h1' h2 h2' v1 v2,
      Heap.Extends h1 h1' → Heap.Extends h2 h2' →
      rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2)
    {hOpt1 hOrig1 : Heap F} {vOpt vOrig : SourceValue F}
    (hval : OpaqueValRelSafe specs rel hOpt1 hOrig1 vOpt vOrig) :
    OpaqueValRelSafe specs rel (hOpt1 ++ [vOpt]) (hOrig1 ++ [vOrig])
      (.ptr vOpt.type hOpt1.length) (.ptr vOrig.type hOrig1.length) :=
  .ptr (hval.type_eq hNodup) (by simp) (by simp) rfl rfl
    (hval.mono hRelMono (Heap.Extends.snoc hOpt1 vOpt) (Heap.Extends.snoc hOrig1 vOrig))

private theorem envOpaqueRelSafe_mono {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hRelMono : ∀ s hs h1 h1' h2 h2' v1 v2,
      Heap.Extends h1 h1' → Heap.Extends h2 h2' →
      rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2)
    {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {locOpt locOrig : Environment F Nat}
    (he : EnvOpaqueRelSafe specs rel hOpt hOrig locOpt locOrig) :
    EnvOpaqueRelSafe specs rel hOpt' hOrig' locOpt locOrig :=
  he.imp fun _ _ ⟨hnm, hval⟩ => ⟨hnm, hval.mono hRelMono extOpt extOrig⟩

private theorem envOpaqueRelSafe_find? {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {locOpt locOrig : Environment F Nat}
    (he : EnvOpaqueRelSafe specs rel hOpt hOrig locOpt locOrig)
    {name : String} {vOpt : SourceValue F}
    (hf : locOpt.find? (·.1 == name) = some (name, vOpt)) :
    ∃ vOrig, locOrig.find? (·.1 == name) = some (name, vOrig) ∧
      OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig := by
  induction he with
  | nil => simp at hf
  | @cons a b l1 l2 hab _ ih =>
    obtain ⟨hnm, hval⟩ := hab
    simp only [List.find?_cons] at hf ⊢
    rw [← hnm]
    cases hbeq : (a.1 == name)
    · rw [hbeq] at hf; exact ih hf
    · rw [hbeq] at hf
      injection hf with hEq
      have h1 : a.1 = name := congrArg Prod.fst hEq
      have h2 : a.2 = vOpt := congrArg Prod.snd hEq
      subst h1; subst h2
      refine ⟨b.2, ?_, hval⟩
      cases b; simp at hnm ⊢; exact hnm.symm

private theorem envOpaqueRelSafe_zip {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} :
    ∀ {ns : List String} {vsOpt vsOrig : List (SourceValue F)},
      List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) vsOpt vsOrig →
      EnvOpaqueRelSafe specs rel hOpt hOrig (ns.zip vsOpt) (ns.zip vsOrig)
  | [], _, _, _ => .nil
  | _ :: _, [], [], .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hhd htl =>
    .cons ⟨rfl, hhd⟩ (envOpaqueRelSafe_zip htl)

private theorem envOpaqueRelSafe_append {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F}
    {a1 b1 a2 b2 : Environment F Nat}
    (h1 : EnvOpaqueRelSafe specs rel hOpt hOrig a1 b1)
    (h2 : EnvOpaqueRelSafe specs rel hOpt hOrig a2 b2) :
    EnvOpaqueRelSafe specs rel hOpt hOrig (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hhd _ ih => exact .cons hhd ih

private theorem matchListWith_map_left {α β : Type*}
    (f : β → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (g : α → β) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith f (l.map g) vs = matchListWith (fun a => f (g a)) l vs
  | [], vs => by cases vs <;> rfl
  | _ :: tl, vs => by
    cases vs with
    | nil => rfl
    | cons _ vs => simp only [List.map_cons, matchListWith, matchListWith_map_left f g tl vs]

private theorem matchListWith_attach {α : Type*}
    (f : α → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith (fun p val => f p.val val) l.attach vs = matchListWith f l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.attach_cons, matchListWith, bind, Except.bind]
    cases f a v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        rw [matchListWith_map_left, matchListWith_attach f tl vt]

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem map_qualifyPatF (ps : List Pat) :
    (ps.map qualifyPat).map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) =
      ps.map (qualifyPatF F) := by
  simp [qualifyPatF, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem map_qualifyExprF (xs : List Expr) :
    (xs.map qualifyExpr).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      xs.map (qualifyExprF F) := by
  simp [qualifyExprF, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem map_qualifyArmsF (arms : List (Pat × Expr)) :
    (arms.map fun arm => (qualifyPat arm.1, qualifyExpr arm.2)).map
      (fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  simp [qualifyPatF, qualifyExprF, List.map_map, Function.comp_def]

mutual

private theorem matchPattern_opaqueSafe_backward {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {wOpt wOrig : World F} {hOpt hOrig : Heap F}
    (p : Pat) (hsafe : patOpaqueSafe specs p = true)
    {vOpt vOrig : SourceValue F}
    (hrel : OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig)
    {optOpt : Option (Environment F Nat)}
    (hm : wOpt.matchPattern [] hOpt (qualifyPatF F p) vOpt = .ok optOpt) :
    match optOpt with
    | none => wOrig.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok none
    | some bsOpt =>
      ∃ bsOrig, wOrig.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok (some bsOrig) ∧
        EnvOpaqueRelSafe specs rel hOpt hOrig bsOpt bsOrig := by
  cases p with
  | wildcard =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    subst hm; exact ⟨[], rfl, .nil⟩
  | bind x =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    subst hm; exact ⟨[(x, vOrig)], rfl, .cons ⟨rfl, hrel⟩ .nil⟩
  | literal n =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    cases hrel with
    | field x =>
      simp only [Aiur.Pattern.bindings] at hm ⊢
      by_cases heq : (n : F) = x
      · simp only [heq, ↓reduceIte] at hm ⊢; subst hm; exact ⟨[], rfl, .nil⟩
      · simp only [heq, ↓reduceIte] at hm ⊢; subst hm; exact trivial
    | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
      simp only [Aiur.Pattern.bindings] at hm; subst hm; simp [Aiur.Pattern.bindings]
  | tuple ps =>
    simp only [patOpaqueSafe] at hsafe
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, map_qualifyPatF] at hm ⊢
    cases hrel with
    | @tuple vsOpt1 vsOrig1 hlen hvs =>
      simp only [World.matchPattern, matchPatternWith] at hm ⊢
      cases hne : ((ps.map (qualifyPatF F)).length != vsOpt1.length) with
      | true =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig1.length) = true := by simpa [hlen] using hne
        simp only [hne, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp only [hne', ↓reduceIte, pure, Except.pure]
      | false =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig1.length) = false := by simpa [hlen] using hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
        simp only [hne', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach (f := matchPatternWith wOpt.constant wOpt.constDepth [] hOpt),
          matchListWith_map_left] at hm
        rw [matchListWith_attach (f := matchPatternWith wOrig.constant wOrig.constDepth [] hOrig),
          matchListWith_map_left]
        have hres := matchList_opaqueSafe_backward (wOrig := wOrig) ps hsafe hlen hvs hm
        cases optOpt <;> exact hres
    | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
      simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
      subst hm; simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
  | array ps =>
    simp only [patOpaqueSafe] at hsafe
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, map_qualifyPatF] at hm ⊢
    cases hrel with
    | @tuple vsOpt1 vsOrig1 hlen hvs =>
      simp only [World.matchPattern, matchPatternWith] at hm ⊢
      cases hne : ((ps.map (qualifyPatF F)).length != vsOpt1.length) with
      | true =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig1.length) = true := by simpa [hlen] using hne
        simp only [hne, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp only [hne', ↓reduceIte, pure, Except.pure]
      | false =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig1.length) = false := by simpa [hlen] using hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
        simp only [hne', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach (f := matchPatternWith wOpt.constant wOpt.constDepth [] hOpt),
          matchListWith_map_left] at hm
        rw [matchListWith_attach (f := matchPatternWith wOrig.constant wOrig.constDepth [] hOrig),
          matchListWith_map_left]
        have hres := matchList_opaqueSafe_backward (wOrig := wOrig) ps hsafe hlen hvs hm
        cases optOpt <;> exact hres
    | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
      simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
      subst hm; simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
  | construct ty ctor ps =>
    simp only [patOpaqueSafe, Bool.and_eq_true] at hsafe
    rcases hsafe with ⟨hTySafe, hPsSafe⟩
    cases ty with
    | field | tuple _ | array _ _ | ptr _ | param _ => simp at hTySafe
    | named nm targs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, map_qualifyPatF] at hm ⊢
      cases hrel with
      | field _ | tuple _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
      | @construct en1 ctor1 vsOpt1 vsOrig1 _ _ hlen hvs =>
        simp only [World.matchPattern, matchPatternWith] at hm ⊢
        cases hcond :
            (en1 != constructorName [] (qualifyTy (.named nm targs)) ||
              ctor1 != ctor ||
              (ps.map (qualifyPatF F)).length != vsOpt1.length) with
        | true =>
          have hcond' :
              (en1 != constructorName [] (qualifyTy (.named nm targs)) ||
                ctor1 != ctor ||
                (ps.map (qualifyPatF F)).length != vsOrig1.length) = true := by
            simpa [hlen] using hcond
          simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
          subst hm; simp only [hcond', ↓reduceIte, pure, Except.pure]
        | false =>
          have hcond' :
              (en1 != constructorName [] (qualifyTy (.named nm targs)) ||
                ctor1 != ctor ||
                (ps.map (qualifyPatF F)).length != vsOrig1.length) = false := by
            simpa [hlen] using hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
          simp only [hcond', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          rw [matchListWith_attach (f := matchPatternWith wOpt.constant wOpt.constDepth [] hOpt),
            matchListWith_map_left] at hm
          rw [matchListWith_attach (f := matchPatternWith wOrig.constant wOrig.constDepth [] hOrig),
            matchListWith_map_left]
          have hres := matchList_opaqueSafe_backward (wOrig := wOrig) ps hPsSafe hlen hvs hm
          cases optOpt <;> exact hres
  | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
    simp [patOpaqueSafe] at hsafe
termination_by sizeOf p

private theorem matchList_opaqueSafe_backward {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {wOpt wOrig : World F} {hOpt hOrig : Heap F}
    (ps : List Pat) (hsafe : patOpaqueSafeList specs ps = true)
    {vsOpt vsOrig : List (SourceValue F)}
    (hlen : vsOpt.length = vsOrig.length)
    (hvs : ∀ i (hi : i < vsOpt.length),
      OpaqueValRelSafe specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi)))
    {optOpt : Option (Environment F Nat)}
    (hm : matchListWith (fun pat value =>
      matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F pat) value)
      ps vsOpt = .ok optOpt) :
    match optOpt with
    | none =>
      matchListWith (fun pat value =>
        matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F pat) value)
        ps vsOrig = .ok none
    | some bsOpt =>
      ∃ bsOrig,
        matchListWith (fun pat value =>
          matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F pat) value)
          ps vsOrig = .ok (some bsOrig) ∧
        EnvOpaqueRelSafe specs rel hOpt hOrig bsOpt bsOrig := by
  cases ps with
  | nil =>
    cases vsOpt with
    | nil =>
      cases vsOrig with
      | nil =>
        simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst hm; exact ⟨[], rfl, .nil⟩
      | cons _ _ => simp at hlen
    | cons _ _ =>
      cases vsOrig with
      | nil => simp at hlen
      | cons _ _ =>
        simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp only [matchListWith, pure, Except.pure]
  | cons p ps =>
    cases vsOpt with
    | nil =>
      cases vsOrig with
      | nil =>
        simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp only [matchListWith, pure, Except.pure]
      | cons _ _ => simp at hlen
    | cons v1 vs1 =>
      cases vsOrig with
      | nil => simp at hlen
      | cons v2 vs2 =>
        simp only [patOpaqueSafeList, Bool.and_eq_true] at hsafe
        simp only [matchListWith, bind, Except.bind] at hm ⊢
        have hlen' : vs1.length = vs2.length := by simpa using hlen
        have hvs' : ∀ i (hi : i < vs1.length),
            OpaqueValRelSafe specs rel hOpt hOrig vs1[i] (vs2[i]'(hlen' ▸ hi)) :=
          fun i hi => hvs (i + 1) (by simpa using hi)
        cases h1 : wOpt.matchPattern [] hOpt (qualifyPatF F p) v1 with
        | error _ =>
          simp only [World.matchPattern] at h1; rw [h1] at hm; cases hm
        | ok o1 =>
          have h1' : matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F p) v1 = .ok o1 := h1
          rw [h1'] at hm
          have hhd := matchPattern_opaqueSafe_backward (wOrig := wOrig) p hsafe.1 (hvs 0 (by simp)) h1
          cases o1 with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
            have hhd' : matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F p) v2 = .ok none := hhd
            rw [hhd']; rfl
          | some b1Opt =>
            dsimp only at hm
            obtain ⟨b1Orig, hb1Orig, hEnv1⟩ := hhd
            have hb1Orig' : matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F p) v2 = .ok (some b1Orig) := hb1Orig
            rw [hb1Orig']; dsimp only
            have ⟨o2, h2⟩ : ∃ o2, matchListWith (fun pat value =>
                matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F pat) value)
                ps vs1 = .ok o2 := by
              generalize matchListWith (fun pat value =>
                  matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F pat) value)
                  ps vs1 = r at hm ⊢
              cases r with
              | error _ => cases hm
              | ok o2 => exact ⟨o2, rfl⟩
            rw [h2] at hm; dsimp only at hm
            have htl := matchList_opaqueSafe_backward (wOrig := wOrig) ps hsafe.2 hlen' hvs' h2
            cases o2 with
            | none =>
              simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm; rw [htl]; rfl
            | some b2Opt =>
              simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
              obtain ⟨b2Orig, hb2Orig, hEnv2⟩ := htl
              rw [hb2Orig]; dsimp only
              exact ⟨b1Orig ++ b2Orig, rfl, envOpaqueRelSafe_append hEnv1 hEnv2⟩
termination_by sizeOf ps

end

private theorem selectArm_opaqueSafe_backward {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {wOpt wOrig : World F} {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hrel : OpaqueValRelSafe specs rel hOpt hOrig vOpt vOrig) :
    ∀ {arms : List (Pat × Expr)},
      exprOpaqueSafeArms specs arms = true →
      {bsOpt : Environment F Nat} → {bodyOpt : Aiur.Generic.Expr F} →
      SourceSemantics.selectArm wOpt [] hOpt vOpt
        ((rewriteOpaqueArms specs arms).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (bsOpt, bodyOpt)) →
      ∃ (p : Pat) (b : Expr) (bsOrig : Environment F Nat),
        (p, b) ∈ arms ∧
        sizeOf b < sizeOf arms ∧
        exprOpaqueSafe specs b = true ∧
        bodyOpt = qualifyExprF F (rewriteOpaqueExpr specs b) ∧
        SourceSemantics.selectArm wOrig [] hOrig vOrig
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bsOrig, qualifyExprF F b)) ∧
        EnvOpaqueRelSafe specs rel hOpt hOrig bsOpt bsOrig
  | [], _, _, _, hsel => by simp [rewriteOpaqueArms, SourceSemantics.selectArm] at hsel
  | (p, b) :: rest, hsafe, bsOpt, bodyOpt, hsel => by
    simp only [exprOpaqueSafeArms, Bool.and_eq_true] at hsafe
    rcases hsafe with ⟨⟨hpSafe, hbSafe⟩, hRestSafe⟩
    simp only [rewriteOpaqueArms, List.map_cons, SourceSemantics.selectArm, bind,
      Except.bind] at hsel ⊢
    cases hm : wOpt.matchPattern [] hOpt (qualifyPatF F p) vOpt with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      rw [hm] at hsel
      have hm' := matchPattern_opaqueSafe_backward (wOrig := wOrig) p hpSafe hrel hm
      cases o with
      | none =>
        rw [hm']
        obtain ⟨p', b', bsOrig, hmem, hsz, hb'Safe, hBody, hselOrig, hEnv⟩ :=
          selectArm_opaqueSafe_backward hrel hRestSafe hsel
        exact ⟨p', b', bsOrig, List.mem_cons_of_mem _ hmem,
          by simp only [List.cons.sizeOf_spec]; omega, hb'Safe, hBody, hselOrig, hEnv⟩
      | some bs =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨bsOrig, hbsOrig, hEnv⟩ := hm'
        rw [hbsOrig]
        exact ⟨p, b, bsOrig, List.mem_cons_self,
          by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega,
          hbSafe, rfl, rfl, hEnv⟩

/-- A call symbol is *canonical and non-internal* if `Instance.ofSymbol sym` never decodes a
`$ `-prefixed bogus 0-arg symbol to a different function name AND never targets an internal
`ContainerPrim::*` runtime symbol (which user code before type-erasure never calls directly). -/
def isCanonicalSym (sym : String) : Bool :=
  match Instance.ofSymbol sym with
  | .ok inst =>
    !(inst.types.isEmpty && sym != inst.name) &&
    !(inst.name.toList.take 15 == "ContainerPrim::".toList)
  | .error _ => true

theorem isCanonicalSym_eq_name {sym : String} {inst : Aiur.Generic.Instance}
    (hcan : isCanonicalSym sym = true) (hI : Instance.ofSymbol sym = .ok inst)
    (ht : inst.types = []) : inst.name = sym := by
  simp only [isCanonicalSym, hI, ht, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true,
    Bool.not_eq_true', bne_eq_false_iff_eq] at hcan
  exact hcan.1.symm

theorem isCanonicalSym_not_containerPrim {sym : String} {inst : Aiur.Generic.Instance}
    (hcan : isCanonicalSym sym = true) (hI : Instance.ofSymbol sym = .ok inst) :
    (inst.name.toList.take 15 == "ContainerPrim::".toList) = false := by
  simp only [isCanonicalSym, hI, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  exact hcan.2

theorem isCanonicalSym_of_head_ne_dollar {sym : String} (h : sym.toList.head? ≠ some '$')
    (hcp : (sym.toList.take 15 == "ContainerPrim::".toList) = false) :
    isCanonicalSym sym = true := by
  unfold isCanonicalSym Instance.ofSymbol
  cases hl : sym.toList with
  | nil =>
    simp only [List.isEmpty_nil, bne_self_eq_false, Bool.and_false, Bool.not_false,
      Bool.true_and, hcp]
  | cons c cs =>
    rw [hl] at h
    have hne : c ≠ '$' := fun hc => h (by simp [hc])
    simp only [hne, ↓reduceIte, List.isEmpty_nil, bne_self_eq_false, Bool.and_false,
      Bool.not_false, Bool.true_and, hcp]

omit [DecidableEq F] in
private theorem exprArmsCallsOk_of_mem {p : String → Bool}
    {arms : List (Pat × Expr)} {pat : Pat} {b : Expr}
    (hok : CompressionIntrinsicsProof.exprArmsCallsOk [] p
      (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = true)
    (hmem : (pat, b) ∈ arms) :
    CompressionIntrinsicsProof.exprCallsOk [] p (qualifyExprF F b) = true := by
  induction arms with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, CompressionIntrinsicsProof.exprArmsCallsOk, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hok.1
    · exact ih hok.2 htl

/-- **Non-Vacuous Opaque Container World Bridge (`S5-12`)**:
drops ALL three unsound/unnecessary assumptions from `ContainerPrimLink.OpaqueContainerWorldBridge`:
- NO `ptrEq_backward` (false for opaque containers; `exprOpaqueSafe` rejects `.builtin .ptrEq`),
- NO `rel_pf_eq` (unneeded; `exprOpaqueSafe` rejects unguarded `.load`, eliminating `opaqueVal`),
- NO `rel_copy` (unneeded; no unboxed opaque value is ever stored),
and uses typed prepare transfer on `nonbound_safe` so real `Aiur.Generic.Source F` worlds inhabit it. -/
structure OpaqueContainerWorldBridgeSafe (prog : Aiur.Generic.Program Nat)
    (specs : List OpaqueContainerSpec) (boundNames : List String)
    (wOpt wOrig : World F)
    (rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop) : Prop where
  specs_nodup : (specs.map (·.enumName)).Nodup
  specs_no_colon : ∀ s ∈ specs, hasDoubleColon s.enumName.toList = false
  specs_target_nodup : (specs.map (·.targetCoreEnum)).Nodup
  rel_mono : ∀ s hs h1 h1' h2 h2' v1 v2,
    Heap.Extends h1 h1' → Heap.Extends h2 h2' →
    rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2
  rel_empty : ∀ s hs hOpt hOpt' hOrig pOpt,
    EvalFn wOpt s.emptyCallSym [] hOpt pOpt hOpt' →
    ∃ aOpt vOpt,
      pOpt = .ptr s.targetCoreTy aOpt ∧
      hOpt'[aOpt]? = some vOpt ∧
      vOpt.type = s.targetCoreTy ∧
      rel s hs hOpt' (hOrig ++ [.construct (qualified s.enumName) s.emptyCtor []])
        pOpt (.ptr (.enum (qualified s.enumName)) hOrig.length)
  hint_typed : ∀ t (w : Constant F), tyOpaqueSafeForHint specs t = true →
    wOpt.typed (qualifyTy t).toCore w = true →
    wOrig.typed (qualifyTy t).toCore w = true ∧
    ∀ h1 h2, OpaqueValRelSafe specs rel h1 h2 w.toValue w.toValue
  nonbound_safe : ∀ f ∈ prog.functions, ¬ boundNames.contains f.name →
    hasDoubleColon f.name.toList = false ∧
    isPlainExpr f.body = true ∧
    exprOpaqueSafe specs f.body = true ∧
    CompressionIntrinsicsProof.exprCallsOk [] isCanonicalSym (qualifyExprF F f.body) = true ∧
    WorldHasFn wOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (rewriteOpaqueFn specs f).body) ∧
    (∀ argsOpt argsOrig hOpt hOrig resOpt,
      wOpt.prepare (qualified f.name) argsOpt = .ok resOpt →
      List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) argsOpt argsOrig →
      wOrig.prepare (qualified f.name) argsOrig =
        .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body))
  bound_backward : ∀ f ∈ prog.functions, boundNames.contains f.name →
    ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
      List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) argsOpt argsOrig →
      EvalFn wOpt (qualified f.name) argsOpt hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
        OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig
  ext_backward : ∀ sym, (∀ f ∈ prog.functions, qualified f.name ≠ sym) →
    isCanonicalSym sym = true →
    ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
      List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) argsOpt argsOrig →
      EvalFn wOpt sym argsOpt hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig sym argsOrig hOrig rOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
        OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig

private theorem evalBuiltin_rewriteOpaqueSafe_backward
    {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {op : Aiur.Generic.Builtin} (hnePtrEq : op ≠ .ptrEq)
    {vsOpt vsOrig : List (SourceValue F)} {hOpt1 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hvs : List.Forall₂ (OpaqueValRelSafe specs rel hOpt1 hOrig1) vsOpt vsOrig)
    (happ : Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
      (fun t => (Aiur.Generic.Builtin.ascribe t).apply vsOpt = .ok rOpt)
      (fun l => (Aiur.Generic.Builtin.debug l).apply vsOpt = .ok rOpt)
      (fun a => (Aiur.Generic.Builtin.assertEq a).apply vsOpt = .ok rOpt)
      (Aiur.Generic.Builtin.ptrEqEval hOpt1 vsOpt rOpt)
      op) :
    ∃ rOrig,
      Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply vsOrig = .ok rOrig)
        (fun l => (Aiur.Generic.Builtin.debug l).apply vsOrig = .ok rOrig)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply vsOrig = .ok rOrig)
        (Aiur.Generic.Builtin.ptrEqEval hOrig1 vsOrig rOrig)
        op ∧
      OpaqueValRelSafe specs rel hOpt1 hOrig1 rOpt rOrig := by
  cases op with
  | ptrEq => exact absurd rfl hnePtrEq
  | ascribe t =>
    simp only [Aiur.Generic.Builtin.apply] at happ
    cases hvs with
    | nil => cases happ
    | @cons _ v1Orig _ _ hv1 hrest =>
      cases hrest with
      | nil =>
        simp only [Except.ok.injEq] at happ; subst happ
        exact ⟨v1Orig, by simp [Aiur.Generic.Builtin.apply], hv1⟩
      | cons _ _ => cases happ
  | debug l =>
    simp only [Aiur.Generic.Builtin.apply, Except.ok.injEq] at happ
    subst happ
    exact ⟨.tuple [], by simp [Aiur.Generic.Builtin.apply], .tuple rfl (fun _ hi => nomatch hi)⟩
  | assertEq a =>
    simp only [Aiur.Generic.Builtin.apply] at happ
    cases hvs with
    | nil => cases happ
    | @cons _ v1Orig _ _ hv1 hrest1 =>
      cases hrest1 with
      | nil => cases happ
      | @cons _ v2Orig _ _ hv2 hrest2 =>
        cases hrest2 with
        | cons _ _ => cases happ
        | nil =>
          obtain ⟨hpf1Opt, heqOpt, rfl⟩ := evalAssertEq_ok.mp happ
          subst heqOpt
          obtain ⟨_, hpf2, heqOrig⟩ := OpaqueValRelSafe.pointerFree_eq hv1 hv2 hpf1Opt
          have happOrig : (Aiur.Generic.Builtin.assertEq a).apply (F := F) [v1Orig, v2Orig] = .ok (.tuple []) := by
            simp [Aiur.Generic.Builtin.apply, evalAssertEq_ok, hpf2, heqOrig]
          exact ⟨.tuple [], happOrig, .tuple rfl (fun _ hi => nomatch hi)⟩

private theorem evalStoreEmpty_rewriteOpaqueSafe_backward {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridgeSafe prog specs boundNames wOpt wOrig rel)
    {depth : Nat} {locOpt locOrig : Environment F Nat}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    {s : OpaqueContainerSpec} (hsMem : s ∈ specs)
    (ev : EvalExprN wOpt depth [] locOpt (qualifyExprF F s.emptyCallExpr) hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalExpr wOrig [] locOrig
        (qualifyExprF F (.store (.construct s.enumName (some []) s.emptyCtor []))) hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig := by
  have hSym : instanceName [] (match s.kind with
        | .radixMap => qualifyName "ContainerPrim::addr_empty"
        | .idx16Table => qualifyName "ContainerPrim::idx16_empty")
      (some [qualifyTy s.valTy]) = s.emptyCallSym := by
    cases hk : s.kind
    · have hq : qualifyName "ContainerPrim::addr_empty" = "ContainerPrim::addr_empty" := by decide
      simp [OpaqueContainerSpec.emptyCallSym, hk, hq, instanceName, ContainerPrimSpec.genericFnSym]
    · have hq : qualifyName "ContainerPrim::idx16_empty" = "ContainerPrim::idx16_empty" := by decide
      simp [OpaqueContainerSpec.emptyCallSym, hk, hq, instanceName, ContainerPrimSpec.genericFnSym]
  have hCal : EvalFn wOpt s.emptyCallSym [] hOpt rOpt hOpt' := by
    cases hk : s.kind
    · simp only [OpaqueContainerSpec.emptyCallExpr, hk, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, Option.map_some, List.map] at ev
      cases ev with
      | call _ ea cal => cases ea; rw [hk] at hSym; rw [hSym] at cal; exact cal.toEvalFn
    · simp only [OpaqueContainerSpec.emptyCallExpr, hk, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, Option.map_some, List.map] at ev
      cases ev with
      | call _ ea cal => cases ea; rw [hk] at hSym; rw [hSym] at cal; exact cal.toEvalFn
  obtain ⟨aOpt, vOpt, rfl, hOptAt, hOptTy, hrelE⟩ :=
    hBridge.rel_empty s hsMem hOpt hOpt' hOrig rOpt hCal
  have hqNm := qualifyName_eq_of_no_colon (hBridge.specs_no_colon s hsMem)
  have hInstOrig : instanceName [] (qualifyName s.enumName) (some []) = qualified s.enumName := by
    simp [hqNm, instanceName, Instance.symbol]
  let cellOrig : SourceValue F := .construct (qualified s.enumName) s.emptyCtor []
  have evOrig : EvalExpr wOrig [] locOrig
      (qualifyExprF F (.store (.construct s.enumName (some []) s.emptyCtor [])))
      hOrig (.ptr (.enum (qualified s.enumName)) hOrig.length) (hOrig ++ [cellOrig]) := by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map]
    have hst := EvalExpr.store (EvalExpr.construct (world := wOrig) (types := []) (locals := locOrig)
      (name := qualifyName s.enumName) (args := some []) (ctor := s.emptyCtor)
      (before := hOrig) EvalArgs.nil)
    rw [hInstOrig] at hst
    simpa only [Value.type] using hst
  exact ⟨.ptr (.enum (qualified s.enumName)) hOrig.length, hOrig ++ [cellOrig], evOrig,
    hCal.heap_extends, Heap.Extends.snoc hOrig cellOrig,
    .opaquePtr s hsMem (vOrig := cellOrig) hOptAt (by simp) hOptTy
      (by simp only [cellOrig, Value.type]) hrelE⟩

private theorem evalExprN_rewriteOpaqueSafe_backward_aux {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridgeSafe prog specs boundNames wOpt wOrig rel)
    (depth : Nat)
    (ihCall : ∀ (d' : Nat), d' < depth → ∀ (f : Fn), f ∈ prog.functions →
      ¬ boundNames.contains f.name →
      ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
        List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) argsOpt argsOrig →
        EvalFnN wOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig) :
    ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
      exprOpaqueSafe specs e = true →
      CompressionIntrinsicsProof.exprCallsOk [] isCanonicalSym (qualifyExprF F e) = true →
      ∀ {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
        {rOpt : SourceValue F} {hOpt' : Heap F},
        EnvOpaqueRelSafe specs rel hOpt hOrig locOpt locOrig →
        EvalExprN wOpt depth [] locOpt (qualifyExprF F (rewriteOpaqueExpr specs e)) hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalExpr wOrig [] locOrig (qualifyExprF F e) hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    have ihE : ∀ (e' : Expr), sizeOf e' < sz →
        exprOpaqueSafe specs e' = true →
        CompressionIntrinsicsProof.exprCallsOk [] isCanonicalSym (qualifyExprF F e') = true →
        ∀ {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {rOpt : SourceValue F} {hOpt' : Heap F},
          EnvOpaqueRelSafe specs rel hOpt hOrig locOpt locOrig →
          EvalExprN wOpt depth [] locOpt (qualifyExprF F (rewriteOpaqueExpr specs e')) hOpt rOpt hOpt' →
          ∃ rOrig hOrig',
            EvalExpr wOrig [] locOrig (qualifyExprF F e') hOrig rOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
            OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig :=
      fun e' hlt => ih (sizeOf e') hlt e' (Nat.le_refl _)
    have ihArgs : ∀ (xs : List Expr), sizeOf xs < sz →
        exprOpaqueSafeList specs xs = true →
        CompressionIntrinsicsProof.exprListCallsOk [] isCanonicalSym (xs.map (qualifyExprF F)) = true →
        ∀ {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          EnvOpaqueRelSafe specs rel hOpt hOrig locOpt locOrig →
          EvalArgsN wOpt depth [] locOpt ((rewriteOpaqueExprList specs xs).map (qualifyExprF F)) hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgs wOrig [] locOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (OpaqueValRelSafe specs rel hOpt' hOrig') vsOpt vsOrig := by
      intro xs
      induction xs with
      | nil =>
        intro _ _ _ _ _ _ hOrig _ _ _ ea
        cases ea; exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil⟩
      | cons x xs ihxs =>
        intro hlt hsafe hcan _ _ _ _ _ _ hEnv ea
        simp only [exprOpaqueSafeList, Bool.and_eq_true] at hsafe
        simp only [List.map_cons, CompressionIntrinsicsProof.exprListCallsOk, Bool.and_eq_true] at hcan
        cases ea with
        | cons evHd eaTl =>
          obtain ⟨vOrig, hOrig1, evHdOrig, extOpt1, extOrig1, hvRel⟩ :=
            ihE x (by simp only [List.cons.sizeOf_spec] at hlt; omega) hsafe.1 hcan.1 hEnv evHd
          have hEnv1 := envOpaqueRelSafe_mono hBridge.rel_mono extOpt1 extOrig1 hEnv
          obtain ⟨vsOrig, hOrig2, eaTlOrig, extOpt2, extOrig2, hvsRel⟩ :=
            ihxs (by simp only [List.cons.sizeOf_spec] at hlt; omega) hsafe.2 hcan.2 hEnv1 eaTl
          exact ⟨vOrig :: vsOrig, hOrig2, .cons evHdOrig eaTlOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2,
            .cons (hvRel.mono hBridge.rel_mono extOpt2 extOrig2) hvsRel⟩
    intro e hsz hsafe hcan _ _ _ hOrig rOpt hOpt' hEnv ev
    cases e with
    | literal n =>
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev
      exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _, .field _⟩
    | var x =>
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | var hfound =>
        obtain ⟨vOrig, hfOrig, hval⟩ := envOpaqueRelSafe_find? hEnv hfound
        exact ⟨vOrig, hOrig, .var hfOrig, Heap.Extends.refl _, Heap.Extends.refl _, hval⟩
    | neg e =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | neg ev1 hop =>
        obtain ⟨vOrig, hOrig1, evOrig, ext1, ext2, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.neg.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ev1
        cases hval with
        | field x =>
          simp only [evalNeg, Except.ok.injEq] at hop; subst hop
          exact ⟨.field (-x), hOrig1, .neg evOrig rfl, ext1, ext2, .field (-x)⟩
        | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [evalNeg] at hop
    | binary op l r =>
      simp only [exprOpaqueSafe, Bool.and_eq_true] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk,
        Bool.and_eq_true] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | binary evL evR hop =>
        obtain ⟨xOrig, hOrig1, evLOrig, extOpt1, extOrig1, hx⟩ :=
          ihE l (by simp only [Aiur.Generic.Expr.binary.sizeOf_spec] at hsz; omega) hsafe.1 hcan.1 hEnv evL
        have hEnv1 := envOpaqueRelSafe_mono hBridge.rel_mono extOpt1 extOrig1 hEnv
        obtain ⟨yOrig, hOrig2, evROrig, extOpt2, extOrig2, hy⟩ :=
          ihE r (by simp only [Aiur.Generic.Expr.binary.sizeOf_spec] at hsz; omega) hsafe.2 hcan.2 hEnv1 evR
        have hx' := hx.mono hBridge.rel_mono extOpt2 extOrig2
        cases hx' with
        | field xv =>
          cases hy with
          | field yv =>
            have hopField : ∃ rv : F, rOpt = .field rv := by
              cases op <;> simp only [evalBinOp, Except.ok.injEq] at hop
              · exact ⟨_, hop.symm⟩
              · exact ⟨_, hop.symm⟩
              · exact ⟨_, hop.symm⟩
              · split at hop
                · cases hop
                · injection hop with hEq; exact ⟨_, hEq.symm⟩
            obtain ⟨rv, rfl⟩ := hopField
            exact ⟨.field rv, hOrig2, .binary evLOrig evROrig hop,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field rv⟩
          | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
            simp [evalBinOp] at hop
        | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [evalBinOp] at hop
    | tuple xs =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
        CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
      cases ev with
      | tuple ea =>
        obtain ⟨vsOrig, hOrig', eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.tuple.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ea
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp hvs
        exact ⟨.tuple vsOrig, hOrig', .tuple eaOrig, extOpt, extOrig, .tuple hlen hall⟩
    | array xs =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
        CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
      cases ev with
      | array ea =>
        obtain ⟨vsOrig, hOrig', eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.array.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ea
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp hvs
        exact ⟨.tuple vsOrig, hOrig', .array eaOrig, extOpt, extOrig, .tuple hlen hall⟩
    | «repeat» e n =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | «repeat» ev1 =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp at hsz; omega) hsafe hcan hEnv ev1
        refine ⟨.tuple (List.replicate n vOrig), hOrig1, .«repeat» evOrig, extOpt, extOrig,
          .tuple (by simp) (fun i hi => ?_)⟩
        simp only [List.getElem_replicate]
        exact hval
    | index e i =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | index ev1 hp =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.index.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ev1
        cases hval with
        | @tuple vs1 vs2 hlen hvs =>
          simp only [projectValue] at hp
          cases hg : vs1[i]? with
          | none => rw [hg] at hp; cases hp
          | some x =>
            rw [hg] at hp
            simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp
            have hi : i < vs1.length := (List.getElem?_eq_some_iff.mp hg).1
            have hx : vs1[i] = x := (List.getElem?_eq_some_iff.mp hg).2
            have hpOrig : projectValue (.tuple vs2) i = .ok (vs2[i]'(hlen ▸ hi)) := by
              simp [projectValue, List.getElem?_eq_getElem (hlen ▸ hi)]
            exact ⟨vs2[i]'(hlen ▸ hi), hOrig1, .index evOrig hpOrig, extOpt, extOrig, hx ▸ hvs i hi⟩
        | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [projectValue] at hp
    | project e i =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | project ev1 hp =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.project.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ev1
        cases hval with
        | @tuple vs1 vs2 hlen hvs =>
          simp only [projectValue] at hp
          cases hg : vs1[i]? with
          | none => rw [hg] at hp; cases hp
          | some x =>
            rw [hg] at hp
            simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp
            have hi : i < vs1.length := (List.getElem?_eq_some_iff.mp hg).1
            have hx : vs1[i] = x := (List.getElem?_eq_some_iff.mp hg).2
            have hpOrig : projectValue (.tuple vs2) i = .ok (vs2[i]'(hlen ▸ hi)) := by
              simp [projectValue, List.getElem?_eq_getElem (hlen ▸ hi)]
            exact ⟨vs2[i]'(hlen ▸ hi), hOrig1, .project evOrig hpOrig, extOpt, extOrig, hx ▸ hvs i hi⟩
        | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [projectValue] at hp
    | slice e a b =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | slice ev1 hsl =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.slice.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ev1
        cases hval with
        | @tuple vs1 vs2 hlen hvs =>
          simp only [sliceValue] at hsl
          split at hsl
          · cases hsl
          · next hle =>
            simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hsl; subst hsl
            have hle2 : ¬ (b.getD vs2.length < a || vs2.length < b.getD vs2.length) := by
              simpa [hlen] using hle
            have hslOrig : sliceValue (.tuple vs2) a b =
                .ok (.tuple ((vs2.drop a).take (b.getD vs2.length - a))) := by
              simp [sliceValue, hle2]
            have hSubLen : ((vs1.drop a).take (b.getD vs1.length - a)).length =
                ((vs2.drop a).take (b.getD vs2.length - a)).length := by simp [hlen]
            refine ⟨.tuple ((vs2.drop a).take (b.getD vs2.length - a)), hOrig1,
              .slice evOrig hslOrig, extOpt, extOrig, .tuple hSubLen (fun k hk => ?_)⟩
            simp only [List.length_take, List.length_drop, Nat.lt_min] at hk
            have hak : a + k < vs1.length := by omega
            simp only [List.getElem_take, List.getElem_drop]
            exact hvs (a + k) hak
        | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [sliceValue] at hsl
    | construct nm targs ctor xs =>
      simp only [exprOpaqueSafe, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
        CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
      cases ev with
      | construct ea =>
        obtain ⟨vsOrig, hOrig', eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.construct.sizeOf_spec] at hsz; omega) hsafe.2 hcan hEnv ea
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp hvs
        have hNotOp : ∀ s ∈ specs,
            instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy)) ≠ qualified s.enumName ∧
            instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy)) ≠ s.targetCoreEnum := by
          cases targs with
          | none =>
            have h := constructorName_not_opaque (specs := specs) (targs := []) hsafe.1
            intro s hs
            simpa [instanceName, constructorName, qualifyTy, Generic.Ty.toCore,
              Aiur.Generic.Ty.subst_nil, Function.comp_def] using h s hs
          | some ts =>
            have h := constructorName_not_opaque (specs := specs) (targs := ts) hsafe.1
            intro s hs
            simpa [instanceName, constructorName, qualifyTy, Generic.Ty.toCore,
              Aiur.Generic.Ty.subst_nil, Function.comp_def] using h s hs
        exact ⟨.construct _ ctor vsOrig, hOrig', .construct eaOrig, extOpt, extOrig,
          .construct (fun s hs => (hNotOp s hs).1) (fun s hs => (hNotOp s hs).2) hlen hall⟩
    | store e =>
      by_cases hEmpty : ∃ nm targs ctor xs s, e = .construct nm targs ctor xs ∧
          specs.find? (·.enumName == nm) = some s
      · obtain ⟨nm, targs, ctor, xs, s, rfl, hfind⟩ := hEmpty
        unfold exprOpaqueSafe at hsafe
        rw [hfind] at hsafe
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hsafe
        rcases hsafe with ⟨⟨rfl, rfl⟩, rfl⟩
        have hsMem : s ∈ specs := List.mem_of_find?_eq_some hfind
        have hsNm : s.enumName = nm := by
          have := List.find?_some hfind; simpa [beq_iff_eq] using this
        subst hsNm
        unfold rewriteOpaqueExpr at ev
        rw [hfind] at ev
        simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at ev
        exact evalStoreEmpty_rewriteOpaqueSafe_backward hBridge hsMem ev
      · have hne : ∀ nm targs ctor xs s, e = .construct nm targs ctor xs →
            specs.find? (·.enumName == nm) = some s → False :=
          fun nm targs ctor xs s h1 h2 => hEmpty ⟨nm, targs, ctor, xs, s, h1, h2⟩
        obtain ⟨hRew, hSafeEq⟩ := rewriteOpaqueExpr_store_of_not_empty hne
        rw [hSafeEq] at hsafe
        rw [hRew] at ev
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        cases ev with
        | store ev1 =>
          obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
            ihE e (by simp only [Aiur.Generic.Expr.store.sizeOf_spec] at hsz; omega) hsafe hcan hEnv ev1
          refine ⟨_, _, .store evOrig, extOpt.trans (Heap.Extends.snoc _ _),
            extOrig.trans (Heap.Extends.snoc hOrig1 vOrig),
            store_opaqueValRelSafe hBridge.specs_nodup hBridge.rel_mono hval⟩
    | load _ =>
      simp [exprOpaqueSafe] at hsafe
    | hint t e ch =>
      simp only [exprOpaqueSafe, Bool.and_eq_true] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | hint evK hty =>
        obtain ⟨_, hOrig1, evOrig, extOpt, extOrig, _⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.hint.sizeOf_spec] at hsz; omega) hsafe.2 hcan hEnv evK
        simp only [Aiur.Generic.Ty.subst_nil] at hty
        have ⟨htyOrig, hConstRel⟩ := hBridge.hint_typed t _ hsafe.1 hty
        exact ⟨_, hOrig1, .hint evOrig (by simpa only [Aiur.Generic.Ty.subst_nil] using htyOrig),
          extOpt, extOrig, hConstRel hOpt' hOrig1⟩
    | builtin op xs =>
      have hnePtrEq : op ≠ .ptrEq := by
        intro heq; subst heq; simp [exprOpaqueSafe] at hsafe
      have hSafeList : exprOpaqueSafeList specs xs = true := by
        cases op <;> simp [exprOpaqueSafe] at hsafe <;> exact hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
        CompressionIntrinsicsProof.exprCallsOk] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
      cases ev with
      | builtin ea happ =>
        obtain ⟨vsOrig, hOrig1, eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.builtin.sizeOf_spec] at hsz; omega) hSafeList hcan hEnv ea
        obtain ⟨rOrig, happOrig, hrRel⟩ := evalBuiltin_rewriteOpaqueSafe_backward hnePtrEq hvs happ
        exact ⟨rOrig, hOrig1, .builtin eaOrig happOrig, extOpt, extOrig, hrRel⟩
    | letValue p val body =>
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, CompressionIntrinsicsProof.exprCallsOk,
        Bool.and_eq_true] at hcan
      rcases exprOpaqueSafe_letValue_inv hsafe with
        ⟨hpSafe, hValSafe, hBodySafe⟩ | ⟨x, e, arms, rfl, rfl, rfl, heSafe, hLoadArms⟩
      · simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        cases ev with
        | letValue evVal hm evBody =>
          obtain ⟨vOrig, hOrig1, evValOrig, extOpt1, extOrig1, hvRel⟩ :=
            ihE val (by simp only [Aiur.Generic.Expr.letValue.sizeOf_spec] at hsz; omega) hValSafe hcan.1 hEnv evVal
          obtain ⟨bsOrig, hmOrig, hBsRel⟩ :=
            matchPattern_opaqueSafe_backward (wOrig := wOrig) p hpSafe hvRel hm
          have hEnv1 := envOpaqueRelSafe_append hBsRel
            (envOpaqueRelSafe_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
          obtain ⟨rOrig, hOrig2, evBodyOrig, extOpt2, extOrig2, hrRel⟩ :=
            ihE body (by simp only [Aiur.Generic.Expr.letValue.sizeOf_spec] at hsz; omega) hBodySafe hcan.2 hEnv1 evBody
          exact ⟨rOrig, hOrig2, .letValue evValOrig hmOrig evBodyOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
      · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF,
          CompressionIntrinsicsProof.exprCallsOk, Bool.and_eq_true] at hcan
        simp only [rewriteOpaqueExpr, qualifyExprF, qualifyPatF, qualifyExpr, Aiur.Generic.Expr.map,
          map_qualifyArmsF] at ev ⊢
        cases ev with
        | letValue evVal hm evBody =>
          cases evVal with
          | load evPtr hld =>
            obtain ⟨pOrig, hOrig1, evPtrOrig, extOpt1, extOrig1, hpRel⟩ :=
              ihE e (by
                simp only [Aiur.Generic.Expr.letValue.sizeOf_spec,
                  Aiur.Generic.Expr.load.sizeOf_spec] at hsz; omega) heSafe hcan.1 hEnv evPtr
            simp only [qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            cases evBody with
            | matchValue evVar hsel evArm =>
              cases evVar with
              | var hfind =>
                simp only [List.cons_append, List.find?_cons, beq_self_eq_true,
                  Option.some.injEq, Prod.mk.injEq] at hfind
                obtain ⟨_, rfl⟩ := hfind
                cases hpRel with
                | @ptr _ tyOrig1 _ aOrig1 _ vOrig1 _ hOptAt hOrigAt hOptTy hOrigTy hv =>
                  obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
                  have hldOrig : loadValue hOrig1 (.ptr tyOrig1 aOrig1) = .ok vOrig1 := by
                    simp [loadValue, hOrigAt, hOrigTy]
                  have hArmsSafe := exprOpaqueSafeArms_of_loadArms hLoadArms
                  obtain ⟨pArm, b, bsOrig, hMemArm, hszArm, hbSafe, rfl, hselOrig, hBsRel⟩ :=
                    selectArm_opaqueSafe_backward (wOrig := wOrig) hv hArmsSafe hsel
                  have hbCan := exprArmsCallsOk_of_mem hcan.2.2 hMemArm
                  have hPair := (fun {v1} (h1 : OpaqueValRelSafe specs rel _ hOrig1 v1 vOrig1) =>
                    (⟨rfl, h1⟩ : (x, v1).1 = (x, vOrig1).1 ∧
                      OpaqueValRelSafe specs rel _ hOrig1 (x, v1).2 (x, vOrig1).2)) hv
                  have hEnv1 : EnvOpaqueRelSafe specs rel _ hOrig1 _ _ :=
                    List.Forall₂.cons hPair
                      (envOpaqueRelSafe_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
                  have hEnv2 := envOpaqueRelSafe_append hBsRel hEnv1
                  obtain ⟨rOrig, hOrig2, evArmOrig, extOpt2, extOrig2, hrRel⟩ :=
                    ihE b (by
                      simp only [Aiur.Generic.Expr.letValue.sizeOf_spec,
                        Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hbSafe hbCan hEnv2 evArm
                  have hmOrig : wOrig.matchPattern [] hOrig1 (qualifyPatF F (.bind x)) vOrig1 =
                      .ok (some [(x, vOrig1)]) := by
                    simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith]
                  exact ⟨rOrig, hOrig2,
                    .letValue (.load evPtrOrig hldOrig) hmOrig
                      (.matchValue (.var (by simp)) hselOrig evArmOrig),
                    extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
                | @opaquePtr s hs _ _ _ _ hOptAt _ hOptTy _ _ =>
                  obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
                  exact False.elim (selectArm_loadArms_opaque_false hs hOptTy hLoadArms hsel)
                | field _ | tuple _ _ | construct _ _ _ _ => simp [loadValue] at hld
    | matchValue scrut arms =>
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF,
        CompressionIntrinsicsProof.exprCallsOk, Bool.and_eq_true] at hcan
      rcases exprOpaqueSafe_matchValue_inv hsafe with
        ⟨hScrSafe, hArmsSafe⟩ | ⟨e, rfl, heSafe, hLoadArms⟩
      · simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
        cases ev with
        | matchValue evScr hsel evArm =>
          obtain ⟨vOrig, hOrig1, evScrOrig, extOpt1, extOrig1, hvRel⟩ :=
            ihE scrut (by simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hScrSafe hcan.1 hEnv evScr
          obtain ⟨pArm, b, bsOrig, hMemArm, hszArm, hbSafe, rfl, hselOrig, hBsRel⟩ :=
            selectArm_opaqueSafe_backward (wOrig := wOrig) hvRel hArmsSafe hsel
          have hbCan := exprArmsCallsOk_of_mem hcan.2 hMemArm
          have hEnv1 := envOpaqueRelSafe_append hBsRel
            (envOpaqueRelSafe_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
          obtain ⟨rOrig, hOrig2, evArmOrig, extOpt2, extOrig2, hrRel⟩ :=
            ihE b (by simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hbSafe hbCan hEnv1 evArm
          exact ⟨rOrig, hOrig2, .matchValue evScrOrig hselOrig evArmOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
      · simp only [qualifyExpr, Aiur.Generic.Expr.map,
          CompressionIntrinsicsProof.exprCallsOk] at hcan
        simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
        cases ev with
        | matchValue evScr hsel evArm =>
          cases evScr with
          | load evPtr hld =>
            obtain ⟨pOrig, hOrig1, evPtrOrig, extOpt1, extOrig1, hpRel⟩ :=
              ihE e (by
                simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec,
                  Aiur.Generic.Expr.load.sizeOf_spec] at hsz; omega) heSafe hcan.1 hEnv evPtr
            cases hpRel with
            | @ptr _ tyOrig1 _ aOrig1 _ vOrig1 _ hOptAt hOrigAt hOptTy hOrigTy hv =>
              obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
              have hldOrig : loadValue hOrig1 (.ptr tyOrig1 aOrig1) = .ok vOrig1 := by
                simp [loadValue, hOrigAt, hOrigTy]
              have hArmsSafe := exprOpaqueSafeArms_of_loadArms hLoadArms
              obtain ⟨pArm, b, bsOrig, hMemArm, hszArm, hbSafe, rfl, hselOrig, hBsRel⟩ :=
                selectArm_opaqueSafe_backward (wOrig := wOrig) hv hArmsSafe hsel
              have hbCan := exprArmsCallsOk_of_mem hcan.2 hMemArm
              have hEnv1 := envOpaqueRelSafe_append hBsRel
                (envOpaqueRelSafe_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
              obtain ⟨rOrig, hOrig2, evArmOrig, extOpt2, extOrig2, hrRel⟩ :=
                ihE b (by simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hbSafe hbCan hEnv1 evArm
              exact ⟨rOrig, hOrig2, .matchValue (.load evPtrOrig hldOrig) hselOrig evArmOrig,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
            | @opaquePtr s hs _ _ _ _ hOptAt _ hOptTy _ _ =>
              obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
              exact False.elim (selectArm_loadArms_opaque_false hs hOptTy hLoadArms hsel)
            | field _ | tuple _ _ | construct _ _ _ _ => simp [loadValue] at hld
    | call nm targs xs =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
        CompressionIntrinsicsProof.exprCallsOk, Bool.and_eq_true] at hcan
      simp only [rewriteOpaqueExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
      cases ev with
      | call hlt ea cal =>
        obtain ⟨vsOrig, hOrig1, eaOrig, extOpt1, extOrig1, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.call.sizeOf_spec] at hsz; omega) hsafe hcan.2 hEnv ea
        set sym := instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy))
        cases hfind : prog.functions.find? (fun f => qualified f.name == sym) with
        | some f =>
          have hfMem : f ∈ prog.functions := List.mem_of_find?_eq_some hfind
          have hfSym : qualified f.name = sym := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          rw [← hfSym] at cal
          by_cases hb : boundNames.contains f.name
          · obtain ⟨rOrig, hOrig2, calOrig, extOpt2, extOrig2, hrRel⟩ :=
              hBridge.bound_backward f hfMem hb _ vsOrig _ hOrig1 rOpt hOpt' hvs cal.toEvalFn
            rw [hfSym] at calOrig
            exact ⟨rOrig, hOrig2, .call eaOrig calOrig,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
          · obtain ⟨rOrig, hOrig2, calOrig, extOpt2, extOrig2, hrRel⟩ :=
              ihCall _ hlt f hfMem hb _ vsOrig _ hOrig1 rOpt hOpt' hvs cal
            rw [hfSym] at calOrig
            exact ⟨rOrig, hOrig2, .call eaOrig calOrig,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
        | none =>
          have hNotProg : ∀ f ∈ prog.functions, qualified f.name ≠ sym := by
            intro f hf heq
            have hfalse := List.find?_eq_none.mp hfind f hf
            simp [heq] at hfalse
          obtain ⟨rOrig, hOrig2, calOrig, extOpt2, extOrig2, hrRel⟩ :=
            hBridge.ext_backward sym hNotProg hcan.1 _ vsOrig _ hOrig1 rOpt hOpt' hvs cal.toEvalFn
          exact ⟨rOrig, hOrig2, .call eaOrig calOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
    | constructAs _ _ _ _ | record _ _ | update _ _ | member _ _ | global _ _ | control _ _ =>
      simp [exprOpaqueSafe] at hsafe

/-- **Whole-Program Backward Simulation for `OpaqueContainerWorldBridgeSafe` (`S5-12`)**:
proves backward simulation for `rewriteContainerTypesProgram` without `ptrEq_backward`,
`rel_pf_eq`, or `rel_copy`. -/
theorem rewriteContainerTypesProgram_safe_backward {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridgeSafe prog specs boundNames wOpt wOrig rel)
    {f : Fn} (hf : f ∈ prog.functions)
    {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) argsOpt argsOrig)
    (ev : EvalFn wOpt (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig := by
  have hMain : ∀ (depth : Nat) (g : Fn), g ∈ prog.functions → ¬ boundNames.contains g.name →
      ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
        List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig) argsOpt argsOrig →
        EvalFnN wOpt depth (qualified g.name) argsOpt hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalFn wOrig (qualified g.name) argsOrig hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRelSafe specs rel hOpt' hOrig' rOpt rOrig := by
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ih =>
      intro g hg hnb argsOpt argsOrig hOpt hOrig rOpt hOpt' hArgs evN
      obtain ⟨_, hPlain, hSafe, hCan, hOptHas, hOrigPrep⟩ := hBridge.nonbound_safe g hg hnb
      have hPlainOpt : isPlainExpr (qualifyExprF F (rewriteOpaqueFn specs g).body) = true := by
        rw [isPlainExpr_qualifyExprF]
        exact rewriteOpaqueExpr_plain specs g.body hPlain
      cases evN with
      | intro hprepOpt evBody =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas argsOpt _ _ _ hprepOpt
        have hEnv : EnvOpaqueRelSafe specs rel hOpt hOrig
            ((g.params.map Prod.fst).zip argsOpt) ((g.params.map Prod.fst).zip argsOrig) :=
          envOpaqueRelSafe_zip hArgs
        obtain ⟨rOrig, hOrig', evBodyOrig, extOpt, extOrig, hrRel⟩ :=
          evalExprN_rewriteOpaqueSafe_backward_aux hBridge depth ih (sizeOf g.body) g.body
            (Nat.le_refl _) hSafe hCan hEnv evBody
        exact ⟨rOrig, hOrig', .intro (hOrigPrep argsOpt argsOrig hOpt hOrig _ hprepOpt hArgs) evBodyOrig,
          extOpt, extOrig, hrRel⟩
      | returned hprepOpt evExit =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas argsOpt _ _ _ hprepOpt
        exact False.elim (no_evalExit_of_plain hPlainOpt evExit.toEvalExit)
  by_cases hb : boundNames.contains f.name
  · exact hBridge.bound_backward f hf hb argsOpt argsOrig hOpt hOrig rOpt hOpt' hRelArgs ev
  · obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    exact hMain depth f hf hb argsOpt argsOrig hOpt hOrig rOpt hOpt' hRelArgs evN

/-- **Public field-in/field-out specialization of `rewriteContainerTypesProgram_safe_backward`**. -/
theorem rewriteContainerTypesProgram_safe_backward_fields {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridgeSafe prog specs boundNames wOpt wOrig rel)
    {f : Fn} (hf : f ∈ prog.functions)
    {xs : List F} {hOpt hOrig : Heap F} {y : F} {hOpt' : Heap F}
    (ev : EvalFn wOpt (qualified f.name) (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig',
      EvalFn wOrig (qualified f.name) (xs.map Value.field) hOrig (.field y) hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' := by
  have hArgs : ∀ (ys : List F),
      List.Forall₂ (OpaqueValRelSafe specs rel hOpt hOrig)
        (ys.map Value.field) (ys.map Value.field) := by
    intro ys
    induction ys with
    | nil => exact .nil
    | cons x _ ih => exact .cons (.field x) ih
  obtain ⟨rOrig, hOrig', evO, extOpt, extOrig, hrRel⟩ :=
    rewriteContainerTypesProgram_safe_backward hBridge hf (hArgs xs) ev
  cases hrRel
  exact ⟨hOrig', evO, extOpt, extOrig⟩

end OpaqueContainerSafe

/-! ## Section 2: Shared Heap-Modulo (`ValEq`) & Enum-Preserving Adapter Engine (`S5-13`) -/

section HeapModuloEngine

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem toPESameAux {w1 w2 : World F} (h : SameAuxWorld w1 w2) :
    PartialEvalProof.SameAuxWorld w1 w2 :=
  ⟨h.typed_eq, h.constant_eq, h.constDepth_eq⟩

private theorem forall2_replicate {α β : Type*} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : ∀ n : Nat, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (forall2_replicate h n)

omit [Field F] in
private theorem selectArm_callsOk_local {w : World F}
    {types : Aiur.Generic.SourceSemantics.Types} {p : String → Bool}
    {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      exprArmsCallsOk types p arms = true →
      SourceSemantics.selectArm w types h v arms = .ok (some (bs, body)) →
      exprCallsOk types p body = true
  | [], _, _, _, hs => by simp [SourceSemantics.selectArm] at hs
  | (pat, b) :: rest, bs, body, hok, hs => by
    simp only [exprArmsCallsOk, Bool.and_eq_true] at hok
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern types h pat v with
    | error _ => rw [hm] at hs; cases hs
    | ok o =>
      rw [hm] at hs
      cases o with
      | some _ =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨_, rfl⟩
        exact hok.1
      | none => exact selectArm_callsOk_local hok.2 hs

/-! ### `ValEq` Preservation of `wellFormed`, `toConstant?`, and Real `Generic.Source F` Prepare -/

section
omit [Field F] [DecidableEq F]

mutual

theorem valEq_wellFormed_eq {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} {b : Nat} :
    ∀ {v1 v2 : SourceValue F},
      ValEq h1 h2 b v1 v2 → wellFormed enums v1 = wellFormed enums v2
  | .field _, .field _, _ => by simp [wellFormed]
  | .ptr _ _, .ptr _ _, _ => by simp [wellFormed]
  | .tuple xs, .tuple ys, hv => by
    rw [ValEq] at hv
    simp only [wellFormed]
    exact valEqList_wellFormed_eq hv
  | .construct en1 c1 xs, .construct en2 c2 ys, hv => by
    rw [ValEq] at hv
    obtain ⟨rfl, rfl, hxs⟩ := hv
    simp only [wellFormed]
    cases enums en1 >>= (fun d => d.constructors.find? (·.name == c1)) with
    | none => rfl
    | some ctor =>
      rw [PartialEvalProof.ValEqList.map_type_eq hxs, valEqList_wellFormed_eq hxs]
  | .field _, .tuple _, hv | .field _, .construct _ _ _, hv | .field _, .ptr _ _, hv
  | .tuple _, .field _, hv | .tuple _, .construct _ _ _, hv | .tuple _, .ptr _ _, hv
  | .construct _ _ _, .field _, hv | .construct _ _ _, .tuple _, hv | .construct _ _ _, .ptr _ _, hv
  | .ptr _ _, .field _, hv | .ptr _ _, .tuple _, hv | .ptr _ _, .construct _ _ _, hv => by
    simp [ValEq] at hv
termination_by v1 _ _ => sizeOf v1

theorem valEqList_wellFormed_eq {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} {b : Nat} :
    ∀ {xs ys : List (SourceValue F)},
      ValEqList h1 h2 b xs ys →
      (xs.map (wellFormed enums)).all id = (ys.map (wellFormed enums)).all id
  | [], [], _ => rfl
  | x :: xs, y :: ys, hv => by
    rw [ValEqList] at hv
    simp only [List.map_cons, List.all_cons, id_eq,
      valEq_wellFormed_eq hv.1, valEqList_wellFormed_eq hv.2]
  | [], _ :: _, hv | _ :: _, [], hv => by simp [ValEqList] at hv
termination_by xs _ _ => sizeOf xs

end

end

omit [Field F] [DecidableEq F] in
private theorem toConstant?_some_pointerFree :
    ∀ {v : SourceValue F} {c : Constant F},
      v.toConstant? = some c → v.pointerFree = true
  | .field _, _, _ => by simp [Value.pointerFree]
  | .ptr _ _, _, h => by simp [Value.toConstant?] at h
  | .tuple xs, _, h => by
    have hmap : ∀ {ys : List (SourceValue F)} {cs : List (Constant F)},
        (∀ y ∈ ys, sizeOf y < sizeOf (Value.tuple xs)) →
        ys.mapM Value.toConstant? = some cs →
        ∀ y ∈ ys, y.pointerFree = true := by
      intro ys
      induction ys with
      | nil => intro _ _ _ _ hy; cases hy
      | cons y yt ih =>
        intro cs hsz hm z hz
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨cy, hcy, cs', hcs', _⟩ := hm
        rcases List.mem_cons.mp hz with rfl | htl
        · have _ : sizeOf z < sizeOf (Value.tuple xs) := hsz z List.mem_cons_self
          exact toConstant?_some_pointerFree hcy
        · exact ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw)) hcs' z htl
    simp only [Value.toConstant?] at h
    cases hcs : xs.mapM Value.toConstant? with
    | none => rw [hcs] at h; cases h
    | some cs =>
      simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hmap (fun y hy => by
        have := List.sizeOf_lt_of_mem hy; simp [Value.tuple.sizeOf_spec]; omega) hcs x hx
  | .construct en ctor xs, _, h => by
    have hmap : ∀ {ys : List (SourceValue F)} {cs : List (Constant F)},
        (∀ y ∈ ys, sizeOf y < sizeOf (Value.construct en ctor xs)) →
        ys.mapM Value.toConstant? = some cs →
        ∀ y ∈ ys, y.pointerFree = true := by
      intro ys
      induction ys with
      | nil => intro _ _ _ _ hy; cases hy
      | cons y yt ih =>
        intro cs hsz hm z hz
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨cy, hcy, cs', hcs', _⟩ := hm
        rcases List.mem_cons.mp hz with rfl | htl
        · have _ : sizeOf z < sizeOf (Value.construct en ctor xs) := hsz z List.mem_cons_self
          exact toConstant?_some_pointerFree hcy
        · exact ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw)) hcs' z htl
    simp only [Value.toConstant?] at h
    cases hcs : xs.mapM Value.toConstant? with
    | none => rw [hcs] at h; cases h
    | some cs =>
      simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hmap (fun y hy => by
        have := List.sizeOf_lt_of_mem hy; simp [Value.construct.sizeOf_spec]; omega) hcs x hx
termination_by v _ _ => sizeOf v
decreasing_by
  all_goals exact ‹sizeOf _ < sizeOf _›

omit [Field F] in
private theorem lookupMap_ok_pointerFree {prog : Aiur.Program F} {nm : String}
    {args : List (SourceValue F)} {c : Constant F}
    (h : Aiur.lookupMap prog nm args = .ok c) :
    ∀ v ∈ args, v.pointerFree = true := by
  unfold Aiur.lookupMap at h
  cases hf : prog.findMap? nm with
  | none => simp [hf] at h
  | some m =>
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hc : (Value.tuple args).toConstant? with
        | none => simp [hc] at h
        | some key =>
          have hpf := toConstant?_some_pointerFree hc
          simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map] at hpf
          intro v hv
          exact hpf v.pointerFree ⟨v, hv, rfl⟩

/-- Non-vacuous same-args prepare transfer for pruning (`pruneUnreachable_backward_same`):
inhabitable on real `Generic.Source F` worlds (even with arbitrary enums & parameter types)
and also implied by legacy untyped `WorldProvidesFns`. -/
def WorldProvidesFnsSame (wFrom wTo : World F) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, ∀ args res,
    wFrom.prepare (qualified f.name) args = .ok res →
    wTo.prepare (qualified f.name) args =
      .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)

/-- Non-vacuous `ValEq`-modulo prepare transfer for body-transforming linkers:
whenever `wOpt.prepare (qualified f.name) argsOpt` succeeds and `ValEqList` relates
`argsOpt` to `argsOrig`, `wOrig.prepare (qualified f.name) argsOrig` succeeds with `f`'s body.
Constructively discharged on real `Generic.Source F` worlds with arbitrary non-empty `enums`! -/
def WorldProvidesFnsSim (wOpt wOrig : World F) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, ∀ argsOpt argsOrig (hOpt hOrig : Heap F) resOpt,
    wOpt.prepare (qualified f.name) argsOpt = .ok resOpt →
    ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
    wOrig.prepare (qualified f.name) argsOrig =
      .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body)

/-- Non-vacuous `ValEq`-modulo external/library prepare transfer between `wOpt` and `wOrig`. -/
def ExtPrepareValEq (wOpt wOrig : World F) (optFns : List Fn) : Prop :=
  ∀ nm argsOpt argsOrig (hOpt hOrig : Heap F) types locOpt body,
    (∀ g ∈ optFns, qualified g.name ≠ nm) →
    wOpt.prepare nm argsOpt = .ok (types, locOpt, body) →
    ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
    ∃ locOrig, wOrig.prepare nm argsOrig = .ok (types, locOrig, body) ∧
      EnvValEq hOpt hOrig hOpt.length locOpt locOrig

omit [DecidableEq F] in
theorem worldProvidesFnsSame_of_providesFns {wFrom wTo : World F} {fns : List Fn}
    (hHas : WorldHasFns wFrom fns) (hProv : WorldProvidesFns wTo fns) :
    WorldProvidesFnsSame wFrom wTo fns := by
  intro f hf args res hprep
  rcases res with ⟨types, locals, body⟩
  obtain ⟨_, hlen, _, _⟩ := hHas f hf args types locals body hprep
  exact hProv f hf args hlen

omit [DecidableEq F] in
theorem worldProvidesFnsSim_of_providesFns {wOpt wOrig : World F} {fns fns' : List Fn}
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns')
    (hOptHas : WorldHasFns wOpt fns') (hOrigProv : WorldProvidesFns wOrig fns) :
    WorldProvidesFnsSim wOpt wOrig fns := by
  have hFind : ∀ f ∈ fns, ∃ f' ∈ fns', f'.name = f.name ∧ f'.params = f.params := by
    clear hOptHas hOrigProv
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2⟩
      · obtain ⟨f', hf', hn, hp⟩ := ih f htl
        exact ⟨f', List.mem_cons_of_mem _ hf', hn, hp⟩
  intro f hf argsOpt argsOrig hOpt hOrig resOpt hprep hvs
  obtain ⟨f', hf', hnm, hpar⟩ := hFind f hf
  rcases resOpt with ⟨types, locals, body⟩
  rw [← hnm] at hprep
  obtain ⟨_, hlen, _, _⟩ := hOptHas f' hf' argsOpt types locals body hprep
  have hlenOrig : argsOrig.length = (f.params.map Prod.fst).length := by
    rw [← PartialEvalProof.ValEqList.length_eq hvs, hlen, hpar]
  exact hOrigProv f hf argsOrig hlenOrig

/-- Constructive `WorldProvidesFnsSame` for two real `Generic.Source F` worlds sharing `enum?`. -/
theorem worldProvidesFnsSame_of_sources {sFrom sTo : Generic.Source F} {fns : List Fn}
    (hEnums : sFrom.program.enum? = sTo.program.enum?)
    (hFromFns : ∀ f ∈ fns, ∃ g : Generic.Function F,
      sFrom.program.findFunction? (qualified f.name) = some g ∧
      g.typeParams = [] ∧ g.params.map Prod.snd = f.params.map (fun p => qualifyTy p.2))
    (hToFns : ∀ f ∈ fns, ∃ g : Generic.Function F,
      sTo.program.findFunction? (qualified f.name) = some g ∧
      g.typeParams = [] ∧ g.params.map Prod.fst = f.params.map Prod.fst ∧
      g.params.map Prod.snd = f.params.map (fun p => qualifyTy p.2) ∧
      g.body = qualifyExprF F f.body) :
    WorldProvidesFnsSame sFrom.world sTo.world fns := by
  intro f hf args res hprep
  have hNoDol : (qualified f.name).toList.head? ≠ some '$' := by
    simp [qualified, moduleName, String.toList_append]
  have hSym : Instance.ofSymbol (qualified f.name) = .ok ⟨qualified f.name, []⟩ := by
    have hs : (Instance.mk (qualified f.name) []).symbol = qualified f.name := by simp [Instance.symbol]
    rw [← hs]
    exact Instance.ofSymbol_symbol ⟨qualified f.name, []⟩ (fun _ => hNoDol)
  obtain ⟨gF, hgF, htpF, hparF⟩ := hFromFns f hf
  obtain ⟨gT, hgT, htpT, hparT1, hparT2, hbodT⟩ := hToFns f hf
  have hsfF : sFrom.program.sourceFunction? (qualified f.name) =
      some ⟨[], gF.params.map fun (n, t) => (n, (t.subst []).toCore), gF.body⟩ := by
    simp [Aiur.Generic.Program.sourceFunction?, hSym, Except.toOption, bind, Option.bind,
      Except.bind, pure, Except.pure, hgF, htpF, Aiur.Generic.arguments]
  have hsfT : sTo.program.sourceFunction? (qualified f.name) =
      some ⟨[], gT.params.map fun (n, t) => (n, (t.subst []).toCore), gT.body⟩ := by
    simp [Aiur.Generic.Program.sourceFunction?, hSym, Except.toOption, bind, Option.bind,
      Except.bind, pure, Except.pure, hgT, htpT, Aiur.Generic.arguments]
  simp only [Aiur.Generic.Source.world, sourceWorld, hsfF, SourceFunction.prepare] at hprep
  split at hprep
  · next hcond =>
    have hTys : (gT.params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.snd =
        (gF.params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.snd := by
      simp only [List.map_map, Function.comp_def, Aiur.Generic.Ty.subst_nil]
      have h1 : (gT.params.map fun x => x.2.toCore) = (gT.params.map Prod.snd).map Aiur.Generic.Ty.toCore := by
        simp [List.map_map, Function.comp_def]
      have h2 : (gF.params.map fun x => x.2.toCore) = (gF.params.map Prod.snd).map Aiur.Generic.Ty.toCore := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2, hparT2, hparF]
    have hNames : (gT.params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.fst =
        f.params.map Prod.fst := by
      simp only [List.map_map, Function.comp_def]
      exact hparT1
    simp only [Aiur.Generic.Source.world, sourceWorld, hsfT, SourceFunction.prepare,
      hTys, ← hEnums, hcond, and_self, ↓reduceIte, hNames, hbodT]
  · cases hprep

/-- Constructive `WorldProvidesFnsSim` for two real `Generic.Source F` worlds sharing `enum?`
(works for arbitrary non-empty `enums` and arbitrary enum/pointer parameter types!). -/
theorem worldProvidesFnsSim_of_sources {sOpt sOrig : Generic.Source F} {fns : List Fn}
    (hEnums : sOpt.program.enum? = sOrig.program.enum?)
    (hOptFns : ∀ f ∈ fns, ∃ g : Generic.Function F,
      sOpt.program.findFunction? (qualified f.name) = some g ∧
      g.typeParams = [] ∧ g.params.map Prod.snd = f.params.map (fun p => qualifyTy p.2))
    (hOrigFns : ∀ f ∈ fns, ∃ g : Generic.Function F,
      sOrig.program.findFunction? (qualified f.name) = some g ∧
      g.typeParams = [] ∧ g.params.map Prod.fst = f.params.map Prod.fst ∧
      g.params.map Prod.snd = f.params.map (fun p => qualifyTy p.2) ∧
      g.body = qualifyExprF F f.body) :
    WorldProvidesFnsSim sOpt.world sOrig.world fns := by
  intro f hf argsOpt argsOrig hOpt hOrig resOpt hprep hvs
  have hNoDol : (qualified f.name).toList.head? ≠ some '$' := by
    simp [qualified, moduleName, String.toList_append]
  have hSym : Instance.ofSymbol (qualified f.name) = .ok ⟨qualified f.name, []⟩ := by
    have hs : (Instance.mk (qualified f.name) []).symbol = qualified f.name := by simp [Instance.symbol]
    rw [← hs]
    exact Instance.ofSymbol_symbol ⟨qualified f.name, []⟩ (fun _ => hNoDol)
  obtain ⟨gO, hgO, htpO, hparO⟩ := hOptFns f hf
  obtain ⟨gR, hgR, htpR, hparR1, hparR2, hbodR⟩ := hOrigFns f hf
  have hsfO : sOpt.program.sourceFunction? (qualified f.name) =
      some ⟨[], gO.params.map fun (n, t) => (n, (t.subst []).toCore), gO.body⟩ := by
    simp [Aiur.Generic.Program.sourceFunction?, hSym, Except.toOption, bind, Option.bind,
      Except.bind, pure, Except.pure, hgO, htpO, Aiur.Generic.arguments]
  have hsfR : sOrig.program.sourceFunction? (qualified f.name) =
      some ⟨[], gR.params.map fun (n, t) => (n, (t.subst []).toCore), gR.body⟩ := by
    simp [Aiur.Generic.Program.sourceFunction?, hSym, Except.toOption, bind, Option.bind,
      Except.bind, pure, Except.pure, hgR, htpR, Aiur.Generic.arguments]
  simp only [Aiur.Generic.Source.world, sourceWorld, hsfO, SourceFunction.prepare] at hprep
  split at hprep
  · next hcond =>
    have hTys : (gR.params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.snd =
        argsOrig.map Value.type := by
      rw [← PartialEvalProof.ValEqList.map_type_eq hvs, ← hcond.1]
      simp only [List.map_map, Function.comp_def, Aiur.Generic.Ty.subst_nil]
      have h1 : (gR.params.map fun x => x.2.toCore) = (gR.params.map Prod.snd).map Aiur.Generic.Ty.toCore := by
        simp [List.map_map, Function.comp_def]
      have h2 : (gO.params.map fun x => x.2.toCore) = (gO.params.map Prod.snd).map Aiur.Generic.Ty.toCore := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2, hparR2, hparO]
    have hWf : (argsOrig.map (wellFormed sOrig.program.enum?)).all id = true := by
      rw [← hEnums, ← valEqList_wellFormed_eq hvs]
      exact hcond.2
    have hNames : (gR.params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.fst =
        f.params.map Prod.fst := by
      simp only [List.map_map, Function.comp_def]
      exact hparR1
    simp only [Aiur.Generic.Source.world, sourceWorld, hsfR, SourceFunction.prepare,
      hTys, hWf, and_self, ↓reduceIte, hNames, hbodR]
  · cases hprep

omit [Field F] in
/-- Constructive `ExtPrepareValEq` for two real `Generic.Source F` worlds sharing `enum?`,
`tables`, and all non-`optFns` source functions. -/
theorem extPrepareValEq_of_sources {sOpt sOrig : Generic.Source F} {optFns : List Fn}
    (hEnums : sOpt.program.enum? = sOrig.program.enum?)
    (hTables : sOpt.tables = sOrig.tables)
    (hExtFn : ∀ nm, (∀ g ∈ optFns, qualified g.name ≠ nm) →
      sOpt.program.sourceFunction? nm = sOrig.program.sourceFunction? nm) :
    ExtPrepareValEq sOpt.world sOrig.world optFns := by
  intro nm argsOpt argsOrig hOpt hOrig types locOpt body hNot hprep hvs
  simp only [Aiur.Generic.Source.world, sourceWorld] at hprep ⊢
  rw [← hExtFn nm hNot]
  cases hsf : sOpt.program.sourceFunction? nm with
  | some sf =>
    rw [hsf] at hprep
    simp only [SourceFunction.prepare] at hprep ⊢
    split at hprep
    · next hcond =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      have hcond' : sf.params.map Prod.snd = argsOrig.map Value.type ∧
          (argsOrig.map (wellFormed sOrig.program.enum?)).all id = true := by
        refine ⟨?_, ?_⟩
        · rw [← PartialEvalProof.ValEqList.map_type_eq hvs]; exact hcond.1
        · rw [← hEnums, ← valEqList_wellFormed_eq hvs]; exact hcond.2
      simp only [hcond', and_self, ↓reduceIte]
      exact ⟨_, rfl, EnvValEq.zip hvs⟩
    · cases hprep
  | none =>
    rw [hsf] at hprep
    simp only [bind, Except.bind, pure, Except.pure] at hprep ⊢
    cases hlm : Aiur.lookupMap sOpt.tables nm argsOpt with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok c =>
      rw [hlm] at hprep
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      have hpf := lookupMap_ok_pointerFree hlm
      have hArgsEq : argsOpt = argsOrig := PartialEvalProof.ValEqList.eq_of_pointerFree hpf hvs
      rw [← hTables, ← hArgsEq, hlm]
      exact ⟨[], rfl, EnvValEq.nil _ _ _⟩

/-- Non-vacuous pruning backward theorem using `WorldProvidesFnsSame`. -/
theorem pruneUnreachable_backward_same {wPruned wMid : World F}
    {roots : List String} {fns : List Fn}
    (haux : SameAuxWorld wPruned wMid)
    (hMidSame : WorldProvidesFnsSame wPruned wMid fns)
    (hExt : ∀ nm args res,
      (∀ f ∈ pruneUnreachable roots fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots fns))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wMid nm args h r h' := by
  have hsub : WorldSub wPruned wMid := by
    refine ⟨haux, fun nm' args' res hprep => ?_⟩
    by_cases hex : ∃ f ∈ pruneUnreachable roots fns, qualified f.name = nm'
    · obtain ⟨f, hf, rfl⟩ := hex
      rcases res with ⟨types, locals, body⟩
      obtain ⟨rfl, _, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
      have hfOrig : f ∈ fns :=
        (List.mem_filter.mp (by unfold pruneUnreachable at hf; exact hf)).1
      exact hMidSame f hfOrig args' _ hprep
    · exact hExt nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
  exact evalFn_of_worldSub hsub ev

/-! ### Guarded `ValEq` World Transfer (Supporting Arbitrary Synthesized Adapters) -/

mutual

theorem evalExprN_valEq_transfer_guarded {wOpt wOrig : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld wOpt wOrig)
    (hconst : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d → p nm = true →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      exprCallsOk types p e = true →
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExprN wOpt d types locOpt e hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExpr wOrig types locOrig e hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, _, .literal =>
    ⟨_, _, .literal, by rw [ValEq]⟩
  | _, _, _, _, _, _, _, _, _, henv, .var hl =>
    let ⟨vOrig, hlOrig, hv⟩ := henv.find?_some hl
    ⟨vOrig, _, .var hlOrig, hv⟩
  | _, _, _, _, _, _, _, _, _, _, .global hl hi v =>
    let ⟨rOrig, hOrig2, ev', hr⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall (hconst _ _ _ _ hl hi) (EnvValEq.nil _ _ _) v
    ⟨rOrig, hOrig2, .global (by rw [← haux.constant_eq]; exact hl) hi ev', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .tuple xs => by
    simp only [exprCallsOk] at hok
    let ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨.tuple vsOrig, hOrig2, .tuple ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, hok, henv, .array xs => by
    simp only [exprCallsOk] at hok
    let ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨.tuple vsOrig, hOrig2, .array ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, hok, henv, .repeat x => by
    simp only [exprCallsOk] at hok
    obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv x
    refine ⟨.tuple (List.replicate _ vOrig), hOrig2, .repeat ev', ?_⟩
    rw [ValEq, valEqList_iff_forall₂]
    exact forall2_replicate hv _
  | _, _, _, _, _, _, _, _, hok, henv, .index x hp => by
    simp only [exprCallsOk] at hok
    obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .index ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .slice x hs => by
    simp only [exprCallsOk] at hok
    obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv x
    obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hv hs
    exact ⟨rOrig, hOrig2, .slice ev' hs', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .builtin xs ha => by
    simp only [exprCallsOk] at hok
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hvs ha
    exact ⟨rOrig, hOrig2, .builtin ev' ha', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .update xs hu => by
    simp only [exprCallsOk] at hok
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hvs hu
    exact ⟨rOrig, hOrig2, .update ev' hu', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .record xs => by
    simp only [exprCallsOk] at hok
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    refine ⟨_, hOrig2, .record ev', ?_⟩
    rw [ValEq]
    exact ⟨rfl, rfl, recordHead_order_valEq _ hvs (by simp [ValEq, ValEqList])⟩
  | _, _, _, _, _, _, _, _, hok, henv, .member x hm => by
    simp only [exprCallsOk] at hok
    obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv x
    obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hv hm
    exact ⟨rOrig, hOrig2, .member ev' hm', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .construct xs => by
    simp only [exprCallsOk] at hok
    let ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨_, hOrig2, .construct ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, hok, henv, .constructAs xs => by
    simp only [exprCallsOk] at hok
    let ⟨vsOrig, hOrig2, ev', hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨_, hOrig2, .constructAs ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, hok, henv, .project x hp => by
    simp only [exprCallsOk] at hok
    obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .project ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .letValue v hm body => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨inOrig, hOrigM, evV, hin⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq (toPESameAux haux) hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.2 (hb.append henvM) body
    exact ⟨rOrig, hOrig2, .letValue evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .store v => by
    simp only [exprCallsOk] at hok
    obtain ⟨inOrig, hOrigM, evV, hin⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv v
    refine ⟨.ptr inOrig.type hOrigM.length, hOrigM ++ [inOrig], .store evV, ?_⟩
    rw [ValEq]
    refine ⟨hin.type_eq, by simp, _, inOrig, by simp, by simp, rfl, rfl, ?_⟩
    exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hin
  | _, _, _, _, _, _, _, _, hok, henv, .load v hl => by
    simp only [exprCallsOk] at hok
    obtain ⟨pOrig, hOrig2, evV, hp⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv v
    obtain ⟨rOrig, hlOrig, hr⟩ := loadValue_valEq hp hl
    exact ⟨rOrig, hOrig2, .load evV hlOrig, hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .hint k ht => by
    simp only [exprCallsOk] at hok
    obtain ⟨_, hOrig2, evK, _⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv k
    exact ⟨_, hOrig2, .hint evK (by rw [← haux.typed_eq]; exact ht),
      ValEq.refl_of_pointerFree (Aiur.Constant.toValue_pointerFree _)⟩
  | _, _, _, _, _, _, _, _, hok, henv, .neg v hop => by
    simp only [exprCallsOk] at hok
    obtain ⟨inOrig, hOrig2, evV, hin⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv v
    obtain ⟨hop', hr⟩ := evalNeg_valEq hin hop
    exact ⟨_, hOrig2, .neg evV hop', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .binary l r hop => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨xOrig, hOrigM, evL, hx⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨yOrig, hOrig2, evR, hy⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.2 henvM r
    have hx2 := hx.mono_heaps r.heap_extends evR.heap_extends
    obtain ⟨hop', hr⟩ := evalBinOp_valEq hx2 hy hop
    exact ⟨_, hOrig2, .binary evL evR hop', hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .call hlt xs cal => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨vsOrig, hOrigM, evArgs, hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok.2 henv xs
    obtain ⟨rOrig, hOrig2, evCal, hr⟩ := hcall hlt hok.1 hvs cal
    exact ⟨rOrig, hOrig2, .call evArgs evCal, hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .matchValue v hs br => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨inOrig, hOrigM, evV, hin⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq (toPESameAux haux) hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall
        (selectArm_callsOk_local hok.2 hs) (hb.append henvM) br
    exact ⟨rOrig, hOrig2, .matchValue evV hsOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .block b => by
    simp only [exprCallsOk] at hok
    let ⟨rOrig, hOrig2, evB, hr⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok henv b
    exact ⟨rOrig, hOrig2, .block evB, hr⟩
  | _, _, _, _, _, _, _, _, hok, henv, .blockExit b => by
    simp only [exprCallsOk] at hok
    let ⟨rOrig, hOrig2, evB, hr⟩ :=
      evalExitN_valEq_transfer_guarded haux hconst hcall hok henv b
    exact ⟨rOrig, hOrig2, .blockExit evB, hr⟩

theorem evalArgsN_valEq_transfer_guarded {wOpt wOrig : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld wOpt wOrig)
    (hconst : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d → p nm = true →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {vsOpt : List (SourceValue F)},
      exprListCallsOk types p es = true →
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsN wOpt d types locOpt es hOpt1 vsOpt hOpt2 →
      ∃ vsOrig hOrig2,
        EvalArgs wOrig types locOrig es hOrig1 vsOrig hOrig2 ∧
        ValEqList hOpt2 hOrig2 hOpt2.length vsOpt vsOrig
  | _, _, _, _, _, _, _, _, _, _, .nil =>
    ⟨[], _, .nil, by simp [ValEqList]⟩
  | _, _, _, _, _, _, _, _, hok, henv, .cons hd tl => by
    simp only [exprListCallsOk, Bool.and_eq_true] at hok
    obtain ⟨vOrig, hOrigM, evHd, hv⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨vsOrig, hOrig2, evTl, hvs⟩ :=
      evalArgsN_valEq_transfer_guarded haux hconst hcall hok.2 henvM tl
    have hv2 := hv.mono_heaps tl.heap_extends evTl.heap_extends
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evHd evTl, by rw [ValEqList]; exact ⟨hv2, hvs⟩⟩

theorem evalExitN_valEq_transfer_guarded {wOpt wOrig : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld wOpt wOrig)
    (hconst : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d → p nm = true →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      exprCallsOk types p e = true →
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExitN wOpt d types locOpt e hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExit wOrig types locOrig e hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, hok, henv, .exit v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExprN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .exit ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .exitPayload v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .exitPayload ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromBlock hd b => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv b
    exact ⟨r, h, .fromBlock hd ev, hr⟩
  | _, _, _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    let ⟨r, h, ev, hr⟩ :=
      evalExitN_valEq_transfer_guarded haux hconst hcall (hconst _ _ _ _ hl hi) (EnvValEq.nil _ _ _) v
    ⟨r, h, .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromTuple xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromTuple ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromArray xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromArray ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromRepeat v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromRepeat ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromIndex v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromIndex ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromSlice v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromSlice ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromBuiltin xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromBuiltin ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromUpdate xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromUpdate ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromRecord xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromRecord ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromMember v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromMember ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromConstruct xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromConstruct ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromConstructAs xs => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok henv xs
    exact ⟨r, h, .fromConstructAs ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromProject v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromProject ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromLetValue v => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    exact ⟨r, h, .fromLetValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .letBody v hm b => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨inOrig, hOrigM, evV, hin⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq (toPESameAux haux) hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ :=
      evalExitN_valEq_transfer_guarded haux hconst hcall hok.2 (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .letBody evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromStore v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromStore ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromLoad v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromLoad ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromHint k => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv k
    exact ⟨r, h, .fromHint ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromNeg v => by
    simp only [exprCallsOk] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok henv v
    exact ⟨r, h, .fromNeg ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .binaryLeft l => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok.1 henv l
    exact ⟨r, h, .binaryLeft ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .binaryRight l r => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨_, hOrigM, evL, _⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evR, hr⟩ :=
      evalExitN_valEq_transfer_guarded haux hconst hcall hok.2 henvM r
    exact ⟨rOrig, hOrig2, .binaryRight evL evR, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromCall xs => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok.2 henv xs
    exact ⟨r, h, .fromCall ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .fromMatchValue v => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    exact ⟨r, h, .fromMatchValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .matchBody v hs br => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    obtain ⟨inOrig, hOrigM, evV, hin⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq (toPESameAux haux) hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ :=
      evalExitN_valEq_transfer_guarded haux hconst hcall
        (selectArm_callsOk_local hok.2 hs) (hb.append henvM) br
    exact ⟨rOrig, hOrig2, .matchBody evV hsOrig evB, hr⟩

theorem evalArgsExitN_valEq_transfer_guarded {wOpt wOrig : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld wOpt wOrig)
    (hconst : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d → p nm = true →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      exprListCallsOk types p es = true →
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsExitN wOpt d types locOpt es hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalArgsExit wOrig types locOrig es hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, hok, henv, .head v => by
    simp only [exprListCallsOk, Bool.and_eq_true] at hok
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    exact ⟨r, h, .head ev, hr⟩
  | _, _, _, _, _, _, _, _, _, hok, henv, .tail v rest => by
    simp only [exprListCallsOk, Bool.and_eq_true] at hok
    obtain ⟨_, hOrigM, evV, _⟩ :=
      evalExprN_valEq_transfer_guarded haux hconst hcall hok.1 henv v
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evR, hr⟩ :=
      evalArgsExitN_valEq_transfer_guarded haux hconst hcall hok.2 henvM rest
    exact ⟨rOrig, hOrig2, .tail evV evR, hr⟩

end

/-- **Unified Heap-Modulo & Adapter-Aware Whole-Program Backward Simulation** (`S5-13`):
lifts `EvalFn wOpt` to `EvalFn wOrig` under `ValEq` across ANY body-transforming pass producing
`fns' ++ adapters` (supporting arbitrary `cfg.enums ≠ []` and arbitrary synthesized adapters). -/
theorem world_transformBodies_withAdapters_valEq_backward {wOpt wOrig : World F}
    {fns fns' adapters : List Fn}
    (haux : SameAuxWorld wOpt wOrig)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns')
    (hOptHas : WorldHasFns wOpt (fns' ++ adapters))
    (hExt : ExtPrepareValEq wOpt wOrig (fns' ++ adapters))
    (hConstOk : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      exprCallsOk [] (notAdapterCall adapters) body = true)
    (hExtCallsOk : ∀ nm args types locals body,
      (∀ g ∈ fns' ++ adapters, qualified g.name ≠ nm) →
      wOpt.prepare nm args = .ok (types, locals, body) →
      exprCallsOk types (notAdapterCall adapters) body = true)
    (hPlain : ∀ f' ∈ fns', isPlainExpr f'.body = true)
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' → f'.name = f.name → f'.params = f.params →
      ∀ argsOpt argsOrig (hOpt hOrig hOpt' : Heap F) (rOpt : SourceValue F) (d : Nat) resOpt,
        wOpt.prepare (qualified f'.name) argsOpt = .ok resOpt →
        argsOpt.length = f.params.length →
        ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
        (∀ {d' : Nat} {nm' : String} {aOpt aOrig : List (SourceValue F)}
          {h1 h1' h2 : Heap F} {r1 : SourceValue F},
          d' < d → notAdapterCall adapters nm' = true →
          ValEqList h1 h2 h1.length aOpt aOrig →
          EvalFnN wOpt d' nm' aOpt h1 r1 h1' →
          ∃ r2 h2', EvalFn wOrig nm' aOrig h2 r2 h2' ∧
            ValEq h1' h2' h1'.length r1 r2) →
        EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt)
          (qualifyExprF F f'.body) hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
          ValEq hOpt' hOrig' hOpt'.length rOpt rOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    (hNotAdap : notAdapterCall adapters nm = true)
    (hArgs : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (ev : EvalFn wOpt nm argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig nm argsOrig hOrig rOrig hOrig' ∧
      ValEq hOpt' hOrig' hOpt'.length rOpt rOrig := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params := by
    clear hOptHas hExt hConstOk hExtCallsOk hPlain hBodySim ev hNotAdap hArgs
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2⟩
      · obtain ⟨f, hf, hn, hp⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp⟩
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  revert nm argsOpt argsOrig hOpt hOrig hOpt' rOpt hNotAdap hArgs ev evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm argsOpt argsOrig hOpt hOrig hOpt' rOpt hNotAdap hArgs _ evN
    have hcall : ∀ {d' : Nat} {nm' : String} {aOpt aOrig : List (SourceValue F)}
        {h1 h1' h2 : Heap F} {r1 : SourceValue F},
        d' < d → notAdapterCall adapters nm' = true →
        ValEqList h1 h2 h1.length aOpt aOrig →
        EvalFnN wOpt d' nm' aOpt h1 r1 h1' →
        ∃ r2 h2', EvalFn wOrig nm' aOrig h2 r2 h2' ∧
          ValEq h1' h2' h1'.length r1 r2 :=
      fun hlt hna ha e => ih _ hlt hna ha e.toEvalFn e
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = nm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar⟩ := hPair f' hf'
      cases evN with
      | intro prep body =>
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f' (List.mem_append_left _ hf') argsOpt _ _ _ prep
        have hlen' : argsOpt.length = f.params.length := by rw [← hpar]; simpa using hlen
        have body' : EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt)
            (qualifyExprF F f'.body) hOpt rOpt hOpt' := by rw [← hpar]; exact body
        rw [hnm]
        exact hBodySim f f' hf hf' hnm hpar argsOpt argsOrig hOpt hOrig hOpt' rOpt d _
          prep hlen' hArgs hcall body'
      | returned prep body =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas f' (List.mem_append_left _ hf') argsOpt _ _ _ prep
        exact False.elim (no_evalExit_of_plain
          (by rw [isPlainExpr_qualifyExprF]; exact hPlain f' hf') body.toEvalExit)
    · have hNotAll : ∀ g ∈ fns' ++ adapters, qualified g.name ≠ nm := by
        intro g hg heq
        rcases List.mem_append.mp hg with hf' | ha
        · exact hex ⟨g, hf', heq⟩
        · exact (notAdapterCall_iff.mp hNotAdap) g ha heq
      cases evN with
      | intro prep body =>
        have hok := hExtCallsOk nm argsOpt _ _ _ hNotAll prep
        obtain ⟨locOrig, prepOrig, henv⟩ := hExt nm argsOpt argsOrig hOpt hOrig _ _ _ hNotAll prep hArgs
        obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
          evalExprN_valEq_transfer_guarded haux hConstOk hcall hok henv body
        exact ⟨rOrig, hOrig', .intro prepOrig evOrig, hr⟩
      | returned prep body =>
        have hok := hExtCallsOk nm argsOpt _ _ _ hNotAll prep
        obtain ⟨locOrig, prepOrig, henv⟩ := hExt nm argsOpt argsOrig hOpt hOrig _ _ _ hNotAll prep hArgs
        obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
          evalExitN_valEq_transfer_guarded haux hConstOk hcall hok henv body
        exact ⟨rOrig, hOrig', .returned prepOrig evOrig, hr⟩

section
omit [Field F] [DecidableEq F]

mutual

theorem valEq_trans {h1 h2 h3 : Heap F} :
    ∀ {b1 b2 : Nat} {v1 v2 v3 : SourceValue F},
      ValEq h1 h2 b1 v1 v2 → ValEq h2 h3 b2 v2 v3 → ValEq h1 h3 b1 v1 v3
  | _, _, .field _, .field _, .field _, h12, h23 => by
    rw [ValEq] at h12 h23 ⊢; exact h12.trans h23
  | _, _, .tuple _, .tuple _, .tuple _, h12, h23 => by
    rw [ValEq] at h12 h23 ⊢; exact valEqList_trans h12 h23
  | _, _, .construct _ _ _, .construct _ _ _, .construct _ _ _, h12, h23 => by
    rw [ValEq] at h12 h23 ⊢
    obtain ⟨rfl, rfl, h12'⟩ := h12
    obtain ⟨rfl, rfl, h23'⟩ := h23
    exact ⟨rfl, rfl, valEqList_trans h12' h23'⟩
  | _, _, .ptr _ _, .ptr _ _, .ptr _ _, h12, h23 => by
    rw [ValEq] at h12 h23 ⊢
    obtain ⟨rfl, hlt1, w1, w2, ha1, ha2, ht1, _, hw12⟩ := h12
    obtain ⟨rfl, _, w2', w3, ha2', ha3, _, ht3, hw23⟩ := h23
    rw [ha2, Option.some.injEq] at ha2'; subst ha2'
    exact ⟨rfl, hlt1, w1, w3, ha1, ha3, ht1, ht3, valEq_trans hw12 hw23⟩
  | _, _, .field _, .tuple _, _, h12, _ | _, _, .field _, .construct _ _ _, _, h12, _ | _, _, .field _, .ptr _ _, _, h12, _
  | _, _, .field _, .field _, .tuple _, _, h23 | _, _, .field _, .field _, .construct _ _ _, _, h23 | _, _, .field _, .field _, .ptr _ _, _, h23
  | _, _, .tuple _, .field _, _, h12, _ | _, _, .tuple _, .construct _ _ _, _, h12, _ | _, _, .tuple _, .ptr _ _, _, h12, _
  | _, _, .tuple _, .tuple _, .field _, _, h23 | _, _, .tuple _, .tuple _, .construct _ _ _, _, h23 | _, _, .tuple _, .tuple _, .ptr _ _, _, h23
  | _, _, .construct _ _ _, .field _, _, h12, _ | _, _, .construct _ _ _, .tuple _, _, h12, _ | _, _, .construct _ _ _, .ptr _ _, _, h12, _
  | _, _, .construct _ _ _, .construct _ _ _, .field _, _, h23 | _, _, .construct _ _ _, .construct _ _ _, .tuple _, _, h23 | _, _, .construct _ _ _, .construct _ _ _, .ptr _ _, _, h23
  | _, _, .ptr _ _, .field _, _, h12, _ | _, _, .ptr _ _, .tuple _, _, h12, _ | _, _, .ptr _ _, .construct _ _ _, _, h12, _
  | _, _, .ptr _ _, .ptr _ _, .field _, _, h23 | _, _, .ptr _ _, .ptr _ _, .tuple _, _, h23 | _, _, .ptr _ _, .ptr _ _, .construct _ _ _, _, h23 => by
    first | simp [ValEq] at h12 | simp [ValEq] at h23
termination_by b1 _ v1 _ _ _ _ => (b1, sizeOf v1)

theorem valEqList_trans {h1 h2 h3 : Heap F} :
    ∀ {b1 b2 : Nat} {xs1 xs2 xs3 : List (SourceValue F)},
      ValEqList h1 h2 b1 xs1 xs2 → ValEqList h2 h3 b2 xs2 xs3 → ValEqList h1 h3 b1 xs1 xs3
  | _, _, [], [], [], _, _ => by simp [ValEqList]
  | _, _, _ :: _, _ :: _, _ :: _, h12, h23 => by
    rw [ValEqList] at h12 h23 ⊢
    exact ⟨valEq_trans h12.1 h23.1, valEqList_trans h12.2 h23.2⟩
  | _, _, [], _ :: _, _, h12, _ | _, _, [], [], _ :: _, _, h23
  | _, _, _ :: _, [], _, h12, _ | _, _, _ :: _, _ :: _, [], _, h23 => by
    first | simp [ValEqList] at h12 | simp [ValEqList] at h23
termination_by b1 _ xs1 _ _ _ _ => (b1, sizeOf xs1)

end

end

/-! ### Shared Generic Call-Site Rewriting Lift Under `ValEq` (`evalExprN_callRew_valEq_backward`) -/

mutual

/-- Structural call-site rewrite relation between an original expression `e` and its
call-inlined image `e'`, parameterized by a call-rename predicate `RewSym symOrig symOpt arity`.
Shared across all 5 intrinsic linkers (`KernelPrim`, `BytesPrim`, `CodecPrim`, `ContainerPrim`,
`CompressionIntrinsics`). -/
inductive CallRewRel (RewSym : String → String → Nat → Prop) : Expr → Expr → Prop where
  | callRename {nm nm' : String} {targs targs' : Option (List Lower.Ty)} {xs xs' : List Expr}
      (h : RewSym (instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy)))
                  (instanceName [] (qualifyName nm') (targs'.map (List.map qualifyTy)))
                  xs.length)
      (hxs : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.call nm targs xs) (.call nm' targs' xs')
  | literal (n : Nat) : CallRewRel RewSym (.literal n) (.literal n)
  | var (x : String) : CallRewRel RewSym (.var x) (.var x)
  | global (nm : String) (ty : Option Lower.Ty) :
      CallRewRel RewSym (.global nm ty) (.global nm ty)
  | control (k : Aiur.Generic.Control) (b : Expr) :
      CallRewRel RewSym (.control k b) (.control k b)
  | tuple {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.tuple xs) (.tuple xs')
  | array {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.array xs) (.array xs')
  | construct {nm targs ctor} {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.construct nm targs ctor xs) (.construct nm targs ctor xs')
  | constructAs {ps t ctor} {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.constructAs ps t ctor xs) (.constructAs ps t ctor xs')
  | record {hd} {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.record hd xs) (.record hd xs')
  | update {ps} {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.update ps xs) (.update ps xs')
  | builtin {op} {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.builtin op xs) (.builtin op xs')
  | call {nm targs} {xs xs' : List Expr} (h : CallRewList RewSym xs xs') :
      CallRewRel RewSym (.call nm targs xs) (.call nm targs xs')
  | «repeat» {x x' : Expr} {n} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.repeat x n) (.repeat x' n)
  | index {x x' : Expr} {i} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.index x i) (.index x' i)
  | slice {x x' : Expr} {a b} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.slice x a b) (.slice x' a b)
  | member {x x' : Expr} {f} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.member x f) (.member x' f)
  | project {x x' : Expr} {i} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.project x i) (.project x' i)
  | store {x x' : Expr} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.store x) (.store x')
  | load {x x' : Expr} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.load x) (.load x')
  | hint {t ch} {x x' : Expr} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.hint t x ch) (.hint t x' ch)
  | neg {x x' : Expr} (h : CallRewRel RewSym x x') :
      CallRewRel RewSym (.neg x) (.neg x')
  | binary {op} {l l' r r' : Expr}
      (hl : CallRewRel RewSym l l') (hr : CallRewRel RewSym r r') :
      CallRewRel RewSym (.binary op l r) (.binary op l' r')
  | letValue {pat} {v v' b b' : Expr}
      (hv : CallRewRel RewSym v v') (hb : CallRewRel RewSym b b') :
      CallRewRel RewSym (.letValue pat v b) (.letValue pat v' b')
  | matchValue {s s' : Expr} {arms arms' : List (Pat × Expr)}
      (hs : CallRewRel RewSym s s') (harms : CallRewArms RewSym arms arms') :
      CallRewRel RewSym (.matchValue s arms) (.matchValue s' arms')

inductive CallRewList (RewSym : String → String → Nat → Prop) : List Expr → List Expr → Prop where
  | nil : CallRewList RewSym [] []
  | cons {x x' : Expr} {xs xs' : List Expr}
      (hhd : CallRewRel RewSym x x') (htl : CallRewList RewSym xs xs') :
      CallRewList RewSym (x :: xs) (x' :: xs')

inductive CallRewArms (RewSym : String → String → Nat → Prop) :
    List (Pat × Expr) → List (Pat × Expr) → Prop where
  | nil : CallRewArms RewSym [] []
  | cons {pat : Pat} {b b' : Expr} {rest rest' : List (Pat × Expr)}
      (hb : CallRewRel RewSym b b') (htl : CallRewArms RewSym rest rest') :
      CallRewArms RewSym ((pat, b) :: rest) ((pat, b') :: rest')

end

private theorem evalArgs_length_local {w : World F} {locals : Environment F Nat} :
    ∀ {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs w [] locals es h vs h' → vs.length = es.length
  | [], _, _, _, .nil => rfl
  | _ :: _, _, _, _, .cons _ tl => by simp [evalArgs_length_local tl]

private theorem selectArm_callRew_valEq {wOpt wOrig : World F} {p : String → Bool}
    (haux : SameAuxWorld wOpt wOrig)
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hv : ValEq hOpt hOrig hOpt.length vOpt vOrig)
    {RewSym : String → String → Nat → Prop} :
    ∀ {arms arms' : List (Pat × Expr)} {bsOpt : Environment F Nat} {bodyOpt : Aiur.Generic.Expr F},
      CallRewArms RewSym arms arms' →
      exprArmsCallsOk [] p (arms'.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = true →
      SourceSemantics.selectArm wOpt [] hOpt vOpt
        (arms'.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bsOpt, bodyOpt)) →
      ∃ b b' bsOrig,
        sizeOf b < sizeOf arms ∧
        CallRewRel RewSym b b' ∧
        bodyOpt = qualifyExprF F b' ∧
        exprCallsOk [] p (qualifyExprF F b') = true ∧
        SourceSemantics.selectArm wOrig [] hOrig vOrig
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bsOrig, qualifyExprF F b)) ∧
        EnvValEq hOpt hOrig hOpt.length bsOpt bsOrig
  | [], [], _, _, .nil, _, hs => by simp [SourceSemantics.selectArm] at hs
  | (pat, b) :: rest, (_, b') :: rest', bsOpt, bodyOpt, .cons hrel htl, hok, hs => by
    simp only [List.map_cons, exprArmsCallsOk, Bool.and_eq_true] at hok
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hs ⊢
    cases hm : wOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt with
    | error _ => rw [hm] at hs; cases hs
    | ok o =>
      rw [hm] at hs
      cases o with
      | some bs =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨bsOrig, hmOrig, hbs⟩ := matchPattern_valEq (toPESameAux haux) hv hm
        rw [hmOrig]
        exact ⟨b, b', bsOrig, by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega,
          hrel, rfl, hok.1, rfl, hbs⟩
      | none =>
        have hmOrig : wOrig.matchPattern [] hOrig (qualifyPatF F pat) vOrig = .ok none := by
          unfold World.matchPattern at hm ⊢
          rw [← haux.constant_eq, ← haux.constDepth_eq]
          exact PartialEvalProof.matchPatternWith_valEq wOpt.constant wOpt.constDepth []
            (qualifyPatF F pat) vOpt vOrig none hv hm
        rw [hmOrig]
        obtain ⟨b0, b0', bsOrig, hsz, hrel0, hEq, hok0, hsel0, hbs⟩ :=
          selectArm_callRew_valEq haux hv htl hok.2 hs
        exact ⟨b0, b0', bsOrig, by simp only [List.cons.sizeOf_spec]; omega,
          hrel0, hEq, hok0, hsel0, hbs⟩

mutual

theorem evalExprN_callRew_valEq_backward {wOpt wOrig : World F} {d : Nat} {p : String → Bool}
    {RewSym : String → String → Nat → Prop}
    (haux : SameAuxWorld wOpt wOrig)
    (hconst : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d → p nm = true →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig)
    (hRew : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
      {h h' : Heap F} {r : SourceValue F},
      RewSym symOrig symOpt arity →
      args.length = arity →
      EvalFn wOrig symOpt args h r h' →
      ∃ rOrig hOrig',
        EvalFn wOrig symOrig args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig) :
    ∀ {e e' : Expr}, CallRewRel RewSym e e' →
      ∀ {locOpt locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
        exprCallsOk [] p (qualifyExprF F e') = true →
        EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
        EvalExprN wOpt d [] locOpt (qualifyExprF F e') hOpt1 rOpt hOpt2 →
        ∃ rOrig hOrig2,
          EvalExpr wOrig [] locOrig (qualifyExprF F e) hOrig1 rOrig hOrig2 ∧
          ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, .callRename hsym hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
      exprCallsOk, Bool.and_eq_true] at hok ev ⊢
    cases ev with
    | call hlt ea cal =>
      obtain ⟨vsOrig, hOrigM, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok.2 henv ea
      obtain ⟨rMid, hOrigMid, calMid, hrMid⟩ := hcall hlt hok.1 hvs cal
      have hlen := (evalArgs_length_local ea').trans (List.length_map _)
      obtain ⟨rOrig, hOrig2, calOrig, hrOrig⟩ := hRew hsym hlen calMid
      exact ⟨rOrig, hOrig2, .call ea' calOrig, valEq_trans hrMid hrOrig⟩
  | _, _, .literal _, _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact ⟨_, _, .literal, by rw [ValEq]⟩
  | _, _, .var _, _, _, _, _, _, _, _, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hl =>
      let ⟨vOrig, hlOrig, hv⟩ := henv.find?_some hl
      exact ⟨vOrig, _, .var hlOrig, hv⟩
  | _, _, .global _ _, _, _, _, _, _, _, hok, henv, ev =>
    evalExprN_valEq_transfer_guarded haux hconst hcall hok henv ev
  | _, _, .control _ _, _, _, _, _, _, _, hok, henv, ev =>
    evalExprN_valEq_transfer_guarded haux hconst hcall hok henv ev
  | _, _, .tuple hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | tuple ea =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      exact ⟨.tuple vsOrig, hOrig2, .tuple ea', by rw [ValEq]; exact hvs⟩
  | _, _, .array hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | array ea =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      exact ⟨.tuple vsOrig, hOrig2, .array ea', by rw [ValEq]; exact hvs⟩
  | _, _, .construct hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | construct ea =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      exact ⟨_, hOrig2, .construct ea', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, .constructAs hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | constructAs ea =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      exact ⟨_, hOrig2, .constructAs ea', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, .record hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | record ea =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      refine ⟨_, hOrig2, .record ea', ?_⟩
      rw [ValEq]; exact ⟨rfl, rfl, recordHead_order_valEq _ hvs (by simp [ValEq, ValEqList])⟩
  | _, _, .update hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | update ea hu =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hvs hu
      exact ⟨rOrig, hOrig2, .update ea' hu', hr⟩
  | _, _, .builtin hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, exprCallsOk] at hok ev ⊢
    cases ev with
    | builtin ea ha =>
      obtain ⟨vsOrig, hOrig2, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok henv ea
      obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hvs ha
      exact ⟨rOrig, hOrig2, .builtin ea' ha', hr⟩
  | _, _, .call hxs, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF,
      exprCallsOk, Bool.and_eq_true] at hok ev ⊢
    cases ev with
    | call hlt ea cal =>
      obtain ⟨vsOrig, hOrigM, ea', hvs⟩ :=
        evalArgsN_callRew_valEq_backward haux hconst hcall hRew hxs hok.2 henv ea
      obtain ⟨rOrig, hOrig2, cal', hr⟩ := hcall hlt hok.1 hvs cal
      exact ⟨rOrig, hOrig2, .call ea' cal', hr⟩
  | _, _, .«repeat» hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | «repeat» evx =>
      obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      refine ⟨.tuple (List.replicate _ vOrig), hOrig2, .«repeat» ev', ?_⟩
      rw [ValEq, valEqList_iff_forall₂]; exact forall2_replicate hv _
  | _, _, .index hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | index evx hp =>
      obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
      exact ⟨rOrig, hOrig2, .index ev' hp', hr⟩
  | _, _, .slice hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | slice evx hs =>
      obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hv hs
      exact ⟨rOrig, hOrig2, .slice ev' hs', hr⟩
  | _, _, .member hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | member evx hm =>
      obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hv hm
      exact ⟨rOrig, hOrig2, .member ev' hm', hr⟩
  | _, _, .project hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | project evx hp =>
      obtain ⟨vOrig, hOrig2, ev', hv⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
      exact ⟨rOrig, hOrig2, .project ev' hp', hr⟩
  | _, _, .store hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | store evx =>
      obtain ⟨inOrig, hOrigM, ev', hin⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      refine ⟨.ptr inOrig.type hOrigM.length, hOrigM ++ [inOrig], .store ev', ?_⟩
      rw [ValEq]
      refine ⟨hin.type_eq, by simp, _, inOrig, by simp, by simp, rfl, rfl, ?_⟩
      exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hin
  | _, _, .load hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | load evx hl =>
      obtain ⟨pOrig, hOrig2, ev', hp⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      obtain ⟨rOrig, hl', hr⟩ := loadValue_valEq hp hl
      exact ⟨rOrig, hOrig2, .load ev' hl', hr⟩
  | _, _, .hint hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | hint evx ht =>
      obtain ⟨_, hOrig2, ev', _⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      exact ⟨_, hOrig2, .hint ev' (by rw [← haux.typed_eq]; exact ht),
        ValEq.refl_of_pointerFree (Aiur.Constant.toValue_pointerFree _)⟩
  | _, _, .neg hx, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk] at hok ev ⊢
    cases ev with
    | neg evx hop =>
      obtain ⟨inOrig, hOrig2, ev', hin⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hx hok henv evx
      obtain ⟨hop', hr⟩ := evalNeg_valEq hin hop
      exact ⟨_, hOrig2, .neg ev' hop', hr⟩
  | _, _, .binary hl hr, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk, Bool.and_eq_true] at hok ev ⊢
    cases ev with
    | binary evl evr hop =>
      obtain ⟨xOrig, hOrigM, evl', hx⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hl hok.1 henv evl
      have henvM := henv.mono evl.heap_extends evl'.heap_extends evl.heap_extends.length_le
      obtain ⟨yOrig, hOrig2, evr', hy⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hr hok.2 henvM evr
      have hx2 := hx.mono_heaps evr.heap_extends evr'.heap_extends
      obtain ⟨hop', hres⟩ := evalBinOp_valEq hx2 hy hop
      exact ⟨_, hOrig2, .binary evl' evr' hop', hres⟩
  | _, _, .letValue hv hb, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprCallsOk, Bool.and_eq_true] at hok ev ⊢
    cases ev with
    | letValue evv hm evb =>
      obtain ⟨inOrig, hOrigM, evv', hin⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hv hok.1 henv evv
      obtain ⟨bOrig, hmOrig, hbinds⟩ := matchPattern_valEq (toPESameAux haux) hin hm
      have henvM := henv.mono evv.heap_extends evv'.heap_extends evv.heap_extends.length_le
      obtain ⟨rOrig, hOrig2, evb', hres⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hb hok.2 (hbinds.append henvM) evb
      exact ⟨rOrig, hOrig2, .letValue evv' hmOrig evb', hres⟩
  | .matchValue s arms, _, .matchValue hs harms, _, _, _, _, _, _, hok, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF,
      exprCallsOk, Bool.and_eq_true] at hok ev ⊢
    cases ev with
    | matchValue evs hsel evbr =>
      obtain ⟨inOrig, hOrigM, evs', hin⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hs hok.1 henv evs
      obtain ⟨b, b', bsOrig, hszB, hrelB, rfl, hokB, hselOrig, hbinds⟩ :=
        selectArm_callRew_valEq haux hin harms hok.2 hsel
      have henvM := henv.mono evs.heap_extends evs'.heap_extends evs.heap_extends.length_le
      have _ : sizeOf b < sizeOf (Aiur.Generic.Expr.matchValue s arms) := by
        simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec]; omega
      obtain ⟨rOrig, hOrig2, evbr', hres⟩ :=
        evalExprN_callRew_valEq_backward haux hconst hcall hRew hrelB hokB (hbinds.append henvM) evbr
      exact ⟨rOrig, hOrig2, .matchValue evs' hselOrig evbr', hres⟩
termination_by e _ _ _ _ _ _ _ _ _ _ _ => sizeOf e

theorem evalArgsN_callRew_valEq_backward {wOpt wOrig : World F} {d : Nat} {p : String → Bool}
    {RewSym : String → String → Nat → Prop}
    (haux : SameAuxWorld wOpt wOrig)
    (hconst : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d → p nm = true →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig)
    (hRew : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
      {h h' : Heap F} {r : SourceValue F},
      RewSym symOrig symOpt arity →
      args.length = arity →
      EvalFn wOrig symOpt args h r h' →
      ∃ rOrig hOrig',
        EvalFn wOrig symOrig args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig) :
    ∀ {xs xs' : List Expr}, CallRewList RewSym xs xs' →
      ∀ {locOpt locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F}
        {vsOpt : List (SourceValue F)},
        exprListCallsOk [] p (xs'.map (qualifyExprF F)) = true →
        EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
        EvalArgsN wOpt d [] locOpt (xs'.map (qualifyExprF F)) hOpt1 vsOpt hOpt2 →
        ∃ vsOrig hOrig2,
          EvalArgs wOrig [] locOrig (xs.map (qualifyExprF F)) hOrig1 vsOrig hOrig2 ∧
          ValEqList hOpt2 hOrig2 hOpt2.length vsOpt vsOrig
  | [], [], .nil, _, _, _, _, _, _, _, _, .nil =>
    ⟨[], _, .nil, by simp [ValEqList]⟩
  | x :: xs, x' :: xs', .cons hhd htl, _, _, _, _, _, _, hok, henv, .cons evHd evTl => by
    simp only [List.map_cons, exprListCallsOk, Bool.and_eq_true] at hok
    obtain ⟨vOrig, hOrigM, evHd', hv⟩ :=
      evalExprN_callRew_valEq_backward haux hconst hcall hRew hhd hok.1 henv evHd
    have henvM := henv.mono evHd.heap_extends evHd'.heap_extends evHd.heap_extends.length_le
    obtain ⟨vsOrig, hOrig2, evTl', hvs⟩ :=
      evalArgsN_callRew_valEq_backward haux hconst hcall hRew htl hok.2 henvM evTl
    have hv2 := hv.mono_heaps evTl.heap_extends evTl'.heap_extends
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evHd' evTl', by rw [ValEqList]; exact ⟨hv2, hvs⟩⟩
termination_by xs _ _ _ _ _ _ _ _ _ _ _ => sizeOf xs

end

omit [Field F] [DecidableEq F] in
private theorem find_zip_nodup_mem_local :
    ∀ {ks : List String} {vs : List (SourceValue F)},
      ks.Nodup → ks.length = vs.length →
      ∀ {k v}, (k, v) ∈ ks.zip vs → (ks.zip vs).find? (·.1 == k) = some (k, v)
  | [], _, _, _, _, _, hm => nomatch hm
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | k0 :: ks, v0 :: vs, hnd, hlen, k, v, hm => by
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    simp only [List.zip_cons_cons, List.find?_cons]
    rcases hm with ⟨rfl, rfl⟩ | htl
    · simp
    · have hne : (k0 == k) = false := by
        apply beq_false_of_ne
        intro heq; subst heq
        exact hnd.1 (List.of_mem_zip htl).1
      rw [hne]
      exact find_zip_nodup_mem_local hnd.2 (by simpa using hlen) htl

private theorem evalArgs_paramVars_inv_local {world : World F} {locals : Environment F Nat}
    (hlook : ∀ k v, (k, v) ∈ locals → locals.find? (·.1 == k) = some (k, v)) :
    ∀ {ks : List String} {vs : List (SourceValue F)} {h h' : Heap F} {vals : List (SourceValue F)},
      ks.length = vs.length →
      (∀ kv ∈ ks.zip vs, kv ∈ locals) →
      EvalArgs world [] locals ((ks.map vE).map (qualifyExprF F)) h vals h' →
      vals = vs ∧ h' = h
  | [], [], _, _, _, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | k :: ks, v :: vs, h, h', _, hlen, hsub, ev => by
    simp only [List.map_cons, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | cons evhd evtl =>
      obtain ⟨hf, rfl⟩ := evalExpr_var_inv evhd
      have hmem : (k, v) ∈ locals := hsub (k, v) (by simp)
      rw [hlook k v hmem] at hf
      injection hf with hp; injection hp with _ hveq; subst hveq
      obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv_local hlook (by simpa using hlen)
        (fun kv hkv => hsub kv (by simp [hkv])) evtl
      exact ⟨rfl, rfl⟩

private theorem unique_fn_of_nodup {fns : List Fn} (hnd : (fns.map (·.name)).Nodup) :
    ∀ f g, f ∈ fns → g ∈ fns → f.name = g.name → f = g := by
  induction fns with
  | nil => intro _ _ hf; cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    intro f g hf hg hnm
    rcases List.mem_cons.mp hf with rfl | hft <;> rcases List.mem_cons.mp hg with rfl | hgt
    · rfl
    · exfalso; exact hnd.1 (hnm ▸ List.mem_map.mpr ⟨g, hgt, rfl⟩)
    · exfalso; exact hnd.1 (hnm.symm ▸ List.mem_map.mpr ⟨f, hft, rfl⟩)
    · exact ih hnd.2 f g hft hgt hnm

end HeapModuloEngine

/-! ## Section 3: Heap-Modulo & Enum-Preserving Bridges for All 4 `*PrimLink` Linkers (`S5-13`, `S5-12`) -/

section AllFourPrimLinksGen

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.1 `KernelPrimLink`: Non-Vacuous `KernelPrimBindingSpecSafe` & `KernelPrimLowerBridgeGen` -/

open KernelPrimSpec (KernelPrimContracts)
open KernelPrimLink
  (KernelPrimBinding KernelPrimConfig KernelPrimOp KernelPrimOpSpec
   activeKernelPrimBindings demandedKernelPrimAdapters kernelPrimOpExpr kernelPrimOpBody
   kernelPrimScalarNatBody lowerKernelPrimCall lowerKernelPrimExpr lowerKernelPrimExprList
   lowerKernelPrimArms lowerKernelPrimFn lowerKernelPrimOpsCore lowerKernelPrimOps
   evalFn_kernelPrimOp_sound evalExpr_kernelPrimScalarNatBody_inv lowerKernelPrimFn_plain)

/-- **Non-Vacuous Heap-Modulo `KernelPrimBindingSpecSafe` (`S5-13`)**:
replaces the uninhabitable universal `∀ h', Heap.Extends h h'` in legacy
`KernelPrimLink.KernelPrimBindingSpec.scalarNat` with existential heap-preserving `EvalFn`,
and replaces exact-heap `canonical` with `ValEq`-modulo existential `EvalFn`. -/
structure KernelPrimBindingSpecSafe (wOrig : World F) (b : KernelPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical :
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = b.op.arity →
      EvalFn wOrig b.op.qualifiedCall args h r h' →
      KernelPrimOpSpec F b.op h h' args r →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig
  scalarNat :
    b.op.isScalarNatOp = true →
    ∀ (ns : List Nat) (res : Nat) (hOrig : Heap F),
      ns.length = b.op.arity →
      (∀ n ∈ ns, n < natLimit) →
      b.op.evalScalarNat ns = some res →
      res < natLimit →
      ∃ hOrig',
        Heap.Extends hOrig hOrig' ∧
        EvalFn wOrig (qualified b.fnName) (ns.map fun (n : Nat) => .field (n : F))
          hOrig (.field (res : F)) hOrig'

/-- Demand-gated non-vacuous contract world for `lowerKernelPrimOps`. -/
structure KernelPrimIntrinsicWorldSafe (wOrig : World F) (active : List KernelPrimBinding) : Prop where
  contracts : active ≠ [] → KernelPrimContracts wOrig
  bindings_ok : ∀ b ∈ active, KernelPrimBindingSpecSafe wOrig b

/-- Adapters appended by `lowerKernelPrimOpsCore cfg fns` (empty when `active` or `cfg.enums` is empty). -/
def kernelPrimAdapters (cfg : KernelPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeKernelPrimBindings cfg
  if active.isEmpty then [] else demandedKernelPrimAdapters cfg.enums active fns

/-- Cross-world simulation obligation for enum-adapted `KernelPrim` bodies (when `cfg.enums ≠ []`
triggers `kernelPrimAdaptedBody`, calling synthesized `DataLimbList` adapters in `wOpt`).
Vacuously satisfied when no binding uses `kernelPrimAdaptedBody`. -/
def KernelPrimEnumBindSim (wOpt wOrig : World F) (cfg : KernelPrimConfig) (fns : List Fn) : Prop :=
  let active := activeKernelPrimBindings cfg
  ∀ f ∈ fns, ∀ b, active.find? (·.fnName == f.name) = some b →
    f.typeParams.isEmpty = true →
    ¬ (f.params.map Prod.snd = b.op.canonicalParamTys ∧ f.result = b.op.canonicalResultTy) →
    ¬ (b.op.isScalarNatOp = true ∧ f.params.length = b.op.arity ∧
       f.params.all (fun p => p.2 == .field) = true ∧ f.result = .field) →
    ∀ body', kernelPrimOpBody b.op f.params f.result cfg.enums = some body' →
    ∀ (argsOpt argsOrig : List (SourceValue F)) (hOpt hOrig hOpt' : Heap F) (rOpt : SourceValue F) (d : Nat),
      argsOpt.length = f.params.length →
      ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
      EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt) (qualifyExprF F body') hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        ValEq hOpt' hOrig' hOpt'.length rOpt rOrig

private def kernelPrimRewSym (bindings : List KernelPrimBinding) : String → String → Nat → Prop :=
  fun symOrig symOpt arity =>
    ∃ b ∈ bindings, qualified b.fnName = symOrig ∧ b.op.qualifiedCall = symOpt ∧ b.op.arity = arity

private theorem callRewList_length {R : String → String → Nat → Prop} :
    ∀ {xs xs' : List Expr}, CallRewList R xs xs' → xs.length = xs'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ tl => by simp [callRewList_length tl]

mutual

private theorem callRewRel_lowerKernelPrimExpr (bindings : List KernelPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ e : Expr, CallRewRel (kernelPrimRewSym bindings) e (lowerKernelPrimExpr bindings inlineOps e)
  | .call nm targs xs => by
    have hxs := callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs
    have hlen := callRewList_length hxs
    simp only [lowerKernelPrimExpr, lowerKernelPrimCall]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hfind : bindings.find? (·.fnName == nm) with
      | none => exact .call hxs
      | some b =>
        dsimp only
        split
        · exact .call hxs
        · cases hop : kernelPrimOpExpr b.op (lowerKernelPrimExprList bindings inlineOps xs) with
          | none => exact .call hxs
          | some e' =>
            simp only [Option.getD_some]
            unfold kernelPrimOpExpr at hop
            split at hop
            · next har =>
              injection hop with he; subst he
              have hbMem := List.mem_of_find?_eq_some hfind
              have hbNm : b.fnName = nm := by
                have := List.find?_some hfind; simpa [beq_iff_eq] using this
              have hqNm := qualifyName_eq_of_no_colon (hbNm ▸ hNoCol b hbMem)
              refine .callRename ?_ hxs
              refine ⟨b, hbMem, ?_, ?_, (beq_iff_eq.mp har).symm.trans hlen.symm⟩
              · rw [hcond.2, hqNm, hbNm]; simp [instanceName, Instance.symbol]
              · simp [instanceName, Instance.symbol, KernelPrimLink.qualifyName_kernelPrimOp]
            · cases hop
    · exact .call hxs
  | .literal n => .literal n
  | .var x => .var x
  | .global nm ty => .global nm ty
  | .control k b => .control k b
  | .tuple xs => .tuple (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .array xs => .array (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .construct _ _ _ xs => .construct (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .constructAs _ _ _ xs => .constructAs (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .record _ xs => .record (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .update _ xs => .update (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .builtin _ xs => .builtin (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)
  | .repeat x _ => .«repeat» (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .index x _ => .index (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .slice x _ _ => .slice (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .member x _ => .member (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .project x _ => .project (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .store x => .store (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .load x => .load (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .hint _ x _ => .hint (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .neg x => .neg (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
  | .binary _ l r => .binary (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol l)
      (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol r)
  | .letValue _ v b => .letValue (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol v)
      (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol b)
  | .matchValue s arms => .matchValue (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol s)
      (callRewArms_lowerKernelPrimArms bindings inlineOps hNoCol arms)

private theorem callRewList_lowerKernelPrimExprList (bindings : List KernelPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ xs : List Expr, CallRewList (kernelPrimRewSym bindings) xs
      (lowerKernelPrimExprList bindings inlineOps xs)
  | [] => .nil
  | x :: xs => .cons (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol x)
      (callRewList_lowerKernelPrimExprList bindings inlineOps hNoCol xs)

private theorem callRewArms_lowerKernelPrimArms (bindings : List KernelPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ arms : List (Pat × Expr), CallRewArms (kernelPrimRewSym bindings) arms
      (lowerKernelPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest => .cons (callRewRel_lowerKernelPrimExpr bindings inlineOps hNoCol b)
      (callRewArms_lowerKernelPrimArms bindings inlineOps hNoCol rest)

end

private theorem lowerKernelPrimFn_name_params (bindings : List KernelPrimBinding) (inlineOps : Bool)
    (f : Fn) (enums : List Aiur.Generic.EnumDecl) :
    (lowerKernelPrimFn bindings inlineOps f enums).name = f.name ∧
    (lowerKernelPrimFn bindings inlineOps f enums).params = f.params := by
  unfold lowerKernelPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b => dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- **Enum-Preserving & Heap-Modulo `KernelPrim` Bridge (`S5-13`)**:
NO `noEnums : cfg.enums = []` restriction, uses `KernelPrimIntrinsicWorldSafe` (existential
`scalarNat`, NO universal `∀ h'`) and `WorldProvidesFnsSim` (inhabitable on real `Generic.Source F`). -/
structure KernelPrimLowerBridgeGen
    (wPruned : World F) (cfg : KernelPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerKernelPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerKernelPrimOpsCore cfg fns)
  midSame : WorldProvidesFnsSame wPruned wMid (lowerKernelPrimOpsCore cfg fns)
  origSim : WorldProvidesFnsSim wMid wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerKernelPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ExtPrepareValEq wMid wOrig (lowerKernelPrimOpsCore cfg fns)
  constOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    exprCallsOk [] (notAdapterCall (kernelPrimAdapters cfg fns)) body = true
  extCallsOk : ∀ nm args types locals body,
    (∀ g ∈ lowerKernelPrimOpsCore cfg fns, qualified g.name ≠ nm) →
    wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (kernelPrimAdapters cfg fns)) body = true
  fnCallsOk : ∀ f ∈ fns,
    let active := activeKernelPrimBindings cfg
    (∀ b, active.find? (·.fnName == f.name) = some b →
      f.typeParams.isEmpty = true →
      (kernelPrimOpBody b.op f.params f.result cfg.enums).isSome →
      (f.params.map Prod.snd = b.op.canonicalParamTys ∧ f.result = b.op.canonicalResultTy) ∨
      (b.op.isScalarNatOp = true ∧ f.params.length = b.op.arity ∧
       f.params.all (fun p => p.2 == .field) = true ∧ f.result = .field)) →
    exprCallsOk [] (notAdapterCall (kernelPrimAdapters cfg fns))
      (qualifyExprF F (lowerKernelPrimFn active cfg.inlineOps f cfg.enums).body) = true
  intrinsicWorld : KernelPrimIntrinsicWorldSafe wOrig (activeKernelPrimBindings cfg)
  enumBindSim : KernelPrimEnumBindSim wMid wOrig cfg fns

theorem KernelPrimLowerBridgeGen.backward
    {wPruned wOrig : World F} {cfg : KernelPrimConfig} {fns : List Fn}
    (bridge : KernelPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    (hNotAdap : notAdapterCall (kernelPrimAdapters cfg fns) nm = true)
    (hArgs : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (ev : EvalFn wPruned nm argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig nm argsOrig hOrig rOrig hOrig' ∧
      ValEq hOpt' hOrig' hOpt'.length rOpt rOrig := by
  have evMid : EvalFn bridge.wMid nm argsOpt hOpt rOpt hOpt' := by
    have hPH := bridge.prunedHas
    have hEPM := bridge.extPM
    unfold lowerKernelPrimOps at hPH hEPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPH hEPM
      have hsub : WorldSub wPruned bridge.wMid := by
        refine ⟨bridge.auxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerKernelPrimOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨ts, loc, bod⟩
          obtain ⟨rfl, _, rfl, rfl⟩ := hPH f hf args' ts loc bod hprep
          exact bridge.midSame f hf args' _ hprep
        · exact hEPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPH hEPM
      exact pruneUnreachable_backward_same bridge.auxPM bridge.midSame hEPM hPH ev
  have hMH := bridge.midHas
  have hEMO := bridge.extMO
  have hECO := bridge.extCallsOk
  unfold lowerKernelPrimOpsCore at hMH hEMO hECO
  by_cases hempty : (activeKernelPrimBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hMH hEMO hECO
    have hNoAdap : kernelPrimAdapters cfg fns = [] := by simp [kernelPrimAdapters, hempty]
    have hMH' : WorldHasFns bridge.wMid (fns ++ []) := by simpa using hMH
    have hEMO' : ExtPrepareValEq bridge.wMid wOrig (fns ++ []) := by simpa using hEMO
    have hECO' : ∀ nm args types locals body,
        (∀ g ∈ fns ++ [], qualified g.name ≠ nm) →
        bridge.wMid.prepare nm args = .ok (types, locals, body) →
        exprCallsOk types (notAdapterCall []) body = true := by
      intro nm' args' ts loc bod hnot hprep
      simpa [hNoAdap] using hECO nm' args' ts loc bod (by simpa using hnot) hprep
    have hConst0 : ∀ nm ty pat body, bridge.wMid.constant nm ty = .ok pat →
        Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] (notAdapterCall []) body = true := by
      intro nm' ty pat bod hc ht; simpa [hNoAdap] using bridge.constOk nm' ty pat bod hc ht
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO
      (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩) hMH' hEMO' hConst0 hECO' bridge.plain ?_
      (by simpa [hNoAdap] using hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt _ hvs hcall evBody
    obtain rfl : f = f' := unique_fn_of_nodup bridge.ndNames f f' hf hf' hnm.symm
    have hok : exprCallsOk [] (notAdapterCall []) (qualifyExprF F f.body) = true :=
      CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
    obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
      evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall hok (EnvValEq.zip hvs) evBody
    exact ⟨rOrig, hOrig', .intro (bridge.origSim f hf aOpt aOrig h1 h2 resOpt prepOpt hvs) evOrig, hr⟩
  · have hemptyF : (activeKernelPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte] at hMH hEMO hECO
    set active := activeKernelPrimBindings cfg
    set adapters := demandedKernelPrimAdapters cfg.enums active fns
    set fns' := fns.map fun f => lowerKernelPrimFn active cfg.inlineOps f cfg.enums
    have hAdapEq : kernelPrimAdapters cfg fns = adapters := by
      simp [kernelPrimAdapters, active, adapters, hemptyF]
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns' := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerKernelPrimFn_name_params active cfg.inlineOps f cfg.enums
    have hPlainOpt : ∀ f' ∈ fns', isPlainExpr f'.body = true := by
      intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerKernelPrimFn_plain active cfg.inlineOps cfg.enums (bridge.plain f hf)
    have hConst0 := hAdapEq ▸ bridge.constOk
    have hECO0 := hAdapEq ▸ hECO
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO hrel hMH hEMO
      hConst0 hECO0 hPlainOpt ?_ (hAdapEq ▸ hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt hlenOpt hvs hcall evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerKernelPrimFn_name_params active cfg.inlineOps g cfg.enums).1.symm.trans hnm
    have hgf : g = f := unique_fn_of_nodup bridge.ndNames g f hg hf hgnm
    subst hgf
    have hRewSym : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
        {ha hb : Heap F} {rv : SourceValue F},
        kernelPrimRewSym active symOrig symOpt arity → args.length = arity →
        EvalFn wOrig symOpt args ha rv hb →
        ∃ rOrig hOrig', EvalFn wOrig symOrig args ha rOrig hOrig' ∧ ValEq hb hOrig' hb.length rv rOrig := by
      rintro symOrig symOpt arity args ha hb rv ⟨b, hbMem, rfl, rfl, rfl⟩ hlen evCal
      have hne : active ≠ [] := List.ne_nil_of_mem hbMem
      have ⟨_, hopSpec⟩ := evalFn_kernelPrimOp_sound (bridge.intrinsicWorld.contracts hne) evCal
      exact (bridge.intrinsicWorld.bindings_ok b hbMem).canonical args ha hb rv hlen evCal hopSpec
    have hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false :=
      fun b hb => (bridge.intrinsicWorld.bindings_ok b hb).noColon
    have hFallback : (∀ b, active.find? (·.fnName == g.name) = some b →
        g.typeParams.isEmpty = true → (kernelPrimOpBody b.op g.params g.result cfg.enums).isSome →
        (g.params.map Prod.snd = b.op.canonicalParamTys ∧ g.result = b.op.canonicalResultTy) ∨
        (b.op.isScalarNatOp = true ∧ g.params.length = b.op.arity ∧
         g.params.all (fun p => p.2 == .field) = true ∧ g.result = .field)) →
        (lowerKernelPrimFn active cfg.inlineOps g cfg.enums).body =
          lowerKernelPrimExpr active cfg.inlineOps g.body →
        ∃ rOrig hOrig', EvalFn wOrig (qualified g.name) aOrig h2 rOrig hOrig' ∧
          ValEq h1' hOrig' h1'.length r1 rOrig := by
      intro hCond hEqBody
      have hok : exprCallsOk [] (notAdapterCall adapters)
          (qualifyExprF F (lowerKernelPrimExpr active cfg.inlineOps g.body)) = true := by
        rw [← hEqBody]; exact hAdapEq ▸ bridge.fnCallsOk g hg hCond
      rw [hEqBody] at evBody
      obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
        evalExprN_callRew_valEq_backward bridge.auxMO hConst0 hcall hRewSym
          (callRewRel_lowerKernelPrimExpr active cfg.inlineOps hNoCol g.body)
          hok (EnvValEq.zip hvs) evBody
      have hprepG : bridge.wMid.prepare (qualified g.name) aOpt = .ok resOpt := by
        simpa [(lowerKernelPrimFn_name_params active cfg.inlineOps g cfg.enums).1] using prepOpt
      exact ⟨rOrig, hOrig', .intro (bridge.origSim g hg aOpt aOrig h1 h2 resOpt hprepG hvs) evOrig, hr⟩
    cases hfind : active.find? (·.fnName == g.name) with
    | none =>
      exact hFallback (fun _ hb => by rw [hfind] at hb; cases hb) (by simp [lowerKernelPrimFn, hfind])
    | some b =>
      cases htp : g.typeParams.isEmpty with
      | false =>
        exact hFallback (fun _ _ h => by rw [htp] at h; cases h)
          (by simp [lowerKernelPrimFn, hfind, htp])
      | true =>
        cases hbody : kernelPrimOpBody b.op g.params g.result cfg.enums with
        | none =>
          exact hFallback (fun b' hb' _ hs => by
              rw [hfind] at hb'; injection hb' with hEq; subst hEq; rw [hbody] at hs; simp at hs)
            (by simp [lowerKernelPrimFn, hfind, htp, hbody])
        | some body' =>
          have hBodyEq : (lowerKernelPrimFn active cfg.inlineOps g cfg.enums).body = body' := by
            simp [lowerKernelPrimFn, hfind, htp, hbody]
          have hbMem : b ∈ active := List.mem_of_find?_eq_some hfind
          have hneNil : active ≠ [] := List.ne_nil_of_mem hbMem
          have hbNm : b.fnName = g.name := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          have hbSpec := bridge.intrinsicWorld.bindings_ok b hbMem
          by_cases hCanon : g.params.map Prod.snd = b.op.canonicalParamTys ∧ g.result = b.op.canonicalResultTy
          · have hok : exprCallsOk [] (notAdapterCall adapters) (qualifyExprF F body') = true := by
              rw [← hBodyEq]
              exact hAdapEq ▸ bridge.fnCallsOk g hg (fun b' hb' _ _ => by
                rw [hfind] at hb'; injection hb' with hEq; subst hEq; exact Or.inl hCanon)
            rw [hBodyEq] at evBody
            obtain ⟨rMid, hOrigMid, evOrig, hrMid⟩ :=
              evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall hok (EnvValEq.zip hvs) evBody
            have hbodyC : body' = callE b.op.qualifiedCall (g.params.map fun p => vE p.1) := by
              unfold kernelPrimOpBody at hbody
              simp only [hCanon.1, hCanon.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                Option.some.injEq] at hbody
              exact hbody.symm
            rw [hbodyC] at evOrig
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
              KernelPrimLink.qualifyName_kernelPrimOp, map_qualifyExprF] at evOrig
            obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evOrig
            have hlenOrig : aOrig.length = g.params.length :=
              (PartialEvalProof.ValEqList.length_eq hvs).symm.trans hlenOpt
            have hlenMap : (g.params.map Prod.fst).length = aOrig.length := by simp [hlenOrig]
            have hlook : ∀ k v, (k, v) ∈ (g.params.map Prod.fst).zip aOrig →
                ((g.params.map Prod.fst).zip aOrig).find? (·.1 == k) = some (k, v) :=
              fun _ _ hm => find_zip_nodup_mem_local (bridge.ndParams g hg) hlenMap hm
            have hmapEq : (g.params.map fun p => vE p.1) = (g.params.map Prod.fst).map vE := by
              rw [List.map_map]; rfl
            rw [hmapEq] at eva
            obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv_local hlook hlenMap (fun _ h => h) eva
            have har : vals.length = b.op.arity := by
              have hpLen : g.params.length = b.op.arity := by
                have := congrArg List.length hCanon.1
                simp only [List.length_map, KernelPrimOp.canonicalParamTys_length] at this
                exact this
              exact hlenOrig.trans hpLen
            have ⟨_, hopSpec⟩ := evalFn_kernelPrimOp_sound (bridge.intrinsicWorld.contracts hneNil) hcal
            obtain ⟨rOrig, hOrig2, calOrig, hrOrig⟩ := hbSpec.canonical vals hm hOrigMid rMid har hcal hopSpec
            rw [hbNm] at calOrig
            exact ⟨rOrig, hOrig2, calOrig, valEq_trans hrMid hrOrig⟩
          · by_cases hSc : b.op.isScalarNatOp = true ∧ g.params.length = b.op.arity ∧
                g.params.all (fun p => p.2 == .field) = true ∧ g.result = .field
            · have hok : exprCallsOk [] (notAdapterCall adapters) (qualifyExprF F body') = true := by
                rw [← hBodyEq]
                exact hAdapEq ▸ bridge.fnCallsOk g hg (fun b' hb' _ _ => by
                  rw [hfind] at hb'; injection hb' with hEq; subst hEq; exact Or.inr hSc)
              rw [hBodyEq] at evBody
              obtain ⟨rMid, hOrigMid, evOrig, hrMid⟩ :=
                evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall hok (EnvValEq.zip hvs) evBody
              have hScBody : kernelPrimScalarNatBody b.op (g.params.map Prod.fst) = some body' := by
                unfold kernelPrimOpBody at hbody
                have hcFalse : (g.params.map Prod.snd == b.op.canonicalParamTys &&
                    g.result == b.op.canonicalResultTy) = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  exact not_and_or.mp hCanon
                rw [hcFalse] at hbody
                simp only [Bool.false_eq_true, ↓reduceIte, hSc.1, hSc.2.1, hSc.2.2.1,
                  hSc.2.2.2, beq_self_eq_true, Bool.and_self] at hbody
                exact hbody
              have hlenOrig : aOrig.length = (g.params.map Prod.fst).length := by
                simp [(PartialEvalProof.ValEqList.length_eq hvs).symm.trans hlenOpt]
              obtain ⟨ns, res, hnsLen, hnsLim, hev, hresLim, haEq, hrMidEq, _⟩ :=
                evalExpr_kernelPrimScalarNatBody_inv (bridge.intrinsicWorld.contracts hneNil)
                  (bridge.ndParams g hg) hlenOrig hScBody evOrig
              subst haEq; subst hrMidEq
              obtain ⟨hOrig2, _, evFnOrig⟩ := hbSpec.scalarNat hSc.1 ns res h2 hnsLen hnsLim hev hresLim
              have hr1Eq : r1 = .field (res : F) := by
                cases r1 <;> simp [ValEq] at hrMid
                exact congrArg Value.field hrMid
              subst hr1Eq
              rw [hbNm] at evFnOrig
              exact ⟨.field (res : F), hOrig2, evFnOrig, by rw [ValEq]⟩
            · rw [hBodyEq] at evBody
              exact bridge.enumBindSim g hg b hfind htp hCanon hSc body' hbody
                aOpt aOrig h1 h2 h1' r1 d hlenOpt hvs evBody

theorem KernelPrimLowerBridgeGen.backward_fields
    {wPruned wOrig : World F} {cfg : KernelPrimConfig} {fns : List Fn}
    (bridge : KernelPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {xs : List F} {hOpt hOrig hOpt' : Heap F} {y : F}
    (hNotAdap : notAdapterCall (kernelPrimAdapters cfg fns) nm = true)
    (ev : EvalFn wPruned nm (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig', EvalFn wOrig nm (xs.map Value.field) hOrig (.field y) hOrig' := by
  have hArgs : ValEqList hOpt hOrig hOpt.length (xs.map Value.field) (xs.map Value.field) :=
    PartialEvalProof.ValEqList.refl_of_pointerFree (by simp [Value.pointerFree])
  obtain ⟨rOrig, hOrig', evOrig, hr⟩ := bridge.backward hNotAdap hArgs ev
  have hrEq : Value.field y = rOrig :=
    PartialEvalProof.ValEq.eq_of_pointerFree (by simp [Value.pointerFree]) hr
  subst hrEq
  exact ⟨hOrig', evOrig⟩

/-! ### 3.2 `BytesPrimLink`: Enum-Preserving & Heap-Modulo `BytesPrimLowerBridgeGen` -/

open BytesPrimSpec (BytesPrimContracts)
open BytesPrimLink
  (BytesPrimBinding BytesPrimConfig BytesPrimOp BytesPrimOpSpec
   activeBytesPrimBindings demandedBytesPrimAdapters bytesPrimOpExpr bytesPrimOpBody
   lowerBytesPrimCall lowerBytesPrimExpr lowerBytesPrimExprList lowerBytesPrimArms
   lowerBytesPrimFn lowerBytesPrimOpsCore lowerBytesPrimOps
   evalFn_bytesPrimOp_sound lowerBytesPrimFn_plain)

/-- Heap-modulo existential binding spec for `BytesPrimLink` (`S5-13`). -/
structure BytesPrimBindingSpecSafe (wOrig : World F) (b : BytesPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical :
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = b.op.arity →
      EvalFn wOrig b.op.qualifiedCall args h r h' →
      BytesPrimOpSpec b.op args h h' r →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig

structure BytesPrimIntrinsicWorldSafe (wOrig : World F) (active : List BytesPrimBinding) : Prop where
  contracts : active ≠ [] → BytesPrimContracts wOrig
  bindings_ok : ∀ b ∈ active, BytesPrimBindingSpecSafe wOrig b

def bytesPrimAdapters (cfg : BytesPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeBytesPrimBindings cfg
  if active.isEmpty then []
  else if cfg.useIxvmStreamAdapters then demandedBytesPrimAdapters cfg.enums true active fns
  else []

/-- Cross-world simulation for enum/struct-adapted `BytesPrim` bodies (`cfg.enums ≠ []`). -/
def BytesPrimEnumBindSim (wOpt wOrig : World F) (cfg : BytesPrimConfig) (fns : List Fn) : Prop :=
  let active := activeBytesPrimBindings cfg
  ∀ f ∈ fns, ∀ b, active.find? (·.fnName == f.name) = some b →
    f.typeParams.isEmpty = true →
    ¬ (f.params.map Prod.snd = b.op.canonicalParamTys ∧ f.result = b.op.canonicalResultTy) →
    ∀ body', bytesPrimOpBody b.op f.params f.result cfg.enums cfg.useIxvmStreamAdapters = some body' →
    ∀ (argsOpt argsOrig : List (SourceValue F)) (hOpt hOrig hOpt' : Heap F) (rOpt : SourceValue F) (d : Nat),
      argsOpt.length = f.params.length →
      ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
      EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt) (qualifyExprF F body') hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        ValEq hOpt' hOrig' hOpt'.length rOpt rOrig

private def bytesPrimRewSym (bindings : List BytesPrimBinding) : String → String → Nat → Prop :=
  fun symOrig symOpt arity =>
    ∃ b ∈ bindings, qualified b.fnName = symOrig ∧ b.op.qualifiedCall = symOpt ∧ b.op.arity = arity

mutual

private theorem callRewRel_lowerBytesPrimExpr (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ e : Expr, CallRewRel (bytesPrimRewSym bindings) e (lowerBytesPrimExpr bindings inlineOps e)
  | .call nm targs xs => by
    have hxs := callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs
    have hlen := callRewList_length hxs
    simp only [lowerBytesPrimExpr, lowerBytesPrimCall]
    split
    · cases hfind : bindings.find? (·.fnName == nm) with
      | none => exact .call hxs
      | some b =>
        dsimp only
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          cases hop : bytesPrimOpExpr b.op (lowerBytesPrimExprList bindings inlineOps xs) with
          | none => exact .call hxs
          | some e' =>
            simp only [Option.getD_some]
            unfold bytesPrimOpExpr at hop
            split at hop
            · next har =>
              injection hop with he; subst he
              have hbMem := List.mem_of_find?_eq_some hfind
              have hbNm : b.fnName = nm := by
                have := List.find?_some hfind; simpa [beq_iff_eq] using this
              have hqNm := qualifyName_eq_of_no_colon (hbNm ▸ hNoCol b hbMem)
              refine .callRename ?_ hxs
              refine ⟨b, hbMem, ?_, ?_, (beq_iff_eq.mp har).symm.trans hlen.symm⟩
              · rw [hcond.2, hqNm, hbNm]; simp [instanceName, Instance.symbol]
              · simp [instanceName, Instance.symbol, BytesPrimLink.qualifyName_bytesPrimOp]
            · cases hop
        · exact .call hxs
    · exact .call hxs
  | .literal n => .literal n
  | .var x => .var x
  | .global nm ty => .global nm ty
  | .control k b => .control k b
  | .tuple xs => .tuple (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .array xs => .array (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .construct _ _ _ xs => .construct (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .constructAs _ _ _ xs => .constructAs (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .record _ xs => .record (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .update _ xs => .update (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .builtin _ xs => .builtin (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)
  | .repeat x _ => .«repeat» (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .index x _ => .index (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .slice x _ _ => .slice (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .member x _ => .member (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .project x _ => .project (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .store x => .store (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .load x => .load (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .hint _ x _ => .hint (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .neg x => .neg (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
  | .binary _ l r => .binary (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol l)
      (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol r)
  | .letValue _ v b => .letValue (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol v)
      (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol b)
  | .matchValue s arms => .matchValue (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol s)
      (callRewArms_lowerBytesPrimArms bindings inlineOps hNoCol arms)

private theorem callRewList_lowerBytesPrimExprList (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ xs : List Expr, CallRewList (bytesPrimRewSym bindings) xs
      (lowerBytesPrimExprList bindings inlineOps xs)
  | [] => .nil
  | x :: xs => .cons (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol x)
      (callRewList_lowerBytesPrimExprList bindings inlineOps hNoCol xs)

private theorem callRewArms_lowerBytesPrimArms (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ arms : List (Pat × Expr), CallRewArms (bytesPrimRewSym bindings) arms
      (lowerBytesPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest => .cons (callRewRel_lowerBytesPrimExpr bindings inlineOps hNoCol b)
      (callRewArms_lowerBytesPrimArms bindings inlineOps hNoCol rest)

end

private theorem lowerBytesPrimFn_name_params (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (f : Fn) (enums : List Aiur.Generic.EnumDecl) (useIxvm : Bool := false) :
    (lowerBytesPrimFn bindings inlineOps f enums useIxvm).name = f.name ∧
    (lowerBytesPrimFn bindings inlineOps f enums useIxvm).params = f.params := by
  unfold lowerBytesPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b => dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- **Enum-Preserving & Heap-Modulo `BytesPrim` Bridge (`S5-13`)**:
NO `noEnums : cfg.enums = []` restriction (supports arbitrary `cfg.enums ≠ []` and optional
`WitnessIO` stream adapters when `cfg.useIxvmStreamAdapters = true`). -/
structure BytesPrimLowerBridgeGen
    (wPruned : World F) (cfg : BytesPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerBytesPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerBytesPrimOpsCore cfg fns)
  midSame : WorldProvidesFnsSame wPruned wMid (lowerBytesPrimOpsCore cfg fns)
  origSim : WorldProvidesFnsSim wMid wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerBytesPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ExtPrepareValEq wMid wOrig (lowerBytesPrimOpsCore cfg fns)
  constOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    exprCallsOk [] (notAdapterCall (bytesPrimAdapters cfg fns)) body = true
  extCallsOk : ∀ nm args types locals body,
    (∀ g ∈ lowerBytesPrimOpsCore cfg fns, qualified g.name ≠ nm) →
    wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (bytesPrimAdapters cfg fns)) body = true
  fnCallsOk : ∀ f ∈ fns,
    let active := activeBytesPrimBindings cfg
    (∀ b, active.find? (·.fnName == f.name) = some b →
      f.typeParams.isEmpty = true →
      (bytesPrimOpBody b.op f.params f.result cfg.enums cfg.useIxvmStreamAdapters).isSome →
      f.params.map Prod.snd = b.op.canonicalParamTys ∧ f.result = b.op.canonicalResultTy) →
    exprCallsOk [] (notAdapterCall (bytesPrimAdapters cfg fns))
      (qualifyExprF F (lowerBytesPrimFn active cfg.inlineOps f cfg.enums cfg.useIxvmStreamAdapters).body) = true
  intrinsicWorld : BytesPrimIntrinsicWorldSafe wOrig (activeBytesPrimBindings cfg)
  enumBindSim : BytesPrimEnumBindSim wMid wOrig cfg fns

theorem BytesPrimLowerBridgeGen.backward
    {wPruned wOrig : World F} {cfg : BytesPrimConfig} {fns : List Fn}
    (bridge : BytesPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    (hNotAdap : notAdapterCall (bytesPrimAdapters cfg fns) nm = true)
    (hArgs : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (ev : EvalFn wPruned nm argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig nm argsOrig hOrig rOrig hOrig' ∧
      ValEq hOpt' hOrig' hOpt'.length rOpt rOrig := by
  have evMid : EvalFn bridge.wMid nm argsOpt hOpt rOpt hOpt' := by
    have hPH := bridge.prunedHas; have hEPM := bridge.extPM
    unfold lowerBytesPrimOps at hPH hEPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPH hEPM
      refine evalFn_of_worldSub ⟨bridge.auxPM, fun nm' args' res hprep => ?_⟩ ev
      by_cases hex : ∃ f ∈ lowerBytesPrimOpsCore cfg fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨ts, loc, bod⟩
        obtain ⟨rfl, _, rfl, rfl⟩ := hPH f hf args' ts loc bod hprep
        exact bridge.midSame f hf args' _ hprep
      · exact hEPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    | some roots =>
      rw [hroots] at hPH hEPM
      exact pruneUnreachable_backward_same bridge.auxPM bridge.midSame hEPM hPH ev
  have hMH := bridge.midHas; have hEMO := bridge.extMO; have hECO := bridge.extCallsOk
  unfold lowerBytesPrimOpsCore at hMH hEMO hECO
  by_cases hempty : (activeBytesPrimBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hMH hEMO hECO
    have hNoAdap : bytesPrimAdapters cfg fns = [] := by simp [bytesPrimAdapters, hempty]
    have hConst0 : ∀ nm ty pat body, bridge.wMid.constant nm ty = .ok pat →
        Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] (notAdapterCall []) body = true :=
      fun nm' ty pat bod hc ht => by simpa [hNoAdap] using bridge.constOk nm' ty pat bod hc ht
    have hECO0 : ∀ nm args types locals body,
        (∀ g ∈ fns ++ [], qualified g.name ≠ nm) →
        bridge.wMid.prepare nm args = .ok (types, locals, body) →
        exprCallsOk types (notAdapterCall []) body = true :=
      fun nm' a ts l b hn hp => by simpa [hNoAdap] using hECO nm' a ts l b (by simpa using hn) hp
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO
      (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩) (by simpa using hMH) (by simpa using hEMO)
      hConst0 hECO0 bridge.plain ?_ (by simpa [hNoAdap] using hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt _ hvs hcall evBody
    obtain rfl : f = f' := unique_fn_of_nodup bridge.ndNames f f' hf hf' hnm.symm
    obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
      evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall
        (CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _)
        (EnvValEq.zip hvs) evBody
    exact ⟨rOrig, hOrig', .intro (bridge.origSim f hf aOpt aOrig h1 h2 resOpt prepOpt hvs) evOrig, hr⟩
  · have hemptyF : (activeBytesPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte] at hMH hEMO hECO
    set active := activeBytesPrimBindings cfg
    set adapters := bytesPrimAdapters cfg fns
    set fns' := fns.map fun f => lowerBytesPrimFn active cfg.inlineOps f cfg.enums cfg.useIxvmStreamAdapters
    have hCoreEq :
        (if cfg.useIxvmStreamAdapters = true then
            fns' ++ demandedBytesPrimAdapters cfg.enums true active fns
          else fns') = fns' ++ adapters := by
      cases hu : cfg.useIxvmStreamAdapters with
      | false => simp [adapters, bytesPrimAdapters, active, hemptyF, hu]
      | true => simp [adapters, bytesPrimAdapters, active, hemptyF, hu]
    rw [hCoreEq] at hMH hEMO hECO
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns' := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ =>
        lowerBytesPrimFn_name_params active cfg.inlineOps f cfg.enums cfg.useIxvmStreamAdapters
    have hPlainOpt : ∀ f' ∈ fns', isPlainExpr f'.body = true := by
      intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerBytesPrimFn_plain active cfg.inlineOps cfg.enums cfg.useIxvmStreamAdapters (bridge.plain f hf)
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO hrel
      hMH hEMO bridge.constOk hECO hPlainOpt ?_ hNotAdap hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt hlenOpt hvs hcall evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerBytesPrimFn_name_params active cfg.inlineOps g cfg.enums cfg.useIxvmStreamAdapters).1.symm.trans hnm
    have hgf : g = f := unique_fn_of_nodup bridge.ndNames g f hg hf hgnm
    subst hgf
    have hRewSym : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
        {ha hb : Heap F} {rv : SourceValue F},
        bytesPrimRewSym active symOrig symOpt arity → args.length = arity →
        EvalFn wOrig symOpt args ha rv hb →
        ∃ rOrig hOrig', EvalFn wOrig symOrig args ha rOrig hOrig' ∧ ValEq hb hOrig' hb.length rv rOrig := by
      rintro symOrig symOpt arity args ha hb rv ⟨b, hbMem, rfl, rfl, rfl⟩ hlen evCal
      have hne : active ≠ [] := List.ne_nil_of_mem hbMem
      have hopSpec := evalFn_bytesPrimOp_sound (bridge.intrinsicWorld.contracts hne) evCal
      exact (bridge.intrinsicWorld.bindings_ok b hbMem).canonical args ha hb rv hlen evCal hopSpec
    have hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false :=
      fun b hb => (bridge.intrinsicWorld.bindings_ok b hb).noColon
    have hFallback : (∀ b, active.find? (·.fnName == g.name) = some b →
        g.typeParams.isEmpty = true →
        (bytesPrimOpBody b.op g.params g.result cfg.enums cfg.useIxvmStreamAdapters).isSome →
        g.params.map Prod.snd = b.op.canonicalParamTys ∧ g.result = b.op.canonicalResultTy) →
        (lowerBytesPrimFn active cfg.inlineOps g cfg.enums cfg.useIxvmStreamAdapters).body =
          lowerBytesPrimExpr active cfg.inlineOps g.body →
        ∃ rOrig hOrig', EvalFn wOrig (qualified g.name) aOrig h2 rOrig hOrig' ∧
          ValEq h1' hOrig' h1'.length r1 rOrig := by
      intro hCond hEqBody
      have hok : exprCallsOk [] (notAdapterCall adapters)
          (qualifyExprF F (lowerBytesPrimExpr active cfg.inlineOps g.body)) = true := by
        rw [← hEqBody]; exact bridge.fnCallsOk g hg hCond
      rw [hEqBody] at evBody
      obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
        evalExprN_callRew_valEq_backward bridge.auxMO bridge.constOk hcall hRewSym
          (callRewRel_lowerBytesPrimExpr active cfg.inlineOps hNoCol g.body)
          hok (EnvValEq.zip hvs) evBody
      have hprepG : bridge.wMid.prepare (qualified g.name) aOpt = .ok resOpt := by
        simpa [(lowerBytesPrimFn_name_params active cfg.inlineOps g cfg.enums cfg.useIxvmStreamAdapters).1] using prepOpt
      exact ⟨rOrig, hOrig', .intro (bridge.origSim g hg aOpt aOrig h1 h2 resOpt hprepG hvs) evOrig, hr⟩
    cases hfind : active.find? (·.fnName == g.name) with
    | none =>
      exact hFallback (fun _ hb => by rw [hfind] at hb; cases hb) (by simp [lowerBytesPrimFn, hfind])
    | some b =>
      cases htp : g.typeParams.isEmpty with
      | false =>
        exact hFallback (fun _ _ h => by rw [htp] at h; cases h)
          (by simp [lowerBytesPrimFn, hfind, htp])
      | true =>
        cases hbody : bytesPrimOpBody b.op g.params g.result cfg.enums cfg.useIxvmStreamAdapters with
        | none =>
          exact hFallback (fun b' hb' _ hs => by
              rw [hfind] at hb'; injection hb' with hEq; subst hEq; rw [hbody] at hs; simp at hs)
            (by simp [lowerBytesPrimFn, hfind, htp, hbody])
        | some body' =>
          have hBodyEq : (lowerBytesPrimFn active cfg.inlineOps g cfg.enums cfg.useIxvmStreamAdapters).body = body' := by
            simp [lowerBytesPrimFn, hfind, htp, hbody]
          have hbMem : b ∈ active := List.mem_of_find?_eq_some hfind
          have hneNil : active ≠ [] := List.ne_nil_of_mem hbMem
          have hbNm : b.fnName = g.name := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          have hbSpec := bridge.intrinsicWorld.bindings_ok b hbMem
          by_cases hCanon : g.params.map Prod.snd = b.op.canonicalParamTys ∧ g.result = b.op.canonicalResultTy
          · have hok : exprCallsOk [] (notAdapterCall adapters) (qualifyExprF F body') = true := by
              rw [← hBodyEq]
              exact bridge.fnCallsOk g hg (fun b' hb' _ _ => by
                rw [hfind] at hb'; injection hb' with hEq; subst hEq; exact hCanon)
            rw [hBodyEq] at evBody
            obtain ⟨rMid, hOrigMid, evOrig, hrMid⟩ :=
              evalExprN_valEq_transfer_guarded bridge.auxMO bridge.constOk hcall hok
                (EnvValEq.zip hvs) evBody
            have hbodyC : body' = callE b.op.qualifiedCall (g.params.map fun p => vE p.1) := by
              unfold bytesPrimOpBody at hbody
              split at hbody
              · cases hbody
              · simp only [hCanon.1, hCanon.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Option.some.injEq] at hbody
                exact hbody.symm
            rw [hbodyC] at evOrig
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
              BytesPrimLink.qualifyName_bytesPrimOp, map_qualifyExprF] at evOrig
            obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evOrig
            have hlenOrig : aOrig.length = g.params.length :=
              (PartialEvalProof.ValEqList.length_eq hvs).symm.trans hlenOpt
            have hlenMap : (g.params.map Prod.fst).length = aOrig.length := by simp [hlenOrig]
            have hlook : ∀ k v, (k, v) ∈ (g.params.map Prod.fst).zip aOrig →
                ((g.params.map Prod.fst).zip aOrig).find? (·.1 == k) = some (k, v) :=
              fun _ _ hm => find_zip_nodup_mem_local (bridge.ndParams g hg) hlenMap hm
            have hmapEq : (g.params.map fun p => vE p.1) = (g.params.map Prod.fst).map vE := by
              rw [List.map_map]; rfl
            rw [hmapEq] at eva
            obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv_local hlook hlenMap (fun _ h => h) eva
            have har : vals.length = b.op.arity := by
              have hpLen : g.params.length = b.op.arity := by
                have := congrArg List.length hCanon.1
                simp only [List.length_map, BytesPrimOp.canonicalParamTys_length] at this
                exact this
              exact hlenOrig.trans hpLen
            have hopSpec := evalFn_bytesPrimOp_sound (bridge.intrinsicWorld.contracts hneNil) hcal
            obtain ⟨rOrig, hOrig2, calOrig, hrOrig⟩ := hbSpec.canonical vals hm hOrigMid rMid har hcal hopSpec
            rw [hbNm] at calOrig
            exact ⟨rOrig, hOrig2, calOrig, valEq_trans hrMid hrOrig⟩
          · rw [hBodyEq] at evBody
            exact bridge.enumBindSim g hg b hfind htp hCanon body' hbody
              aOpt aOrig h1 h2 h1' r1 d hlenOpt hvs evBody

theorem BytesPrimLowerBridgeGen.backward_fields
    {wPruned wOrig : World F} {cfg : BytesPrimConfig} {fns : List Fn}
    (bridge : BytesPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {xs : List F} {hOpt hOrig hOpt' : Heap F} {y : F}
    (hNotAdap : notAdapterCall (bytesPrimAdapters cfg fns) nm = true)
    (ev : EvalFn wPruned nm (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig', EvalFn wOrig nm (xs.map Value.field) hOrig (.field y) hOrig' := by
  have hArgs : ValEqList hOpt hOrig hOpt.length (xs.map Value.field) (xs.map Value.field) :=
    PartialEvalProof.ValEqList.refl_of_pointerFree (by simp [Value.pointerFree])
  obtain ⟨rOrig, hOrig', evOrig, hr⟩ := bridge.backward hNotAdap hArgs ev
  have hrEq : Value.field y = rOrig :=
    PartialEvalProof.ValEq.eq_of_pointerFree (by simp [Value.pointerFree]) hr
  subst hrEq
  exact ⟨hOrig', evOrig⟩

/-! ### 3.3 `CodecPrimLink`: Enum-Preserving & Heap-Modulo `CodecPrimLowerBridgeGen` -/

open CodecPrimSpec (CodecPrimContracts)
open CodecPrimLink
  (CodecPrimBinding CodecPrimConfig CodecPrimOp CodecPrimOpSpec
   activeCodecPrimBindings demandedCodecPrimAdapters codecPrimOpExpr codecPrimOpBody
   lowerCodecPrimCall lowerCodecPrimExpr lowerCodecPrimExprList lowerCodecPrimArms
   lowerCodecPrimFn lowerCodecPrimOpsCore lowerCodecPrimOps
   evalFn_codecPrimOp_sound lowerCodecPrimFn_plain)

/-- Heap-modulo existential binding spec for `CodecPrimLink` (`S5-13`). -/
structure CodecPrimBindingSpecSafe (wOrig : World F) (b : CodecPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical :
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = b.op.arity →
      EvalFn wOrig b.op.qualifiedCall args h r h' →
      CodecPrimOpSpec F b.op h h' args r →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig

structure CodecPrimIntrinsicWorldSafe (wOrig : World F) (active : List CodecPrimBinding) : Prop where
  contracts : active ≠ [] → CodecPrimContracts wOrig
  bindings_ok : ∀ b ∈ active, CodecPrimBindingSpecSafe wOrig b

def codecPrimAdapters (cfg : CodecPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeCodecPrimBindings cfg
  if active.isEmpty then []
  else demandedCodecPrimAdapters cfg.enums active fns cfg.useIxvmStreamAdapters

def CodecPrimEnumBindSim (wOpt wOrig : World F) (cfg : CodecPrimConfig) (fns : List Fn) : Prop :=
  let active := activeCodecPrimBindings cfg
  ∀ f ∈ fns, ∀ b, active.find? (·.fnName == f.name) = some b →
    f.typeParams.isEmpty = true →
    ¬ (f.params.map Prod.snd = b.op.canonicalParamTys ∧ f.result = b.op.canonicalResultTy) →
    ∀ body', codecPrimOpBody b.op f.params f.result cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters = some body' →
    ∀ (argsOpt argsOrig : List (SourceValue F)) (hOpt hOrig hOpt' : Heap F) (rOpt : SourceValue F) (d : Nat),
      argsOpt.length = f.params.length →
      ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
      EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt) (qualifyExprF F body') hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        ValEq hOpt' hOrig' hOpt'.length rOpt rOrig

private def codecPrimRewSym (bindings : List CodecPrimBinding) : String → String → Nat → Prop :=
  fun symOrig symOpt arity =>
    ∃ b ∈ bindings, qualified b.fnName = symOrig ∧ b.op.qualifiedCall = symOpt ∧ b.op.arity = arity

mutual

private theorem callRewRel_lowerCodecPrimExpr (bindings : List CodecPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ e : Expr, CallRewRel (codecPrimRewSym bindings) e (lowerCodecPrimExpr bindings inlineOps e)
  | .call nm targs xs => by
    have hxs := callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs
    have hlen := callRewList_length hxs
    simp only [lowerCodecPrimExpr, lowerCodecPrimCall]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hfind : bindings.find? (·.fnName == nm) with
      | none => exact .call hxs
      | some b =>
        dsimp only
        split
        · exact .call hxs
        · cases hop : codecPrimOpExpr b.op (lowerCodecPrimExprList bindings inlineOps xs) with
          | none => exact .call hxs
          | some e' =>
            simp only [Option.getD_some]
            unfold codecPrimOpExpr at hop
            split at hop
            · next har =>
              injection hop with he; subst he
              have hbMem := List.mem_of_find?_eq_some hfind
              have hbNm : b.fnName = nm := by
                have := List.find?_some hfind; simpa [beq_iff_eq] using this
              have hqNm := qualifyName_eq_of_no_colon (hbNm ▸ hNoCol b hbMem)
              refine .callRename ?_ hxs
              refine ⟨b, hbMem, ?_, ?_, (beq_iff_eq.mp har).symm.trans hlen.symm⟩
              · rw [hcond.2, hqNm, hbNm]; simp [instanceName, Instance.symbol]
              · simp [instanceName, Instance.symbol, CodecPrimLink.qualifyName_codecPrimOp]
            · cases hop
    · exact .call hxs
  | .literal n => .literal n
  | .var x => .var x
  | .global nm ty => .global nm ty
  | .control k b => .control k b
  | .tuple xs => .tuple (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .array xs => .array (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .construct _ _ _ xs => .construct (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .constructAs _ _ _ xs => .constructAs (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .record _ xs => .record (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .update _ xs => .update (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .builtin _ xs => .builtin (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)
  | .repeat x _ => .«repeat» (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .index x _ => .index (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .slice x _ _ => .slice (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .member x _ => .member (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .project x _ => .project (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .store x => .store (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .load x => .load (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .hint _ x _ => .hint (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .neg x => .neg (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
  | .binary _ l r => .binary (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol l)
      (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol r)
  | .letValue _ v b => .letValue (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol v)
      (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol b)
  | .matchValue s arms => .matchValue (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol s)
      (callRewArms_lowerCodecPrimArms bindings inlineOps hNoCol arms)

private theorem callRewList_lowerCodecPrimExprList (bindings : List CodecPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ xs : List Expr, CallRewList (codecPrimRewSym bindings) xs
      (lowerCodecPrimExprList bindings inlineOps xs)
  | [] => .nil
  | x :: xs => .cons (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol x)
      (callRewList_lowerCodecPrimExprList bindings inlineOps hNoCol xs)

private theorem callRewArms_lowerCodecPrimArms (bindings : List CodecPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ arms : List (Pat × Expr), CallRewArms (codecPrimRewSym bindings) arms
      (lowerCodecPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest => .cons (callRewRel_lowerCodecPrimExpr bindings inlineOps hNoCol b)
      (callRewArms_lowerCodecPrimArms bindings inlineOps hNoCol rest)

end

private theorem lowerCodecPrimFn_name_params (bindings : List CodecPrimBinding) (inlineOps : Bool)
    (f : Fn) (enums : List Aiur.Generic.EnumDecl) (splitTag : Bool) (useIxvm : Bool := false) :
    (lowerCodecPrimFn bindings inlineOps f enums splitTag useIxvm).name = f.name ∧
    (lowerCodecPrimFn bindings inlineOps f enums splitTag useIxvm).params = f.params := by
  unfold lowerCodecPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b => dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- **Enum-Preserving & Heap-Modulo `CodecPrim` Bridge (`S5-13`)**:
NO `noEnums : cfg.enums = []` restriction (supports arbitrary `cfg.enums ≠ []`). -/
structure CodecPrimLowerBridgeGen
    (wPruned : World F) (cfg : CodecPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerCodecPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerCodecPrimOpsCore cfg fns)
  midSame : WorldProvidesFnsSame wPruned wMid (lowerCodecPrimOpsCore cfg fns)
  origSim : WorldProvidesFnsSim wMid wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerCodecPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ExtPrepareValEq wMid wOrig (lowerCodecPrimOpsCore cfg fns)
  constOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    exprCallsOk [] (notAdapterCall (codecPrimAdapters cfg fns)) body = true
  extCallsOk : ∀ nm args types locals body,
    (∀ g ∈ lowerCodecPrimOpsCore cfg fns, qualified g.name ≠ nm) →
    wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (codecPrimAdapters cfg fns)) body = true
  fnCallsOk : ∀ f ∈ fns,
    let active := activeCodecPrimBindings cfg
    (∀ b, active.find? (·.fnName == f.name) = some b →
      f.typeParams.isEmpty = true →
      (codecPrimOpBody b.op f.params f.result cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).isSome →
      f.params.map Prod.snd = b.op.canonicalParamTys ∧ f.result = b.op.canonicalResultTy) →
    exprCallsOk [] (notAdapterCall (codecPrimAdapters cfg fns))
      (qualifyExprF F (lowerCodecPrimFn active cfg.inlineOps f cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).body) = true
  intrinsicWorld : CodecPrimIntrinsicWorldSafe wOrig (activeCodecPrimBindings cfg)
  enumBindSim : CodecPrimEnumBindSim wMid wOrig cfg fns

theorem CodecPrimLowerBridgeGen.backward
    {wPruned wOrig : World F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    (hNotAdap : notAdapterCall (codecPrimAdapters cfg fns) nm = true)
    (hArgs : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (ev : EvalFn wPruned nm argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig nm argsOrig hOrig rOrig hOrig' ∧
      ValEq hOpt' hOrig' hOpt'.length rOpt rOrig := by
  have evMid : EvalFn bridge.wMid nm argsOpt hOpt rOpt hOpt' := by
    have hPH := bridge.prunedHas; have hEPM := bridge.extPM
    unfold lowerCodecPrimOps at hPH hEPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPH hEPM
      refine evalFn_of_worldSub ⟨bridge.auxPM, fun nm' args' res hprep => ?_⟩ ev
      by_cases hex : ∃ f ∈ lowerCodecPrimOpsCore cfg fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨ts, loc, bod⟩
        obtain ⟨rfl, _, rfl, rfl⟩ := hPH f hf args' ts loc bod hprep
        exact bridge.midSame f hf args' _ hprep
      · exact hEPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    | some roots =>
      rw [hroots] at hPH hEPM
      exact pruneUnreachable_backward_same bridge.auxPM bridge.midSame hEPM hPH ev
  have hMH := bridge.midHas; have hEMO := bridge.extMO; have hECO := bridge.extCallsOk
  unfold lowerCodecPrimOpsCore at hMH hEMO hECO
  by_cases hempty : (activeCodecPrimBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hMH hEMO hECO
    have hNoAdap : codecPrimAdapters cfg fns = [] := by simp [codecPrimAdapters, hempty]
    have hConst0 : ∀ nm ty pat body, bridge.wMid.constant nm ty = .ok pat →
        Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] (notAdapterCall []) body = true :=
      fun nm' ty pat bod hc ht => by simpa [hNoAdap] using bridge.constOk nm' ty pat bod hc ht
    have hECO0 : ∀ nm args types locals body,
        (∀ g ∈ fns ++ [], qualified g.name ≠ nm) →
        bridge.wMid.prepare nm args = .ok (types, locals, body) →
        exprCallsOk types (notAdapterCall []) body = true :=
      fun nm' a ts l b hn hp => by simpa [hNoAdap] using hECO nm' a ts l b (by simpa using hn) hp
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO
      (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩) (by simpa using hMH) (by simpa using hEMO)
      hConst0 hECO0 bridge.plain ?_ (by simpa [hNoAdap] using hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt _ hvs hcall evBody
    obtain rfl : f = f' := unique_fn_of_nodup bridge.ndNames f f' hf hf' hnm.symm
    obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
      evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall
        (CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _)
        (EnvValEq.zip hvs) evBody
    exact ⟨rOrig, hOrig', .intro (bridge.origSim f hf aOpt aOrig h1 h2 resOpt prepOpt hvs) evOrig, hr⟩
  · have hemptyF : (activeCodecPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte] at hMH hEMO hECO
    set active := activeCodecPrimBindings cfg
    set adapters := demandedCodecPrimAdapters cfg.enums active fns cfg.useIxvmStreamAdapters
    set fns' := fns.map fun f => lowerCodecPrimFn active cfg.inlineOps f cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters
    have hAdapEq : codecPrimAdapters cfg fns = adapters := by
      simp [codecPrimAdapters, active, adapters, hemptyF]
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns' := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ =>
        lowerCodecPrimFn_name_params active cfg.inlineOps f cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters
    have hPlainOpt : ∀ f' ∈ fns', isPlainExpr f'.body = true := by
      intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerCodecPrimFn_plain active cfg.inlineOps cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters (bridge.plain f hf)
    have hConst0 := hAdapEq ▸ bridge.constOk
    have hECO0 := hAdapEq ▸ hECO
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO hrel hMH hEMO
      hConst0 hECO0 hPlainOpt ?_ (hAdapEq ▸ hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt hlenOpt hvs hcall evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerCodecPrimFn_name_params active cfg.inlineOps g cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).1.symm.trans hnm
    have hgf : g = f := unique_fn_of_nodup bridge.ndNames g f hg hf hgnm
    subst hgf
    have hRewSym : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
        {ha hb : Heap F} {rv : SourceValue F},
        codecPrimRewSym active symOrig symOpt arity → args.length = arity →
        EvalFn wOrig symOpt args ha rv hb →
        ∃ rOrig hOrig', EvalFn wOrig symOrig args ha rOrig hOrig' ∧ ValEq hb hOrig' hb.length rv rOrig := by
      rintro symOrig symOpt arity args ha hb rv ⟨b, hbMem, rfl, rfl, rfl⟩ hlen evCal
      have hne : active ≠ [] := List.ne_nil_of_mem hbMem
      have hopSpec := evalFn_codecPrimOp_sound (bridge.intrinsicWorld.contracts hne) evCal
      exact (bridge.intrinsicWorld.bindings_ok b hbMem).canonical args ha hb rv hlen evCal hopSpec
    have hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false :=
      fun b hb => (bridge.intrinsicWorld.bindings_ok b hb).noColon
    have hFallback : (∀ b, active.find? (·.fnName == g.name) = some b →
        g.typeParams.isEmpty = true →
        (codecPrimOpBody b.op g.params g.result cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).isSome →
        g.params.map Prod.snd = b.op.canonicalParamTys ∧ g.result = b.op.canonicalResultTy) →
        (lowerCodecPrimFn active cfg.inlineOps g cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).body =
          lowerCodecPrimExpr active cfg.inlineOps g.body →
        ∃ rOrig hOrig', EvalFn wOrig (qualified g.name) aOrig h2 rOrig hOrig' ∧
          ValEq h1' hOrig' h1'.length r1 rOrig := by
      intro hCond hEqBody
      have hok : exprCallsOk [] (notAdapterCall adapters)
          (qualifyExprF F (lowerCodecPrimExpr active cfg.inlineOps g.body)) = true := by
        rw [← hEqBody]; exact hAdapEq ▸ bridge.fnCallsOk g hg hCond
      rw [hEqBody] at evBody
      obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
        evalExprN_callRew_valEq_backward bridge.auxMO hConst0 hcall hRewSym
          (callRewRel_lowerCodecPrimExpr active cfg.inlineOps hNoCol g.body)
          hok (EnvValEq.zip hvs) evBody
      have hprepG : bridge.wMid.prepare (qualified g.name) aOpt = .ok resOpt := by
        simpa [(lowerCodecPrimFn_name_params active cfg.inlineOps g cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).1] using prepOpt
      exact ⟨rOrig, hOrig', .intro (bridge.origSim g hg aOpt aOrig h1 h2 resOpt hprepG hvs) evOrig, hr⟩
    cases hfind : active.find? (·.fnName == g.name) with
    | none =>
      exact hFallback (fun _ hb => by rw [hfind] at hb; cases hb) (by simp [lowerCodecPrimFn, hfind])
    | some b =>
      cases htp : g.typeParams.isEmpty with
      | false =>
        exact hFallback (fun _ _ h => by rw [htp] at h; cases h)
          (by simp [lowerCodecPrimFn, hfind, htp])
      | true =>
        cases hbody : codecPrimOpBody b.op g.params g.result cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters with
        | none =>
          exact hFallback (fun b' hb' _ hs => by
              rw [hfind] at hb'; injection hb' with hEq; subst hEq; rw [hbody] at hs; simp at hs)
            (by simp [lowerCodecPrimFn, hfind, htp, hbody])
        | some body' =>
          have hBodyEq : (lowerCodecPrimFn active cfg.inlineOps g cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters).body = body' := by
            simp [lowerCodecPrimFn, hfind, htp, hbody]
          have hbMem : b ∈ active := List.mem_of_find?_eq_some hfind
          have hneNil : active ≠ [] := List.ne_nil_of_mem hbMem
          have hbNm : b.fnName = g.name := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          have hbSpec := bridge.intrinsicWorld.bindings_ok b hbMem
          by_cases hCanon : g.params.map Prod.snd = b.op.canonicalParamTys ∧ g.result = b.op.canonicalResultTy
          · have hok : exprCallsOk [] (notAdapterCall adapters) (qualifyExprF F body') = true := by
              rw [← hBodyEq]
              exact hAdapEq ▸ bridge.fnCallsOk g hg (fun b' hb' _ _ => by
                rw [hfind] at hb'; injection hb' with hEq; subst hEq; exact hCanon)
            rw [hBodyEq] at evBody
            obtain ⟨rMid, hOrigMid, evOrig, hrMid⟩ :=
              evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall hok (EnvValEq.zip hvs) evBody
            have hbodyC : body' = callE b.op.qualifiedCall (g.params.map fun p => vE p.1) := by
              unfold codecPrimOpBody at hbody
              simp only [hCanon.1, hCanon.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                Option.some.injEq] at hbody
              exact hbody.symm
            rw [hbodyC] at evOrig
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
              CodecPrimLink.qualifyName_codecPrimOp, map_qualifyExprF] at evOrig
            obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evOrig
            have hlenOrig : aOrig.length = g.params.length :=
              (PartialEvalProof.ValEqList.length_eq hvs).symm.trans hlenOpt
            have hlenMap : (g.params.map Prod.fst).length = aOrig.length := by simp [hlenOrig]
            have hlook : ∀ k v, (k, v) ∈ (g.params.map Prod.fst).zip aOrig →
                ((g.params.map Prod.fst).zip aOrig).find? (·.1 == k) = some (k, v) :=
              fun _ _ hm => find_zip_nodup_mem_local (bridge.ndParams g hg) hlenMap hm
            have hmapEq : (g.params.map fun p => vE p.1) = (g.params.map Prod.fst).map vE := by
              rw [List.map_map]; rfl
            rw [hmapEq] at eva
            obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv_local hlook hlenMap (fun _ h => h) eva
            have har : vals.length = b.op.arity := by
              have hpLen : g.params.length = b.op.arity := by
                have := congrArg List.length hCanon.1
                simp only [List.length_map, CodecPrimOp.canonicalParamTys_length] at this
                exact this
              exact hlenOrig.trans hpLen
            have hopSpec := evalFn_codecPrimOp_sound (bridge.intrinsicWorld.contracts hneNil) hcal
            obtain ⟨rOrig, hOrig2, calOrig, hrOrig⟩ := hbSpec.canonical vals hm hOrigMid rMid har hcal hopSpec
            rw [hbNm] at calOrig
            exact ⟨rOrig, hOrig2, calOrig, valEq_trans hrMid hrOrig⟩
          · rw [hBodyEq] at evBody
            exact bridge.enumBindSim g hg b hfind htp hCanon body' hbody
              aOpt aOrig h1 h2 h1' r1 d hlenOpt hvs evBody

theorem CodecPrimLowerBridgeGen.backward_fields
    {wPruned wOrig : World F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {xs : List F} {hOpt hOrig hOpt' : Heap F} {y : F}
    (hNotAdap : notAdapterCall (codecPrimAdapters cfg fns) nm = true)
    (ev : EvalFn wPruned nm (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig', EvalFn wOrig nm (xs.map Value.field) hOrig (.field y) hOrig' := by
  have hArgs : ValEqList hOpt hOrig hOpt.length (xs.map Value.field) (xs.map Value.field) :=
    PartialEvalProof.ValEqList.refl_of_pointerFree (by simp [Value.pointerFree])
  obtain ⟨rOrig, hOrig', evOrig, hr⟩ := bridge.backward hNotAdap hArgs ev
  have hrEq : Value.field y = rOrig :=
    PartialEvalProof.ValEq.eq_of_pointerFree (by simp [Value.pointerFree]) hr
  subst hrEq
  exact ⟨hOrig', evOrig⟩

/-! ### 3.4 `ContainerPrimLink`: Enum-Preserving & Heap-Modulo `ContainerPrimLowerBridgeGen`
+ Composed `S5-12` Type-Erasure & Op-Lowering Backward Soundness -/

open ContainerPrimSpec (ContainerPrimContracts)
open ContainerPrimLink
  (ContainerPrimBinding ContainerPrimConfig ContainerPrimOp ContainerPrimOpSpec
   isMonoValTy activeContainerPrimBindings demandedContainerPrimAdapters
   containerPrimOpExpr containerPrimOpBody lowerContainerPrimCall lowerContainerPrimExpr
   lowerContainerPrimExprList lowerContainerPrimArms lowerContainerPrimFn
   lowerContainerPrimOpsCore lowerContainerPrimOps evalFn_containerPrimOp_sound
   lowerContainerPrimFn_plain)

/-- Heap-modulo existential binding spec for `ContainerPrimLink` (`S5-13`). -/
structure ContainerPrimBindingSpecSafe (wOrig : World F) (b : ContainerPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical :
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = b.op.arity →
      EvalFn wOrig (b.op.instanceSymbol b.valTy) args h r h' →
      ContainerPrimOpSpec F b.op (qualifyTy b.valTy) h h' args r →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig

structure ContainerPrimIntrinsicWorldSafe (wOrig : World F)
    (active : List ContainerPrimBinding) : Prop where
  contracts : active ≠ [] → ContainerPrimContracts wOrig
  bindings_ok : ∀ b ∈ active, ContainerPrimBindingSpecSafe wOrig b

def containerPrimAdapters (cfg : ContainerPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeContainerPrimBindings cfg
  if active.isEmpty then [] else demandedContainerPrimAdapters cfg.enums active fns

def ContainerPrimEnumBindSim (wOpt wOrig : World F) (cfg : ContainerPrimConfig) (fns : List Fn) : Prop :=
  let active := activeContainerPrimBindings cfg
  ∀ f ∈ fns, ∀ b, active.find? (·.fnName == f.name) = some b →
    f.typeParams.isEmpty = true →
    ¬ (isMonoValTy b.valTy = true ∧ f.params.map Prod.snd = b.op.canonicalParamTys b.valTy ∧
       f.result = b.op.canonicalResultTy b.valTy) →
    ∀ body', containerPrimOpBody b.op b.valTy f.params f.result cfg.enums = some body' →
    ∀ (argsOpt argsOrig : List (SourceValue F)) (hOpt hOrig hOpt' : Heap F) (rOpt : SourceValue F) (d : Nat),
      argsOpt.length = f.params.length →
      ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
      EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt) (qualifyExprF F body') hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        ValEq hOpt' hOrig' hOpt'.length rOpt rOrig

private def containerPrimRewSym (bindings : List ContainerPrimBinding) : String → String → Nat → Prop :=
  fun symOrig symOpt arity =>
    ∃ b ∈ bindings, qualified b.fnName = symOrig ∧
      b.op.instanceSymbol b.valTy = symOpt ∧ b.op.arity = arity

mutual

private theorem callRewRel_lowerContainerPrimExpr (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ e : Expr, CallRewRel (containerPrimRewSym bindings) e (lowerContainerPrimExpr bindings inlineOps e)
  | .call nm targs xs => by
    have hxs := callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs
    have hlen := callRewList_length hxs
    simp only [lowerContainerPrimExpr, lowerContainerPrimCall]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hfind : bindings.find? (·.fnName == nm) with
      | none => exact .call hxs
      | some b =>
        dsimp only
        split
        · exact .call hxs
        · cases hop : containerPrimOpExpr b.op b.valTy (lowerContainerPrimExprList bindings inlineOps xs) with
          | none => exact .call hxs
          | some e' =>
            simp only [Option.getD_some]
            unfold containerPrimOpExpr at hop
            split at hop
            · next har =>
              simp only [Bool.and_eq_true, beq_iff_eq] at har
              injection hop with he; subst he
              have hbMem := List.mem_of_find?_eq_some hfind
              have hbNm : b.fnName = nm := by
                have := List.find?_some hfind; simpa [beq_iff_eq] using this
              have hqNm := qualifyName_eq_of_no_colon (hbNm ▸ hNoCol b hbMem)
              refine .callRename ?_ hxs
              refine ⟨b, hbMem, ?_, ?_, har.2.symm.trans hlen.symm⟩
              · rw [hcond.2, hqNm, hbNm]; simp [instanceName, Instance.symbol]
              · simp [ContainerPrimOp.instanceSymbol, ContainerPrimSpec.genericFnSym,
                  instanceName, ContainerPrimLink.qualifyName_containerPrimOp]
            · cases hop
    · exact .call hxs
  | .literal n => .literal n
  | .var x => .var x
  | .global nm ty => .global nm ty
  | .control k b => .control k b
  | .tuple xs => .tuple (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .array xs => .array (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .construct _ _ _ xs => .construct (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .constructAs _ _ _ xs => .constructAs (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .record _ xs => .record (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .update _ xs => .update (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .builtin _ xs => .builtin (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)
  | .repeat x _ => .«repeat» (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .index x _ => .index (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .slice x _ _ => .slice (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .member x _ => .member (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .project x _ => .project (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .store x => .store (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .load x => .load (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .hint _ x _ => .hint (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .neg x => .neg (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
  | .binary _ l r => .binary (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol l)
      (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol r)
  | .letValue _ v b => .letValue (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol v)
      (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol b)
  | .matchValue s arms => .matchValue (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol s)
      (callRewArms_lowerContainerPrimArms bindings inlineOps hNoCol arms)

private theorem callRewList_lowerContainerPrimExprList (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ xs : List Expr, CallRewList (containerPrimRewSym bindings) xs
      (lowerContainerPrimExprList bindings inlineOps xs)
  | [] => .nil
  | x :: xs => .cons (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol x)
      (callRewList_lowerContainerPrimExprList bindings inlineOps hNoCol xs)

private theorem callRewArms_lowerContainerPrimArms (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ bindings, hasDoubleColon b.fnName.toList = false) :
    ∀ arms : List (Pat × Expr), CallRewArms (containerPrimRewSym bindings) arms
      (lowerContainerPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest => .cons (callRewRel_lowerContainerPrimExpr bindings inlineOps hNoCol b)
      (callRewArms_lowerContainerPrimArms bindings inlineOps hNoCol rest)

end

private theorem lowerContainerPrimFn_name_params (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (f : Fn) (enums : List Aiur.Generic.EnumDecl) :
    (lowerContainerPrimFn bindings inlineOps f enums).name = f.name ∧
    (lowerContainerPrimFn bindings inlineOps f enums).params = f.params := by
  unfold lowerContainerPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b => dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- **Enum-Preserving & Heap-Modulo `ContainerPrim` Bridge (`S5-13`)**:
NO `noEnums : cfg.enums = []` restriction (supports arbitrary `cfg.enums ≠ []`). -/
structure ContainerPrimLowerBridgeGen
    (wPruned : World F) (cfg : ContainerPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerContainerPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerContainerPrimOpsCore cfg fns)
  midSame : WorldProvidesFnsSame wPruned wMid (lowerContainerPrimOpsCore cfg fns)
  origSim : WorldProvidesFnsSim wMid wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerContainerPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ExtPrepareValEq wMid wOrig (lowerContainerPrimOpsCore cfg fns)
  constOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    exprCallsOk [] (notAdapterCall (containerPrimAdapters cfg fns)) body = true
  extCallsOk : ∀ nm args types locals body,
    (∀ g ∈ lowerContainerPrimOpsCore cfg fns, qualified g.name ≠ nm) →
    wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (containerPrimAdapters cfg fns)) body = true
  fnCallsOk : ∀ f ∈ fns,
    let active := activeContainerPrimBindings cfg
    (∀ b, active.find? (·.fnName == f.name) = some b →
      f.typeParams.isEmpty = true →
      (containerPrimOpBody b.op b.valTy f.params f.result cfg.enums).isSome →
      isMonoValTy b.valTy = true ∧ f.params.map Prod.snd = b.op.canonicalParamTys b.valTy ∧
      f.result = b.op.canonicalResultTy b.valTy) →
    exprCallsOk [] (notAdapterCall (containerPrimAdapters cfg fns))
      (qualifyExprF F (lowerContainerPrimFn active cfg.inlineOps f cfg.enums).body) = true
  intrinsicWorld : ContainerPrimIntrinsicWorldSafe wOrig (activeContainerPrimBindings cfg)
  enumBindSim : ContainerPrimEnumBindSim wMid wOrig cfg fns

theorem ContainerPrimLowerBridgeGen.backward
    {wPruned wOrig : World F} {cfg : ContainerPrimConfig} {fns : List Fn}
    (bridge : ContainerPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    (hNotAdap : notAdapterCall (containerPrimAdapters cfg fns) nm = true)
    (hArgs : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (ev : EvalFn wPruned nm argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig nm argsOrig hOrig rOrig hOrig' ∧
      ValEq hOpt' hOrig' hOpt'.length rOpt rOrig := by
  have evMid : EvalFn bridge.wMid nm argsOpt hOpt rOpt hOpt' := by
    have hPH := bridge.prunedHas; have hEPM := bridge.extPM
    unfold lowerContainerPrimOps at hPH hEPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPH hEPM
      refine evalFn_of_worldSub ⟨bridge.auxPM, fun nm' args' res hprep => ?_⟩ ev
      by_cases hex : ∃ f ∈ lowerContainerPrimOpsCore cfg fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨ts, loc, bod⟩
        obtain ⟨rfl, _, rfl, rfl⟩ := hPH f hf args' ts loc bod hprep
        exact bridge.midSame f hf args' _ hprep
      · exact hEPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    | some roots =>
      rw [hroots] at hPH hEPM
      exact pruneUnreachable_backward_same bridge.auxPM bridge.midSame hEPM hPH ev
  have hMH := bridge.midHas; have hEMO := bridge.extMO; have hECO := bridge.extCallsOk
  unfold lowerContainerPrimOpsCore at hMH hEMO hECO
  by_cases hempty : (activeContainerPrimBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hMH hEMO hECO
    have hNoAdap : containerPrimAdapters cfg fns = [] := by simp [containerPrimAdapters, hempty]
    have hConst0 : ∀ nm ty pat body, bridge.wMid.constant nm ty = .ok pat →
        Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] (notAdapterCall []) body = true :=
      fun nm' ty pat bod hc ht => by simpa [hNoAdap] using bridge.constOk nm' ty pat bod hc ht
    have hECO0 : ∀ nm args types locals body,
        (∀ g ∈ fns ++ [], qualified g.name ≠ nm) →
        bridge.wMid.prepare nm args = .ok (types, locals, body) →
        exprCallsOk types (notAdapterCall []) body = true :=
      fun nm' a ts l b hn hp => by simpa [hNoAdap] using hECO nm' a ts l b (by simpa using hn) hp
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO
      (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩) (by simpa using hMH) (by simpa using hEMO)
      hConst0 hECO0 bridge.plain ?_ (by simpa [hNoAdap] using hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt _ hvs hcall evBody
    obtain rfl : f = f' := unique_fn_of_nodup bridge.ndNames f f' hf hf' hnm.symm
    obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
      evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall
        (CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _)
        (EnvValEq.zip hvs) evBody
    exact ⟨rOrig, hOrig', .intro (bridge.origSim f hf aOpt aOrig h1 h2 resOpt prepOpt hvs) evOrig, hr⟩
  · have hemptyF : (activeContainerPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte] at hMH hEMO hECO
    set active := activeContainerPrimBindings cfg
    set adapters := demandedContainerPrimAdapters cfg.enums active fns
    set fns' := fns.map fun f => lowerContainerPrimFn active cfg.inlineOps f cfg.enums
    have hAdapEq : containerPrimAdapters cfg fns = adapters := by
      simp [containerPrimAdapters, active, adapters, hemptyF]
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns' := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerContainerPrimFn_name_params active cfg.inlineOps f cfg.enums
    have hPlainOpt : ∀ f' ∈ fns', isPlainExpr f'.body = true := by
      intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerContainerPrimFn_plain active cfg.inlineOps cfg.enums (bridge.plain f hf)
    have hConst0 := hAdapEq ▸ bridge.constOk
    have hECO0 := hAdapEq ▸ hECO
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO hrel hMH hEMO
      hConst0 hECO0 hPlainOpt ?_ (hAdapEq ▸ hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt hlenOpt hvs hcall evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerContainerPrimFn_name_params active cfg.inlineOps g cfg.enums).1.symm.trans hnm
    have hgf : g = f := unique_fn_of_nodup bridge.ndNames g f hg hf hgnm
    subst hgf
    have hRewSym : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
        {ha hb : Heap F} {rv : SourceValue F},
        containerPrimRewSym active symOrig symOpt arity → args.length = arity →
        EvalFn wOrig symOpt args ha rv hb →
        ∃ rOrig hOrig', EvalFn wOrig symOrig args ha rOrig hOrig' ∧ ValEq hb hOrig' hb.length rv rOrig := by
      rintro symOrig symOpt arity args ha hb rv ⟨b, hbMem, rfl, rfl, rfl⟩ hlen evCal
      have hne : active ≠ [] := List.ne_nil_of_mem hbMem
      obtain ⟨_, hopSpec⟩ := evalFn_containerPrimOp_sound (bridge.intrinsicWorld.contracts hne) evCal
      exact (bridge.intrinsicWorld.bindings_ok b hbMem).canonical args ha hb rv hlen evCal hopSpec
    have hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false :=
      fun b hb => (bridge.intrinsicWorld.bindings_ok b hb).noColon
    have hFallback : (∀ b, active.find? (·.fnName == g.name) = some b →
        g.typeParams.isEmpty = true →
        (containerPrimOpBody b.op b.valTy g.params g.result cfg.enums).isSome →
        isMonoValTy b.valTy = true ∧ g.params.map Prod.snd = b.op.canonicalParamTys b.valTy ∧
        g.result = b.op.canonicalResultTy b.valTy) →
        (lowerContainerPrimFn active cfg.inlineOps g cfg.enums).body =
          lowerContainerPrimExpr active cfg.inlineOps g.body →
        ∃ rOrig hOrig', EvalFn wOrig (qualified g.name) aOrig h2 rOrig hOrig' ∧
          ValEq h1' hOrig' h1'.length r1 rOrig := by
      intro hCond hEqBody
      have hok : exprCallsOk [] (notAdapterCall adapters)
          (qualifyExprF F (lowerContainerPrimExpr active cfg.inlineOps g.body)) = true := by
        rw [← hEqBody]; exact hAdapEq ▸ bridge.fnCallsOk g hg hCond
      rw [hEqBody] at evBody
      obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
        evalExprN_callRew_valEq_backward bridge.auxMO hConst0 hcall hRewSym
          (callRewRel_lowerContainerPrimExpr active cfg.inlineOps hNoCol g.body)
          hok (EnvValEq.zip hvs) evBody
      have hprepG : bridge.wMid.prepare (qualified g.name) aOpt = .ok resOpt := by
        simpa [(lowerContainerPrimFn_name_params active cfg.inlineOps g cfg.enums).1] using prepOpt
      exact ⟨rOrig, hOrig', .intro (bridge.origSim g hg aOpt aOrig h1 h2 resOpt hprepG hvs) evOrig, hr⟩
    cases hfind : active.find? (·.fnName == g.name) with
    | none =>
      exact hFallback (fun _ hb => by rw [hfind] at hb; cases hb) (by simp [lowerContainerPrimFn, hfind])
    | some b =>
      cases htp : g.typeParams.isEmpty with
      | false =>
        exact hFallback (fun _ _ h => by rw [htp] at h; cases h)
          (by simp [lowerContainerPrimFn, hfind, htp])
      | true =>
        cases hbody : containerPrimOpBody b.op b.valTy g.params g.result cfg.enums with
        | none =>
          exact hFallback (fun b' hb' _ hs => by
              rw [hfind] at hb'; injection hb' with hEq; subst hEq; rw [hbody] at hs; simp at hs)
            (by simp [lowerContainerPrimFn, hfind, htp, hbody])
        | some body' =>
          have hBodyEq : (lowerContainerPrimFn active cfg.inlineOps g cfg.enums).body = body' := by
            simp [lowerContainerPrimFn, hfind, htp, hbody]
          have hbMem : b ∈ active := List.mem_of_find?_eq_some hfind
          have hneNil : active ≠ [] := List.ne_nil_of_mem hbMem
          have hbNm : b.fnName = g.name := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          have hbSpec := bridge.intrinsicWorld.bindings_ok b hbMem
          by_cases hCanon : isMonoValTy b.valTy = true ∧
              g.params.map Prod.snd = b.op.canonicalParamTys b.valTy ∧
              g.result = b.op.canonicalResultTy b.valTy
          · have hok : exprCallsOk [] (notAdapterCall adapters) (qualifyExprF F body') = true := by
              rw [← hBodyEq]
              exact hAdapEq ▸ bridge.fnCallsOk g hg (fun b' hb' _ _ => by
                rw [hfind] at hb'; injection hb' with hEq; subst hEq; exact hCanon)
            rw [hBodyEq] at evBody
            obtain ⟨rMid, hOrigMid, evOrig, hrMid⟩ :=
              evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall hok (EnvValEq.zip hvs) evBody
            have hbodyC : body' = .call b.op.qualifiedCall (some [b.valTy])
                (g.params.map fun p => vE p.1) := by
              unfold containerPrimOpBody at hbody
              simp only [hCanon.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                hCanon.2.1, hCanon.2.2, beq_self_eq_true, Bool.and_self, Option.some.injEq] at hbody
              exact hbody.symm
            rw [hbodyC] at evOrig
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
              ContainerPrimLink.qualifyName_containerPrimOp, map_qualifyExprF] at evOrig
            cases evOrig with
            | call eva hcal =>
              rename_i vals hm
              have hInst : instanceName [] b.op.qualifiedCall (some [qualifyTy b.valTy]) =
                  b.op.instanceSymbol b.valTy := by
                simp [instanceName, ContainerPrimOp.instanceSymbol, ContainerPrimSpec.genericFnSym]
              rw [hInst] at hcal
              have hlenOrig : aOrig.length = g.params.length :=
                (PartialEvalProof.ValEqList.length_eq hvs).symm.trans hlenOpt
              have hlenMap : (g.params.map Prod.fst).length = aOrig.length := by simp [hlenOrig]
              have hlook : ∀ k v, (k, v) ∈ (g.params.map Prod.fst).zip aOrig →
                  ((g.params.map Prod.fst).zip aOrig).find? (·.1 == k) = some (k, v) :=
                fun _ _ hm => find_zip_nodup_mem_local (bridge.ndParams g hg) hlenMap hm
              have hmapEq : (g.params.map fun p => vE p.1) = (g.params.map Prod.fst).map vE := by
                rw [List.map_map]; rfl
              rw [hmapEq] at eva
              obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv_local hlook hlenMap (fun _ h => h) eva
              have har : vals.length = b.op.arity := by
                have hpLen : g.params.length = b.op.arity := by
                  have := congrArg List.length hCanon.2.1
                  simp only [List.length_map, ContainerPrimOp.canonicalParamTys_length] at this
                  exact this
                exact hlenOrig.trans hpLen
              obtain ⟨_, hopSpec⟩ := evalFn_containerPrimOp_sound (bridge.intrinsicWorld.contracts hneNil) hcal
              obtain ⟨rOrig, hOrig2, calOrig, hrOrig⟩ := hbSpec.canonical vals hm hOrigMid rMid har hcal hopSpec
              rw [hbNm] at calOrig
              exact ⟨rOrig, hOrig2, calOrig, valEq_trans hrMid hrOrig⟩
          · rw [hBodyEq] at evBody
            exact bridge.enumBindSim g hg b hfind htp hCanon body' hbody
              aOpt aOrig h1 h2 h1' r1 d hlenOpt hvs evBody

theorem ContainerPrimLowerBridgeGen.backward_fields
    {wPruned wOrig : World F} {cfg : ContainerPrimConfig} {fns : List Fn}
    (bridge : ContainerPrimLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {xs : List F} {hOpt hOrig hOpt' : Heap F} {y : F}
    (hNotAdap : notAdapterCall (containerPrimAdapters cfg fns) nm = true)
    (ev : EvalFn wPruned nm (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig', EvalFn wOrig nm (xs.map Value.field) hOrig (.field y) hOrig' := by
  have hArgs : ValEqList hOpt hOrig hOpt.length (xs.map Value.field) (xs.map Value.field) :=
    PartialEvalProof.ValEqList.refl_of_pointerFree (by simp [Value.pointerFree])
  obtain ⟨rOrig, hOrig', evOrig, hr⟩ := bridge.backward hNotAdap hArgs ev
  have hrEq : Value.field y = rOrig :=
    PartialEvalProof.ValEq.eq_of_pointerFree (by simp [Value.pointerFree]) hr
  subst hrEq
  exact ⟨hOrig', evOrig⟩

/-! ### 3.5 Composed Type-Erasure + Op-Lowering Backward Soundness (`S5-12` + `S5-13`)
and Composed 4-Linker Enum-Preserving Backward Simulation (`S5-13`) -/

/-- **Composed `lowerContainerPrimProgram` Backward Soundness (`S5-12` + `S5-13`)**:
composes enum-preserving `ContainerPrimLowerBridgeGen` (op-lowering + pruning on
`prog1 = rewriteContainerTypesProgram specs prog`) with `OpaqueContainerWorldBridgeSafe`
(opaque container type-erasure `prog1 → prog`, NO `ptrEq_backward`) into a single
field-in/field-out backward soundness theorem from `wFinal` directly back to `wOrig`. -/
theorem lowerContainerPrimProgram_composed_backward
    {prog : Aiur.Generic.Program Nat} {specs : List OpaqueContainerSpec}
    {boundNames : List String} {cfg1 : ContainerPrimConfig}
    {wFinal wTypeRew wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hOpsBridge : ContainerPrimLowerBridgeGen wFinal cfg1
      (rewriteContainerTypesProgram specs prog).functions wTypeRew)
    (hTypeBridge : OpaqueContainerWorldBridgeSafe prog specs boundNames wTypeRew wOrig rel)
    {f : Fn} (hf : f ∈ prog.functions)
    (hNotAdap : notAdapterCall (containerPrimAdapters cfg1
      (rewriteContainerTypesProgram specs prog).functions) (qualified f.name) = true)
    {xs : List F} {hFinal hType hOrig hFinal' : Heap F} {y : F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hFinal (.field y) hFinal') :
    ∃ hOrig',
      EvalFn wOrig (qualified f.name) (xs.map Value.field) hOrig (.field y) hOrig' := by
  obtain ⟨hType', evType⟩ := hOpsBridge.backward_fields (hOrig := hType) hNotAdap ev
  obtain ⟨hOrig', evOrig, _, _⟩ :=
    rewriteContainerTypesProgram_safe_backward_fields hTypeBridge hf (hOrig := hOrig) evType
  exact ⟨hOrig', evOrig⟩

/-- **Composed 4-Linker Enum-Preserving & Heap-Modulo Backward Simulation (`S5-13`)**:
composes `ContainerPrimLowerBridgeGen` → `CodecPrimLowerBridgeGen` → `BytesPrimLowerBridgeGen` →
`KernelPrimLowerBridgeGen` with arbitrary non-empty `cfg.enums ≠ []` across all 4 stages! -/
theorem downstreamPrimLinks_gen_backward_fields
    {wFinal wCodec wBytes wKern wComp : World F}
    {kCfg : KernelPrimConfig} {kFns : List Fn}
    {bCfg : BytesPrimConfig} {bFns : List Fn}
    {cCfg : CodecPrimConfig} {cFns : List Fn}
    {tCfg : ContainerPrimConfig} {tFns : List Fn}
    (hKern : KernelPrimLowerBridgeGen wKern kCfg kFns wComp)
    (hBytes : BytesPrimLowerBridgeGen wBytes bCfg bFns wKern)
    (hCodec : CodecPrimLowerBridgeGen wCodec cCfg cFns wBytes)
    (hCont : ContainerPrimLowerBridgeGen wFinal tCfg tFns wCodec)
    {nm : String}
    (hNoAdapT : notAdapterCall (containerPrimAdapters tCfg tFns) nm = true)
    (hNoAdapC : notAdapterCall (codecPrimAdapters cCfg cFns) nm = true)
    (hNoAdapB : notAdapterCall (bytesPrimAdapters bCfg bFns) nm = true)
    (hNoAdapK : notAdapterCall (kernelPrimAdapters kCfg kFns) nm = true)
    {xs : List F} {hFinal hComp hFinal' : Heap F} {y : F}
    (ev : EvalFn wFinal nm (xs.map Value.field) hFinal (.field y) hFinal') :
    ∃ hComp', EvalFn wComp nm (xs.map Value.field) hComp (.field y) hComp' := by
  obtain ⟨hC, evC⟩ := hCont.backward_fields (hOrig := hComp) hNoAdapT ev
  obtain ⟨hB, evB⟩ := hCodec.backward_fields (hOrig := hComp) hNoAdapC evC
  obtain ⟨hK, evK⟩ := hBytes.backward_fields (hOrig := hComp) hNoAdapB evB
  exact hKern.backward_fields (hOrig := hComp) hNoAdapK evK

end AllFourPrimLinksGen

/-! ## Section 4: Extended Non-Vacuous `CompressionBindingSpecExt` (`S5-06`)

Closes `S5-06` without touching `CompressionIntrinsicsProof.lean`:
- Drops `bop ≠ .hashWords` and `wop.isIxvm = false` from legacy `CompressionBindingSpec`!
- Replaces rigid same-heap requirements for `.field` / `.goldilocks` with existential
  heap-preserving contracts, and uses `ValEq` (heap-modulo) refinement for `.blake3` / `.witness`.
- Covers **`blake3.hash_words`** AND **all 8 `ixvm.io.*` ops** (`ixvmReadClaim`, `ixvmReadChannel`
  with both `[Field; 32]` and `Bytes::Stream` keys, `ixvmReadTag` with both `[Field; 32]` and
  `Bytes::Stream` keys, `ixvmReadStream`, `ixvmReadChannelWords`, `ixvmReadTagWords`,
  `ixvmReadAuthClaim`, `ixvmReadAuthChannel`) directly in canonical body lowering — even when
  `cfg.enums ≠ []`!
- Uses real-`Generic.Source`-inhabitable `WorldProvidesFnsSame` / `WorldProvidesFnsSim` /
  `ExtPrepareValEq` in `CompressionLowerBridgeExt`. -/

section CompressionExt

open IxCC.AiurBackend.FieldLowerProof (FieldsIsZeroSpec)
open IxCC.AiurBackend.Blake3Spec (Blake3Contracts)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel isValidByteList StarkIOWorld KzgIOWorld IxVMIOWorld)
open IxCC.AiurBackend.CompressionIntrinsicsProof

variable {F : Type} [Field F] [DecidableEq F]

/-- **Extended Non-Vacuous `CompressionBindingSpecExt` (`S5-06`)**:
covers ALL `CompressionOp` variants including **`blake3.hash_words`** and **all 8 `ixvm.io.*`
witness ops** (no `bop ≠ .hashWords` and no `wop.isIxvm = false`!), with existential heap-preserving
and `ValEq`-modulo contracts. -/
def CompressionBindingSpecExt (wOrig : World F) (b : CompressionBinding) : Prop :=
  hasDoubleColon b.fnName.toList = false ∧
  match b.op with
  | .field fop =>
    if b.dropFirstParam then
      ∀ (pVal : SourceValue F) (xs : List F) (res : F) (hOrig : Heap F),
        fop.eval xs = some res →
        ∃ hOrig', Heap.Extends hOrig hOrig' ∧
          EvalFn wOrig (qualified b.fnName) (pVal :: xs.map .field) hOrig (.field res) hOrig'
    else
      ∀ (xs : List F) (res : F) (hOrig : Heap F),
        fop.eval xs = some res →
        ∃ hOrig', Heap.Extends hOrig hOrig' ∧
          EvalFn wOrig (qualified b.fnName) (xs.map .field) hOrig (.field res) hOrig'
  | .goldilocks gop =>
    b.dropFirstParam = false ∧
    ∀ (args : List (SourceValue F)) (r : SourceValue F) (hOrig : Heap F),
      GoldilocksOpBodyRel F gop args r →
      ∃ hOrig', Heap.Extends hOrig hOrig' ∧
        EvalFn wOrig (qualified b.fnName) args hOrig r hOrig'
  | .blake3 .hashWords =>
    b.dropFirstParam = false ∧
    ∀ (vBs vCv r : SourceValue F) (h h1 h2 : Heap F),
      EvalFn wOrig "Blake3::hash" [vBs] h vCv h1 →
      EvalFn wOrig "Blake3::pack_digest" [vCv] h1 r h2 →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) [vBs] h rOrig hOrig' ∧
        ValEq h2 hOrig' h2.length r rOrig
  | .blake3 bop =>
    b.dropFirstParam = false ∧
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = bop.arity →
      EvalFn wOrig bop.qualifiedCall args h r h' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig
  | .witness wop =>
    b.dropFirstParam = false ∧
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F) (bs : List UInt8),
      args.length = wop.arity →
      ((∃ ts loc bod, wOrig.prepare (qualified b.fnName) args = .ok (ts, loc, bod)) ∨
       (wop.isIxvm = false ∧ EvalFn wOrig wop.qualifiedCall args h r h')) →
      Heap.Extends h h' →
      WitnessOpResultRel F wop h' r bs →
      isValidByteList (bs.map UInt8.toNat) →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
        ValEq h' hOrig' h'.length r rOrig

/-- Demand-gated extended compression-intrinsic world (`S5-06`). -/
structure CompressionIntrinsicWorldExt (wOrig : World F) (active : List CompressionBinding) : Prop where
  fieldsIsZero : (∃ b ∈ active, ∃ fop, b.op = .field fop) → FieldsIsZeroSpec wOrig
  goldilocks : (∃ b ∈ active, ∃ gop, b.op = .goldilocks gop) → GoldilocksContracts wOrig
  blake3 : (∃ b ∈ active,
    b.op = .witness .ixvmReadAuthClaim ∨
    b.op = .witness .ixvmReadAuthChannel) → Blake3Contracts wOrig
  starkIO : (∃ b ∈ active, b.op = .witness .starkReadChannel ∨ b.op = .witness .starkReadByteStream) →
    StarkIOWorld wOrig
  kzgIO : (∃ b ∈ active, b.op = .witness .kzgReadChannel ∨ b.op = .witness .kzgSizedChannel) →
    KzgIOWorld wOrig
  ixvmIO : (∃ b ∈ active, ∃ wop, b.op = .witness wop ∧ wop.isIxvm = true) →
    IxVMIOWorld wOrig
  bindings_ok : ∀ b ∈ active, CompressionBindingSpecExt wOrig b

/-- Canonical signatures/bodies for `CompressionOp` whose `compressionOpBody` lowers directly without
enum-adapter translation (even when `cfg.enums ≠ []`). Covers ALL `.field`, `.goldilocks`,
`.blake3` (including `.hashWords`!), and ALL 12 `.witness` ops (including ALL 8 `ixvm.io.*` ops
with both `[Field; 32]` and `Bytes::Stream` keys!). -/
def isCanonicalCompressionSig (op : CompressionOp) (params : List (String × Lower.Ty))
    (result : Lower.Ty) (body : Expr) : Prop :=
  match op with
  | .field _ => True
  | .goldilocks gop => compressionOpBody (.goldilocks gop) params result = some body
  | .blake3 .hash =>
    ∃ bsNm, params = [(bsNm, WitnessIO.byteStreamTy)] ∧ body = callE "Blake3::hash" [vE bsNm]
  | .blake3 .hashWords =>
    params.map Prod.snd = [WitnessIO.byteStreamTy] ∧
    result = .array .field 8
  | .blake3 .compress | .blake3 .mmcsCompress => False
  | .blake3 .compressInit | .blake3 .packDigest => True
  | .witness .starkReadChannel | .witness .starkReadByteStream
  | .witness .kzgReadChannel | .witness .kzgSizedChannel => True
  | .witness .ixvmReadClaim | .witness .ixvmReadAuthClaim =>
    params.map Prod.snd = List.replicate 8 .field ∧ result = WitnessIO.byteStreamTy
  | .witness .ixvmReadChannel =>
    (params.map Prod.snd = [.field, .array .field 32] ∨
     params.map Prod.snd = [.field, WitnessIO.byteStreamTy]) ∧
    result = WitnessIO.byteStreamTy
  | .witness .ixvmReadTag =>
    (params.map Prod.snd = [.field, .array .field 32] ∨
     params.map Prod.snd = [.field, WitnessIO.byteStreamTy]) ∧
    result = .field
  | .witness .ixvmReadStream =>
    params.map Prod.snd = [.field, .field, .field] ∧ result = WitnessIO.byteStreamTy
  | .witness .ixvmReadChannelWords | .witness .ixvmReadAuthChannel =>
    params.map Prod.snd = List.replicate 9 .field ∧ result = WitnessIO.byteStreamTy
  | .witness .ixvmReadTagWords =>
    params.map Prod.snd = List.replicate 9 .field ∧ result = .field

omit [DecidableEq F] in
private theorem goldilocksOpBodyRel_pointerFree {gop : GoldilocksOp}
    {args : List (SourceValue F)} {r : SourceValue F}
    (h : GoldilocksOpBodyRel F gop args r) : r.pointerFree = true := by
  cases gop with
  | add | sub | mul | eq =>
    rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩
    · exact False.elim h
    · exact False.elim h
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp [glVal, Value.pointerFree]
    · exact False.elim h
  | neg | inv | isZero =>
    rcases args with _ | ⟨va, _ | _⟩
    · exact False.elim h
    · obtain ⟨_, _, rfl⟩ := h
      simp [glVal, Value.pointerFree]
    · exact False.elim h
  | extAdd | extSub | extMul =>
    obtain ⟨_, _, _, rfl⟩ := h
    simp [egVal, glVal, Value.pointerFree]
  | extInv =>
    obtain ⟨_, _, rfl⟩ := h
    simp [egVal, glVal, Value.pointerFree]
  | toU64Bytes => exact False.elim h

/-- **Per-Op Canonical Body Soundness for `blake3.hash_words` (`S5-06`)**:
works for ANY `enums` (including `enums ≠ []`), `objBL`, `bAsS`! -/
theorem evalExpr_compressionOpBody_blake3_hashWords_sound {wOrig : World F}
    {b : CompressionBinding} (hbOp : b.op = .blake3 .hashWords)
    (hbSpec : CompressionBindingSpecExt wOrig b)
    {params : List (String × Lower.Ty)} {resultTy : Lower.Ty}
    {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    (hCanon : params.map Prod.snd = [WitnessIO.byteStreamTy] ∧ resultTy = .array .field 8)
    {args : List (SourceValue F)} {body : Expr}
    (hlen : args.length = params.length)
    (hbody : compressionOpBody (.blake3 .hashWords) params resultTy enums objBL bAsS = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] ((params.map Prod.fst).zip args) (qualifyExprF F body) h r h') :
    ∃ rOrig hOrig',
      EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
      ValEq h' hOrig' h'.length r rOrig := by
  rcases hCanon with ⟨hpTys, rfl⟩
  rcases params with _ | ⟨⟨bsNm, bsTy⟩, _ | _⟩ <;> simp at hpTys
  subst hpTys
  rcases args with _ | ⟨vBs, _ | _⟩ <;> simp at hlen
  have hBodyEq : body = callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bsNm]] := by
    have hEq : compressionOpBody (.blake3 .hashWords) [(bsNm, WitnessIO.byteStreamTy)]
        (.array .field 8) enums objBL bAsS =
        some (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bsNm]]) := by
      with_unfolding_all rfl
    rw [hEq] at hbody
    exact (Option.some.inj hbody).symm
  subst hBodyEq
  have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqP, hqH] at ev
  obtain ⟨vCv, h1, evHash, hcalP⟩ := evalExpr_call1_inv ev
  obtain ⟨vArg, h0, evVar, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evVar
  simp at hl; subst hl
  simp only [CompressionBindingSpecExt, hbOp] at hbSpec
  exact hbSpec.2.2 vBs vCv r h0 h1 h' hcalH hcalP

/-- **Digest-Model Corollary for `blake3.hash_words` (`S5-06`)**:
when the input satisfies `ByteStreamRel h bs vBs` and `Blake3Contracts wOrig` holds,
the canonical `blake3.hash_words` body produces the exact packed BLAKE3 digest
`Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)` (and matches
`blake3PureWords8 bs` under `NativeInput bs`) AND lifts to `EvalFn wOrig (qualified b.fnName)`. -/
theorem evalExpr_compressionOpBody_blake3_hashWords_stream_cor {wOrig : World F}
    (hb3 : Blake3Contracts wOrig)
    {b : CompressionBinding} (hbOp : b.op = .blake3 .hashWords)
    (hbSpec : CompressionBindingSpecExt wOrig b)
    {bsNm : String} {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    {bytes : List UInt8} {vBs r : SourceValue F} {h h' : Heap F}
    (hStream : ByteStreamRel h bytes vBs)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .hashWords)
      [(bsNm, WitnessIO.byteStreamTy)] (.array .field 8) enums objBL bAsS = some body)
    (ev : EvalExpr wOrig [] [(bsNm, vBs)] (qualifyExprF F body) h r h') :
    Heap.Extends h h' ∧
    r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field) ∧
    (Blake3.Pure.NativeInput bytes →
      r = .tuple (((blake3PureWords8 bytes).toList.map (Nat.cast : Nat → F)).map .field)) ∧
    ∃ hOrig', EvalFn wOrig (qualified b.fnName) [vBs] h r hOrig' := by
  have hBodyEq : body = callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bsNm]] := by
    have hEq : compressionOpBody (.blake3 .hashWords) [(bsNm, WitnessIO.byteStreamTy)]
        (.array .field 8) enums objBL bAsS =
        some (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bsNm]]) := by
      with_unfolding_all rfl
    rw [hEq] at hbody
    exact (Option.some.inj hbody).symm
  obtain ⟨ext, hrEq, hNatEq⟩ :=
    evalExpr_blake3_hashWords_stream_sound hb3 (by simp) hStream (hBodyEq ▸ ev)
  obtain ⟨rOrig, hOrig', evOrig, hve⟩ :=
    evalExpr_compressionOpBody_blake3_hashWords_sound hbOp hbSpec
      (params := [(bsNm, WitnessIO.byteStreamTy)]) (resultTy := .array .field 8)
      (args := [vBs]) ⟨rfl, rfl⟩ rfl hbody ev
  have hpf : r.pointerFree = true := by rw [hrEq]; simp [Value.pointerFree]
  have hrEqOrig : r = rOrig := PartialEvalProof.ValEq.eq_of_pointerFree hpf hve
  subst hrEqOrig
  exact ⟨ext, hrEq, hNatEq, hOrig', evOrig⟩

/-- **Unified Per-Op Canonical Body Soundness for ALL 8 `ixvm.io.*` Witness Ops (`S5-06`)**:
covers `ixvmReadClaim`, `ixvmReadChannel` (`[Field; 32]` & `Bytes::Stream` keys), `ixvmReadTag`
(`[Field; 32]` & `Bytes::Stream` keys), `ixvmReadStream`, `ixvmReadChannelWords`,
`ixvmReadTagWords`, `ixvmReadAuthClaim`, and `ixvmReadAuthChannel`, for ANY `enums ≠ []`! -/
theorem evalExpr_compressionOpBody_ixvm_canonical_sound {wOrig : World F}
    {wop : WitnessOp} (hixFlag : wop.isIxvm = true)
    (hix : IxVMIOWorld wOrig)
    (hb3 : (wop = .ixvmReadAuthClaim ∨ wop = .ixvmReadAuthChannel) → Blake3Contracts wOrig)
    {params : List (String × Lower.Ty)} {resultTy : Lower.Ty}
    {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    {args : List (SourceValue F)} {body : Expr}
    (hCanon : isCanonicalCompressionSig (.witness wop) params resultTy body)
    (hlen : args.length = params.length)
    (hbody : compressionOpBody (.witness wop) params resultTy enums objBL bAsS = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] ((params.map Prod.fst).zip args) (qualifyExprF F body) h r h') :
    args.length = wop.arity ∧
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, WitnessOpResultRel F wop h' r bs ∧ isValidByteList (bs.map UInt8.toNat) := by
  cases wop with
  | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel =>
    simp [WitnessOp.isIxvm] at hixFlag
  | ixvmReadClaim =>
    rcases hCanon with ⟨hpTys, rfl⟩
    rcases params with _ | ⟨⟨p0, t0⟩, _ | ⟨⟨p1, t1⟩, _ | ⟨⟨p2, t2⟩, _ | ⟨⟨p3, t3⟩,
      _ | ⟨⟨p4, t4⟩, _ | ⟨⟨p5, t5⟩, _ | ⟨⟨p6, t6⟩, _ | ⟨⟨p7, t7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [List.replicate] at hpTys
    rcases hpTys with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBodyEq : body = callE "IxVMIO::read_claim"
        [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] := by
      have hEq : compressionOpBody (.witness .ixvmReadClaim)
          [(p0, .field), (p1, .field), (p2, .field), (p3, .field),
           (p4, .field), (p5, .field), (p6, .field), (p7, .field)]
          WitnessIO.byteStreamTy enums objBL bAsS =
          some (callE "IxVMIO::read_claim"
            [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7]) := by
        with_unfolding_all rfl
      rw [hEq] at hbody
      exact (Option.some.inj hbody).symm
    subst hBodyEq
    obtain ⟨ext, bs, hStream, hVal⟩ := evalExpr_ixvm_readClaim_stream_sound hix rfl ev
    exact ⟨by simpa [WitnessOp.arity] using hlen, ext, bs, hStream, hVal⟩
  | ixvmReadChannel =>
    rcases hCanon with ⟨hpTys | hpTys, rfl⟩
    · rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨key, tKey⟩, _ | _⟩⟩ <;> simp at hpTys
      rcases hpTys with ⟨rfl, rfl⟩
      have hBodyEq : body = callE "IxVMIO::read_info" [vE ch, vE key] := by
        have hEq : compressionOpBody (.witness .ixvmReadChannel)
            [(ch, .field), (key, .array .field 32)]
            WitnessIO.byteStreamTy enums objBL bAsS =
            some (callE "IxVMIO::read_info" [vE ch, vE key]) := by
          with_unfolding_all rfl
        rw [hEq] at hbody
        exact (Option.some.inj hbody).symm
      subst hBodyEq
      have hq : qualifyName "IxVMIO::read_info" = "IxVMIO::read_info" := rfl
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
      obtain ⟨_, _, h1, h2, e0, e1, hcal⟩ := evalExpr_call2_inv ev
      have ext01 := (Backward.EvalExprN.ofEvalExpr e0).choose_spec.heap_extends
      have ext12 := (Backward.EvalExprN.ofEvalExpr e1).choose_spec.heap_extends
      obtain ⟨extR, bs, hStream, hVal⟩ := WitnessIO.ixvmIo_read_info_sound hix hcal
      exact ⟨by simpa [WitnessOp.arity] using hlen, ext01.trans (ext12.trans extR), bs, hStream, hVal⟩
    · rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨key, tKey⟩, _ | _⟩⟩ <;> simp at hpTys
      rcases hpTys with ⟨rfl, rfl⟩
      have hBodyEq : body = callE "IxVMIO::read_info"
          [vE ch, callE "IxVMIO::stream_to_addr32" [vE key]] := by
        have hEq : compressionOpBody (.witness .ixvmReadChannel)
            [(ch, .field), (key, WitnessIO.byteStreamTy)]
            WitnessIO.byteStreamTy enums objBL bAsS =
            some (callE "IxVMIO::read_info"
              [vE ch, callE "IxVMIO::stream_to_addr32" [vE key]]) := by
          with_unfolding_all rfl
        rw [hEq] at hbody
        exact (Option.some.inj hbody).symm
      subst hBodyEq
      have hq : qualifyName "IxVMIO::read_info" = "IxVMIO::read_info" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
      obtain ⟨_, _, h1, h2, e0, e1, hcal⟩ := evalExpr_call2_inv ev
      have ext01 := (Backward.EvalExprN.ofEvalExpr e0).choose_spec.heap_extends
      have ext12 := (Backward.EvalExprN.ofEvalExpr e1).choose_spec.heap_extends
      obtain ⟨extR, bs, hStream, hVal⟩ := WitnessIO.ixvmIo_read_info_sound hix hcal
      exact ⟨by simpa [WitnessOp.arity] using hlen, ext01.trans (ext12.trans extR), bs, hStream, hVal⟩
  | ixvmReadTag =>
    rcases hCanon with ⟨hpTys | hpTys, rfl⟩
    · rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨key, tKey⟩, _ | _⟩⟩ <;> simp at hpTys
      rcases hpTys with ⟨rfl, rfl⟩
      have hBodyEq : body = callE "IxVMIO::read_tag" [vE ch, vE key] := by
        have hEq : compressionOpBody (.witness .ixvmReadTag)
            [(ch, .field), (key, .array .field 32)]
            .field enums objBL bAsS =
            some (callE "IxVMIO::read_tag" [vE ch, vE key]) := by
          with_unfolding_all rfl
        rw [hEq] at hbody
        exact (Option.some.inj hbody).symm
      subst hBodyEq
      have hq : qualifyName "IxVMIO::read_tag" = "IxVMIO::read_tag" := rfl
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
      obtain ⟨_, _, h1, h2, e0, e1, hcal⟩ := evalExpr_call2_inv ev
      have ext01 := (Backward.EvalExprN.ofEvalExpr e0).choose_spec.heap_extends
      have ext12 := (Backward.EvalExprN.ofEvalExpr e1).choose_spec.heap_extends
      obtain ⟨rfl, n, hlt, hr⟩ := WitnessIO.ixvmIo_read_tag_sound hix hcal
      exact ⟨by simpa [WitnessOp.arity] using hlen, ext01.trans ext12, [],
        ⟨n, hlt, hr⟩, WitnessIO.isValidByteList_ofUInt8List []⟩
    · rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨key, tKey⟩, _ | _⟩⟩ <;> simp at hpTys
      rcases hpTys with ⟨rfl, rfl⟩
      have hBodyEq : body = callE "IxVMIO::read_tag"
          [vE ch, callE "IxVMIO::stream_to_addr32" [vE key]] := by
        have hEq : compressionOpBody (.witness .ixvmReadTag)
            [(ch, .field), (key, WitnessIO.byteStreamTy)]
            .field enums objBL bAsS =
            some (callE "IxVMIO::read_tag"
              [vE ch, callE "IxVMIO::stream_to_addr32" [vE key]]) := by
          with_unfolding_all rfl
        rw [hEq] at hbody
        exact (Option.some.inj hbody).symm
      subst hBodyEq
      have hq : qualifyName "IxVMIO::read_tag" = "IxVMIO::read_tag" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
      obtain ⟨_, _, h1, h2, e0, e1, hcal⟩ := evalExpr_call2_inv ev
      have ext01 := (Backward.EvalExprN.ofEvalExpr e0).choose_spec.heap_extends
      have ext12 := (Backward.EvalExprN.ofEvalExpr e1).choose_spec.heap_extends
      obtain ⟨rfl, n, hlt, hr⟩ := WitnessIO.ixvmIo_read_tag_sound hix hcal
      exact ⟨by simpa [WitnessOp.arity] using hlen, ext01.trans ext12, [],
        ⟨n, hlt, hr⟩, WitnessIO.isValidByteList_ofUInt8List []⟩
  | ixvmReadStream =>
    rcases hCanon with ⟨hpTys, rfl⟩
    rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨idx, tIdx⟩, _ | ⟨⟨len, tLen⟩, _ | _⟩⟩⟩ <;> simp at hpTys
    rcases hpTys with ⟨rfl, rfl, rfl⟩
    have hBodyEq : body = callE "IxVMIO::read_stream" [vE ch, vE idx, vE len] := by
      have hEq : compressionOpBody (.witness .ixvmReadStream)
          [(ch, .field), (idx, .field), (len, .field)]
          WitnessIO.byteStreamTy enums objBL bAsS =
          some (callE "IxVMIO::read_stream" [vE ch, vE idx, vE len]) := by
        with_unfolding_all rfl
      rw [hEq] at hbody
      exact (Option.some.inj hbody).symm
    subst hBodyEq
    obtain ⟨ext, bs, hStream, hVal⟩ := evalExpr_ixvm_readStream_stream_sound hix ev
    exact ⟨by simpa [WitnessOp.arity] using hlen, ext, bs, hStream, hVal⟩
  | ixvmReadChannelWords =>
    rcases hCanon with ⟨hpTys, rfl⟩
    rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨p0, t0⟩, _ | ⟨⟨p1, t1⟩, _ | ⟨⟨p2, t2⟩,
      _ | ⟨⟨p3, t3⟩, _ | ⟨⟨p4, t4⟩, _ | ⟨⟨p5, t5⟩, _ | ⟨⟨p6, t6⟩, _ | ⟨⟨p7, t7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [List.replicate] at hpTys
    rcases hpTys with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBodyEq : body = callE "IxVMIO::read_info_words"
        [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] := by
      have hEq : compressionOpBody (.witness .ixvmReadChannelWords)
          [(ch, .field), (p0, .field), (p1, .field), (p2, .field), (p3, .field),
           (p4, .field), (p5, .field), (p6, .field), (p7, .field)]
          WitnessIO.byteStreamTy enums objBL bAsS =
          some (callE "IxVMIO::read_info_words"
            [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7]) := by
        with_unfolding_all rfl
      rw [hEq] at hbody
      exact (Option.some.inj hbody).symm
    subst hBodyEq
    obtain ⟨ext, bs, hStream, hVal⟩ := evalExpr_ixvm_readChannelWords_stream_sound hix rfl ev
    exact ⟨by simpa [WitnessOp.arity] using hlen, ext, bs, hStream, hVal⟩
  | ixvmReadTagWords =>
    rcases hCanon with ⟨hpTys, rfl⟩
    rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨p0, t0⟩, _ | ⟨⟨p1, t1⟩, _ | ⟨⟨p2, t2⟩,
      _ | ⟨⟨p3, t3⟩, _ | ⟨⟨p4, t4⟩, _ | ⟨⟨p5, t5⟩, _ | ⟨⟨p6, t6⟩, _ | ⟨⟨p7, t7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [List.replicate] at hpTys
    rcases hpTys with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBodyEq : body = callE "IxVMIO::read_tag_words"
        [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] := by
      have hEq : compressionOpBody (.witness .ixvmReadTagWords)
          [(ch, .field), (p0, .field), (p1, .field), (p2, .field), (p3, .field),
           (p4, .field), (p5, .field), (p6, .field), (p7, .field)]
          .field enums objBL bAsS =
          some (callE "IxVMIO::read_tag_words"
            [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7]) := by
        with_unfolding_all rfl
      rw [hEq] at hbody
      exact (Option.some.inj hbody).symm
    subst hBodyEq
    obtain ⟨ext, n, hlt, hr⟩ := evalExpr_ixvm_readTagWords_sound hix rfl ev
    exact ⟨by simpa [WitnessOp.arity] using hlen, ext, [],
      ⟨n, hlt, hr⟩, WitnessIO.isValidByteList_ofUInt8List []⟩
  | ixvmReadAuthClaim =>
    rcases hCanon with ⟨hpTys, rfl⟩
    rcases params with _ | ⟨⟨p0, t0⟩, _ | ⟨⟨p1, t1⟩, _ | ⟨⟨p2, t2⟩, _ | ⟨⟨p3, t3⟩,
      _ | ⟨⟨p4, t4⟩, _ | ⟨⟨p5, t5⟩, _ | ⟨⟨p6, t6⟩, _ | ⟨⟨p7, t7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [List.replicate] at hpTys
    rcases hpTys with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBodyEq : body = authStreamExpr
        (callE "IxVMIO::read_claim" [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7])
        [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] (vE "_auth_s") := by
      have hEq : compressionOpBody (.witness .ixvmReadAuthClaim)
          [(p0, .field), (p1, .field), (p2, .field), (p3, .field),
           (p4, .field), (p5, .field), (p6, .field), (p7, .field)]
          WitnessIO.byteStreamTy enums objBL bAsS =
          some (authStreamExpr
            (callE "IxVMIO::read_claim" [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7])
            [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] (vE "_auth_s")) := by
        with_unfolding_all rfl
      rw [hEq] at hbody
      exact (Option.some.inj hbody).symm
    subst hBodyEq
    have hRaw : ∀ vS h1,
        EvalExpr wOrig []
          (([p0, p1, p2, p3, p4, p5, p6, p7]).zip args)
          (qualifyExprF F (callE "IxVMIO::read_claim"
            [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7])) h vS h1 →
        Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS := by
      intro vS h1 evC
      obtain ⟨ext, bs, hStream, _⟩ := evalExpr_ixvm_readClaim_stream_sound hix rfl evC
      exact ⟨ext, bs, hStream⟩
    obtain ⟨ext, bs, hStream, hVal, _⟩ :=
      evalExpr_authStream_zeroCopy_sound (hb3 (Or.inl rfl)) hRaw (by simpa using ev)
    exact ⟨by simpa [WitnessOp.arity] using hlen, ext, bs, hStream, hVal⟩
  | ixvmReadAuthChannel =>
    rcases hCanon with ⟨hpTys, rfl⟩
    rcases params with _ | ⟨⟨ch, tCh⟩, _ | ⟨⟨p0, t0⟩, _ | ⟨⟨p1, t1⟩, _ | ⟨⟨p2, t2⟩,
      _ | ⟨⟨p3, t3⟩, _ | ⟨⟨p4, t4⟩, _ | ⟨⟨p5, t5⟩, _ | ⟨⟨p6, t6⟩, _ | ⟨⟨p7, t7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [List.replicate] at hpTys
    rcases hpTys with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hBodyEq : body = authStreamExpr
        (callE "IxVMIO::read_info_words"
          [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7])
        [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] (vE "_auth_s") := by
      have hEq : compressionOpBody (.witness .ixvmReadAuthChannel)
          [(ch, .field), (p0, .field), (p1, .field), (p2, .field), (p3, .field),
           (p4, .field), (p5, .field), (p6, .field), (p7, .field)]
          WitnessIO.byteStreamTy enums objBL bAsS =
          some (authStreamExpr
            (callE "IxVMIO::read_info_words"
              [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7])
            [vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7] (vE "_auth_s")) := by
        with_unfolding_all rfl
      rw [hEq] at hbody
      exact (Option.some.inj hbody).symm
    subst hBodyEq
    have hRaw : ∀ vS h1,
        EvalExpr wOrig []
          (([ch, p0, p1, p2, p3, p4, p5, p6, p7]).zip args)
          (qualifyExprF F (callE "IxVMIO::read_info_words"
            [vE ch, vE p0, vE p1, vE p2, vE p3, vE p4, vE p5, vE p6, vE p7])) h vS h1 →
        Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS := by
      intro vS h1 evC
      obtain ⟨ext, bs, hStream, _⟩ := evalExpr_ixvm_readChannelWords_stream_sound hix rfl evC
      exact ⟨ext, bs, hStream⟩
    obtain ⟨ext, bs, hStream, hVal, _⟩ :=
      evalExpr_authStream_zeroCopy_sound (hb3 (Or.inr rfl)) hRaw (by simpa using ev)
    exact ⟨by simpa [WitnessOp.arity] using hlen, ext, bs, hStream, hVal⟩

/-- **Unified Canonical Body Backward Soundness for ALL `CompressionOp`s (`S5-06`)**:
covers `.field`, `.goldilocks`, ALL `.blake3` (including `.hashWords`!), and ALL 12 `.witness` ops
(including ALL 8 `ixvm.io.*` ops!) in a single theorem over arbitrary `enums` (including `enums ≠ []`). -/
theorem evalExpr_compressionOpBody_ext_backward {wOrig : World F}
    {active : List CompressionBinding}
    (hspec : CompressionIntrinsicWorldExt wOrig active)
    {b : CompressionBinding} (hbMem : b ∈ active)
    {params : List (String × Lower.Ty)} {resultTy : Lower.Ty}
    {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    (hnd : (params.map Prod.fst).Nodup)
    {args : List (SourceValue F)} {body : Expr}
    (hCanon : isCanonicalCompressionSig b.op
      (if b.dropFirstParam then params.drop 1 else params) resultTy body)
    (hlen : args.length = params.length)
    (hPrepOrig : ∀ wop, b.op = .witness wop →
      ∃ ts loc bod, wOrig.prepare (qualified b.fnName) args = .ok (ts, loc, bod))
    (hbody : compressionOpBody b.op
      (if b.dropFirstParam then params.drop 1 else params) resultTy enums objBL bAsS = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] ((params.map Prod.fst).zip args) (qualifyExprF F body) h r h') :
    ∃ rOrig hOrig',
      EvalFn wOrig (qualified b.fnName) args h rOrig hOrig' ∧
      ValEq h' hOrig' h'.length r rOrig := by
  have hbSpec := hspec.bindings_ok b hbMem
  cases hop : b.op with
  | field fop =>
    simp only [CompressionBindingSpecExt, hop] at hbSpec
    simp only [hop] at hbody
    have hiz := hspec.fieldsIsZero ⟨b, hbMem, fop, hop⟩
    have hBodyField : FieldLower.fieldOpBody fop
        (if b.dropFirstParam then (params.map Prod.fst).drop 1 else params.map Prod.fst) = some body := by
      dsimp only [compressionOpBody] at hbody
      cases hdrop : b.dropFirstParam
      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
        split at hbody
        · exact hbody
        · cases hbody
      · simp only [hdrop, ↓reduceIte] at hbody ⊢
        split at hbody
        · simpa [List.map_drop] using hbody
        · cases hbody
    obtain ⟨xs, res, hargs, hev, rfl, hEqH⟩ :=
      evalExpr_fieldOpBody_inv_field hiz hnd (by simpa using hlen) hBodyField ev
    cases hdrop : b.dropFirstParam
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hargs hbSpec
      subst hargs
      obtain ⟨hOrig', _, evFn⟩ := hbSpec.2 xs res h hev
      exact ⟨.field res, hOrig', evFn, by rw [ValEq]⟩
    · simp only [hdrop, ↓reduceIte] at hargs hbSpec
      obtain ⟨pVal, rfl⟩ := hargs
      obtain ⟨hOrig', _, evFn⟩ := hbSpec.2 pVal xs res h hev
      exact ⟨.field res, hOrig', evFn, by rw [ValEq]⟩
  | goldilocks gop =>
    simp only [CompressionBindingSpecExt, hop] at hbSpec
    obtain ⟨_, hdrop, hglSpec⟩ := hbSpec
    simp only [hop, hdrop, Bool.false_eq_true, ↓reduceIte, isCanonicalCompressionSig] at hCanon
    have hgl := hspec.goldilocks ⟨b, hbMem, gop, hop⟩
    obtain ⟨hrel, _⟩ := evalExpr_compressionOpBody_goldilocks_inv hgl hnd hlen hCanon ev
    obtain ⟨hOrig', _, evFn⟩ := hglSpec args r h hrel
    exact ⟨r, hOrig', evFn, PartialEvalProof.ValEq.refl_of_pointerFree (goldilocksOpBodyRel_pointerFree hrel)⟩
  | blake3 bop =>
    cases bop with
    | hashWords =>
      have hdrop : b.dropFirstParam = false := by
        have := hbSpec; simp only [CompressionBindingSpecExt, hop] at this; exact this.2.1
      simp only [hop, hdrop, Bool.false_eq_true, ↓reduceIte] at hbody hCanon
      exact evalExpr_compressionOpBody_blake3_hashWords_sound hop hbSpec hCanon hlen hbody ev
    | compress | mmcsCompress =>
      simp only [hop, isCanonicalCompressionSig] at hCanon
    | hash =>
      simp only [CompressionBindingSpecExt, hop] at hbSpec
      obtain ⟨_, hdrop, hb3Spec⟩ := hbSpec
      simp only [hop, hdrop, Bool.false_eq_true, ↓reduceIte] at hCanon
      rcases hCanon with ⟨bsNm, rfl, rfl⟩
      rcases args with _ | ⟨vBs, _ | _⟩ <;> simp at hlen
      have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqH] at ev
      obtain ⟨vArg, h0, evVar, hcalH⟩ := evalExpr_call1_inv ev
      obtain ⟨hl, rfl⟩ := evalExpr_var_inv evVar
      simp at hl; subst hl
      exact hb3Spec [vBs] h0 h' r rfl hcalH
    | compressInit | packDigest =>
      simp only [CompressionBindingSpecExt, hop] at hbSpec
      obtain ⟨_, hdrop, hb3Spec⟩ := hbSpec
      simp only [hop, hdrop, Bool.false_eq_true, ↓reduceIte] at hbody
      have hbody' : (if params.length == _ then some (callE (Blake3Op.qualifiedCall _)
          (params.map fun p => vE p.1)) else none) = some body := hbody
      split at hbody'
      · next hpar =>
        injection hbody' with he; subst he
        have hlenMap : (params.map Prod.fst).length = args.length := by simp [hlen]
        have hlook : ∀ k v, (k, v) ∈ (params.map Prod.fst).zip args →
            ((params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
          fun _ _ hm => find_zip_nodup_mem_local hnd hlenMap hm
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          CompressionIntrinsicsProof.qualifyName_blake3Op, map_qualifyExprF] at ev
        obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
        have hmapEq : (params.map fun p => vE p.1) = (params.map Prod.fst).map vE := by
          rw [List.map_map]; rfl
        rw [hmapEq] at eva
        obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv_local hlook hlenMap (fun _ h => h) eva
        exact hb3Spec vals hm h' r (hlen.trans (beq_iff_eq.mp hpar)) hcal
      · cases hbody'
  | witness wop =>
    simp only [CompressionBindingSpecExt, hop] at hbSpec
    obtain ⟨_, hdrop, hwSpec⟩ := hbSpec
    simp only [hop, hdrop, Bool.false_eq_true, ↓reduceIte] at hbody hCanon
    cases hixFlag : wop.isIxvm with
    | false =>
      have hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld wOrig :=
        fun hw => hspec.starkIO ⟨b, hbMem, hw.imp
          (fun h1 => hop.trans (congrArg CompressionOp.witness h1))
          (fun h2 => hop.trans (congrArg CompressionOp.witness h2))⟩
      have hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld wOrig :=
        fun hw => hspec.kzgIO ⟨b, hbMem, hw.imp
          (fun h1 => hop.trans (congrArg CompressionOp.witness h1))
          (fun h2 => hop.trans (congrArg CompressionOp.witness h2))⟩
      have hbodyIndep : compressionOpBody (.witness wop) params resultTy = some body := by
        cases wop <;> simp [WitnessOp.isIxvm] at hixFlag <;> exact hbody
      obtain ⟨har, ext, bs, hrel, hval⟩ :=
        evalExpr_compressionOpBody_witness_inv hixFlag hsio hkio hnd hlen hbodyIndep ev
      exact hwSpec args h h' r bs har (Or.inl (hPrepOrig wop hop)) ext hrel hval
    | true =>
      have hix := hspec.ixvmIO ⟨b, hbMem, wop, hop, hixFlag⟩
      have hb3 : (wop = .ixvmReadAuthClaim ∨ wop = .ixvmReadAuthChannel) → Blake3Contracts wOrig :=
        fun hw => hspec.blake3 ⟨b, hbMem, hw.elim
          (fun h1 => Or.inl (hop.trans (congrArg CompressionOp.witness h1)))
          (fun h2 => Or.inr (hop.trans (congrArg CompressionOp.witness h2)))⟩
      obtain ⟨har, ext, bs, hrel, hval⟩ :=
        evalExpr_compressionOpBody_ixvm_canonical_sound hixFlag hix hb3 hCanon hlen hbody ev
      exact hwSpec args h h' r bs har (Or.inl (hPrepOrig wop hop)) ext hrel hval

/-- Synthesized adapters for `lowerCompressionOpsCoreWith`. -/
def compressionAdaptersExt (cfg : CompressionConfig) (fns : List Fn)
    (objBL : Option WitnessIO.DataByteListDesc := none) : List Fn :=
  let active := activeCompressionBindings cfg
  if active.isEmpty then [] else demandedAdapterFns cfg.enums active fns objBL

/-- Non-canonical enum-adapter simulation hook for `CompressionLowerBridgeExt`
(required ONLY for bindings whose signature is NOT canonical, i.e., `ByteList` / `DigestWords`
enum-adapted wrappers; canonical `blake3.hash_words` and all 8 `ixvm.io.*` ops are discharged
automatically by `evalExpr_compressionOpBody_ext_backward`!). -/
def CompressionEnumBindSimExt (wOpt wOrig : World F) (cfg : CompressionConfig) (fns : List Fn)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) : Prop :=
  let active := activeCompressionBindings cfg
  ∀ f ∈ fns, ∀ b, active.find? (·.fnName == f.name) = some b →
    f.typeParams.isEmpty = true →
    ∀ body', compressionOpBody b.op
        (if b.dropFirstParam then f.params.drop 1 else f.params)
        f.result cfg.enums objBL bAsS = some body' →
    ¬ isCanonicalCompressionSig b.op (if b.dropFirstParam then f.params.drop 1 else f.params) f.result body' →
    ∀ (argsOpt argsOrig : List (SourceValue F)) (hOpt hOrig hOpt' : Heap F)
      (rOpt : SourceValue F) (d : Nat),
      argsOpt.length = f.params.length →
      ValEqList hOpt hOrig hOpt.length argsOpt argsOrig →
      EvalExprN wOpt d [] ((f.params.map Prod.fst).zip argsOpt) (qualifyExprF F body') hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        ValEq hOpt' hOrig' hOpt'.length rOpt rOrig

/-- Call-site symbol-rename relation for `lowerCompressionCall` on non-`.field` inlined ops. -/
private def compressionRewSym (active : List CompressionBinding) (symOrig symOpt : String) (arity : Nat) : Prop :=
  ∃ b ∈ active,
    symOrig = qualified b.fnName ∧
    match b.op with
    | .goldilocks gop => gop.isExt = false ∧ gop ≠ .toU64Bytes ∧ symOpt = gop.qualifiedCall ∧ arity = gop.arity
    | .blake3 bop => bop ≠ .hashWords ∧ bop ≠ .compress ∧ bop ≠ .mmcsCompress ∧ symOpt = bop.qualifiedCall ∧ arity = bop.arity
    | .witness wop => wop.isIxvm = false ∧ symOpt = wop.qualifiedCall ∧ arity = wop.arity
    | .field _ => False

section
omit [Field F] [DecidableEq F]

private theorem lowerCompressionExprList_length (active : List CompressionBinding) (inlineOps : Bool) :
    ∀ xs : List Expr, (lowerCompressionExprList active inlineOps xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lowerCompressionExprList_length active inlineOps xs)

mutual

private theorem callRewRel_lowerCompressionExpr (active : List CompressionBinding)
    (inlineOps : Bool)
    (hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false)
    (hNoFieldInl : inlineOps = true → ∀ b ∈ active, b.canInline = true → ∀ fop, b.op ≠ .field fop) :
    ∀ e, CallRewRel (compressionRewSym active) e (lowerCompressionExpr active inlineOps e)
  | .call nm targs xs => by
      have hxs := callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs
      simp only [lowerCompressionExpr, lowerCompressionCall]
      by_cases hcond : (inlineOps && targs == some []) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hInl, rfl⟩ := hcond
        cases hfind : active.find? (·.fnName == nm) with
        | none => dsimp only; exact .call hxs
        | some b =>
          dsimp only
          have hbMem := List.mem_of_find?_eq_some hfind
          have hbNm : b.fnName = nm := by have := List.find?_some hfind; simpa [beq_iff_eq] using this
          have hqNm : qualifyName nm = qualified b.fnName := by rw [← hbNm, qualifyName, hNoCol b hbMem]; rfl
          have hLenEq : (lowerCompressionExprList active inlineOps xs).length = xs.length :=
            lowerCompressionExprList_length active inlineOps xs
          cases hcan : b.canInline with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact .call hxs
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hop : b.op with
            | field fop => exact absurd hop (hNoFieldInl hInl b hbMem hcan fop)
            | goldilocks gop =>
              dsimp only
              cases hext : gop.isExt with
              | true => simp only [Bool.true_or, ↓reduceIte]; exact .call hxs
              | false =>
                cases htu : (gop == .toU64Bytes) with
                | true => simp only [Bool.false_or, ↓reduceIte]; exact .call hxs
                | false =>
                  have hneU64 : gop ≠ .toU64Bytes := fun hEq => by subst hEq; cases htu
                  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, compressionOpExpr, htu]
                  by_cases hlen : (lowerCompressionExprList active inlineOps xs).length = gop.arity
                  · simp only [hlen, beq_self_eq_true, ↓reduceIte, Option.getD_some, callE]
                    refine .callRename ?_ hxs
                    refine ⟨b, hbMem, ?_, ?_⟩
                    · simp [instanceName, Instance.symbol, hqNm]
                    · rw [hop]; exact ⟨hext, hneU64, by simp [instanceName, Instance.symbol,
                        CompressionIntrinsicsProof.qualifyName_goldilocksOp], hLenEq ▸ hlen⟩
                  · have hne : ((lowerCompressionExprList active inlineOps xs).length == gop.arity) = false :=
                      beq_false_of_ne hlen
                    simp only [hne, Bool.false_eq_true, ↓reduceIte]
                    cases gop <;> simp [GoldilocksOp.isExt] at hext ⊢
                    all_goals first | exact absurd rfl hneU64 | exact .call hxs
            | blake3 bop =>
              dsimp only
              by_cases hhw : bop = .hashWords ∨ bop = .compress ∨ bop = .mmcsCompress
              · rcases hhw with rfl | rfl | rfl <;> simp [compressionOpExpr] <;> exact .call hxs
              · have hneHW : bop ≠ .hashWords := fun h => hhw (Or.inl h)
                have hneC : bop ≠ .compress := fun h => hhw (Or.inr (Or.inl h))
                have hneM : bop ≠ .mmcsCompress := fun h => hhw (Or.inr (Or.inr h))
                have hOpEq : compressionOpExpr (.blake3 bop) (lowerCompressionExprList active inlineOps xs) =
                    if (lowerCompressionExprList active inlineOps xs).length == bop.arity then
                      some (callE bop.qualifiedCall (lowerCompressionExprList active inlineOps xs))
                    else none := by
                  cases bop <;>
                    first | exact absurd rfl hneHW | exact absurd rfl hneC | exact absurd rfl hneM | rfl
                rw [hOpEq]
                by_cases hlen : (lowerCompressionExprList active inlineOps xs).length = bop.arity
                · simp only [hlen, beq_self_eq_true, ↓reduceIte, Option.getD_some, callE]
                  refine .callRename ?_ hxs
                  refine ⟨b, hbMem, ?_, ?_⟩
                  · simp [instanceName, Instance.symbol, hqNm]
                  · rw [hop]; exact ⟨hneHW, hneC, hneM, by simp [instanceName, Instance.symbol,
                      CompressionIntrinsicsProof.qualifyName_blake3Op], hLenEq ▸ hlen⟩
                · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
                  exact .call hxs
            | witness wop =>
              dsimp only
              cases hix : wop.isIxvm with
              | true => simp [compressionOpExpr, hix]; exact .call hxs
              | false =>
                simp only [compressionOpExpr, hix, Bool.false_eq_true, ↓reduceIte]
                by_cases hlen : (lowerCompressionExprList active inlineOps xs).length = wop.arity
                · simp only [hlen, beq_self_eq_true, ↓reduceIte, Option.getD_some, callE]
                  refine .callRename ?_ hxs
                  refine ⟨b, hbMem, ?_, ?_⟩
                  · simp [instanceName, Instance.symbol, hqNm]
                  · rw [hop]; exact ⟨hix, by simp [instanceName, Instance.symbol,
                      CompressionIntrinsicsProof.qualifyName_witnessOp], hLenEq ▸ hlen⟩
                · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
                  exact .call hxs
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact .call hxs
  | .literal n => .literal n
  | .var x => .var x
  | .global nm ty => .global nm ty
  | .control s e => .control s e
  | .tuple xs => .tuple (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs)
  | .array xs => .array (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs)
  | .construct _ _ _ xs => .construct (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs)
  | .constructAs _ _ _ xs => .constructAs (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs)
  | .record _ fs => .record (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl fs)
  | .update _ fs => .update (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl fs)
  | .builtin _ xs => .builtin (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs)
  | .repeat x _ => .«repeat» (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl x)
  | .index a _ => .index (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl a)
  | .slice a _ _ => .slice (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl a)
  | .member e _ => .member (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl e)
  | .project e _ => .project (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl e)
  | .store v => .store (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl v)
  | .load p => .load (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl p)
  | .hint _ v _ => .hint (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl v)
  | .neg x => .neg (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl x)
  | .binary _ a b => .binary
      (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl a)
      (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl b)
  | .letValue _ v b => .letValue
      (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl v)
      (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl b)
  | .matchValue sc arms => .matchValue
      (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl sc)
      (callRewArms_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl arms)

private theorem callRewList_lowerCompressionExpr (active : List CompressionBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false)
    (hNoFieldInl : inlineOps = true → ∀ b ∈ active, b.canInline = true → ∀ fop, b.op ≠ .field fop) :
    ∀ xs, CallRewList (compressionRewSym active) xs (lowerCompressionExprList active inlineOps xs)
  | [] => .nil
  | x :: xs => .cons (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl x)
      (callRewList_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl xs)

private theorem callRewArms_lowerCompressionExpr (active : List CompressionBinding) (inlineOps : Bool)
    (hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false)
    (hNoFieldInl : inlineOps = true → ∀ b ∈ active, b.canInline = true → ∀ fop, b.op ≠ .field fop) :
    ∀ arms, CallRewArms (compressionRewSym active) arms (lowerCompressionArms active inlineOps arms)
  | [] => .nil
  | (_, b) :: rest => .cons
      (callRewRel_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl b)
      (callRewArms_lowerCompressionExpr active inlineOps hNoCol hNoFieldInl rest)

end

private theorem lowerCompressionFn_name_params_ext (bindings : List CompressionBinding) (inlineOps : Bool)
    (f : Fn) (enums : List Aiur.Generic.EnumDecl) (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    (lowerCompressionFn bindings inlineOps f enums objBL bAsS).name = f.name ∧
    (lowerCompressionFn bindings inlineOps f enums objBL bAsS).params = f.params := by
  unfold lowerCompressionFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b => dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩

end

/-- **Extended Enum-Preserving & Non-Vacuous `CompressionLowerBridgeExt` (`S5-06` + `S5-13`)**:
covers `blake3.hash_words` AND all 8 `ixvm.io.*` ops with arbitrary non-empty `cfg.enums ≠ []`,
real-`Generic.Source`-inhabitable `WorldProvidesFnsSame` / `WorldProvidesFnsSim` / `ExtPrepareValEq`,
and `CompressionIntrinsicWorldExt`. -/
structure CompressionLowerBridgeExt
    (wPruned : World F) (cfg : CompressionConfig) (fns : List Fn)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) (wOrig : World F) where
  wMid : World F
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned
    (match cfg.pruneRoots with
     | some roots => pruneUnreachable roots (lowerCompressionOpsCoreWith cfg fns objBL bAsS)
     | none => lowerCompressionOpsCoreWith cfg fns objBL bAsS)
  midHas : WorldHasFns wMid (lowerCompressionOpsCoreWith cfg fns objBL bAsS)
  midSame : WorldProvidesFnsSame wPruned wMid (lowerCompressionOpsCoreWith cfg fns objBL bAsS)
  origSim : WorldProvidesFnsSim wMid wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ (match cfg.pruneRoots with
            | some roots => pruneUnreachable roots (lowerCompressionOpsCoreWith cfg fns objBL bAsS)
            | none => lowerCompressionOpsCoreWith cfg fns objBL bAsS),
      qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ExtPrepareValEq wMid wOrig (lowerCompressionOpsCoreWith cfg fns objBL bAsS)
  constOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    exprCallsOk [] (notAdapterCall (compressionAdaptersExt cfg fns objBL)) body = true
  extCallsOk : ∀ nm args types locals body,
    (∀ g ∈ lowerCompressionOpsCoreWith cfg fns objBL bAsS, qualified g.name ≠ nm) →
    wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (compressionAdaptersExt cfg fns objBL)) body = true
  fnCallsOk : ∀ f ∈ fns,
    let active := activeCompressionBindings cfg
    (∀ b, active.find? (·.fnName == f.name) = some b →
      f.typeParams.isEmpty = true →
      ∀ body', compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
        f.result cfg.enums objBL bAsS = some body' →
      isCanonicalCompressionSig b.op (if b.dropFirstParam then f.params.drop 1 else f.params) f.result body') →
    exprCallsOk [] (notAdapterCall (compressionAdaptersExt cfg fns objBL))
      (qualifyExprF F (lowerCompressionFn active cfg.inlineOps f cfg.enums objBL bAsS).body) = true
  noFieldInline : cfg.inlineOps = true → ∀ b ∈ activeCompressionBindings cfg,
    b.canInline = true → ∀ fop, b.op ≠ .field fop
  intrinsicWorld : CompressionIntrinsicWorldExt wOrig (activeCompressionBindings cfg)
  enumBindSim : CompressionEnumBindSimExt wMid wOrig cfg fns objBL bAsS

theorem CompressionLowerBridgeExt.backward
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    (bridge : CompressionLowerBridgeExt wPruned cfg fns objBL bAsS wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    (hNotAdap : notAdapterCall (compressionAdaptersExt cfg fns objBL) nm = true)
    (hArgs : ValEqList hOpt hOrig hOpt.length argsOpt argsOrig)
    (ev : EvalFn wPruned nm argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig nm argsOrig hOrig rOrig hOrig' ∧
      ValEq hOpt' hOrig' hOpt'.length rOpt rOrig := by
  have evMid : EvalFn bridge.wMid nm argsOpt hOpt rOpt hOpt' := by
    have hPH := bridge.prunedHas; have hEPM := bridge.extPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPH hEPM
      refine evalFn_of_worldSub ⟨bridge.auxPM, fun nm' args' res hprep => ?_⟩ ev
      by_cases hex : ∃ f ∈ lowerCompressionOpsCoreWith cfg fns objBL bAsS, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨ts, loc, bod⟩
        obtain ⟨rfl, _, rfl, rfl⟩ := hPH f hf args' ts loc bod hprep
        exact bridge.midSame f hf args' _ hprep
      · exact hEPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    | some roots =>
      rw [hroots] at hPH hEPM
      exact pruneUnreachable_backward_same bridge.auxPM bridge.midSame hEPM hPH ev
  have hMH := bridge.midHas; have hEMO := bridge.extMO; have hECO := bridge.extCallsOk
  unfold lowerCompressionOpsCoreWith at hMH hEMO hECO
  change WorldHasFns bridge.wMid (if (activeCompressionBindings cfg).isEmpty then fns
    else fns.map (fun f => lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f cfg.enums objBL bAsS) ++
      demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL) at hMH
  change ExtPrepareValEq bridge.wMid wOrig (if (activeCompressionBindings cfg).isEmpty then fns
    else fns.map (fun f => lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f cfg.enums objBL bAsS) ++
      demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL) at hEMO
  change ∀ nm args types locals body,
    (∀ g ∈ (if (activeCompressionBindings cfg).isEmpty then fns
      else fns.map (fun f => lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f cfg.enums objBL bAsS) ++
        demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL), qualified g.name ≠ nm) →
    bridge.wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (compressionAdaptersExt cfg fns objBL)) body = true at hECO
  by_cases hempty : (activeCompressionBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hMH hEMO hECO
    have hNoAdap : compressionAdaptersExt cfg fns objBL = [] := by
      simp [compressionAdaptersExt, hempty]
    have hConst0 : ∀ nm ty pat body, bridge.wMid.constant nm ty = .ok pat →
        Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] (notAdapterCall []) body = true :=
      fun nm' ty pat bod hc ht => by simpa [hNoAdap] using bridge.constOk nm' ty pat bod hc ht
    have hECO0 : ∀ nm args types locals body,
        (∀ g ∈ fns ++ [], qualified g.name ≠ nm) →
        bridge.wMid.prepare nm args = .ok (types, locals, body) →
        exprCallsOk types (notAdapterCall []) body = true :=
      fun nm' a ts l b hn hp => by simpa [hNoAdap] using hECO nm' a ts l b (by simpa using hn) hp
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO
      (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩) (by simpa using hMH) (by simpa using hEMO)
      hConst0 hECO0 bridge.plain ?_ (by simpa [hNoAdap] using hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt _ hvs hcall evBody
    obtain rfl : f = f' := unique_fn_of_nodup bridge.ndNames f f' hf hf' hnm.symm
    obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
      evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall
        (CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _)
        (EnvValEq.zip hvs) evBody
    exact ⟨rOrig, hOrig', .intro (bridge.origSim f hf aOpt aOrig h1 h2 resOpt prepOpt hvs) evOrig, hr⟩
  · have hemptyF : (activeCompressionBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte] at hMH hEMO hECO
    set active := activeCompressionBindings cfg
    set adapters := demandedAdapterFns cfg.enums active fns objBL
    set fns' := fns.map fun f => lowerCompressionFn active cfg.inlineOps f cfg.enums objBL bAsS
    have hAdapEq : compressionAdaptersExt cfg fns objBL = adapters := by
      simp [compressionAdaptersExt, active, adapters, hemptyF]
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns' := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ =>
        lowerCompressionFn_name_params_ext active cfg.inlineOps f cfg.enums objBL bAsS
    have hPlainOpt : ∀ f' ∈ fns', isPlainExpr f'.body = true := by
      intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerCompressionFn_plain active cfg.inlineOps cfg.enums objBL (bridge.plain f hf) bAsS
    have hConst0 := hAdapEq ▸ bridge.constOk
    have hECO0 := hAdapEq ▸ hECO
    refine world_transformBodies_withAdapters_valEq_backward bridge.auxMO hrel hMH hEMO
      hConst0 hECO0 hPlainOpt ?_ (hAdapEq ▸ hNotAdap) hArgs evMid
    intro f f' hf hf' hnm _ aOpt aOrig h1 h2 h1' r1 d resOpt prepOpt hlenOpt hvs hcall evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerCompressionFn_name_params_ext active cfg.inlineOps g cfg.enums objBL bAsS).1.symm.trans hnm
    have hgf : g = f := unique_fn_of_nodup bridge.ndNames g f hg hf hgnm
    subst hgf
    have hRewSym : ∀ {symOrig symOpt : String} {arity : Nat} {args : List (SourceValue F)}
        {ha hb : Heap F} {rv : SourceValue F},
        compressionRewSym active symOrig symOpt arity → args.length = arity →
        EvalFn wOrig symOpt args ha rv hb →
        ∃ rOrig hOrig', EvalFn wOrig symOrig args ha rOrig hOrig' ∧ ValEq hb hOrig' hb.length rv rOrig := by
      rintro symOrig symOpt arity args ha hb rv ⟨b, hbMem, rfl, hCase⟩ hlen evCal
      have hbSpec := bridge.intrinsicWorld.bindings_ok b hbMem
      cases hop : b.op with
      | field fop => rw [hop] at hCase; exact False.elim hCase
      | goldilocks gop =>
        rw [hop] at hCase
        obtain ⟨hext, hneU64, rfl, rfl⟩ := hCase
        simp only [CompressionBindingSpecExt, hop] at hbSpec
        have hgl := bridge.intrinsicWorld.goldilocks ⟨b, hbMem, gop, hop⟩
        have hRel : GoldilocksOpBodyRel F gop args rv ∧ hb = ha := by
          cases gop <;> simp [GoldilocksOp.isExt] at hext
          · rcases args with _ | ⟨a, _ | ⟨c, _ | _⟩⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, xc, rfl, rfl, rfl, rfl⟩ := hgl.gl_add evCal
            exact ⟨⟨xa, xc, rfl, rfl, rfl⟩, rfl⟩
          · rcases args with _ | ⟨a, _ | ⟨c, _ | _⟩⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, xc, rfl, rfl, rfl, rfl⟩ := hgl.gl_sub evCal
            exact ⟨⟨xa, xc, rfl, rfl, rfl⟩, rfl⟩
          · rcases args with _ | ⟨a, _ | ⟨c, _ | _⟩⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, xc, rfl, rfl, rfl, rfl⟩ := hgl.gl_mul evCal
            exact ⟨⟨xa, xc, rfl, rfl, rfl⟩, rfl⟩
          · rcases args with _ | ⟨a, _ | _⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, rfl, rfl, rfl⟩ := hgl.gl_neg evCal
            exact ⟨⟨xa, rfl, rfl⟩, rfl⟩
          · rcases args with _ | ⟨a, _ | _⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, rfl, rfl, rfl⟩ := hgl.gl_inverse evCal
            exact ⟨⟨xa, rfl, rfl⟩, rfl⟩
          · rcases args with _ | ⟨a, _ | _⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, rfl, rfl, rfl⟩ := hgl.gl_is_zero evCal
            exact ⟨⟨xa, rfl, rfl⟩, rfl⟩
          · rcases args with _ | ⟨a, _ | ⟨c, _ | _⟩⟩ <;> simp [GoldilocksOp.arity] at hlen
            obtain ⟨xa, xc, rfl, rfl, rfl, rfl⟩ := hgl.gl_eq evCal
            exact ⟨⟨xa, xc, rfl, rfl, rfl⟩, rfl⟩
          · exact absurd rfl hneU64
        obtain ⟨hOrig', _, evFn⟩ := hbSpec.2.2 args rv ha hRel.1
        exact ⟨rv, hOrig', evFn,
          PartialEvalProof.ValEq.refl_of_pointerFree (goldilocksOpBodyRel_pointerFree hRel.1)⟩
      | blake3 bop =>
        rw [hop] at hCase
        obtain ⟨hneHW, hneC, hneM, rfl, rfl⟩ := hCase
        cases bop with
        | hashWords => exact absurd rfl hneHW
        | compress => exact absurd rfl hneC
        | mmcsCompress => exact absurd rfl hneM
        | compressInit | hash | packDigest =>
          simp only [CompressionBindingSpecExt, hop] at hbSpec
          exact hbSpec.2.2 args ha hb rv hlen evCal
      | witness wop =>
        rw [hop] at hCase
        obtain ⟨hnotIx, rfl, rfl⟩ := hCase
        simp only [CompressionBindingSpecExt, hop] at hbSpec
        have hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld wOrig :=
          fun hw => bridge.intrinsicWorld.starkIO ⟨b, hbMem, hw.imp
            (fun h1 => hop.trans (congrArg CompressionOp.witness h1))
            (fun h2 => hop.trans (congrArg CompressionOp.witness h2))⟩
        have hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld wOrig :=
          fun hw => bridge.intrinsicWorld.kzgIO ⟨b, hbMem, hw.imp
            (fun h1 => hop.trans (congrArg CompressionOp.witness h1))
            (fun h2 => hop.trans (congrArg CompressionOp.witness h2))⟩
        obtain ⟨ext, bs, hrelW, hvalW⟩ :=
          evalFn_witnessOp_sound hsio hkio (fun h => by simp [hnotIx] at h) hlen evCal
        exact hbSpec.2.2 args ha hb rv bs hlen (Or.inr ⟨hnotIx, evCal⟩) ext hrelW hvalW
    have hNoCol : ∀ b ∈ active, hasDoubleColon b.fnName.toList = false :=
      fun b hb => (bridge.intrinsicWorld.bindings_ok b hb).1
    have hFallback : (∀ b, active.find? (·.fnName == g.name) = some b →
        g.typeParams.isEmpty = true →
        ∀ body', compressionOpBody b.op (if b.dropFirstParam then g.params.drop 1 else g.params)
          g.result cfg.enums objBL bAsS = some body' →
        isCanonicalCompressionSig b.op (if b.dropFirstParam then g.params.drop 1 else g.params) g.result body') →
        (lowerCompressionFn active cfg.inlineOps g cfg.enums objBL bAsS).body =
          lowerCompressionExpr active cfg.inlineOps g.body →
        ∃ rOrig hOrig', EvalFn wOrig (qualified g.name) aOrig h2 rOrig hOrig' ∧
          ValEq h1' hOrig' h1'.length r1 rOrig := by
      intro hCond hEqBody
      have hok : exprCallsOk [] (notAdapterCall adapters)
          (qualifyExprF F (lowerCompressionExpr active cfg.inlineOps g.body)) = true := by
        rw [← hEqBody]; exact hAdapEq ▸ bridge.fnCallsOk g hg hCond
      rw [hEqBody] at evBody
      obtain ⟨rOrig, hOrig', evOrig, hr⟩ :=
        evalExprN_callRew_valEq_backward bridge.auxMO hConst0 hcall hRewSym
          (callRewRel_lowerCompressionExpr active cfg.inlineOps hNoCol bridge.noFieldInline g.body)
          hok (EnvValEq.zip hvs) evBody
      have hprepG : bridge.wMid.prepare (qualified g.name) aOpt = .ok resOpt := by
        simpa [(lowerCompressionFn_name_params_ext active cfg.inlineOps g cfg.enums objBL bAsS).1] using prepOpt
      exact ⟨rOrig, hOrig', .intro (bridge.origSim g hg aOpt aOrig h1 h2 resOpt hprepG hvs) evOrig, hr⟩
    cases hfind : active.find? (·.fnName == g.name) with
    | none =>
      exact hFallback (fun _ hb => by rw [hfind] at hb; cases hb) (by simp [lowerCompressionFn, hfind])
    | some b =>
      cases htp : g.typeParams.isEmpty with
      | false =>
        exact hFallback (fun _ _ h => by rw [htp] at h; cases h)
          (by simp [lowerCompressionFn, hfind, htp])
      | true =>
        cases hbody : compressionOpBody b.op
            (if b.dropFirstParam then g.params.drop 1 else g.params) g.result cfg.enums objBL bAsS with
        | none =>
          exact hFallback (fun b' hb' _ _ hs => by
              rw [hfind] at hb'; injection hb' with hEq; subst hEq; rw [hbody] at hs; cases hs)
            (by unfold lowerCompressionFn; simp only [hfind, htp, ↓reduceIte, hbody])
        | some body' =>
          have hBodyEq : (lowerCompressionFn active cfg.inlineOps g cfg.enums objBL bAsS).body = body' := by
            unfold lowerCompressionFn; simp only [hfind, htp, ↓reduceIte, hbody]
          have hbMem : b ∈ active := List.mem_of_find?_eq_some hfind
          have hbNm : b.fnName = g.name := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          by_cases hCanon : isCanonicalCompressionSig b.op
              (if b.dropFirstParam then g.params.drop 1 else g.params) g.result body'
          · have hok : exprCallsOk [] (notAdapterCall adapters) (qualifyExprF F body') = true := by
              rw [← hBodyEq]
              exact hAdapEq ▸ bridge.fnCallsOk g hg (fun b' hb' _ b'' hs => by
                rw [hfind] at hb'; injection hb' with hEq; subst hEq
                rw [hbody, Option.some.injEq] at hs; subst hs; exact hCanon)
            rw [hBodyEq] at evBody
            obtain ⟨rMid, hOrigMid, evOrig, hrMid⟩ :=
              evalExprN_valEq_transfer_guarded bridge.auxMO hConst0 hcall hok (EnvValEq.zip hvs) evBody
            have hlenOrig : aOrig.length = g.params.length :=
              (PartialEvalProof.ValEqList.length_eq hvs).symm.trans hlenOpt
            have hprepG : bridge.wMid.prepare (qualified g.name) aOpt = .ok resOpt := by
              simpa [(lowerCompressionFn_name_params_ext active cfg.inlineOps g cfg.enums objBL bAsS).1] using prepOpt
            have hPrepOrig : ∀ wop, b.op = .witness wop →
                ∃ ts loc bod, wOrig.prepare (qualified b.fnName) aOrig = .ok (ts, loc, bod) := by
              intro _ _
              rw [hbNm]
              exact ⟨[], (g.params.map Prod.fst).zip aOrig, qualifyExprF F g.body,
                bridge.origSim g hg aOpt aOrig h1 h2 resOpt hprepG hvs⟩
            obtain ⟨rOrig, hOrig2, calOrig, hrOrig⟩ :=
              evalExpr_compressionOpBody_ext_backward bridge.intrinsicWorld hbMem
                (bridge.ndParams g hg) hCanon hlenOrig hPrepOrig hbody evOrig
            rw [hbNm] at calOrig
            exact ⟨rOrig, hOrig2, calOrig, valEq_trans hrMid hrOrig⟩
          · rw [hBodyEq] at evBody
            exact bridge.enumBindSim g hg b hfind htp body' hbody hCanon
              aOpt aOrig h1 h2 h1' r1 d hlenOpt hvs evBody

theorem CompressionLowerBridgeExt.backward_fields
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    (bridge : CompressionLowerBridgeExt wPruned cfg fns objBL bAsS wOrig)
    {nm : String} {xs : List F} {hOpt hOrig hOpt' : Heap F} {y : F}
    (hNotAdap : notAdapterCall (compressionAdaptersExt cfg fns objBL) nm = true)
    (ev : EvalFn wPruned nm (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig', EvalFn wOrig nm (xs.map Value.field) hOrig (.field y) hOrig' := by
  have hArgs : ValEqList hOpt hOrig hOpt.length (xs.map Value.field) (xs.map Value.field) :=
    PartialEvalProof.ValEqList.refl_of_pointerFree (by simp [Value.pointerFree])
  obtain ⟨rOrig, hOrig', evOrig, hr⟩ := bridge.backward hNotAdap hArgs ev
  have hrEq : Value.field y = rOrig :=
    PartialEvalProof.ValEq.eq_of_pointerFree (by simp [Value.pointerFree]) hr
  subst hrEq
  exact ⟨hOrig', evOrig⟩

end CompressionExt

/-! ## Section 5: Concrete Compile-Time Goldilocks Non-Vacuity Witness (`primLinks_nonvacuous_with_enums`)
& Axiom Fences

Constructively demonstrates on REAL `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` worlds
with **non-empty `enums`** (`witnessEnums ≠ []`):
1. Legacy `KernelPrimLink.KernelPrimBindingSpec` is provably `False` on a pure scalar Goldilocks
   function (`kernelPrimBindingSpec_legacy_false_on_pure`, `S5-13`).
2. Legacy `CompressionIntrinsicsProof.CompressionBindingSpec` is provably `False` on both
   `blake3.hash_words` and `ixvm.io.read_tag` (`S5-06`).
3. New `KernelPrimBindingSpecSafe`, `CompressionBindingSpecExt` (both `blake3.hash_words` AND
   `ixvm.io.read_tag`), `OpaqueContainerWorldBridgeSafe` (NO `ptrEq_backward`, `S5-12`),
   ALL 4 enum-preserving `*PrimLink` bridges (`KernelPrimLowerBridgeGen`,
   `BytesPrimLowerBridgeGen`, `CodecPrimLowerBridgeGen`, `ContainerPrimLowerBridgeGen`), AND
   `CompressionLowerBridgeExt` (with active `blake3.hash_words`) are ALL constructively inhabited
   with `cfg.enums = witnessEnums ≠ []` and ZERO `sorry`!
4. A concrete Goldilocks derivation `Prog::main_opaque(3, 4) ↦ 7` (allocating an opaque `MyTrie`
   handle rewritten to `ContainerPrim::RadixNode<Field>`) lifts backward through the composed
   bridges back to `witnessOrigSource.world`. -/

section GoldilocksWitness

open IxCC.AiurBackend.KernelPrimLink (KernelPrimOp KernelPrimBinding KernelPrimConfig)
open IxCC.AiurBackend.BytesPrimLink (BytesPrimConfig)
open IxCC.AiurBackend.CodecPrimLink (CodecPrimConfig)
open IxCC.AiurBackend.ContainerPrimLink (ContainerPrimConfig)
open IxCC.AiurBackend.CompressionIntrinsicsProof (activeCompressionBindings)

abbrev WitnessGLF := Aiur.Library.U32.Goldilocks.F

/-- Non-empty `Prog` enum declarations shared across all 5 linker configs (`witnessEnums ≠ []`). -/
def witnessEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "MyBool", typeParams := [], constructors :=
        [{ name := "False", fields := [] }, { name := "True", fields := [] }] }
  , { name := "MyTrie", typeParams := [], constructors :=
        [{ name := "Empty", fields := [] }] } ]

theorem witnessEnums_ne_nil : witnessEnums ≠ [] := by decide

/-- Opaque container spec eliminating `Prog::MyTrie` → `ContainerPrim::RadixNode<Field>`. -/
def witnessTrieSpec : OpaqueContainerSpec :=
  { enumName := "MyTrie", emptyCtor := "Empty", kind := .radixMap, valTy := .field }

/-- Minimal certified library enums present in both `witnessOrigSource` and `witnessTypeRewSource`. -/
private def witnessLibEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "ContainerPrim::RadixNode", typeParams := ["V"], constructors :=
        [{ name := "Empty", fields := [] }] }
  , { name := "Bytes::Stream", typeParams := [], constructors :=
        [{ name := "Empty", fields := [] }] } ]

/-- Minimal library functions (`ContainerPrim::addr_empty<V>`, `Blake3::hash`, `Blake3::pack_digest`). -/
private def witnessLibFns : List (Aiur.Generic.Function WitnessGLF) :=
  [ { name := "ContainerPrim::addr_empty", typeParams := ["V"], params := [],
      result := .ptr (.named "ContainerPrim::RadixNode" [.param "V"]),
      body := .store (.construct "ContainerPrim::RadixNode" (some [.param "V"]) "Empty" []) }
  , { name := "Blake3::hash", typeParams := [],
      params := [("s", .named "Bytes::Stream" [])],
      result := .array .field 8,
      body := .array (List.replicate 8 (.literal 0)) }
  , { name := "Blake3::pack_digest", typeParams := [],
      params := [("cv", .array .field 8)],
      result := .array .field 8,
      body := .var "cv" } ]

/-- Pure scalar `kp_add(a, b) = a + b`: refutes legacy `KernelPrimBindingSpec` and inhabits
`KernelPrimBindingSpecSafe`. -/
def witnessKpAddFn : Fn :=
  { name := "kp_add", params := [("a", .field), ("b", .field)], result := .field,
    body := .binary .add (vE "a") (vE "b") }

/-- Bound opaque container op `trie_get(t : &MyTrie, x : Field) -> Field := x`. -/
def witnessTrieGetFn : Fn :=
  { name := "trie_get", params := [("t", .ptr (.named "MyTrie" [])), ("x", .field)],
    result := .field, body := vE "x" }

/-- Canonical `blake3.hash_words` binding `b3_hw(s : Bytes::Stream) -> [Field; 8]`. -/
def witnessB3HwFn : Fn :=
  { name := "b3_hw", params := [("s", WitnessIO.byteStreamTy)], result := .array .field 8,
    body := callE "Blake3::pack_digest" [callE "Blake3::hash" [vE "s"]] }

/-- Canonical `ixvm.io.read_tag` binding `io_tag(ch : Field, key : [Field; 32]) -> Field`. -/
def witnessIoTagFn : Fn :=
  { name := "io_tag", params := [("ch", .field), ("key", .array .field 32)], result := .field,
    body := .hint .field (litE 0) "tag" }

/-- Main entry function allocating an opaque `MyTrie` handle (NO `.load`, NO `.ptrEq`!) and
computing `kp_add(trie_get(t, a), b)`. -/
def witnessMainFn : Fn :=
  { name := "main_opaque", params := [("a", .field), ("b", .field)], result := .field,
    body := letE "t" (.store (.construct "MyTrie" (some []) "Empty" []))
      (callE "kp_add" [callE "trie_get" [vE "t", vE "a"], vE "b"]) }

def witnessProgFns : List Fn :=
  [witnessKpAddFn, witnessTrieGetFn, witnessB3HwFn, witnessIoTagFn, witnessMainFn]

def witnessOrigProg : Aiur.Generic.Program Nat :=
  { enums := witnessEnums, functions := witnessProgFns }

def witnessTypeRewProg : Aiur.Generic.Program Nat :=
  rewriteContainerTypesProgram [witnessTrieSpec] witnessOrigProg

def witnessKpAddBinding : KernelPrimBinding :=
  { fnName := "kp_add", op := .natAdd }

def witnessB3HwBinding : CompressionBinding :=
  { fnName := "b3_hw", op := .blake3 .hashWords, canInline := false }

def witnessIoTagBinding : CompressionBinding :=
  { fnName := "io_tag", op := .witness .ixvmReadTag, canInline := false }

private def qualifyWitnessEnum (ed : Aiur.Generic.EnumDecl) : Aiur.Generic.EnumDecl :=
  { name := qualified ed.name
    typeParams := ed.typeParams
    constructors := ed.constructors.map fun c =>
      { name := c.name, fields := c.fields.map qualifyTy } }

private def qualifyWitnessFn (f : Fn) : Aiur.Generic.Function WitnessGLF :=
  { name := qualified f.name
    typeParams := f.typeParams
    params := f.params.map fun (n, t) => (n, qualifyTy t)
    result := qualifyTy f.result
    body := qualifyExprF WitnessGLF f.body
    isInline := f.isInline }

private def witnessEmptyTables : Aiur.Program WitnessGLF :=
  { functions := [], enums := [], tables := [], maps := [] }

private theorem witnessEmptyTables_checked : Aiur.typecheck witnessEmptyTables = .ok () := rfl

private def mkWitnessSourceProg (prog : Aiur.Generic.Program Nat) : Aiur.Generic.Program WitnessGLF :=
  { enums := witnessLibEnums ++ prog.enums.map qualifyWitnessEnum
    functions := witnessLibFns ++ prog.functions.map qualifyWitnessFn }

private def mkWitnessSource (prog : Aiur.Generic.Program Nat) : Aiur.Generic.Source WitnessGLF :=
  ⟨mkWitnessSourceProg prog, witnessEmptyTables, witnessEmptyTables_checked⟩

/-- Real original `Aiur.Generic.Source WitnessGLF` with non-empty `enums` (`witnessEnums`). -/
def witnessOrigSource : Aiur.Generic.Source WitnessGLF := mkWitnessSource witnessOrigProg

/-- Real opaque-type-rewritten `Aiur.Generic.Source WitnessGLF` (replacing `MyTrie` with
`ContainerPrim::RadixNode<Field>` while preserving `Prog::MyBool`). -/
def witnessTypeRewSource : Aiur.Generic.Source WitnessGLF := mkWitnessSource witnessTypeRewProg

/-- All 5 linker configs instantiated with non-empty `cfg.enums = witnessEnums ≠ []`! -/
def witnessCompCfg : CompressionConfig :=
  { bindings := [witnessB3HwBinding], enums := witnessEnums, inlineOps := false, pruneRoots := none }
def witnessKernCfg : KernelPrimConfig :=
  { bindings := [], enums := witnessEnums, inlineOps := false, pruneRoots := none }
def witnessBytesCfg : BytesPrimConfig :=
  { bindings := [], enums := witnessEnums, inlineOps := false, pruneRoots := none }
def witnessCodecCfg : CodecPrimConfig :=
  { bindings := [], enums := witnessEnums, inlineOps := false, pruneRoots := none }
def witnessContCfg : ContainerPrimConfig :=
  { bindings := [], enums := witnessEnums, inlineOps := false, pruneRoots := none }

private theorem sourceFunction?_of_find_plain {p : Aiur.Generic.Program WitnessGLF}
    {nm : String} {g : Aiur.Generic.Function WitnessGLF}
    (hNoDol : nm.toList.head? ≠ some '$')
    (hFind : p.findFunction? nm = some g) (htp : g.typeParams = []) :
    p.sourceFunction? nm =
      some ⟨[], g.params.map fun (n, t) => (n, (t.subst []).toCore), g.body⟩ := by
  have hSym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    have hs : (Instance.mk nm []).symbol = nm := by simp [Instance.symbol]
    rw [← hs]; exact Instance.ofSymbol_symbol ⟨nm, []⟩ (fun _ => hNoDol)
  simp [Aiur.Generic.Program.sourceFunction?, hSym, Except.toOption, bind, Option.bind,
    Except.bind, pure, Except.pure, hFind, htp, Aiur.Generic.arguments]

private theorem witness_findFunction_of_mk (prog : Aiur.Generic.Program Nat)
    (hnd : (prog.functions.map (·.name)).Nodup) {f : Fn} (hf : f ∈ prog.functions) :
    (mkWitnessSourceProg prog).findFunction? (qualified f.name) = some (qualifyWitnessFn f) := by
  unfold Aiur.Generic.Program.findFunction? mkWitnessSourceProg
  simp only [witnessLibFns, List.cons_append, List.nil_append, List.find?_cons]
  have hne1 : ("ContainerPrim::addr_empty" == qualified f.name) = false := by
    apply beq_false_of_ne; intro h
    have h0 := congrArg (fun s => s.toList.head?) h
    simp [qualified, moduleName, String.toList_append] at h0
  have hne2 : ("Blake3::hash" == qualified f.name) = false := by
    apply beq_false_of_ne; intro h
    have h0 := congrArg (fun s => s.toList.head?) h
    simp [qualified, moduleName, String.toList_append] at h0
  have hne3 : ("Blake3::pack_digest" == qualified f.name) = false := by
    apply beq_false_of_ne; intro h
    have h0 := congrArg (fun s => s.toList.head?) h
    simp [qualified, moduleName, String.toList_append] at h0
  simp only [hne1, hne2, hne3]
  generalize hfns : prog.functions = fns at hnd hf ⊢
  clear hfns
  induction fns with
  | nil => cases hf
  | cons g gs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.find?_cons, qualifyWitnessFn]
    rcases List.mem_cons.mp hf with rfl | htl
    · simp
    · have hne : (qualified g.name == qualified f.name) = false := by
        apply beq_false_of_ne; intro hq
        simp only [qualified, moduleName, String.append_right_inj] at hq
        exact hnd.1 (hq ▸ List.mem_map_of_mem htl)
      simp only [hne]; exact ih hnd.2 htl

private theorem prepare_ok_inv {enums : String → Option Aiur.EnumDecl}
    {sf : Aiur.Generic.SourceFunction WitnessGLF}
    {args : List (SourceValue WitnessGLF)}
    {res : Aiur.Generic.SourceSemantics.Types × Environment WitnessGLF Nat × Aiur.Generic.Expr WitnessGLF}
    (h : SourceFunction.prepare enums sf args = .ok res) :
    sf.params.map Prod.snd = args.map Value.type ∧
    (args.map (wellFormed enums)).all id = true ∧
    res = (sf.types, (sf.params.map Prod.fst).zip args, sf.body) := by
  unfold SourceFunction.prepare at h
  by_cases hc : sf.params.map Prod.snd = args.map Value.type ∧
      (args.map (wellFormed enums)).all id = true
  · simp only [hc, and_self, ↓reduceIte, Except.ok.injEq] at h
    exact ⟨hc.1, hc.2, h.symm⟩
  · simp only [hc, ↓reduceIte] at h; cases h

private theorem sourceFunction?_inv {p : Aiur.Generic.Program WitnessGLF} {nm : String}
    {sf : Aiur.Generic.SourceFunction WitnessGLF}
    (h : p.sourceFunction? nm = some sf) :
    ∃ inst g,
      Instance.ofSymbol nm = .ok inst ∧
      p.findFunction? inst.name = some g ∧
      g.typeParams.length = inst.types.length ∧
      sf = { types := g.typeParams.zip inst.types
             params := g.params.map fun (n, t) => (n, (t.subst (g.typeParams.zip inst.types)).toCore)
             body := g.body } := by
  unfold Aiur.Generic.Program.sourceFunction? at h
  cases hI : Instance.ofSymbol nm with
  | error _ => simp [hI, Except.toOption] at h
  | ok inst =>
    simp only [hI, Except.toOption, bind, Option.bind] at h
    cases hF : p.findFunction? inst.name with
    | none => simp [hF] at h
    | some g =>
      simp only [hF] at h
      unfold Aiur.Generic.arguments at h
      by_cases hlen : g.typeParams.length = inst.types.length
      · simp [hlen, bind, Except.bind, pure, Except.pure] at h
        exact ⟨inst, g, rfl, hF, hlen, h.symm⟩
      · have hne : (g.typeParams.length != inst.types.length) = true := bne_iff_ne.mpr hlen
        simp [hne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem witness_worldHasFns_of_mk (prog : Aiur.Generic.Program Nat)
    (hnd : (prog.functions.map (·.name)).Nodup)
    (htp : ∀ f ∈ prog.functions, f.typeParams = []) :
    WorldHasFns (mkWitnessSource prog).world prog.functions := by
  intro f hf args ts loc bod hprep
  have hFind := witness_findFunction_of_mk prog hnd hf
  have hNoDol : (qualified f.name).toList.head? ≠ some '$' := by
    simp [qualified, moduleName, String.toList_append]
  have hsf := sourceFunction?_of_find_plain hNoDol hFind (htp f hf)
  simp only [mkWitnessSource, Aiur.Generic.Source.world, sourceWorld, hsf] at hprep
  obtain ⟨hc1, _, hres⟩ := prepare_ok_inv hprep
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl⟩ := hres
  have hNames : ((qualifyWitnessFn f).params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.fst =
      f.params.map Prod.fst := by
    simp [qualifyWitnessFn, List.map_map, Function.comp_def]
  have hLen : args.length = (f.params.map Prod.fst).length := by
    have h1 := congrArg List.length hc1
    simpa [qualifyWitnessFn] using h1.symm
  exact ⟨rfl, hLen, by rw [hNames], rfl⟩

private theorem witness_self_providesSame (prog : Aiur.Generic.Program Nat)
    (hnd : (prog.functions.map (·.name)).Nodup)
    (htp : ∀ f ∈ prog.functions, f.typeParams = []) :
    WorldProvidesFnsSame (mkWitnessSource prog).world (mkWitnessSource prog).world prog.functions :=
  worldProvidesFnsSame_of_sources rfl
    (fun f hf => ⟨qualifyWitnessFn f, witness_findFunction_of_mk prog hnd hf, htp f hf,
      by simp [qualifyWitnessFn, List.map_map, Function.comp_def]⟩)
    (fun f hf => ⟨qualifyWitnessFn f, witness_findFunction_of_mk prog hnd hf, htp f hf,
      by simp [qualifyWitnessFn, List.map_map, Function.comp_def],
      by simp [qualifyWitnessFn, List.map_map, Function.comp_def], rfl⟩)

private theorem witness_self_providesSim (prog : Aiur.Generic.Program Nat)
    (hnd : (prog.functions.map (·.name)).Nodup)
    (htp : ∀ f ∈ prog.functions, f.typeParams = []) :
    WorldProvidesFnsSim (mkWitnessSource prog).world (mkWitnessSource prog).world prog.functions :=
  worldProvidesFnsSim_of_sources rfl
    (fun f hf => ⟨qualifyWitnessFn f, witness_findFunction_of_mk prog hnd hf, htp f hf,
      by simp [qualifyWitnessFn, List.map_map, Function.comp_def]⟩)
    (fun f hf => ⟨qualifyWitnessFn f, witness_findFunction_of_mk prog hnd hf, htp f hf,
      by simp [qualifyWitnessFn, List.map_map, Function.comp_def],
      by simp [qualifyWitnessFn, List.map_map, Function.comp_def], rfl⟩)

private theorem witness_orig_ndNames : (witnessOrigProg.functions.map (·.name)).Nodup := by decide
private theorem witness_orig_tp : ∀ f ∈ witnessOrigProg.functions, f.typeParams = [] := by
  intro f hf; simp only [witnessOrigProg, witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem witness_typeRew_ndNames : (witnessTypeRewProg.functions.map (·.name)).Nodup := by
  with_unfolding_all decide
private theorem witness_typeRew_tp : ∀ f ∈ witnessTypeRewProg.functions, f.typeParams = [] := by
  intro f hf
  simp only [witnessTypeRewProg, rewriteContainerTypesProgram, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, witnessOrigProg, witnessProgFns, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem witness_prepare_kpAdd_fields (a b : WitnessGLF) :
    witnessOrigSource.world.prepare (qualified "kp_add") [.field a, .field b] =
      .ok ([], [("a", .field a), ("b", .field b)], qualifyExprF WitnessGLF witnessKpAddFn.body) := by
  have hFind := witness_findFunction_of_mk witnessOrigProg witness_orig_ndNames
    (f := witnessKpAddFn) (by simp [witnessOrigProg, witnessProgFns])
  have hsf := sourceFunction?_of_find_plain (nm := qualified "kp_add") (by decide) hFind rfl
  simp [witnessOrigSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld, hsf,
    SourceFunction.prepare, qualifyWitnessFn, witnessKpAddFn, qualifyTy,
    Aiur.Generic.Ty.toCore, Value.type, wellFormed]

/-- **Negative Control (`S5-13`)**: legacy `KernelPrimLink.KernelPrimBindingSpec` is provably
UNINHABITABLE (`→ False`) on the pure Goldilocks scalar function `Prog::kp_add`, because its
`scalarNat` field demands universal `∀ h', Heap.Extends h h' → EvalFn ... h (.field res) h'`. -/
theorem kernelPrimBindingSpec_legacy_false_on_pure :
    ¬ KernelPrimLink.KernelPrimBindingSpec witnessOrigSource.world witnessKpAddBinding := by
  intro hLeg
  have hEv : EvalFn witnessOrigSource.world (qualified "kp_add")
      [.field (1 : WitnessGLF), .field (2 : WitnessGLF)]
      ([] : Heap WitnessGLF) (.field (3 : WitnessGLF)) [.field (0 : WitnessGLF)] := by
    have h := hLeg.scalarNat rfl [1, 2] 3 [] [.field 0] rfl
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide)
      rfl (by decide) ⟨[.field 0], rfl⟩
    simpa [witnessKpAddBinding] using h
  cases hEv with
  | intro hprep evBody =>
    rw [witness_prepare_kpAdd_fields] at hprep
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    simp only [witnessKpAddFn, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
    cases evBody with
    | binary el er _ => cases el; cases er
  | returned hprep evExit =>
    rw [witness_prepare_kpAdd_fields] at hprep
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    exact no_evalExit_of_plain (by rw [isPlainExpr_qualifyExprF]; rfl) evExit

/-- **Negative Control (`S5-06`)**: legacy `CompressionBindingSpec` rejects `blake3.hash_words`. -/
theorem compressionBindingSpec_legacy_false_hashWords :
    ¬ CompressionIntrinsicsProof.CompressionBindingSpec witnessOrigSource.world witnessB3HwBinding :=
  fun h => h.2.2.1.1 rfl

/-- **Negative Control (`S5-06`)**: legacy `CompressionBindingSpec` rejects `ixvm.io.read_tag`. -/
theorem compressionBindingSpec_legacy_false_ixvmTag :
    ¬ CompressionIntrinsicsProof.CompressionBindingSpec witnessOrigSource.world witnessIoTagBinding := by
  intro h; have := h.2.2.1; simp [WitnessOp.isIxvm] at this

/-- **Constructive Positive Witness (`S5-13`)**: `KernelPrimBindingSpecSafe` IS inhabited by pure
`Prog::kp_add` on `witnessOrigSource.world` (with `hOrig' = hOrig`, zero `sorry`). -/
theorem witness_kernelPrimBindingSpecSafe :
    KernelPrimBindingSpecSafe witnessOrigSource.world witnessKpAddBinding where
  noColon := rfl
  canonical := by
    intro args ha hb rv hlen evCal _
    exfalso
    cases evCal with
    | intro hprep _ | returned hprep _ =>
      have hSym : Instance.ofSymbol KernelPrimOp.natAdd.qualifiedCall =
          .ok ⟨KernelPrimOp.natAdd.qualifiedCall, []⟩ := by
        have hs : (Instance.mk KernelPrimOp.natAdd.qualifiedCall []).symbol =
            KernelPrimOp.natAdd.qualifiedCall := by simp [Instance.symbol]
        rw [← hs]
        exact Instance.ofSymbol_symbol ⟨KernelPrimOp.natAdd.qualifiedCall, []⟩ (fun _ => by decide)
      have hsf : witnessOrigSource.program.sourceFunction? KernelPrimOp.natAdd.qualifiedCall = none := by
        unfold Aiur.Generic.Program.sourceFunction?
        rw [hSym]
        simp [Except.toOption, bind, Option.bind, witnessOrigSource, mkWitnessSource,
          mkWitnessSourceProg, witnessOrigProg, witnessProgFns, witnessLibFns,
          Aiur.Generic.Program.findFunction?, KernelPrimOp.qualifiedCall, qualifyWitnessFn,
          witnessKpAddFn, witnessTrieGetFn, witnessB3HwFn, witnessIoTagFn, witnessMainFn,
          qualified, moduleName]
      simp only [witnessKpAddBinding] at hprep
      simp only [witnessOrigSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld,
        Aiur.lookupMap, witnessEmptyTables, Aiur.Program.findMap?] at hprep
      simp only [witnessOrigSource, mkWitnessSource] at hsf
      rw [hsf] at hprep
      cases hprep
  scalarNat := by
    intro _ ns res hOrig hlen _ hev _
    simp only [witnessKpAddBinding] at hlen hev ⊢
    rcases ns with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hlen
    simp only [KernelPrimOp.evalScalarNat, Option.some.injEq] at hev
    rw [← hev]
    refine ⟨hOrig, Heap.Extends.refl hOrig, .intro (witness_prepare_kpAdd_fields a b) ?_⟩
    simp only [witnessKpAddFn, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    exact .binary (SourceSemantics.EvalExpr.var (value := .field (a : WitnessGLF)) (by simp))
      (SourceSemantics.EvalExpr.var (value := .field (b : WitnessGLF)) (by simp))
      (by simp [evalBinOp, Nat.cast_add])

/-- **Constructive Positive Witness (`S5-06`, `blake3.hash_words`)**:
`CompressionBindingSpecExt` IS constructively inhabited on `witnessOrigSource.world` for
`blake3.hash_words` (`witnessB3HwBinding`). -/
theorem witness_compressionBindingSpecExt_hashWords :
    CompressionBindingSpecExt witnessOrigSource.world witnessB3HwBinding := by
  refine ⟨rfl, rfl, fun vBs vCv r h h1 h2 evH evP => ?_⟩
  have hFindH : witnessOrigSource.program.findFunction? "Blake3::hash" = some (witnessLibFns[1]) := by
    simp [witnessOrigSource, mkWitnessSource, mkWitnessSourceProg, witnessLibFns,
      Aiur.Generic.Program.findFunction?]
  have hsfH := sourceFunction?_of_find_plain (nm := "Blake3::hash") (by decide) hFindH rfl
  have hFindB := witness_findFunction_of_mk witnessOrigProg witness_orig_ndNames
    (f := witnessB3HwFn) (by simp [witnessOrigProg, witnessProgFns])
  have hsfB := sourceFunction?_of_find_plain (nm := qualified "b3_hw") (by decide) hFindB rfl
  have hPrepH : ∃ res, witnessOrigSource.world.prepare "Blake3::hash" [vBs] = .ok res := by
    cases evH with | intro hp _ => exact ⟨_, hp⟩ | returned hp _ => exact ⟨_, hp⟩
  obtain ⟨_, hpH⟩ := hPrepH
  simp only [Aiur.Generic.Source.world, sourceWorld, hsfH] at hpH
  obtain ⟨hc1, hc2, _⟩ := prepare_ok_inv hpH
  have hPrepB : witnessOrigSource.world.prepare (qualified "b3_hw") [vBs] =
      .ok ([], [("s", vBs)], qualifyExprF WitnessGLF witnessB3HwFn.body) := by
    have hqBS : qualifyName "Bytes::Stream" = "Bytes::Stream" := rfl
    simp only [witnessLibFns, List.getElem_cons_succ, List.getElem_cons_zero, List.map,
      Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore] at hc1
    simp only [witnessOrigSource, mkWitnessSource, List.map, List.all, id_eq, Bool.and_true] at hc2
    simp [witnessOrigSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld,
      hsfB, SourceFunction.prepare, qualifyWitnessFn, witnessB3HwFn, WitnessIO.byteStreamTy,
      qualifyTy, hqBS, Aiur.Generic.Ty.toCore, hc1, hc2]
  refine ⟨r, h2, .intro hPrepB ?_, PartialEvalProof.ValEq.refl_of_pointerFree ?_⟩
  · have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
    have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
    have hInstP : instanceName [] "Blake3::pack_digest" (some []) = "Blake3::pack_digest" := by
      simp [instanceName, Instance.symbol]
    have hInstH : instanceName [] "Blake3::hash" (some []) = "Blake3::hash" := by
      simp [instanceName, Instance.symbol]
    simp only [witnessB3HwFn, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map, Option.map_some, hqP, hqH]
    exact .call (.cons (.call (.cons (SourceSemantics.EvalExpr.var (value := vBs) (by simp)) .nil)
      (by rw [hInstH]; exact evH)) .nil) (by rw [hInstP]; exact evP)
  · have hFindP : witnessOrigSource.program.findFunction? "Blake3::pack_digest" = some (witnessLibFns[2]) := by
      simp [witnessOrigSource, mkWitnessSource, mkWitnessSourceProg, witnessLibFns,
        Aiur.Generic.Program.findFunction?]
    have hsfP := sourceFunction?_of_find_plain (nm := "Blake3::pack_digest") (by decide) hFindP rfl
    cases evP with
    | intro hpP evPB =>
      simp only [Aiur.Generic.Source.world, sourceWorld, hsfP] at hpP
      obtain ⟨hcP1, _, hresP⟩ := prepare_ok_inv hpP
      simp only [Prod.mk.injEq] at hresP
      obtain ⟨rfl, rfl, rfl⟩ := hresP
      simp only [witnessLibFns, List.getElem_cons_succ, List.getElem_cons_zero] at evPB hcP1
      cases evPB with
      | var hl =>
        simp only [List.map, List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
          beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hl
        subst hl
        have ht : vCv.type = .tuple (List.replicate 8 .field) := by
          simp only [List.map, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore,
            List.cons.injEq, and_true] at hcP1
          exact hcP1.symm
        cases vCv with
        | tuple xs =>
          simp only [Value.type, Aiur.Ty.tuple.injEq] at ht
          have hall : ∀ v ∈ xs, v.pointerFree = true := by
            intro v hv
            have htv : v.type ∈ xs.map Value.type := List.mem_map_of_mem hv
            rw [ht, List.mem_replicate] at htv
            cases v <;> simp [Value.type, Value.pointerFree] at htv ⊢
          simpa [Value.pointerFree] using hall
        | field _ | construct _ _ _ | ptr _ _ => simp [Value.type] at ht
    | returned hpP evPE =>
      simp only [Aiur.Generic.Source.world, sourceWorld, hsfP] at hpP
      obtain ⟨_, _, hresP⟩ := prepare_ok_inv hpP
      simp only [Prod.mk.injEq] at hresP
      obtain ⟨rfl, rfl, rfl⟩ := hresP
      simp only [witnessLibFns, List.getElem_cons_succ, List.getElem_cons_zero] at evPE
      cases evPE

/-- **Constructive Positive Witness (`S5-06`, `ixvm.io.read_tag`)**:
`CompressionBindingSpecExt` IS constructively inhabited on `witnessOrigSource.world` for
`ixvm.io.read_tag` (`witnessIoTagBinding`). -/
theorem witness_compressionBindingSpecExt_ixvmTag :
    CompressionBindingSpecExt witnessOrigSource.world witnessIoTagBinding := by
  refine ⟨rfl, rfl, fun args h h' r bs _ hPrep _ hRel _ => ?_⟩
  rcases hPrep with ⟨ts, loc, bod, hprep⟩ | ⟨hFalse, _⟩
  · rcases hRel with ⟨n, _, rfl⟩
    have hFindT := witness_findFunction_of_mk witnessOrigProg witness_orig_ndNames
      (f := witnessIoTagFn) (by simp [witnessOrigProg, witnessProgFns])
    have hsfT := sourceFunction?_of_find_plain (nm := qualified "io_tag") (by decide) hFindT rfl
    have hBod : ts = [] ∧ bod = qualifyExprF WitnessGLF witnessIoTagFn.body := by
      have hp' := hprep
      simp only [witnessIoTagBinding, witnessOrigSource, mkWitnessSource,
        Aiur.Generic.Source.world, sourceWorld] at hp'
      rw [hsfT] at hp'
      obtain ⟨_, _, hres⟩ := prepare_ok_inv hp'
      simp only [Prod.mk.injEq] at hres
      exact ⟨hres.1, hres.2.2⟩
    obtain ⟨rfl, rfl⟩ := hBod
    refine ⟨.field (n : WitnessGLF), h, .intro hprep ?_, by rw [ValEq]⟩
    simp only [witnessIoTagFn, litE, qualifyExprF, qualifyExpr, qualifyTy, Aiur.Generic.Expr.map]
    have hCv : (Constant.toValue (.field (n : WitnessGLF)) : SourceValue WitnessGLF) =
        .field (n : WitnessGLF) := by
      simp [Constant.toValue, Value.mapAddress]
    rw [← hCv]
    refine .hint (value := .field (n : WitnessGLF)) .literal ?_
    simp [Aiur.Generic.Source.world, sourceWorld, hasType, Value.type,
      Aiur.Generic.Ty.subst_nil, Aiur.Generic.Ty.toCore, wellFormed]
  · simp [WitnessOp.isIxvm] at hFalse

mutual
private theorem wellFormed_mono {F A : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hsub : ∀ nm d, e1 nm = some d → e2 nm = some d) :
    ∀ (v : Value F A), wellFormed e1 v = true → wellFormed e2 v = true
  | .field _, _ => by simp [wellFormed]
  | .ptr _ _, _ => by simp [wellFormed]
  | .tuple xs, hwf => by
    simp only [wellFormed] at hwf ⊢
    exact wellFormedList_mono hsub xs hwf
  | .construct n c xs, hwf => by
    simp only [wellFormed] at hwf ⊢
    cases he1 : e1 n with
    | none => rw [he1] at hwf; simp [bind, Option.bind] at hwf
    | some d =>
      rw [he1] at hwf; rw [hsub n d he1]
      simp only [bind, Option.bind] at hwf ⊢
      cases hc : d.constructors.find? (·.name == c) with
      | none => rw [hc] at hwf; cases hwf
      | some ctor =>
        rw [hc] at hwf
        simp only [Bool.and_eq_true] at hwf ⊢
        exact ⟨hwf.1, wellFormedList_mono hsub xs hwf.2⟩
termination_by v => sizeOf v

private theorem wellFormedList_mono {F A : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hsub : ∀ nm d, e1 nm = some d → e2 nm = some d) :
    ∀ (xs : List (Value F A)), (xs.map (wellFormed e1)).all id = true →
      (xs.map (wellFormed e2)).all id = true
  | [], _ => rfl
  | x :: xs, hwf => by
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨wellFormed_mono hsub x hwf.1, wellFormedList_mono hsub xs hwf.2⟩
termination_by xs => sizeOf xs
end

private theorem witnessTypeRew_enum_sub (nm : String) (d : Aiur.EnumDecl)
    (h : witnessTypeRewSource.program.enum? nm = some d) :
    witnessOrigSource.program.enum? nm = some d := by
  unfold Aiur.Generic.Program.enum? at h ⊢
  cases hsym : Instance.ofSymbol nm with
  | error e => rw [hsym] at h; simp [bind, Except.bind, Except.toOption] at h
  | ok inst =>
    rw [hsym] at h
    simp only [bind, Except.bind, Except.toOption] at h ⊢
    unfold Aiur.Generic.resolveEnum at h ⊢
    cases hfind : witnessTypeRewSource.program.findEnum? inst.name with
    | none => rw [hfind] at h; simp at h
    | some ed =>
      rw [hfind] at h
      have hFindOrig : witnessOrigSource.program.findEnum? inst.name = some ed := by
        have hTR : witnessTypeRewSource.program.nominals =
            witnessLibEnums ++ [qualifyWitnessEnum (witnessEnums[0])] := by with_unfolding_all rfl
        have hOR : witnessOrigSource.program.nominals =
            (witnessLibEnums ++ [qualifyWitnessEnum (witnessEnums[0])]) ++
              [qualifyWitnessEnum (witnessEnums[1])] := by with_unfolding_all rfl
        unfold Aiur.Generic.Program.findEnum? at hfind ⊢
        rw [hTR] at hfind
        rw [hOR, List.find?_append, hfind]
        rfl
      rw [hFindOrig]; exact h

private theorem witnessTypeRew_no_myTrie :
    witnessTypeRewSource.program.enum? (qualified "MyTrie") = none := by
  have hSym : Instance.ofSymbol (qualified "MyTrie") = .ok ⟨qualified "MyTrie", []⟩ := by
    have hs : (Instance.mk (qualified "MyTrie") []).symbol = qualified "MyTrie" := by simp [Instance.symbol]
    rw [← hs]; exact Instance.ofSymbol_symbol ⟨qualified "MyTrie", []⟩ (fun _ => by decide)
  have hTR : witnessTypeRewSource.program.nominals =
      witnessLibEnums ++ [qualifyWitnessEnum (witnessEnums[0])] := by with_unfolding_all rfl
  unfold Aiur.Generic.Program.enum?
  rw [hSym]
  simp only [bind, Except.bind, Except.toOption, Aiur.Generic.resolveEnum,
    Aiur.Generic.Program.findEnum?, hTR]
  with_unfolding_all rfl

private theorem witnessTypeRew_enum_ctors_nil {nm : String} {d : Aiur.EnumDecl}
    (h : witnessTypeRewSource.program.enum? nm = some d)
    {c : Aiur.ConstructorDecl} (hc : c ∈ d.constructors) : c.fields = [] := by
  unfold Aiur.Generic.Program.enum? at h
  cases hsym : Instance.ofSymbol nm with
  | error e => rw [hsym] at h; simp [bind, Except.bind, Except.toOption] at h
  | ok inst =>
    rw [hsym] at h
    simp only [bind, Except.bind, Except.toOption] at h
    unfold Aiur.Generic.resolveEnum at h
    cases hfind : witnessTypeRewSource.program.findEnum? inst.name with
    | none => rw [hfind] at h; simp at h
    | some ed =>
      rw [hfind] at h
      have hedMem : ed ∈ witnessTypeRewSource.program.nominals := List.mem_of_find?_eq_some hfind
      have hTR : witnessTypeRewSource.program.nominals =
          witnessLibEnums ++ [qualifyWitnessEnum (witnessEnums[0])] := by with_unfolding_all rfl
      rw [hTR] at hedMem
      simp only [witnessLibEnums, witnessEnums, qualifyWitnessEnum, List.getElem_cons_zero,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hedMem
      cases harg : Aiur.Generic.arguments ed.typeParams inst.types with
      | error e =>
        simp only [bind, Except.bind, harg] at h; cases h
      | ok types =>
        simp only [bind, Except.bind, harg, pure, Except.pure, Option.some.injEq] at h
        subst h
        rcases hedMem with (rfl | rfl) | rfl
        · simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; rfl
        · simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; rfl
        · simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> rfl

private theorem witness_hint_named_ne_target {nm : String} {args : List Lower.Ty}
    (hSafe : isOpaqueEnumName [witnessTrieSpec] nm = false) :
    (Aiur.Generic.Instance.mk (qualifyName nm) (args.map qualifyTy)).symbol ≠
      witnessTrieSpec.targetCoreEnum := by
  intro heq
  have hNoDol : nm.toList.head? ≠ some '$' := by
    intro hd
    simp [isOpaqueEnumName, hd] at hSafe
  have hQNoDol : (qualifyName nm).toList.head? ≠ some '$' := by
    unfold qualifyName
    cases hasDoubleColon nm.toList with
    | true => simpa using hNoDol
    | false => simp [qualified, moduleName, String.toList_append]
  have h1 : Instance.ofSymbol (Aiur.Generic.Instance.mk (qualifyName nm) (args.map qualifyTy)).symbol =
      .ok ⟨qualifyName nm, args.map qualifyTy⟩ :=
    Instance.ofSymbol_symbol ⟨qualifyName nm, args.map qualifyTy⟩ (fun _ => hQNoDol)
  have h2 : Instance.ofSymbol witnessTrieSpec.targetCoreEnum =
      .ok ⟨"ContainerPrim::RadixNode", [.field]⟩ := by
    have hs : (Aiur.Generic.Instance.mk "ContainerPrim::RadixNode" [.field]).symbol =
        witnessTrieSpec.targetCoreEnum := by with_unfolding_all rfl
    rw [← hs]
    exact Instance.ofSymbol_symbol ⟨"ContainerPrim::RadixNode", [.field]⟩ (fun _ => by decide)
  rw [heq, h2] at h1
  simp only [Except.ok.injEq, Aiur.Generic.Instance.mk.injEq] at h1
  have hNmEq : nm = "ContainerPrim::RadixNode" := by
    unfold qualifyName at h1
    cases hdc : hasDoubleColon nm.toList with
    | true => simpa [hdc] using h1.1.symm
    | false =>
      simp only [hdc, Bool.false_eq_true, ↓reduceIte, qualified, moduleName] at h1
      have hhd := congrArg (fun s : String => s.toList.head?) h1.1
      simp [String.toList_append] at hhd
  simp [isOpaqueEnumName, hNmEq] at hSafe

private theorem tyOpaqueSafeForHintList_getElem :
    ∀ (ts : List Lower.Ty) (i : Nat) (hi : i < ts.length),
      ContainerPrimLink.tyOpaqueSafeForHintList [witnessTrieSpec] ts = true →
      tyOpaqueSafeForHint [witnessTrieSpec] ts[i] = true
  | [], _, hi, _ => nomatch hi
  | _ :: _, 0, _, h => by
    simp only [ContainerPrimLink.tyOpaqueSafeForHintList, Bool.and_eq_true] at h
    exact h.1
  | _ :: tr, j + 1, hi, h => by
    simp only [ContainerPrimLink.tyOpaqueSafeForHintList, Bool.and_eq_true] at h
    exact tyOpaqueSafeForHintList_getElem tr j (Nat.lt_of_succ_lt_succ hi) h.2

private theorem witness_tyOpaqueSafe_constant_rel
    (h1 h2 : Heap WitnessGLF) :
    ∀ (w : Constant WitnessGLF) (t : Lower.Ty),
      tyOpaqueSafeForHint [witnessTrieSpec] t = true →
      w.type = (qualifyTy t).toCore →
      wellFormed witnessTypeRewSource.program.enum? w = true →
      OpaqueValRelSafe [witnessTrieSpec] (fun _ _ _ _ _ _ => True) h1 h2 w.toValue w.toValue
  | .field x, _, _, _, _ => by simp only [Constant.toValue, Value.mapAddress]; exact .field x
  | .ptr _ a, _, _, _, _ => Empty.elim a
  | .tuple xs, t, hsafe, hty, hwf => by
    simp only [Constant.toValue, Value.mapAddress]
    cases t with
    | field | named _ _ | ptr _ | param _ =>
      simp [Value.type, qualifyTy, Aiur.Generic.Ty.toCore] at hty
    | tuple ts =>
      simp only [tyOpaqueSafeForHint] at hsafe
      simp only [Value.type, qualifyTy, Aiur.Generic.Ty.toCore, Aiur.Ty.tuple.injEq,
        List.map_map, Function.comp_def] at hty
      have hlen : xs.length = ts.length := by
        have := congrArg List.length hty; simpa using this
      simp only [wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      have hits : i < ts.length := hlen ▸ hi
      have hts_i : tyOpaqueSafeForHint [witnessTrieSpec] ts[i] = true :=
        tyOpaqueSafeForHintList_getElem ts i hits hsafe
      have hty_i : xs[i].type = (qualifyTy ts[i]).toCore := by
        have hm := congrArg (·[i]?) hty
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hits,
          Option.map_some, Option.some.injEq] at hm
        exact hm
      have hwf_i : wellFormed witnessTypeRewSource.program.enum? xs[i] = true :=
        hwf _ ⟨xs[i], List.getElem_mem hi, rfl⟩
      exact witness_tyOpaqueSafe_constant_rel h1 h2 xs[i] ts[i] hts_i hty_i hwf_i
    | array t0 n =>
      simp only [tyOpaqueSafeForHint] at hsafe
      simp only [Value.type, qualifyTy, Aiur.Generic.Ty.toCore, Aiur.Ty.tuple.injEq] at hty
      simp only [wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      have hty_i : xs[i].type = (qualifyTy t0).toCore := by
        have hmem : xs[i].type ∈ xs.map Value.type := List.mem_map_of_mem (List.getElem_mem hi)
        rw [hty] at hmem
        exact (List.mem_replicate.mp hmem).2
      have hwf_i : wellFormed witnessTypeRewSource.program.enum? xs[i] = true :=
        hwf _ ⟨xs[i], List.getElem_mem hi, rfl⟩
      exact witness_tyOpaqueSafe_constant_rel h1 h2 xs[i] t0 hsafe hty_i hwf_i
  | .construct n c xs, t, hsafe, hty, hwf => by
    cases t with
    | field | tuple _ | array _ _ | ptr _ =>
      simp [Value.type, qualifyTy, Aiur.Generic.Ty.toCore] at hty
    | param _ =>
      simp [tyOpaqueSafeForHint] at hsafe
    | named nm args =>
      simp only [tyOpaqueSafeForHint, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
      simp only [Value.type, qualifyTy, Aiur.Generic.Ty.toCore, Aiur.Ty.enum.injEq] at hty
      simp only [wellFormed] at hwf
      cases hen : witnessTypeRewSource.program.enum? n with
      | none => rw [hen] at hwf; simp [bind, Option.bind] at hwf
      | some d =>
        rw [hen] at hwf; simp only [bind, Option.bind] at hwf
        cases hc : d.constructors.find? (·.name == c) with
        | none => rw [hc] at hwf; cases hwf
        | some ctor =>
          rw [hc] at hwf
          have hFnil := witnessTypeRew_enum_ctors_nil hen (List.mem_of_find?_eq_some hc)
          simp only [hFnil, Bool.and_eq_true, decide_eq_true_eq, List.map_eq_nil_iff] at hwf
          have hxsNil : xs = [] := hwf.1
          subst hxsNil
          simp only [Constant.toValue, Value.mapAddress, List.map_nil]
          refine .construct (fun s hs heq => ?_) (fun s hs heq => ?_) rfl (fun _ hi => nomatch hi)
          · simp only [List.mem_singleton] at hs; subst hs
            have hEN : witnessTrieSpec.enumName = "MyTrie" := rfl
            rw [heq, hEN, witnessTypeRew_no_myTrie] at hen; cases hen
          · simp only [List.mem_singleton] at hs; subst hs
            exact witness_hint_named_ne_target hsafe.1 (hty.symm.trans heq)
termination_by w => sizeOf w
decreasing_by
  all_goals
    have hi' : i < xs.length := by simpa using hi
    have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi')
    simp only [Value.tuple.sizeOf_spec]
    omega

private theorem witness_opaqueValRel_wellFormed {hOpt hOrig : Heap WitnessGLF}
    {vOpt vOrig : SourceValue WitnessGLF}
    (hRel : OpaqueValRelSafe [witnessTrieSpec] (fun _ _ _ _ _ _ => True) hOpt hOrig vOpt vOrig)
    (hwf : wellFormed witnessTypeRewSource.program.enum? vOpt = true) :
    wellFormed witnessOrigSource.program.enum? vOrig = true := by
  induction hRel with
  | field _ => simp [wellFormed]
  | ptr _ _ _ _ _ _ => simp [wellFormed]
  | opaquePtr _ _ _ _ _ _ _ => simp [wellFormed]
  | tuple hlen _ ih =>
    simp only [wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf ⊢
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi1 : i < _ := hlen ▸ hi
    exact ih i hi1 (hwf _ ⟨_, List.getElem_mem hi1, rfl⟩)
  | construct _ _ hlen _ _ =>
    simp only [wellFormed] at hwf ⊢
    cases he : witnessTypeRewSource.program.enum? _ with
    | none => rw [he] at hwf; simp [bind, Option.bind] at hwf
    | some d =>
      rw [he] at hwf; rw [witnessTypeRew_enum_sub _ d he]
      simp only [bind, Option.bind] at hwf ⊢
      cases hc : d.constructors.find? _ with
      | none => rw [hc] at hwf; cases hwf
      | some ctor =>
        rw [hc] at hwf
        have hFnil := witnessTypeRew_enum_ctors_nil he (List.mem_of_find?_eq_some hc)
        simp only [hFnil, Bool.and_eq_true, decide_eq_true_eq, List.map_eq_nil_iff] at hwf ⊢
        have hNil2 : _ = ([] : List (SourceValue WitnessGLF)) :=
          List.eq_nil_of_length_eq_zero (hwf.1 ▸ hlen).symm
        simp [hNil2]

/-- Any non-pointer core type `ty ≠ witnessTrieSpec.targetCoreTy` whose tuple elements (if any)
are `.field` has unique preimage under `rewriteOpaqueCoreTy [witnessTrieSpec]`. -/
private theorem rewriteOpaqueCoreTy_ptrFree_inv :
    ∀ {t ty : Aiur.Ty}, (match ty with | .ptr _ => False | _ => True) →
      ty ≠ witnessTrieSpec.targetCoreTy →
      (∀ ts, ty = .tuple ts → ∀ x ∈ ts, x = .field) →
      rewriteOpaqueCoreTy [witnessTrieSpec] t = ty → t = ty
  | .field, _, _, _, _, h => by simpa [rewriteOpaqueCoreTy] using h
  | .enum en, ty, _, hneTgt, _, h => by
    simp only [rewriteOpaqueCoreTy, List.find?_cons, List.find?_nil] at h
    by_cases he : (qualified witnessTrieSpec.enumName == en) = true
    · simp only [he] at h; exact False.elim (hneTgt h.symm)
    · have hf : (qualified witnessTrieSpec.enumName == en) = false := Bool.eq_false_iff.mpr he
      simp only [hf] at h; exact h
  | .ptr inner, ty, hnoPtr, _, _, h => by
    simp only [rewriteOpaqueCoreTy] at h
    rw [← h] at hnoPtr; exact False.elim hnoPtr
  | .tuple ts, .tuple us, _, _, hall, h => by
    simp only [rewriteOpaqueCoreTy, rewriteOpaqueCoreTyList_eq_map, Aiur.Ty.tuple.injEq] at h
    have hlen : ts.length = us.length := by have := congrArg List.length h; simpa using this
    congr 1
    refine List.ext_getElem hlen (fun i hi1 hi2 => ?_)
    have hui : us[i] = .field := hall us rfl us[i] (List.getElem_mem hi2)
    have hti : rewriteOpaqueCoreTy [witnessTrieSpec] ts[i] = .field := by
      have hm := congrArg (·[i]?) h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        Option.map_some, Option.some.injEq] at hm
      exact hm.trans hui
    rw [hui]
    cases hts : ts[i] with
    | field => rfl
    | «enum» en =>
      rw [hts] at hti
      simp only [rewriteOpaqueCoreTy, List.find?_cons, List.find?_nil] at hti
      by_cases he : (qualified witnessTrieSpec.enumName == en) = true
      · simp only [he, OpaqueContainerSpec.targetCoreTy] at hti; cases hti
      · have hf : (qualified witnessTrieSpec.enumName == en) = false := Bool.eq_false_iff.mpr he
        simp only [hf] at hti; cases hti
    | tuple _ => rw [hts] at hti; simp [rewriteOpaqueCoreTy] at hti
    | ptr _ => rw [hts] at hti; simp [rewriteOpaqueCoreTy] at hti
  | .tuple _, .field, _, _, _, h | .tuple _, .enum _, _, _, _, h | .tuple _, .ptr _, _, _, _, h => by
    simp [rewriteOpaqueCoreTy] at h

/-- **Constructive Positive Witness (`S5-12`)**: `OpaqueContainerWorldBridgeSafe` IS inhabited
on REAL `Generic.Source WitnessGLF` worlds (`witnessTypeRewSource.world → witnessOrigSource.world`)
with NO `ptrEq_backward`, NO `rel_pf_eq`, NO `rel_copy`, and non-empty `enums`! -/
theorem witness_opaqueContainerBridgeSafe :
    OpaqueContainerWorldBridgeSafe witnessOrigProg [witnessTrieSpec] ["trie_get"]
      witnessTypeRewSource.world witnessOrigSource.world (fun _ _ _ _ _ _ => True) where
  specs_nodup := by decide
  specs_no_colon := by intro s hs; simp at hs; subst hs; rfl
  specs_target_nodup := by decide
  rel_mono := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  rel_empty := by
    intro s hs hOpt hOpt' hOrig pOpt ev
    simp only [List.mem_singleton] at hs; subst hs
    have hSymE : Instance.ofSymbol witnessTrieSpec.emptyCallSym =
        .ok ⟨"ContainerPrim::addr_empty", [.field]⟩ := by
      have hs : (Instance.mk "ContainerPrim::addr_empty" [.field]).symbol =
          witnessTrieSpec.emptyCallSym := by with_unfolding_all rfl
      rw [← hs]
      exact Instance.ofSymbol_symbol ⟨"ContainerPrim::addr_empty", [.field]⟩ (fun _ => by decide)
    have hsfE : witnessTypeRewSource.program.sourceFunction? witnessTrieSpec.emptyCallSym =
        some ⟨[("V", .field)], [],
          .store (.construct "ContainerPrim::RadixNode" (some [.param "V"]) "Empty" [])⟩ := by
      simp [Aiur.Generic.Program.sourceFunction?, hSymE, Except.toOption, bind, Option.bind,
        Except.bind, pure, Except.pure, witnessTypeRewSource, mkWitnessSource, mkWitnessSourceProg,
        witnessLibFns, Aiur.Generic.Program.findFunction?, Aiur.Generic.arguments]
    cases ev with
    | intro hprep evB =>
      simp only [Aiur.Generic.Source.world, sourceWorld, hsfE, SourceFunction.prepare,
        List.map_nil, List.all_nil, and_self, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      cases evB with
      | store evC =>
        cases evC with
        | construct ea =>
          cases ea
          have hInst : instanceName [("V", .field)] "ContainerPrim::RadixNode" (some [.param "V"]) =
              witnessTrieSpec.targetCoreEnum := by with_unfolding_all rfl
          refine ⟨hOpt.length, .construct witnessTrieSpec.targetCoreEnum "Empty" [], ?_, ?_,
            by simp [OpaqueContainerSpec.targetCoreTy], trivial⟩
          · simp [hInst, OpaqueContainerSpec.targetCoreTy]
          · simp [hInst]
    | returned hprep evE =>
      simp only [Aiur.Generic.Source.world, sourceWorld, hsfE, SourceFunction.prepare,
        List.map_nil, List.all_nil, and_self, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      cases evE with | fromStore e1 => cases e1 with | fromConstruct ea => cases ea
  hint_typed := by
    intro t w hsafe hty
    simp only [Aiur.Generic.Source.world, sourceWorld, hasType, Bool.and_eq_true,
      decide_eq_true_eq] at hty ⊢
    refine ⟨⟨hty.1, wellFormed_mono witnessTypeRew_enum_sub w hty.2⟩, fun h1 h2 => ?_⟩
    exact witness_tyOpaqueSafe_constant_rel h1 h2 w t hsafe hty.1 hty.2
  nonbound_safe := by
    intro f hf hnb
    have hTRMem : rewriteOpaqueFn [witnessTrieSpec] f ∈ witnessTypeRewProg.functions := by
      simp only [witnessTypeRewProg, rewriteContainerTypesProgram, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map_of_mem hf
    have hTRHasF := witness_worldHasFns_of_mk witnessTypeRewProg witness_typeRew_ndNames witness_typeRew_tp
      (rewriteOpaqueFn [witnessTrieSpec] f) hTRMem
    have hOrigPrep : ∀ argsOpt argsOrig hOpt hOrig resOpt,
        witnessTypeRewSource.world.prepare (qualified f.name) argsOpt = .ok resOpt →
        List.Forall₂ (OpaqueValRelSafe [witnessTrieSpec] (fun _ _ _ _ _ _ => True) hOpt hOrig) argsOpt argsOrig →
        witnessOrigSource.world.prepare (qualified f.name) argsOrig =
          .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF WitnessGLF f.body) := by
      intro argsOpt argsOrig hOpt hOrig resOpt hprep hArgs
      have hFindTR := witness_findFunction_of_mk witnessTypeRewProg witness_typeRew_ndNames hTRMem
      have hFindOR := witness_findFunction_of_mk witnessOrigProg witness_orig_ndNames hf
      have hNoDol : (qualified f.name).toList.head? ≠ some '$' := by
        simp [qualified, moduleName, String.toList_append]
      have hsfTR := sourceFunction?_of_find_plain hNoDol hFindTR (witness_typeRew_tp _ hTRMem)
      have hsfOR := sourceFunction?_of_find_plain hNoDol hFindOR (witness_orig_tp _ hf)
      simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld,
        hsfTR] at hprep
      obtain ⟨hc1, hc2, _⟩ := prepare_ok_inv hprep
      have hParEq : ∀ p ∈ f.params,
          (qualifyTy (rewriteOpaqueTy [witnessTrieSpec] p.2)).toCore = (qualifyTy p.2).toCore ∧
          (match (qualifyTy p.2).toCore with | .ptr _ => False | _ => True) ∧
          (qualifyTy p.2).toCore ≠ witnessTrieSpec.targetCoreTy ∧
          (∀ ts, (qualifyTy p.2).toCore = .tuple ts → ∀ x ∈ ts, x = .field) := by
        intro p hp
        simp only [witnessOrigProg, witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · simp only [witnessKpAddFn, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            exact ⟨by with_unfolding_all rfl, by simp [qualifyTy, Aiur.Generic.Ty.toCore],
              by simp [qualifyTy, Aiur.Generic.Ty.toCore, OpaqueContainerSpec.targetCoreTy],
              fun _ h => by simp [qualifyTy, Aiur.Generic.Ty.toCore] at h⟩
        · exact False.elim (hnb (by decide))
        · simp only [witnessB3HwFn, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          have hneT : (qualifyTy WitnessIO.byteStreamTy).toCore ≠ witnessTrieSpec.targetCoreTy := by
            intro heq
            have hqBS : qualifyName "Bytes::Stream" = "Bytes::Stream" := rfl
            have hhd := congrArg (fun t => match t with | .enum s => s.toList.head? | _ => none) heq
            simp [qualifyTy, WitnessIO.byteStreamTy, hqBS, Aiur.Generic.Ty.toCore,
              Aiur.Generic.Instance.symbol, OpaqueContainerSpec.targetCoreTy,
              OpaqueContainerSpec.targetCoreEnum, ContainerPrimSpec.radixNodeEnum,
              witnessTrieSpec] at hhd
          exact ⟨by with_unfolding_all rfl,
            by simp [qualifyTy, WitnessIO.byteStreamTy, Aiur.Generic.Ty.toCore],
            hneT, fun _ h => by simp [qualifyTy, WitnessIO.byteStreamTy, Aiur.Generic.Ty.toCore] at h⟩
        · simp only [witnessIoTagFn, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨by with_unfolding_all rfl, by simp [qualifyTy, Aiur.Generic.Ty.toCore],
              by simp [qualifyTy, Aiur.Generic.Ty.toCore, OpaqueContainerSpec.targetCoreTy],
              fun _ h => by simp [qualifyTy, Aiur.Generic.Ty.toCore] at h⟩
          · refine ⟨by with_unfolding_all rfl, by simp [qualifyTy, Aiur.Generic.Ty.toCore],
              by simp [qualifyTy, Aiur.Generic.Ty.toCore, OpaqueContainerSpec.targetCoreTy],
              fun ts hts x hx => ?_⟩
            simp only [qualifyTy, Aiur.Generic.Ty.toCore, Aiur.Ty.tuple.injEq] at hts
            rw [← hts] at hx; exact (List.mem_replicate.mp hx).2
        · simp only [witnessMainFn, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            exact ⟨by with_unfolding_all rfl, by simp [qualifyTy, Aiur.Generic.Ty.toCore],
              by simp [qualifyTy, Aiur.Generic.Ty.toCore, OpaqueContainerSpec.targetCoreTy],
              fun _ h => by simp [qualifyTy, Aiur.Generic.Ty.toCore] at h⟩
      have hTysTR : ((qualifyWitnessFn (rewriteOpaqueFn [witnessTrieSpec] f)).params.map
            fun (n, t) => (n, (t.subst []).toCore)).map Prod.snd =
          ((qualifyWitnessFn f).params.map fun (n, t) => (n, (t.subst []).toCore)).map Prod.snd := by
        simp only [qualifyWitnessFn, rewriteOpaqueFn, List.map_map, Function.comp_def,
          Aiur.Generic.Ty.subst_nil]
        exact List.map_congr_left (fun p hp => (hParEq p hp).1)
      have hTysOrig : ((qualifyWitnessFn f).params.map
            fun (n, t) => (n, (t.subst []).toCore)).map Prod.snd = argsOrig.map Value.type := by
        rw [hTysTR] at hc1
        have hlen1 : argsOpt.length = argsOrig.length := hArgs.length_eq
        have hlen2 : f.params.length = argsOpt.length := by
          have := congrArg List.length hc1; simpa [qualifyWitnessFn] using this
        refine List.ext_getElem (by simp [qualifyWitnessFn, hlen2, hlen1]) (fun i hi1 hi2 => ?_)
        simp only [List.length_map, qualifyWitnessFn] at hi1 hi2
        have hiOpt : i < argsOpt.length := hlen2 ▸ hi1
        have hRel_i := (list_forall2_iff_getElem.mp hArgs).2 i hiOpt
        have hTyOpt_i : argsOpt[i].type = (qualifyTy f.params[i].2).toCore := by
          have := congrArg (·[i]?) hc1
          simp only [List.getElem?_map, qualifyWitnessFn, List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem hiOpt, Option.map_some, Option.some.injEq,
            Aiur.Generic.Ty.subst_nil] at this
          exact this.symm
        have hRew_i : rewriteOpaqueCoreTy [witnessTrieSpec] argsOrig[i].type = (qualifyTy f.params[i].2).toCore :=
          (hRel_i.type_eq (by decide)).symm.trans hTyOpt_i
        have hp_i := hParEq f.params[i] (List.getElem_mem hi1)
        have hEq := rewriteOpaqueCoreTy_ptrFree_inv hp_i.2.1 hp_i.2.2.1 hp_i.2.2.2 hRew_i
        simp [qualifyWitnessFn, Aiur.Generic.Ty.subst_nil, hEq]
      have hWfOrig : (argsOrig.map (wellFormed witnessOrigSource.program.enum?)).all id = true := by
        simp only [List.all_eq_true, id_eq, List.mem_map] at hc2 ⊢
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hiOpt : i < argsOpt.length := hArgs.length_eq ▸ hi
        exact witness_opaqueValRel_wellFormed
          ((list_forall2_iff_getElem.mp hArgs).2 i hiOpt)
          (hc2 _ ⟨argsOpt[i], List.getElem_mem hiOpt, rfl⟩)
      have hNames : ((qualifyWitnessFn f).params.map
            fun (n, t) => (n, (t.subst []).toCore)).map Prod.fst = f.params.map Prod.fst := by
        simp [qualifyWitnessFn, List.map_map, Function.comp_def]
      simp only [witnessOrigSource, mkWitnessSource] at hWfOrig
      simp only [witnessOrigSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld,
        hsfOR, SourceFunction.prepare, hTysOrig, hWfOrig, and_self, ↓reduceIte, hNames]
      rfl
    have hCanSym_b3 : CompressionIntrinsicsProof.exprCallsOk [] isCanonicalSym
        (qualifyExprF WitnessGLF witnessB3HwFn.body) = true := by
      have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
      have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
      have hIP : instanceName [] "Blake3::pack_digest" (some []) = "Blake3::pack_digest" := by
        simp [instanceName, Instance.symbol]
      have hIH : instanceName [] "Blake3::hash" (some []) = "Blake3::hash" := by
        simp [instanceName, Instance.symbol]
      simp only [witnessB3HwFn, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, Option.map_some, hqP, hqH, CompressionIntrinsicsProof.exprCallsOk,
        CompressionIntrinsicsProof.exprListCallsOk, hIP, hIH, Bool.and_true, Bool.and_eq_true]
      exact ⟨isCanonicalSym_of_head_ne_dollar (by decide) (by decide),
             isCanonicalSym_of_head_ne_dollar (by decide) (by decide)⟩
    have hCanSym_main : CompressionIntrinsicsProof.exprCallsOk [] isCanonicalSym
        (qualifyExprF WitnessGLF witnessMainFn.body) = true := by
      have hqK : qualifyName "kp_add" = qualified "kp_add" := rfl
      have hqT : qualifyName "trie_get" = qualified "trie_get" := rfl
      have hIK : instanceName [] (qualified "kp_add") (some []) = qualified "kp_add" := by
        simp [instanceName, Instance.symbol]
      have hIT : instanceName [] (qualified "trie_get") (some []) = qualified "trie_get" := by
        simp [instanceName, Instance.symbol]
      simp only [witnessMainFn, letE, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, Option.map_some, hqK, hqT, CompressionIntrinsicsProof.exprCallsOk,
        CompressionIntrinsicsProof.exprListCallsOk, hIK, hIT, Bool.true_and, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨isCanonicalSym_of_head_ne_dollar (by decide) (by decide),
             isCanonicalSym_of_head_ne_dollar (by decide) (by decide)⟩
    simp only [witnessOrigProg, witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, by decide,
        by simp [witnessKpAddFn, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          CompressionIntrinsicsProof.exprCallsOk],
        hTRHasF, hOrigPrep⟩
    · exact False.elim (hnb (by decide))
    · exact ⟨rfl, rfl, by decide, hCanSym_b3, hTRHasF, hOrigPrep⟩
    · exact ⟨rfl, rfl, by decide,
        by simp [witnessIoTagFn, litE, qualifyExprF, qualifyExpr, qualifyTy, Aiur.Generic.Expr.map,
          CompressionIntrinsicsProof.exprCallsOk],
        hTRHasF, hOrigPrep⟩
    · exact ⟨rfl, rfl, by decide, hCanSym_main, hTRHasF, hOrigPrep⟩
  bound_backward := by
    intro f hf hb argsOpt argsOrig hOpt hOrig rOpt hOpt' hArgs ev
    simp only [witnessOrigProg, witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simp [witnessKpAddFn] at hb
    · -- trie_get(t : &MyTrie, x : Field) -> Field := x
      have hFindTR := witness_findFunction_of_mk witnessTypeRewProg witness_typeRew_ndNames
        (f := rewriteOpaqueFn [witnessTrieSpec] witnessTrieGetFn)
        (by simp [witnessTypeRewProg, rewriteContainerTypesProgram, witnessOrigProg, witnessProgFns])
      have hFindOR := witness_findFunction_of_mk witnessOrigProg witness_orig_ndNames
        (f := witnessTrieGetFn) (by simp [witnessOrigProg, witnessProgFns])
      have hsfTR := sourceFunction?_of_find_plain (nm := qualified "trie_get") (by decide) hFindTR rfl
      have hsfOR := sourceFunction?_of_find_plain (nm := qualified "trie_get") (by decide) hFindOR rfl
      have hTyTR : ((qualifyTy (rewriteOpaqueTy [witnessTrieSpec] (.ptr (.named "MyTrie" [])))).subst []).toCore =
          .ptr witnessTrieSpec.targetCoreTy := by with_unfolding_all rfl
      have hTyF : ((qualifyTy (rewriteOpaqueTy [witnessTrieSpec] .field)).subst []).toCore =
          .field := by with_unfolding_all rfl
      have hBodyTR : (qualifyWitnessFn (rewriteOpaqueFn [witnessTrieSpec] witnessTrieGetFn)).body =
          .var "x" := by with_unfolding_all rfl
      have hNmTG : witnessTrieGetFn.name = "trie_get" := rfl
      cases ev with
      | intro hprep evB =>
        simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld] at hprep
        rw [hNmTG, hsfTR] at hprep
        obtain ⟨hc1, _, hres⟩ := prepare_ok_inv hprep
        simp only [hBodyTR, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        simp only [qualifyWitnessFn, rewriteOpaqueFn, witnessTrieGetFn, List.map,
          hTyTR, hTyF] at hc1 evB
        cases hArgs with
        | nil => simp at hc1
        | @cons _ b1 _ _ h1 h23 =>
          cases h23 with
          | nil => simp at hc1
          | cons h2 h3 =>
            cases h3 with
            | cons _ _ => simp at hc1
            | nil =>
              cases evB with
              | var hl =>
                simp at hl
                subst hl
                simp only [List.map, List.cons.injEq, and_true] at hc1
                cases h2 with
                | field x =>
                  have hT1 : b1.type = Aiur.Ty.ptr (.enum (qualified "MyTrie")) := by
                    cases h1 with
                    | opaquePtr s hs _ _ _ _ _ =>
                      simp only [List.mem_singleton] at hs; subst hs
                      simp [Value.type, witnessTrieSpec]
                    | @ptr _ tyOrig _ _ _ _ hty _ _ _ hOrigTy hval =>
                      have hEqT := hc1.1.symm
                      simp only [Value.type, Aiur.Ty.ptr.injEq] at hEqT
                      rw [hEqT] at hty
                      have ⟨hNeOrig, hNeTgt⟩ := hval.type_ne_target (s := witnessTrieSpec) List.mem_cons_self
                      rw [hOrigTy] at hNeOrig hNeTgt
                      cases tyOrig with
                      | «enum» nm =>
                        simp only [rewriteOpaqueCoreTy, List.find?_cons, List.find?_nil] at hty
                        by_cases hnm : (qualified witnessTrieSpec.enumName == nm) = true
                        · have heq : qualified witnessTrieSpec.enumName = nm := by
                            simpa [beq_iff_eq] using hnm
                          exact False.elim (hNeOrig (by simp [heq]))
                        · have hnmF : (qualified witnessTrieSpec.enumName == nm) = false :=
                            Bool.eq_false_iff.mpr hnm
                          simp only [hnmF] at hty
                          exact False.elim (hNeTgt hty.symm)
                      | field | tuple _ | ptr _ =>
                        simp [rewriteOpaqueCoreTy, OpaqueContainerSpec.targetCoreTy] at hty
                    | field _ | tuple _ _ | construct _ _ _ _ =>
                      have := hc1.1; simp [Value.type] at this
                  have hWf1 : wellFormed witnessOrigSource.program.enum? b1 = true := by
                    cases h1 <;> simp [Value.type, wellFormed] at hc1 ⊢
                  have hPrepOR : witnessOrigSource.world.prepare (qualified witnessTrieGetFn.name)
                      [b1, .field x] =
                      .ok ([], [("t", b1), ("x", .field x)], .var "x") := by
                    have hqMT : qualifyName "MyTrie" = qualified "MyTrie" := rfl
                    simp only [witnessOrigSource, mkWitnessSource] at hWf1
                    rw [hNmTG]
                    simp [witnessOrigSource, mkWitnessSource, Aiur.Generic.Source.world,
                      sourceWorld, hsfOR, SourceFunction.prepare, qualifyWitnessFn, witnessTrieGetFn,
                      qualifyTy, hqMT, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol,
                      hT1, Value.type, hWf1, wellFormed, vE, qualifyExprF, qualifyExpr,
                      Aiur.Generic.Expr.map]
                  exact ⟨.field x, hOrig,
                    .intro hPrepOR (SourceSemantics.EvalExpr.var (value := .field x) (by simp)),
                    Heap.Extends.refl _, Heap.Extends.refl _, .field x⟩
                | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
                  have := hc1.2; simp [Value.type] at this
      | returned hprep evE =>
        simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld] at hprep
        rw [hNmTG, hsfTR] at hprep
        obtain ⟨_, _, hres⟩ := prepare_ok_inv hprep
        simp only [hBodyTR, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres; cases evE
    · simp [witnessB3HwFn] at hb
    · simp [witnessIoTagFn] at hb
    · simp [witnessMainFn] at hb
  ext_backward := by
    intro sym hNot hCanSym argsOpt argsOrig hOpt hOrig rOpt hOpt' hArgs ev
    cases ev with
    | intro hprep evB =>
      have hsfTR : ∃ sf, witnessTypeRewSource.program.sourceFunction? sym = some sf := by
        simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld] at hprep
        cases h : (mkWitnessSourceProg witnessTypeRewProg).sourceFunction? sym with
        | some sf => exact ⟨sf, h⟩
        | none => simp [h, Aiur.lookupMap, witnessEmptyTables, Aiur.Program.findMap?] at hprep
      obtain ⟨sf, hsf⟩ := hsfTR
      obtain ⟨inst, g, hI, hgF, htpLen, rfl⟩ := sourceFunction?_inv hsf
      have hEqNm : g.name = inst.name := by
        unfold Aiur.Generic.Program.findFunction? at hgF
        have := List.find?_some hgF; simpa [beq_iff_eq] using this
      have hLibCase : g ∈ witnessLibFns := by
        have hgMem : g ∈ witnessTypeRewSource.program.functions := List.mem_of_find?_eq_some hgF
        simp only [witnessTypeRewSource, mkWitnessSource, mkWitnessSourceProg, witnessTypeRewProg,
          rewriteContainerTypesProgram, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          witnessOrigProg, witnessProgFns, List.mem_append, List.mem_map] at hgMem
        rcases hgMem with hLib | ⟨f, ⟨f0, hf0, rfl⟩, rfl⟩
        · exact hLib
        · exfalso
          have htp0 : (qualifyWitnessFn (rewriteOpaqueFn [witnessTrieSpec] f0)).typeParams = [] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf0
            rcases hf0 with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hlen0 : inst.types = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [htp0] using htpLen.symm)
          have hSymEq : qualified f0.name = sym := by
            have hnmEq := isCanonicalSym_eq_name hCanSym hI hlen0
            have hnmF : (qualifyWitnessFn (rewriteOpaqueFn [witnessTrieSpec] f0)).name = qualified f0.name := rfl
            rw [← hnmF, hEqNm, hnmEq]
          exact hNot f0 (by simpa [witnessOrigProg, witnessProgFns] using hf0) hSymEq
      simp only [witnessLibFns, List.mem_cons, List.not_mem_nil, or_false] at hLibCase
      rcases hLibCase with rfl | rfl | rfl
      · -- ContainerPrim::addr_empty<V> is excluded by `isCanonicalSym`
        have hNotCP := isCanonicalSym_not_containerPrim hCanSym hI
        rw [← hEqNm] at hNotCP
        simp at hNotCP
      · -- Blake3::hash
        have hlen0 : inst.types = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using htpLen.symm)
        have hsfOR : witnessOrigSource.program.sourceFunction? sym =
            some ⟨[], [("s", .enum "Bytes::Stream")], .array (List.replicate 8 (.literal 0))⟩ := by
          have hsymEq := isCanonicalSym_eq_name hCanSym hI hlen0
          have hsymStr : sym = "Blake3::hash" := hsymEq.symm.trans hEqNm.symm
          subst hsymStr
          have hFindO : witnessOrigSource.program.findFunction? "Blake3::hash" = some (witnessLibFns[1]) := by
            simp [Aiur.Generic.Program.findFunction?, witnessOrigSource, mkWitnessSource,
              mkWitnessSourceProg, witnessLibFns]
          have hsfO := sourceFunction?_of_find_plain (nm := "Blake3::hash") (by decide) hFindO rfl
          simpa [witnessLibFns, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore,
            Aiur.Generic.Instance.symbol] using hsfO
        simp only [Aiur.Generic.Source.world, sourceWorld, hsf] at hprep
        obtain ⟨hc1, hc2, hres⟩ := prepare_ok_inv hprep
        simp only [List.zip_nil_left, List.map, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore,
          Aiur.Generic.Instance.symbol, Prod.mk.injEq] at hc1 hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        cases hArgs with
        | nil => simp at hc1
        | @cons a1 b1 _ _ h1 htl =>
          cases htl with
          | cons _ _ => simp at hc1
          | nil =>
            have ht1 : a1.type = Aiur.Ty.enum "Bytes::Stream" := by
              simp at hc1; exact hc1.symm
            have hneT : (Aiur.Ty.enum "Bytes::Stream") ≠ witnessTrieSpec.targetCoreTy := by
              intro heq
              have hhd := congrArg (fun t => match t with | .enum s => s.toList.head? | _ => none) heq
              simp [OpaqueContainerSpec.targetCoreTy, OpaqueContainerSpec.targetCoreEnum,
                ContainerPrimSpec.radixNodeEnum, witnessTrieSpec, Aiur.Generic.Instance.symbol] at hhd
            have htO : b1.type = Aiur.Ty.enum "Bytes::Stream" :=
              rewriteOpaqueCoreTy_ptrFree_inv trivial hneT (fun _ h => by cases h)
                ((h1.type_eq (by decide)).symm.trans ht1)
            have hwfO := witness_opaqueValRel_wellFormed h1 (by simpa using hc2)
            cases evB with
            | array ea =>
              rcases ea with _ | ⟨e0, ea⟩; cases e0
              rcases ea with _ | ⟨e1, ea⟩; cases e1
              rcases ea with _ | ⟨e2, ea⟩; cases e2
              rcases ea with _ | ⟨e3, ea⟩; cases e3
              rcases ea with _ | ⟨e4, ea⟩; cases e4
              rcases ea with _ | ⟨e5, ea⟩; cases e5
              rcases ea with _ | ⟨e6, ea⟩; cases e6
              rcases ea with _ | ⟨e7, ea⟩; cases e7
              cases ea
              have hprepO : witnessOrigSource.world.prepare sym [b1] =
                  .ok ([], [("s", b1)], .array (List.replicate 8 (.literal 0))) := by
                simp [Aiur.Generic.Source.world, sourceWorld, hsfOR, SourceFunction.prepare, htO, hwfO]
              refine ⟨.tuple (List.replicate 8 (.field 0)), hOrig, .intro hprepO ?_,
                Heap.Extends.refl _, Heap.Extends.refl _, ?_⟩
              · exact .array (.cons .literal (.cons .literal (.cons .literal (.cons .literal
                  (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))))))
              · change OpaqueValRelSafe _ _ _ _
                  (.tuple (List.replicate 8 (.field 0))) (.tuple (List.replicate 8 (.field 0)))
                exact .tuple rfl (fun i hi => by simp only [List.getElem_replicate]; exact .field 0)
      · -- Blake3::pack_digest
        have hlen0 : inst.types = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using htpLen.symm)
        have hsfOR : witnessOrigSource.program.sourceFunction? sym =
            some ⟨[], [("cv", .tuple (List.replicate 8 .field))], .var "cv"⟩ := by
          have hsymEq := isCanonicalSym_eq_name hCanSym hI hlen0
          have hsymStr : sym = "Blake3::pack_digest" := hsymEq.symm.trans hEqNm.symm
          subst hsymStr
          have hFindO : witnessOrigSource.program.findFunction? "Blake3::pack_digest" = some (witnessLibFns[2]) := by
            simp [Aiur.Generic.Program.findFunction?, witnessOrigSource, mkWitnessSource,
              mkWitnessSourceProg, witnessLibFns]
          have hsfO := sourceFunction?_of_find_plain (nm := "Blake3::pack_digest") (by decide) hFindO rfl
          simpa [witnessLibFns, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore] using hsfO
        simp only [Aiur.Generic.Source.world, sourceWorld, hsf] at hprep
        obtain ⟨hc1, hc2, hres⟩ := prepare_ok_inv hprep
        simp only [List.zip_nil_left, List.map, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore,
          Prod.mk.injEq] at hc1 hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        cases hArgs with
        | nil => simp at hc1
        | @cons a1 b1 _ _ h1 htl =>
          cases htl with
          | cons _ _ => simp at hc1
          | nil =>
            cases evB with
            | var hl =>
              simp only [List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
                beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hl
              subst hl
              have ht1 : a1.type = Aiur.Ty.tuple (List.replicate 8 .field) := by
                simp only [List.map, List.cons.injEq, and_true] at hc1; exact hc1.symm
              have htO : b1.type = Aiur.Ty.tuple (List.replicate 8 .field) :=
                rewriteOpaqueCoreTy_ptrFree_inv trivial
                  (by simp [OpaqueContainerSpec.targetCoreTy])
                  (fun ts hts x hx => by
                    injection hts with h; rw [← h] at hx; exact (List.mem_replicate.mp hx).2)
                  ((h1.type_eq (by decide)).symm.trans ht1)
              have hwfO := witness_opaqueValRel_wellFormed h1 (by simpa using hc2)
              have hprepO : witnessOrigSource.world.prepare sym [b1] =
                  .ok ([], [("cv", b1)], .var "cv") := by
                simp [Aiur.Generic.Source.world, sourceWorld, hsfOR, SourceFunction.prepare, htO, hwfO]
              exact ⟨b1, hOrig,
                .intro hprepO (SourceSemantics.EvalExpr.var (value := b1) (by simp)),
                Heap.Extends.refl _, Heap.Extends.refl _, h1⟩
    | returned hprep evE =>
      have hsfTR : ∃ sf, witnessTypeRewSource.program.sourceFunction? sym = some sf := by
        simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld] at hprep
        cases h : (mkWitnessSourceProg witnessTypeRewProg).sourceFunction? sym with
        | some sf => exact ⟨sf, h⟩
        | none => simp [h, Aiur.lookupMap, witnessEmptyTables, Aiur.Program.findMap?] at hprep
      obtain ⟨sf, hsf⟩ := hsfTR
      obtain ⟨inst, g, _, hgF, _, rfl⟩ := sourceFunction?_inv hsf
      have hPlainG : isPlainExpr g.body = true := by
        have hgMem := List.mem_of_find?_eq_some hgF
        simp only [witnessTypeRewSource, mkWitnessSource, mkWitnessSourceProg, witnessTypeRewProg,
          rewriteContainerTypesProgram, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          witnessOrigProg, witnessProgFns, witnessLibFns, List.map, qualifyWitnessFn,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgMem
        rcases hgMem with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
        · rfl
        · rfl
        · rfl
        · rw [isPlainExpr_qualifyExprF]; exact rewriteOpaqueExpr_plain _ _ rfl
        · rw [isPlainExpr_qualifyExprF]; exact rewriteOpaqueExpr_plain _ _ rfl
        · rw [isPlainExpr_qualifyExprF]; exact rewriteOpaqueExpr_plain _ _ rfl
        · rw [isPlainExpr_qualifyExprF]; exact rewriteOpaqueExpr_plain _ _ rfl
        · rw [isPlainExpr_qualifyExprF]; exact rewriteOpaqueExpr_plain _ _ rfl
      simp only [Aiur.Generic.Source.world, sourceWorld, hsf] at hprep
      obtain ⟨_, _, hres⟩ := prepare_ok_inv hprep
      simp only [Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl, rfl⟩ := hres
      exact False.elim (no_evalExit_of_plain hPlainG evE)

/-- Concrete execution of `Prog::main_opaque(3, 4) = 7` in `witnessTypeRewSource.world`
(allocating a `ContainerPrim::RadixNode<Field>::Empty` node on the heap!). -/
theorem witness_eval_typeRew_main :
    EvalFn witnessTypeRewSource.world (qualified "main_opaque")
      [.field (3 : WitnessGLF), .field (4 : WitnessGLF)] [] (.field (7 : WitnessGLF))
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []] := by
  have hFindM := witness_findFunction_of_mk witnessTypeRewProg witness_typeRew_ndNames
    (f := rewriteOpaqueFn [witnessTrieSpec] witnessMainFn)
    (by simp [witnessTypeRewProg, rewriteContainerTypesProgram, witnessOrigProg, witnessProgFns])
  have hsfM := sourceFunction?_of_find_plain (nm := qualified "main_opaque") (by decide) hFindM rfl
  have hPrepM : witnessTypeRewSource.world.prepare (qualified "main_opaque")
      [.field (3 : WitnessGLF), .field (4 : WitnessGLF)] =
      .ok ([], [("a", .field 3), ("b", .field 4)],
        qualifyExprF WitnessGLF (rewriteOpaqueFn [witnessTrieSpec] witnessMainFn).body) := by
    simp [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld, hsfM,
      SourceFunction.prepare, qualifyWitnessFn, rewriteOpaqueFn, witnessMainFn, rewriteOpaqueTy,
      qualifyTy, Aiur.Generic.Ty.toCore, Value.type, wellFormed]
  refine .intro hPrepM ?_
  have hBodyM : (rewriteOpaqueFn [witnessTrieSpec] witnessMainFn).body =
      letE "t" witnessTrieSpec.emptyCallExpr
        (callE "kp_add" [callE "trie_get" [vE "t", vE "a"], vE "b"]) := by
    with_unfolding_all rfl
  rw [hBodyM]
  -- 1. `ContainerPrim::addr_empty<Field>()` → `.ptr (.enum "ContainerPrim::RadixNode<Field>") 0`
  have hSymE : Instance.ofSymbol witnessTrieSpec.emptyCallSym =
      .ok ⟨"ContainerPrim::addr_empty", [.field]⟩ := by
    have hs : (Instance.mk "ContainerPrim::addr_empty" [.field]).symbol =
        witnessTrieSpec.emptyCallSym := by with_unfolding_all rfl
    rw [← hs]; exact Instance.ofSymbol_symbol ⟨"ContainerPrim::addr_empty", [.field]⟩ (fun _ => by decide)
  have hsfE : witnessTypeRewSource.program.sourceFunction? witnessTrieSpec.emptyCallSym =
      some ⟨[("V", .field)], [],
        .store (.construct "ContainerPrim::RadixNode" (some [.param "V"]) "Empty" [])⟩ := by
    simp [Aiur.Generic.Program.sourceFunction?, hSymE, Except.toOption, bind, Option.bind,
      Except.bind, pure, Except.pure, witnessTypeRewSource, mkWitnessSource, mkWitnessSourceProg,
      witnessLibFns, Aiur.Generic.Program.findFunction?, Aiur.Generic.arguments]
  have hEvEmpty : EvalFn witnessTypeRewSource.world witnessTrieSpec.emptyCallSym [] []
      (.ptr witnessTrieSpec.targetCoreTy 0)
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []] := by
    have hpE : witnessTypeRewSource.world.prepare witnessTrieSpec.emptyCallSym [] =
        .ok ([("V", .field)], [],
          .store (.construct "ContainerPrim::RadixNode" (some [.param "V"]) "Empty" [])) := by
      simp [Aiur.Generic.Source.world, sourceWorld, hsfE, SourceFunction.prepare]
    have hInstR : instanceName [("V", .field)] "ContainerPrim::RadixNode" (some [.param "V"]) =
        witnessTrieSpec.targetCoreEnum := by with_unfolding_all rfl
    have hSt := SourceSemantics.EvalExpr.store
      (SourceSemantics.EvalExpr.construct (world := witnessTypeRewSource.world)
        (types := [("V", .field)]) (locals := []) (before := [])
        (name := "ContainerPrim::RadixNode") (args := some [.param "V"])
        (ctor := "Empty") SourceSemantics.EvalArgs.nil)
    simp only [hInstR, Value.type, List.length_nil, List.nil_append] at hSt
    exact .intro hpE hSt
  -- 2. `Prog::trie_get(ptr 0, 3) = 3`
  have hFindTG := witness_findFunction_of_mk witnessTypeRewProg witness_typeRew_ndNames
    (f := rewriteOpaqueFn [witnessTrieSpec] witnessTrieGetFn)
    (by simp [witnessTypeRewProg, rewriteContainerTypesProgram, witnessOrigProg, witnessProgFns])
  have hsfTG := sourceFunction?_of_find_plain (nm := qualified "trie_get") (by decide) hFindTG rfl
  have hTyTR : (qualifyTy (rewriteOpaqueTy [witnessTrieSpec] (.ptr (.named "MyTrie" [])))).toCore =
      .ptr witnessTrieSpec.targetCoreTy := by with_unfolding_all rfl
  have hTyF : (qualifyTy (rewriteOpaqueTy [witnessTrieSpec] .field)).toCore =
      .field := by with_unfolding_all rfl
  have hBodyTG : (qualifyWitnessFn (rewriteOpaqueFn [witnessTrieSpec] witnessTrieGetFn)).body =
      .var "x" := by with_unfolding_all rfl
  have hEvTG : EvalFn witnessTypeRewSource.world (qualified "trie_get")
      [.ptr witnessTrieSpec.targetCoreTy 0, .field (3 : WitnessGLF)]
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []]
      (.field (3 : WitnessGLF))
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []] := by
    have hpTG : witnessTypeRewSource.world.prepare (qualified "trie_get")
        [.ptr witnessTrieSpec.targetCoreTy 0, .field (3 : WitnessGLF)] =
        .ok ([], [("t", .ptr witnessTrieSpec.targetCoreTy 0), ("x", .field 3)], .var "x") := by
      simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld]
      rw [hsfTG, hBodyTG]
      simp [SourceFunction.prepare, qualifyWitnessFn, rewriteOpaqueFn, witnessTrieGetFn,
        hTyTR, hTyF, Value.type, wellFormed]
    exact .intro hpTG (SourceSemantics.EvalExpr.var (value := .field 3) (by simp))
  -- 3. `Prog::kp_add(3, 4) = 7`
  have hFindKA := witness_findFunction_of_mk witnessTypeRewProg witness_typeRew_ndNames
    (f := rewriteOpaqueFn [witnessTrieSpec] witnessKpAddFn)
    (by simp [witnessTypeRewProg, rewriteContainerTypesProgram, witnessOrigProg, witnessProgFns])
  have hsfKA := sourceFunction?_of_find_plain (nm := qualified "kp_add") (by decide) hFindKA rfl
  have hBodyKA : (qualifyWitnessFn (rewriteOpaqueFn [witnessTrieSpec] witnessKpAddFn)).body =
      .binary .add (.var "a") (.var "b") := by with_unfolding_all rfl
  have hEvKA : EvalFn witnessTypeRewSource.world (qualified "kp_add")
      [.field (3 : WitnessGLF), .field (4 : WitnessGLF)]
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []]
      (.field (7 : WitnessGLF))
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []] := by
    have hpKA : witnessTypeRewSource.world.prepare (qualified "kp_add")
        [.field (3 : WitnessGLF), .field (4 : WitnessGLF)] =
        .ok ([], [("a", .field 3), ("b", .field 4)], .binary .add (.var "a") (.var "b")) := by
      simp only [witnessTypeRewSource, mkWitnessSource, Aiur.Generic.Source.world, sourceWorld]
      rw [hsfKA, hBodyKA]
      simp [SourceFunction.prepare, qualifyWitnessFn, rewriteOpaqueFn, witnessKpAddFn, rewriteOpaqueTy,
        qualifyTy, Aiur.Generic.Ty.toCore, Value.type, wellFormed]
    exact .intro hpKA (.binary (SourceSemantics.EvalExpr.var (value := .field 3) (by simp))
      (SourceSemantics.EvalExpr.var (value := .field 4) (by simp)) (by simp [evalBinOp]; norm_num))
  -- 4. Assemble the `letValue` derivation
  have hEC : witnessTrieSpec.emptyCallExpr = .call "ContainerPrim::addr_empty" (some [.field]) [] := rfl
  have hqAE : qualifyName "ContainerPrim::addr_empty" = "ContainerPrim::addr_empty" := rfl
  have hqKA : qualifyName "kp_add" = qualified "kp_add" := rfl
  have hqTG : qualifyName "trie_get" = qualified "trie_get" := rfl
  have hInstAE : instanceName [] "ContainerPrim::addr_empty" (some [.field]) =
      witnessTrieSpec.emptyCallSym := by with_unfolding_all rfl
  have hInstKA : instanceName [] (qualified "kp_add") (some []) = qualified "kp_add" := by
    simp [instanceName, Instance.symbol]
  have hInstTG : instanceName [] (qualified "trie_get") (some []) = qualified "trie_get" := by
    simp [instanceName, Instance.symbol]
  rw [hEC]
  simp only [letE, callE, vE,
    qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Option.map_some, hqAE, hqKA, hqTG]
  have hmT : witnessTypeRewSource.world.matchPattern []
      [.construct witnessTrieSpec.targetCoreEnum "Empty" []]
      (.bind "t") (.ptr witnessTrieSpec.targetCoreTy 0) =
      .ok (some [("t", .ptr witnessTrieSpec.targetCoreTy 0)]) := by
    simp [World.matchPattern, matchPatternWith]
  refine .letValue (.call .nil (by rw [hInstAE]; exact hEvEmpty)) hmT ?_
  refine .call (.cons (.call (.cons (SourceSemantics.EvalExpr.var (value := .ptr witnessTrieSpec.targetCoreTy 0) (by simp))
    (.cons (SourceSemantics.EvalExpr.var (value := .field 3) (by simp)) .nil))
    (by rw [hInstTG]; exact hEvTG)) (.cons (SourceSemantics.EvalExpr.var (value := .field 4) (by simp)) .nil))
    (by rw [hInstKA]; exact hEvKA)

private theorem witnessComp_core_eq :
    lowerCompressionOpsCoreWith witnessCompCfg witnessProgFns none false = witnessProgFns := by
  with_unfolding_all rfl

private theorem witnessComp_active_eq :
    activeCompressionBindings witnessCompCfg = [witnessB3HwBinding] := by
  with_unfolding_all rfl

private theorem witnessComp_adap_nil :
    compressionAdaptersExt witnessCompCfg witnessProgFns none = [] := by
  with_unfolding_all rfl

/-- Constructive `CompressionLowerBridgeExt` with **ACTIVE `blake3.hash_words`** AND
**non-empty `cfg.enums = witnessEnums ≠ []`** on real `witnessOrigSource.world`! -/
def witness_compressionBridgeExt :
    CompressionLowerBridgeExt witnessOrigSource.world witnessCompCfg witnessProgFns none false
      witnessOrigSource.world where
  wMid := witnessOrigSource.world
  auxPM := ⟨rfl, rfl, rfl⟩
  auxMO := ⟨rfl, rfl, rfl⟩
  ndNames := witness_orig_ndNames
  ndParams := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  plain := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
  prunedHas := by
    change WorldHasFns witnessOrigSource.world
      (lowerCompressionOpsCoreWith witnessCompCfg witnessProgFns none false)
    rw [witnessComp_core_eq]
    exact witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midHas := by
    rw [witnessComp_core_eq]
    exact witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midSame := by
    rw [witnessComp_core_eq]
    exact witness_self_providesSame witnessOrigProg witness_orig_ndNames witness_orig_tp
  origSim := witness_self_providesSim witnessOrigProg witness_orig_ndNames witness_orig_tp
  extPM := fun _ _ _ _ hp => hp
  extMO := extPrepareValEq_of_sources rfl rfl (fun _ _ => rfl)
  constOk := fun _ _ _ _ _ _ => by
    rw [witnessComp_adap_nil]
    exact CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  extCallsOk := fun _ _ _ _ _ _ _ => by
    rw [witnessComp_adap_nil]
    exact CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  fnCallsOk := fun _ _ _ => by
    rw [witnessComp_adap_nil]
    exact CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  noFieldInline := fun h => by simp [witnessCompCfg] at h
  intrinsicWorld :=
    { fieldsIsZero := fun ⟨b, hb, fop, hop⟩ => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        rw [hb] at hop; cases hop
      goldilocks := fun ⟨b, hb, gop, hop⟩ => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        rw [hb] at hop; cases hop
      blake3 := fun ⟨b, hb, h⟩ => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        rw [hb] at h; rcases h with h | h <;> cases h
      starkIO := fun ⟨b, hb, h⟩ => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        rw [hb] at h; rcases h with h | h <;> cases h
      kzgIO := fun ⟨b, hb, h⟩ => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        rw [hb] at h; rcases h with h | h <;> cases h
      ixvmIO := fun ⟨b, hb, wop, hop, _⟩ => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        rw [hb] at hop; cases hop
      bindings_ok := fun b hb => by
        simp [witnessCompCfg, activeCompressionBindings, witnessB3HwBinding, compressionOpEnabled] at hb
        subst hb; exact witness_compressionBindingSpecExt_hashWords }
  enumBindSim := by
    intro f hf b hfind _ body' _ hNotCan
    have hbMem := List.mem_of_find?_eq_some hfind
    rw [witnessComp_active_eq, List.mem_singleton] at hbMem
    subst hbMem
    have hfNm : f.name = "b3_hw" :=
      (by simpa [witnessB3HwBinding, beq_iff_eq] using List.find?_some hfind : "b3_hw" = f.name).symm
    simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simp [witnessKpAddFn] at hfNm
    · simp [witnessTrieGetFn] at hfNm
    · exact False.elim (hNotCan ⟨rfl, rfl⟩)
    · simp [witnessIoTagFn] at hfNm
    · simp [witnessMainFn] at hfNm

/-- Constructive `KernelPrimLowerBridgeGen` with **non-empty `cfg.enums = witnessEnums ≠ []`**. -/
def witness_kernelPrimBridgeGen :
    KernelPrimLowerBridgeGen witnessOrigSource.world witnessKernCfg witnessProgFns
      witnessOrigSource.world where
  wMid := witnessOrigSource.world
  auxPM := ⟨rfl, rfl, rfl⟩
  auxMO := ⟨rfl, rfl, rfl⟩
  ndNames := witness_orig_ndNames
  ndParams := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  plain := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
  prunedHas := by
    simpa [witnessKernCfg, KernelPrimLink.lowerKernelPrimOps, KernelPrimLink.lowerKernelPrimOpsCore,
      KernelPrimLink.activeKernelPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midHas := by
    simpa [witnessKernCfg, KernelPrimLink.lowerKernelPrimOpsCore,
      KernelPrimLink.activeKernelPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midSame := by
    simpa [witnessKernCfg, KernelPrimLink.lowerKernelPrimOpsCore,
      KernelPrimLink.activeKernelPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_self_providesSame witnessOrigProg witness_orig_ndNames witness_orig_tp
  origSim := witness_self_providesSim witnessOrigProg witness_orig_ndNames witness_orig_tp
  extPM := fun _ _ _ _ hp => hp
  extMO := extPrepareValEq_of_sources rfl rfl (fun _ _ => rfl)
  constOk := fun _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  extCallsOk := fun _ _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  fnCallsOk := fun _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  intrinsicWorld := ⟨fun h => absurd rfl h, fun _ h => by simp [witnessKernCfg, KernelPrimLink.activeKernelPrimBindings] at h⟩
  enumBindSim := fun _ _ _ h => by simp [witnessKernCfg, KernelPrimLink.activeKernelPrimBindings] at h

/-- Constructive `BytesPrimLowerBridgeGen` with **non-empty `cfg.enums = witnessEnums ≠ []`**. -/
def witness_bytesPrimBridgeGen :
    BytesPrimLowerBridgeGen witnessOrigSource.world witnessBytesCfg witnessProgFns
      witnessOrigSource.world where
  wMid := witnessOrigSource.world
  auxPM := ⟨rfl, rfl, rfl⟩
  auxMO := ⟨rfl, rfl, rfl⟩
  ndNames := witness_orig_ndNames
  ndParams := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  plain := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
  prunedHas := by
    simpa [witnessBytesCfg, BytesPrimLink.lowerBytesPrimOps, BytesPrimLink.lowerBytesPrimOpsCore,
      BytesPrimLink.activeBytesPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midHas := by
    simpa [witnessBytesCfg, BytesPrimLink.lowerBytesPrimOpsCore,
      BytesPrimLink.activeBytesPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midSame := by
    simpa [witnessBytesCfg, BytesPrimLink.lowerBytesPrimOpsCore,
      BytesPrimLink.activeBytesPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_self_providesSame witnessOrigProg witness_orig_ndNames witness_orig_tp
  origSim := witness_self_providesSim witnessOrigProg witness_orig_ndNames witness_orig_tp
  extPM := fun _ _ _ _ hp => hp
  extMO := extPrepareValEq_of_sources rfl rfl (fun _ _ => rfl)
  constOk := fun _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  extCallsOk := fun _ _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  fnCallsOk := fun _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  intrinsicWorld := ⟨fun h => absurd rfl h, fun _ h => by simp [witnessBytesCfg, BytesPrimLink.activeBytesPrimBindings] at h⟩
  enumBindSim := fun _ _ _ h => by simp [witnessBytesCfg, BytesPrimLink.activeBytesPrimBindings] at h

/-- Constructive `CodecPrimLowerBridgeGen` with **non-empty `cfg.enums = witnessEnums ≠ []`**. -/
def witness_codecPrimBridgeGen :
    CodecPrimLowerBridgeGen witnessOrigSource.world witnessCodecCfg witnessProgFns
      witnessOrigSource.world where
  wMid := witnessOrigSource.world
  auxPM := ⟨rfl, rfl, rfl⟩
  auxMO := ⟨rfl, rfl, rfl⟩
  ndNames := witness_orig_ndNames
  ndParams := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  plain := by
    intro f hf; simp only [witnessProgFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
  prunedHas := by
    simpa [witnessCodecCfg, CodecPrimLink.lowerCodecPrimOps, CodecPrimLink.lowerCodecPrimOpsCore,
      CodecPrimLink.activeCodecPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midHas := by
    simpa [witnessCodecCfg, CodecPrimLink.lowerCodecPrimOpsCore,
      CodecPrimLink.activeCodecPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_worldHasFns_of_mk witnessOrigProg witness_orig_ndNames witness_orig_tp
  midSame := by
    simpa [witnessCodecCfg, CodecPrimLink.lowerCodecPrimOpsCore,
      CodecPrimLink.activeCodecPrimBindings, witnessOrigSource, witnessOrigProg] using
      witness_self_providesSame witnessOrigProg witness_orig_ndNames witness_orig_tp
  origSim := witness_self_providesSim witnessOrigProg witness_orig_ndNames witness_orig_tp
  extPM := fun _ _ _ _ hp => hp
  extMO := extPrepareValEq_of_sources rfl rfl (fun _ _ => rfl)
  constOk := fun _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  extCallsOk := fun _ _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  fnCallsOk := fun _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  intrinsicWorld := ⟨fun h => absurd rfl h, fun _ h => by simp [witnessCodecCfg, CodecPrimLink.activeCodecPrimBindings] at h⟩
  enumBindSim := fun _ _ _ h => by simp [witnessCodecCfg, CodecPrimLink.activeCodecPrimBindings] at h

/-- Constructive `ContainerPrimLowerBridgeGen` on `witnessTypeRewSource.world` with
**non-empty `cfg.enums = witnessEnums ≠ []`**, composing directly with `witness_opaqueContainerBridgeSafe`! -/
def witness_containerPrimBridgeGen :
    ContainerPrimLowerBridgeGen witnessTypeRewSource.world witnessContCfg witnessTypeRewProg.functions
      witnessTypeRewSource.world where
  wMid := witnessTypeRewSource.world
  auxPM := ⟨rfl, rfl, rfl⟩
  auxMO := ⟨rfl, rfl, rfl⟩
  ndNames := witness_typeRew_ndNames
  ndParams := by
    intro f hf
    simp only [witnessTypeRewProg, rewriteContainerTypesProgram, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, witnessOrigProg, witnessProgFns, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
  plain := by
    intro f hf
    simp only [witnessTypeRewProg, rewriteContainerTypesProgram, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, witnessOrigProg, witnessProgFns, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact rewriteOpaqueExpr_plain _ _ rfl
  prunedHas := by
    simpa [witnessContCfg, ContainerPrimLink.lowerContainerPrimOps, ContainerPrimLink.lowerContainerPrimOpsCore,
      ContainerPrimLink.activeContainerPrimBindings, witnessTypeRewSource] using
      witness_worldHasFns_of_mk witnessTypeRewProg witness_typeRew_ndNames witness_typeRew_tp
  midHas := by
    simpa [witnessContCfg, ContainerPrimLink.lowerContainerPrimOpsCore,
      ContainerPrimLink.activeContainerPrimBindings, witnessTypeRewSource] using
      witness_worldHasFns_of_mk witnessTypeRewProg witness_typeRew_ndNames witness_typeRew_tp
  midSame := by
    simpa [witnessContCfg, ContainerPrimLink.lowerContainerPrimOpsCore,
      ContainerPrimLink.activeContainerPrimBindings, witnessTypeRewSource] using
      witness_self_providesSame witnessTypeRewProg witness_typeRew_ndNames witness_typeRew_tp
  origSim := witness_self_providesSim witnessTypeRewProg witness_typeRew_ndNames witness_typeRew_tp
  extPM := fun _ _ _ _ hp => hp
  extMO := extPrepareValEq_of_sources rfl rfl (fun _ _ => rfl)
  constOk := fun _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  extCallsOk := fun _ _ _ _ _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  fnCallsOk := fun _ _ _ => CompressionIntrinsicsProof.exprCallsOk_true_of_all (fun _ => rfl) _
  intrinsicWorld := ⟨fun h => absurd rfl h, fun _ h => by simp [witnessContCfg, ContainerPrimLink.activeContainerPrimBindings] at h⟩
  enumBindSim := fun _ _ _ h => by simp [witnessContCfg, ContainerPrimLink.activeContainerPrimBindings] at h

/-- **Concrete Compile-Time Goldilocks Non-Vacuity Headline (`primLinks_nonvacuous_with_enums`)**:
Simultaneously witnesses on REAL `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` worlds with
**non-empty `enums`** (`witnessEnums ≠ []`):
1. Legacy `KernelPrimLink.KernelPrimBindingSpec` is provably `False` on pure `Prog::kp_add` (`S5-13`);
2. Legacy `CompressionBindingSpec` is provably `False` on `blake3.hash_words` and `ixvm.io.read_tag` (`S5-06`);
3. New `KernelPrimBindingSpecSafe` and `CompressionBindingSpecExt` (`blake3.hash_words` & `ixvm.io.read_tag`)
   are constructively inhabited;
4. `OpaqueContainerWorldBridgeSafe` (NO `ptrEq_backward`, `S5-12`) AND all 5 enum-preserving
   linker bridges (`KernelPrimLowerBridgeGen`, `BytesPrimLowerBridgeGen`, `CodecPrimLowerBridgeGen`,
   `ContainerPrimLowerBridgeGen`, `CompressionLowerBridgeExt` with active `blake3.hash_words`) are
   simultaneously inhabited with `cfg.enums = witnessEnums ≠ []`;
5. End-to-end execution of `Prog::main_opaque(3, 4) ↦ 7` on `witnessTypeRewSource.world` lifts
   backward through `lowerContainerPrimProgram_composed_backward` AND the 4-linker + compression
   bridges back to `EvalFn witnessOrigSource.world (qualified "main_opaque") [.field 3, .field 4] [] (.field 7) hOrig'`! -/
theorem primLinks_nonvacuous_with_enums :
    witnessEnums ≠ [] ∧
    ¬ KernelPrimLink.KernelPrimBindingSpec witnessOrigSource.world witnessKpAddBinding ∧
    ¬ CompressionIntrinsicsProof.CompressionBindingSpec witnessOrigSource.world witnessB3HwBinding ∧
    ¬ CompressionIntrinsicsProof.CompressionBindingSpec witnessOrigSource.world witnessIoTagBinding ∧
    KernelPrimBindingSpecSafe witnessOrigSource.world witnessKpAddBinding ∧
    CompressionBindingSpecExt witnessOrigSource.world witnessB3HwBinding ∧
    CompressionBindingSpecExt witnessOrigSource.world witnessIoTagBinding ∧
    OpaqueContainerWorldBridgeSafe witnessOrigProg [witnessTrieSpec] ["trie_get"]
      witnessTypeRewSource.world witnessOrigSource.world (fun _ _ _ _ _ _ => True) ∧
    Nonempty (KernelPrimLowerBridgeGen witnessOrigSource.world witnessKernCfg witnessProgFns witnessOrigSource.world) ∧
    Nonempty (BytesPrimLowerBridgeGen witnessOrigSource.world witnessBytesCfg witnessProgFns witnessOrigSource.world) ∧
    Nonempty (CodecPrimLowerBridgeGen witnessOrigSource.world witnessCodecCfg witnessProgFns witnessOrigSource.world) ∧
    Nonempty (ContainerPrimLowerBridgeGen witnessTypeRewSource.world witnessContCfg witnessTypeRewProg.functions witnessTypeRewSource.world) ∧
    Nonempty (CompressionLowerBridgeExt witnessOrigSource.world witnessCompCfg witnessProgFns none false witnessOrigSource.world) ∧
    ∃ hOrig',
      EvalFn witnessOrigSource.world (qualified "main_opaque")
        [.field (3 : WitnessGLF), .field (4 : WitnessGLF)] [] (.field (7 : WitnessGLF)) hOrig' := by
  obtain ⟨hMid, evMid⟩ :=
    lowerContainerPrimProgram_composed_backward witness_containerPrimBridgeGen
      witness_opaqueContainerBridgeSafe (f := witnessMainFn) (by simp [witnessOrigProg, witnessProgFns])
      (by simp [containerPrimAdapters, witnessContCfg, ContainerPrimLink.activeContainerPrimBindings, notAdapterCall])
      (xs := [3, 4]) (hType := []) (hOrig := []) witness_eval_typeRew_main
  obtain ⟨hC, evC⟩ := witness_codecPrimBridgeGen.backward_fields (hOrig := [])
    (by simp [codecPrimAdapters, witnessCodecCfg, CodecPrimLink.activeCodecPrimBindings, notAdapterCall]) evMid
  obtain ⟨hB, evB⟩ := witness_bytesPrimBridgeGen.backward_fields (hOrig := [])
    (by simp [bytesPrimAdapters, witnessBytesCfg, BytesPrimLink.activeBytesPrimBindings, notAdapterCall]) evC
  obtain ⟨hK, evK⟩ := witness_kernelPrimBridgeGen.backward_fields (hOrig := [])
    (by simp [kernelPrimAdapters, witnessKernCfg, KernelPrimLink.activeKernelPrimBindings, notAdapterCall]) evB
  obtain ⟨hOrig', evOrig⟩ := witness_compressionBridgeExt.backward_fields (hOrig := [])
    (by rw [witnessComp_adap_nil]; rfl) evK
  exact ⟨witnessEnums_ne_nil,
    kernelPrimBindingSpec_legacy_false_on_pure,
    compressionBindingSpec_legacy_false_hashWords,
    compressionBindingSpec_legacy_false_ixvmTag,
    witness_kernelPrimBindingSpecSafe,
    witness_compressionBindingSpecExt_hashWords,
    witness_compressionBindingSpecExt_ixvmTag,
    witness_opaqueContainerBridgeSafe,
    ⟨witness_kernelPrimBridgeGen⟩,
    ⟨witness_bytesPrimBridgeGen⟩,
    ⟨witness_codecPrimBridgeGen⟩,
    ⟨witness_containerPrimBridgeGen⟩,
    ⟨witness_compressionBridgeExt⟩,
    ⟨hOrig', evOrig⟩⟩

end GoldilocksWitness

/-! ## Section 6: Strict Standard-Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.rewriteContainerTypesProgram_safe_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteContainerTypesProgram_safe_backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.lowerContainerPrimProgram_composed_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerContainerPrimProgram_composed_backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.KernelPrimLowerBridgeGen.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimLowerBridgeGen.backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.BytesPrimLowerBridgeGen.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BytesPrimLowerBridgeGen.backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.CodecPrimLowerBridgeGen.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CodecPrimLowerBridgeGen.backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.ContainerPrimLowerBridgeGen.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContainerPrimLowerBridgeGen.backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.downstreamPrimLinks_gen_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms downstreamPrimLinks_gen_backward_fields

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.evalExpr_compressionOpBody_blake3_hashWords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_blake3_hashWords_sound

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.evalExpr_compressionOpBody_ixvm_canonical_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_ixvm_canonical_sound

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.evalExpr_compressionOpBody_ext_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_ext_backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.CompressionLowerBridgeExt.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionLowerBridgeExt.backward

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.kernelPrimBindingSpec_legacy_false_on_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrimBindingSpec_legacy_false_on_pure

/-- info: 'IxCC.AiurBackend.Sq5PrimLinkBridges.primLinks_nonvacuous_with_enums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primLinks_nonvacuous_with_enums

end AxiomFences

end IxCC.AiurBackend.Sq5PrimLinkBridges
