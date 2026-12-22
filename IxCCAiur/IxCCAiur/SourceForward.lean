import IxCCAiur.TypedForward
import IxCCAiur.BigNatForward
import IxCCAiur.LinkPasses
import IxCCAiur.ParamsEntrySound
import IxCCAiur.Blake3Spec
import IxCCAiur.BytesPrimSpec
import IxCCAiur.KernelPrimSpec
import IxCCAiur.WitnessIO

/-! # Square 5 Constructive Forward Simulation & End-to-End Sq1 → Sq5 Composition (`IxCCAiur.SourceForward`)

Closes finding `S5-01` (complete constructive forward simulation across Square 5 linkers,
library specifications, `ParamsEntry`, `aliasEntry`, and end-to-end Sq1 → Sq5 composition):

1. **Section 1 — World-Forward Transport (`HeapValRel`, `WorldFwdSub`, `certifiedLinkFns_forward`)**:
   * `HeapValRel h1 h2 v1 v2` (structural heap-value bisimulation invariant under pointer
     reallocation) and `EnvRel`, preserving `Value.type`, `Generic.wellFormed`, `HeapValueEq`,
     `RepLimbs`, `ByteStreamRel`, `DataByteListRel`, `TVR`, and `BTVR`.
   * `BoundFnFwdSpec wOrig wRun nm` & `WorldFwdSub wOrig wRun boundNames`: preserves every
     unbound function, map, hint typing, constant table, and enum preparation from `wOrig` into
     `wRun` (matching `LinkPasses.certifiedLinkFns_preserves_unbound` / `LinkPasses.checkRunSub`),
     and imposes forward simulation up to `HeapValRel` + `Heap.Extends` on bound precompile
     functions `nm ∈ boundNames`.
   * Exact unbound transport `evalExprN_worldFwdSub_unbound` / `evalFnN_worldFwdSub_unbound`
     preserving exact depth `d`, exact result `r`, and exact heap `h'`.
   * General bound + unbound transport `evalExprN_worldFwdSub_rel` / `evalFnN_worldFwdSub_rel`,
     discharged directly from `LinkPasses.certifiedLinkFns` (`evalFn_certifiedLinkFns_forward`)
     and `LinkPasses.checkRunSub` (`evalFn_checkRunSub_forward`).

2. **Section 2 — Core Square 5 Library, `WitnessIO`, `aliasEntry` & `ParamsEntry` Forward Lemmas**:
   * Constructive `EvalFnN`/`EvalFn` forward completeness for `WitnessIO` (`IxVMIO::read_tag`,
     `IxVMIO::stream_nil`, `IxVMIO::stream_cons`, `IxVMIO::stream_step`) and generic witness-stream
     readers (`Prog::_ixvm_gen_read_raw`, `_ixvm_gen_check_u56`, `_ixvm_gen_read_u8`,
     `_ixvm_gen_read_u32`, `_ixvm_gen_read_u64` matching `ParamsEntry.encodeGenVal`).
   * Depth-indexed `aliasEntry_passthrough_complete_N`, `aliasEntry_assertOk_complete_N`, and
     `aliasEntry_complete_of_check`.
   * `paramsEntry_linked_forward`: composes `ParamsEntry.genParamsEntry_forward` +
     `BigNatForward.typed_forward_sound_big` + `evalFn_certifiedLinkFns_forward` (using
     `scrubObjBNHeap` + `HeapValRel` with zero extra `Obj::BN` hypothesis!).

3. **Section 3 — End-to-End Squares 1 → 2 → 3 → 4 → 5 Forward Simulation (`ix_to_aiur_forward_sq1_to_sq5`)**:
   * `ix_to_aiur_forward_sq1_to_sq5` & `ix_to_aiur_forward_sq1_to_sq5_VSet`
   * `ix_to_aiur_forward_sq1_to_sq5_unbounded` & `ix_to_aiur_forward_sq1_to_sq5_unbounded_VSet`
   * `ix_to_aiur_forward_sq1_to_sq5_limb` & `ix_to_aiur_forward_sq1_to_sq5_limb_VSet` (`≥ 2^56` BigNat)
   * `ix_to_aiur_forward_sq1_to_sq5_typed` & `ix_to_aiur_forward_sq1_to_sq5_typed_VSet`
   * `ix_to_aiur_forward_sq1_to_sq5_aliased` (passthrough & `--assert-ok` `aliasEntry` composition)
   * `ix_to_aiur_forward_sq1_to_sq5_checkRunSub` (decidable `LinkPasses.checkRunSub` variant)

4. **Section 4 — Concrete Compile-Time Goldilocks Non-Vacuity Witnesses & Axiom Hygiene Fences**:
   * `sq5_forward_nonvacuous`: concrete Goldilocks (`U32.Goldilocks.F`) witness lowering and
     linking `BigNatForward.bigAddProg` (`f(x) = x + 1`, `x = 2^64 + 7 ≥ 2^56`) via
     `LinkPasses.certifiedLinkFns`, discharging `WorldFwdSub` + `evalFnN_worldFwdSub_unbound` +
     `evalFn_certifiedLinkFns_forward` with ZERO `sorry`.
   * `sq5_forward_bound_nonvacuous`: concrete Goldilocks witness with a NON-EMPTY `KernelPrimLink`
     binding (`boundFids = [0]`, `KernelPrimOp.natSucc`) rewriting `Prog::f0` to a distinct
     precompile with shifted heap addresses, transporting `Prog::main0(2^64 + 7)` and an aliased
     entry `Verify::add_one` across `evalFn_certifiedLinkFns_forward` to `RepLimbs h2' (2^64 + 8) w2`.
   * `#guard_msgs in #print axioms` pinning all headline theorems strictly to
     `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.SourceForward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValOk ValsOk)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified funName entryName entryParamName
   qualifyName qualifyTy qualifyExpr qualifyPat qualifyExprF)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Backward (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.TypedRep (Rep Features scanFeatures repOf dataQName enumQName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks isU32Val)
open IxCC.AiurBackend.Gadgets (isU64Val)
open IxCC.AiurBackend.TypedBackward (TVR TVRDataFields TVRs dummyEnc coreProgram)
open IxCC.AiurBackend.TypedForward (TypedForwardWorld TypedForwardDom)
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsVal CanonLimbs LRep RepLimbs RepLimbsC
   lrep_mono repLimbs_mono repLimbsC_mono repU64_iff_isU64Val)
open IxCC.AiurBackend.BigNatLower
  (limbsTy BigRep BigNatPlan FastRepEnv varBigRep retBigRep
   lowerProgramWithBigNat lowerProgramWithBigNatPlanLimbEntry)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BVR BVRs BTVR BTVRDataFields BTVRs isUnboundFnName noObjBNVal noObjBNVals noObjBNHeap
   ctorNameOf_ne_BN)
open IxCC.AiurBackend.BigNatForward
  (BigNatForwardWorld BigNatForwardDom BigLimbEntryArg BigLimbEntryArgs lpHasObjBN
   NoRawNatSuccVal btvr_of_tvr typed_forward_sound_big typed_forward_sound_big_N
   ix_to_aiur_forward_sq1_to_sq4 ix_to_aiur_forward_sq1_to_sq4_VSet
   ix_to_aiur_forward_sq1_to_sq4_unbounded ix_to_aiur_forward_sq1_to_sq4_unbounded_VSet
   ix_to_aiur_forward_sq1_to_sq4_limb ix_to_aiur_forward_sq1_to_sq4_limb_VSet
   ix_to_aiur_forward_sq1_to_sq4_typed ix_to_aiur_forward_sq1_to_sq4_typed_VSet)
open IxCC.AiurBackend.PtrEqReflect (slowFunName)
open IxCC.AiurBackend.FirPassCompose (FirChainExact)
open IxCC.AiurBackend.LinkPasses
  (certifiedLinkFns certifiedLinkFns_preserves_unbound certifiedLinkFns_hRunSub
   checkRunSub runSub_of_checkRunSub)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.ParamsEntry
  (encodeGenVal encodeGenVals GenValFit GenValsFit GenWorldProvidesFieldFn GenStreamFwd
   GenReadersFwdWorld genCertOk genShapeOk genParamsEntry genParamsEntryName
   genReadRawName genCheckU56Name genReadU8Name genReadU16Name genReadU56Name
   genReadNatLtName genReadU32Name genReadU64Name
   genReadRawBody genCheckU56Body genReadU8Body genReadU32Body genReadU64Body
   genU32Bytes genU64Bytes certUsesW32 certUsesW64 genParamsEntry_forward)

universe u w

/-! ## Section 1: World-Forward Transport (`HeapValRel`, `WorldFwdSub`, `certifiedLinkFns_forward`) -/

section WorldForwardTransport

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 1.1 Structural Heap-Value Bisimulation (`HeapValRel` & `EnvRel`) -/

/-- Structural heap-value bisimulation between two heaps `h1, h2 : Heap F`:
identifies values with identical scalar/tuple/constructor structure whose pointers unfold
through `h1` and `h2` to type-matching, recursively related heap cells.
Raw pointer addresses are unobservable in Formal Aiur `SourceSemantics`, so `HeapValRel`
is preserved by every Aiur expression constructor AND every representation relation
(`BTVR`, `TVR`, `RepLimbs`, `ByteStreamRel`, `DataByteListRel`). -/
inductive HeapValRel (h1 h2 : Heap F) : SourceValue F → SourceValue F → Prop where
  | field (x : F) : HeapValRel h1 h2 (.field x) (.field x)
  | tuple {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (HeapValRel h1 h2) xs ys) :
      HeapValRel h1 h2 (.tuple xs) (.tuple ys)
  | construct {name ctor : String} {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (HeapValRel h1 h2) xs ys) :
      HeapValRel h1 h2 (.construct name ctor xs) (.construct name ctor ys)
  | ptr {target : Aiur.Ty} {a1 a2 : Nat} {v1 v2 : SourceValue F}
      (h1At : h1[a1]? = some v1) (h2At : h2[a2]? = some v2)
      (ht1 : v1.type = target) (ht2 : v2.type = target)
      (val : HeapValRel h1 h2 v1 v2) :
      HeapValRel h1 h2 (.ptr target a1) (.ptr target a2)

/-- Local-environment lifting of `HeapValRel`: identical binding names with `HeapValRel`-related
values in lockstep order. -/
abbrev EnvRel (h1 h2 : Heap F) (loc1 loc2 : Environment F Nat) : Prop :=
  List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ HeapValRel h1 h2 p1.2 p2.2) loc1 loc2

omit [Field F] [DecidableEq F] in
theorem HeapValRel.mono {h1 h1' h2 h2' : Heap F}
    (ext1 : Heap.Extends h1 h1') (ext2 : Heap.Extends h2 h2')
    {v1 v2 : SourceValue F} (hr : HeapValRel h1 h2 v1 v2) :
    HeapValRel h1' h2' v1 v2 := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (HeapValRel h1' h2') xs ys) with
  | field x => exact .field x
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr h1At h2At ht1 ht2 _ ih =>
    exact .ptr (ext1.getElem?_eq h1At) (ext2.getElem?_eq h2At) ht1 ht2 ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [Field F] [DecidableEq F] in
theorem HeapValRel.mono_list {h1 h1' h2 h2' : Heap F}
    (ext1 : Heap.Extends h1 h1') (ext2 : Heap.Extends h2 h2')
    {xs ys : List (SourceValue F)} (hrs : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    List.Forall₂ (HeapValRel h1' h2') xs ys :=
  hrs.imp fun _ _ h => h.mono ext1 ext2

omit [Field F] [DecidableEq F] in
theorem EnvRel.mono {h1 h1' h2 h2' : Heap F}
    (ext1 : Heap.Extends h1 h1') (ext2 : Heap.Extends h2 h2')
    {loc1 loc2 : Environment F Nat} (hr : EnvRel h1 h2 loc1 loc2) :
    EnvRel h1' h2' loc1 loc2 :=
  hr.imp fun _ _ h => ⟨h.1, h.2.mono ext1 ext2⟩

omit [Field F] [DecidableEq F] in
theorem EnvRel.append {h1 h2 : Heap F}
    {a1 a2 b1 b2 : Environment F Nat}
    (ha : EnvRel h1 h2 a1 a2) (hb : EnvRel h1 h2 b1 b2) :
    EnvRel h1 h2 (a1 ++ b1) (a2 ++ b2) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

omit [Field F] [DecidableEq F] in
theorem EnvRel.zip {h1 h2 : Heap F} {ks : List String}
    {vs1 vs2 : List (SourceValue F)}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2) :
    EnvRel h1 h2 (ks.zip vs1) (ks.zip vs2) := by
  induction ks generalizing vs1 vs2 with
  | nil => simp
  | cons k ks ih =>
    cases hvs with
    | nil => simp
    | cons hhd htl => exact .cons ⟨rfl, hhd⟩ (ih htl)

omit [Field F] [DecidableEq F] in
theorem EnvRel.find? {h1 h2 : Heap F} {loc1 loc2 : Environment F Nat}
    (hrel : EnvRel h1 h2 loc1 loc2) {nm : String} {v1 : SourceValue F}
    (hf : loc1.find? (·.1 == nm) = some (nm, v1)) :
    ∃ v2, loc2.find? (·.1 == nm) = some (nm, v2) ∧ HeapValRel h1 h2 v1 v2 := by
  induction hrel with
  | nil => simp at hf
  | @cons p1 p2 t1 t2 hhd _ ih =>
    rcases p1 with ⟨k1, u1⟩
    rcases p2 with ⟨k2, u2⟩
    obtain ⟨rfl, hval⟩ := hhd
    simp only [List.find?_cons] at hf ⊢
    cases hcmp : (k1 == nm) with
    | true =>
      rw [hcmp] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨u2, rfl, hval⟩
    | false =>
      rw [hcmp] at hf
      exact ih hf

omit [Field F] [DecidableEq F] in
theorem HeapValRel.type_eq {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) : v1.type = v2.type := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ => xs.map Value.type = ys.map Value.type) with
  | field _ => rfl
  | tuple _ ih => simp [ih]
  | construct _ _ => simp
  | ptr _ _ _ _ _ _ => simp [Value.type]
  | nil => rfl
  | cons _ _ ih1 ih2 => simp [ih1, ih2]

omit [Field F] [DecidableEq F] in
theorem HeapValRel.types_eq {h1 h2 : Heap F} {xs ys : List (SourceValue F)}
    (hrs : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    xs.map Value.type = ys.map Value.type := by
  induction hrs with
  | nil => rfl
  | cons hd _ ih => simp [hd.type_eq, ih]

omit [Field F] [DecidableEq F] in
theorem HeapValRel.wellFormed_eq {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) :
    Generic.wellFormed enums v1 = Generic.wellFormed enums v2 := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ =>
      xs.map Value.type = ys.map Value.type ∧
      (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id) with
  | field _ => rfl
  | tuple _ ih => simp [Generic.wellFormed, ih.2]
  | construct _ ih =>
    simp only [Generic.wellFormed]
    cases enums _ >>= (fun d => d.constructors.find? (·.name == _)) with
    | none => rfl
    | some ctor => simp [ih.1, ih.2]
  | ptr _ _ _ _ _ _ => simp [Generic.wellFormed]
  | nil => exact ⟨rfl, rfl⟩
  | cons hhd _ ih1 ih2 =>
    refine ⟨by simp [hhd.type_eq, ih2.1], by simp [ih1, ih2.2]⟩

omit [Field F] [DecidableEq F] in
theorem HeapValRel.wellFormed_list_eq {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} {xs ys : List (SourceValue F)}
    (hrs : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
  induction hrs with
  | nil => rfl
  | cons hd _ ih => simp [hd.wellFormed_eq, ih]

omit [Field F] [DecidableEq F] in
theorem wellFormed_enum_mono {A : Type} {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ nm d, e1 nm = some d → e2 nm = some d) :
    ∀ (v : Value F A), Generic.wellFormed e1 v = true → Generic.wellFormed e2 v = true
  | .field _, _ => by simp [Generic.wellFormed]
  | .ptr _ _, _ => by simp [Generic.wellFormed]
  | .tuple xs, hwf => by
    simp only [Generic.wellFormed, List.all_eq_true, List.mem_map, id_eq] at hwf ⊢
    rintro _ ⟨x, hx, rfl⟩
    exact wellFormed_enum_mono hmono x (hwf _ ⟨x, hx, rfl⟩)
  | .construct nm c xs, hwf => by
    simp only [Generic.wellFormed, bind, Option.bind] at hwf ⊢
    cases he1 : e1 nm with
    | none => rw [he1] at hwf; cases hwf
    | some decl =>
      rw [he1] at hwf; dsimp only at hwf
      rw [hmono nm decl he1]; dsimp only
      cases hcf : decl.constructors.find? (·.name == c) with
      | none => rw [hcf] at hwf; cases hwf
      | some ctor =>
        rw [hcf] at hwf
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, id_eq] at hwf ⊢
        refine ⟨hwf.1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact wellFormed_enum_mono hmono x (hwf.2 _ ⟨x, hx, rfl⟩)
termination_by v => sizeOf v
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] [DecidableEq F] in
theorem HeapValRel.eq_of_pointerFree {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hpf : v1.pointerFree = true) (hr : HeapValRel h1 h2 v1 v2) : v1 = v2 := by
  have hgo : ∀ {a b : SourceValue F}, HeapValRel h1 h2 a b → a.pointerFree = true → a = b := by
    intro a b hab
    exact HeapValRel.rec
      (motive_1 := fun a b _ => a.pointerFree = true → a = b)
      (motive_2 := fun xs ys _ => (xs.map Value.pointerFree).all id = true → xs = ys)
      (fun _ _ => rfl)
      (fun _ ih h => congrArg Value.tuple (ih (by simpa [Value.pointerFree] using h)))
      (fun _ ih h => congrArg (Value.construct _ _) (ih (by simpa [Value.pointerFree] using h)))
      (fun _ _ _ _ _ _ h => by simp [Value.pointerFree] at h)
      (fun _ => rfl)
      (fun _ _ ih1 ih2 h => by
        simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at h
        rw [ih1 h.1, ih2 h.2])
      hab
  exact hgo hr hpf

omit [Field F] [DecidableEq F] in
theorem HeapValRel.ofPointerFree {h1 h2 : Heap F} :
    ∀ {v : SourceValue F}, v.pointerFree = true → HeapValRel h1 h2 v v
  | .field x, _ => .field x
  | .ptr _ _, h => by simp [Value.pointerFree] at h
  | .tuple xs, h => by
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq] at h
    refine .tuple ?_
    have hgo : ∀ (l : List (SourceValue F)),
        (∀ x ∈ l, x.pointerFree = true) →
        (∀ x ∈ l, sizeOf x < 1 + sizeOf xs) →
        List.Forall₂ (HeapValRel h1 h2) l l := by
      intro l hl hsz
      induction l with
      | nil => exact .nil
      | cons a rest ih =>
        have hlt : sizeOf a < 1 + sizeOf xs := hsz a List.mem_cons_self
        exact .cons (HeapValRel.ofPointerFree (hl a List.mem_cons_self))
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (fun x hx => hsz x (List.mem_cons_of_mem _ hx)))
    exact hgo xs (fun x hx => h _ ⟨x, hx, rfl⟩)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
  | .construct nm c xs, h => by
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq] at h
    refine .construct ?_
    have hgo : ∀ (l : List (SourceValue F)),
        (∀ x ∈ l, x.pointerFree = true) →
        (∀ x ∈ l, sizeOf x < 1 + sizeOf nm + sizeOf c + sizeOf xs) →
        List.Forall₂ (HeapValRel h1 h2) l l := by
      intro l hl hsz
      induction l with
      | nil => exact .nil
      | cons a rest ih =>
        have hlt : sizeOf a < 1 + sizeOf nm + sizeOf c + sizeOf xs := hsz a List.mem_cons_self
        exact .cons (HeapValRel.ofPointerFree (hl a List.mem_cons_self))
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (fun x hx => hsz x (List.mem_cons_of_mem _ hx)))
    exact hgo xs (fun x hx => h _ ⟨x, hx, rfl⟩)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
termination_by v => sizeOf v

omit [Field F] [DecidableEq F] in
theorem constant_toValue_pointerFree :
    ∀ (c : Constant F), (c.toValue : SourceValue F).pointerFree = true
  | .field _ => by simp [Constant.toValue, Value.mapAddress, Value.pointerFree]
  | .ptr _ a => Empty.elim a
  | .tuple xs => by
    simp only [Constant.toValue, Value.mapAddress, Value.pointerFree, List.map_map,
      Function.comp_def, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact constant_toValue_pointerFree x
  | .construct nm c xs => by
    simp only [Constant.toValue, Value.mapAddress, Value.pointerFree, List.map_map,
      Function.comp_def, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact constant_toValue_pointerFree x
termination_by c => sizeOf c
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] [DecidableEq F] in
theorem HeapValRel.ofConstant {h1 h2 : Heap F} (c : Constant F) :
    HeapValRel h1 h2 c.toValue c.toValue :=
  HeapValRel.ofPointerFree (constant_toValue_pointerFree c)

omit [Field F] [DecidableEq F] in
theorem pointerFree_of_toConstant?_some :
    ∀ {v : SourceValue F} {c : Constant F}, v.toConstant? = some c → v.pointerFree = true
  | .field _, _, _ => by simp [Value.pointerFree]
  | .ptr _ _, _, h => by simp [Value.toConstant?] at h
  | .tuple xs, c, h => by
    simp only [Value.toConstant?, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨cs, hcs, _⟩ := h
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    have hgo : ∀ {l : List (SourceValue F)} {ds : List (Constant F)},
        l.mapM Value.toConstant? = some ds → ∀ a ∈ l, ∃ d, a.toConstant? = some d := by
      intro l; induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons hd tl ih =>
        intro ds hmp a ha
        simp only [List.mapM_cons, bind, Option.bind] at hmp
        cases h1 : hd.toConstant? with
        | none => rw [h1] at hmp; cases hmp
        | some d1 =>
          rw [h1] at hmp
          cases h2 : tl.mapM Value.toConstant? with
          | none => rw [h2] at hmp; cases hmp
          | some d2 =>
            rcases List.mem_cons.mp ha with rfl | hat
            · exact ⟨d1, h1⟩
            · exact ih h2 a hat
    obtain ⟨d, hd⟩ := hgo hcs x hx
    exact pointerFree_of_toConstant?_some hd
  | .construct nm ct xs, c, h => by
    simp only [Value.toConstant?, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨cs, hcs, _⟩ := h
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    have hgo : ∀ {l : List (SourceValue F)} {ds : List (Constant F)},
        l.mapM Value.toConstant? = some ds → ∀ a ∈ l, ∃ d, a.toConstant? = some d := by
      intro l; induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons hd tl ih =>
        intro ds hmp a ha
        simp only [List.mapM_cons, bind, Option.bind] at hmp
        cases h1 : hd.toConstant? with
        | none => rw [h1] at hmp; cases hmp
        | some d1 =>
          rw [h1] at hmp
          cases h2 : tl.mapM Value.toConstant? with
          | none => rw [h2] at hmp; cases hmp
          | some d2 =>
            rcases List.mem_cons.mp ha with rfl | hat
            · exact ⟨d1, h1⟩
            · exact ih h2 a hat
    obtain ⟨d, hd⟩ := hgo hcs x hx
    exact pointerFree_of_toConstant?_some hd
termination_by v => sizeOf v
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] [DecidableEq F] in
theorem HeapValRel.heapValueEq_of_same_left {h1 h2 : Heap F} {v1 v2 v2' : SourceValue F}
    (hr1 : HeapValRel h1 h2 v1 v2) (hr2 : HeapValRel h1 h2 v1 v2') :
    HeapValueEq h2 v2 v2' :=
  HeapValRel.rec
    (motive_1 := fun a b _ => ∀ c, HeapValRel h1 h2 a c → HeapValueEq h2 b c)
    (motive_2 := fun xs ys _ => ∀ zs, List.Forall₂ (HeapValRel h1 h2) xs zs → List.Forall₂ (HeapValueEq h2) ys zs)
    (fun _ c hc => by cases hc; exact .refl _)
    (fun _ ih c hc => by cases hc with | tuple items' => exact .tuple (ih _ items'))
    (fun _ ih c hc => by cases hc with | construct items' => exact .construct (ih _ items'))
    (fun h1At h2At _ ht2 _ ih c hc => by
      cases hc with
      | ptr h1At' h2At' _ ht2' val' =>
        rw [h1At] at h1At'; injection h1At' with hvEq; subst hvEq
        exact .ptr h2At h2At' ht2 ht2' (ih _ val'))
    (fun zs hzs => by cases hzs; exact .nil)
    (fun _ _ ih1 ih2 zs hzs => by cases hzs with | cons h1' h2' => exact .cons (ih1 _ h1') (ih2 _ h2'))
    hr1 v2' hr2

omit [Field F] [DecidableEq F] in
theorem HeapValRel.heapValueEq {h1 h2 : Heap F} {x1 y1 x2 y2 : SourceValue F}
    (heq : HeapValueEq h1 x1 y1)
    (hx : HeapValRel h1 h2 x1 x2) (hy : HeapValRel h1 h2 y1 y2) :
    HeapValueEq h2 x2 y2 :=
  HeapValueEq.rec
    (motive_1 := fun a b _ => ∀ a' b', HeapValRel h1 h2 a a' → HeapValRel h1 h2 b b' → HeapValueEq h2 a' b')
    (motive_2 := fun xs ys _ => ∀ xs' ys',
      List.Forall₂ (HeapValRel h1 h2) xs xs' → List.Forall₂ (HeapValRel h1 h2) ys ys' →
      List.Forall₂ (HeapValueEq h2) xs' ys')
    (fun _ a' b' ha hb => HeapValRel.heapValueEq_of_same_left ha hb)
    (fun _ ih a' b' ha hb => by
      cases ha with | tuple i1 =>
      cases hb with | tuple i2 =>
      exact .tuple (ih _ _ i1 i2))
    (fun _ ih a' b' ha hb => by
      cases ha with | construct i1 =>
      cases hb with | construct i2 =>
      exact .construct (ih _ _ i1 i2))
    (fun h1a h1b _ _ _ ih a' b' ha hb => by
      cases ha with | ptr h1a' h2a _ hta2 hva =>
      cases hb with | ptr h1b' h2b _ htb2 hvb =>
      rw [h1a] at h1a'; injection h1a' with e1; subst e1
      rw [h1b] at h1b'; injection h1b' with e2; subst e2
      exact .ptr h2a h2b hta2 htb2 (ih _ _ hva hvb))
    (fun xs' ys' h1' h2' => by cases h1'; cases h2'; exact .nil)
    (fun _ _ ih1 ih2 xs' ys' h1' h2' => by
      cases h1' with | cons ha1 ht1 =>
      cases h2' with | cons ha2 ht2 =>
      exact .cons (ih1 _ _ ha1 ha2) (ih2 _ _ ht1 ht2))
    heq x2 y2 hx hy

/-! ### 1.2 Preservation of Representation Relations Under `HeapValRel` -/

omit [DecidableEq F] in
theorem LRep.of_heapValRel {h1 h2 : Heap F} :
    ∀ {ls : List UInt64} {p1 p2 : SourceValue F},
      LRep h1 ls p1 → HeapValRel h1 h2 p1 p2 → LRep h2 ls p2
  | [], _, _, .nil hAt, hrel => by
    cases hrel with
    | ptr h1At h2At _ _ hval =>
      rw [hAt] at h1At; injection h1At with heq; subst heq
      cases hval with
      | construct items =>
        cases items
        exact .nil h2At
  | l :: rest, _, _, .cons hAt hl htl, hrel => by
    cases hrel with
    | ptr h1At h2At _ _ hval =>
      rw [hAt] at h1At; injection h1At with heq; subst heq
      cases hval with
      | construct items =>
        cases items with
        | cons hHd hRest =>
          cases hRest with
          | cons hTl hNil =>
            cases hNil
            have hpf : ∀ {u : UInt64} {v : SourceValue F}, isU64Val u.toNat v → v.pointerFree = true := by
              intro _ _ his; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := his
              simp [Value.pointerFree]
            have hEqHd := hHd.eq_of_pointerFree (hpf ((repU64_iff_isU64Val _ _ _).mp hl))
            rw [← hEqHd] at h2At
            exact .cons h2At ((repU64_iff_isU64Val _ _ _).mpr ((repU64_iff_isU64Val _ _ _).mp hl))
              (LRep.of_heapValRel htl hTl)

omit [DecidableEq F] in
theorem RepLimbs.of_heapValRel {h1 h2 : Heap F} {n : Nat} {p1 p2 : SourceValue F}
    (hr : RepLimbs h1 n p1) (hrel : HeapValRel h1 h2 p1 p2) : RepLimbs h2 n p2 := by
  obtain ⟨ls, hl, hval⟩ := hr
  exact ⟨ls, LRep.of_heapValRel hl hrel, hval⟩

omit [DecidableEq F] in
theorem LRep.heapValRel_self {h : Heap F} :
    ∀ {ls : List UInt64} {p : SourceValue F}, LRep h ls p → HeapValRel h h p p
  | [], _, .nil hAt => .ptr hAt hAt (by simp) (by simp) (.construct .nil)
  | l :: rest, _, .cons hAt hl htl => by
    have hpf : ∀ {u : UInt64} {v : SourceValue F}, isU64Val u.toNat v → v.pointerFree = true := by
      intro _ _ his; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := his
      simp [Value.pointerFree]
    exact .ptr hAt hAt (by simp) (by simp)
      (.construct (.cons (HeapValRel.ofPointerFree (hpf ((repU64_iff_isU64Val _ _ _).mp hl)))
        (.cons (LRep.heapValRel_self htl) .nil)))

omit [DecidableEq F] in
theorem RepLimbs.heapValRel_self {h : Heap F} {n : Nat} {p : SourceValue F}
    (hr : RepLimbs h n p) : HeapValRel h h p p := by
  obtain ⟨ls, hl, _⟩ := hr
  exact LRep.heapValRel_self hl

omit [DecidableEq F] in
theorem ByteStreamRel.of_heapValRel {h1 h2 : Heap F} :
    ∀ {bs : List UInt8} {p1 p2 : SourceValue F},
      ByteStreamRel h1 bs p1 → HeapValRel h1 h2 p1 p2 → ByteStreamRel h2 bs p2
  | [], _, _, .nil hAt, hrel => by
    cases hrel with
    | ptr h1At h2At _ _ hval =>
      rw [hAt] at h1At; injection h1At with heq; subst heq
      cases hval with
      | construct items => cases items; exact .nil h2At
  | b :: rest, _, _, .cons hAt hb htl, hrel => by
    cases hrel with
    | ptr h1At h2At _ _ hval =>
      rw [hAt] at h1At; injection h1At with heq; subst heq
      cases hval with
      | construct items =>
        cases items with
        | cons hHd hRest =>
          cases hRest with
          | cons hTl hNil =>
            cases hNil
            rw [hb] at hHd
            cases hHd
            exact .cons h2At rfl (ByteStreamRel.of_heapValRel htl hTl)

omit [DecidableEq F] in
theorem DataByteListRel.of_heapValRel {en nilC consC : String} {h1 h2 : Heap F} :
    ∀ {bs : List UInt8} {v1 v2 : SourceValue F},
      DataByteListRel en nilC consC h1 bs v1 → HeapValRel h1 h2 v1 v2 →
      DataByteListRel en nilC consC h2 bs v2
  | [], _, _, .nil, hrel => by
    cases hrel with | construct items => cases items; exact .nil
  | b :: rest, _, _, .cons hAt htl, hrel => by
    cases hrel with
    | construct items =>
      cases items with
      | cons hHd hRest =>
        cases hRest with
        | cons hTl hNil =>
          cases hNil; cases hHd
          cases hTl with
          | ptr h1At h2At _ _ hval =>
            rw [hAt] at h1At; injection h1At with heq; subst heq
            exact .cons h2At (DataByteListRel.of_heapValRel htl hval)

omit [DecidableEq F] in
theorem BytesRep.of_heapValRel {be : String} {h1 h2 : Heap F} :
    ∀ {bs : List UInt8} {v1 v2 : SourceValue F},
      BytesRep be h1 bs v1 → HeapValRel h1 h2 v1 v2 → BytesRep be h2 bs v2
  | [], _, _, .nil, hrel => by
    cases hrel with | construct items => cases items; exact .nil
  | b :: rest, _, _, .cons hAt htl, hrel => by
    cases hrel with
    | construct items =>
      cases items with
      | cons hHd hRest =>
        cases hRest with
        | cons hTl hNil =>
          cases hNil; cases hHd
          cases hTl with
          | ptr h1At h2At _ _ hval =>
            rw [hAt] at h1At; injection h1At with heq; subst heq
            exact .cons h2At (BytesRep.of_heapValRel htl hval)

omit [DecidableEq F] in
mutual

theorem VR.of_heapValRel {P : Program} {e be : String} {h1 h2 : Heap F} :
    ∀ {v : Fir.Val} {w1 w2 : SourceValue F},
      VR P e be h1 v w1 → HeapValRel h1 h2 w1 w2 → VR P e be h2 v w2
  | _, _, _, .nat small, hrel => by
    cases hrel with | construct items =>
    cases items with | cons h1' hNil => cases h1'; cases hNil; exact .nat small
  | _, _, _, .erased, hrel => by
    cases hrel with | construct items => cases items; exact .erased
  | _, _, _, .str hbytes, hrel => by
    cases hrel with | construct items =>
    cases items with | cons h1' hNil => cases hNil; exact .str (BytesRep.of_heapValRel hbytes h1')
  | _, _, _, .ctor atIdx keyEq arityEq fields, hrel => by
    cases hrel with | construct items =>
    exact .ctor atIdx keyEq arityEq (VRs.of_heapValRel fields items)

theorem VRs.of_heapValRel {P : Program} {e be : String} {h1 h2 : Heap F} :
    ∀ {vs : List Fir.Val} {ps1 ps2 : List (SourceValue F)},
      VRs P e be h1 vs ps1 → List.Forall₂ (HeapValRel h1 h2) ps1 ps2 → VRs P e be h2 vs ps2
  | [], [], _, .nil, hrel => by cases hrel; exact .nil
  | _ :: _, _ :: _, _, .cons hAt hd tl, hrel => by
    cases hrel with
    | cons hHd hTl =>
      cases hHd with
      | ptr h1At h2At _ _ hval =>
        rw [hAt] at h1At; injection h1At with heq; subst heq
        exact .cons h2At (VR.of_heapValRel hd hval) (VRs.of_heapValRel tl hTl)

end

omit [DecidableEq F] in
mutual

theorem TVR.of_heapValRel {P : Program} {cert : ShapeCert} {feat : Features} {h1 h2 : Heap F} :
    ∀ {r : Rep} {v : Fir.Val} {w1 w2 : SourceValue F},
      TVR P cert feat h1 r v w1 → HeapValRel h1 h2 w1 w2 → TVR P cert feat h2 r v w2
  | _, _, _, _, .irr, hrel => by
    cases hrel with | tuple items => cases items; exact .irr
  | _, _, _, _, .nat hs, hrel => by cases hrel; exact .nat hs
  | _, _, _, _, .w8 hs, hrel => by cases hrel; exact .w8 hs
  | _, _, _, _, .w16 hs, hrel => by cases hrel; exact .w16 hs
  | _, _, _, _, .w32 hw, hrel => by
    have hpf : ∀ {n : Nat} {w : SourceValue F}, isU32Val n w → w.pointerFree = true := by
      intro _ _ h; obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h; simp [Value.pointerFree]
    rw [← hrel.eq_of_pointerFree (hpf hw)]; exact .w32 hw
  | _, _, _, _, .w64 hw, hrel => by
    have hpf : ∀ {n : Nat} {w : SourceValue F}, isU64Val n w → w.pointerFree = true := by
      intro _ _ h; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
      simp [Value.pointerFree]
    rw [← hrel.eq_of_pointerFree (hpf hw)]; exact .w64 hw
  | _, _, _, _, .enumVal he hm hi hk ha, hrel => by
    cases hrel with | construct items => cases items; exact .enumVal he hm hi hk ha
  | _, _, _, _, .dataVal hnp hd hc hi hk ha hl flds, hrel => by
    cases hrel with | construct items =>
    exact .dataVal hnp hd hc hi hk ha hl (TVRDataFields.of_heapValRel flds items)
  | _, _, _, _, .dataPtrVal hp hAt hd hc hi hk ha hl flds, hrel => by
    cases hrel with
    | ptr h1At h2At _ _ hval =>
      rw [hAt] at h1At; injection h1At with heq; subst heq
      cases hval with
      | construct items =>
        exact .dataPtrVal hp h2At hd hc hi hk ha hl (TVRDataFields.of_heapValRel flds items)
  | _, _, _, _, .obj hvr, hrel => .obj (VR.of_heapValRel hvr hrel)

theorem TVRDataFields.of_heapValRel {P : Program} {cert : ShapeCert} {feat : Features}
    {h1 h2 : Heap F} :
    ∀ {owner : Nat} {fl : List Shape} {vs : List Fir.Val} {ws1 ws2 : List (SourceValue F)},
      TVRDataFields P cert feat h1 owner fl vs ws1 →
      List.Forall₂ (HeapValRel h1 h2) ws1 ws2 →
      TVRDataFields P cert feat h2 owner fl vs ws2
  | _, [], [], [], _, .nil, hrel => by cases hrel; exact .nil
  | _, _ :: _, _ :: _, _ :: _, _, .consInline hnp hd tl, hrel => by
    cases hrel with
    | cons hHd hTl =>
      exact .consInline hnp (TVR.of_heapValRel hd hHd) (TVRDataFields.of_heapValRel tl hTl)
  | _, _ :: _, _ :: _, _ :: _, _, .consPtr hp hAt hd tl, hrel => by
    cases hrel with
    | cons hHd hTl =>
      cases hHd with
      | ptr h1At h2At _ ht2 hval =>
        rw [hAt] at h1At; injection h1At with heq; subst heq
        rw [← ht2]
        exact .consPtr hp h2At (TVR.of_heapValRel hd hval) (TVRDataFields.of_heapValRel tl hTl)

end

omit [DecidableEq F] in
mutual

theorem BVR.of_heapValRel {P : Program} {e be : String} {h1 h2 : Heap F} :
    ∀ {v : Fir.Val} {w1 w2 : SourceValue F},
      BVR P e be h1 v w1 → HeapValRel h1 h2 w1 w2 → BVR P e be h2 v w2
  | _, _, _, .nat small, hrel => by
    cases hrel with | construct items =>
    cases items with | cons h1' hNil => cases h1'; cases hNil; exact .nat small
  | _, _, _, .natBig hp, hrel => by
    cases hrel with | construct items =>
    cases items with | cons h1' hNil => cases hNil; exact .natBig (RepLimbs.of_heapValRel hp h1')
  | _, _, _, .erased, hrel => by
    cases hrel with | construct items => cases items; exact .erased
  | _, _, _, .str hbytes, hrel => by
    cases hrel with | construct items =>
    cases items with | cons h1' hNil => cases hNil; exact .str (BytesRep.of_heapValRel hbytes h1')
  | _, _, _, .ctor atIdx keyEq arityEq fields, hrel => by
    cases hrel with | construct items =>
    exact .ctor atIdx keyEq arityEq (BVRs.of_heapValRel fields items)

theorem BVRs.of_heapValRel {P : Program} {e be : String} {h1 h2 : Heap F} :
    ∀ {vs : List Fir.Val} {ps1 ps2 : List (SourceValue F)},
      BVRs P e be h1 vs ps1 → List.Forall₂ (HeapValRel h1 h2) ps1 ps2 → BVRs P e be h2 vs ps2
  | [], [], _, .nil, hrel => by cases hrel; exact .nil
  | _ :: _, _ :: _, _, .cons hAt hd tl, hrel => by
    cases hrel with
    | cons hHd hTl =>
      cases hHd with
      | ptr h1At h2At _ _ hval =>
        rw [hAt] at h1At; injection h1At with heq; subst heq
        exact .cons h2At (BVR.of_heapValRel hd hval) (BVRs.of_heapValRel tl hTl)

end

omit [DecidableEq F] in
mutual

theorem BTVR.of_heapValRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h1 h2 : Heap F} :
    ∀ {r : BigRep} {v : Fir.Val} {w1 w2 : SourceValue F},
      BTVR P cert plan fast h1 r v w1 → HeapValRel h1 h2 w1 w2 → BTVR P cert plan fast h2 r v w2
  | _, _, _, _, .bigNat hp, hrel => .bigNat (RepLimbs.of_heapValRel hp hrel)
  | _, _, _, _, .irr, hrel => by
    cases hrel with | tuple items => cases items; exact .irr
  | _, _, _, _, .nat hs, hrel => by cases hrel; exact .nat hs
  | _, _, _, _, .w8 hs, hrel => by cases hrel; exact .w8 hs
  | _, _, _, _, .w16 hs, hrel => by cases hrel; exact .w16 hs
  | _, _, _, _, .w32 hw, hrel => by
    have hpf : ∀ {n : Nat} {w : SourceValue F}, isU32Val n w → w.pointerFree = true := by
      intro _ _ h; obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h; simp [Value.pointerFree]
    rw [← hrel.eq_of_pointerFree (hpf hw)]; exact .w32 hw
  | _, _, _, _, .w64 hw, hrel => by
    have hpf : ∀ {n : Nat} {w : SourceValue F}, isU64Val n w → w.pointerFree = true := by
      intro _ _ h; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
      simp [Value.pointerFree]
    rw [← hrel.eq_of_pointerFree (hpf hw)]; exact .w64 hw
  | _, _, _, _, .enumVal he hm hi hk ha, hrel => by
    cases hrel with | construct items => cases items; exact .enumVal he hm hi hk ha
  | _, _, _, _, .dataVal hnp hd hc hi hk ha hl flds, hrel => by
    cases hrel with | construct items =>
    exact .dataVal hnp hd hc hi hk ha hl (BTVRDataFields.of_heapValRel flds items)
  | _, _, _, _, .dataPtrVal hp hAt hd hc hi hk ha hl flds, hrel => by
    cases hrel with
    | ptr h1At h2At _ _ hval =>
      rw [hAt] at h1At; injection h1At with heq; subst heq
      cases hval with
      | construct items =>
        exact .dataPtrVal hp h2At hd hc hi hk ha hl (BTVRDataFields.of_heapValRel flds items)
  | _, _, _, _, .obj hbvr, hrel => .obj (BVR.of_heapValRel hbvr hrel)

theorem BTVRDataFields.of_heapValRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h1 h2 : Heap F} :
    ∀ {owner ci fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws1 ws2 : List (SourceValue F)},
      BTVRDataFields P cert plan fast h1 owner ci fi fl vs ws1 →
      List.Forall₂ (HeapValRel h1 h2) ws1 ws2 →
      BTVRDataFields P cert plan fast h2 owner ci fi fl vs ws2
  | _, _, _, [], [], [], _, .nil, hrel => by cases hrel; exact .nil
  | _, _, _, _ :: _, _ :: _, _ :: _, _, .consInline hnp hd tl, hrel => by
    cases hrel with
    | cons hHd hTl =>
      exact .consInline hnp (BTVR.of_heapValRel hd hHd) (BTVRDataFields.of_heapValRel tl hTl)
  | _, _, _, _ :: _, _ :: _, _ :: _, _, .consPtr hp hAt hd tl, hrel => by
    cases hrel with
    | cons hHd hTl =>
      cases hHd with
      | ptr h1At h2At _ ht2 hval =>
        rw [hAt] at h1At; injection h1At with heq; subst heq
        rw [← ht2]
        exact .consPtr hp h2At (BTVR.of_heapValRel hd hval) (BTVRDataFields.of_heapValRel tl hTl)

end

omit [DecidableEq F] in
theorem BigLimbEntryArgs.heapValRel_self {h : Heap F}
    {rs : List BigRep} {ns : List Nat} {ws : List (SourceValue F)}
    (ha : BigLimbEntryArgs h rs ns ws) :
    List.Forall₂ (HeapValRel h h) ws ws := by
  induction ha with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons ?_ ih
    cases hd with
    | bigNat hp => exact RepLimbs.heapValRel_self hp
    | w64 hw =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
      exact HeapValRel.ofPointerFree (by simp [Value.pointerFree])
    | w32 hw =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
      exact HeapValRel.ofPointerFree (by simp [Value.pointerFree])
    | field _ _ _ _ => exact .field _

/-! ### 1.3 `WorldFwdSub`, `BoundFnFwdSpec`, and Pattern/Operation Transport -/

/-- Forward simulation contract for a single bound precompile function `nm ∈ boundNames`:
any `EvalFn` execution of `nm` in `wOrig` on `HeapValRel`-related arguments constructively
evaluates (`EvalFnN`) in `wRun`, extending `h2` monotonically and preserving `HeapValRel`
(and hence `BTVR`, `TVR`, `RepLimbs`, `ByteStreamRel`). -/
def BoundFnFwdSpec (wOrig wRun : World F) (nm : String) : Prop :=
  ∀ (args1 args2 : List (SourceValue F)) (h1 h1' h2 : Heap F) (r1 : SourceValue F),
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    EvalFn wOrig nm args1 h1 r1 h1' →
    ∃ (d2 : Nat) (r2 : SourceValue F) (h2' : Heap F),
      Heap.Extends h2 h2' ∧
      HeapValRel h1' h2' r1 r2 ∧
      EvalFnN wRun d2 nm args2 h2 r2 h2'

/-- A runtime symbol `nm` targets a bound function in `boundNames` if either `nm ∈ boundNames`
directly or `Instance.ofSymbol nm` decodes to a generic/JSON instance whose base name lies in
`boundNames`. -/
def isBoundSymbol (boundNames : List String) (nm : String) : Bool :=
  (nm ∈ boundNames) ||
  match Instance.ofSymbol nm with
  | .ok inst => inst.name ∈ boundNames
  | .error _ => false

theorem isBoundSymbol_nil (nm : String) : isBoundSymbol [] nm = false := by
  unfold isBoundSymbol
  cases Instance.ofSymbol nm <;> simp

theorem not_mem_of_isBoundSymbol_false {boundNames : List String} {nm : String}
    (h : isBoundSymbol boundNames nm = false) : nm ∉ boundNames := by
  unfold isBoundSymbol at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h.1

theorem inst_not_mem_of_isBoundSymbol_false {boundNames : List String} {nm : String}
    {inst : Instance} (h : isBoundSymbol boundNames nm = false)
    (hof : Instance.ofSymbol nm = .ok inst) : inst.name ∉ boundNames := by
  unfold isBoundSymbol at h
  rw [hof] at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h.2

/-- Forward world-subsumption relation `WorldFwdSub wOrig wRun boundNames`:
1. Hint typing, global constant declarations, and constant traversal depth in `wOrig` are
   preserved monotonically into `wRun`.
2. Every non-bound callable (`isBoundSymbol boundNames nm = false`: unbound `Prog::*` functions,
   library functions, and precommitted lookup maps) prepares identically in `wRun` (both verbatim
   and up to `HeapValRel`).
3. Every bound callable (`isBoundSymbol boundNames nm = true`) satisfies `BoundFnFwdSpec wOrig wRun nm`. -/
structure WorldFwdSub (wOrig wRun : World F) (boundNames : List String) : Prop where
  typed_mono : ∀ t c, wOrig.typed t c = true → wRun.typed t c = true
  constant_mono : ∀ nm t pat, wOrig.constant nm t = .ok pat → wRun.constant nm t = .ok pat
  constDepth_le : wOrig.constDepth ≤ wRun.constDepth
  prepare_unbound : ∀ nm args types locals body,
    isBoundSymbol boundNames nm = false →
    wOrig.prepare nm args = .ok (types, locals, body) →
    wRun.prepare nm args = .ok (types, locals, body)
  prepare_unbound_rel : ∀ nm h1 h2 args1 args2 types locals1 body,
    isBoundSymbol boundNames nm = false →
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    wOrig.prepare nm args1 = .ok (types, locals1, body) →
    ∃ locals2,
      EnvRel h1 h2 locals1 locals2 ∧
      wRun.prepare nm args2 = .ok (types, locals2, body)
  boundSpec : ∀ nm, isBoundSymbol boundNames nm = true → BoundFnFwdSpec wOrig wRun nm

/-- Restrict a world `w` by forbidding calls to functions targeting `excluded` (a derivation in
`restrictWorld w excluded` is by construction an unbound-only derivation never invoking `excluded`). -/
def restrictWorld (w : World F) (excluded : List String) : World F where
  prepare nm args :=
    if isBoundSymbol excluded nm then .error (.unknownFunction nm) else w.prepare nm args
  typed := w.typed
  constant := w.constant
  constDepth := w.constDepth

omit [Field F] [DecidableEq F] in
theorem restrictWorld_nil (w : World F) : restrictWorld w [] = w := by
  cases w
  simp [restrictWorld, isBoundSymbol_nil]

/-! #### Auxiliary Lemmas for Unbound & Relational Pattern/Operation Transport -/

omit [Field F] [DecidableEq F] in
private theorem matchListWith_mono {α : Type}
    {f1 f2 : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a v o, f1 a v = .ok o → f2 a v = .ok o) :
    ∀ {ps : List α} {vs : List (SourceValue F)} {o : Option (Environment F Nat)},
      matchListWith f1 ps vs = .ok o → matchListWith f2 ps vs = .ok o
  | [], [], _, h => h
  | [], _ :: _, _, h => h
  | _ :: _, [], _, h => h
  | p :: ps, v :: vs, o, h => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at h ⊢
    cases h1 : f1 p v with
    | error e => rw [h1] at h; cases h
    | ok o1 =>
      rw [h1] at h; rw [hf p v o1 h1]
      cases o1 with
      | none => exact h
      | some b1 =>
        dsimp only at h ⊢
        cases h2 : matchListWith f1 ps vs with
        | error e => rw [h2] at h; cases h
        | ok o2 =>
          rw [h2] at h; rw [matchListWith_mono hf h2]
          exact h

omit [Field F] in
private theorem matchPatternWith_mono
    {c1 c2 : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    (hc : ∀ nm t p, c1 nm t = .ok p → c2 nm t = .ok p) :
    ∀ {d1 d2 : Nat} {types : Types} {heap : Heap F}
      {pat : Aiur.Generic.Pattern F} {v : SourceValue F}
      {o : Option (Environment F Nat)},
      d1 ≤ d2 →
      matchPatternWith c1 d1 types heap pat v = .ok o →
      matchPatternWith c2 d2 types heap pat v = .ok o
  | d1, d2, types, heap, .literal x, v, o, _, h => by
    simpa [matchPatternWith] using h
  | d1, d2, types, heap, .wildcard, v, o, _, h => by
    simpa [matchPatternWith] using h
  | d1, d2, types, heap, .bind nm, v, o, _, h => by
    simpa [matchPatternWith] using h
  | d1, d2, types, heap, .global nm ann, v, o, hd, h => by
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
            rw [hlu] at h; rw [hc nm (ty.subst types) body hlu]
            exact matchPatternWith_mono hc (Nat.le_of_succ_le_succ hd) h
  | d1, d2, types, heap, .orElse left right layout, v, o, hd, h => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at h ⊢
    cases hl : matchPatternWith c1 d1 types heap left v with
    | error e => rw [hl] at h; cases h
    | ok ol =>
      rw [hl] at h; rw [matchPatternWith_mono hc hd hl]
      cases ol with
      | some bs => exact h
      | none =>
        dsimp only at h ⊢
        cases hr : matchPatternWith c1 d1 types heap right v with
        | error e => rw [hr] at h; cases h
        | ok or' =>
          rw [hr] at h; rw [matchPatternWith_mono hc hd hr]
          exact h
  | d1, d2, types, heap, .load pat, v, o, hd, h => by
    simp only [matchPatternWith, bind, Except.bind] at h ⊢
    cases hld : loadValue heap v with
    | error e => rw [hld] at h; cases h
    | ok u =>
      rw [hld] at h; dsimp only at h ⊢
      exact matchPatternWith_mono hc hd h
  | d1, d2, types, heap, .tuple ps, v, o, hd, h => by
    cases v with
    | tuple vs =>
      simp only [matchPatternWith] at h ⊢
      by_cases hlen : (ps.length != vs.length) = true
      · simp only [hlen, ↓reduceIte] at h ⊢; exact h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_mono (fun a val o' ha => matchPatternWith_mono hc hd ha) h
    | field _ | ptr _ _ | construct _ _ _ => simpa [matchPatternWith] using h
  | d1, d2, types, heap, .array ps, v, o, hd, h => by
    cases v with
    | tuple vs =>
      simp only [matchPatternWith] at h ⊢
      by_cases hlen : (ps.length != vs.length) = true
      · simp only [hlen, ↓reduceIte] at h ⊢; exact h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_mono (fun a val o' ha => matchPatternWith_mono hc hd ha) h
    | field _ | ptr _ _ | construct _ _ _ => simpa [matchPatternWith] using h
  | d1, d2, types, heap, .repeat pat n, v, o, hd, h => by
    cases v with
    | tuple vs =>
      simp only [matchPatternWith] at h ⊢
      by_cases hlen : (vs.length != n) = true
      · simp only [hlen, ↓reduceIte] at h ⊢; exact h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_mono (fun _ val o' ha => matchPatternWith_mono hc hd ha) h
    | field _ | ptr _ _ | construct _ _ _ => simpa [matchPatternWith] using h
  | d1, d2, types, heap, .record head ps, v, o, hd, h => by
    cases v with
    | construct nm ct vs =>
      simp only [matchPatternWith] at h ⊢
      by_cases h1 : (nm != constructorName types head.type || ct != structConstructor) = true
      · simp only [h1, ↓reduceIte] at h ⊢; exact h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : ((head.order (ps.attach.map some) none).length != vs.length) = true
        · simp only [h2, ↓reduceIte] at h ⊢; exact h
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine matchListWith_mono ?_ h
          intro child val o' ha
          cases child with
          | none => exact ha
          | some sub => exact matchPatternWith_mono hc hd ha
    | field _ | ptr _ _ | tuple _ => simpa [matchPatternWith] using h
  | d1, d2, types, heap, .construct t c ps, v, o, hd, h => by
    cases v with
    | construct nm ct vs =>
      simp only [matchPatternWith] at h ⊢
      by_cases h1 : (nm != constructorName types t || ct != c || ps.length != vs.length) = true
      · simp only [h1, ↓reduceIte] at h ⊢; exact h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_mono (fun a val o' ha => matchPatternWith_mono hc hd ha) h
    | field _ | ptr _ _ | tuple _ => simpa [matchPatternWith] using h
  | d1, d2, types, heap, .constructAs params t c ps, v, o, hd, h => by
    cases v with
    | construct nm ct vs =>
      simp only [matchPatternWith] at h ⊢
      by_cases h1 : (nm != constructorName types t || ct != c || ps.length != vs.length) = true
      · simp only [h1, ↓reduceIte] at h ⊢; exact h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_mono (fun a val o' ha => matchPatternWith_mono hc hd ha) h
    | field _ | ptr _ _ | tuple _ => simpa [matchPatternWith] using h
termination_by d1 _ _ _ pat _ _ => (d1, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  all_goals try have := List.sizeOf_lt_of_mem a.property
  all_goals try have := List.sizeOf_lt_of_mem sub.property
  all_goals omega

omit [Field F] in
private theorem selectArm_mono {w1 w2 : World F}
    (hc : ∀ nm t p, w1.constant nm t = .ok p → w2.constant nm t = .ok p)
    (hd : w1.constDepth ≤ w2.constDepth)
    {types : Types} {heap : Heap F} {v : SourceValue F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {o : Option (Environment F Nat × Aiur.Generic.Expr F)}
    (hs : SourceSemantics.selectArm w1 types heap v arms = .ok o) :
    SourceSemantics.selectArm w2 types heap v arms = .ok o := by
  induction arms with
  | nil => exact hs
  | cons arm rest ih =>
    rcases arm with ⟨pat, body⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure] at hs ⊢
    cases hm : w1.matchPattern types heap pat v with
    | error e => rw [hm] at hs; cases hs
    | ok om =>
      rw [hm] at hs
      have hm2 : w2.matchPattern types heap pat v = .ok om :=
        matchPatternWith_mono hc hd hm
      rw [hm2]
      cases om with
      | some bs => exact hs
      | none => exact ih hs

/-! ### 1.4 Exact Unbound-Only Forward Transport (`evalExprN_worldFwdSub_unbound`, `evalFnN_worldFwdSub_unbound`) -/

mutual

/-- **Exact Unbound Expression Transport (`evalExprN_worldFwdSub_unbound`)**:
any `EvalExprN` derivation avoiding `boundNames` (`restrictWorld wOrig boundNames`) transports
into `wRun` with the **EXACT same depth `d`, exact same result `r`, and exact same heap `h'`**! -/
theorem evalExprN_worldFwdSub_unbound {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F},
      EvalExprN (restrictWorld wOrig boundNames) d types locals e h r h' →
      EvalExprN wRun d types locals e h r h'
  | _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, .var hf => .var hf
  | _, _, _, _, _, _, _, .global hlu hi hv =>
    .global (sub.constant_mono _ _ _ hlu) hi (evalExprN_worldFwdSub_unbound sub hv)
  | _, _, _, _, _, _, _, .tuple xs => .tuple (evalArgsN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, .array xs => .array (evalArgsN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, .repeat x => .repeat (evalExprN_worldFwdSub_unbound sub x)
  | _, _, _, _, _, _, _, .index x hp => .index (evalExprN_worldFwdSub_unbound sub x) hp
  | _, _, _, _, _, _, _, .slice x hs => .slice (evalExprN_worldFwdSub_unbound sub x) hs
  | _, _, _, _, _, _, _, .builtin xs ha => .builtin (evalArgsN_worldFwdSub_unbound sub xs) ha
  | _, _, _, _, _, _, _, .update xs hu => .update (evalArgsN_worldFwdSub_unbound sub xs) hu
  | _, _, _, _, _, _, _, .record xs => .record (evalArgsN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, .member x hm => .member (evalExprN_worldFwdSub_unbound sub x) hm
  | _, _, _, _, _, _, _, .construct xs => .construct (evalArgsN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, .constructAs xs => .constructAs (evalArgsN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, .project x hp => .project (evalExprN_worldFwdSub_unbound sub x) hp
  | _, _, _, _, _, _, _, .letValue hv hm hb =>
    .letValue (evalExprN_worldFwdSub_unbound sub hv)
      (matchPatternWith_mono sub.constant_mono sub.constDepth_le hm)
      (evalExprN_worldFwdSub_unbound sub hb)
  | _, _, _, _, _, _, _, .store hv => .store (evalExprN_worldFwdSub_unbound sub hv)
  | _, _, _, _, _, _, _, .load hv hl => .load (evalExprN_worldFwdSub_unbound sub hv) hl
  | _, _, _, _, _, _, _, .hint hk ht =>
    .hint (evalExprN_worldFwdSub_unbound sub hk) (sub.typed_mono _ _ ht)
  | _, _, _, _, _, _, _, .neg hv hop => .neg (evalExprN_worldFwdSub_unbound sub hv) hop
  | _, _, _, _, _, _, _, .binary hl hr hop =>
    .binary (evalExprN_worldFwdSub_unbound sub hl) (evalExprN_worldFwdSub_unbound sub hr) hop
  | _, _, _, _, _, _, _, .call hlt hargs hcal =>
    .call hlt (evalArgsN_worldFwdSub_unbound sub hargs) (evalFnN_worldFwdSub_unbound sub hcal)
  | _, _, _, _, _, _, _, .matchValue hv hs hb =>
    .matchValue (evalExprN_worldFwdSub_unbound sub hv)
      (selectArm_mono (w1 := restrictWorld wOrig boundNames) sub.constant_mono sub.constDepth_le hs)
      (evalExprN_worldFwdSub_unbound sub hb)
  | _, _, _, _, _, _, _, .block hb => .block (evalExprN_worldFwdSub_unbound sub hb)
  | _, _, _, _, _, _, _, .blockExit hb => .blockExit (evalExitN_worldFwdSub_unbound sub hb)

theorem evalArgsN_worldFwdSub_unbound {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN (restrictWorld wOrig boundNames) d types locals es h vs h' →
      EvalArgsN wRun d types locals es h vs h'
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hd tl =>
    .cons (evalExprN_worldFwdSub_unbound sub hd) (evalArgsN_worldFwdSub_unbound sub tl)

/-- **Exact Unbound Function Transport (`evalFnN_worldFwdSub_unbound`)**:
any `EvalFnN` derivation avoiding `boundNames` transports into `wRun` with the
**EXACT same depth `d`, exact same result `r`, and exact same heap `h'`**! -/
theorem evalFnN_worldFwdSub_unbound {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) :
    ∀ {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      EvalFnN (restrictWorld wOrig boundNames) d nm args h r h' →
      EvalFnN wRun d nm args h r h'
  | _, nm, _, _, _, _, .intro hp hb => by
    simp only [restrictWorld] at hp
    cases hmem : isBoundSymbol boundNames nm with
    | true => simp [hmem] at hp
    | false =>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hp
      exact .intro (sub.prepare_unbound nm _ _ _ _ hmem hp) (evalExprN_worldFwdSub_unbound sub hb)
  | _, nm, _, _, _, _, .returned hp hb => by
    simp only [restrictWorld] at hp
    cases hmem : isBoundSymbol boundNames nm with
    | true => simp [hmem] at hp
    | false =>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hp
      exact .returned (sub.prepare_unbound nm _ _ _ _ hmem hp) (evalExitN_worldFwdSub_unbound sub hb)

theorem evalExitN_worldFwdSub_unbound {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalExitN (restrictWorld wOrig boundNames) d types locals e h t r h' →
      EvalExitN wRun d types locals e h t r h'
  | _, _, _, _, _, _, _, _, .exit v => .exit (evalExprN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .exitPayload v => .exitPayload (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromBlock hd b => .fromBlock hd (evalExitN_worldFwdSub_unbound sub b)
  | _, _, _, _, _, _, _, _, .fromGlobal hlu hi v =>
    .fromGlobal (sub.constant_mono _ _ _ hlu) hi (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromTuple xs => .fromTuple (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromArray xs => .fromArray (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromRepeat v => .fromRepeat (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromIndex v => .fromIndex (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromSlice v => .fromSlice (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromBuiltin xs => .fromBuiltin (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromUpdate xs => .fromUpdate (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromRecord xs => .fromRecord (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromMember v => .fromMember (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromConstruct xs => .fromConstruct (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromConstructAs xs => .fromConstructAs (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromProject v => .fromProject (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromLetValue v => .fromLetValue (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .letBody hv hm hb =>
    .letBody (evalExprN_worldFwdSub_unbound sub hv)
      (matchPatternWith_mono sub.constant_mono sub.constDepth_le hm)
      (evalExitN_worldFwdSub_unbound sub hb)
  | _, _, _, _, _, _, _, _, .fromStore v => .fromStore (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromLoad v => .fromLoad (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromHint v => .fromHint (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .fromNeg v => .fromNeg (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .binaryLeft v => .binaryLeft (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .binaryRight hl hr =>
    .binaryRight (evalExprN_worldFwdSub_unbound sub hl) (evalExitN_worldFwdSub_unbound sub hr)
  | _, _, _, _, _, _, _, _, .fromCall xs => .fromCall (evalArgsExitN_worldFwdSub_unbound sub xs)
  | _, _, _, _, _, _, _, _, .fromMatchValue v => .fromMatchValue (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .matchBody hv hs hb =>
    .matchBody (evalExprN_worldFwdSub_unbound sub hv)
      (selectArm_mono (w1 := restrictWorld wOrig boundNames) sub.constant_mono sub.constDepth_le hs)
      (evalExitN_worldFwdSub_unbound sub hb)

theorem evalArgsExitN_worldFwdSub_unbound {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalArgsExitN (restrictWorld wOrig boundNames) d types locals es h t r h' →
      EvalArgsExitN wRun d types locals es h t r h'
  | _, _, _, _, _, _, _, _, .head v => .head (evalExitN_worldFwdSub_unbound sub v)
  | _, _, _, _, _, _, _, _, .tail hd tl =>
    .tail (evalExprN_worldFwdSub_unbound sub hd) (evalArgsExitN_worldFwdSub_unbound sub tl)

end

/-- Direct corollary for `boundNames = []`: EVERY `EvalFnN` derivation in `wOrig` transports
verbatim into `wRun` with the exact same depth `d`, result `r`, and heap `h'`. -/
theorem evalFnN_worldFwdSub_nil {wOrig wRun : World F} (sub : WorldFwdSub wOrig wRun [])
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wOrig d nm args h r h') :
    EvalFnN wRun d nm args h r h' :=
  evalFnN_worldFwdSub_unbound sub (by rwa [restrictWorld_nil])

/-! ### 1.5 General Bound + Unbound Forward Transport (`evalExprN_worldFwdSub_rel`, `evalFnN_worldFwdSub_rel`) -/

omit [Field F] [DecidableEq F] in
private theorem loadValue_rel {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) (hld : loadValue h1 v1 = .ok r1) :
    ∃ r2, loadValue h2 v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hr with
  | field _ | tuple _ | construct _ => simp [loadValue, throw, throwThe, MonadExceptOf.throw] at hld
  | ptr h1At h2At ht1 ht2 hval =>
    simp only [loadValue, h1At, ht1, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at hld
    subst hld
    refine ⟨_, ?_, hval⟩
    simp [loadValue, h2At, ht2]

omit [Field F] [DecidableEq F] in
private theorem reorderBindings_rel {h1 h2 : Heap F}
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
      have hlenEq : bs1.length = bs2.length := hbs.length_eq
      have hlt : idx < bs1.length := (List.getElem?_eq_some_iff.mp hget1).1
      have hlt2 : idx < bs2.length := hlenEq ▸ hlt
      have hget2 : bs2[idx]? = some bs2[idx] := List.getElem?_eq_getElem hlt2
      have hpair := (List.forall₂_iff_get.mp hbs).2 idx hlt hlt2
      simp only [List.get_eq_getElem] at hpair
      have hp1Eq : bs1[idx] = p1 := (List.getElem?_eq_some_iff.mp hget1).2
      rw [hp1Eq] at hpair
      rw [hget2]; dsimp only
      cases hrec : reorderBindings nms idxs bs1 with
      | none => rw [hrec] at h; cases h
      | some rest1 =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨rest2, hrec2, hrelRest⟩ := reorderBindings_rel hbs hrec
        rw [hrec2]
        exact ⟨(nm, bs2[idx].2) :: rest2, rfl, .cons ⟨rfl, hpair.2⟩ hrelRest⟩

omit [Field F] [DecidableEq F] in
private theorem recordHead_order_rel {α : Type} {R : α → α → Prop}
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
private theorem matchListWith_rel {α : Type} {h1 h2 : Heap F}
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
      | none =>
        simp only [Except.ok.injEq] at h; subst h
        simp [hstep]
      | some b1 =>
        obtain ⟨b2, hm2, hrelB⟩ := hstep
        rw [hm2]
        dsimp only at h ⊢
        cases hrest1 : matchListWith f1 ps vs1 with
        | error e => rw [hrest1] at h; cases h
        | ok or1 =>
          rw [hrest1] at h
          have hstepR := matchListWith_rel hf htl hrest1
          cases or1 with
          | none =>
            simp only [Except.ok.injEq] at h; subst h
            simp [hstepR]
          | some r1 =>
            obtain ⟨r2, hrest2, hrelR⟩ := hstepR
            simp only [Except.ok.injEq] at h; subst h
            exact ⟨b2 ++ r2, by simp [hrest2], EnvRel.append hrelB hrelR⟩

omit [Field F] in
private theorem matchPatternWith_rel
    {c1 c2 : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    (hc : ∀ nm t p, c1 nm t = .ok p → c2 nm t = .ok p) {h1 h2 : Heap F} :
    ∀ {d1 d2 : Nat} {types : Types}
      {pat : Aiur.Generic.Pattern F} {v1 v2 : SourceValue F}
      {o1 : Option (Environment F Nat)},
      d1 ≤ d2 → HeapValRel h1 h2 v1 v2 →
      matchPatternWith c1 d1 types h1 pat v1 = .ok o1 →
      match o1 with
      | none => matchPatternWith c2 d2 types h2 pat v2 = .ok none
      | some bs1 => ∃ bs2, matchPatternWith c2 d2 types h2 pat v2 = .ok (some bs2) ∧ EnvRel h1 h2 bs1 bs2
  | d1, d2, types, .literal x, v1, v2, o1, _, hvr, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h
    cases hvr with
    | field y =>
      by_cases hxy : x = y
      · subst hxy
        simp only [Aiur.Pattern.bindings, ↓reduceIte] at h; subst h
        exact ⟨[], by simp [matchPatternWith, Aiur.Pattern.bindings], .nil⟩
      · simp only [Aiur.Pattern.bindings, hxy, ↓reduceIte] at h; subst h
        simp [matchPatternWith, Aiur.Pattern.bindings, hxy]
    | tuple _ | construct _ | ptr _ _ _ _ _ =>
      simp only [Aiur.Pattern.bindings] at h; subst h
      simp [matchPatternWith, Aiur.Pattern.bindings]
  | d1, d2, types, .wildcard, v1, v2, o1, _, _, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], by simp [matchPatternWith, pure, Except.pure], .nil⟩
  | d1, d2, types, .bind nm, v1, v2, o1, _, hvr, h => by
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
            exact matchPatternWith_rel hc (Nat.le_of_succ_le_succ hd) hvr h
  | d1, d2, types, .orElse left right layout, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at h ⊢
    cases hl : matchPatternWith c1 d1 types h1 left v1 with
    | error e => rw [hl] at h; cases h
    | ok ol =>
      rw [hl] at h; dsimp only at h
      have hstepl := matchPatternWith_rel hc hd hvr hl
      cases ol with
      | some bs1 =>
        obtain ⟨bs2, hl2, hrelL⟩ := hstepl
        rw [hl2]; dsimp only at h ⊢
        cases hord1 : reorderBindings layout.names (List.range layout.names.length) bs1 with
        | none => rw [hord1] at h; cases h
        | some ord1 =>
          rw [hord1] at h; simp only [Except.ok.injEq] at h; subst h
          obtain ⟨ord2, hord2, hrelO⟩ := reorderBindings_rel hrelL hord1
          exact ⟨ord2, by simp [hord2], hrelO⟩
      | none =>
        rw [hstepl]; dsimp only at h ⊢
        cases hr : matchPatternWith c1 d1 types h1 right v1 with
        | error e => rw [hr] at h; cases h
        | ok or1 =>
          rw [hr] at h; dsimp only at h
          have hstepr := matchPatternWith_rel hc hd hvr hr
          cases or1 with
          | none =>
            rw [hstepr]; simp only [Except.ok.injEq] at h; subst h; rfl
          | some bs1 =>
            obtain ⟨bs2, hr2, hrelR⟩ := hstepr
            rw [hr2]; dsimp only at h ⊢
            cases hord1 : reorderBindings layout.names layout.rightOrder bs1 with
            | none => rw [hord1] at h; cases h
            | some ord1 =>
              rw [hord1] at h; simp only [Except.ok.injEq] at h; subst h
              obtain ⟨ord2, hord2, hrelO⟩ := reorderBindings_rel hrelR hord1
              exact ⟨ord2, by simp [hord2], hrelO⟩
  | d1, d2, types, .load pat, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind] at h ⊢
    cases hld1 : loadValue h1 v1 with
    | error e => rw [hld1] at h; cases h
    | ok u1 =>
      rw [hld1] at h; dsimp only at h
      obtain ⟨u2, hld2, hru⟩ := loadValue_rel hvr hld1
      rw [hld2]; dsimp only
      exact matchPatternWith_rel hc hd hru h
  | d1, d2, types, .tuple ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
        subst h; simp [← hlen, hne]
      · rw [← hlen]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .array ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
        subst h; simp [← hlen, hne]
      · rw [← hlen]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .repeat pat n, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (xs.length != n) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
        subst h; simp [← hlen, hne]
      · rw [← hlen]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel (fun _ u1 u2 o' hu ha => matchPatternWith_rel hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .record head ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases h1 : (nm != constructorName types head.type || ct != structConstructor) = true
      · simp only [h1, ↓reduceIte, Except.ok.injEq] at h
        subst h; simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : ((head.order (ps.attach.map some) none).length != xs.length) = true
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at h
          subst h; rw [← hlen]; simp only [h2, ↓reduceIte]
        · rw [← hlen]
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine matchListWith_rel ?_ items h
          intro child u1 u2 o' hu ha
          cases child with
          | none =>
            simp only [Except.ok.injEq] at ha; subst ha
            exact ⟨[], rfl, .nil⟩
          | some sub => exact matchPatternWith_rel hc hd hu ha
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .construct t c ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (nm != constructorName types t || ct != c || ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
        subst h; simp [← hlen, hne]
      · rw [← hlen]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel hc hd hu ha) items h
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .constructAs params t c ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (nm != constructorName types t || ct != c || ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
        subst h; simp [← hlen, hne]
      · rw [← hlen]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel hc hd hu ha) items h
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
private theorem selectArm_rel {w1 w2 : World F}
    (hc : ∀ nm t p, w1.constant nm t = .ok p → w2.constant nm t = .ok p)
    (hd : w1.constDepth ≤ w2.constDepth)
    {h1 h2 : Heap F} {types : Types} {v1 v2 : SourceValue F}
    (hvr : HeapValRel h1 h2 v1 v2)
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs1 : Environment F Nat} {body : Aiur.Generic.Expr F}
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
      have hstep := matchPatternWith_rel hc hd hvr hm1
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

omit [Field F] [DecidableEq F] in
private theorem projectValue_rel {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F} {idx : Nat}
    (hr : HeapValRel h1 h2 v1 v2) (hp : projectValue v1 idx = .ok r1) :
    ∃ r2, projectValue v2 idx = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hr with
  | @tuple xs ys items =>
    simp only [projectValue] at hp ⊢
    cases hg1 : xs[idx]? with
    | none => rw [hg1] at hp; cases hp
    | some x1 =>
      rw [hg1] at hp; simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp
      have hlt : idx < xs.length := (List.getElem?_eq_some_iff.mp hg1).1
      have hlt2 : idx < ys.length := items.length_eq ▸ hlt
      have hg2 : ys[idx]? = some ys[idx] := List.getElem?_eq_getElem hlt2
      have hrel := (List.forall₂_iff_get.mp items).2 idx hlt hlt2
      simp only [List.get_eq_getElem] at hrel
      have hx1 : xs[idx] = x1 := (List.getElem?_eq_some_iff.mp hg1).2
      rw [hx1] at hrel
      exact ⟨ys[idx], by simp [hg2, pure, Except.pure], hrel⟩
  | field _ | construct _ | ptr _ _ _ _ _ =>
    simp [projectValue, throw, throwThe, MonadExceptOf.throw] at hp

omit [Field F] [DecidableEq F] in
private theorem sliceValue_rel {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    {start : Nat} {stop : Option Nat}
    (hr : HeapValRel h1 h2 v1 v2) (hs : sliceValue v1 start stop = .ok r1) :
    ∃ r2, sliceValue v2 start stop = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hr with
  | @tuple xs ys items =>
    simp only [sliceValue, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hs ⊢
    have hlen := items.length_eq
    by_cases hbad : (decide (start > stop.getD xs.length) || decide (stop.getD xs.length > xs.length)) = true
    · simp only [hbad, ↓reduceIte] at hs; cases hs
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hs
      subst hs
      rw [← hlen]
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, .tuple ?_⟩
      have hdrop : ∀ (n : Nat) {l1 l2 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          List.Forall₂ (HeapValRel h1 h2) (l1.drop n) (l2.drop n) := by
        intro n; induction n with
        | zero => intro _ _ h; exact h
        | succ n ih =>
          intro l1 l2 h; cases h with
          | nil => exact .nil
          | cons _ tl => exact ih tl
      have htake : ∀ (n : Nat) {l1 l2 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          List.Forall₂ (HeapValRel h1 h2) (l1.take n) (l2.take n) := by
        intro n; induction n with
        | zero => intro _ _ _; exact .nil
        | succ n ih =>
          intro l1 l2 h; cases h with
          | nil => exact .nil
          | cons hd tl => exact .cons hd (ih tl)
      exact htake _ (hdrop _ items)
  | field _ | construct _ | ptr _ _ _ _ _ =>
    simp [sliceValue, throw, throwThe, MonadExceptOf.throw] at hs

omit [Field F] [DecidableEq F] in
private theorem memberValue_rel {h1 h2 : Heap F} {types : Types} {field : FieldRef}
    {v1 v2 r1 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) (hm : memberValue types field v1 = .ok r1) :
    ∃ r2, memberValue types field v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hr with
  | @construct nm ct xs ys items =>
    simp only [memberValue, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm ⊢
    have hlen := items.length_eq
    by_cases hbad : (nm != constructorName types (field.owner.getD (.named "$invalid" [])) ||
        ct != structConstructor || xs.length != field.arity) = true
    · simp only [hbad, ↓reduceIte] at hm; cases hm
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hm
      rw [← hlen]
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases hg1 : xs[field.index]? with
      | none => rw [hg1] at hm; cases hm
      | some x1 =>
        rw [hg1] at hm; simp only [Except.ok.injEq] at hm; subst hm
        have hlt : field.index < xs.length := (List.getElem?_eq_some_iff.mp hg1).1
        have hlt2 : field.index < ys.length := hlen ▸ hlt
        have hg2 : ys[field.index]? = some ys[field.index] := List.getElem?_eq_getElem hlt2
        have hrel := (List.forall₂_iff_get.mp items).2 field.index hlt hlt2
        simp only [List.get_eq_getElem] at hrel
        have hx1 : xs[field.index] = x1 := (List.getElem?_eq_some_iff.mp hg1).2
        rw [hx1] at hrel
        exact ⟨ys[field.index], by rw [hg2], hrel⟩
  | field _ | tuple _ | ptr _ _ _ _ _ =>
    simp [memberValue, throw, throwThe, MonadExceptOf.throw] at hm

omit [Field F] [DecidableEq F] in
private theorem updateReplace_rel {h1 h2 : Heap F} {types : Types} :
    ∀ (path : UpdatePath) {b1 b2 rep1 rep2 r1 : SourceValue F},
      HeapValRel h1 h2 b1 b2 → HeapValRel h1 h2 rep1 rep2 →
      Update.replace types path b1 rep1 = some r1 →
      ∃ r2, Update.replace types path b2 rep2 = some r2 ∧ HeapValRel h1 h2 r1 r2
  | [], _, _, _, _, _, _, hrep, h => by
    simp only [Update.replace, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, hrep⟩
  | step :: rest, b1, b2, rep1, rep2, r1, hb, hrep, h => by
    simp only [Update.replace, bind, Option.bind, pure] at h ⊢
    have hunpack : ∀ {u1 u2 : SourceValue F} {xs1 : List (SourceValue F)},
        HeapValRel h1 h2 u1 u2 → Update.unpack types step u1 = some xs1 →
        ∃ xs2, Update.unpack types step u2 = some xs2 ∧ List.Forall₂ (HeapValRel h1 h2) xs1 xs2 := by
      intro u1 u2 xs1 hu hup
      cases hown : step.owner with
      | none =>
        cases hu with
        | tuple items =>
          simp only [Update.unpack, hown] at hup ⊢
          rw [← items.length_eq]
          split at hup
          · simp only [Option.some.injEq] at hup; subst hup; exact ⟨_, by simp [*], items⟩
          · cases hup
        | field _ | construct _ | ptr _ _ _ _ _ => simp [Update.unpack, hown] at hup
      | some ty =>
        cases hu with
        | construct items =>
          simp only [Update.unpack, hown] at hup ⊢
          rw [← items.length_eq]
          split at hup
          · simp only [Option.some.injEq] at hup; subst hup; exact ⟨_, by simp [*], items⟩
          · cases hup
        | field _ | tuple _ | ptr _ _ _ _ _ => simp [Update.unpack, hown] at hup
    cases hup1 : Update.unpack types step b1 with
    | none => rw [hup1] at h; cases h
    | some xs1 =>
      rw [hup1] at h
      obtain ⟨xs2, hup2, hxs⟩ := hunpack hb hup1
      rw [hup2]
      have hmapM : ∀ (off : Nat) {l1 l2 out1 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          (l1.zipIdx off).mapM (fun (val, idx) =>
            if idx == step.position then Update.replace types rest val rep1 else some val) = some out1 →
          ∃ out2,
            (l2.zipIdx off).mapM (fun (val, idx) =>
              if idx == step.position then Update.replace types rest val rep2 else some val) = some out2 ∧
            List.Forall₂ (HeapValRel h1 h2) out1 out2 := by
        intro off l1 l2 out1 hl
        induction hl generalizing off out1 with
        | nil =>
          intro hm; simp only [List.zipIdx_nil, List.mapM_nil, pure, Option.some.injEq] at hm
          subst hm; exact ⟨[], rfl, .nil⟩
        | @cons a1 a2 t1 t2 hhd htl ih =>
          intro hm
          simp only [List.zipIdx_cons, List.mapM_cons, bind, Option.bind, pure] at hm ⊢
          by_cases hpos : off == step.position
          · simp only [hpos, ↓reduceIte] at hm ⊢
            cases hr1 : Update.replace types rest a1 rep1 with
            | none => rw [hr1] at hm; cases hm
            | some v1' =>
              rw [hr1] at hm; dsimp only at hm
              obtain ⟨v2', hr2, hrelV⟩ := updateReplace_rel rest hhd hrep hr1
              rw [hr2]; dsimp only
              cases htl1 : (t1.zipIdx (off + 1)).mapM (fun (val, idx) =>
                  if idx == step.position then Update.replace types rest val rep1 else some val) with
              | none => rw [htl1] at hm; cases hm
              | some rs1 =>
                rw [htl1] at hm; simp only [Option.some.injEq] at hm; subst hm
                obtain ⟨rs2, htl2, hrelRs⟩ := ih (off + 1) htl1
                exact ⟨v2' :: rs2, by rw [htl2], .cons hrelV hrelRs⟩
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            cases htl1 : (t1.zipIdx (off + 1)).mapM (fun (val, idx) =>
                if idx == step.position then Update.replace types rest val rep1 else some val) with
            | none => rw [htl1] at hm; cases hm
            | some rs1 =>
              rw [htl1] at hm; simp only [Option.some.injEq] at hm; subst hm
              obtain ⟨rs2, htl2, hrelRs⟩ := ih (off + 1) htl1
              exact ⟨a2 :: rs2, by rw [htl2], .cons hhd hrelRs⟩
      cases hm1 : List.mapM (fun (x : SourceValue F × Nat) =>
          match x with
          | (val, idx) => if idx == step.position then Update.replace types rest val rep1 else some val)
          (xs1.zipIdx 0) with
      | none => dsimp only at h; rw [hm1] at h; cases h
      | some out1 =>
        dsimp only at h; rw [hm1] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨out2, hm2, hrelOut⟩ := hmapM 0 hxs hm1
        dsimp only; rw [hm2]
        refine ⟨Update.pack types step out2, rfl, ?_⟩
        cases hown : step.owner with
        | none => simpa [Update.pack, hown] using HeapValRel.tuple hrelOut
        | some ty => simpa [Update.pack, hown] using HeapValRel.construct hrelOut

omit [Field F] [DecidableEq F] in
private theorem updateValue_rel {h1 h2 : Heap F} {types : Types}
    {paths : List UpdatePath} {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2)
    (hu : Update.value types paths vs1 = .ok r1) :
    ∃ r2, Update.value types paths vs2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvs with
  | nil => simp [Update.value] at hu
  | @cons b1 b2 r1s r2s hb hreps =>
    simp only [Update.value] at hu ⊢
    have happly : ∀ (ps : List UpdatePath) {b1 b2 : SourceValue F}
        {rs1 rs2 : List (SourceValue F)} {res1 : SourceValue F},
        HeapValRel h1 h2 b1 b2 → List.Forall₂ (HeapValRel h1 h2) rs1 rs2 →
        Update.apply types ps b1 rs1 = some res1 →
        ∃ res2, Update.apply types ps b2 rs2 = some res2 ∧ HeapValRel h1 h2 res1 res2 := by
      intro ps; induction ps with
      | nil =>
        intro b1 b2 rs1 rs2 res1 hbr hrs hap
        cases hrs with
        | nil =>
          simp only [Update.apply, Option.some.injEq] at hap; subst hap; exact ⟨b2, rfl, hbr⟩
        | cons _ _ => simp [Update.apply] at hap
      | cons p ps ih =>
        intro b1 b2 rs1 rs2 res1 hbr hrs hap
        cases hrs with
        | nil => simp [Update.apply] at hap
        | @cons u1 u2 t1 t2 hr1 hrt =>
          simp only [Update.apply, bind, Option.bind] at hap ⊢
          cases hrep1 : Update.replace types p b1 u1 with
          | none => rw [hrep1] at hap; cases hap
          | some b1' =>
            rw [hrep1] at hap; dsimp only at hap
            obtain ⟨b2', hrep2, hbr'⟩ := updateReplace_rel p hbr hr1 hrep1
            rw [hrep2]; dsimp only
            exact ih hbr' hrt hap
    cases hap1 : Update.apply types paths b1 r1s with
    | none => rw [hap1] at hu; cases hu
    | some res1 =>
      rw [hap1] at hu; simp only [Except.ok.injEq] at hu; subst hu
      obtain ⟨res2, hap2, hres⟩ := happly paths hb hreps hap1
      exact ⟨res2, by simp [hap2], hres⟩

private theorem builtin_rel {h1 h2 : Heap F} {op : Aiur.Generic.Builtin}
    {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2)
    (hop : Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
      (fun t => (Aiur.Generic.Builtin.ascribe t).apply vs1 = .ok r1)
      (fun l => (Aiur.Generic.Builtin.debug l).apply vs1 = .ok r1)
      (fun a => (Aiur.Generic.Builtin.assertEq a).apply vs1 = .ok r1)
      (Aiur.Generic.Builtin.ptrEqEval h1 vs1 r1)
      op) :
    ∃ r2,
      Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply vs2 = .ok r2)
        (fun l => (Aiur.Generic.Builtin.debug l).apply vs2 = .ok r2)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply vs2 = .ok r2)
        (Aiur.Generic.Builtin.ptrEqEval h2 vs2 r2)
        op ∧
      HeapValRel h1 h2 r1 r2 := by
  cases op with
  | ascribe t =>
    cases hvs with
    | nil => simp [Builtin.apply] at hop
    | cons h1' htl =>
      cases htl with
      | nil =>
        simp only [Builtin.apply, Except.ok.injEq] at hop; subst hop
        exact ⟨_, rfl, h1'⟩
      | cons _ _ => simp [Builtin.apply] at hop
  | debug l =>
    simp only [Builtin.apply, Except.ok.injEq] at hop; subst hop
    exact ⟨.tuple [], rfl, .tuple .nil⟩
  | assertEq a =>
    cases hvs with
    | nil => simp [Builtin.apply] at hop
    | cons h1' htl =>
      cases htl with
      | nil => simp [Builtin.apply] at hop
      | cons h2' htl2 =>
        cases htl2 with
        | cons _ _ => simp [Builtin.apply] at hop
        | nil =>
          simp only [Builtin.apply] at hop ⊢
          obtain ⟨hpf, heq, rfl⟩ := evalAssertEq_ok.mp hop
          have e1 := h1'.eq_of_pointerFree hpf
          have e2 := h2'.eq_of_pointerFree (heq ▸ hpf)
          rw [← e1, ← e2]
          exact ⟨.tuple [], evalAssertEq_ok.mpr ⟨hpf, heq, rfl⟩, .tuple .nil⟩
  | ptrEq =>
    dsimp only [Builtin.ptrEqEval] at hop ⊢
    cases hvs with
    | nil => simp at hop
    | cons h1' htl =>
      cases htl with
      | nil => simp at hop
      | cons h2' htl2 =>
        cases htl2 with
        | cons _ _ => simp at hop
        | nil =>
          cases h1' with
          | field _ | tuple _ | construct _ => simp at hop
          | ptr h1a h2a hta1 hta2 hva =>
            cases h2' with
            | field _ | tuple _ | construct _ => simp at hop
            | ptr h1b h2b htb1 htb2 hvb =>
              obtain ⟨rfl, _, _, eq, rfl, hveq⟩ := hop
              refine ⟨.field (if eq then 1 else 0), ?_, .field _⟩
              refine ⟨rfl, (List.getElem?_eq_some_iff.mp h2a).1, (List.getElem?_eq_some_iff.mp h2b).1,
                eq, rfl, fun heq => ?_⟩
              exact HeapValRel.heapValueEq (hveq heq)
                (.ptr h1a h2a hta1 hta2 hva) (.ptr h1b h2b htb1 htb2 hvb)

mutual

private theorem evalExprN_worldFwdSub_rel_aux {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalFnN wRun d2 nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 r1},
      EnvRel h1 h2 loc1 loc2 →
      EvalExprN wOrig d types loc1 e h1 r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalExprN wRun d2 types loc2 e h2 r2 h2'
  | _, _, _, _, _, _, _, _, _, .literal =>
    ⟨0, .field _, _, Heap.Extends.refl _, .field _, .literal⟩
  | _, _, _, _, _, _, _, _, hEnv, .var hf => by
    obtain ⟨v2, hf2, hvr⟩ := hEnv.find? hf
    exact ⟨0, v2, _, Heap.Extends.refl _, hvr, .var hf2⟩
  | _, _, _, _, _, _, _, _, _, .global hlu hi hv => by
    obtain ⟨d2, r2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn .nil hv
    exact ⟨d2, r2, h2', ext2, hvr, .global (sub.constant_mono _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, hEnv, .tuple xs => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, .tuple vs2, h2', ext2, .tuple hvs, .tuple ev2⟩
  | _, _, _, _, _, _, _, _, hEnv, .array xs => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, .tuple vs2, h2', ext2, .tuple hvs, .array ev2⟩
  | _, _, _, _, _, h1', _, _, hEnv, .repeat (length := len) (value := v1) x => by
    obtain ⟨d2, v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv x
    have hrep : List.Forall₂ (HeapValRel h1' h2') (List.replicate len v1) (List.replicate len v2) := by
      induction len with
      | zero => exact .nil
      | succ k ih => exact .cons hvr ih
    exact ⟨d2, .tuple (List.replicate len v2), h2', ext2, .tuple hrep, .repeat ev2⟩
  | _, _, _, _, _, _, _, _, hEnv, .index x hp => by
    obtain ⟨d2, v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel hvr hp
    exact ⟨d2, r2, h2', ext2, hrr, .index ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hEnv, .slice x hs => by
    obtain ⟨d2, v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv x
    obtain ⟨r2, hs2, hrr⟩ := sliceValue_rel hvr hs
    exact ⟨d2, r2, h2', ext2, hrr, .slice ev2 hs2⟩
  | _, _, _, _, _, _, _, _, hEnv, .builtin xs ha => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    obtain ⟨r2, ha2, hrr⟩ := builtin_rel hvs ha
    exact ⟨d2, r2, h2', ext2, hrr, .builtin ev2 ha2⟩
  | _, _, _, _, _, _, _, _, hEnv, .update xs hu => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    obtain ⟨r2, hu2, hrr⟩ := updateValue_rel hvs hu
    exact ⟨d2, r2, h2', ext2, hrr, .update ev2 hu2⟩
  | _, _, _, _, _, _, _, _, hEnv, .record (head := head) xs => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, _, h2', ext2, .construct (recordHead_order_rel head hvs (.tuple .nil)), .record ev2⟩
  | _, _, _, _, _, _, _, _, hEnv, .member x hm => by
    obtain ⟨d2, v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv x
    obtain ⟨r2, hm2, hrr⟩ := memberValue_rel hvr hm
    exact ⟨d2, r2, h2', ext2, hrr, .member ev2 hm2⟩
  | _, _, _, _, _, _, _, _, hEnv, .construct xs => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, _, h2', ext2, .construct hvs, .construct ev2⟩
  | _, _, _, _, _, _, _, _, hEnv, .constructAs xs => by
    obtain ⟨d2, vs2, h2', ext2, hvs, ev2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, _, h2', ext2, .construct hvs, .constructAs ev2⟩
  | _, _, _, _, _, _, _, _, hEnv, .project x hp => by
    obtain ⟨d2, v2, h2', ext2, hvr, ev2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel hvr hp
    exact ⟨d2, r2, h2', ext2, hrr, .project ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hEnv, .letValue hv hm hb => by
    obtain ⟨d1, inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    obtain ⟨bs2, hmRun, hbsRel⟩ :=
      matchPatternWith_rel sub.constant_mono sub.constDepth_le hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨d2, r2, h2', ext23, hrr, evB2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnvM hb
    exact ⟨max d1 d2, r2, h2', ext12.trans ext23, hrr,
      .letValue (evV2.mono (Nat.le_max_left _ _)) hmRun (evB2.mono (Nat.le_max_right _ _))⟩
  | _, _, _, _, _, _, _, _, hEnv, .store (input := inp1) (middle := hm1) hv => by
    obtain ⟨d2, inp2, hm2, ext2, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    have hty := hvr.type_eq
    have h1At : (hm1 ++ [inp1])[hm1.length]? = some inp1 := by simp
    have h2At : (hm2 ++ [inp2])[hm2.length]? = some inp2 := by simp
    have hvr' := hvr.mono (Heap.Extends.snoc hm1 inp1) (Heap.Extends.snoc hm2 inp2)
    refine ⟨d2, .ptr inp2.type hm2.length, hm2 ++ [inp2], ext2.trans (Heap.Extends.snoc hm2 inp2), ?_, .store evV2⟩
    rw [← hty]
    exact .ptr h1At h2At rfl hty.symm hvr'
  | _, _, _, _, _, _, _, _, hEnv, .load hv hl => by
    obtain ⟨d2, p2, h2', ext2, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    obtain ⟨r2, hl2, hrr⟩ := loadValue_rel hvr hl
    exact ⟨d2, r2, h2', ext2, hrr, .load evV2 hl2⟩
  | _, _, _, _, _, _, _, _, hEnv, .hint (witness := wit) hk ht => by
    obtain ⟨d2, _, h2', ext2, _, evK2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hk
    exact ⟨d2, wit.toValue, h2', ext2, HeapValRel.ofConstant wit,
      .hint evK2 (sub.typed_mono _ _ ht)⟩
  | _, _, _, _, _, _, _, _, hEnv, .neg hv hop => by
    obtain ⟨d2, v2, h2', ext2, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    cases hvr with
    | field x =>
      simp only [evalNeg, Except.ok.injEq] at hop; subst hop
      exact ⟨d2, .field (-x), h2', ext2, .field (-x), .neg evV2 rfl⟩
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalNeg] at hop
  | _, _, _, _, _, _, _, r1, hEnv, .binary (op := op) hl hr hop => by
    obtain ⟨d1, x2, hm2, ext12, hrx, evL2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hl
    obtain ⟨d2, y2, h2', ext23, hry, evR2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn (hEnv.mono hl.heap_extends ext12) hr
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
        exact ⟨max d1 d2, .field z, h2', ext12.trans ext23, .field z,
          .binary (evL2.mono (Nat.le_max_left _ _)) (evR2.mono (Nat.le_max_right _ _)) hop⟩
      | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
  | types, _, _, _, _, h1', _, r1, hEnv, .call (name := nm) (typeArgs := targs) hlt hargs hcal => by
    obtain ⟨d1, inps2, hm2, ext12, hInps, evA2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn hEnv hargs
    have hCalRes : ∃ d2 r2 h2', Heap.Extends hm2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalFnN wRun d2 (instanceName types nm targs) inps2 hm2 r2 h2' := by
      cases hmem : isBoundSymbol boundNames (instanceName types nm targs) with
      | true => exact sub.boundSpec _ hmem _ inps2 _ _ hm2 _ hInps hcal.toEvalFn
      | false => exact ihFn _ hlt hInps hcal
    obtain ⟨d2, r2, h2', ext23, hrr, evC2⟩ := hCalRes
    exact ⟨max d1 (d2 + 1), r2, h2', ext12.trans ext23, hrr,
      .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self d2) (Nat.le_max_right _ _))
        (evA2.mono (Nat.le_max_left _ _)) evC2⟩
  | _, _, _, _, _, _, _, _, hEnv, .matchValue hv hs hb => by
    obtain ⟨d1, inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    obtain ⟨bs2, hsRun, hbsRel⟩ :=
      selectArm_rel sub.constant_mono sub.constDepth_le hvr hs
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨d2, r2, h2', ext23, hrr, evB2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnvM hb
    exact ⟨max d1 d2, r2, h2', ext12.trans ext23, hrr,
      .matchValue (evV2.mono (Nat.le_max_left _ _)) hsRun (evB2.mono (Nat.le_max_right _ _))⟩
  | _, _, _, _, _, _, _, _, hEnv, .block hb => by
    obtain ⟨d2, r2, h2', ext2, hrr, evB2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hb
    exact ⟨d2, r2, h2', ext2, hrr, .block evB2⟩
  | _, _, _, _, _, _, _, _, hEnv, .blockExit hb => by
    obtain ⟨d2, r2, h2', ext2, hrr, evB2⟩ :=
      evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv hb
    exact ⟨d2, r2, h2', ext2, hrr, .blockExit evB2⟩

private theorem evalArgsN_worldFwdSub_rel_aux {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalFnN wRun d2 nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 vs1},
      EnvRel h1 h2 loc1 loc2 →
      EvalArgsN wOrig d types loc1 es h1 vs1 h1' →
      ∃ d2 vs2 h2', Heap.Extends h2 h2' ∧ List.Forall₂ (HeapValRel h1' h2') vs1 vs2 ∧
        EvalArgsN wRun d2 types loc2 es h2 vs2 h2'
  | _, _, _, _, _, _, _, _, _, .nil => ⟨0, [], _, Heap.Extends.refl _, .nil, .nil⟩
  | _, _, _, _, _, _, _, _, hEnv, .cons hd tl => by
    obtain ⟨d1, v2, hm2, ext12, hvr, evH2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hd
    obtain ⟨d2, vs2, h2', ext23, hvs, evT2⟩ :=
      evalArgsN_worldFwdSub_rel_aux sub d ihFn (hEnv.mono hd.heap_extends ext12) tl
    exact ⟨max d1 d2, v2 :: vs2, h2', ext12.trans ext23,
      .cons (hvr.mono tl.heap_extends ext23) hvs,
      .cons (evH2.mono (Nat.le_max_left _ _)) (evT2.mono (Nat.le_max_right _ _))⟩

private theorem evalExitN_worldFwdSub_rel_aux {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalFnN wRun d2 nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 t r1},
      EnvRel h1 h2 loc1 loc2 →
      EvalExitN wOrig d types loc1 e h1 t r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalExitN wRun d2 types loc2 e h2 t r2 h2'
  | _, _, _, _, _, _, _, _, _, hEnv, .exit v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .exit ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .exitPayload v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .exitPayload ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromBlock hd b => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv b
    exact ⟨d2, r2, h2', ext2, hrr, .fromBlock hd ev2⟩
  | _, _, _, _, _, _, _, _, _, _, .fromGlobal hlu hi v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn .nil v
    exact ⟨d2, r2, h2', ext2, hrr, .fromGlobal (sub.constant_mono _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromTuple xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromTuple ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromArray xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromArray ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromRepeat v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromRepeat ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromIndex v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromIndex ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromSlice v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromSlice ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromBuiltin xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromBuiltin ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromUpdate xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromUpdate ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromRecord xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromRecord ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromMember v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromMember ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromConstruct xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromConstruct ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromConstructAs xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromConstructAs ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromProject v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromProject ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromLetValue v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromLetValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .letBody hv hm hb => by
    obtain ⟨d1, inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    obtain ⟨bs2, hmRun, hbsRel⟩ :=
      matchPatternWith_rel sub.constant_mono sub.constDepth_le hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨d2, r2, h2', ext23, hrr, evB2⟩ :=
      evalExitN_worldFwdSub_rel_aux sub d ihFn hEnvM hb
    exact ⟨max d1 d2, r2, h2', ext12.trans ext23, hrr,
      .letBody (evV2.mono (Nat.le_max_left _ _)) hmRun (evB2.mono (Nat.le_max_right _ _))⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromStore v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromStore ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromLoad v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromLoad ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromHint v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromHint ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromNeg v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromNeg ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .binaryLeft v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .binaryLeft ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .binaryRight hl hr => by
    obtain ⟨d1, _, hm2, ext12, _, evL2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hl
    obtain ⟨d2, r2, h2', ext23, hrr, evR2⟩ :=
      evalExitN_worldFwdSub_rel_aux sub d ihFn (hEnv.mono hl.heap_extends ext12) hr
    exact ⟨max d1 d2, r2, h2', ext12.trans ext23, hrr,
      .binaryRight (evL2.mono (Nat.le_max_left _ _)) (evR2.mono (Nat.le_max_right _ _))⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromCall xs => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalArgsExitN_worldFwdSub_rel_aux sub d ihFn hEnv xs
    exact ⟨d2, r2, h2', ext2, hrr, .fromCall ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .fromMatchValue v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .fromMatchValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .matchBody hv hs hb => by
    obtain ⟨d1, inp2, hm2, ext12, hvr, evV2⟩ :=
      evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hv
    obtain ⟨bs2, hsRun, hbsRel⟩ :=
      selectArm_rel sub.constant_mono sub.constDepth_le hvr hs
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono hv.heap_extends ext12)
    obtain ⟨d2, r2, h2', ext23, hrr, evB2⟩ :=
      evalExitN_worldFwdSub_rel_aux sub d ihFn hEnvM hb
    exact ⟨max d1 d2, r2, h2', ext12.trans ext23, hrr,
      .matchBody (evV2.mono (Nat.le_max_left _ _)) hsRun (evB2.mono (Nat.le_max_right _ _))⟩

private theorem evalArgsExitN_worldFwdSub_rel_aux {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) (d : Nat)
    (ihFn : ∀ d' < d, ∀ {nm args1 args2 h1 h1' h2 r1},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d' nm args1 h1 r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalFnN wRun d2 nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 t r1},
      EnvRel h1 h2 loc1 loc2 →
      EvalArgsExitN wOrig d types loc1 es h1 t r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalArgsExitN wRun d2 types loc2 es h2 t r2 h2'
  | _, _, _, _, _, _, _, _, _, hEnv, .head v => by
    obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalExitN_worldFwdSub_rel_aux sub d ihFn hEnv v
    exact ⟨d2, r2, h2', ext2, hrr, .head ev2⟩
  | _, _, _, _, _, _, _, _, _, hEnv, .tail hd tl => by
    obtain ⟨d1, _, hm2, ext12, _, evH2⟩ := evalExprN_worldFwdSub_rel_aux sub d ihFn hEnv hd
    obtain ⟨d2, r2, h2', ext23, hrr, evT2⟩ :=
      evalArgsExitN_worldFwdSub_rel_aux sub d ihFn (hEnv.mono hd.heap_extends ext12) tl
    exact ⟨max d1 d2, r2, h2', ext12.trans ext23, hrr,
      .tail (evH2.mono (Nat.le_max_left _ _)) (evT2.mono (Nat.le_max_right _ _))⟩

end

/-- **General Bound + Unbound Function Forward Transport (`evalFnN_worldFwdSub_rel`)**:
any `EvalFnN` derivation in `wOrig` — freely calling BOTH unbound functions preserved verbatim
AND bound precompile functions in `boundNames` (even when precompiles allocate differently on
the heap!) — constructively evaluates (`EvalFnN`) in `wRun` on any `HeapValRel`-related
arguments and heap, extending `h2` monotonically and preserving `HeapValRel`! -/
theorem evalFnN_worldFwdSub_rel {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames) :
    ∀ (d : Nat) {nm : String} {args1 args2 : List (SourceValue F)}
      {h1 h1' h2 : Heap F} {r1 : SourceValue F},
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      EvalFnN wOrig d nm args1 h1 r1 h1' →
      ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
        EvalFnN wRun d2 nm args2 h2 r2 h2' := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm args1 args2 h1 h1' h2 r1 hArgs ev
    cases hmem : isBoundSymbol boundNames nm with
    | true => exact sub.boundSpec nm hmem args1 args2 h1 h1' h2 r1 hArgs ev.toEvalFn
    | false =>
      cases ev with
      | intro hp hb =>
        obtain ⟨loc2, hEnv, hp2⟩ := sub.prepare_unbound_rel nm h1 h2 args1 args2 _ _ _ hmem hArgs hp
        obtain ⟨d2, r2, h2', ext2, hrr, evB2⟩ :=
          evalExprN_worldFwdSub_rel_aux sub d (fun d' hlt => ih d' hlt) hEnv hb
        exact ⟨d2, r2, h2', ext2, hrr, .intro hp2 evB2⟩
      | returned hp hb =>
        obtain ⟨loc2, hEnv, hp2⟩ := sub.prepare_unbound_rel nm h1 h2 args1 args2 _ _ _ hmem hArgs hp
        obtain ⟨d2, r2, h2', ext2, hrr, evB2⟩ :=
          evalExitN_worldFwdSub_rel_aux sub d (fun d' hlt => ih d' hlt) hEnv hb
        exact ⟨d2, r2, h2', ext2, hrr, .returned hp2 evB2⟩

/-- Depth-erased `EvalFn` corollary of `evalFnN_worldFwdSub_rel`. -/
theorem evalFn_worldFwdSub_rel {wOrig wRun : World F} {boundNames : List String}
    (sub : WorldFwdSub wOrig wRun boundNames)
    {nm : String} {args1 args2 : List (SourceValue F)}
    {h1 h1' h2 : Heap F} {r1 : SourceValue F}
    (hArgs : List.Forall₂ (HeapValRel h1 h2) args1 args2)
    (ev : EvalFn wOrig nm args1 h1 r1 h1') :
    ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
      EvalFnN wRun d2 nm args2 h2 r2 h2' ∧
      EvalFn wRun nm args2 h2 r2 h2' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨d2, r2, h2', ext2, hrr, ev2⟩ := evalFnN_worldFwdSub_rel sub d hArgs evN
  exact ⟨d2, r2, h2', ext2, hrr, ev2, ev2.toEvalFn⟩

/-! ### 1.6 Connecting `LinkPasses.certifiedLinkFns` & `checkRunSub` to `WorldFwdSub` -/

/-- Qualified `Prog::` names of all bound functions (`funName` and `slowFunName`) for `boundFids`. -/
def boundQualifiedNames (boundFids : List FunId) : List String :=
  boundFids.flatMap fun fid => [qualified (funName fid), qualified (slowFunName fid)]

omit [Field F] [DecidableEq F] in
theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  unfold qualified moduleName at h
  have hl := congrArg String.toList h
  simp only [String.toList_append] at hl
  have htl := List.append_cancel_left hl
  exact String.ext_iff.mpr htl

omit [Field F] [DecidableEq F] in
theorem isUnboundFnName_of_not_mem_boundQualified {boundFids : List FunId} {nm : String}
    (h : qualified nm ∉ boundQualifiedNames boundFids) :
    isUnboundFnName boundFids nm := by
  intro fid hfid
  constructor
  · intro heq
    apply h
    unfold boundQualifiedNames
    rw [List.mem_flatMap]
    exact ⟨fid, hfid, by simp [heq]⟩
  · intro heq
    apply h
    unfold boundQualifiedNames
    rw [List.mem_flatMap]
    exact ⟨fid, hfid, by simp [heq]⟩

omit [Field F] in
private theorem lookupMap_args_pointerFree {prog : Aiur.Program F} {nm : String}
    {args : List (SourceValue F)} {c : Constant F}
    (hlm : lookupMap prog nm args = .ok c) :
    (Value.tuple args).pointerFree = true := by
  unfold lookupMap at hlm
  cases hm : prog.findMap? nm with
  | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hlm
  | some mp =>
    simp only [hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hlm
    by_cases hlen : (mp.params.length != args.length) = true
    · simp [hlen] at hlm
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hlm
      cases hfor : (forIn (mp.params.zip args) PUnit.unit fun x _ =>
          if x.1.2 ≠ x.2.type then
            (throw (.argumentTypeMismatch nm x.1.2 x.2.type) : Except EvalError (ForInStep PUnit))
          else if !x.2.wellFormed prog.enums then
            throw (.malformedValue x.2.type)
          else pure (.yield PUnit.unit)) with
      | error e =>
        simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hfor
        rw [hfor] at hlm; cases hlm
      | ok u =>
        simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hfor
        rw [hfor] at hlm
        cases htc : (Value.tuple args).toConstant? with
        | none => rw [htc] at hlm; cases hlm
        | some key => exact pointerFree_of_toConstant?_some htc

/-- Structural compatibility between pre-linker `Generic.Source` `sOrig` (elaborated from
`lpOrig`) and post-linker `Generic.Source` `sRun` (elaborated from `lpRun` after
`LinkPasses.certifiedLinkFns` or any `checkRunSub`-passing linker chain):
enums, static tables, global constants, library functions, and map non-shadowing are preserved,
and any unbound `Prog::` function surviving verbatim from `lpOrig` into `lpRun` elaborates to
the exact same `SourceFunction` in `sRun`. -/
structure LinkedSourceCompat (lpOrig lpRun : LoweredProgram)
    (sOrig sRun : Generic.Source F) (boundFids : List FunId) : Prop where
  enums_mono : ∀ nm d, sOrig.program.enum? nm = some d → sRun.program.enum? nm = some d
  tables_mono : ∀ nm (args : List (SourceValue F)) c,
    lookupMap sOrig.tables nm args = .ok c → lookupMap sRun.tables nm args = .ok c
  consts_mono : ∀ nm t pat, sOrig.world.constant nm t = .ok pat → sRun.world.constant nm t = .ok pat
  constDepth_le : sOrig.world.constDepth ≤ sRun.world.constDepth
  progFn_of_orig : ∀ nm sfn, isBoundSymbol (boundQualifiedNames boundFids) nm = false →
    sOrig.program.sourceFunction? nm = some sfn →
    (∃ g ∈ lpOrig.program.functions, qualified g.name = nm ∧
      (g ∈ lpRun.program.functions → sRun.program.sourceFunction? nm = some sfn)) ∨
    sRun.program.sourceFunction? nm = some sfn
  noShadowMap : ∀ nm (args : List (SourceValue F)) c,
    isBoundSymbol (boundQualifiedNames boundFids) nm = false →
    sOrig.program.sourceFunction? nm = none →
    lookupMap sOrig.tables nm args = .ok c →
    sRun.program.sourceFunction? nm = none
  bound_sym_equiv : ∀ nm inst args1 r1,
    Instance.ofSymbol nm = .ok inst →
    inst.name ∈ boundQualifiedNames boundFids →
    sOrig.world.prepare nm args1 = .ok r1 →
    sOrig.world.prepare inst.name args1 = .ok r1 ∧
    (∀ args2 r2, sRun.world.prepare inst.name args2 = .ok r2 → sRun.world.prepare nm args2 = .ok r2)

/-- Every `Generic.Source F` satisfies reflexive `WorldFwdSub s.world s.world []` (used to
transport `EvalFn` across `HeapValRel` on the same world with zero extra hypotheses). -/
theorem worldFwdSub_source_refl (s : Generic.Source F) :
    WorldFwdSub s.world s.world [] where
  typed_mono := fun _ _ h => h
  constant_mono := fun _ _ _ h => h
  constDepth_le := Nat.le_refl _
  prepare_unbound := fun _ _ _ _ _ _ h => h
  prepare_unbound_rel := by
    intro nm h1 h2 args1 args2 types locals1 body _ hArgs hp
    simp only [Generic.Source.world, Generic.sourceWorld] at hp ⊢
    cases hsf : s.program.sourceFunction? nm with
    | some sfn =>
      rw [hsf] at hp; dsimp only at hp ⊢
      simp only [Generic.SourceFunction.prepare] at hp ⊢
      split at hp
      · rename_i hcond
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hcond2 : sfn.params.map Prod.snd = args2.map Value.type ∧
            (args2.map (Generic.wellFormed s.program.enum?)).all id = true :=
          ⟨hcond.1.trans (HeapValRel.types_eq hArgs),
           (HeapValRel.wellFormed_list_eq hArgs).symm.trans hcond.2⟩
        exact ⟨(sfn.params.map Prod.fst).zip args2, EnvRel.zip hArgs, by simp [hcond2]⟩
      · cases hp
    | none =>
      rw [hsf] at hp; dsimp only at hp ⊢
      simp only [bind, Except.bind, pure, Except.pure] at hp ⊢
      cases hlm : lookupMap s.tables nm args1 with
      | error e => rw [hlm] at hp; cases hp
      | ok c =>
        rw [hlm] at hp
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hpf := lookupMap_args_pointerFree hlm
        have hEqArgs : args1 = args2 := Value.tuple.inj ((HeapValRel.tuple hArgs).eq_of_pointerFree hpf)
        rw [← hEqArgs, hlm]
        exact ⟨[], .nil, rfl⟩
  boundSpec := fun nm h => by simp [isBoundSymbol_nil] at h

/-- Construct `WorldFwdSub sOrig.world sRun.world (boundQualifiedNames boundFids)` directly from
`LinkedSourceCompat`, any `hRunSub` unbound-preservation proof (`certifiedLinkFns_hRunSub` or
`runSub_of_checkRunSub`), and `BoundFnFwdSpec` for every bound function. -/
theorem worldFwdSub_of_runSub {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName boundFids g.name → g ∈ lpRun.program.functions)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    WorldFwdSub sOrig.world sRun.world (boundQualifiedNames boundFids) where
  typed_mono := by
    intro t c ht
    simp only [Generic.Source.world, Generic.sourceWorld, Generic.hasType, Bool.and_eq_true,
      decide_eq_true_eq] at ht ⊢
    exact ⟨ht.1, wellFormed_enum_mono hCompat.enums_mono c ht.2⟩
  constant_mono := hCompat.consts_mono
  constDepth_le := hCompat.constDepth_le
  prepare_unbound := by
    intro nm args types locals body hNotBound hp
    simp only [Generic.Source.world, Generic.sourceWorld] at hp ⊢
    cases hsf : sOrig.program.sourceFunction? nm with
    | some sfn =>
      rw [hsf] at hp
      have hsfRun : sRun.program.sourceFunction? nm = some sfn := by
        rcases hCompat.progFn_of_orig nm sfn hNotBound hsf with ⟨g, hg, hq, hrec⟩ | hdirect
        · have hNotMem := not_mem_of_isBoundSymbol_false hNotBound
          rw [← hq] at hNotMem
          exact hrec (hRunSub g hg (isUnboundFnName_of_not_mem_boundQualified hNotMem))
        · exact hdirect
      rw [hsfRun]
      simp only [Generic.SourceFunction.prepare] at hp ⊢
      split at hp
      · rename_i hcond
        have hwfRun : (args.map (Generic.wellFormed sRun.program.enum?)).all id = true := by
          simp only [List.all_eq_true, List.mem_map, id_eq] at hcond ⊢
          rintro _ ⟨a, ha, rfl⟩
          exact wellFormed_enum_mono hCompat.enums_mono a (hcond.2 _ ⟨a, ha, rfl⟩)
        simp only [hcond.1, hwfRun, and_self, ↓reduceIte]
        exact hp
      · cases hp
    | none =>
      rw [hsf] at hp
      simp only [bind, Except.bind, pure, Except.pure] at hp
      cases hlm : lookupMap sOrig.tables nm args with
      | error e => rw [hlm] at hp; cases hp
      | ok c =>
        rw [hlm] at hp
        rw [hCompat.noShadowMap nm args c hNotBound hsf hlm]
        simp only [bind, Except.bind, pure, Except.pure, hCompat.tables_mono nm args c hlm]
        exact hp
  prepare_unbound_rel := by
    intro nm h1 h2 args1 args2 types locals1 body hNotBound hArgs hp
    simp only [Generic.Source.world, Generic.sourceWorld] at hp ⊢
    cases hsf : sOrig.program.sourceFunction? nm with
    | some sfn =>
      rw [hsf] at hp
      have hsfRun : sRun.program.sourceFunction? nm = some sfn := by
        rcases hCompat.progFn_of_orig nm sfn hNotBound hsf with ⟨g, hg, hq, hrec⟩ | hdirect
        · have hNotMem := not_mem_of_isBoundSymbol_false hNotBound
          rw [← hq] at hNotMem
          exact hrec (hRunSub g hg (isUnboundFnName_of_not_mem_boundQualified hNotMem))
        · exact hdirect
      rw [hsfRun]
      simp only [Generic.SourceFunction.prepare] at hp ⊢
      split at hp
      · rename_i hcond
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hwf2Orig : (args2.map (Generic.wellFormed sOrig.program.enum?)).all id = true :=
          (HeapValRel.wellFormed_list_eq hArgs).symm.trans hcond.2
        have hwf2Run : (args2.map (Generic.wellFormed sRun.program.enum?)).all id = true := by
          simp only [List.all_eq_true, List.mem_map, id_eq] at hwf2Orig ⊢
          rintro _ ⟨a, ha, rfl⟩
          exact wellFormed_enum_mono hCompat.enums_mono a (hwf2Orig _ ⟨a, ha, rfl⟩)
        have hcond2 : sfn.params.map Prod.snd = args2.map Value.type ∧
            (args2.map (Generic.wellFormed sRun.program.enum?)).all id = true :=
          ⟨hcond.1.trans (HeapValRel.types_eq hArgs), hwf2Run⟩
        exact ⟨(sfn.params.map Prod.fst).zip args2, EnvRel.zip hArgs, by simp [hcond2]⟩
      · cases hp
    | none =>
      rw [hsf] at hp
      simp only [bind, Except.bind, pure, Except.pure] at hp
      cases hlm : lookupMap sOrig.tables nm args1 with
      | error e => rw [hlm] at hp; cases hp
      | ok c =>
        rw [hlm] at hp
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hpf := lookupMap_args_pointerFree hlm
        have hEqArgs : args1 = args2 := Value.tuple.inj ((HeapValRel.tuple hArgs).eq_of_pointerFree hpf)
        rw [← hEqArgs, hCompat.noShadowMap nm args1 c hNotBound hsf hlm]
        exact ⟨[], .nil, by simp [bind, Except.bind, pure, Except.pure, hCompat.tables_mono nm args1 c hlm]⟩
  boundSpec := by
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
          obtain ⟨d2, r2, h2', ext2, hrr, evRunInst⟩ :=
            hBound inst.name hinst args1 args2 h1 h1' h2 r1 hArgs (.intro hpInst hbody)
          have evRunNm : EvalFnN sRun.world d2 nm args2 h2 r2 h2' := by
            cases evRunInst with
            | intro hp2 hb2 => exact .intro (hRunP _ _ hp2) hb2
            | returned hp2 hb2 => exact .returned (hRunP _ _ hp2) hb2
          exact ⟨d2, r2, h2', ext2, hrr, evRunNm⟩
        | returned hp hbody =>
          obtain ⟨hpInst, hRunP⟩ := hCompat.bound_sym_equiv nm inst args1 _ hof hinst hp
          obtain ⟨d2, r2, h2', ext2, hrr, evRunInst⟩ :=
            hBound inst.name hinst args1 args2 h1 h1' h2 r1 hArgs (.returned hpInst hbody)
          have evRunNm : EvalFnN sRun.world d2 nm args2 h2 r2 h2' := by
            cases evRunInst with
            | intro hp2 hb2 => exact .intro (hRunP _ _ hp2) hb2
            | returned hp2 hb2 => exact .returned (hRunP _ _ hp2) hb2
          exact ⟨d2, r2, h2', ext2, hrr, evRunNm⟩

/-- Construct `WorldFwdSub` directly from `LinkPasses.certifiedLinkFns` via
`LinkPasses.certifiedLinkFns_hRunSub`. -/
theorem worldFwdSub_of_certifiedLinkFns
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    WorldFwdSub sOrig.world sRun.world (boundQualifiedNames boundFids) :=
  worldFwdSub_of_runSub hCompat
    (fun g hg hunb => by
      rw [hLinked]
      exact certifiedLinkFns_hRunSub hComp hKern hBytes hCodec hCont g hg hunb)
    hBound

/-- Construct `WorldFwdSub` directly from decidable `LinkPasses.checkRunSub` via
`LinkPasses.runSub_of_checkRunSub`. -/
theorem worldFwdSub_of_checkRunSub
    {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hChk : checkRunSub lpOrig lpRun boundFids = true)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    WorldFwdSub sOrig.world sRun.world (boundQualifiedNames boundFids) :=
  worldFwdSub_of_runSub hCompat (runSub_of_checkRunSub hChk) hBound

/-- **Headline 5-Pass Linker Forward Simulation (`evalFn_certifiedLinkFns_forward`)**:
transports ANY `EvalFn` derivation in `sOrig.world` — calling BOTH unbound functions preserved
verbatim by `LinkPasses.certifiedLinkFns` AND bound precompile functions satisfying
`BoundFnFwdSpec` — into a constructive `EvalFnN`/`EvalFn` derivation in `sRun.world` preserving
`HeapValRel` (and hence `BTVR`, `TVR`, `RepLimbs`, `ByteStreamRel`) up to heap extension! -/
theorem evalFn_certifiedLinkFns_forward
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm)
    {nm : String} {args1 args2 : List (SourceValue F)} {h1 h1' h2 : Heap F} {r1 : SourceValue F}
    (hArgs : List.Forall₂ (HeapValRel h1 h2) args1 args2)
    (ev : EvalFn sOrig.world nm args1 h1 r1 h1') :
    ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
      EvalFnN sRun.world d2 nm args2 h2 r2 h2' ∧
      EvalFn sRun.world nm args2 h2 r2 h2' :=
  evalFn_worldFwdSub_rel
    (worldFwdSub_of_certifiedLinkFns hLinked hComp hKern hBytes hCodec hCont hCompat hBound)
    hArgs ev

/-- **Decidable `checkRunSub` Forward Simulation (`evalFn_checkRunSub_forward`)**:
companion to `evalFn_certifiedLinkFns_forward` discharging unbound-function preservation via
`LinkPasses.checkRunSub lpOrig lpRun boundFids = true`. -/
theorem evalFn_checkRunSub_forward
    {lpOrig lpRun : LoweredProgram}
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (hChk : checkRunSub lpOrig lpRun boundFids = true)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm)
    {nm : String} {args1 args2 : List (SourceValue F)} {h1 h1' h2 : Heap F} {r1 : SourceValue F}
    (hArgs : List.Forall₂ (HeapValRel h1 h2) args1 args2)
    (ev : EvalFn sOrig.world nm args1 h1 r1 h1') :
    ∃ d2 r2 h2', Heap.Extends h2 h2' ∧ HeapValRel h1' h2' r1 r2 ∧
      EvalFnN sRun.world d2 nm args2 h2 r2 h2' ∧
      EvalFn sRun.world nm args2 h2 r2 h2' :=
  evalFn_worldFwdSub_rel (worldFwdSub_of_checkRunSub hChk hCompat hBound) hArgs ev

end WorldForwardTransport

/-! ## Section 2: Core Square 5 Library, `WitnessIO`, `aliasEntry` & `ParamsEntry` Forward Lemmas -/

section LibraryAndParamsForward

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 2.1 Depth-Indexed Expression Helpers -/

private theorem evalExprN_assertEq_refl_fwd {world : World F} {d : Nat}
    {locals : Environment F Nat} {a : Aiur.Assertion}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {v : SourceValue F}
    (hpf : v.pointerFree = true)
    (ev1 : EvalExprN world d [] locals e1 h v h)
    (ev2 : EvalExprN world d [] locals e2 h v h) :
    EvalExprN world d [] locals (.builtin (.assertEq a) [e1, e2]) h (.tuple []) h :=
  .builtin (.cons ev1 (.cons ev2 .nil)) (by simp [Builtin.apply, Aiur.evalAssertEq, hpf])

private theorem evalExprN_add_nat_fwd {world : World F} {d : Nat}
    {locals : Environment F Nat} {x : String} {pos k : Nat} {h : Heap F}
    (hl : locals.find? (·.1 == x) = some (x, .field (pos : F))) :
    EvalExprN world d [] locals (.binary .add (.var x) (.literal (k : F))) h
      (.field ((pos + k : Nat) : F)) h :=
  .binary (.var hl) .literal (by simp only [evalBinOp, Nat.cast_add])

private theorem evalExprN_mulAdd_fwd {world : World F} {d : Nat}
    {locals : Environment F Nat} {x : String} {e : Aiur.Generic.Expr F}
    {a c b : F} {h : Heap F}
    (hl : locals.find? (·.1 == x) = some (x, .field a))
    (ev : EvalExprN world d [] locals e h (.field b) h) :
    EvalExprN world d [] locals (.binary .add (.var x) (.binary .mul (.literal c) e)) h
      (.field (a + c * b)) h := by
  have evMul : EvalExprN world d [] locals (.binary .mul (.literal c) e) h (.field (c * b)) h :=
    .binary .literal ev (by simp [evalBinOp])
  exact .binary (.var hl) evMul (by simp [evalBinOp])

omit [Field F] [DecidableEq F] in
private theorem getElem?_of_drop_cons {stream rest : List Nat} {pos x : Nat}
    (h : stream.drop pos = x :: rest) :
    stream[pos]? = some x ∧ stream.drop (pos + 1) = rest := by
  constructor
  · have h0 := List.getElem?_drop (xs := stream) (i := pos) (j := 0)
    rw [h] at h0; simpa using h0.symm
  · have h1 := List.drop_drop (l := stream) (i := 1) (j := pos)
    rw [h] at h1; simpa [Nat.add_comm] using h1.symm

/-! ### 2.2 Constructive Forward Completeness for `WitnessIO` (`IxVMIO::read_tag`) -/

/-- **Constructive depth-indexed forward completeness of `IxVMIO::read_tag`**:
for any valid 56-bit tag `n < natLimit` (`2^56`), `IxVMIO::read_tag(ch, key)` constructively
evaluates (`EvalFnN` & `EvalFn`) to `.field (n : F)` without modifying the heap. -/
theorem ixvmIo_read_tag_fwd_N {world : World F} {dU8 : Nat}
    {ch key : SourceValue F} {h : Heap F} {n : Nat}
    (hPrep : world.prepare "IxVMIO::read_tag" [ch, key] =
      .ok ([], [("channel", ch), ("key", key)], WitnessIO.ixvmIoReadTagBodyF))
    (hTypedField : ∀ x : F, world.typed .field (.field x) = true)
    (hTypedBytes8 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : F),
      world.typed (Aiur.Generic.Ty.array .field 8).toCore
        (.tuple [.field b0, .field b1, .field b2, .field b3,
                 .field b4, .field b5, .field b6, .field b7]) = true)
    (hU8 : ∀ (b : Nat) (h0 : Heap F), b < 256 →
      EvalFnN world dU8 "UInt8::from_field" [.field (b : F)] h0 (.field (b : F)) h0)
    (hU8s : ∀ (a b : Nat) (h0 : Heap F), a < 256 → b < 256 →
      EvalFnN world dU8 "UInt8::from_fields" [.field (a : F), .field (b : F)] h0
        (.tuple [.field (a : F), .field (b : F)]) h0)
    (hn : n < natLimit) :
    EvalFnN world (dU8 + 1) "IxVMIO::read_tag" [ch, key] h (.field (n : F)) h := by
  refine .intro hPrep ?_
  let a0 := n % 256
  let a1 := (n / 256) % 256
  let a2 := (n / 65536) % 256
  let a3 := (n / 16777216) % 256
  let a4 := (n / 4294967296) % 256
  let a5 := (n / 1099511627776) % 256
  let a6 := (n / 281474976710656) % 256
  have ha0 : a0 < 256 := Nat.mod_lt _ (by omega)
  have ha1 : a1 < 256 := Nat.mod_lt _ (by omega)
  have ha2 : a2 < 256 := Nat.mod_lt _ (by omega)
  have ha3 : a3 < 256 := Nat.mod_lt _ (by omega)
  have ha4 : a4 < 256 := Nat.mod_lt _ (by omega)
  have ha5 : a5 < 256 := Nat.mod_lt _ (by omega)
  have ha6 : a6 < 256 := Nat.mod_lt _ (by omega)
  have hRecompNat :
      a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))))) = n := by
    dsimp only [a0, a1, a2, a3, a4, a5, a6]; unfold natLimit at hn; omega
  have hRecompF :
      (a0 : F) + ((256 : Nat) : F) * ((a1 : F) + ((256 : Nat) : F) *
        ((a2 : F) + ((256 : Nat) : F) * ((a3 : F) + ((256 : Nat) : F) *
          ((a4 : F) + ((256 : Nat) : F) * ((a5 : F) + ((256 : Nat) : F) * (a6 : F)))))) = (n : F) := by
    rw [← hRecompNat]; push_cast; ring
  have hBodyEq : WitnessIO.ixvmIoReadTagBodyF =
      (Lower.letE "tag" (.hint .field (.tuple [Lower.vE "channel", Lower.vE "key"]) "ixvm.io.tag") <|
       .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
         (.hint (.array .field 8) (Lower.vE "tag") "bytes_le") <|
       Lower.seqE (Lower.callE "UInt8::from_fields" [Lower.vE "b0", Lower.vE "b1"]) <|
       Lower.seqE (Lower.callE "UInt8::from_fields" [Lower.vE "b2", Lower.vE "b3"]) <|
       Lower.seqE (Lower.callE "UInt8::from_fields" [Lower.vE "b4", Lower.vE "b5"]) <|
       Lower.seqE (Lower.callE "UInt8::from_field" [Lower.vE "b6"]) <|
       Lower.seqE (.builtin (.assertEq (Lower.assertion "ixvm.io.tag exceeds 56 bits")) [Lower.vE "b7", Lower.litE 0]) <|
       Lower.letE "rec"
         (Lower.addE (Lower.vE "b0") (.binary .mul (Lower.litE 256)
           (Lower.addE (Lower.vE "b1") (.binary .mul (Lower.litE 256)
             (Lower.addE (Lower.vE "b2") (.binary .mul (Lower.litE 256)
               (Lower.addE (Lower.vE "b3") (.binary .mul (Lower.litE 256)
                 (Lower.addE (Lower.vE "b4") (.binary .mul (Lower.litE 256)
                   (Lower.addE (Lower.vE "b5") (.binary .mul (Lower.litE 256) (Lower.vE "b6"))))))))))))) <|
       Lower.seqE (.builtin (.assertEq (Lower.assertion "ixvm.io.tag bytes_le mismatch")) [Lower.vE "rec", Lower.vE "tag"]) <|
       Lower.vE "tag").map (Nat.cast : Nat → F) := rfl
  rw [hBodyEq]
  simp only [Lower.letE, Lower.seqE, Lower.callE, Lower.vE, Lower.litE, Lower.addE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero]
  have evKey : EvalExprN world (dU8 + 1) [] [("channel", ch), ("key", key)]
      (.tuple [.var "channel", .var "key"]) h (.tuple [ch, key]) h :=
    .tuple (.cons (.var rfl) (.cons (.var rfl) .nil))
  have hTField : world.typed (Aiur.Generic.Ty.subst [] .field).toCore (.field (n : F)) = true := by
    simpa [Ty.subst, Aiur.Generic.Ty.toCore] using hTypedField (n : F)
  have evTag : EvalExprN world (dU8 + 1) [] [("channel", ch), ("key", key)]
      (.hint .field (.tuple [.var "channel", .var "key"]) "ixvm.io.tag") h (.field (n : F)) h := by
    simpa [Constant.toValue, Value.mapAddress] using
      EvalExprN.hint (t := .field) (channel := "ixvm.io.tag") (witness := .field (n : F)) evKey hTField
  refine .letValue evTag (bindings := [("tag", .field (n : F))])
    (by simp [World.matchPattern, matchPatternWith]) ?_
  let cBytes : Constant F :=
    .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
            .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (0 : F)]
  have hT8 : world.typed (Aiur.Generic.Ty.subst [] (.array .field 8)).toCore cBytes = true := by
    simpa [Ty.subst, cBytes] using
      hTypedBytes8 (a0 : F) (a1 : F) (a2 : F) (a3 : F) (a4 : F) (a5 : F) (a6 : F) (0 : F)
  have evBytes : EvalExprN world (dU8 + 1) [] [("tag", .field (n : F)), ("channel", ch), ("key", key)]
      (.hint (.array .field 8) (.var "tag") "bytes_le") h
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
               .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (0 : F)]) h := by
    simpa [cBytes, Constant.toValue, Value.mapAddress] using
      EvalExprN.hint (t := .array .field 8) (channel := "bytes_le") (witness := cBytes) (.var rfl) hT8
  refine .letValue evBytes
    (bindings := [("b0", .field (a0 : F)), ("b1", .field (a1 : F)), ("b2", .field (a2 : F)),
                  ("b3", .field (a3 : F)), ("b4", .field (a4 : F)), ("b5", .field (a5 : F)),
                  ("b6", .field (a6 : F)), ("b7", .field (0 : F))])
    (by simp [World.matchPattern, matchPatternWith, matchListWith]) ?_
  simp only [List.cons_append, List.nil_append]
  have hlt : dU8 < dU8 + 1 := Nat.lt_succ_self dU8
  refine .letValue
    (.call hlt (.cons (.var rfl) (.cons (.var rfl) .nil))
      (by simpa [instanceName, Instance.symbol] using hU8s a0 a1 h ha0 ha1))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue
    (.call hlt (.cons (.var rfl) (.cons (.var rfl) .nil))
      (by simpa [instanceName, Instance.symbol] using hU8s a2 a3 h ha2 ha3))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue
    (.call hlt (.cons (.var rfl) (.cons (.var rfl) .nil))
      (by simpa [instanceName, Instance.symbol] using hU8s a4 a5 h ha4 ha5))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue
    (.call hlt (.cons (.var rfl) .nil)
      (by simpa [instanceName, Instance.symbol] using hU8 a6 h ha6))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue
    (evalExprN_assertEq_refl_fwd (v := .field (0 : F)) (by simp [Value.pointerFree]) (.var rfl) .literal)
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  have evRec : EvalExprN world (dU8 + 1) []
      [("b0", .field (a0 : F)), ("b1", .field (a1 : F)), ("b2", .field (a2 : F)),
       ("b3", .field (a3 : F)), ("b4", .field (a4 : F)), ("b5", .field (a5 : F)),
       ("b6", .field (a6 : F)), ("b7", .field (0 : F)),
       ("tag", .field (n : F)), ("channel", ch), ("key", key)]
      (.binary .add (.var "b0")
        (.binary .mul (.literal ((256 : Nat) : F))
          (.binary .add (.var "b1")
            (.binary .mul (.literal ((256 : Nat) : F))
              (.binary .add (.var "b2")
                (.binary .mul (.literal ((256 : Nat) : F))
                  (.binary .add (.var "b3")
                    (.binary .mul (.literal ((256 : Nat) : F))
                      (.binary .add (.var "b4")
                        (.binary .mul (.literal ((256 : Nat) : F))
                          (.binary .add (.var "b5")
                            (.binary .mul (.literal ((256 : Nat) : F)) (.var "b6")))))))))))))
      h (.field (n : F)) h := by
    rw [← hRecompF]
    exact evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl
      (evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl (.var rfl))))))
  refine .letValue evRec (bindings := [("rec", .field (n : F))])
    (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue
    (evalExprN_assertEq_refl_fwd (v := .field (n : F)) (by simp [Value.pointerFree]) (.var rfl) (.var rfl))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact .var rfl

/-- Depth-erased `EvalFn` forward completeness for `IxVMIO::read_tag`. -/
theorem ixvmIo_read_tag_fwd {world : World F} {ch key : SourceValue F} {h : Heap F} {n : Nat}
    (hPrep : world.prepare "IxVMIO::read_tag" [ch, key] =
      .ok ([], [("channel", ch), ("key", key)], WitnessIO.ixvmIoReadTagBodyF))
    (hTypedField : ∀ x : F, world.typed .field (.field x) = true)
    (hTypedBytes8 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : F),
      world.typed (Aiur.Generic.Ty.array .field 8).toCore
        (.tuple [.field b0, .field b1, .field b2, .field b3,
                 .field b4, .field b5, .field b6, .field b7]) = true)
    (hU8 : ∀ (b : Nat) (h0 : Heap F), b < 256 →
      EvalFn world "UInt8::from_field" [.field (b : F)] h0 (.field (b : F)) h0)
    (hU8s : ∀ (a b : Nat) (h0 : Heap F), a < 256 → b < 256 →
      EvalFn world "UInt8::from_fields" [.field (a : F), .field (b : F)] h0
        (.tuple [.field (a : F), .field (b : F)]) h0)
    (hn : n < natLimit) :
    ∃ d, EvalFnN world d "IxVMIO::read_tag" [ch, key] h (.field (n : F)) h ∧
         EvalFn world "IxVMIO::read_tag" [ch, key] h (.field (n : F)) h := by
  let a0 := n % 256
  let a1 := (n / 256) % 256
  let a2 := (n / 65536) % 256
  let a3 := (n / 16777216) % 256
  let a4 := (n / 4294967296) % 256
  let a5 := (n / 1099511627776) % 256
  let a6 := (n / 281474976710656) % 256
  obtain ⟨d01, ev01⟩ := EvalFnN.ofEvalFn (hU8s a0 a1 h (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)))
  obtain ⟨d23, ev23⟩ := EvalFnN.ofEvalFn (hU8s a2 a3 h (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)))
  obtain ⟨d45, ev45⟩ := EvalFnN.ofEvalFn (hU8s a4 a5 h (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)))
  obtain ⟨d6, ev6⟩ := EvalFnN.ofEvalFn (hU8 a6 h (Nat.mod_lt _ (by omega)))
  have evFn : EvalFn world "IxVMIO::read_tag" [ch, key] h (.field (n : F)) h := by
    let dMax := max (max d01 d23) (max d45 d6)
    have hlt01 : d01 < dMax + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hlt23 : d23 < dMax + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hlt45 : d45 < dMax + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hlt6 : d6 < dMax + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hN : EvalFnN world (dMax + 1) "IxVMIO::read_tag" [ch, key] h (.field (n : F)) h := by
      refine .intro hPrep ?_
      have hRecompNat :
          a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))))) = n := by
        dsimp only [a0, a1, a2, a3, a4, a5, a6]; unfold natLimit at hn; omega
      have hRecompF :
          (a0 : F) + ((256 : Nat) : F) * ((a1 : F) + ((256 : Nat) : F) *
            ((a2 : F) + ((256 : Nat) : F) * ((a3 : F) + ((256 : Nat) : F) *
              ((a4 : F) + ((256 : Nat) : F) * ((a5 : F) + ((256 : Nat) : F) * (a6 : F)))))) = (n : F) := by
        rw [← hRecompNat]; push_cast; ring
      have hBodyEq : WitnessIO.ixvmIoReadTagBodyF =
          (Lower.letE "tag" (.hint .field (.tuple [Lower.vE "channel", Lower.vE "key"]) "ixvm.io.tag") <|
           .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                              .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
             (.hint (.array .field 8) (Lower.vE "tag") "bytes_le") <|
           Lower.seqE (Lower.callE "UInt8::from_fields" [Lower.vE "b0", Lower.vE "b1"]) <|
           Lower.seqE (Lower.callE "UInt8::from_fields" [Lower.vE "b2", Lower.vE "b3"]) <|
           Lower.seqE (Lower.callE "UInt8::from_fields" [Lower.vE "b4", Lower.vE "b5"]) <|
           Lower.seqE (Lower.callE "UInt8::from_field" [Lower.vE "b6"]) <|
           Lower.seqE (.builtin (.assertEq (Lower.assertion "ixvm.io.tag exceeds 56 bits")) [Lower.vE "b7", Lower.litE 0]) <|
           Lower.letE "rec"
             (Lower.addE (Lower.vE "b0") (.binary .mul (Lower.litE 256)
               (Lower.addE (Lower.vE "b1") (.binary .mul (Lower.litE 256)
                 (Lower.addE (Lower.vE "b2") (.binary .mul (Lower.litE 256)
                   (Lower.addE (Lower.vE "b3") (.binary .mul (Lower.litE 256)
                     (Lower.addE (Lower.vE "b4") (.binary .mul (Lower.litE 256)
                       (Lower.addE (Lower.vE "b5") (.binary .mul (Lower.litE 256) (Lower.vE "b6"))))))))))))) <|
           Lower.seqE (.builtin (.assertEq (Lower.assertion "ixvm.io.tag bytes_le mismatch")) [Lower.vE "rec", Lower.vE "tag"]) <|
           Lower.vE "tag").map (Nat.cast : Nat → F) := rfl
      rw [hBodyEq]
      simp only [Lower.letE, Lower.seqE, Lower.callE, Lower.vE, Lower.litE, Lower.addE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero]
      have evKey : EvalExprN world (dMax + 1) [] [("channel", ch), ("key", key)]
          (.tuple [.var "channel", .var "key"]) h (.tuple [ch, key]) h :=
        .tuple (.cons (.var rfl) (.cons (.var rfl) .nil))
      have hTField : world.typed (Aiur.Generic.Ty.subst [] .field).toCore (.field (n : F)) = true := by
        simpa [Ty.subst, Aiur.Generic.Ty.toCore] using hTypedField (n : F)
      have evTag : EvalExprN world (dMax + 1) [] [("channel", ch), ("key", key)]
          (.hint .field (.tuple [.var "channel", .var "key"]) "ixvm.io.tag") h (.field (n : F)) h := by
        simpa [Constant.toValue, Value.mapAddress] using
          EvalExprN.hint (t := .field) (channel := "ixvm.io.tag") (witness := .field (n : F)) evKey hTField
      refine .letValue evTag (bindings := [("tag", .field (n : F))])
        (by simp [World.matchPattern, matchPatternWith]) ?_
      let cBytes : Constant F :=
        .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (0 : F)]
      have hT8 : world.typed (Aiur.Generic.Ty.subst [] (.array .field 8)).toCore cBytes = true := by
        simpa [Ty.subst, cBytes] using
          hTypedBytes8 (a0 : F) (a1 : F) (a2 : F) (a3 : F) (a4 : F) (a5 : F) (a6 : F) (0 : F)
      have evBytes : EvalExprN world (dMax + 1) [] [("tag", .field (n : F)), ("channel", ch), ("key", key)]
          (.hint (.array .field 8) (.var "tag") "bytes_le") h
          (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                   .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (0 : F)]) h := by
        simpa [cBytes, Constant.toValue, Value.mapAddress] using
          EvalExprN.hint (t := .array .field 8) (channel := "bytes_le") (witness := cBytes) (.var rfl) hT8
      refine .letValue evBytes
        (bindings := [("b0", .field (a0 : F)), ("b1", .field (a1 : F)), ("b2", .field (a2 : F)),
                      ("b3", .field (a3 : F)), ("b4", .field (a4 : F)), ("b5", .field (a5 : F)),
                      ("b6", .field (a6 : F)), ("b7", .field (0 : F))])
        (by simp [World.matchPattern, matchPatternWith, matchListWith]) ?_
      simp only [List.cons_append, List.nil_append]
      refine .letValue (.call hlt01 (.cons (.var rfl) (.cons (.var rfl) .nil))
        (by simpa [instanceName, Instance.symbol] using ev01))
        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
      refine .letValue (.call hlt23 (.cons (.var rfl) (.cons (.var rfl) .nil))
        (by simpa [instanceName, Instance.symbol] using ev23))
        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
      refine .letValue (.call hlt45 (.cons (.var rfl) (.cons (.var rfl) .nil))
        (by simpa [instanceName, Instance.symbol] using ev45))
        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
      refine .letValue (.call hlt6 (.cons (.var rfl) .nil)
        (by simpa [instanceName, Instance.symbol] using ev6))
        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
      refine .letValue
        (evalExprN_assertEq_refl_fwd (v := .field (0 : F)) (by simp [Value.pointerFree]) (.var rfl) .literal)
        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
      have evRec : EvalExprN world (dMax + 1) []
          [("b0", .field (a0 : F)), ("b1", .field (a1 : F)), ("b2", .field (a2 : F)),
           ("b3", .field (a3 : F)), ("b4", .field (a4 : F)), ("b5", .field (a5 : F)),
           ("b6", .field (a6 : F)), ("b7", .field (0 : F)),
           ("tag", .field (n : F)), ("channel", ch), ("key", key)]
          (.binary .add (.var "b0")
            (.binary .mul (.literal ((256 : Nat) : F))
              (.binary .add (.var "b1")
                (.binary .mul (.literal ((256 : Nat) : F))
                  (.binary .add (.var "b2")
                    (.binary .mul (.literal ((256 : Nat) : F))
                      (.binary .add (.var "b3")
                        (.binary .mul (.literal ((256 : Nat) : F))
                          (.binary .add (.var "b4")
                            (.binary .mul (.literal ((256 : Nat) : F))
                              (.binary .add (.var "b5")
                                (.binary .mul (.literal ((256 : Nat) : F)) (.var "b6")))))))))))))
          h (.field (n : F)) h := by
        rw [← hRecompF]
        exact evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl
          (evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl (evalExprN_mulAdd_fwd rfl (.var rfl))))))
      refine .letValue evRec (bindings := [("rec", .field (n : F))])
        (by simp [World.matchPattern, matchPatternWith]) ?_
      refine .letValue
        (evalExprN_assertEq_refl_fwd (v := .field (n : F)) (by simp [Value.pointerFree]) (.var rfl) (.var rfl))
        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
      exact .var rfl
    exact hN.toEvalFn
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn evFn
  exact ⟨d, evN, evFn⟩

/-! ### 2.3 Constructive Forward Completeness for `encodeGenVal` Stream Readers (`read_u8`, `read_u32`, `read_u64`) -/

/-- **Constructive `EvalFnN` + `EvalFn` forward completeness for `read_u8`** on any witness stream
matching `encodeGenVal P cert (.word .w8) (.lit (.nat n))`. -/
theorem genReadU8_encodeGenVal_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream rest : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {pos n : Nat} (hn : n < 256)
    (hDrop : stream.drop pos = encodeGenVal P cert (.word .w8) (.lit (.nat n)) ++ rest)
    (h : Heap F) :
    ∃ d, EvalFnN world d (qualified genReadU8Name) [.field (pos : F)] h (.field (n : F)) h ∧
         EvalFn world (qualified genReadU8Name) [.field (pos : F)] h (.field (n : F)) h := by
  simp only [encodeGenVal, repOf, List.singleton_append] at hDrop
  obtain ⟨hAt, _⟩ := getElem?_of_drop_cons hDrop
  obtain ⟨dRaw, evRaw⟩ := EvalFnN.ofEvalFn (hStream pos n h hAt)
  obtain ⟨dU8, evU8⟩ := EvalFnN.ofEvalFn (hfwd.u8_from_field_fwd n h hn)
  have hprep := hfwd.readU8 [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  have hqRaw : qualifyName genReadRawName = qualified genReadRawName := by decide
  have hqU8 : qualifyName "UInt8::from_field" = "UInt8::from_field" := by decide
  have evN : EvalFnN world (max dRaw dU8 + 1) (qualified genReadU8Name) [.field (pos : F)] h (.field (n : F)) h := by
    refine .intro hprep ?_
    simp only [genReadU8Body, Lower.letE, Lower.seqE, Lower.callE, Lower.vE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, hqRaw, hqU8]
    refine .letValue
      (.call (Nat.lt_succ_of_le (Nat.le_max_left _ _)) (.cons (.var rfl) .nil)
        (by simpa [instanceName, Instance.symbol] using evRaw))
      (bindings := [("x", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call (Nat.lt_succ_of_le (Nat.le_max_right _ _)) (.cons (.var rfl) .nil)
        (by simpa [instanceName, Instance.symbol] using evU8))
      (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
    exact .var rfl
  exact ⟨max dRaw dU8 + 1, evN, evN.toEvalFn⟩

/-- **Constructive `EvalFnN` + `EvalFn` forward completeness for `read_u32`** on any witness stream
matching `encodeGenVal P cert (.word .w32) (.lit (.nat n))`. -/
theorem genReadU32_encodeGenVal_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream rest : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    (hw : certUsesW32 P cert = true)
    {pos n : Nat} (hn : n < 2 ^ 32)
    (hDrop : stream.drop pos = encodeGenVal P cert (.word .w32) (.lit (.nat n)) ++ rest)
    (h : Heap F) :
    ∃ d w, isU32Val n w ∧
      EvalFnN world d (qualified genReadU32Name) [.field (pos : F)] h w h ∧
      EvalFn world (qualified genReadU32Name) [.field (pos : F)] h w h := by
  simp only [encodeGenVal, repOf, genU32Bytes, List.cons_append, List.nil_append] at hDrop
  obtain ⟨hAt0, hD1⟩ := getElem?_of_drop_cons hDrop
  obtain ⟨hAt1, hD2⟩ := getElem?_of_drop_cons hD1
  obtain ⟨hAt2, hD3⟩ := getElem?_of_drop_cons hD2
  obtain ⟨hAt3, _⟩ := getElem?_of_drop_cons hD3
  let b0 := n % 256
  let b1 := (n / 256) % 256
  let b2 := (n / 65536) % 256
  let b3 := (n / 16777216) % 256
  let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hw32 : isU32Val n w :=
    ⟨b0, b1, b2, b3, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), by unfold U32.pack; dsimp only [b0, b1, b2, b3]; omega, rfl⟩
  obtain ⟨hFn, hFF⟩ := hfwd.readU32 hw
  obtain ⟨d0, ev0⟩ := EvalFnN.ofEvalFn (hStream pos b0 h hAt0)
  obtain ⟨d1, ev1⟩ := EvalFnN.ofEvalFn (hStream (pos + 1) b1 h hAt1)
  obtain ⟨d2, ev2⟩ := EvalFnN.ofEvalFn (hStream (pos + 2) b2 h (by simpa [Nat.add_assoc] using hAt2))
  obtain ⟨d3, ev3⟩ := EvalFnN.ofEvalFn (hStream (pos + 3) b3 h (by simpa [Nat.add_assoc] using hAt3))
  obtain ⟨dFF, evFF⟩ := EvalFnN.ofEvalFn (hFF n w h hw32)
  let dMax := max (max (max d0 d1) (max d2 d3)) dFF
  have hlt0 : d0 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt1 : d1 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt2 : d2 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt3 : d3 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hltFF : dFF < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hprep := hFn [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  have hqRaw : qualifyName genReadRawName = qualified genReadRawName := by decide
  have hq32 : qualifyName "UInt32::from_fields" = "UInt32::from_fields" := by decide
  have evN : EvalFnN world (dMax + 1) (qualified genReadU32Name) [.field (pos : F)] h w h := by
    refine .intro hprep ?_
    simp only [genReadU32Body, Lower.letE, Lower.callE, Lower.vE, Lower.litE, Lower.addE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, hqRaw, hq32]
    refine .letValue
      (.call hlt0 (.cons (.var rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev0))
      (bindings := [("b0", .field (b0 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt1 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev1))
      (bindings := [("b1", .field (b1 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt2 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev2))
      (bindings := [("b2", .field (b2 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt3 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev3))
      (bindings := [("b3", .field (b3 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    exact .call hltFF
      (.cons (.array (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using evFF)
  exact ⟨dMax + 1, w, hw32, evN, evN.toEvalFn⟩

/-- **Constructive `EvalFnN` + `EvalFn` forward completeness for `read_u64`** on any witness stream
matching `encodeGenVal P cert (.word .w64) (.lit (.nat n))`. -/
theorem genReadU64_encodeGenVal_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream rest : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    (hw : certUsesW64 P cert = true)
    {pos n : Nat} (hn : n < 2 ^ 64)
    (hDrop : stream.drop pos = encodeGenVal P cert (.word .w64) (.lit (.nat n)) ++ rest)
    (h : Heap F) :
    ∃ d w, isU64Val n w ∧
      EvalFnN world d (qualified genReadU64Name) [.field (pos : F)] h w h ∧
      EvalFn world (qualified genReadU64Name) [.field (pos : F)] h w h := by
  simp only [encodeGenVal, repOf, genU64Bytes, List.cons_append, List.nil_append] at hDrop
  obtain ⟨hAt0, hD1⟩ := getElem?_of_drop_cons hDrop
  obtain ⟨hAt1, hD2⟩ := getElem?_of_drop_cons hD1
  obtain ⟨hAt2, hD3⟩ := getElem?_of_drop_cons hD2
  obtain ⟨hAt3, hD4⟩ := getElem?_of_drop_cons hD3
  obtain ⟨hAt4, hD5⟩ := getElem?_of_drop_cons hD4
  obtain ⟨hAt5, hD6⟩ := getElem?_of_drop_cons hD5
  obtain ⟨hAt6, hD7⟩ := getElem?_of_drop_cons hD6
  obtain ⟨hAt7, _⟩ := getElem?_of_drop_cons hD7
  let b0 := n % 256
  let b1 := (n / 256) % 256
  let b2 := (n / 65536) % 256
  let b3 := (n / 16777216) % 256
  let b4 := (n / 4294967296) % 256
  let b5 := (n / 1099511627776) % 256
  let b6 := (n / 281474976710656) % 256
  let b7 := (n / 72057594037927936) % 256
  let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                                   .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]
  have hw64 : isU64Val n w :=
    ⟨b0, b1, b2, b3, b4, b5, b6, b7,
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      by unfold U64.pack; dsimp only [b0, b1, b2, b3, b4, b5, b6, b7]; omega, rfl⟩
  obtain ⟨hFn, hFF⟩ := hfwd.readU64 hw
  obtain ⟨d0, ev0⟩ := EvalFnN.ofEvalFn (hStream pos b0 h hAt0)
  obtain ⟨d1, ev1⟩ := EvalFnN.ofEvalFn (hStream (pos + 1) b1 h hAt1)
  obtain ⟨d2, ev2⟩ := EvalFnN.ofEvalFn (hStream (pos + 2) b2 h (by simpa [Nat.add_assoc] using hAt2))
  obtain ⟨d3, ev3⟩ := EvalFnN.ofEvalFn (hStream (pos + 3) b3 h (by simpa [Nat.add_assoc] using hAt3))
  obtain ⟨d4, ev4⟩ := EvalFnN.ofEvalFn (hStream (pos + 4) b4 h (by simpa [Nat.add_assoc] using hAt4))
  obtain ⟨d5, ev5⟩ := EvalFnN.ofEvalFn (hStream (pos + 5) b5 h (by simpa [Nat.add_assoc] using hAt5))
  obtain ⟨d6, ev6⟩ := EvalFnN.ofEvalFn (hStream (pos + 6) b6 h (by simpa [Nat.add_assoc] using hAt6))
  obtain ⟨d7, ev7⟩ := EvalFnN.ofEvalFn (hStream (pos + 7) b7 h (by simpa [Nat.add_assoc] using hAt7))
  obtain ⟨dFF, evFF⟩ := EvalFnN.ofEvalFn (hFF n w h hw64)
  let dMax := max (max (max (max d0 d1) (max d2 d3)) (max (max d4 d5) (max d6 d7))) dFF
  have hlt0 : d0 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt1 : d1 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt2 : d2 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt3 : d3 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt4 : d4 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt5 : d5 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt6 : d6 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hlt7 : d7 < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hltFF : dFF < dMax + 1 := Nat.lt_succ_of_le (by dsimp only [dMax]; omega)
  have hprep := hFn [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  have hqRaw : qualifyName genReadRawName = qualified genReadRawName := by decide
  have hq64 : qualifyName "UInt64::from_fields" = "UInt64::from_fields" := by decide
  have evN : EvalFnN world (dMax + 1) (qualified genReadU64Name) [.field (pos : F)] h w h := by
    refine .intro hprep ?_
    simp only [genReadU64Body, Lower.letE, Lower.callE, Lower.vE, Lower.litE, Lower.addE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, hqRaw, hq64]
    refine .letValue
      (.call hlt0 (.cons (.var rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev0))
      (bindings := [("b0", .field (b0 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt1 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev1))
      (bindings := [("b1", .field (b1 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt2 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev2))
      (bindings := [("b2", .field (b2 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt3 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev3))
      (bindings := [("b3", .field (b3 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt4 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev4))
      (bindings := [("b4", .field (b4 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt5 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev5))
      (bindings := [("b5", .field (b5 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt6 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev6))
      (bindings := [("b6", .field (b6 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    refine .letValue
      (.call hlt7 (.cons (evalExprN_add_nat_fwd rfl) .nil) (by simpa [instanceName, Instance.symbol] using ev7))
      (bindings := [("b7", .field (b7 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
    exact .call hltFF
      (.cons (.array (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl)
        (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))))))))) .nil)
      (by simpa [instanceName, Instance.symbol] using evFF)
  exact ⟨dMax + 1, w, hw64, evN, evN.toEvalFn⟩

/-! ### 2.4 Depth-Indexed & Check-Driven `aliasEntry` Forward Completeness -/

private theorem evalArgsN_vars_of_zip_fwd {world : World F} {d : Nat}
    {locals : Environment F Nat} {ks : List String} {vs : List (SourceValue F)}
    (hlookup : ∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v))
    (hlen : ks.length = vs.length) (h : Heap F) :
    EvalArgsN world d [] locals (ks.map fun n => (Aiur.Generic.Expr.var n : Aiur.Generic.Expr F)) h vs h := by
  induction ks generalizing vs with
  | nil => cases vs with | nil => exact .nil | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact .cons (.var (hlookup k v (by simp)))
        (ih (fun k' v' hm => hlookup k' v' (by simp [hm])) hlen)

omit [DecidableEq F] in
private theorem map_vE_cast (paramNames : List String) :
    (paramNames.map Lower.vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      paramNames.map (fun n => (Aiur.Generic.Expr.var n : Aiur.Generic.Expr F)) := by
  induction paramNames with
  | nil => rfl
  | cons _ rest ih => simp [Lower.vE, Aiur.Generic.Expr.map, ih]

/-- **Depth-indexed forward completeness of passthrough `aliasEntry` (`assertOk = false`)**. -/
theorem aliasEntry_passthrough_complete_N
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {vs : List (SourceValue F)} {d : Nat}
    (hDistinct : paramNames.Nodup)
    (hlen : vs.length = paramNames.length)
    (hPrep : world.prepare aliasQName vs = .ok ([], paramNames.zip vs,
      ((CompressionIntrinsics.aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F))))
    {h h' : Heap F} {r : SourceValue F}
    (evTarget : EvalFnN world d targetQName vs h r h') :
    EvalFnN world (d + 1) aliasQName vs h r h' := by
  have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
    fun _ _ hm => TypedBackward.find?_zip_of_nodup hDistinct hm
  have evArgs : EvalArgsN world (d + 1) [] (paramNames.zip vs)
      ((paramNames.map Lower.vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) h vs h := by
    rw [map_vE_cast]; exact evalArgsN_vars_of_zip_fwd hlookup hlen.symm h
  refine .intro hPrep ?_
  simp only [CompressionIntrinsics.aliasEntryBody, Bool.false_eq_true, ↓reduceIte,
    Lower.callE, Aiur.Generic.Expr.map]
  exact .call (Nat.lt_succ_self d) evArgs (by simpa [instanceName, Instance.symbol] using evTarget)

/-- **Depth-indexed forward completeness of `--assert-ok` `aliasEntry` (`assertOk = true`)**. -/
theorem aliasEntry_assertOk_complete_N
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {vs : List (SourceValue F)} {d : Nat}
    (hDistinct : paramNames.Nodup)
    (hlen : vs.length = paramNames.length)
    (hPrep : world.prepare aliasQName vs = .ok ([], paramNames.zip vs,
      ((CompressionIntrinsics.aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F))))
    {h h' : Heap F}
    (evTarget : EvalFnN world d targetQName vs h (.field 1) h') :
    EvalFnN world (d + 1) aliasQName vs h (.tuple []) h' := by
  have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
    fun _ _ hm => TypedBackward.find?_zip_of_nodup hDistinct hm
  have evArgs : EvalArgsN world (d + 1) [] (paramNames.zip vs)
      ((paramNames.map Lower.vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) h vs h := by
    rw [map_vE_cast]; exact evalArgsN_vars_of_zip_fwd hlookup hlen.symm h
  refine .intro hPrep ?_
  simp only [CompressionIntrinsics.aliasEntryBody, ↓reduceIte, Lower.callE, Lower.litE,
    Aiur.Generic.Expr.map, List.map, Nat.cast_one]
  refine .builtin (.cons (.call (Nat.lt_succ_self d) evArgs
      (by simpa [instanceName, Instance.symbol] using evTarget)) (.cons .literal .nil)) ?_
  simp [Builtin.apply, evalAssertEq, Value.pointerFree]

/-- **Check-driven forward completeness of `aliasEntry` (`aliasEntry_complete_of_check`)**:
when `CompressionIntrinsics.checkAliasEntry s spec = true` holds on `s : Generic.Source F` and
the arguments `vs` match the wrapper's parameter types and `wellFormed`, any `EvalFnN` of
`spec.targetEntry` constructively lifts to `spec.entry` (passthrough or `--assert-ok`). -/
theorem aliasEntry_complete_of_check
    {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    (hWrap : spec.hasWrapper = true)
    (hChk : CompressionIntrinsics.checkAliasEntry s spec = true)
    {vs : List (SourceValue F)} {d : Nat} {h h' : Heap F} {r : SourceValue F}
    (hArgOk : ∀ fDecl, s.program.findFunction? spec.entry = some fDecl →
      fDecl.params.map (fun (_, t) => t.toCore) = vs.map Value.type ∧
      (vs.map (Generic.wellFormed s.program.enum?)).all id = true)
    (hOkRes : spec.assertOk = true → r = .field 1)
    (evTarget : EvalFnN s.world d spec.targetEntry vs h r h') :
    EvalFnN s.world (d + 1) spec.entry vs h (if spec.assertOk then .tuple [] else r) h' ∧
    EvalFn s.world spec.entry vs h (if spec.assertOk then .tuple [] else r) h' := by
  unfold CompressionIntrinsics.checkAliasEntry at hChk
  simp only [hWrap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hChk
  obtain ⟨⟨hNoDollar, hDistB⟩, hFind⟩ := hChk
  have hDistinct : spec.paramNames.Nodup := (Lower.allDistinct_iff_nodup spec.paramNames).mp hDistB
  cases hf : s.program.findFunction? spec.entry with
  | none => rw [hf] at hFind; cases hFind
  | some fDecl =>
    rw [hf] at hFind
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hFind
    obtain ⟨⟨hTp, hPNames⟩, hBody⟩ := hFind
    obtain ⟨hTys, hWf⟩ := hArgOk fDecl hf
    have hof : (Instance.ofSymbol spec.entry).toOption = some ⟨spec.entry, []⟩ := by
      unfold Instance.ofSymbol
      cases hl : spec.entry.toList with
      | nil => rfl
      | cons c rest =>
        have hne : c ≠ '$' := fun hc => hNoDollar (by simp [hl, hc])
        simp [hne, Except.toOption]
    have hsf : s.program.sourceFunction? spec.entry =
        some { types := [], params := fDecl.params.map fun (n, t) => (n, t.toCore), body := fDecl.body } := by
      unfold Aiur.Generic.Program.sourceFunction?
      simp only [bind, Option.bind, pure]
      rw [hof]; dsimp only
      rw [hf]; dsimp only
      rw [hTp]
      simp [Aiur.Generic.arguments, Except.toOption, Aiur.Generic.Ty.subst_nil]
    have hPrep : s.world.prepare spec.entry vs = .ok ([], spec.paramNames.zip vs,
        ((CompressionIntrinsics.aliasEntryBody spec.targetEntry spec.paramNames spec.assertOk).map
          (Nat.cast : Nat → F))) := by
      simp only [Generic.Source.world, Generic.sourceWorld, hsf, Generic.SourceFunction.prepare,
        List.map_map, Function.comp_def]
      have hTys' : List.map (fun x => x.2.toCore) fDecl.params = List.map Value.type vs := hTys
      have hFst : List.map Prod.fst fDecl.params = spec.paramNames := hPNames
      simp only [hTys', hWf, and_self, ↓reduceIte, hFst, hBody]
    have hlen : vs.length = spec.paramNames.length := by
      have h1 := congrArg List.length hTys
      simp only [List.length_map] at h1
      have h2 := congrArg List.length hPNames
      simp only [List.length_map] at h2
      omega
    cases ha : spec.assertOk with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hPrep ⊢
      have evN := aliasEntry_passthrough_complete_N hDistinct hlen hPrep evTarget
      exact ⟨evN, evN.toEvalFn⟩
    | true =>
      simp only [ha, ↓reduceIte] at hPrep ⊢
      have hr1 := hOkRes ha; subst hr1
      have evN := aliasEntry_assertOk_complete_N hDistinct hlen hPrep evTarget
      exact ⟨evN, evN.toEvalFn⟩

/-! ### 2.5 Heap Sanitization (`scrubObjBNHeap`) & `paramsEntry_linked_forward` -/

/-- Pure sanitizer replacing any `Prog::Obj::BN` constructor with `Prog::Obj::E`.
Leaves every `TVR` / `VR` / `BytesRep` value (and every reachable cell of `TVRs`) untouched. -/
def scrubObjBNVal : SourceValue F → SourceValue F
  | .field x => .field x
  | .ptr t a => .ptr t a
  | .tuple vs => .tuple (vs.map scrubObjBNVal)
  | .construct e c vs =>
    if e == Lower.objQName && c == "BN" then .construct Lower.objQName "E" []
    else .construct e c (vs.map scrubObjBNVal)
termination_by v => sizeOf v
decreasing_by
  all_goals (simp_wf; have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Pointwise `scrubObjBNVal` over a heap. -/
def scrubObjBNHeap (h : Heap F) : Heap F :=
  h.map scrubObjBNVal

omit [Field F] [DecidableEq F] in
private theorem noObjBNVal_scrubObjBNVal :
    ∀ (v : SourceValue F), noObjBNVal (scrubObjBNVal v) = true
  | .field _ => by simp [scrubObjBNVal, noObjBNVal]
  | .ptr _ _ => by simp [scrubObjBNVal, noObjBNVal]
  | .tuple vs => by
    simp only [scrubObjBNVal, noObjBNVal]
    have hgo : ∀ (l : List (SourceValue F)),
        (∀ x ∈ l, sizeOf x < 1 + sizeOf vs) → noObjBNVals (l.map scrubObjBNVal) = true := by
      intro l hsz; induction l with
      | nil => rfl
      | cons hd tl ih =>
        have hlt : sizeOf hd < 1 + sizeOf vs := hsz hd List.mem_cons_self
        simp only [List.map_cons, noObjBNVals, Bool.and_eq_true]
        exact ⟨noObjBNVal_scrubObjBNVal hd, ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))⟩
    exact hgo vs (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
  | .construct e c vs => by
    simp only [scrubObjBNVal]
    by_cases hbn : (e == Lower.objQName && c == "BN") = true
    · simp only [hbn, ↓reduceIte, noObjBNVal, noObjBNVals]; decide
    · simp only [hbn, Bool.false_eq_true, ↓reduceIte, noObjBNVal, Bool.not_false, Bool.true_and]
      have hgo : ∀ (l : List (SourceValue F)),
          (∀ x ∈ l, sizeOf x < 1 + sizeOf e + sizeOf c + sizeOf vs) →
          noObjBNVals (l.map scrubObjBNVal) = true := by
        intro l hsz; induction l with
        | nil => rfl
        | cons hd tl ih =>
          have hlt : sizeOf hd < 1 + sizeOf e + sizeOf c + sizeOf vs := hsz hd List.mem_cons_self
          simp only [List.map_cons, noObjBNVals, Bool.and_eq_true]
          exact ⟨noObjBNVal_scrubObjBNVal hd, ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))⟩
      exact hgo vs (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
termination_by v => sizeOf v

omit [Field F] [DecidableEq F] in
private theorem noObjBNHeap_scrubObjBNHeap (h : Heap F) :
    noObjBNHeap (scrubObjBNHeap h) = true := by
  unfold noObjBNHeap scrubObjBNHeap
  induction h with
  | nil => rfl
  | cons hd tl ih => simp [noObjBNVals, noObjBNVal_scrubObjBNVal, ih]

omit [Field F] [DecidableEq F] in
private theorem scrubObjBNVal_eq_of_noObjBN :
    ∀ {v : SourceValue F}, noObjBNVal v = true → scrubObjBNVal v = v
  | .field _, _ => by simp [scrubObjBNVal]
  | .ptr _ _, _ => by simp [scrubObjBNVal]
  | .tuple vs, h => by
    simp only [noObjBNVal] at h
    simp only [scrubObjBNVal, Value.tuple.injEq]
    have hgo : ∀ (l : List (SourceValue F)),
        noObjBNVals l = true → (∀ x ∈ l, sizeOf x < 1 + sizeOf vs) →
        l.map scrubObjBNVal = l := by
      intro l hl hsz; induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [noObjBNVals, Bool.and_eq_true] at hl
        have hlt : sizeOf hd < 1 + sizeOf vs := hsz hd List.mem_cons_self
        simp only [List.map_cons, scrubObjBNVal_eq_of_noObjBN hl.1,
          ih hl.2 (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    exact hgo vs h (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
  | .construct e c vs, h => by
    simp only [noObjBNVal, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [scrubObjBNVal, h.1, Bool.false_eq_true, ↓reduceIte, Value.construct.injEq,
      true_and]
    have hgo : ∀ (l : List (SourceValue F)),
        noObjBNVals l = true → (∀ x ∈ l, sizeOf x < 1 + sizeOf e + sizeOf c + sizeOf vs) →
        l.map scrubObjBNVal = l := by
      intro l hl hsz; induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [noObjBNVals, Bool.and_eq_true] at hl
        have hlt : sizeOf hd < 1 + sizeOf e + sizeOf c + sizeOf vs := hsz hd List.mem_cons_self
        simp only [List.map_cons, scrubObjBNVal_eq_of_noObjBN hl.1,
          ih hl.2 (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    exact hgo vs h.2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
termination_by v => sizeOf v

omit [Field F] [DecidableEq F] in
private theorem scrubObjBNHeap_getElem?_of_noObjBN {h : Heap F} {addr : Nat} {w : SourceValue F}
    (hAt : h[addr]? = some w) (hno : noObjBNVal w = true) :
    (scrubObjBNHeap h)[addr]? = some w := by
  simp only [scrubObjBNHeap, List.getElem?_map, hAt, Option.map_some, scrubObjBNVal_eq_of_noObjBN hno]

omit [Field F] [DecidableEq F] in
private theorem dataQName_ne_objQName (d : Nat) : dataQName d ≠ Lower.objQName := by
  intro heq
  have h := congrArg (fun s => s.toList[6]?) heq
  simp [dataQName, TypedRep.dataName, Lower.qualified, Lower.moduleName, Lower.objQName, Lower.objName,
    String.toList_append] at h

omit [Field F] [DecidableEq F] in
private theorem enumQName_ne_objQName (ind : IxCC.Src.CId) : enumQName ind ≠ Lower.objQName := by
  intro heq
  have h := congrArg (fun s => s.toList[6]?) heq
  simp [enumQName, TypedRep.enumName, Lower.qualified, Lower.moduleName, Lower.objQName, Lower.objName,
    String.toList_append] at h

omit [DecidableEq F] in
private theorem BytesRep_noObjBN_and_scrub {h : Heap F} :
    ∀ {bs : List UInt8} {w : SourceValue F},
      BytesRep Lower.bytesQName h bs w →
      noObjBNVal w = true ∧
      BytesRep Lower.bytesQName (scrubObjBNHeap h) bs w ∧
      HeapValRel (scrubObjBNHeap h) h w w
  | [], _, .nil => ⟨by simp [noObjBNVal, noObjBNVals, Lower.bytesQName, Lower.objQName,
      Lower.qualified, Lower.moduleName, Lower.bytesName, Lower.objName],
      .nil, .construct .nil⟩
  | b :: _, _, .cons (addr := addr) hAt htl => by
    obtain ⟨hnoTl, hScrubTl, hRelTl⟩ := BytesRep_noObjBN_and_scrub htl
    have hAtS := scrubObjBNHeap_getElem?_of_noObjBN hAt hnoTl
    have hno : noObjBNVal (.construct Lower.bytesQName "Cons"
        [.field (b.toNat : F), .ptr (.enum Lower.bytesQName) addr]) = true := by
      simp [noObjBNVal, noObjBNVals]
    refine ⟨hno, .cons hAtS hScrubTl, .construct (.cons (.field _) (.cons ?_ .nil))⟩
    exact .ptr hAtS hAt htl.type_eq htl.type_eq hRelTl

omit [DecidableEq F] in
mutual

private theorem VR_noObjBN_and_scrub {P : Program} {h : Heap F} :
    ∀ {v : Fir.Val} {w : SourceValue F},
      VR P Lower.objQName Lower.bytesQName h v w →
      noObjBNVal w = true ∧
      VR P Lower.objQName Lower.bytesQName (scrubObjBNHeap h) v w ∧
      HeapValRel (scrubObjBNHeap h) h w w
  | _, _, .nat small => ⟨by simp [noObjBNVal, noObjBNVals], .nat small, .construct (.cons (.field _) .nil)⟩
  | _, _, .erased => ⟨by simp [noObjBNVal, noObjBNVals], .erased, .construct .nil⟩
  | _, _, .str hbytes => by
    obtain ⟨hnoB, hScrubB, hRelB⟩ := BytesRep_noObjBN_and_scrub hbytes
    exact ⟨by simp [noObjBNVal, noObjBNVals, hnoB], .str hScrubB, .construct (.cons hRelB .nil)⟩
  | _, _, .ctor (c := c) (idx := idx) atIdx keyEq arityEq fields => by
    obtain ⟨hnoFs, hScrubFs, hRelFs⟩ := VRs_noObjBN_and_scrub fields
    have hne : Lower.ctorNameOf idx c.key ≠ "BN" := ctorNameOf_ne_BN idx c.key
    exact ⟨by simp [noObjBNVal, hne, hnoFs], .ctor atIdx keyEq arityEq hScrubFs, .construct hRelFs⟩

private theorem VRs_noObjBN_and_scrub {P : Program} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      VRs P Lower.objQName Lower.bytesQName h vs ps →
      noObjBNVals ps = true ∧
      VRs P Lower.objQName Lower.bytesQName (scrubObjBNHeap h) vs ps ∧
      List.Forall₂ (HeapValRel (scrubObjBNHeap h) h) ps ps
  | [], [], .nil => ⟨rfl, .nil, .nil⟩
  | _ :: _, _ :: _, .cons hAt hd tl => by
    obtain ⟨hnoHd, hScrubHd, hRelHd⟩ := VR_noObjBN_and_scrub hd
    obtain ⟨hnoTl, hScrubTl, hRelTl⟩ := VRs_noObjBN_and_scrub tl
    have hAtS := scrubObjBNHeap_getElem?_of_noObjBN hAt hnoHd
    exact ⟨by simp [noObjBNVals, noObjBNVal, hnoTl],
      .cons hAtS hScrubHd hScrubTl,
      .cons (.ptr hAtS hAt hd.type_eq hd.type_eq hRelHd) hRelTl⟩

end

omit [DecidableEq F] in
mutual

private theorem TVR_noObjBN_and_scrub {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F} :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      TVR P cert feat h r v w →
      noObjBNVal w = true ∧
      TVR P cert feat (scrubObjBNHeap h) r v w ∧
      HeapValRel (scrubObjBNHeap h) h w w
  | _, _, _, .irr => ⟨rfl, .irr, .tuple .nil⟩
  | _, _, _, .nat hs => ⟨rfl, .nat hs, .field _⟩
  | _, _, _, .w8 hs => ⟨rfl, .w8 hs, .field _⟩
  | _, _, _, .w16 hs => ⟨rfl, .w16 hs, .field _⟩
  | _, _, _, .w32 hw =>
    have hpf : Value.pointerFree _ = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Value.pointerFree]
    have hno : noObjBNVal _ = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw; rfl
    ⟨hno, .w32 hw, HeapValRel.ofPointerFree hpf⟩
  | _, _, _, .w64 hw =>
    have hpf : Value.pointerFree _ = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Value.pointerFree]
    have hno : noObjBNVal _ = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw; rfl
    ⟨hno, .w64 hw, HeapValRel.ofPointerFree hpf⟩
  | _, _, _, .enumVal (ind := ind) he hm hi hk ha =>
    ⟨by simp [noObjBNVal, noObjBNVals, enumQName_ne_objQName ind],
     .enumVal he hm hi hk ha, .construct .nil⟩
  | _, _, _, .dataVal (d := d) hnp hd hc hi hk ha hl flds => by
    obtain ⟨hnoFs, hScrubFs, hRelFs⟩ := TVRDataFields_noObjBN_and_scrub flds
    exact ⟨by simp [noObjBNVal, dataQName_ne_objQName d, hnoFs],
      .dataVal hnp hd hc hi hk ha hl hScrubFs, .construct hRelFs⟩
  | _, _, _, .dataPtrVal (d := d) (c := c) (idx := idx) (ws := ws) hp hAt hd hc hi hk ha hl flds => by
    obtain ⟨hnoFs, hScrubFs, hRelFs⟩ := TVRDataFields_noObjBN_and_scrub flds
    have hnoNode : noObjBNVal (.construct (dataQName d) (Lower.ctorNameOf idx c.key) ws) = true := by
      simp [noObjBNVal, dataQName_ne_objQName d, hnoFs]
    have hAtS := scrubObjBNHeap_getElem?_of_noObjBN hAt hnoNode
    exact ⟨rfl, .dataPtrVal hp hAtS hd hc hi hk ha hl hScrubFs,
      .ptr hAtS hAt (by simp) (by simp) (.construct hRelFs)⟩
  | _, _, _, .obj hvr => by
    obtain ⟨hno, hScrub, hRel⟩ := VR_noObjBN_and_scrub hvr
    exact ⟨hno, .obj hScrub, hRel⟩

private theorem TVRDataFields_noObjBN_and_scrub {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} :
    ∀ {owner : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRDataFields P cert feat h owner fl vs ws →
      noObjBNVals ws = true ∧
      TVRDataFields P cert feat (scrubObjBNHeap h) owner fl vs ws ∧
      List.Forall₂ (HeapValRel (scrubObjBNHeap h) h) ws ws
  | _, [], [], [], .nil => ⟨rfl, .nil, .nil⟩
  | _, _ :: _, _ :: _, _ :: _, .consInline hnp hd tl => by
    obtain ⟨hnoHd, hScrubHd, hRelHd⟩ := TVR_noObjBN_and_scrub hd
    obtain ⟨hnoTl, hScrubTl, hRelTl⟩ := TVRDataFields_noObjBN_and_scrub tl
    exact ⟨by simp [noObjBNVals, hnoHd, hnoTl], .consInline hnp hScrubHd hScrubTl, .cons hRelHd hRelTl⟩
  | _, _ :: _, _ :: _, _ :: _, .consPtr hp hAt hd tl => by
    obtain ⟨hnoHd, hScrubHd, hRelHd⟩ := TVR_noObjBN_and_scrub hd
    obtain ⟨hnoTl, hScrubTl, hRelTl⟩ := TVRDataFields_noObjBN_and_scrub tl
    have hAtS := scrubObjBNHeap_getElem?_of_noObjBN hAt hnoHd
    exact ⟨by simp [noObjBNVals, noObjBNVal, hnoTl],
      .consPtr hp hAtS hScrubHd hScrubTl,
      .cons (.ptr hAtS hAt rfl rfl hRelHd) hRelTl⟩

end

omit [DecidableEq F] in
private theorem TVRs_noObjBN_and_scrub {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRs P cert feat h rs vs ws →
      noObjBNVals ws = true ∧
      TVRs P cert feat (scrubObjBNHeap h) rs vs ws ∧
      List.Forall₂ (HeapValRel (scrubObjBNHeap h) h) ws ws
  | [], [], [], .nil => ⟨rfl, .nil, .nil⟩
  | _ :: _, _ :: _, _ :: _, .cons hd tl => by
    obtain ⟨hnoHd, hScrubHd, hRelHd⟩ := TVR_noObjBN_and_scrub hd
    obtain ⟨hnoTl, hScrubTl, hRelTl⟩ := TVRs_noObjBN_and_scrub tl
    exact ⟨by simp [noObjBNVals, hnoHd, hnoTl], .cons hScrubHd hScrubTl, .cons hRelHd hRelTl⟩

omit [DecidableEq F] in
private theorem btvrs_of_tvrs {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {h : Heap F} {f : FunId}
    (hfok : BigNatWholeProof.fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hpm : BigNatWholeProof.fastPtrMatch P cert (scanFeatures P) plan (bigFast P cert) = true) :
    ∀ {ps : List Var} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ p ∈ ps, plan.isBigVar f p = false ∧
        (bigFast P cert).repOf ((cert.fn f).var p) = repOf P cert (scanFeatures P) ((cert.fn f).var p)) →
      TVRs P cert (scanFeatures P) h (ps.map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws →
      BTVRs P cert plan (bigFast P cert) h (ps.map fun p => varBigRep P cert plan f p) vs ws
  | [], [], [], _, .nil => .nil
  | p :: ps, _ :: _, _ :: _, hall, .cons hd tl => by
    obtain ⟨hnb, hrep⟩ := hall p List.mem_cons_self
    have hvarEq : varBigRep P cert plan f p = .base (repOf P cert (scanFeatures P) ((cert.fn f).var p)) := by
      simp only [varBigRep, hnb, Bool.false_eq_true, ↓reduceIte, hrep]
      cases repOf P cert (scanFeatures P) ((cert.fn f).var p) <;> rfl
    rw [List.map_cons, hvarEq]
    exact .cons (btvr_of_tvr hfok hpm hd)
      (btvrs_of_tvrs hfok hpm (fun q hq => hall q (List.mem_cons_of_mem _ hq)) tl)

/-- **Headline Linked Structured-Parameter Entry Forward Simulation (`paramsEntry_linked_forward`)**:
composes:
1. `ParamsEntry.genParamsEntry_forward` (structured `ShapeCert` inputs serialized by `encodeGenVals`),
2. `BigNatForward.typed_forward_sound_big` (whole-program `BigNatLower` forward simulation), and
3. `evalFn_certifiedLinkFns_forward` (Square 5 5-pass certified linker transport),
so ANY structured `ShapeCert`-typed input serialized by `encodeGenVals` evaluates constructively
through the **linked** `ParamsEntry` wrapper to the `BTVR` representation of `v`! -/
theorem paramsEntry_linked_forward
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {plan : BigNatPlan}
    {sOrig sRun : Generic.Source F}
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (fc : FieldCompatible64 F)
    (hcore : coreProgram P cert = true)
    (hcert : genCertOk P cert = true)
    (fw : BigNatForwardWorld P cert sched lpOrig plan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P cert plan)
    (hActive : ∀ hstd, fw.lowered = .standard hstd → plan.isEmpty = false)
    (hpm : BigNatWholeProof.fastPtrMatch P cert (scanFeatures P) plan (bigFast P cert) = true)
    (hfwd : GenReadersFwdWorld sOrig.world P cert)
    {rootIdx : Nat} {root : FunId} {fd : Fun}
    (hroot : P.exports[rootIdx]? = some root)
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hNotBigParams : ∀ p ∈ fd.params.map Prod.fst, plan.isBigVar root p = false)
    (hentry : GenWorldProvidesFieldFn sOrig.world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body))
    {args : List Fir.Val} {k : Nat} {v : Fir.Val}
    (hValsOk : ValsOk cert dummyEnc (cert.fn root).params args)
    (hFits : GenValsFit P cert (cert.fn root).params args)
    (hSucc : ∀ u ∈ args, NoRawNatSuccVal P u)
    (hStream : GenStreamFwd sOrig.world (encodeGenVals P cert (cert.fn root).params args))
    (hcall : Fir.evalCall P k root args = .ok v)
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ dRun wRun hRun',
      EvalFnN sRun.world dRun (qualified (genParamsEntryName rootIdx)) [] [] wRun hRun' ∧
      EvalFn sRun.world (qualified (genParamsEntryName rootIdx)) [] [] wRun hRun' ∧
      BTVR P cert plan (bigFast P cert) hRun' (retBigRep P cert plan root) v wRun := by
  obtain ⟨ws, h1, htvrs, hcont⟩ :=
    genParamsEntry_forward fc hcore hcert hfwd hroot hfun hParamsOk hentry hValsOk hFits hStream
  obtain ⟨hnoWs, htvrsScrub, hRelWs⟩ := TVRs_noObjBN_and_scrub htvrs
  obtain ⟨_, _, hparamInfo, _, _, _⟩ := BigNatWholeProof.bigCoreProgram_funInfo dom.core hfun hsz
  have hbtvrsScrub : BTVRs P cert plan (bigFast P cert) (scrubObjBNHeap h1)
      ((fd.params.map Prod.fst).map fun p => varBigRep P cert plan root p) args ws :=
    btvrs_of_tvrs dom.fastOk hpm (fun p hp => ⟨hNotBigParams p hp, (hparamInfo p hp).1⟩) htvrsScrub
  obtain ⟨w1, h1', _, evFunScrub, hbtvr1⟩ :=
    typed_forward_sound_big fc fw dom hActive hfun hsz hbtvrsScrub hValsOk hSucc
      (fun _ => ⟨noObjBNHeap_scrubObjBNHeap h1, hnoWs⟩) hcall
  obtain ⟨_, w2, h2', _, hRelW, _, evFunOrig⟩ :=
    evalFn_worldFwdSub_rel (worldFwdSub_source_refl sOrig) hRelWs evFunScrub
  have hbtvr2 : BTVR P cert plan (bigFast P cert) h2' (retBigRep P cert plan root) v w2 :=
    BTVR.of_heapValRel hbtvr1 hRelW
  have evEntryOrig : EvalFn sOrig.world (qualified (genParamsEntryName rootIdx)) [] [] w2 h2' :=
    hcont w2 h2' evFunOrig
  obtain ⟨dRun, wRun, hRun', _, hRelRun, evRunN, evRun⟩ :=
    evalFn_certifiedLinkFns_forward hLinked hComp hKern hBytes hCodec hCont hCompat hBound
      (hArgs := .nil) evEntryOrig
  exact ⟨dRun, wRun, hRun', evRunN, evRun, BTVR.of_heapValRel hbtvr2 hRelRun⟩

end LibraryAndParamsForward

/-! ## Section 3: End-to-End Squares 1 → 2 → 3 → 4 → 5 Forward Simulation (`ix_to_aiur_forward_sq1_to_sq5`) -/

section EndToEndSq1ToSq5Forward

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

/-- **Headline End-to-End Squares 1 → 2 → 3 → 4 → 5 Forward Simulation (`ix_to_aiur_forward_sq1_to_sq5`)**:
composes:
1. **Squares 1–4** (`BigNatForward.ix_to_aiur_forward_sq1_to_sq4`): grounded kernel `DefEq` on a
   terminating `Nat`-valued program compiles through `Recheck.runFir`, `FirChainExact`, and
   `BigNatLower` to a constructive `EvalFn` in `sOrig.world`;
2. **Square 5** (`evalFn_certifiedLinkFns_forward`): transports the constructive execution across
   the 5-pass certified linker (`LinkPasses.certifiedLinkFns`, preserving all unbound functions
   verbatim and any bound precompile satisfying `BoundFnFwdSpec`) into the post-linker Formal Aiur
   world `sRun.world`, preserving `BTVR` up to heap extension (supporting arbitrary-precision
   `n ≥ 2^56` outputs whenever `retBigRep P4 cert bigPlan g = .bigNat`!). -/
theorem ix_to_aiur_forward_sq1_to_sq5 (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨d2, w2, h2', _, hRel, ev2N, ev2⟩ :=
    evalFn_certifiedLinkFns_forward hLinked hComp hKern hBytes hCodec hCont hCompat hBound
      (heapValRel_fieldList [] [] ns) ev1
  exact ⟨d2, w2, h2', hexpRep, hexpBN, ev2N, ev2, BTVR.of_heapValRel hbtvr1 hRel⟩

/-- **Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq5`**
under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` (eliminating the abstract `SetTheory V` parameter). -/
theorem ix_to_aiur_forward_sq1_to_sq5_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq5 Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec hlen hterm
    hi₁ hi₂ hde hc hplan hclock fw dom hstd hne hexpOk hns
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- **Unbounded-Clock End-to-End Sq1 → Sq5 Forward Simulation** (zero `hclock` bound!):
composes `BigNatForward.ix_to_aiur_forward_sq1_to_sq4_unbounded` with `evalFn_certifiedLinkFns_forward`
under trap-only fuel erasure. -/
theorem ix_to_aiur_forward_sq1_to_sq5_unbounded (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    (htrap : P1 = f.fir ∨ FuelErase.eraseProgramTrapOnly? f.fir fuelPlan minFuel = some P1)
    (hplan : fuelPlan.get? g = none)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4_unbounded V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc htrap hplan fw dom hstd hne hexpOk hns
  obtain ⟨d2, w2, h2', _, hRel, ev2N, ev2⟩ :=
    evalFn_certifiedLinkFns_forward hLinked hComp hKern hBytes hCodec hCont hCompat hBound
      (heapValRel_fieldList [] [] ns) ev1
  exact ⟨d2, w2, h2', hexpRep, hexpBN, ev2N, ev2, BTVR.of_heapValRel hbtvr1 hRel⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq5_unbounded`. -/
theorem ix_to_aiur_forward_sq1_to_sq5_unbounded_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    (htrap : P1 = f.fir ∨ FuelErase.eraseProgramTrapOnly? f.fir fuelPlan minFuel = some P1)
    (hplan : fuelPlan.get? g = none)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq5_unbounded Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc htrap hplan fw dom hstd hne hexpOk hns
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- **Arbitrary-Precision `BigNat` Limb-Entry End-to-End Sq1 → Sq5 Forward Simulation (`ix_to_aiur_forward_sq1_to_sq5_limb`)**:
supports arbitrary-precision `Nat` values (`≥ 2^56`) on **both** inputs and outputs across the
entire 5-square pipeline (`Recheck.runFir` → `FirChainExact` → `BigNatLower` limb-entry →
5-pass `LinkPasses.certifiedLinkFns`), preserving `Heap.Extends` and `BTVR` with ZERO 56-bit trap! -/
theorem ix_to_aiur_forward_sq1_to_sq5_limb (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    (hlimb : lowerProgramWithBigNatPlanLimbEntry P4 cert bigPlan sched = .ok (lpOrig, bigPlan))
    {fd : Fun} (hfun : P4.fun? g = some fd)
    {entryWs : List (SourceValue F)} {h : Heap F}
    (hargs : BigLimbEntryArgs h ((fd.params.map Prod.fst).map fun p => varBigRep P4 cert bigPlan g p) ns entryWs)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params (ns.map fun m => .lit (.nat m)))
    (hFieldParamsOk : ∀ p ∈ fd.params.map Prod.fst,
      varBigRep P4 cert bigPlan g p ≠ .bigNat →
      varBigRep P4 cert bigPlan g p ≠ .base .w64 →
      varBigRep P4 cert bigPlan g p ≠ .base .w32 →
      (IxCC.Shape.Shape.natLt natLimit).le ((cert.fn g).var p) = true)
    (hnoBN : lpHasObjBN lpOrig = false → BigNatWholeProof.noObjBNHeap h = true)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h', Heap.Extends h h' ∧
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) entryWs h w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) entryWs h w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨_, w1, h1', _, hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4_limb V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hlimb hfun hargs hvsOk hFieldParamsOk hnoBN
  obtain ⟨d2, w2, h2', hExt2, hRel, ev2N, ev2⟩ :=
    evalFn_certifiedLinkFns_forward hLinked hComp hKern hBytes hCodec hCont hCompat hBound
      (BigLimbEntryArgs.heapValRel_self hargs) ev1
  exact ⟨d2, w2, h2', hExt2, hexpRep, hexpBN, ev2N, ev2, BTVR.of_heapValRel hbtvr1 hRel⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq5_limb`. -/
theorem ix_to_aiur_forward_sq1_to_sq5_limb_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    (hlimb : lowerProgramWithBigNatPlanLimbEntry P4 cert bigPlan sched = .ok (lpOrig, bigPlan))
    {fd : Fun} (hfun : P4.fun? g = some fd)
    {entryWs : List (SourceValue F)} {h : Heap F}
    (hargs : BigLimbEntryArgs h ((fd.params.map Prod.fst).map fun p => varBigRep P4 cert bigPlan g p) ns entryWs)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params (ns.map fun m => .lit (.nat m)))
    (hFieldParamsOk : ∀ p ∈ fd.params.map Prod.fst,
      varBigRep P4 cert bigPlan g p ≠ .bigNat →
      varBigRep P4 cert bigPlan g p ≠ .base .w64 →
      varBigRep P4 cert bigPlan g p ≠ .base .w32 →
      (IxCC.Shape.Shape.natLt natLimit).le ((cert.fn g).var p) = true)
    (hnoBN : lpHasObjBN lpOrig = false → BigNatWholeProof.noObjBNHeap h = true)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h', Heap.Extends h h' ∧
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) entryWs h w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) entryWs h w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq5_limb Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec hlen
    hterm hi₁ hi₂ hde hc hplan hclock fw dom hlimb hfun hargs hvsOk hFieldParamsOk hnoBN
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- **56-Bit `TypedForward` End-to-End Sq1 → Sq5 Forward Simulation (`ix_to_aiur_forward_sq1_to_sq5_typed`)**:
composes `BigNatForward.ix_to_aiur_forward_sq1_to_sq4_typed` with `evalFn_certifiedLinkFns_forward`
for statically overflow-free `TypedLower` programs. -/
theorem ix_to_aiur_forward_sq1_to_sq5_typed (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    {lpOrig lpRun : LoweredProgram} {sOrig sRun : Generic.Source F}
    (fw : TypedForwardWorld P4 cert sched lpOrig sOrig.program.enum? sOrig.world)
    (hdom : TypedForwardDom P4 cert)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      TypedBackward.TVR P4 cert (TypedRep.scanFeatures P4) h'
        (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) (.lit (.nat n)) w := by
  obtain ⟨_, w1, h1', hexpRep, _, ev1, htvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4_typed V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw hdom hns
  obtain ⟨d2, w2, h2', _, hRel, ev2N, ev2⟩ :=
    evalFn_certifiedLinkFns_forward hLinked hComp hKern hBytes hCodec hCont hCompat hBound
      (heapValRel_fieldList [] [] ns) ev1
  exact ⟨d2, w2, h2', hexpRep, ev2N, ev2, TVR.of_heapValRel htvr1 hRel⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq5_typed`. -/
theorem ix_to_aiur_forward_sq1_to_sq5_typed_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    {lpOrig lpRun : LoweredProgram} {sOrig sRun : Generic.Source F}
    (fw : TypedForwardWorld P4 cert sched lpOrig sOrig.program.enum? sOrig.world)
    (hdom : TypedForwardDom P4 cert)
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
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      TypedBackward.TVR P4 cert (TypedRep.scanFeatures P4) h'
        (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq5_typed Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec hlen
    hterm hi₁ hi₂ hde hc hplan hclock fw hdom hns
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- **End-to-End Sq1 → Sq5 Forward Simulation with Checked `aliasEntry` Wrapper (`ix_to_aiur_forward_sq1_to_sq5_aliased`)**:
composes `ix_to_aiur_forward_sq1_to_sq5` with `aliasEntry_complete_of_check` for both passthrough
(`spec.assertOk = false`) and `--assert-ok` (`spec.assertOk = true`) entry wrappers! -/
theorem ix_to_aiur_forward_sq1_to_sq5_aliased (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    {spec : CompressionIntrinsics.AliasSpec}
    (hWrap : spec.hasWrapper = true)
    (hTarget : spec.targetEntry = qualified (entryName 0))
    (hChk : CompressionIntrinsics.checkAliasEntry sRun spec = true)
    (hArgOk : ∀ fDecl, sRun.program.findFunction? spec.entry = some fDecl →
      fDecl.params.map (fun (_, t) => t.toCore) =
        (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F)).map Value.type ∧
      ((ns.map fun (m : Nat) => (.field (m : F) : SourceValue F)).map
        (Generic.wellFormed sRun.program.enum?)).all id = true)
    (hOkRes : spec.assertOk = true → (∃ b, retBigRep P4 cert bigPlan g = .base (.nat b)) ∧ n = 1) :
    ∃ d w h',
      EvalFnN sRun.world d spec.entry (ns.map fun (m : Nat) => .field (m : F)) []
        (if spec.assertOk then .tuple [] else w) h' ∧
      EvalFn sRun.world spec.entry (ns.map fun (m : Nat) => .field (m : F)) []
        (if spec.assertOk then .tuple [] else w) h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨d2, w2, h2', _, _, ev2N, _, hbtvr2⟩ :=
    ix_to_aiur_forward_sq1_to_sq5 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
      hLinked hComp hKern hBytes hCodec hCont hCompat hBound
  have evTarget : EvalFnN sRun.world d2 spec.targetEntry
      (ns.map fun (m : Nat) => .field (m : F)) [] w2 h2' := by
    rw [hTarget]; exact ev2N
  have hOkW : spec.assertOk = true → w2 = .field 1 := by
    intro ha
    obtain ⟨⟨b, hrep⟩, hn1⟩ := hOkRes ha
    rw [hrep, hn1] at hbtvr2
    cases hbtvr2 with
    | nat _ => simp
  obtain ⟨evAliasN, evAlias⟩ :=
    aliasEntry_complete_of_check hWrap hChk hArgOk hOkW evTarget
  exact ⟨d2 + 1, w2, h2', evAliasN, evAlias, hbtvr2⟩

/-- **Decidable `checkRunSub` End-to-End Sq1 → Sq5 Forward Simulation (`ix_to_aiur_forward_sq1_to_sq5_checkRunSub`)**:
discharges Square 5 unbound-function preservation via decidable `LinkPasses.checkRunSub`. -/
theorem ix_to_aiur_forward_sq1_to_sq5_checkRunSub (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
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
    {sOrig sRun : Generic.Source F} {boundFids : List FunId}
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hChk : checkRunSub lpOrig lpRun boundFids = true)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig sRun boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids, BoundFnFwdSpec sOrig.world sRun.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN sRun.world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn sRun.world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨d2, w2, h2', _, hRel, ev2N, ev2⟩ :=
    evalFn_checkRunSub_forward hChk hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  exact ⟨d2, w2, h2', hexpRep, hexpBN, ev2N, ev2, BTVR.of_heapValRel hbtvr1 hRel⟩

end EndToEndSq1ToSq5Forward

/-! ## Section 4: Concrete Compile-Time Goldilocks Non-Vacuity Witnesses & Axiom Hygiene Fences -/

section GoldilocksSq5Witnesses

open IxCC.Fir IxCC.AiurBackend.TypedLower IxCC.AiurBackend.BigNatForward
open IxCC.AiurBackend.LinkPasses

private abbrev GF := Aiur.Library.U32.Goldilocks.F

private theorem fnEq_refl (g : Fn) : LinkPasses.fnEq g g = true := by
  simp [LinkPasses.fnEq]

private theorem checkRunSub_of_hRunSub {lpOrig lpRun : LoweredProgram} {boundFids : List FunId}
    (hsub : ∀ g ∈ lpOrig.program.functions,
      BigNatWholeProof.isUnboundFnName boundFids g.name → g ∈ lpRun.program.functions) :
    checkRunSub lpOrig lpRun boundFids = true := by
  unfold checkRunSub
  apply List.all_eq_true.mpr
  intro g hg
  cases hu : LinkPasses.isUnboundFnNameB boundFids g.name with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    unfold LinkPasses.fnMemB
    exact List.any_eq_true.mpr
      ⟨g, hsub g hg (LinkPasses.isUnboundFnName_of_bool hu), fnEq_refl g⟩

/-! ### 4.1 Goldilocks `BigNat` (`x = 2^64 + 7`) Witness Through 5-Pass `certifiedLinkFns` -/

/-- `BigNatForward.bigAddLp` passed through the full 5-pass certified Square-5 linker
(`LinkPasses.certifiedLinkFns` with default empty bindings). -/
def sq5LinkedBigAddLp : LoweredProgram :=
  { bigAddLp with
    program :=
      { bigAddLp.program with
        functions := certifiedLinkFns {} {} {} {} {} bigAddLp.program.functions } }

/-- All 5 empty-binding linker passes preserve `bigAddLp.program.functions` definitionally. -/
theorem sq5LinkedBigAddLp_functions_eq :
    sq5LinkedBigAddLp.program.functions = bigAddLp.program.functions := rfl

private theorem sq5LinkedBigAdd_compat :
    LinkedSourceCompat bigAddLp sq5LinkedBigAddLp bigAddSource bigAddSource [] where
  enums_mono := fun _ _ h => h
  tables_mono := fun _ _ _ h => h
  consts_mono := fun _ _ _ h => h
  constDepth_le := Nat.le_refl _
  progFn_of_orig := fun _ _ _ hsf => Or.inr hsf
  noShadowMap := fun _ _ _ _ hnone _ => hnone
  bound_sym_equiv := fun _ _ _ _ _ h _ => by cases h

/-- **Concrete Closed Goldilocks Non-Vacuity Witness (`sq5_forward_nonvacuous`)**:
instantiates `LinkPasses.certifiedLinkFns`, `LinkPasses.checkRunSub`, `WorldFwdSub`,
`evalFnN_worldFwdSub_unbound` (exact depth, result, and heap!), and `evalFn_certifiedLinkFns_forward`
on the concrete Goldilocks `BigNat` add program (`f(x) = x + 1`, `x = 2^64 + 7 ≥ 2^56`), producing a
constructive post-linker `EvalFnN`/`EvalFn` derivation returning `RepLimbs h' (2^64 + 8) w` with
ZERO `sorry` and strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem sq5_forward_nonvacuous :
    natLimit ≤ 2 ^ 64 + 7 ∧
    Fir.run bigAddProg 2 0 [.lit (.nat (2 ^ 64 + 7))] = .ok (.lit (.nat (2 ^ 64 + 8))) ∧
    checkRunSub bigAddLp sq5LinkedBigAddLp [] = true ∧
    WorldFwdSub bigAddSource.world bigAddSource.world [] ∧
    ∃ d w h',
      Heap.Extends bigAddInitHeap h' ∧
      EvalFnN bigAddSource.world d (qualified (entryName 0)) [bigAddInitPtr] bigAddInitHeap w h' ∧
      EvalFn bigAddSource.world (qualified (entryName 0)) [bigAddInitPtr] bigAddInitHeap w h' ∧
      RepLimbs h' (2 ^ 64 + 8) w := by
  have hLinked : sq5LinkedBigAddLp.program.functions =
      certifiedLinkFns {} {} {} {} {} bigAddLp.program.functions := rfl
  have hNoB : ∀ {α : Type} (b : α), b ∈ ([] : List α) → ∃ fid ∈ ([] : List FunId), True :=
    fun _ h => by cases h
  have hChk : checkRunSub bigAddLp sq5LinkedBigAddLp [] = true :=
    checkRunSub_of_hRunSub (fun g hg hunb => by
      rw [hLinked]
      exact certifiedLinkFns_hRunSub
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h) g hg hunb)
  have hSub : WorldFwdSub bigAddSource.world bigAddSource.world [] :=
    worldFwdSub_of_certifiedLinkFns hLinked
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
      sq5LinkedBigAdd_compat (fun _ h => by cases h)
  obtain ⟨hgt, hrun, hinit, d, w, h', _, _, evN, evFn, hrepOut⟩ := bignat_forward_nonvacuous
  -- Exercise exact depth/heap transport via `evalFnN_worldFwdSub_unbound` (nil boundNames)
  have evN_exact := evalFnN_worldFwdSub_nil hSub evN
  -- Also exercise full relational `evalFn_certifiedLinkFns_forward`
  obtain ⟨d2, w2, h2', hExt2, hRel2, ev2N, ev2⟩ :=
    evalFn_certifiedLinkFns_forward hLinked
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
      sq5LinkedBigAdd_compat (fun _ h => by cases h)
      (.cons (RepLimbs.heapValRel_self hinit) .nil) evFn
  have _ := evN_exact
  exact ⟨hgt, hrun, hChk, hSub, d2, w2, h2', hExt2, ev2N, ev2, RepLimbs.of_heapValRel hrepOut hRel2⟩

/-! ### 4.2 Non-Empty Bound-Precompile + Heap-Shifting + Checked `aliasEntry` Goldilocks Witness -/

private def emptySq5Tables : Aiur.Program GF :=
  { functions := [], enums := [], tables := [], maps := [] }

private theorem emptySq5Tables_typecheck : Aiur.typecheck emptySq5Tables = .ok () := by
  unfold Aiur.typecheck emptySq5Tables
  simp [Aiur.checkDeclarations, Aiur.duplicateName, Aiur.findDuplicate, Aiur.checkTables,
    Except.mapError, forIn, bind, Except.bind, pure, Except.pure]

/-- Concrete 2-function lowered Goldilocks program (`main0(x) = f0(x)`, `f0(x) = x + 1`). -/
def sq5BoundOrigLp : LoweredProgram :=
  { program :=
      { functions :=
          [ { name := entryName 0
              params := [("x0", .field)]
              result := .field
              body := Lower.callE (funName 0) [Lower.vE "x0"] },
            { name := funName 0
              params := [("x0", .field)]
              result := .field
              body := Lower.addE (Lower.vE "x0") (Lower.litE 1) } ] }
    cert := {}, demand := {}, tier := .none, exportReps := [.nat natLimit] }

/-- Non-empty `KernelPrimConfig` binding `f0` (`fid = 0`) to `KernelPrimOp.natSucc`. -/
def sq5BoundKCfg : KernelPrimLink.KernelPrimConfig :=
  { bindings := [{ fnName := funName 0, op := .natSucc }] }

/-- Post-linker `LoweredProgram` produced by `LinkPasses.certifiedLinkFns` with `sq5BoundKCfg`. -/
def sq5BoundRunLp : LoweredProgram :=
  { sq5BoundOrigLp with
    program :=
      { sq5BoundOrigLp.program with
        functions := certifiedLinkFns {} sq5BoundKCfg {} {} {} sq5BoundOrigLp.program.functions } }

private def sq5GenMain0 : Aiur.Generic.Function GF :=
  { name := qualified (entryName 0)
    params := [("x0", .field)]
    result := .field
    body := .call (qualified (funName 0)) none [.var "x0"] }

private def sq5GenF0Orig : Aiur.Generic.Function GF :=
  { name := qualified (funName 0)
    params := [("x0", .field)]
    result := .field
    body := .binary .add (.var "x0") (.literal (1 : GF)) }

/-- Bound post-linker replacement for `Prog::f0` that genuinely mutates/extends the heap
(`store(0)` shifts every subsequent address by +1) before computing `x0 + 1`. -/
private def sq5GenF0Bound : Aiur.Generic.Function GF :=
  { name := qualified (funName 0)
    params := [("x0", .field)]
    result := .field
    body := .letValue .wildcard (.store (.literal (0 : GF)))
      (.binary .add (.var "x0") (.literal (1 : GF))) }

/-- Concrete `aliasEntry` passthrough wrapper exporting `Prog::main0` as `Sq5Wrap::succ_entry`. -/
private def sq5GenAlias : Aiur.Generic.Function GF :=
  { name := "Sq5Wrap::succ_entry"
    params := [("x0", .field)]
    result := .field
    body := (CompressionIntrinsics.aliasEntryBody (qualified (entryName 0)) ["x0"] false).map
      (Nat.cast : Nat → GF) }

def sq5BoundOrigSource : Generic.Source GF :=
  { program := { functions := [sq5GenMain0, sq5GenF0Orig] }
    tables := emptySq5Tables
    tablesChecked := emptySq5Tables_typecheck }

def sq5BoundRunSource : Generic.Source GF :=
  { program := { functions := [sq5GenMain0, sq5GenF0Bound, sq5GenAlias] }
    tables := emptySq5Tables
    tablesChecked := emptySq5Tables_typecheck }

def sq5BoundAliasSpec : CompressionIntrinsics.AliasSpec :=
  { entry := "Sq5Wrap::succ_entry"
    modName := "Sq5Wrap"
    fnName := "succ_entry"
    targetEntry := qualified (entryName 0)
    paramNames := ["x0"]
    assertOk := false
    hasWrapper := true
    prog := sq5BoundRunLp.program
    extraModule? := none }

private theorem sq5BoundOrig_findFunction? (nm : String) :
    sq5BoundOrigSource.program.findFunction? nm =
      if nm == qualified (entryName 0) then some sq5GenMain0
      else if nm == qualified (funName 0) then some sq5GenF0Orig
      else none := by
  change ([sq5GenMain0, sq5GenF0Orig]).find? (·.name == nm) = _
  simp only [List.find?, sq5GenMain0, sq5GenF0Orig]
  by_cases h1 : nm = qualified (entryName 0)
  · subst h1; simp
  · have h1a : (qualified (entryName 0) == nm) = false := beq_false_of_ne (Ne.symm h1)
    have h1b : (nm == qualified (entryName 0)) = false := beq_false_of_ne h1
    simp only [h1a, h1b, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : nm = qualified (funName 0)
    · subst h2; simp
    · have h2a : (qualified (funName 0) == nm) = false := beq_false_of_ne (Ne.symm h2)
      have h2b : (nm == qualified (funName 0)) = false := beq_false_of_ne h2
      simp [h2a, h2b]

private theorem sq5BoundRun_findFunction? (nm : String) :
    sq5BoundRunSource.program.findFunction? nm =
      if nm == qualified (entryName 0) then some sq5GenMain0
      else if nm == qualified (funName 0) then some sq5GenF0Bound
      else if nm == "Sq5Wrap::succ_entry" then some sq5GenAlias
      else none := by
  change ([sq5GenMain0, sq5GenF0Bound, sq5GenAlias]).find? (·.name == nm) = _
  simp only [List.find?, sq5GenMain0, sq5GenF0Bound, sq5GenAlias]
  by_cases h1 : nm = qualified (entryName 0)
  · subst h1; simp
  · have h1a : (qualified (entryName 0) == nm) = false := beq_false_of_ne (Ne.symm h1)
    have h1b : (nm == qualified (entryName 0)) = false := beq_false_of_ne h1
    simp only [h1a, h1b, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : nm = qualified (funName 0)
    · subst h2; simp
    · have h2a : (qualified (funName 0) == nm) = false := beq_false_of_ne (Ne.symm h2)
      have h2b : (nm == qualified (funName 0)) = false := beq_false_of_ne h2
      simp only [h2a, h2b, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : nm = "Sq5Wrap::succ_entry"
      · subst h3; simp
      · have h3a : ("Sq5Wrap::succ_entry" == nm) = false := beq_false_of_ne (Ne.symm h3)
        have h3b : (nm == "Sq5Wrap::succ_entry") = false := beq_false_of_ne h3
        simp [h3a, h3b]

private theorem lookupMap_emptySq5Tables_err (nm : String) (args : List (SourceValue GF)) (c : Constant GF) :
    lookupMap emptySq5Tables nm args ≠ .ok c := by
  intro h
  unfold lookupMap emptySq5Tables at h
  simp [Aiur.Program.findMap?, List.find?, throw, throwThe, MonadExceptOf.throw] at h

private theorem ofSymbol_qualified (s : String) :
    (Instance.ofSymbol (qualified s)).toOption = some ⟨qualified s, []⟩ := by
  simp [Instance.ofSymbol, Lower.qualified, Lower.moduleName, String.toList_append, Except.toOption]

private theorem funName0_ne_entryName0 : qualified (funName 0) ≠ qualified (entryName 0) := by
  intro h
  have h6 := congrArg (fun s => s.toList[6]?) h
  simp [Lower.qualified, Lower.moduleName, Lower.funName, Lower.entryName, String.toList_append] at h6

private theorem slowFunName0_ne_entryName0 : qualified (slowFunName 0) ≠ qualified (entryName 0) := by
  intro h
  have h6 := congrArg (fun s => s.toList[6]?) h
  simp [Lower.qualified, Lower.moduleName, PtrEqReflect.slowFunName, Lower.entryName,
    String.toList_append] at h6

private theorem slowFunName0_ne_funName0 : qualified (slowFunName 0) ≠ qualified (funName 0) := by
  intro h
  have hlen := congrArg (fun s => s.toList.length) h
  simp [Lower.qualified, Lower.moduleName, PtrEqReflect.slowFunName, Lower.funName,
    String.toList_append] at hlen

private theorem sq5BoundOrigSource_tables : sq5BoundOrigSource.tables = emptySq5Tables := rfl
private theorem sq5BoundOrigSource_consts : sq5BoundOrigSource.program.consts = [] := rfl
private theorem sq5BoundRunSource_consts : sq5BoundRunSource.program.consts = [] := rfl

private theorem aliasEntry_ne_qualified (s : String) : "Sq5Wrap::succ_entry" ≠ qualified s := by
  intro h
  have h0 := congrArg (fun s => s.toList[0]?) h
  simp [Lower.qualified, Lower.moduleName, String.toList_append] at h0

private theorem sq5Bound_sf_orig_main0 :
    sq5BoundOrigSource.program.sourceFunction? (qualified (entryName 0)) =
      some { types := [], params := [("x0", .field)], body := sq5GenMain0.body } := by
  unfold Aiur.Generic.Program.sourceFunction?
  simp only [bind, Option.bind, pure]
  rw [ofSymbol_qualified]; dsimp only
  rw [sq5BoundOrig_findFunction?]
  simp [sq5GenMain0, Aiur.Generic.arguments, Except.toOption, Aiur.Generic.Ty.subst,
    Aiur.Generic.Ty.toCore]

private theorem sq5Bound_sf_orig_f0 :
    sq5BoundOrigSource.program.sourceFunction? (qualified (funName 0)) =
      some { types := [], params := [("x0", .field)], body := sq5GenF0Orig.body } := by
  unfold Aiur.Generic.Program.sourceFunction?
  simp only [bind, Option.bind, pure]
  rw [ofSymbol_qualified]; dsimp only
  rw [sq5BoundOrig_findFunction?]
  have hne : (qualified (funName 0) == qualified (entryName 0)) = false :=
    beq_false_of_ne funName0_ne_entryName0
  simp [hne, sq5GenF0Orig, Aiur.Generic.arguments, Except.toOption, Aiur.Generic.Ty.subst,
    Aiur.Generic.Ty.toCore]

private theorem sq5Bound_sf_run_f0 :
    sq5BoundRunSource.program.sourceFunction? (qualified (funName 0)) =
      some { types := [], params := [("x0", .field)], body := sq5GenF0Bound.body } := by
  unfold Aiur.Generic.Program.sourceFunction?
  simp only [bind, Option.bind, pure]
  rw [ofSymbol_qualified]; dsimp only
  rw [sq5BoundRun_findFunction?]
  have hne : (qualified (funName 0) == qualified (entryName 0)) = false :=
    beq_false_of_ne funName0_ne_entryName0
  simp [hne, sq5GenF0Bound, Aiur.Generic.arguments, Except.toOption, Aiur.Generic.Ty.subst,
    Aiur.Generic.Ty.toCore]

private theorem sq5Bound_sf_orig_f0Slow :
    sq5BoundOrigSource.program.sourceFunction? (qualified (slowFunName 0)) = none := by
  unfold Aiur.Generic.Program.sourceFunction?
  simp only [bind, Option.bind, pure]
  rw [ofSymbol_qualified]; dsimp only
  rw [sq5BoundOrig_findFunction?]
  have hne1 : (qualified (slowFunName 0) == qualified (entryName 0)) = false :=
    beq_false_of_ne slowFunName0_ne_entryName0
  have hne2 : (qualified (slowFunName 0) == qualified (funName 0)) = false :=
    beq_false_of_ne slowFunName0_ne_funName0
  simp [hne1, hne2]

private theorem sq5Bound_compat :
    LinkedSourceCompat sq5BoundOrigLp sq5BoundRunLp sq5BoundOrigSource sq5BoundRunSource [0] where
  enums_mono := by
    intro nm d h
    unfold Aiur.Generic.Program.enum? at h
    cases hof : Instance.ofSymbol nm with
    | error _ => simp [hof, bind, Except.bind, Except.toOption] at h
    | ok inst =>
      simp only [hof, bind, Except.bind, Aiur.Generic.resolveEnum, Aiur.Generic.Program.findEnum?,
        throw, throwThe, MonadExceptOf.throw, Except.toOption] at h
      cases h
  tables_mono := fun nm args c h => by
    rw [sq5BoundOrigSource_tables] at h
    exact absurd h (lookupMap_emptySq5Tables_err nm args c)
  consts_mono := by
    intro nm t pat h
    simp only [Generic.Source.world, Generic.sourceWorld, Aiur.Generic.elaborateConst,
      Aiur.Generic.Consts.lookup, sq5BoundOrigSource_consts, List.find?, bind, Except.bind,
      Except.mapError, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  constDepth_le := by
    simp only [Generic.Source.world, Generic.sourceWorld, sq5BoundOrigSource_consts,
      sq5BoundRunSource_consts, Nat.le_refl]
  progFn_of_orig := by
    intro nm sfn hNotBound hsf
    unfold Aiur.Generic.Program.sourceFunction? at hsf
    simp only [bind, Option.bind, pure] at hsf
    cases hof : Instance.ofSymbol nm with
    | error _ => simp [hof, Except.toOption] at hsf
    | ok inst =>
      have hNotInst := inst_not_mem_of_isBoundSymbol_false hNotBound hof
      simp only [hof, Except.toOption, sq5BoundOrig_findFunction?] at hsf
      by_cases hm : (inst.name == qualified (entryName 0)) = true
      · simp only [hm, ↓reduceIte] at hsf
        have hrun : sq5BoundRunSource.program.sourceFunction? nm = some sfn := by
          unfold Aiur.Generic.Program.sourceFunction?
          simp only [bind, Option.bind, pure, hof, Except.toOption, sq5BoundRun_findFunction?]
          simpa [hm] using hsf
        exact Or.inr hrun
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hsf
        by_cases hf0 : (inst.name == qualified (funName 0)) = true
        · have hEq : inst.name = qualified (funName 0) := beq_iff_eq.mp hf0
          exact absurd (by rw [hEq]; simp [boundQualifiedNames]) hNotInst
        · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hsf; cases hsf
  noShadowMap := fun nm args c _ _ hlm => absurd hlm (lookupMap_emptySq5Tables_err nm args c)
  bound_sym_equiv := by
    intro nm inst args1 r1 hof hmem hp
    simp only [boundQualifiedNames, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hne : (qualified (funName 0) == qualified (entryName 0)) = false :=
      beq_false_of_ne funName0_ne_entryName0
    rcases hmem with hnm | hnm
    · have hsfOrig : sq5BoundOrigSource.program.sourceFunction? nm =
          if inst.types.isEmpty then
            some { types := [], params := [("x0", .field)], body := sq5GenF0Orig.body }
          else none := by
        unfold Aiur.Generic.Program.sourceFunction?
        simp only [bind, Option.bind, pure, hof, Except.toOption, sq5BoundOrig_findFunction?,
          hnm, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, sq5GenF0Orig]
        cases inst.types with
        | nil =>
          simp [Aiur.Generic.arguments, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore]
        | cons _ _ =>
          simp [Aiur.Generic.arguments]
      simp only [Generic.Source.world, Generic.sourceWorld, hsfOrig] at hp
      cases ht : inst.types.isEmpty with
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte, sq5BoundOrigSource_tables] at hp
        cases hlm : lookupMap emptySq5Tables nm args1 with
        | error _ => rw [hlm] at hp; cases hp
        | ok c => exact absurd hlm (lookupMap_emptySq5Tables_err nm args1 c)
      | true =>
        simp only [ht, ↓reduceIte] at hp
        have hTypesNil : inst.types = [] := List.isEmpty_iff.mp ht
        constructor
        · simp only [Generic.Source.world, Generic.sourceWorld, hnm, sq5Bound_sf_orig_f0]
          exact hp
        · intro args2 r2 hp2
          have hsfRun : sq5BoundRunSource.program.sourceFunction? nm =
              some { types := [], params := [("x0", .field)], body := sq5GenF0Bound.body } := by
            unfold Aiur.Generic.Program.sourceFunction?
            simp only [bind, Option.bind, pure, hof, Except.toOption, sq5BoundRun_findFunction?,
              hnm, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, sq5GenF0Bound, hTypesNil]
            simp [Aiur.Generic.arguments, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore]
          simp only [Generic.Source.world, Generic.sourceWorld, hnm, sq5Bound_sf_run_f0] at hp2
          simp only [Generic.Source.world, Generic.sourceWorld, hsfRun]
          exact hp2
    · have hsfNm : sq5BoundOrigSource.program.sourceFunction? nm = none := by
        unfold Aiur.Generic.Program.sourceFunction?
        have hne1 : (qualified (slowFunName 0) == qualified (entryName 0)) = false :=
          beq_false_of_ne slowFunName0_ne_entryName0
        have hne2 : (qualified (slowFunName 0) == qualified (funName 0)) = false :=
          beq_false_of_ne slowFunName0_ne_funName0
        simp only [bind, Option.bind, pure, hof, Except.toOption, sq5BoundOrig_findFunction?,
          hnm, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      simp only [Generic.Source.world, Generic.sourceWorld, hsfNm, sq5BoundOrigSource_tables] at hp
      cases hlm : lookupMap emptySq5Tables nm args1 with
      | error _ => rw [hlm] at hp; cases hp
      | ok c => exact absurd hlm (lookupMap_emptySq5Tables_err nm args1 c)

private theorem sq5Bound_spec :
    ∀ nm ∈ boundQualifiedNames [0],
      BoundFnFwdSpec sq5BoundOrigSource.world sq5BoundRunSource.world nm := by
  intro nm hmem
  simp only [boundQualifiedNames, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · -- Bound function `Prog::f0`: runs `sq5GenF0Bound` (allocating dummy cell + adding 1)
    intro args1 args2 h1 h1' h2 r1 hArgs ev
    obtain ⟨d1, evN⟩ := EvalFnN.ofEvalFn ev
    cases evN with
    | intro hPrep evBody =>
      simp only [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_orig_f0,
        Generic.SourceFunction.prepare] at hPrep
      split at hPrep
      · rename_i hcond
        simp only [Except.ok.injEq, Prod.mk.injEq] at hPrep
        obtain ⟨rfl, rfl, rfl⟩ := hPrep
        cases args1 with
        | nil => simp at hcond
        | cons a1 rest1 =>
          cases rest1 with
          | cons _ _ => simp at hcond
          | nil =>
            cases a1 with
            | field x =>
              cases hArgs with
              | cons hRelA hNil =>
                cases hNil
                cases hRelA
                cases evBody with
                | binary evL evR hOp =>
                  cases evL with
                  | var hl =>
                    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
                      List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hl
                    subst hl
                    cases evR
                    simp only [evalBinOp, Except.ok.injEq] at hOp
                    subst hOp
                    have hPrep2 : sq5BoundRunSource.world.prepare (qualified (funName 0)) [.field x] =
                        .ok ([], [("x0", .field x)], sq5GenF0Bound.body) := by
                      simp [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_run_f0,
                        Generic.SourceFunction.prepare, Value.type, Generic.wellFormed]
                    have ev2 : EvalFnN sq5BoundRunSource.world 0 (qualified (funName 0))
                        [.field x] h2 (.field (x + 1)) (h2 ++ [.field (0 : GF)]) := by
                      refine .intro hPrep2 ?_
                      refine .letValue (.store .literal)
                        (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
                      exact .binary (.var rfl) .literal (by simp [evalBinOp])
                    exact ⟨0, .field (x + 1), h2 ++ [.field (0 : GF)],
                      ⟨[.field (0 : GF)], rfl⟩, .field (x + 1), ev2⟩
            | tuple _ | construct _ _ _ | ptr _ _ => simp [Value.type] at hcond
      · cases hPrep
    | returned hPrep evExit =>
      simp only [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_orig_f0,
        Generic.SourceFunction.prepare] at hPrep
      split at hPrep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hPrep
        obtain ⟨rfl, rfl, rfl⟩ := hPrep
        cases evExit with
        | binaryLeft hL => cases hL
        | binaryRight _ hR => cases hR
      · cases hPrep
  · -- Slow-path sibling `Prog::f0_slow`: absent from `sq5BoundOrigSource`, vacuously satisfied
    intro args1 args2 h1 h1' h2 r1 _ ev
    obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
    cases evN with
    | intro hPrep _ =>
      simp only [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_orig_f0Slow,
        sq5BoundOrigSource_tables] at hPrep
      cases hlm : lookupMap emptySq5Tables (qualified (slowFunName 0)) args1 with
      | error _ => rw [hlm] at hPrep; cases hPrep
      | ok c => exact absurd hlm (lookupMap_emptySq5Tables_err _ _ c)
    | returned hPrep _ =>
      simp only [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_orig_f0Slow,
        sq5BoundOrigSource_tables] at hPrep
      cases hlm : lookupMap emptySq5Tables (qualified (slowFunName 0)) args1 with
      | error _ => rw [hlm] at hPrep; cases hPrep
      | ok c => exact absurd hlm (lookupMap_emptySq5Tables_err _ _ c)

/-- **Concrete Closed Bound-Precompile + Heap-Shifting + Checked `aliasEntry` Goldilocks Witness
(`sq5_forward_bound_alias_nonvacuous`)**:
exercises a NON-EMPTY `boundFids = [0]` with a real `KernelPrimConfig` binding, a genuinely
distinct post-linker replacement body (`sq5GenF0Bound.body ≠ sq5GenF0Orig.body`) that allocates
and shifts the heap, `LinkPasses.certifiedLinkFns`, `LinkPasses.checkRunSub`, `LinkedSourceCompat`,
`BoundFnFwdSpec`, `evalFn_certifiedLinkFns_forward`, `CompressionIntrinsics.checkAliasEntry`, AND
`aliasEntry_complete_of_check` over Goldilocks `GF` on `x = 41 ↦ 42`! -/
theorem sq5_forward_bound_alias_nonvacuous :
    sq5GenF0Bound.body ≠ sq5GenF0Orig.body ∧
    checkRunSub sq5BoundOrigLp sq5BoundRunLp [0] = true ∧
    CompressionIntrinsics.checkAliasEntry sq5BoundRunSource sq5BoundAliasSpec = true ∧
    ∃ d h2',
      EvalFnN sq5BoundRunSource.world d sq5BoundAliasSpec.entry [.field (41 : GF)] []
        (.field (42 : GF)) h2' ∧
      EvalFn sq5BoundRunSource.world sq5BoundAliasSpec.entry [.field (41 : GF)] []
        (.field (42 : GF)) h2' := by
  have hDiff : sq5GenF0Bound.body ≠ sq5GenF0Orig.body := fun h => by cases h
  have hLinked : sq5BoundRunLp.program.functions =
      certifiedLinkFns {} sq5BoundKCfg {} {} {} sq5BoundOrigLp.program.functions := rfl
  have hKern : ∀ b ∈ sq5BoundKCfg.bindings, ∃ fid ∈ ([0] : List FunId), b.fnName = funName fid := by
    intro b hb
    simp only [sq5BoundKCfg, List.mem_singleton] at hb
    subst hb; exact ⟨0, by simp, rfl⟩
  have hChkRun : checkRunSub sq5BoundOrigLp sq5BoundRunLp [0] = true :=
    checkRunSub_of_hRunSub (fun g hg hunb => by
      rw [hLinked]
      exact certifiedLinkFns_hRunSub
        (fun _ h => by cases h) hKern (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h) g hg hunb)
  have hffAlias : sq5BoundRunSource.program.findFunction? "Sq5Wrap::succ_entry" = some sq5GenAlias := by
    rw [sq5BoundRun_findFunction?]
    have h1 : ("Sq5Wrap::succ_entry" == qualified (entryName 0)) = false :=
      beq_false_of_ne (aliasEntry_ne_qualified _)
    have h2 : ("Sq5Wrap::succ_entry" == qualified (funName 0)) = false :=
      beq_false_of_ne (aliasEntry_ne_qualified _)
    simp [h1, h2]
  have hChkAlias : CompressionIntrinsics.checkAliasEntry sq5BoundRunSource sq5BoundAliasSpec = true := by
    unfold CompressionIntrinsics.checkAliasEntry
    have hnd : Lower.allDistinct ["x0"] = true := rfl
    simp [sq5BoundAliasSpec, hffAlias, sq5GenAlias, hnd]
  -- Construct `EvalFn` on pre-linker `sq5BoundOrigSource`: `Prog::main0(41) = 42`
  have evOrigF0 : EvalFnN sq5BoundOrigSource.world 0 (qualified (funName 0))
      [.field (41 : GF)] [] (.field (42 : GF)) [] := by
    have hPrep : sq5BoundOrigSource.world.prepare (qualified (funName 0)) [.field (41 : GF)] =
        .ok ([], [("x0", .field (41 : GF))], sq5GenF0Orig.body) := by
      simp [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_orig_f0,
        Generic.SourceFunction.prepare, Value.type, Generic.wellFormed]
    refine .intro hPrep ?_
    exact .binary (.var rfl) .literal (by simp [evalBinOp]; norm_num)
  have evOrigMain : EvalFn sq5BoundOrigSource.world (qualified (entryName 0))
      [.field (41 : GF)] [] (.field (42 : GF)) [] := by
    have hPrep : sq5BoundOrigSource.world.prepare (qualified (entryName 0)) [.field (41 : GF)] =
        .ok ([], [("x0", .field (41 : GF))], sq5GenMain0.body) := by
      simp [Generic.Source.world, Generic.sourceWorld, sq5Bound_sf_orig_main0,
        Generic.SourceFunction.prepare, Value.type, Generic.wellFormed]
    have evN : EvalFnN sq5BoundOrigSource.world 1 (qualified (entryName 0))
        [.field (41 : GF)] [] (.field (42 : GF)) [] := by
      refine .intro hPrep ?_
      exact .call (Nat.zero_lt_one) (.cons (.var rfl) .nil)
        (by simpa [instanceName, Instance.symbol] using evOrigF0)
    exact evN.toEvalFn
  -- Transport across `certifiedLinkFns` with bound `Prog::f0`!
  obtain ⟨d2, r2, h2', _, hRel, evRunMainN, _⟩ :=
    evalFn_certifiedLinkFns_forward hLinked
      (fun _ h => by cases h) hKern (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
      sq5Bound_compat sq5Bound_spec
      (.cons (.field (41 : GF)) .nil) evOrigMain
  cases hRel
  -- Lift through the checked `aliasEntry` wrapper `Sq5Wrap::succ_entry`!
  have hArgOk : ∀ fDecl, sq5BoundRunSource.program.findFunction? sq5BoundAliasSpec.entry = some fDecl →
      fDecl.params.map (fun (_, t) => t.toCore) = ([.field (41 : GF)] : List (SourceValue GF)).map Value.type ∧
      (([.field (41 : GF)] : List (SourceValue GF)).map
        (Generic.wellFormed sq5BoundRunSource.program.enum?)).all id = true := by
    intro fDecl hf
    rw [show sq5BoundAliasSpec.entry = "Sq5Wrap::succ_entry" from rfl, hffAlias] at hf
    simp only [Option.some.injEq] at hf; subst hf
    simp [sq5GenAlias, Aiur.Generic.Ty.toCore, Value.type, Generic.wellFormed]
  obtain ⟨evAliasN, evAlias⟩ :=
    aliasEntry_complete_of_check (s := sq5BoundRunSource) (spec := sq5BoundAliasSpec)
      rfl hChkAlias hArgOk (fun h => by cases h) evRunMainN
  exact ⟨hDiff, hChkRun, hChkAlias, d2 + 1, h2', evAliasN, evAlias⟩

end GoldilocksSq5Witnesses

/-! ## Section 5: Axiom Hygiene Fences (`S5-01`) -/

/-- info: 'IxCC.AiurBackend.SourceForward.evalFnN_worldFwdSub_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_worldFwdSub_unbound

/-- info: 'IxCC.AiurBackend.SourceForward.evalFn_certifiedLinkFns_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_certifiedLinkFns_forward

/-- info: 'IxCC.AiurBackend.SourceForward.ixvmIo_read_tag_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmIo_read_tag_fwd

/-- info: 'IxCC.AiurBackend.SourceForward.genReadU8_encodeGenVal_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms genReadU8_encodeGenVal_fwd

/-- info: 'IxCC.AiurBackend.SourceForward.genReadU32_encodeGenVal_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms genReadU32_encodeGenVal_fwd

/-- info: 'IxCC.AiurBackend.SourceForward.genReadU64_encodeGenVal_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms genReadU64_encodeGenVal_fwd

/-- info: 'IxCC.AiurBackend.SourceForward.paramsEntry_linked_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_linked_forward

/-- info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq5

/-- info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq5_VSet

/-- info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq5_unbounded

/-- info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq5_limb

/-- info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq5_typed

/-- info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5_aliased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq5_aliased

/-- info: 'IxCC.AiurBackend.SourceForward.sq5_forward_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq5_forward_nonvacuous

/-- info: 'IxCC.AiurBackend.SourceForward.sq5_forward_bound_alias_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq5_forward_bound_alias_nonvacuous

end IxCC.AiurBackend.SourceForward

