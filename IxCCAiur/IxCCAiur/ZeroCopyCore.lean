import IxCCAiur.CompressionIntrinsicsDefs
import IxCCAiur.WitnessIO
import IxCCAiur.WitnessIOProofs
import IxCCAiur.Blake3Core
import IxCCAiur.WorldTransform

set_option linter.unusedTactic false

/-! # Zero-Copy ByteList-to-Stream Value & Pattern Simulation Core (`IxCCAiur.ZeroCopyCore`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsicsProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE entryName)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array3_inv evalExpr_array8_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 evalExpr_call3_inv evalExpr_match_lit_wild_inv)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl evalFn_noControl_inv
   evalExpr_var_eq evalExpr_global_literal_inv evalExpr_project_inv evalExpr_call5_inv
   vecV u64v Stream Blake3LibraryWorld checkBlake3World blake3LibraryWorld_of_check)
open IxCC.AiurBackend.WitnessIO
  (isValidByteList isValidByteList_ofUInt8List ByteStreamRel KzgInputRel
   WitnessByteContracts WitnessWordContracts StarkIOWorld KzgIOWorld IxVMIOWorld
   checkStarkIOFunctions checkKzgIOFunctions
   starkIOWorld_of_check kzgIOWorld_of_check
   witnessByteContracts_of_blake3 witnessWordContracts_of_blake3
   starkIo_read_byte_stream_sound starkIo_read_channel_sound
   kzgIo_read_stream_sound kzgIo_sized_channel_sound
   ixvmIo_read_claim_sound ixvmIo_read_info_sound
   ixvmIo_read_stream_sound ixvmIo_read_tag_sound
   WitnessChannelKind witnessVarName witnessWrapperBody
   witness_wrapper_sound witness_wrapper_assertOk_sound)
open IxCC.AiurBackend.CompressionIntrinsics

section ZeroCopyCoreSection

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 7.2 Value & Pattern Simulation Relation (`StreamValRel`) -/

/-- Core Aiur type rewrite corresponding to replacing `Prog::<d.enumName>` with `Bytes::Stream`. -/
def rewriteCoreTy (d : WitnessIO.DataByteListDesc) : Aiur.Ty → Aiur.Ty
  | .field => .field
  | .tuple ts => .tuple (ts.map (rewriteCoreTy d))
  | .ptr t => .ptr (rewriteCoreTy d t)
  | .enum nm =>
    if nm == qualified d.enumName then .ptr (.enum Blake3Spec.byteStreamEnum) else .enum nm
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

/-- True iff core Aiur type `t` does not contain `Blake3Spec.byteStreamEnum`. -/
def coreTyNoByteStream : Aiur.Ty → Prop
  | .field => True
  | .tuple ts => ∀ t ∈ ts, coreTyNoByteStream t
  | .ptr t => coreTyNoByteStream t
  | .enum nm => nm ≠ Blake3Spec.byteStreamEnum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

private theorem rewriteCoreTy_ne_byteStreamEnum (d : WitnessIO.DataByteListDesc) :
    ∀ {t : Aiur.Ty}, coreTyNoByteStream t →
      rewriteCoreTy d t ≠ .enum Blake3Spec.byteStreamEnum
  | .field, _ => by simp [rewriteCoreTy]
  | .tuple _, _ => by simp [rewriteCoreTy]
  | .ptr _, _ => by simp [rewriteCoreTy]
  | .enum nm, hno => by
    simp only [coreTyNoByteStream] at hno
    simp only [rewriteCoreTy]
    split
    · intro h; cases h
    · intro h; injection h with hnm; exact hno hnm

theorem rewriteCoreTy_inj (d : WitnessIO.DataByteListDesc) :
    ∀ {t₁ t₂ : Aiur.Ty}, coreTyNoByteStream t₁ → coreTyNoByteStream t₂ →
      rewriteCoreTy d t₁ = rewriteCoreTy d t₂ → t₁ = t₂
  | .field, .field, _, _, _ => rfl
  | .tuple ts₁, .tuple ts₂, h1, h2, heq => by
    simp only [coreTyNoByteStream] at h1 h2
    simp only [rewriteCoreTy, Aiur.Ty.tuple.injEq] at heq
    congr 1
    have go : ∀ {xs ys : List Aiur.Ty},
        (∀ x ∈ xs, coreTyNoByteStream x) →
        (∀ y ∈ ys, coreTyNoByteStream y) →
        (∀ x ∈ xs, ∀ y ∈ ys, rewriteCoreTy d x = rewriteCoreTy d y → x = y) →
        xs.map (rewriteCoreTy d) = ys.map (rewriteCoreTy d) → xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys _ _ _ hm; cases ys <;> simp at hm; rfl
      | cons x xs ih =>
        intro ys hx hy hinj hm
        cases ys with
        | nil => simp at hm
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hm
          rw [hinj x List.mem_cons_self y List.mem_cons_self hm.1,
              ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
                 (fun b hb => hy b (List.mem_cons_of_mem _ hb))
                 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
                 hm.2]
    exact go h1 h2 (fun x hx y hy hxy =>
      rewriteCoreTy_inj d (h1 x hx) (h2 y hy) hxy) heq
  | .ptr t₁, .ptr t₂, h1, h2, heq => by
    simp only [coreTyNoByteStream] at h1 h2
    simp only [rewriteCoreTy, Aiur.Ty.ptr.injEq] at heq
    exact congrArg Aiur.Ty.ptr (rewriteCoreTy_inj d h1 h2 heq)
  | .ptr t₁, .enum nm₂, h1, _, heq => by
    simp only [coreTyNoByteStream] at h1
    simp only [rewriteCoreTy] at heq
    split at heq
    · injection heq with hptr
      exact absurd hptr (rewriteCoreTy_ne_byteStreamEnum d h1)
    · cases heq
  | .enum nm₁, .ptr t₂, _, h2, heq => by
    simp only [coreTyNoByteStream] at h2
    simp only [rewriteCoreTy] at heq
    split at heq
    · injection heq with hptr
      exact absurd hptr.symm (rewriteCoreTy_ne_byteStreamEnum d h2)
    · cases heq
  | .enum nm₁, .enum nm₂, _, _, heq => by
    simp only [rewriteCoreTy] at heq
    split at heq <;> split at heq
    · next h1 h2 =>
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    · cases heq
    · cases heq
    · injection heq with hnm; rw [hnm]
  | .field, .tuple _, _, _, heq | .field, .ptr _, _, _, heq
  | .tuple _, .field, _, _, heq | .tuple _, .ptr _, _, _, heq
  | .ptr _, .field, _, _, heq | .ptr _, .tuple _, _, _, heq => by
    simp [rewriteCoreTy] at heq
  | .field, .enum _, _, _, heq | .tuple _, .enum _, _, _, heq => by
    simp only [rewriteCoreTy] at heq; split at heq <;> cases heq
  | .enum _, .field, _, _, heq | .enum _, .tuple _, _, _, heq => by
    simp only [rewriteCoreTy] at heq; split at heq <;> cases heq
termination_by t₁ _ => sizeOf t₁
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ ts₁›; omega)

/-- Simulation relation between a zero-copy `Bytes::Stream` value `vOpt` on `hOpt` and
the corresponding unboxed `Prog::<d.enumName>` value `vOrig` on `hOrig`. -/
inductive StreamValRel (d : WitnessIO.DataByteListDesc) (hOpt hOrig : Heap F) :
    SourceValue F → SourceValue F → Prop where
  | field (x : F) :
      StreamValRel d hOpt hOrig (.field x) (.field x)
  | byteList {bs : List UInt8} {vOpt vOrig : SourceValue F} :
      ByteStreamRel hOpt bs vOpt →
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig →
      StreamValRel d hOpt hOrig vOpt vOrig
  | tuple {vsOpt vsOrig : List (SourceValue F)} :
      List.Forall₂ (StreamValRel d hOpt hOrig) vsOpt vsOrig →
      StreamValRel d hOpt hOrig (.tuple vsOpt) (.tuple vsOrig)
  | construct {ty ctor : String} {vsOpt vsOrig : List (SourceValue F)} :
      ty ≠ qualified d.enumName →
      ty ≠ Blake3Spec.byteStreamEnum →
      List.Forall₂ (StreamValRel d hOpt hOrig) vsOpt vsOrig →
      StreamValRel d hOpt hOrig (.construct ty ctor vsOpt) (.construct ty ctor vsOrig)
  | ptr {tyOpt tyOrig : Aiur.Ty} {aOpt aOrig : Nat} {uOpt uOrig : SourceValue F} :
      coreTyNoByteStream tyOrig →
      tyOpt = rewriteCoreTy d tyOrig →
      hOpt[aOpt]? = some uOpt →
      hOrig[aOrig]? = some uOrig →
      uOpt.type = tyOpt →
      uOrig.type = tyOrig →
      StreamValRel d hOpt hOrig uOpt uOrig →
      StreamValRel d hOpt hOrig (.ptr tyOpt aOpt) (.ptr tyOrig aOrig)

omit [DecidableEq F] in
theorem StreamValRel.mono {d : WitnessIO.DataByteListDesc}
    {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    StreamValRel d hOpt' hOrig' vOpt vOrig := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (StreamValRel d hOpt' hOrig') xs ys) with
  | field x => exact .field x
  | byteList hs hd => exact .byteList (hs.mono extOpt) (hd.mono extOrig)
  | tuple _ ih => exact .tuple ih
  | construct hne1 hne2 _ ih => exact .construct hne1 hne2 ih
  | ptr hno hty h1 h2 ht1 ht2 _ ih =>
    exact .ptr hno hty (Blake3Spec.cell_extend extOpt h1) (Blake3Spec.cell_extend extOrig h2) ht1 ht2 ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
private theorem byteStreamRel_type {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hs : ByteStreamRel h bs v) : v.type = .ptr (.enum Blake3Spec.byteStreamEnum) := by
  cases hs <;> simp [Value.type]

omit [DecidableEq F] in
private theorem dataByteListRel_type {en nilC consC : String} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} (hd : WitnessIO.DataByteListRel en nilC consC h bs v) :
    v.type = .enum en := by
  cases hd <;> simp

omit [DecidableEq F] in
theorem StreamValRel.type_eq {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    vOpt.type = rewriteCoreTy d vOrig.type := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => xs.map Value.type = (ys.map Value.type).map (rewriteCoreTy d)) with
  | field x => simp [Value.type, rewriteCoreTy]
  | byteList hs hd =>
    rw [byteStreamRel_type hs, dataByteListRel_type hd]
    simp [rewriteCoreTy]
  | tuple _ ih =>
    simp only [Value.type, rewriteCoreTy, Aiur.Ty.tuple.injEq]
    exact ih
  | construct hne1 _ _ _ =>
    simp [rewriteCoreTy, beq_eq_false_iff_ne.mpr hne1]
  | ptr _ hty _ _ _ _ _ _ =>
    simp [Value.type, rewriteCoreTy, hty]
  | nil => rfl
  | cons _ _ ih1 ih2 =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih1, ih2⟩

private def AllCoreNoBS {F : Type} (ys : List (SourceValue F)) : Prop :=
  ∀ y ∈ ys, coreTyNoByteStream y.type

omit [DecidableEq F] in
theorem StreamValRel.orig_noByteStream {d : WitnessIO.DataByteListDesc}
    (hneDB : qualified d.enumName ≠ Blake3Spec.byteStreamEnum)
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    coreTyNoByteStream vOrig.type := by
  induction hr using StreamValRel.rec
    (motive_2 := fun _ ys _ => AllCoreNoBS ys) with
  | field _ => simp [Value.type, coreTyNoByteStream]
  | byteList _ hd =>
    rw [dataByteListRel_type hd]
    simp only [coreTyNoByteStream]
    exact hneDB
  | tuple _ ih =>
    simp only [Value.type, coreTyNoByteStream]
    intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    exact ih y hy
  | construct _ hne2 _ _ =>
    simp only [Value.type, coreTyNoByteStream]
    exact hne2
  | ptr hno _ _ _ _ _ _ _ =>
    simp only [Value.type, coreTyNoByteStream]
    exact hno
  | nil => intro _ h; cases h
  | cons _ _ ih1 ih2 =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact ih1
    · exact ih2 y hrest

omit [DecidableEq F] in
theorem StreamValRel.byteStream_inv {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {addr : Nat} {vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig (.ptr (.enum Blake3Spec.byteStreamEnum) addr) vOrig) :
    ∃ bs : List UInt8,
      ByteStreamRel hOpt bs (.ptr (.enum Blake3Spec.byteStreamEnum) addr) ∧
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig := by
  cases hr with
  | byteList hs hd => exact ⟨_, hs, hd⟩
  | ptr hno hty _ _ _ _ _ =>
    exact absurd hty.symm (rewriteCoreTy_ne_byteStreamEnum d hno)

omit [Field F] [DecidableEq F] in
private theorem pointerFree_tuple_iff {vs : List (SourceValue F)} :
    (Value.tuple vs).pointerFree = true ↔ ∀ v ∈ vs, v.pointerFree = true := by
  rw [Value.pointerFree, List.all_eq_true]
  constructor
  · intro h v hv; exact h _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact h v hv

omit [Field F] [DecidableEq F] in
private theorem pointerFree_construct_iff {ty ctor : String} {vs : List (SourceValue F)} :
    (Value.construct ty ctor vs).pointerFree = true ↔ ∀ v ∈ vs, v.pointerFree = true := by
  rw [Value.pointerFree, List.all_eq_true]
  constructor
  · intro h v hv; exact h _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact h v hv

private def PfListRel {F : Type} (xs ys : List (SourceValue F)) : Prop :=
  (∀ x ∈ xs, x.pointerFree = true) → ys = xs ∧ ∀ y ∈ ys, y.pointerFree = true

omit [DecidableEq F] in
theorem StreamValRel.pointerFree_eq {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig)
    (hpf : vOpt.pointerFree = true) :
    vOrig = vOpt ∧ vOrig.pointerFree = true := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => PfListRel xs ys) with
  | field x => exact ⟨rfl, hpf⟩
  | byteList hs _ => cases hs <;> simp [Value.pointerFree] at hpf
  | tuple _ ih =>
    have hpf' := pointerFree_tuple_iff.mp hpf
    obtain ⟨rfl, _⟩ := ih hpf'
    exact ⟨rfl, pointerFree_tuple_iff.mpr hpf'⟩
  | construct _ _ _ ih =>
    have hpf' := pointerFree_construct_iff.mp hpf
    obtain ⟨rfl, _⟩ := ih hpf'
    exact ⟨rfl, pointerFree_construct_iff.mpr hpf'⟩
  | ptr _ _ _ _ _ _ _ _ => simp [Value.pointerFree] at hpf
  | nil => intro _; exact ⟨rfl, fun _ h => by cases h⟩
  | cons _ _ ih1 ih2 =>
    intro hall
    have h1 := ih1 (hall _ List.mem_cons_self)
    have h2 := ih2 (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact ⟨by rw [h1.1, h2.1], fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact h1.2
      · exact h2.2 y hrest⟩

omit [Field F] [DecidableEq F] in
private theorem heapValueEq_ptr_contents {h : Heap F} {ty : Aiur.Ty} {a₁ a₂ : Nat}
    {s₁ s₂ : SourceValue F}
    (heq : HeapValueEq h (.ptr ty a₁) (.ptr ty a₂))
    (h₁ : h[a₁]? = some s₁) (h₂ : h[a₂]? = some s₂) :
    HeapValueEq h s₁ s₂ := by
  cases heq with
  | refl => rw [h₁] at h₂; injection h₂ with hs; subst hs; exact .refl _
  | ptr h₁' h₂' _ _ hc =>
    rw [h₁] at h₁'; injection h₁' with hs₁; subst hs₁
    rw [h₂] at h₂'; injection h₂' with hs₂; subst hs₂
    exact hc

omit [Field F] [DecidableEq F] in
private theorem heapValueEq_construct_inv {h : Heap F} {n₁ n₂ c₁ c₂ : String}
    {xs₁ xs₂ : List (SourceValue F)}
    (heq : HeapValueEq h (.construct n₁ c₁ xs₁) (.construct n₂ c₂ xs₂)) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ List.Forall₂ (HeapValueEq h) xs₁ xs₂ := by
  generalize ha : (Value.construct n₁ c₁ xs₁ : SourceValue F) = a at heq
  generalize hb : (Value.construct n₂ c₂ xs₂ : SourceValue F) = b at heq
  cases heq with
  | refl =>
    rw [← ha] at hb; injection hb with hn hc hxs
    subst hn hc hxs
    exact ⟨rfl, rfl, List.forall₂_same.mpr fun x _ => .refl x⟩
  | construct items =>
    injection ha with hn1 hc1 hxs1; injection hb with hn2 hc2 hxs2
    subst hn1 hc1 hxs1 hn2 hc2 hxs2
    exact ⟨rfl, rfl, items⟩
  | tuple _ | ptr _ _ _ _ _ => cases ha

omit [Field F] [DecidableEq F] in
private theorem heapValueEq_field_inv {h : Heap F} {x y : F}
    (heq : HeapValueEq h (.field x) (.field y)) : x = y := by
  generalize ha : (Value.field x : SourceValue F) = a at heq
  generalize hb : (Value.field y : SourceValue F) = b at heq
  cases heq with
  | refl => rw [← ha] at hb; exact (Value.field.inj hb).symm
  | tuple _ | construct _ | ptr _ _ _ _ _ => cases ha

omit [DecidableEq F] in
private theorem byteStreamRel_heapValueEq_dataByteList {d : WitnessIO.DataByteListDesc}
    {hOpt hOrig : Heap F} :
    ∀ {bs₁ bs₂ : List UInt8} {vOpt₁ vOpt₂ vOrig₁ vOrig₂ : SourceValue F},
      ByteStreamRel hOpt bs₁ vOpt₁ →
      ByteStreamRel hOpt bs₂ vOpt₂ →
      HeapValueEq hOpt vOpt₁ vOpt₂ →
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs₁ vOrig₁ →
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs₂ vOrig₂ →
      HeapValueEq hOrig vOrig₁ vOrig₂
  | [], [], _, _, _, _, .nil _, .nil _, _, .nil, .nil => .refl _
  | [], _ :: _, _, _, _, _, .nil h1, .cons h2 _ _, heq, _, _ => by
    have ⟨_, hnc, _⟩ := heapValueEq_construct_inv (heapValueEq_ptr_contents heq h1 h2)
    exact absurd hnc (by decide)
  | _ :: _, [], _, _, _, _, .cons h1 _ _, .nil h2, heq, _, _ => by
    have ⟨_, hnc, _⟩ := heapValueEq_construct_inv (heapValueEq_ptr_contents heq h1 h2)
    exact absurd hnc (by decide)
  | b₁ :: r₁, b₂ :: r₂, _, _, _, _,
    .cons h1 hhd1 htl1, .cons h2 hhd2 htl2, heq,
    .cons hat1 hdt1, .cons hat2 hdt2 => by
    have hhd1' : _ = Value.field (b₁.toNat : F) := hhd1
    have hhd2' : _ = Value.field (b₂.toNat : F) := hhd2
    rw [hhd1'] at h1; rw [hhd2'] at h2
    have ⟨_, _, items⟩ := heapValueEq_construct_inv (heapValueEq_ptr_contents heq h1 h2)
    cases items with | cons hb trest =>
    cases trest with | cons ht tnil =>
    cases tnil
    have hbEq : (b₁.toNat : F) = (b₂.toNat : F) := heapValueEq_field_inv hb
    have htvEq := byteStreamRel_heapValueEq_dataByteList htl1 htl2 ht hdt1 hdt2
    have hptrEq : HeapValueEq hOrig (.ptr (.enum (qualified d.enumName)) _)
        (.ptr (.enum (qualified d.enumName)) _) :=
      .ptr hat1 hat2 (dataByteListRel_type hdt1) (dataByteListRel_type hdt2) htvEq
    exact .construct (.cons (hbEq ▸ .refl _) (.cons hptrEq .nil))

private def HeapEqStep {F : Type} [Field F] (d : WitnessIO.DataByteListDesc)
    (hOpt hOrig : Heap F) (vOpt₁ vOrig₁ : SourceValue F) : Prop :=
  ∀ {vOpt₂ vOrig₂}, StreamValRel d hOpt hOrig vOpt₂ vOrig₂ →
    HeapValueEq hOpt vOpt₁ vOpt₂ → HeapValueEq hOrig vOrig₁ vOrig₂

private def HeapEqListStep {F : Type} [Field F] (d : WitnessIO.DataByteListDesc)
    (hOpt hOrig : Heap F) (xs₁ ys₁ : List (SourceValue F)) : Prop :=
  ∀ {xs₂ ys₂}, List.Forall₂ (StreamValRel d hOpt hOrig) xs₂ ys₂ →
    List.Forall₂ (HeapValueEq hOpt) xs₁ xs₂ → List.Forall₂ (HeapValueEq hOrig) ys₁ ys₂

omit [DecidableEq F] in
theorem StreamValRel.heapValueEq {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt₁ vOpt₂ vOrig₁ vOrig₂ : SourceValue F}
    (hr₁ : StreamValRel d hOpt hOrig vOpt₁ vOrig₁)
    (hr₂ : StreamValRel d hOpt hOrig vOpt₂ vOrig₂)
    (heq : HeapValueEq hOpt vOpt₁ vOpt₂) :
    HeapValueEq hOrig vOrig₁ vOrig₂ := by
  refine StreamValRel.rec
    (motive_1 := fun a b _ => HeapEqStep d hOpt hOrig a b)
    (motive_2 := fun xs ys _ => HeapEqListStep d hOpt hOrig xs ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr₁ hr₂ heq
  · intro x vOpt₂ vOrig₂ hr₂ heq
    have hvEq : vOpt₂ = .field x := by
      generalize ha : (Value.field x : SourceValue F) = a at heq
      cases heq with
      | refl => rfl
      | tuple _ | construct _ | ptr _ _ _ _ _ => cases ha
    subst hvEq
    cases hr₂ with
    | field _ => exact .refl _
    | byteList hs _ => cases hs
  · intro bs vOpt₁ vOrig₁ hs₁ hd₁ vOpt₂ vOrig₂ hr₂ heq
    cases hs₁ with
    | nil h1 =>
      have hptr : ∃ a₂, vOpt₂ = .ptr (.enum Blake3Spec.byteStreamEnum) a₂ := by
        cases heq with
        | refl => exact ⟨_, rfl⟩
        | ptr _ _ _ _ _ => exact ⟨_, rfl⟩
      obtain ⟨a₂, rfl⟩ := hptr
      obtain ⟨bs₂, hs₂, hd₂⟩ := hr₂.byteStream_inv
      exact byteStreamRel_heapValueEq_dataByteList (.nil h1) hs₂ heq hd₁ hd₂
    | cons h1 hhd1 htl1 =>
      have hptr : ∃ a₂, vOpt₂ = .ptr (.enum Blake3Spec.byteStreamEnum) a₂ := by
        cases heq with
        | refl => exact ⟨_, rfl⟩
        | ptr _ _ _ _ _ => exact ⟨_, rfl⟩
      obtain ⟨a₂, rfl⟩ := hptr
      obtain ⟨bs₂, hs₂, hd₂⟩ := hr₂.byteStream_inv
      exact byteStreamRel_heapValueEq_dataByteList (.cons h1 hhd1 htl1) hs₂ heq hd₁ hd₂
  · intro vsOpt vsOrig _ ih vOpt₂ vOrig₂ hr₂ heq
    have hxs : ∃ ysOpt, vOpt₂ = .tuple ysOpt ∧ List.Forall₂ (HeapValueEq hOpt) vsOpt ysOpt := by
      cases heq with
      | refl => exact ⟨vsOpt, rfl, List.forall₂_same.mpr fun x _ => .refl x⟩
      | tuple items => exact ⟨_, rfl, items⟩
    obtain ⟨ysOpt, rfl, hitems⟩ := hxs
    cases hr₂ with
    | byteList hs _ => cases hs
    | tuple hrel₂ => exact .tuple (ih hrel₂ hitems)
  · intro ty ctor vsOpt vsOrig _ _ _ ih vOpt₂ vOrig₂ hr₂ heq
    have hxs : ∃ ysOpt, vOpt₂ = .construct ty ctor ysOpt ∧
        List.Forall₂ (HeapValueEq hOpt) vsOpt ysOpt := by
      cases heq with
      | refl => exact ⟨vsOpt, rfl, List.forall₂_same.mpr fun x _ => .refl x⟩
      | construct items => exact ⟨_, rfl, items⟩
    obtain ⟨ysOpt, rfl, hitems⟩ := hxs
    cases hr₂ with
    | byteList hs _ => cases hs
    | construct _ _ hrel₂ => exact .construct (ih hrel₂ hitems)
  · intro tyOpt tyOrig aOpt aOrig uOpt uOrig hno hty hOpt1 hOrig1 htOpt1 htOrig1 _ ih vOpt₂ vOrig₂ hr₂ heq
    have hptr : ∃ aOpt₂, vOpt₂ = .ptr tyOpt aOpt₂ := by
      cases heq with
      | refl => exact ⟨_, rfl⟩
      | ptr _ _ _ _ _ => exact ⟨_, rfl⟩
    obtain ⟨aOpt₂, rfl⟩ := hptr
    cases hr₂ with
    | byteList hs _ =>
      have htyBS : tyOpt = Aiur.Ty.enum Blake3Spec.byteStreamEnum := by
        cases hs <;> rfl
      exact absurd (hty.symm.trans htyBS) (rewriteCoreTy_ne_byteStreamEnum d hno)
    | ptr hno₂ hty₂ hOpt2 hOrig2 _ htOrig2 hrel₂ =>
      have htyEq := rewriteCoreTy_inj d hno hno₂ (hty.symm.trans hty₂)
      subst htyEq
      have hc := heapValueEq_ptr_contents heq hOpt1 hOpt2
      exact .ptr hOrig1 hOrig2 htOrig1 htOrig2 (ih hrel₂ hc)
  · intro xs₂ ys₂ hrel₂ heqs
    cases heqs; cases hrel₂; exact .nil
  · intro a b l₁ l₂ _ _ ih1 ih2 xs₂ ys₂ hrel₂ heqs
    cases heqs with | cons he1 het =>
    cases hrel₂ with | cons hr1 hrt =>
    exact .cons (ih1 hr1 he1) (ih2 hrt het)

private theorem qualifyName_ne_of_safe {d : WitnessIO.DataByteListDesc}
    {nm : String}
    (hne1 : nm ≠ d.enumName) (hne2 : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum := by
  refine ⟨?_, ?_⟩
  · unfold qualifyName
    split
    · exact hne2
    · intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hne1 (String.ext h1)
  · intro h
    have hdol := congrArg (fun s => s.toList.contains '$') h
    have hBS : Blake3Spec.byteStreamEnum.toList.contains '$' = true := by
      unfold Blake3Spec.byteStreamEnum Aiur.Generic.Instance.symbol
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, String.toList_ofList]
      rfl
    have hQ : (qualifyName nm).toList.contains '$' = nm.toList.contains '$' := by
      unfold qualifyName
      split
      · rfl
      · unfold qualified moduleName
        have hPre : ("Prog" ++ "::").toList.contains '$' = false := by decide
        rw [String.toList_append, List.contains_append, hPre, Bool.false_or]
    rw [hQ, hBS] at hdol
    rw [hdol] at hNoDol
    cases hNoDol

private theorem qualifyName_eq_qualified_of_noColon {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm := by
  simp [qualifyName, h]

private theorem qualifyName_eq_self_of_colon {nm : String}
    (h : hasDoubleColon nm.toList = true) : qualifyName nm = nm := by
  simp [qualifyName, h]

private theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  have h1 := congrArg (fun s => s.toList.drop 6) h
  simp [qualified, moduleName, String.toList_append] at h1
  exact String.ext h1

private theorem qualified_ne_byteStreamEnum (nm : String) :
    qualified nm ≠ Blake3Spec.byteStreamEnum := by
  intro hEq
  have h1 := congrArg (fun s => s.toList.head?) hEq
  simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
    String.toList_append, String.toList_ofList] at h1

private theorem isProgQualified_qualified (nm : String) :
    isProgQualified (qualified nm) = true := by
  unfold isProgQualified qualified moduleName
  rw [String.toList_append]
  rfl

private theorem ne_qualified_of_not_isProgQualified {nm other : String}
    (h : isProgQualified nm = false) : nm ≠ qualified other := by
  intro heq
  rw [heq, isProgQualified_qualified] at h
  cases h

private theorem isZbsName_zbsHasVar (n : Nat) : isZbsName (zbsHasVar n) = true := by
  unfold isZbsName zbsHasVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsByteVar (n : Nat) : isZbsName (zbsByteVar n) = true := by
  unfold isZbsName zbsByteVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsRestVar (n : Nat) : isZbsName (zbsRestVar n) = true := by
  unfold isZbsName zbsRestVar; rw [String.toList_append]; rfl

private theorem ne_zbsHasVar_of_not_zbs {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsHasVar n := by
  intro h; rw [h, isZbsName_zbsHasVar] at hx; cases hx

private theorem ne_zbsByteVar_of_not_zbs {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsByteVar n := by
  intro h; rw [h, isZbsName_zbsByteVar] at hx; cases hx

private theorem ne_zbsRestVar_of_not_zbs {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsRestVar n := by
  intro h; rw [h, isZbsName_zbsRestVar] at hx; cases hx

private theorem zbsHasVar_ne_zbsByteVar (i j : Nat) : zbsHasVar i ≠ zbsByteVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsByteVar, String.toList_append] at hc

private theorem zbsHasVar_ne_zbsRestVar (i j : Nat) : zbsHasVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_ne_zbsRestVar (i j : Nat) : zbsByteVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsByteVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_inj {i j : Nat} (h : zbsByteVar i = zbsByteVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsByteVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem zbsRestVar_inj {i j : Nat} (h : zbsRestVar i = zbsRestVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsRestVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem namesNodup_iff_nodup {xs : List String} :
    namesNodup xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [namesNodup]
  | cons x rest ih =>
    simp [namesNodup, Bool.and_eq_true, List.nodup_cons, ih]

private theorem find?_eq_some_of_mem_nodup {α : Type} {key : α → String}
    {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hmem : x ∈ xs) :
    xs.find? (fun a => key a == key x) = some x := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hne : key a ≠ key x := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hrest, rfl⟩)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne, ih hnd.2 hrest]

private theorem findDataByteListDesc_ctors {enums : List Aiur.Generic.EnumDecl}
    {d : WitnessIO.DataByteListDesc}
    (hDesc : findDataByteListDesc enums (.named d.enumName []) = some d)
    (hCtorNd : ∀ ed ∈ enums, (ed.constructors.map (·.name)).Nodup) :
    (enums.any (·.name == d.enumName) = true) ∧
    findEnumCtorFields enums d.enumName d.nilCtor = some [] ∧
    findEnumCtorFields enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])] := by
  unfold findDataByteListDesc at hDesc
  dsimp only at hDesc
  cases hEn : enums.find? (·.name == d.enumName) with
  | none => rw [hEn] at hDesc; simp at hDesc
  | some ed =>
    rw [hEn] at hDesc
    dsimp only at hDesc
    split at hDesc
    · cases hNil : ed.constructors.find? (·.fields.isEmpty) with
      | none => rw [hNil] at hDesc; simp at hDesc
      | some cNil =>
        rw [hNil] at hDesc
        cases hCons : ed.constructors.find? (fun c => c.fields == [.field, .ptr (.named d.enumName [])]) with
        | none => rw [hCons] at hDesc; simp at hDesc
        | some cCons =>
          rw [hCons] at hDesc
          simp only [Option.some.injEq] at hDesc
          have hNilEq : cNil.name = d.nilCtor := congrArg WitnessIO.DataByteListDesc.nilCtor hDesc
          have hConsEq : cCons.name = d.consCtor := congrArg WitnessIO.DataByteListDesc.consCtor hDesc
          have hNilEmpty : cNil.fields = [] := List.isEmpty_iff.mp (by simpa using List.find?_some hNil)
          have hConsFields : cCons.fields = [.field, .ptr (.named d.enumName [])] :=
            beq_iff_eq.mp (by simpa using List.find?_some hCons)
          have hedMem : ed ∈ enums := List.mem_of_find?_eq_some hEn
          have hnd := hCtorNd ed hedMem
          have hFindNil : ed.constructors.find? (·.name == d.nilCtor) = some cNil := by
            rw [← hNilEq]
            exact find?_eq_some_of_mem_nodup hnd (List.mem_of_find?_eq_some hNil)
          have hFindCons : ed.constructors.find? (·.name == d.consCtor) = some cCons := by
            rw [← hConsEq]
            exact find?_eq_some_of_mem_nodup hnd (List.mem_of_find?_eq_some hCons)
          refine ⟨?_, ?_, ?_⟩
          · exact List.any_eq_true.mpr ⟨ed, hedMem, by simpa using List.find?_some hEn⟩
          · simp [findEnumCtorFields, hEn, hFindNil, hNilEmpty]
          · simp [findEnumCtorFields, hEn, hFindCons, hConsFields]
    · simp at hDesc

/-- Runtime typing invariant on `worldOpt` values matching `ByteListAbsTy`. Certifies that
every `.ptr` value is a genuine pointer (never a `Bytes::Stream`) and every `.enum d.enumName`
value is a valid `ByteStreamRel`. -/
inductive ValHasAbsTy (d : WitnessIO.DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (hOpt : Heap F) : ByteListAbsTy → SourceValue F → Prop where
  | pf {v : SourceValue F} :
      v.pointerFree = true →
      ValHasAbsTy d enums hOpt .pf v
  | tuple {ts : List ByteListAbsTy} {vs : List (SourceValue F)} :
      List.Forall₂ (ValHasAbsTy d enums hOpt) ts vs →
      ValHasAbsTy d enums hOpt (.tuple ts) (.tuple vs)
  | ptr {t : ByteListAbsTy} {tyOpt : Aiur.Ty} {aOpt : Nat} {uOpt : SourceValue F} :
      tyOpt ≠ .enum Blake3Spec.byteStreamEnum →
      hOpt[aOpt]? = some uOpt →
      uOpt.type = tyOpt →
      ValHasAbsTy d enums hOpt t uOpt →
      ValHasAbsTy d enums hOpt (.ptr t) (.ptr tyOpt aOpt)
  | byteList {bs : List UInt8} {v : SourceValue F} :
      ByteStreamRel hOpt bs v →
      ValHasAbsTy d enums hOpt (.enum d.enumName) v
  | enum {nm ctor : String} {ed : Aiur.Generic.EnumDecl} {c : Aiur.Generic.ConstructorDecl}
      {vs : List (SourceValue F)} :
      nm ≠ d.enumName →
      enums.find? (·.name == nm) = some ed →
      ed.constructors.find? (·.name == ctor) = some c →
      List.Forall₂ (ValHasAbsTy d enums hOpt) (absTyOfLowerList enums c.fields) vs →
      ValHasAbsTy d enums hOpt (.enum nm) (.construct (qualified nm) ctor vs)

omit [DecidableEq F] in
theorem ValHasAbsTy.mono {d : WitnessIO.DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {hOpt hOpt' : Heap F} (ext : Heap.Extends hOpt hOpt')
    {t : ByteListAbsTy} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt t v) :
    ValHasAbsTy d enums hOpt' t v := by
  induction hv using ValHasAbsTy.rec
    (motive_2 := fun ts vs _ => List.Forall₂ (ValHasAbsTy d enums hOpt') ts vs) with
  | pf hpf => exact .pf hpf
  | tuple _ ih => exact .tuple ih
  | ptr hne hget hty _ ih => exact .ptr hne (Blake3Spec.cell_extend ext hget) hty ih
  | byteList hs => exact .byteList (hs.mono ext)
  | «enum» hne hed hc _ ih => exact .enum hne hed hc ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
theorem ValHasAbsTy.pf_inv {d : WitnessIO.DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {hOpt : Heap F} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt .pf v) : v.pointerFree = true := by
  cases hv; assumption

omit [DecidableEq F] in
theorem ValHasAbsTy.byteList_inv {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {hOpt : Heap F} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt (.enum d.enumName) v) :
    ∃ bs : List UInt8, ByteStreamRel hOpt bs v := by
  cases hv with
  | byteList hs => exact ⟨_, hs⟩
  | «enum» hne _ _ _ => exact absurd rfl hne

omit [DecidableEq F] in
theorem ValHasAbsTy.ptr_inv {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {hOpt : Heap F} {t : ByteListAbsTy} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt (.ptr t) v) :
    ∃ tyOpt aOpt uOpt,
      v = .ptr tyOpt aOpt ∧ tyOpt ≠ .enum Blake3Spec.byteStreamEnum ∧
      hOpt[aOpt]? = some uOpt ∧ uOpt.type = tyOpt ∧ ValHasAbsTy d enums hOpt t uOpt := by
  cases hv with
  | ptr hne hget hty hu => exact ⟨_, _, _, rfl, hne, hget, hty, hu⟩

omit [DecidableEq F] in
private theorem valHasAbsTy_all_pf {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {hOpt : Heap F} :
    ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
      ts.all (· == .pf) = true →
      List.Forall₂ (ValHasAbsTy d enums hOpt) ts vs →
      ∀ v ∈ vs, v.pointerFree = true
  | [], [], _, .nil => fun _ h => by cases h
  | t :: ts, v :: vs, hall, .cons hv hrest => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨rfl, hall'⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hv.pf_inv
    · exact valHasAbsTy_all_pf hall' hrest x hmem

private theorem attach_map_val {α : Type} (xs : List α) :
    xs.attach.map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.attach_cons]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {A B : Type} (g : A → B)
    (f : B → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith f (xs.map g) vs = matchListWith (fun x v => f (g x) v) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, matchListWith, bind, Except.bind, pure, Except.pure]
      cases f (g x) v with
      | error _ => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some _ => rw [ih]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach {A : Type}
    (f : A → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith (fun p v => f p.val v) xs.attach vs = matchListWith f xs vs := by
  rw [← matchListWith_map Subtype.val f, attach_map_val]

private theorem constructorName_named_nil (nm : String) :
    constructorName [] (.named nm []) = nm := by
  simp [constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

omit [DecidableEq F] in
private theorem qualifyPatF_tuple (ps : List Pat) :
    qualifyPatF F (.tuple ps) = .tuple (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyPatF_array (ps : List Pat) :
    qualifyPatF F (.array ps) = .array (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyPatF_construct_named (nm ctor : String) (ps : List Pat) :
    qualifyPatF F (.construct (.named nm []) ctor ps) =
      .construct (.named (qualifyName nm) []) ctor (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

/-- Backward simulation of pattern matching (`some` and `none` outcomes simultaneously) for any
pattern satisfying `patSafeForByteListElim`. -/
theorem StreamValRel.matchPattern_sim {d : WitnessIO.DataByteListDesc}
    {worldOpt worldOrig : World F} {hOpt hOrig : Heap F} :
    ∀ {pat : Pat} {vOpt vOrig : SourceValue F},
      patSafeForByteListElim d pat = true →
      StreamValRel d hOpt hOrig vOpt vOrig →
      (∀ bindsOpt,
        worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok (some bindsOpt) →
        ∃ bindsOrig,
          worldOrig.matchPattern [] hOrig (qualifyPatF F pat) vOrig = .ok (some bindsOrig) ∧
          List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig ∧
          (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
          bindsOpt.map Prod.fst = pat.bindingNames) ∧
      (worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok none →
        worldOrig.matchPattern [] hOrig (qualifyPatF F pat) vOrig = .ok none)
  | .literal n, vOpt, vOrig, _, hr => by
    constructor
    · intro bindsOpt hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
      cases hr with
      | field x =>
        have hBinds : bindsOpt = [] := by
          simp only [Aiur.Pattern.bindings] at hm
          split at hm <;> simp at hm
          exact hm
        subst hBinds
        exact ⟨[], hm, .nil, (fun _ h => by cases h), by simp [Aiur.Generic.Pattern.bindingNames]⟩
      | byteList hs _ => cases hs <;> simp [Aiur.Pattern.bindings] at hm
      | tuple _ => simp [Aiur.Pattern.bindings] at hm
      | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
      | ptr _ _ _ _ _ _ _ => simp [Aiur.Pattern.bindings] at hm
    · intro hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
      cases hr with
      | field x => exact hm
      | byteList _ hd => cases hd <;> simp [Aiur.Pattern.bindings]
      | tuple _ => simp [Aiur.Pattern.bindings]
      | construct _ _ _ => simp [Aiur.Pattern.bindings]
      | ptr _ _ _ _ _ _ _ => simp [Aiur.Pattern.bindings]
  | .wildcard, _, _, _, _ => by
    constructor
    · intro bindsOpt hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm ⊢
      subst hm
      exact ⟨[], rfl, .nil, (fun _ h => by cases h), by simp [Aiur.Generic.Pattern.bindingNames]⟩
    · intro hm
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .bind x, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim] at hsafe
    constructor
    · intro bindsOpt hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm ⊢
      subst hm
      refine ⟨[(x, vOrig)], rfl, .cons ⟨rfl, hr⟩ .nil, ?_, by simp [Aiur.Generic.Pattern.bindingNames]⟩
      intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact by simpa using hsafe
    · intro hm
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .tuple ps, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim] at hsafe
    have hList : ∀ {qs : List Pat} {xsOpt xsOrig : List (SourceValue F)},
        patListSafeForByteListElim d qs = true →
        List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig →
        (∀ q ∈ qs, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
          (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
            ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
              List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
              (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
              bOpt.map Prod.fst = q.bindingNames) ∧
          (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
            worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none)) →
        (∀ bOpt,
          matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok (some bOpt) →
          ∃ bOrig,
            matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
              .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = qs.flatMap Aiur.Generic.Pattern.bindingNames) ∧
        (matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok none →
          matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
            .ok none) := by
      intro qs
      induction qs with
      | nil =>
        intro xsOpt xsOrig _ hxs _
        cases hxs with
        | nil =>
          refine ⟨fun bOpt hm => ?_, fun hm => ?_⟩
          · simp [matchListWith, pure, Except.pure] at hm; subst hm
            exact ⟨[], rfl, .nil, (fun _ h => by cases h), rfl⟩
          · simp [matchListWith, pure, Except.pure] at hm
        | cons _ _ =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
      | cons q qs ihL =>
        intro xsOpt xsOrig hsQ hxs ihOne
        simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsQ
        cases hxs with
        | nil =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
        | cons hx hxt =>
          have hq := ihOne q List.mem_cons_self _ _ hx
          have hrest := ihL hsQ.2 hxt (fun r hr => ihOne r (List.mem_cons_of_mem _ hr))
          constructor
          · intro bOpt hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => simp at hm
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, hrel1, hzbs1, hnm1⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => simp at hm
                  | some b2 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm
                    subst hm
                    obtain ⟨b2Orig, h2Orig, hrel2, hzbs2, hnm2⟩ := hrest.1 b2 h2
                    rw [h2Orig]
                    refine ⟨b1Orig ++ b2Orig, rfl, forall₂_append hrel1 hrel2, ?_, ?_⟩
                    · intro b hb
                      rcases List.mem_append.mp hb with hb1 | hb2
                      · exact hzbs1 b hb1
                      · exact hzbs2 b hb2
                    · simp [List.map_append, hnm1, hnm2]
          · intro hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none =>
                rw [hq.2 h1]
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, _, _, _⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => rw [hrest.2 h2]
                  | some b2 => simp at hm
    have ihElem : ∀ q ∈ ps, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
        (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
          ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = q.bindingNames) ∧
        (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
          worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none) := by
      intro q hq xOpt xOrig hrx
      have hsq : patSafeForByteListElim d q = true := by
        clear hList
        induction ps with
        | nil => cases hq
        | cons a as ihp =>
          simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsafe
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hsafe.1
          · exact ihp hsafe.2 hm
      exact StreamValRel.matchPattern_sim hsq hrx
    cases hr with
    | tuple hxs =>
      have hlen : _ = _ := hxs.length_eq
      have hL := hList hsafe hxs ihElem
      constructor
      · intro bOpt hm
        rw [qualifyPatF_tuple] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · simp [pure, Except.pure] at hm
        · next hne =>
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          obtain ⟨bOrig, hO, hR, hZ, hN⟩ := hL.1 bOpt hm
          exact ⟨bOrig, hO, hR, hZ, by simpa [Aiur.Generic.Pattern.bindingNames] using hN⟩
      · intro hm
        rw [qualifyPatF_tuple] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · next he => simp [he, pure, Except.pure]
        · next hne => rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hL.2 hm
    | field _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | byteList hs hd =>
      exact ⟨fun _ hm => by cases hs <;> (rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm),
        fun _ => by cases hd <;> (rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure])⟩
    | construct _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | ptr _ _ _ _ _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
  | .array ps, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim] at hsafe
    have hList : ∀ {qs : List Pat} {xsOpt xsOrig : List (SourceValue F)},
        patListSafeForByteListElim d qs = true →
        List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig →
        (∀ q ∈ qs, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
          (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
            ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
              List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
              (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
              bOpt.map Prod.fst = q.bindingNames) ∧
          (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
            worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none)) →
        (∀ bOpt,
          matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok (some bOpt) →
          ∃ bOrig,
            matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
              .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = qs.flatMap Aiur.Generic.Pattern.bindingNames) ∧
        (matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok none →
          matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
            .ok none) := by
      intro qs
      induction qs with
      | nil =>
        intro xsOpt xsOrig _ hxs _
        cases hxs with
        | nil =>
          refine ⟨fun bOpt hm => ?_, fun hm => ?_⟩
          · simp [matchListWith, pure, Except.pure] at hm; subst hm
            exact ⟨[], rfl, .nil, (fun _ h => by cases h), rfl⟩
          · simp [matchListWith, pure, Except.pure] at hm
        | cons _ _ =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
      | cons q qs ihL =>
        intro xsOpt xsOrig hsQ hxs ihOne
        simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsQ
        cases hxs with
        | nil =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
        | cons hx hxt =>
          have hq := ihOne q List.mem_cons_self _ _ hx
          have hrest := ihL hsQ.2 hxt (fun r hr => ihOne r (List.mem_cons_of_mem _ hr))
          constructor
          · intro bOpt hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => simp at hm
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, hrel1, hzbs1, hnm1⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => simp at hm
                  | some b2 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm
                    subst hm
                    obtain ⟨b2Orig, h2Orig, hrel2, hzbs2, hnm2⟩ := hrest.1 b2 h2
                    rw [h2Orig]
                    refine ⟨b1Orig ++ b2Orig, rfl, forall₂_append hrel1 hrel2, ?_, ?_⟩
                    · intro b hb
                      rcases List.mem_append.mp hb with hb1 | hb2
                      · exact hzbs1 b hb1
                      · exact hzbs2 b hb2
                    · simp [List.map_append, hnm1, hnm2]
          · intro hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => rw [hq.2 h1]
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, _, _, _⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => rw [hrest.2 h2]
                  | some b2 => simp at hm
    have ihElem : ∀ q ∈ ps, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
        (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
          ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = q.bindingNames) ∧
        (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
          worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none) := by
      intro q hq xOpt xOrig hrx
      have hsq : patSafeForByteListElim d q = true := by
        clear hList
        induction ps with
        | nil => cases hq
        | cons a as ihp =>
          simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsafe
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hsafe.1
          · exact ihp hsafe.2 hm
      exact StreamValRel.matchPattern_sim hsq hrx
    cases hr with
    | tuple hxs =>
      have hlen : _ = _ := hxs.length_eq
      have hL := hList hsafe hxs ihElem
      constructor
      · intro bOpt hm
        rw [qualifyPatF_array] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · simp [pure, Except.pure] at hm
        · next hne =>
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          obtain ⟨bOrig, hO, hR, hZ, hN⟩ := hL.1 bOpt hm
          exact ⟨bOrig, hO, hR, hZ, by simpa [Aiur.Generic.Pattern.bindingNames] using hN⟩
      · intro hm
        rw [qualifyPatF_array] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · next he => simp [he, pure, Except.pure]
        · next hne => rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hL.2 hm
    | field _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | byteList hs hd =>
      exact ⟨fun _ hm => by cases hs <;> (rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm),
        fun _ => by cases hd <;> (rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure])⟩
    | construct _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | ptr _ _ _ _ _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
  | .construct (.named nm []) ctor ps, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hsafe
    obtain ⟨⟨⟨hne1, hne2⟩, hNoDol⟩, hpsSafe⟩ := hsafe
    have hQNe := qualifyName_ne_of_safe hne1 hne2 hNoDol
    have hList : ∀ {qs : List Pat} {xsOpt xsOrig : List (SourceValue F)},
        patListSafeForByteListElim d qs = true →
        List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig →
        (∀ q ∈ qs, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
          (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
            ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
              List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
              (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
              bOpt.map Prod.fst = q.bindingNames) ∧
          (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
            worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none)) →
        (∀ bOpt,
          matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok (some bOpt) →
          ∃ bOrig,
            matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
              .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = qs.flatMap Aiur.Generic.Pattern.bindingNames) ∧
        (matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok none →
          matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
            .ok none) := by
      intro qs
      induction qs with
      | nil =>
        intro xsOpt xsOrig _ hxs _
        cases hxs with
        | nil =>
          refine ⟨fun bOpt hm => ?_, fun hm => ?_⟩
          · simp [matchListWith, pure, Except.pure] at hm; subst hm
            exact ⟨[], rfl, .nil, (fun _ h => by cases h), rfl⟩
          · simp [matchListWith, pure, Except.pure] at hm
        | cons _ _ =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
      | cons q qs ihL =>
        intro xsOpt xsOrig hsQ hxs ihOne
        simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsQ
        cases hxs with
        | nil =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
        | cons hx hxt =>
          have hq := ihOne q List.mem_cons_self _ _ hx
          have hrest := ihL hsQ.2 hxt (fun r hr => ihOne r (List.mem_cons_of_mem _ hr))
          constructor
          · intro bOpt hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => simp at hm
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, hrel1, hzbs1, hnm1⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => simp at hm
                  | some b2 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm
                    subst hm
                    obtain ⟨b2Orig, h2Orig, hrel2, hzbs2, hnm2⟩ := hrest.1 b2 h2
                    rw [h2Orig]
                    refine ⟨b1Orig ++ b2Orig, rfl, forall₂_append hrel1 hrel2, ?_, ?_⟩
                    · intro b hb
                      rcases List.mem_append.mp hb with hb1 | hb2
                      · exact hzbs1 b hb1
                      · exact hzbs2 b hb2
                    · simp [List.map_append, hnm1, hnm2]
          · intro hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => rw [hq.2 h1]
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, _, _, _⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => rw [hrest.2 h2]
                  | some b2 => simp at hm
    have ihElem : ∀ q ∈ ps, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
        (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
          ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = q.bindingNames) ∧
        (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
          worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none) := by
      intro q hq xOpt xOrig hrx
      have hsq : patSafeForByteListElim d q = true := by
        clear hList
        induction ps with
        | nil => cases hq
        | cons a as ihp =>
          simp only [patListSafeForByteListElim, Bool.and_eq_true] at hpsSafe
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hpsSafe.1
          · exact ihp hpsSafe.2 hm
      exact StreamValRel.matchPattern_sim hsq hrx
    cases hr with
    | construct _ _ hxs =>
      have hlen : _ = _ := hxs.length_eq
      have hL := hList hpsSafe hxs ihElem
      constructor
      · intro bOpt hm
        rw [qualifyPatF_construct_named] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · simp [pure, Except.pure] at hm
        · next hne =>
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          obtain ⟨bOrig, hO, hR, hZ, hN⟩ := hL.1 bOpt hm
          exact ⟨bOrig, hO, hR, hZ, by simpa [Aiur.Generic.Pattern.bindingNames] using hN⟩
      · intro hm
        rw [qualifyPatF_construct_named] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · next he => simp [he, pure, Except.pure]
        · next hne => rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hL.2 hm
    | field _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_construct_named]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | tuple _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_construct_named]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | ptr _ _ _ _ _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_construct_named]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | byteList hs hd =>
      refine ⟨fun _ hm => by cases hs <;> (rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm),
        fun _ => ?_⟩
      rw [qualifyPatF_construct_named]
      cases hd <;>
        simp [World.matchPattern, matchPatternWith, constructorName_named_nil,
          bne_iff_ne, Ne.symm hQNe.1, pure, Except.pure]
  | .global _ _, _, _, hsafe, _ | .load _, _, _, hsafe, _ | .orElse _ _ _, _, _, hsafe, _
  | .repeat _ _, _, _, hsafe, _ | .record _ _, _, _, hsafe, _ | .constructAs _ _ _ _, _, _, hsafe, _
  | .construct .field _ _, _, _, hsafe, _ | .construct (.param _) _ _, _, _, hsafe, _
  | .construct (.ptr _) _ _, _, _, hsafe, _ | .construct (.tuple _) _ _, _, _, hsafe, _
  | .construct (.array _ _) _ _, _, _, hsafe, _
  | .construct (.named _ (_ :: _)) _ _, _, _, hsafe, _ => by
    simp [patSafeForByteListElim] at hsafe
termination_by pat _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

/-- `ValHasAbsTy` preservation across `bindPatAbsTy?` and `World.matchPattern`. -/
theorem ValHasAbsTy.matchPattern_bind {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {worldOpt : World F} {hOpt : Heap F} :
    ∀ {pat : Pat} {tv : ByteListAbsTy} {vOpt : SourceValue F}
      {env env' : List (String × ByteListAbsTy)} {bindsOpt : Environment F Nat},
      patSafeForByteListElim d pat = true →
      ValHasAbsTy d enums hOpt tv vOpt →
      bindPatAbsTy? enums pat tv env = some env' →
      worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok (some bindsOpt) →
      ∃ bindsAbs,
        env' = bindsAbs ++ env ∧
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bindsOpt bindsAbs
  | .wildcard, _, _, env, env', bindsOpt, _, _, hbind, hm => by
    simp only [bindPatAbsTy?, Option.some.injEq] at hbind
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hbind hm
    exact ⟨[], rfl, .nil⟩
  | .literal n, tv, vOpt, env, env', bindsOpt, _, _, hbind, hm => by
    cases tv with
    | pf =>
      simp only [bindPatAbsTy?, Option.some.injEq] at hbind; subst hbind
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
      cases vOpt with
      | field x =>
        simp only [Aiur.Pattern.bindings] at hm
        split at hm <;> simp at hm; subst hm
        exact ⟨[], rfl, .nil⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
    | tuple _ | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .bind x, tv, vOpt, env, env', bindsOpt, _, hv, hbind, hm => by
    simp only [bindPatAbsTy?, Option.some.injEq] at hbind; subst hbind
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    exact ⟨[(x, tv)], rfl, .cons ⟨rfl, hv⟩ .nil⟩
  | .tuple ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim] at hsafe
    rw [qualifyPatF_tuple] at hm
    cases vOpt with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, List.length_map,
        matchListWith_attach, matchListWith_map] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, w.pointerFree = true) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ws e0 e1 bOpt _ _ hb hm' _
            cases ws with
            | nil =>
              simp [bindPatListUniformAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hm'
          | cons q qs ihL =>
            intro ws e0 e1 bOpt hsq hpf hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ws with
            | nil => simp [matchListWith, pure, Except.pure] at hm'
            | cons w ws =>
              simp only [bindPatListUniformAbsTy?] at hb
              cases hb2 : bindPatListUniformAbsTy? enums qs .pf e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) w with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.pf (hpf w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy d enums hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ts ws e0 e1 bOpt _ htw hb hm' _
            cases ts with
            | nil =>
              cases htw
              simp [bindPatListAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [bindPatListAbsTy?] at hb
          | cons q qs ihL =>
            intro ts ws e0 e1 bOpt hsq htw hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ts with
            | nil => simp [bindPatListAbsTy?] at hb
            | cons t ts =>
              cases htw with | cons hvw htws =>
              simp only [bindPatListAbsTy?] at hb
              cases hb2 : bindPatListAbsTy? enums qs ts e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2 htws hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self t _ eMid e1 b1
                          hsq.1 hvw hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          have hpf := pointerFree_tuple_iff.mp hv.pf_inv
          exact hUnif hsafe hpf hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
            ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
        | tuple ts =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · cases hv with | tuple htw =>
            exact hTyped hsafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
          · cases hbind
        | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .array ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim] at hsafe
    rw [qualifyPatF_array] at hm
    cases vOpt with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, List.length_map,
        matchListWith_attach, matchListWith_map] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, w.pointerFree = true) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ws e0 e1 bOpt _ _ hb hm' _
            cases ws with
            | nil =>
              simp [bindPatListUniformAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hm'
          | cons q qs ihL =>
            intro ws e0 e1 bOpt hsq hpf hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ws with
            | nil => simp [matchListWith, pure, Except.pure] at hm'
            | cons w ws =>
              simp only [bindPatListUniformAbsTy?] at hb
              cases hb2 : bindPatListUniformAbsTy? enums qs .pf e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) w with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.pf (hpf w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy d enums hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ts ws e0 e1 bOpt _ htw hb hm' _
            cases ts with
            | nil =>
              cases htw
              simp [bindPatListAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [bindPatListAbsTy?] at hb
          | cons q qs ihL =>
            intro ts ws e0 e1 bOpt hsq htw hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ts with
            | nil => simp [bindPatListAbsTy?] at hb
            | cons t ts =>
              cases htw with | cons hvw htws =>
              simp only [bindPatListAbsTy?] at hb
              cases hb2 : bindPatListAbsTy? enums qs ts e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2 htws hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self t _ eMid e1 b1
                          hsq.1 hvw hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          have hpf := pointerFree_tuple_iff.mp hv.pf_inv
          exact hUnif hsafe hpf hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
            ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
        | tuple ts =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · cases hv with | tuple htw =>
            exact hTyped hsafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
          · cases hbind
        | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .construct (.named en []) ctor ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim, Bool.and_eq_true, bne_iff_ne] at hsafe
    obtain ⟨_, hpsSafe⟩ := hsafe
    rw [qualifyPatF_construct_named] at hm
    cases vOpt with
    | field _ | tuple _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | construct actualNm actualCtor vs =>
      simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, List.length_map,
        matchListWith_attach, matchListWith_map] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hcond
        obtain ⟨⟨_, hCtorEq⟩, _⟩ := hcond
        subst hCtorEq
        have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, w.pointerFree = true) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ws e0 e1 bOpt _ _ hb hm' _
            cases ws with
            | nil =>
              simp [bindPatListUniformAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hm'
          | cons q qs ihL =>
            intro ws e0 e1 bOpt hsq hpf hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ws with
            | nil => simp [matchListWith, pure, Except.pure] at hm'
            | cons w ws =>
              simp only [bindPatListUniformAbsTy?] at hb
              cases hb2 : bindPatListUniformAbsTy? enums qs .pf e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) w with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.pf (hpf w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy d enums hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ts ws e0 e1 bOpt _ htw hb hm' _
            cases ts with
            | nil =>
              cases htw
              simp [bindPatListAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [bindPatListAbsTy?] at hb
          | cons q qs ihL =>
            intro ts ws e0 e1 bOpt hsq htw hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ts with
            | nil => simp [bindPatListAbsTy?] at hb
            | cons t ts =>
              cases htw with | cons hvw htws =>
              simp only [bindPatListAbsTy?] at hb
              cases hb2 : bindPatListAbsTy? enums qs ts e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2 htws hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self t _ eMid e1 b1
                          hsq.1 hvw hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · have hpf := pointerFree_construct_iff.mp hv.pf_inv
            exact hUnif hpsSafe hpf hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
          · cases hbind
        | «enum» en' =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · next hEqEn =>
            have hEnEq : en = en' := beq_iff_eq.mp hEqEn
            subst hEnEq
            cases hv with
            | byteList hs => cases hs
            | «enum» _ hed hc htw =>
              simp only [findEnumCtorFields, hed, hc] at hbind
              split at hbind
              · exact hTyped hpsSafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
                  ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
              · cases hbind
          · cases hbind
        | tuple _ | ptr _ => simp [bindPatAbsTy?] at hbind
  | .global _ _, _, _, _, _, _, hsafe, _, _, _ | .load _, _, _, _, _, _, hsafe, _, _, _
  | .orElse _ _ _, _, _, _, _, _, hsafe, _, _, _ | .repeat _ _, _, _, _, _, _, hsafe, _, _, _
  | .record _ _, _, _, _, _, _, hsafe, _, _, _ | .constructAs _ _ _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct .field _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.param _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.ptr _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.tuple _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.array _ _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.named _ (_ :: _)) _ _, _, _, _, _, _, hsafe, _, _, _ => by
    simp [patSafeForByteListElim] at hsafe
termination_by pat _ _ _ _ _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega


/-- A `Constant F` (necessarily pointer-free) containing neither `qualified d.enumName`
nor `Blake3Spec.byteStreamEnum` constructors anywhere inside it. -/
def ConstantSafeForByteList {F : Type} (d : WitnessIO.DataByteListDesc) : Constant F → Prop
  | .field _ => True
  | .tuple xs => ∀ x ∈ xs, ConstantSafeForByteList d x
  | .construct nm _ xs =>
    nm ≠ qualified d.enumName ∧ nm ≠ Blake3Spec.byteStreamEnum ∧
    ∀ x ∈ xs, ConstantSafeForByteList d x
  | .ptr _ a => Empty.elim a


/-- Bindings produced by matching `Cons(p0, p1)` (or `.wildcard`) against `[v0, v1]` in `worldOrig`. -/
def consArmBinds (p0 p1 : Pat) (v0 v1 : SourceValue F) : Environment F Nat :=
  (match p0 with | .bind q0 => [(q0, v0)] | _ => []) ++
  (match p1 with | .bind q1 => [(q1, v1)] | _ => [])


end ZeroCopyCoreSection

end IxCC.AiurBackend.CompressionIntrinsicsProof
