import IxCCAiur.ZeroCopyCore
import IxCCAiur.CompressionCore
import IxCCAiur.ParamsEntryRel
import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.HeapValRel
import IxCCAiur.RomDepthCore
import IxCCAiur.WorldMask

/-! # Certified Stage A Bridge: Depth-Preserving `ByteList → Bytes::Stream` & `readParamsStreamFn`

Proves depth-preserving backward soundness and zero-slack ROM constructor-depth bounding for
**Stage A** (`ByteList → Bytes::Stream` elimination + `readParamsStreamFn` / `paramsEntryStreamFn`):

1. **Generalized `ValNoStreamOrD` & `ValHasAbsTy2` (Section 1):**
   Generalizes `CompressionIntrinsicsProof.ValHasAbsTy.pf` to arbitrary `D`-free / stream-free
   heap values (covering `Lists::List<UInt64::U64>` BigNat limbs and recursive non-`D` enums such
   as `D254`), proving `StreamValRel ↔ HeapValRel` under `ValNoStreamOrD` and closed-set
   pattern-binding soundness via `enumClosureNoD`.
2. **`ShadowHeap` & Exact ROM Pigeonhole Bound (Section 2):**
   Relates every virtual heap cell in `hOrig` to a real ROM-backed cell in `hOpt` via
   `ShadowValRel` (either structural shadow or `ByteStreamRel ↔ DataByteListRel` node), proving
   `firValCtorDepth v ≤ romValDepthBound rom` with **+0** ROM slack (no `Heap.Extends hOrig hOpt`).
3. **Exact-Depth `HeapValRel` + `ShadowHeap` World Transport & Return-Safety Gate (Section 3):**
   Transports `EvalFnN` derivations across agreeing sub-worlds at **exact depth `d`** while
   preserving `HeapValRel` and `ShadowHeap`, and verifies `ValNoStreamOrD` on returned values via
   a decidable 2-level (`cond` / `uncond`) return-safety certificate (`checkRetSafetyMap`).
4. **Proof-Only `peelStep 64` (`_virtual_toStream64`), `StreamInBridge.ofToStream64`, & `f13` (Section 4):**
   Defines inline 64-byte-unrolled `peelStep 64` (with `peelStep 0` inline `.nil` check and
   depth-0 `UInt8::from_field` map checks), proves strict `Blake3::hash` depth-to-length bound
   (`2 ≤ dHash ∧ bytes.length ≤ 64 * (dHash - 1)`), discharges `blake3.hash_words` (`f13`) at
   exact depth `d'` (**+0** slack), and builds `StreamInBridge.ofToStream64` for `BigBoundHookBelow`
   on `virtualOrigWorld` with zero new `hBody` proofs.
5. **Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` (Section 5):**
   Lifts `EvalFnN worldOpt depth` directly to `EvalFnN worldOrig depth` (**exact `dOrig = dOpt`**,
   `+0` depth slack) while maintaining `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`.
6. **Existential `ParamsStreamRel` → `ParamsRel` Lifting (Section 6):**
   Constructs virtual `(hOrig, vpOrig)` satisfying `ParamsRel ∧ StreamValRel ∧ ValHasAbsTy2 ∧ ShadowHeap`.
7. **Concrete `virtualOrigWorld` Construction & Bridges (Section 7):**
   Packages `virtualOrigWorld`, `BigLoweredWorld`, `Blake3LibraryWorld`, and `StreamWorldBridgeN`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon isPlainExpr isPlainList isPlainArms
   isPlainExpr_qualifyExprF vE litE letE matchE callE funName ctorNameOf)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_binary_inv
   evalExprN_call_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_construct_inv)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName scanFeatures dataIsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields firValCtorDepth firValCtorDepthList isUnboundFnName BigLoweredWorld)
open IxCC.AiurBackend.BigNatChainBridge
  (aiurValInlineDepth aiurValListInlineDepth romMaxInlineDepth romValDepthBound
   aiurValInlineDepth_le_romMaxInlineDepth)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel DataByteListDesc IxVMIOWorld)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList
   consArmBinds)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.ParamsEntry
open IxCC.AiurBackend.BoundLink (DigestWordsLayout firDigestWords)
open IxCC.AiurBackend.CodecBytesBoundSound
  (StreamInBridge DataByteListLayout FirByteListVal
   BigSlotBridge BigBoundSoundRelativeBelow)

/-! ## Section 1: `coreTyNoStreamOrD`, `ValNoStreamOrD`, `enumClosureNoD`, `ValHasAbsTy2` -/

section ValueAndAbsTy

variable {F : Type} [Field F] [DecidableEq F]

/-- True iff core Aiur type `t` contains neither `qualified d.enumName` nor
`Blake3Spec.byteStreamEnum`. -/
def coreTyNoStreamOrD (d : DataByteListDesc) : Aiur.Ty → Prop
  | .field => True
  | .tuple ts => ∀ t ∈ ts, coreTyNoStreamOrD d t
  | .ptr t => coreTyNoStreamOrD d t
  | .enum nm => nm ≠ qualified d.enumName ∧ nm ≠ Blake3Spec.byteStreamEnum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

theorem coreTyNoStreamOrD_noByteStream {d : DataByteListDesc} :
    ∀ {t : Aiur.Ty}, coreTyNoStreamOrD d t → coreTyNoByteStream t
  | .field, _ => by simp [coreTyNoByteStream]
  | .tuple ts, h => by
    simp only [coreTyNoStreamOrD, coreTyNoByteStream] at h ⊢
    intro t ht
    exact coreTyNoStreamOrD_noByteStream (h t ht)
  | .ptr t, h => by
    simp only [coreTyNoStreamOrD, coreTyNoByteStream] at h ⊢
    exact coreTyNoStreamOrD_noByteStream h
  | .enum _, h => by
    simp only [coreTyNoStreamOrD, coreTyNoByteStream] at h ⊢
    exact h.2
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

theorem rewriteCoreTy_eq_of_noStreamOrD {d : DataByteListDesc} :
    ∀ {t : Aiur.Ty}, coreTyNoStreamOrD d t → rewriteCoreTy d t = t
  | .field, _ => by simp [rewriteCoreTy]
  | .tuple ts, h => by
    simp only [coreTyNoStreamOrD] at h
    simp only [rewriteCoreTy, Aiur.Ty.tuple.injEq]
    have go : ∀ {xs : List Aiur.Ty},
        (∀ x ∈ xs, rewriteCoreTy d x = x) → xs.map (rewriteCoreTy d) = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hx
        simp [hx x List.mem_cons_self, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    exact go fun x hx => rewriteCoreTy_eq_of_noStreamOrD (h x hx)
  | .ptr t, h => by
    simp only [coreTyNoStreamOrD] at h
    simp only [rewriteCoreTy, Aiur.Ty.ptr.injEq]
    exact rewriteCoreTy_eq_of_noStreamOrD h
  | .enum nm, h => by
    simp only [coreTyNoStreamOrD] at h
    simp [rewriteCoreTy, beq_eq_false_iff_ne.mpr h.1]
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

theorem rewriteCoreTy_ne_byteStreamEnum' (d : DataByteListDesc) :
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

/-- Runtime invariant on a `SourceValue F` on heap `h`: no reachable constructor or pointer cell
has type `qualified d.enumName` or `Blake3Spec.byteStreamEnum`. Strictly generalizes
`Value.pointerFree = true` to include `Lists::List<UInt64::U64>` and arbitrary non-`D` heap data. -/
inductive ValNoStreamOrD (d : DataByteListDesc) (h : Heap F) : SourceValue F → Prop where
  | field (x : F) : ValNoStreamOrD d h (.field x)
  | tuple {vs : List (SourceValue F)} :
      (∀ v ∈ vs, ValNoStreamOrD d h v) →
      ValNoStreamOrD d h (.tuple vs)
  | construct {ty ctor : String} {vs : List (SourceValue F)} :
      ty ≠ qualified d.enumName →
      ty ≠ Blake3Spec.byteStreamEnum →
      (∀ v ∈ vs, ValNoStreamOrD d h v) →
      ValNoStreamOrD d h (.construct ty ctor vs)
  | ptr {ty : Aiur.Ty} {a : Nat} {u : SourceValue F} :
      coreTyNoStreamOrD d ty →
      h[a]? = some u →
      u.type = ty →
      ValNoStreamOrD d h u →
      ValNoStreamOrD d h (.ptr ty a)

omit [Field F] [DecidableEq F] in
theorem ValNoStreamOrD.mono {d : DataByteListDesc} {h h' : Heap F}
    (ext : Heap.Extends h h') {v : SourceValue F} (hv : ValNoStreamOrD d h v) :
    ValNoStreamOrD d h' v := by
  induction hv with
  | field x => exact .field x
  | tuple _ ih => exact .tuple fun w hw => ih w hw
  | construct hne1 hne2 _ ih => exact .construct hne1 hne2 fun w hw => ih w hw
  | ptr hno hget hty _ ih => exact .ptr hno (ext.getElem?_eq hget) hty ih

omit [Field F] [DecidableEq F] in
theorem ValNoStreamOrD.type_noStreamOrD {d : DataByteListDesc} {h : Heap F}
    {v : SourceValue F} (hv : ValNoStreamOrD d h v) : coreTyNoStreamOrD d v.type := by
  induction hv with
  | field _ => simp [Value.type, coreTyNoStreamOrD]
  | tuple _ ih =>
    simp only [Value.type, coreTyNoStreamOrD]
    intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    exact ih w hw
  | construct hne1 hne2 _ _ =>
    simp only [Value.type, coreTyNoStreamOrD]
    exact ⟨hne1, hne2⟩
  | ptr hno _ _ _ _ =>
    simp only [Value.type, coreTyNoStreamOrD]
    exact hno

omit [Field F] [DecidableEq F] in
theorem ValNoStreamOrD.tuple_inv {d : DataByteListDesc} {h : Heap F}
    {vs : List (SourceValue F)} (hv : ValNoStreamOrD d h (.tuple vs)) :
    ∀ v ∈ vs, ValNoStreamOrD d h v := by
  cases hv; assumption

omit [Field F] [DecidableEq F] in
theorem ValNoStreamOrD.construct_inv {d : DataByteListDesc} {h : Heap F}
    {ty ctor : String} {vs : List (SourceValue F)}
    (hv : ValNoStreamOrD d h (.construct ty ctor vs)) :
    ty ≠ qualified d.enumName ∧ ty ≠ Blake3Spec.byteStreamEnum ∧
      ∀ v ∈ vs, ValNoStreamOrD d h v := by
  cases hv with | construct h1 h2 h3 => exact ⟨h1, h2, h3⟩

omit [Field F] [DecidableEq F] in
theorem ValNoStreamOrD.ptr_inv {d : DataByteListDesc} {h : Heap F}
    {ty : Aiur.Ty} {a : Nat} (hv : ValNoStreamOrD d h (.ptr ty a)) :
    coreTyNoStreamOrD d ty ∧ ∃ u, h[a]? = some u ∧ u.type = ty ∧ ValNoStreamOrD d h u := by
  cases hv with | ptr hno hget hty hu => exact ⟨hno, _, hget, hty, hu⟩

omit [Field F] [DecidableEq F] in
theorem ValNoStreamOrD.of_constantSafe {d : DataByteListDesc} {h : Heap F} :
    ∀ {c : Constant F}, ConstantSafeForByteList d c →
      ValNoStreamOrD d h (c.toValue : SourceValue F)
  | .field x, _ => by
    simp only [Constant.toValue, Value.mapAddress]
    exact .field x
  | .tuple xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    simp only [Constant.toValue, Value.mapAddress]
    refine .tuple fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ValNoStreamOrD.of_constantSafe (hc x hx)
  | .construct nm ctor xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    obtain ⟨hne1, hne2, hxs⟩ := hc
    simp only [Constant.toValue, Value.mapAddress]
    refine .construct hne1 hne2 fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ValNoStreamOrD.of_constantSafe (hxs x hx)
  | .ptr _ a, _ => Empty.elim a
termination_by c _ => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx
  all_goals omega

omit [DecidableEq F] in
theorem ValNoStreamOrD.of_dataByteListRel {d : DataByteListDesc} {en nilC consC : String}
    (hne1 : en ≠ qualified d.enumName) (hne2 : en ≠ Blake3Spec.byteStreamEnum)
    {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hd : DataByteListRel en nilC consC h bs v) :
    ValNoStreamOrD d h v := by
  induction hd with
  | nil => exact .construct hne1 hne2 (fun _ hmem => by cases hmem)
  | @cons b tl addr tv hat htl ih =>
    have hty : tv.type = .enum en := by cases htl <;> simp
    refine .construct hne1 hne2 fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .field _
    · exact .ptr (by simp [coreTyNoStreamOrD, hne1, hne2]) hat hty ih

omit [DecidableEq F] in
/-- **Forward direction of `StreamValRel ↔ HeapValRel` under `ValNoStreamOrD`:**
every `StreamValRel`-related pair whose `worldOpt` side avoids `D` and `Bytes::Stream` is
structurally bisimilar (`HeapValRel`). -/
theorem StreamValRel.toHeapValRel_of_noStreamOrD {d : DataByteListDesc}
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig)
    (hno : ValNoStreamOrD d hOpt vOpt) :
    HeapValRel hOpt hOrig vOpt vOrig := by
  revert hno
  refine StreamValRel.rec
    (motive_1 := fun a b _ => ValNoStreamOrD d hOpt a → HeapValRel hOpt hOrig a b)
    (motive_2 := fun xs ys _ =>
      (∀ x ∈ xs, ValNoStreamOrD d hOpt x) → List.Forall₂ (HeapValRel hOpt hOrig) xs ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro x _; exact .field x
  · intro _ _ _ hs _ hno'
    cases hs with
    | nil _ | cons _ _ _ =>
      obtain ⟨hct, _⟩ := hno'.ptr_inv
      simp only [coreTyNoStreamOrD] at hct
      exact absurd rfl hct.2
  · intro _ _ _ ih hno'; exact .tuple (ih hno'.tuple_inv)
  · intro _ _ _ _ _ _ _ ih hno'; exact .construct (ih hno'.construct_inv.2.2)
  · intro _ _ _ _ _ _ _ _ hO hR htO htR _ ih hno'
    obtain ⟨_, uOpt', hO', _, huNo⟩ := hno'.ptr_inv
    rw [hO] at hO'; injection hO' with huEq; subst huEq
    have hRelU := ih huNo
    have hTyEq : _ = _ := htO.symm.trans (hRelU.type_eq.trans htR)
    subst hTyEq
    exact .ptr hO hR htO htR hRelU
  · intro _; exact .nil
  · intro _ _ _ _ _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ List.mem_cons_self))
      (ih2 fun x hx => hall x (List.mem_cons_of_mem _ hx))

omit [DecidableEq F] in
/-- **Backward direction of `StreamValRel ↔ HeapValRel` under `ValNoStreamOrD`:**
every `HeapValRel`-related pair whose `worldOpt` side avoids `D` and `Bytes::Stream` satisfies
`StreamValRel`. -/
theorem HeapValRel.toStreamValRel_of_noStreamOrD {d : DataByteListDesc}
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : HeapValRel hOpt hOrig vOpt vOrig)
    (hno : ValNoStreamOrD d hOpt vOpt) :
    StreamValRel d hOpt hOrig vOpt vOrig := by
  revert hno
  refine HeapValRel.rec
    (motive_1 := fun a b _ => ValNoStreamOrD d hOpt a → StreamValRel d hOpt hOrig a b)
    (motive_2 := fun xs ys _ =>
      (∀ x ∈ xs, ValNoStreamOrD d hOpt x) → List.Forall₂ (StreamValRel d hOpt hOrig) xs ys)
    ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro x _; exact .field x
  · intro _ _ _ ih hno'; exact .tuple (ih hno'.tuple_inv)
  · intro _ _ _ _ _ ih hno'
    obtain ⟨hne1, hne2, hvs⟩ := hno'.construct_inv
    exact .construct hne1 hne2 (ih hvs)
  · intro _ _ _ _ _ hO hR htO htR _ ih hno'
    obtain ⟨hct, uOpt', hO', _, huNo⟩ := hno'.ptr_inv
    rw [hO] at hO'; injection hO' with huEq; subst huEq
    exact .ptr (coreTyNoStreamOrD_noByteStream hct)
      (rewriteCoreTy_eq_of_noStreamOrD hct).symm hO hR htO htR (ih huNo)
  · intro _; exact .nil
  · intro _ _ _ _ _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ List.mem_cons_self))
      (ih2 fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-! ### Closed-Set `D`-Free Abstract Types (`enumClosureNoD`) & `ValHasAbsTy2` -/

mutual

/-- True iff abstract type `t` never mentions `d.enumName` and every `.enum nm` inside it lies
in the closed `D`-free enum set `closed`. -/
def absTyNoDClosed (d : DataByteListDesc) (closed : List String) : ByteListAbsTy → Bool
  | .pf => true
  | .ptr t => absTyNoDClosed d closed t
  | .tuple ts => absTyNoDClosedList d closed ts
  | .enum nm => nm != d.enumName && closed.contains nm

def absTyNoDClosedList (d : DataByteListDesc) (closed : List String) : List ByteListAbsTy → Bool
  | [] => true
  | t :: ts => absTyNoDClosed d closed t && absTyNoDClosedList d closed ts

end

theorem absTyNoDClosedList_iff {d : DataByteListDesc} {closed : List String}
    {ts : List ByteListAbsTy} :
    absTyNoDClosedList d closed ts = true ↔ ∀ t ∈ ts, absTyNoDClosed d closed t = true := by
  induction ts with
  | nil => simp [absTyNoDClosedList]
  | cons t ts ih =>
    simp only [absTyNoDClosedList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

/-- Decidable closed-set certificate: every enum name `nm ∈ closed` is distinct from `d.enumName`
and every constructor field of `nm` in `enums` satisfies `absTyNoDClosed d closed`. Handles
arbitrary recursive and mutually recursive non-`D` enums (e.g., `D254` strings, `Expr`, `Name`). -/
def enumClosureNoD (d : DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (closed : List String) : Bool :=
  closed.all fun nm =>
    nm != d.enumName &&
    match enums.find? (·.name == nm) with
    | none => true
    | some ed =>
      ed.constructors.all fun c =>
        absTyNoDClosedList d closed (absTyOfLowerList enums c.fields)

/-- Compute the maximal `enumClosureNoD` set of `enums` by greatest-fixed-point pruning. -/
def computeNoDEnums (d : DataByteListDesc) (enums : List Aiur.Generic.EnumDecl) : List String :=
  let init := (enums.map (·.name)).filter (· != d.enumName)
  let step (cur : List String) : List String :=
    cur.filter fun nm =>
      nm != d.enumName &&
      match enums.find? (·.name == nm) with
      | none => true
      | some ed =>
        ed.constructors.all fun c =>
          absTyNoDClosedList d cur (absTyOfLowerList enums c.fields)
  let rec go : Nat → List String → List String
    | 0, cur => cur
    | fuel + 1, cur =>
      let next := step cur
      if next.length == cur.length then cur else go fuel next
  go (enums.length + 1) init

theorem enumClosureNoD_ctor_fields {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    (hcl : enumClosureNoD d enums closed = true)
    {nm : String} {ed : Aiur.Generic.EnumDecl} {c : Aiur.Generic.ConstructorDecl}
    (hmem : closed.contains nm = true)
    (hed : enums.find? (·.name == nm) = some ed)
    (hc : ed.constructors.find? (·.name == c.name) = some c) :
    absTyNoDClosedList d closed (absTyOfLowerList enums c.fields) = true := by
  have hnm : nm ∈ closed := List.contains_iff_mem.mp hmem
  have hall := List.all_eq_true.mp hcl nm hnm
  simp only [Bool.and_eq_true, hed] at hall
  exact List.all_eq_true.mp hall.2 c (List.mem_of_find?_eq_some hc)

theorem enumClosureNoD_ctor_fields_mem {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    (hcl : enumClosureNoD d enums closed = true)
    {nm : String} {ed : Aiur.Generic.EnumDecl} {c : Aiur.Generic.ConstructorDecl}
    (hmem : closed.contains nm = true)
    (hed : enums.find? (·.name == nm) = some ed)
    (hc : c ∈ ed.constructors) :
    absTyNoDClosedList d closed (absTyOfLowerList enums c.fields) = true := by
  have hnm : nm ∈ closed := List.contains_iff_mem.mp hmem
  have hall := List.all_eq_true.mp hcl nm hnm
  simp only [Bool.and_eq_true, hed] at hall
  exact List.all_eq_true.mp hall.2 c hc

/-- Generalized runtime typing invariant on `worldOpt` values matching `ByteListAbsTy`:
replaces `ValHasAbsTy.pf` (`pointerFree = true`) with `.noD` (`absTyNoDClosed = true` and
`ValNoStreamOrD`), seamlessly covering `Lists::List<UInt64::U64>` BigNat limbs and all 21
`D`-free certified bindings alongside `ByteStreamRel` values. -/
inductive ValHasAbsTy2 (d : DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (closed : List String) (hOpt : Heap F) : ByteListAbsTy → SourceValue F → Prop where
  | noD {t : ByteListAbsTy} {v : SourceValue F} :
      absTyNoDClosed d closed t = true →
      ValNoStreamOrD d hOpt v →
      ValHasAbsTy2 d enums closed hOpt t v
  | tuple {ts : List ByteListAbsTy} {vs : List (SourceValue F)} :
      List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts vs →
      ValHasAbsTy2 d enums closed hOpt (.tuple ts) (.tuple vs)
  | ptr {t : ByteListAbsTy} {tyOpt : Aiur.Ty} {aOpt : Nat} {uOpt : SourceValue F} :
      tyOpt ≠ .enum Blake3Spec.byteStreamEnum →
      hOpt[aOpt]? = some uOpt →
      uOpt.type = tyOpt →
      ValHasAbsTy2 d enums closed hOpt t uOpt →
      ValHasAbsTy2 d enums closed hOpt (.ptr t) (.ptr tyOpt aOpt)
  | byteList {bs : List UInt8} {v : SourceValue F} :
      ByteStreamRel hOpt bs v →
      ValHasAbsTy2 d enums closed hOpt (.enum d.enumName) v
  | enum {nm ctor : String} {ed : Aiur.Generic.EnumDecl}
      {c : Aiur.Generic.ConstructorDecl} {vs : List (SourceValue F)} :
      nm ≠ d.enumName →
      enums.find? (·.name == nm) = some ed →
      ed.constructors.find? (·.name == ctor) = some c →
      List.Forall₂ (ValHasAbsTy2 d enums closed hOpt)
        (absTyOfLowerList enums c.fields) vs →
      ValHasAbsTy2 d enums closed hOpt (.enum nm) (.construct (qualified nm) ctor vs)

omit [DecidableEq F] in
theorem ValHasAbsTy2.mono {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOpt' : Heap F} (ext : Heap.Extends hOpt hOpt')
    {t : ByteListAbsTy} {v : SourceValue F}
    (hv : ValHasAbsTy2 d enums closed hOpt t v) :
    ValHasAbsTy2 d enums closed hOpt' t v := by
  induction hv using ValHasAbsTy2.rec
    (motive_2 := fun ts vs _ => List.Forall₂ (ValHasAbsTy2 d enums closed hOpt') ts vs) with
  | noD hno hval => exact .noD hno (hval.mono ext)
  | tuple _ ih => exact .tuple ih
  | ptr hne hget hty _ ih => exact .ptr hne (ext.getElem?_eq hget) hty ih
  | byteList hs => exact .byteList (hs.mono ext)
  | «enum» hne hed hc _ ih => exact .enum hne hed hc ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
theorem ValHasAbsTy2.pf_inv {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F} {v : SourceValue F}
    (hv : ValHasAbsTy2 d enums closed hOpt .pf v) : ValNoStreamOrD d hOpt v := by
  cases hv with | noD _ hval => exact hval

omit [DecidableEq F] in
theorem ValHasAbsTy2.byteList_inv {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {v : SourceValue F} (hv : ValHasAbsTy2 d enums closed hOpt (.enum d.enumName) v) :
    ∃ bs : List UInt8, ByteStreamRel hOpt bs v := by
  cases hv with
  | noD hno _ => simp [absTyNoDClosed] at hno
  | byteList hs => exact ⟨_, hs⟩
  | «enum» hne _ _ _ => exact absurd rfl hne

omit [DecidableEq F] in
theorem ValHasAbsTy2.ptr_inv_of_ptr {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {t : ByteListAbsTy} {tyOpt : Aiur.Ty} {aOpt : Nat}
    (hv : ValHasAbsTy2 d enums closed hOpt (.ptr t) (.ptr tyOpt aOpt)) :
    tyOpt ≠ .enum Blake3Spec.byteStreamEnum ∧
      ∃ uOpt, hOpt[aOpt]? = some uOpt ∧ uOpt.type = tyOpt ∧
        ValHasAbsTy2 d enums closed hOpt t uOpt := by
  cases hv with
  | noD hno hval =>
    simp only [absTyNoDClosed] at hno
    obtain ⟨hct, uOpt, hget, hty, hu⟩ := hval.ptr_inv
    have hne : tyOpt ≠ .enum Blake3Spec.byteStreamEnum := by
      intro heq; rw [heq] at hct; simp only [coreTyNoStreamOrD] at hct; exact hct.2 rfl
    exact ⟨hne, uOpt, hget, hty, .noD hno hu⟩
  | ptr hne hget hty hu => exact ⟨hne, _, hget, hty, hu⟩

omit [DecidableEq F] in
theorem ValHasAbsTy2.index_inv {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {ts : List ByteListAbsTy} {vs : List (SourceValue F)}
    (hv : ValHasAbsTy2 d enums closed hOpt (.tuple ts) (.tuple vs))
    {i : Nat} {t' : ByteListAbsTy} {w : SourceValue F}
    (ht : ts[i]? = some t') (hw : vs[i]? = some w) :
    ValHasAbsTy2 d enums closed hOpt t' w := by
  cases hv with
  | noD hno hval =>
    simp only [absTyNoDClosed, absTyNoDClosedList_iff] at hno
    exact .noD (hno t' (List.mem_of_getElem? ht))
      (hval.tuple_inv w (List.mem_of_getElem? hw))
  | tuple htw =>
    induction htw generalizing i with
    | nil => simp at ht
    | cons hd _ ih =>
      cases i with
      | zero => simp at ht hw; subst ht hw; exact hd
      | succ j => exact ih ht hw

private theorem qualified_ne_byteStreamEnum_se (nm : String) :
    qualified nm ≠ Blake3Spec.byteStreamEnum := by
  intro hEq
  have h1 := congrArg (fun s => s.toList.head?) hEq
  simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
    String.toList_append, String.toList_ofList] at h1

private theorem qualified_inj_se {a b : String} (h : qualified a = qualified b) : a = b := by
  have h1 := congrArg (fun s => s.toList.drop 6) h
  simp [qualified, moduleName, String.toList_append] at h1
  exact String.ext h1

omit [DecidableEq F] in
theorem ValHasAbsTy2.valNoStreamOrD_of_absTyNoD {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    (hcl : enumClosureNoD d enums closed = true)
    {hOpt : Heap F} {t : ByteListAbsTy} {v : SourceValue F}
    (hno : absTyNoDClosed d closed t = true)
    (hv : ValHasAbsTy2 d enums closed hOpt t v) :
    ValNoStreamOrD d hOpt v := by
  revert hno
  refine ValHasAbsTy2.rec
    (motive_1 := fun t v _ => absTyNoDClosed d closed t = true → ValNoStreamOrD d hOpt v)
    (motive_2 := fun ts vs _ =>
      absTyNoDClosedList d closed ts = true → ∀ v ∈ vs, ValNoStreamOrD d hOpt v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv
  · intro _ _ _ hval _; exact hval
  · intro _ _ _ ih hno'
    simp only [absTyNoDClosed] at hno'
    exact .tuple (ih hno')
  · intro _ _ _ _ _ hget hty _ ih hno'
    simp only [absTyNoDClosed] at hno'
    have hu := ih hno'
    exact .ptr (hty ▸ hu.type_noStreamOrD) hget hty hu
  · intro _ _ _ hno'
    simp [absTyNoDClosed] at hno'
  · intro _ _ _ _ _ hne hed hc _ ih hno'
    simp only [absTyNoDClosed, Bool.and_eq_true] at hno'
    have hfields := enumClosureNoD_ctor_fields_mem hcl hno'.2 hed (List.mem_of_find?_eq_some hc)
    exact .construct (fun heq => hne (qualified_inj_se heq))
      (qualified_ne_byteStreamEnum_se _) (ih hfields)
  · intro _ _ h; cases h
  · intro _ _ _ _ _ _ ih1 ih2 hall v hv
    simp only [absTyNoDClosedList, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hv with rfl | hrest
    · exact ih1 hall.1
    · exact ih2 hall.2 v hrest

omit [DecidableEq F] in
theorem valHasAbsTy2_all_pf {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F} :
    ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
      ts.all (· == .pf) = true →
      List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts vs →
      ∀ v ∈ vs, ValNoStreamOrD d hOpt v
  | [], [], _, .nil => fun _ h => by cases h
  | t :: ts, v :: vs, hall, .cons hv hrest => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨rfl, hall'⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hv.pf_inv
    · exact valHasAbsTy2_all_pf hall' hrest x hmem

omit [DecidableEq F] in
/-- Lift a pointer-free `ConstantSafeForByteList` value typed by `ValHasAbsTy` into
`ValHasAbsTy2` (used for `.hint` expressions). -/
theorem ValHasAbsTy2.of_constant_valHasAbsTy {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F} :
    ∀ {t : ByteListAbsTy} {v : SourceValue F},
      CompressionIntrinsicsProof.ValHasAbsTy d enums hOpt t v →
      ValNoStreamOrD d hOpt v →
      ValHasAbsTy2 d enums closed hOpt t v := by
  intro t v hv hno
  revert hno
  refine CompressionIntrinsicsProof.ValHasAbsTy.rec
    (motive_1 := fun t v _ => ValNoStreamOrD d hOpt v → ValHasAbsTy2 d enums closed hOpt t v)
    (motive_2 := fun ts vs _ =>
      (∀ w ∈ vs, ValNoStreamOrD d hOpt w) → List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv
  · intro _ _ hno'; exact .noD rfl hno'
  · intro _ _ _ ih hno'; exact .tuple (ih hno'.tuple_inv)
  · intro _ _ _ _ hne hget hty _ ih hno'
    obtain ⟨_, u', hget', _, huNo⟩ := hno'.ptr_inv
    rw [hget] at hget'; injection hget' with huEq; subst huEq
    exact .ptr hne hget hty (ih huNo)
  · intro _ _ hs _; exact .byteList hs
  · intro _ _ _ _ _ hne hed hc _ ih hno'
    exact .enum hne hed hc (ih hno'.construct_inv.2.2)
  · intro _; exact .nil
  · intro _ _ _ _ _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ List.mem_cons_self))
      (ih2 fun w hw => hall w (List.mem_cons_of_mem _ hw))

private theorem attach_map_val_se {α : Type} (xs : List α) :
    xs.attach.map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.attach_cons]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map_se {A B : Type} (g : A → B)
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
private theorem matchListWith_attach_se {A : Type}
    (f : A → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith (fun p v => f p.val v) xs.attach vs = matchListWith f xs vs := by
  rw [← matchListWith_map_se Subtype.val f, attach_map_val_se]

private theorem constructorName_named_nil_se (nm : String) :
    constructorName [] (.named nm []) = nm := by
  simp [constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

omit [DecidableEq F] in
private theorem qualifyPatF_tuple_se (ps : List Pat) :
    qualifyPatF F (.tuple ps) = .tuple (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyPatF_array_se (ps : List Pat) :
    qualifyPatF F (.array ps) = .array (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyPatF_construct_named_se (nm ctor : String) (ps : List Pat) :
    qualifyPatF F (.construct (.named nm []) ctor ps) =
      .construct (.named (qualifyName nm) []) ctor (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
    List.map_map, Function.comp_def]

private theorem forall₂_append_se {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

/-- Pattern-binding preservation for `ValHasAbsTy2` under `enumClosureNoD`: every matched binding
of any `patSafeForByteListElim` pattern inherits `ValHasAbsTy2` (covering both `.noD` and
structural `.tuple` / `.enum` values). -/
theorem ValHasAbsTy2.matchPattern_bind {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    (hcl : enumClosureNoD d enums closed = true)
    {worldOpt : World F} {hOpt : Heap F} :
    ∀ {pat : Pat} {tv : ByteListAbsTy} {vOpt : SourceValue F}
      {env env' : List (String × ByteListAbsTy)} {bindsOpt : Environment F Nat},
      patSafeForByteListElim d pat = true →
      ValHasAbsTy2 d enums closed hOpt tv vOpt →
      bindPatAbsTy? enums pat tv env = some env' →
      worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok (some bindsOpt) →
      ∃ bindsAbs,
        env' = bindsAbs ++ env ∧
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
          bindsOpt bindsAbs
  | .wildcard, _, _, env, env', bindsOpt, _, _, hbind, hm => by
    simp only [bindPatAbsTy?, Option.some.injEq] at hbind; subst hbind
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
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
        split at hm <;> simp at hm
        subst hm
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
    rw [qualifyPatF_tuple_se] at hm
    cases vOpt with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, List.length_map, matchListWith_attach_se,
        matchListWith_map_se] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hLenNe =>
        have hLenVs : ps.length = vs.length := by simpa using hLenNe
        have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, ValNoStreamOrD d hOpt w) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy2 d enums closed hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                  bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                bOpt bAbs := by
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
            intro ws e0 e1 bOpt hsq hno hb hm' ih1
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
                    cases h2 : matchListWith
                        (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.noD rfl (hno w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc],
                          forall₂_append_se hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy2 d enums closed hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                  bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                bOpt bAbs := by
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
                    cases h2 : matchListWith
                        (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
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
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc],
                          forall₂_append_se hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          exact hUnif hsafe hv.pf_inv.tuple_inv hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
            ValHasAbsTy2.matchPattern_bind hcl hsq hvw hbq hmq)
        | tuple ts =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · next hlen =>
            have htw : List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts vs := by
              cases hv with
              | tuple h => exact h
              | noD hno hval =>
                simp only [absTyNoDClosed, absTyNoDClosedList_iff] at hno
                have hlenEq : ts.length = vs.length := (beq_iff_eq.mp hlen).symm.trans hLenVs
                exact List.forall₂_iff_get.mpr ⟨hlenEq, fun i hi1 hi2 =>
                  .noD (hno _ (List.getElem_mem hi1)) (hval.tuple_inv _ (List.getElem_mem hi2))⟩
            exact hTyped hsafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy2.matchPattern_bind hcl hsq hvw hbq hmq)
          · cases hbind
        | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .array ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim] at hsafe
    rw [qualifyPatF_array_se] at hm
    cases vOpt with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, List.length_map, matchListWith_attach_se,
        matchListWith_map_se] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hLenNe =>
        have hLenVs : ps.length = vs.length := by simpa using hLenNe
        have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, ValNoStreamOrD d hOpt w) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy2 d enums closed hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                  bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                bOpt bAbs := by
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
            intro ws e0 e1 bOpt hsq hno hb hm' ih1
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
                    cases h2 : matchListWith
                        (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.noD rfl (hno w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc],
                          forall₂_append_se hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy2 d enums closed hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                  bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2)
                bOpt bAbs := by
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
                    cases h2 : matchListWith
                        (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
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
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc],
                          forall₂_append_se hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          exact hUnif hsafe hv.pf_inv.tuple_inv hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
            ValHasAbsTy2.matchPattern_bind hcl hsq hvw hbq hmq)
        | tuple ts =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · next hlen =>
            have htw : List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) ts vs := by
              cases hv with
              | tuple h => exact h
              | noD hno hval =>
                simp only [absTyNoDClosed, absTyNoDClosedList_iff] at hno
                have hlenEq : ts.length = vs.length := (beq_iff_eq.mp hlen).symm.trans hLenVs
                exact List.forall₂_iff_get.mpr ⟨hlenEq, fun i hi1 hi2 =>
                  .noD (hno _ (List.getElem_mem hi1)) (hval.tuple_inv _ (List.getElem_mem hi2))⟩
            exact hTyped hsafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy2.matchPattern_bind hcl hsq hvw hbq hmq)
          · cases hbind
        | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .construct (.named en []) ctor ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim, Bool.and_eq_true, bne_iff_ne] at hsafe
    obtain ⟨_, hpsSafe⟩ := hsafe
    rw [qualifyPatF_construct_named_se] at hm
    cases vOpt with
    | field _ | tuple _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | construct actualNm actualCtor vs =>
      simp only [World.matchPattern, matchPatternWith, constructorName_named_nil_se, List.length_map,
        matchListWith_attach_se, matchListWith_map_se] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hcond
        obtain ⟨⟨_, hCtorEq⟩, hLenVs⟩ := hcond
        subst hCtorEq
        have hmTup : worldOpt.matchPattern [] hOpt (qualifyPatF F (.tuple ps)) (.tuple vs) =
            .ok (some bindsOpt) := by
          rw [qualifyPatF_tuple_se]
          simp only [World.matchPattern, matchPatternWith, List.length_map, hLenVs,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            matchListWith_attach_se, matchListWith_map_se]
          simpa [bind, Except.bind, pure, Except.pure] using hm
        have hsafeTup : patSafeForByteListElim d (.tuple ps) = true := hpsSafe
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · exact ValHasAbsTy2.matchPattern_bind hcl (pat := .tuple ps) (tv := .pf)
              (vOpt := .tuple vs) hsafeTup (.noD rfl (.tuple hv.pf_inv.construct_inv.2.2))
              hbind hmTup
          · cases hbind
        | «enum» en' =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · next hEqEn =>
            have hEnEq : en = en' := beq_iff_eq.mp hEqEn
            subst hEnEq
            cases hv with
            | byteList hs => cases hs
            | noD hno hval =>
              simp only [absTyNoDClosed, Bool.and_eq_true] at hno
              cases hF : findEnumCtorFields enums en actualCtor with
              | none => rw [hF] at hbind; simp at hbind
              | some fields =>
                rw [hF] at hbind; dsimp only at hbind
                split at hbind
                · next hlen =>
                  unfold findEnumCtorFields at hF
                  cases hed : enums.find? (·.name == en) with
                  | none => rw [hed] at hF; cases hF
                  | some ed =>
                    rw [hed] at hF; dsimp only at hF
                    cases hc : ed.constructors.find? (·.name == actualCtor) with
                    | none => rw [hc] at hF; cases hF
                    | some c =>
                      rw [hc] at hF; simp only [Option.some.injEq] at hF; subst hF
                      have hClF := enumClosureNoD_ctor_fields_mem hcl hno.2 hed
                        (List.mem_of_find?_eq_some hc)
                      have hTupNoD : ValHasAbsTy2 d enums closed hOpt
                          (.tuple (absTyOfLowerList enums c.fields)) (.tuple vs) :=
                        .noD (by simpa [absTyNoDClosed] using hClF)
                          (.tuple hval.construct_inv.2.2)
                      have hbindTup : bindPatAbsTy? enums (.tuple ps)
                          (.tuple (absTyOfLowerList enums c.fields)) env = some env' := by
                        simp [bindPatAbsTy?, hlen, hbind]
                      exact ValHasAbsTy2.matchPattern_bind hcl hsafeTup hTupNoD hbindTup hmTup
                · cases hbind
            | «enum» _ hed hc htw =>
              simp only [findEnumCtorFields, hed, hc] at hbind
              split at hbind
              · next hlen =>
                exact ValHasAbsTy2.matchPattern_bind hcl hsafeTup (.tuple htw)
                  (by simp [bindPatAbsTy?, hlen, hbind]) hmTup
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
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Environment simulation invariant mirroring `CompressionIntrinsicsProof.StreamEnvRel` with
`ValHasAbsTy2` (generalized `.noD` typing). -/
structure StreamEnvRel2 (d : DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (closed : List String) (c : Nat) (stepped : List (String × String × String))
    (loadMap : List (String × String)) (env : List (String × ByteListAbsTy))
    (hOpt hOrig : Heap F) (localsOpt localsOrig : Environment F Nat) : Prop where
  stepped_fresh : ∀ sVar bNm rNm, (sVar, bNm, rNm) ∈ stepped →
    !isZbsName sVar = true ∧ ∃ k < c, bNm = zbsByteVar k ∧ rNm = zbsRestVar k
  loadMap_fresh : ∀ q rNm, (q, rNm) ∈ loadMap →
    !isZbsName q = true ∧ ∃ k < c, rNm = zbsRestVar k
  regular : ∀ x t vOpt,
    !isZbsName x = true →
    loadMap.lookup x = none →
    env.lookup x = some t →
    localsOpt.find? (·.1 == x) = some (x, vOpt) →
    ∃ vOrig,
      localsOrig.find? (·.1 == x) = some (x, vOrig) ∧
      StreamValRel d hOpt hOrig vOpt vOrig ∧
      ValHasAbsTy2 d enums closed hOpt t vOpt
  stepped_ok : ∀ sVar bNm rNm,
    stepped.lookup sVar = some (bNm, rNm) →
    ∃ (b : UInt8) (rest : List UInt8) (rVal : SourceValue F)
      (tailAddr : Nat) (vTailOrig : SourceValue F),
      localsOpt.find? (·.1 == bNm) = some (bNm, .field (b.toNat : F)) ∧
      localsOpt.find? (·.1 == rNm) = some (rNm, rVal) ∧
      ByteStreamRel hOpt rest rVal ∧
      localsOrig.find? (·.1 == sVar) = some (sVar,
        .construct (qualified d.enumName) d.consCtor
          [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]) ∧
      hOrig[tailAddr]? = some vTailOrig ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig
  loadMap_ok : ∀ q rNm,
    loadMap.lookup q = some rNm →
    env.lookup q = some (.ptr (.enum d.enumName)) ∧
    ∃ (rest : List UInt8) (rVal : SourceValue F)
      (tailAddr : Nat) (vTailOrig : SourceValue F),
      localsOpt.find? (·.1 == rNm) = some (rNm, rVal) ∧
      ByteStreamRel hOpt rest rVal ∧
      localsOrig.find? (·.1 == q) = some (q, .ptr (.enum (qualified d.enumName)) tailAddr) ∧
      hOrig[tailAddr]? = some vTailOrig ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig

omit [DecidableEq F] in
theorem StreamEnvRel2.mono {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {c : Nat} {stepped : List (String × String × String)}
    {loadMap : List (String × String)} {env : List (String × ByteListAbsTy)}
    {hOpt hOpt' hOrig hOrig' : Heap F} {localsOpt localsOrig : Environment F Nat}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c stepped loadMap env hOpt' hOrig' localsOpt localsOrig where
  stepped_fresh := h.stepped_fresh
  loadMap_fresh := h.loadMap_fresh
  regular x t vOpt hnz hlm henv hopt := by
    obtain ⟨vOrig, horig, hr, ht⟩ := h.regular x t vOpt hnz hlm henv hopt
    exact ⟨vOrig, horig, hr.mono extOpt extOrig, ht.mono extOpt⟩
  stepped_ok sVar bNm rNm hsl := by
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar bNm rNm hsl
    exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs.mono extOpt, hs,
      extOrig.getElem?_eq hget, hdl.mono extOrig⟩
  loadMap_ok q rNm hlm := by
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q rNm hlm
    exact ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs.mono extOpt, hq,
      extOrig.getElem?_eq hget, hdl.mono extOrig⟩

omit [DecidableEq F] in
theorem StreamEnvRel2.weaken_c {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {c c' : Nat} (hle : c ≤ c')
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)} {hOpt hOrig : Heap F}
    {localsOpt localsOrig : Environment F Nat}
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c' stepped loadMap env hOpt hOrig localsOpt localsOrig where
  stepped_fresh s b r hmem := by
    obtain ⟨hnz, k, hk, hb, hr⟩ := h.stepped_fresh s b r hmem
    exact ⟨hnz, k, Nat.lt_of_lt_of_le hk hle, hb, hr⟩
  loadMap_fresh q r hmem := by
    obtain ⟨hnz, k, hk, hr⟩ := h.loadMap_fresh q r hmem
    exact ⟨hnz, k, Nat.lt_of_lt_of_le hk hle, hr⟩
  regular := h.regular
  stepped_ok := h.stepped_ok
  loadMap_ok := h.loadMap_ok

end ValueAndAbsTy

/-! ## Section 2: `ShadowValRel`, `ShadowHeap` & Exact ROM Pigeonhole Bound (`+0` Slack) -/

section ShadowHeapAndROM

variable {F : Type} [Field F] [DecidableEq F]

/-- Unified value-shadow relation relating a real `worldOpt` value `vOpt` on `hOpt` to a virtual
`worldOrig` value `vOrig` on `hOrig`, subsuming both `StreamValRel` and `HeapValRel`. -/
inductive ShadowValRel (d : DataByteListDesc) (hOpt hOrig : Heap F) :
    SourceValue F → SourceValue F → Prop where
  | field (x : F) : ShadowValRel d hOpt hOrig (.field x) (.field x)
  | byteList {bs : List UInt8} {vOpt vOrig : SourceValue F} :
      ByteStreamRel hOpt bs vOpt →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig →
      ShadowValRel d hOpt hOrig vOpt vOrig
  | tuple {vsOpt vsOrig : List (SourceValue F)} :
      List.Forall₂ (ShadowValRel d hOpt hOrig) vsOpt vsOrig →
      ShadowValRel d hOpt hOrig (.tuple vsOpt) (.tuple vsOrig)
  | construct {ty ctor : String} {vsOpt vsOrig : List (SourceValue F)} :
      List.Forall₂ (ShadowValRel d hOpt hOrig) vsOpt vsOrig →
      ShadowValRel d hOpt hOrig (.construct ty ctor vsOpt) (.construct ty ctor vsOrig)
  | ptr {tyOpt tyOrig : Aiur.Ty} {aOpt aOrig : Nat} {uOpt uOrig : SourceValue F} :
      hOpt[aOpt]? = some uOpt →
      hOrig[aOrig]? = some uOrig →
      uOpt.type = tyOpt →
      uOrig.type = tyOrig →
      ShadowValRel d hOpt hOrig uOpt uOrig →
      ShadowValRel d hOpt hOrig (.ptr tyOpt aOpt) (.ptr tyOrig aOrig)

omit [DecidableEq F] in
theorem ShadowValRel.mono {d : DataByteListDesc} {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {vOpt vOrig : SourceValue F} (hr : ShadowValRel d hOpt hOrig vOpt vOrig) :
    ShadowValRel d hOpt' hOrig' vOpt vOrig := by
  induction hr using ShadowValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (ShadowValRel d hOpt' hOrig') xs ys) with
  | field x => exact .field x
  | byteList hs hd => exact .byteList (hs.mono extOpt) (hd.mono extOrig)
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr hO hR htO htR _ ih =>
    exact .ptr (extOpt.getElem?_eq hO) (extOrig.getElem?_eq hR) htO htR ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
theorem ShadowValRel.ofStreamValRel {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F} (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    ShadowValRel d hOpt hOrig vOpt vOrig := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (ShadowValRel d hOpt hOrig) xs ys) with
  | field x => exact .field x
  | byteList hs hd => exact .byteList hs hd
  | tuple _ ih => exact .tuple ih
  | construct _ _ _ ih => exact .construct ih
  | ptr _ _ hO hR htO htR _ ih => exact .ptr hO hR htO htR ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
theorem ShadowValRel.ofHeapValRel {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F} (hr : HeapValRel hOpt hOrig vOpt vOrig) :
    ShadowValRel d hOpt hOrig vOpt vOrig := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (ShadowValRel d hOpt hOrig) xs ys) with
  | field x => exact .field x
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr hO hR htO htR _ ih => exact .ptr hO hR htO htR ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- Heap shadow invariant: every cell stored in the virtual heap `hOrig` is shadowed by a real
cell in `hOpt`, either via `ShadowValRel` or as a `DataByteListRel` node paired with its
corresponding `ByteStreamRel` node in `hOpt`. Replaces `Heap.Extends hOrig hOpt` for Stage A
ROM constructor-depth bounding. -/
def ShadowHeap (d : DataByteListDesc) (hOpt hOrig : Heap F) : Prop :=
  ∀ (aOrig : Nat) (uOrig : SourceValue F), hOrig[aOrig]? = some uOrig →
    ∃ (aOpt : Nat) (uOpt : SourceValue F), hOpt[aOpt]? = some uOpt ∧
      (ShadowValRel d hOpt hOrig uOpt uOrig ∨
       ∃ bs, ByteStreamRel hOpt bs (.ptr (.enum Blake3Spec.byteStreamEnum) aOpt) ∧
         DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs uOrig)

omit [DecidableEq F] in
theorem ShadowHeap.empty (d : DataByteListDesc) (hOpt : Heap F) :
    ShadowHeap d hOpt ([] : Heap F) :=
  fun _ _ h => by simp at h

omit [DecidableEq F] in
theorem ShadowHeap.mono_opt {d : DataByteListDesc} {hOpt hOpt' hOrig : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (hsh : ShadowHeap d hOpt hOrig) :
    ShadowHeap d hOpt' hOrig := by
  intro aOrig uOrig hget
  obtain ⟨aOpt, uOpt, hO, hcase⟩ := hsh aOrig uOrig hget
  refine ⟨aOpt, uOpt, extOpt.getElem?_eq hO, ?_⟩
  rcases hcase with hsv | ⟨bs, hbs, hdl⟩
  · exact Or.inl (hsv.mono extOpt (Heap.Extends.refl _))
  · exact Or.inr ⟨bs, hbs.mono extOpt, hdl⟩

omit [DecidableEq F] in
theorem ShadowHeap.snoc_orig_shadow {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {aOpt : Nat} {uOpt uOrig : SourceValue F}
    (hsh : ShadowHeap d hOpt hOrig)
    (hO : hOpt[aOpt]? = some uOpt)
    (hr : ShadowValRel d hOpt hOrig uOpt uOrig) :
    ShadowHeap d hOpt (hOrig ++ [uOrig]) := by
  intro a u hget
  have extOrig : Heap.Extends hOrig (hOrig ++ [uOrig]) := Heap.Extends.snoc _ _
  by_cases hlt : a < hOrig.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨aO, uO, hO', hcase⟩ := hsh a u hget
    refine ⟨aO, uO, hO', ?_⟩
    rcases hcase with hsv | ⟨bs, hbs, hdl⟩
    · exact Or.inl (hsv.mono (Heap.Extends.refl _) extOrig)
    · exact Or.inr ⟨bs, hbs, hdl.mono extOrig⟩
  · have heq : a = hOrig.length := by
      have hlen := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    subst heq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact ⟨aOpt, uOpt, hO, Or.inl (hr.mono (Heap.Extends.refl _) extOrig)⟩

omit [DecidableEq F] in
theorem ShadowHeap.snoc_both {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {uOpt uOrig : SourceValue F}
    (hsh : ShadowHeap d hOpt hOrig)
    (hr : ShadowValRel d hOpt hOrig uOpt uOrig) :
    ShadowHeap d (hOpt ++ [uOpt]) (hOrig ++ [uOrig]) :=
  (hsh.mono_opt (Heap.Extends.snoc _ _)).snoc_orig_shadow (aOpt := hOpt.length) (by simp)
    (hr.mono (Heap.Extends.snoc _ _) (Heap.Extends.refl _))

omit [DecidableEq F] in
theorem ShadowHeap.snoc_orig_byteList {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {aOpt : Nat} {bs : List UInt8} {uOrig : SourceValue F}
    (hsh : ShadowHeap d hOpt hOrig)
    (hbs : ByteStreamRel hOpt bs (.ptr (.enum Blake3Spec.byteStreamEnum) aOpt))
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs uOrig) :
    ShadowHeap d hOpt (hOrig ++ [uOrig]) := by
  have hAtOpt : ∃ uOpt, hOpt[aOpt]? = some uOpt := by
    cases hbs with
    | nil h1 => exact ⟨_, h1⟩
    | cons h1 _ _ => exact ⟨_, h1⟩
  obtain ⟨uOpt, hO⟩ := hAtOpt
  intro a u hget
  have extOrig : Heap.Extends hOrig (hOrig ++ [uOrig]) := Heap.Extends.snoc _ _
  by_cases hlt : a < hOrig.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨aO, uO, hO', hcase⟩ := hsh a u hget
    refine ⟨aO, uO, hO', ?_⟩
    rcases hcase with hsv | ⟨bs', hbs', hdl'⟩
    · exact Or.inl (hsv.mono (Heap.Extends.refl _) extOrig)
    · exact Or.inr ⟨bs', hbs', hdl'.mono extOrig⟩
  · have heq : a = hOrig.length := by
      have hlen := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    subst heq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact ⟨aOpt, uOpt, hO, Or.inr ⟨bs, hbs, hdl.mono extOrig⟩⟩

/-! ### Local `RepDepths` Pigeonhole Bound via `ShadowHeap` (Exact `romValDepthBound rom`) -/

private theorem nodup_subset_length_le_se {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  classical
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro l₂ hnd hsub
    obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hnd
    have haMem : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => haNot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hih := ih hasNd hsub'
    have hlenErase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem haMem]
      have hpos : 0 < l₂.length := List.length_pos_of_mem haMem
      omega
    simp only [List.length_cons]
    omega

mutual

private inductive SRepDepths (rom : Aiur.ROM F) (heap : Heap F) :
    SourceValue F → Aiur.Value F → Nat → Nat → Prop where
  | field {x : F} : SRepDepths rom heap (.field x) (.field x) 0 0
  | tuple {ss : List (SourceValue F)} {vs : List (Aiur.Value F)} {p c : Nat}
      (items : SRepDepthsList rom heap ss vs p c) :
      SRepDepths rom heap (.tuple ss) (.tuple vs) p c
  | construct {e ctor : String} {ss : List (SourceValue F)} {vs : List (Aiur.Value F)} {p c : Nat}
      (items : SRepDepthsList rom heap ss vs p c) :
      SRepDepths rom heap (.construct e ctor ss) (.construct e ctor vs) p (c + 1)
  | ptr {loc : Nat} {stored : SourceValue F} {addr : F} {enc : Aiur.Value F} {p c : Nat}
      (source : heap[loc]? = some stored)
      (cell : (addr, enc) ∈ rom.entries)
      (contents : SRepDepths rom heap stored enc p c) :
      SRepDepths rom heap (.ptr stored.type loc) (.ptr enc.type addr) (p + 1) c

private inductive SRepDepthsList (rom : Aiur.ROM F) (heap : Heap F) :
    List (SourceValue F) → List (Aiur.Value F) → Nat → Nat → Prop where
  | nil : SRepDepthsList rom heap [] [] 0 0
  | cons {s : SourceValue F} {v : Aiur.Value F} {ss : List (SourceValue F)}
      {vs : List (Aiur.Value F)} {p₁ c₁ p₂ c₂ : Nat}
      (head : SRepDepths rom heap s v p₁ c₁)
      (tail : SRepDepthsList rom heap ss vs p₂ c₂) :
      SRepDepthsList rom heap (s :: ss) (v :: vs) (Nat.max p₁ p₂) (Nat.max c₁ c₂)

end

omit [Field F] [DecidableEq F] in
private theorem SRepDepths.of_represents {rom : Aiur.ROM F} {heap : Heap F}
    {s : SourceValue F} {v : Aiur.Value F} (hrep : Aiur.Represents rom heap s v) :
    ∃ p c, SRepDepths rom heap s v p c := by
  induction hrep using Aiur.Represents.rec
    (motive_2 := fun ss vs _ => ∃ p c, SRepDepthsList rom heap ss vs p c) with
  | field => exact ⟨0, 0, .field⟩
  | tuple _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p, c, .tuple h⟩
  | construct _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p, c + 1, .construct h⟩
  | ptr source cell _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p + 1, c, .ptr source cell h⟩
  | nil => exact ⟨0, 0, .nil⟩
  | cons _ _ ih1 ih2 =>
    obtain ⟨p₁, c₁, h₁⟩ := ih1
    obtain ⟨p₂, c₂, h₂⟩ := ih2
    exact ⟨Nat.max p₁ p₂, Nat.max c₁ c₂, .cons h₁ h₂⟩

omit [Field F] [DecidableEq F] in
private theorem SRepDepths.ptr_unique {rom : Aiur.ROM F} (valid : rom.Valid) {h₁ : Heap F} :
    ∀ {s₁ : SourceValue F} {v : Aiur.Value F} {p₁ c₁ : Nat},
      SRepDepths rom h₁ s₁ v p₁ c₁ →
      ∀ {h₂ : Heap F} {s₂ : SourceValue F} {p₂ c₂ : Nat},
        SRepDepths rom h₂ s₂ v p₂ c₂ → p₁ = p₂ := by
  intro _ _ _ _ hd₁
  induction hd₁ using SRepDepths.rec
    (motive_2 := fun _ vs p₁ _ _ =>
      ∀ {h₂ : Heap F} {ss₂ : List (SourceValue F)} {p₂ c₂ : Nat},
        SRepDepthsList rom h₂ ss₂ vs p₂ c₂ → p₁ = p₂) with
  | field =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.field _ = v0 at hd₂
    cases hd₂ <;> cases hv; rfl
  | tuple _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.tuple _ = v0 at hd₂
    cases hd₂ with
    | tuple h2 => cases hv; exact ih h2
    | field | construct | ptr => cases hv
  | construct _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.construct _ _ _ = v0 at hd₂
    cases hd₂ with
    | construct h2 => cases hv; exact ih h2
    | field | tuple | ptr => cases hv
  | @ptr _ _ addr enc₁ _ _ _ cell₁ _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.ptr enc₁.type addr = v0 at hd₂
    cases hd₂ with
    | @ptr _ _ _ enc₂ _ _ _ cell₂ contents₂ =>
      obtain ⟨hty, rfl⟩ := Aiur.Value.ptr.inj hv
      have henc : enc₁ = enc₂ := Aiur.ROM.functional valid cell₁ cell₂ hty
      subst henc
      exact congrArg (· + 1) (ih contents₂)
    | field | tuple | construct => cases hv
  | nil =>
    rename_i hd₂
    cases hd₂; rfl
  | cons _ _ ih1 ih2 =>
    rename_i hd₂
    cases hd₂ with
    | cons h1 h2 => rw [ih1 h1, ih2 h2]

omit [Field F] [DecidableEq F] in
private theorem SRepDepths.ptr_add_seen_le {rom : Aiur.ROM F} (valid : rom.Valid)
    {heap : Heap F} :
    ∀ {s : SourceValue F} {v : Aiur.Value F} {p c : Nat},
      SRepDepths rom heap s v p c →
      ∀ (seen : List (F × Aiur.Value F)),
        seen.Nodup →
        (∀ e ∈ seen, e ∈ rom.entries) →
        (∀ e ∈ seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
          SRepDepths rom h' s' e.2 p' c' → p ≤ p') →
        p + seen.length ≤ rom.entries.length := by
  intro _ _ _ _ hd
  induction hd using SRepDepths.rec
    (motive_2 := fun _ _ p _ _ =>
      ∀ (seen : List (F × Aiur.Value F)),
        seen.Nodup →
        (∀ e ∈ seen, e ∈ rom.entries) →
        (∀ e ∈ seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
          SRepDepths rom h' s' e.2 p' c' → p ≤ p') →
        p + seen.length ≤ rom.entries.length) with
  | field =>
    intro seen hnd hsub _
    have hlen := nodup_subset_length_le_se hnd hsub
    omega
  | tuple _ ih => exact ih
  | construct _ ih => exact ih
  | @ptr _ stored addr enc pSub cSub _ cell contents ih =>
    intro seen hnd hsub hge
    have hNotMem : (addr, enc) ∉ seen := by
      intro hmem
      have hcontra := hge (addr, enc) hmem heap stored pSub cSub contents
      omega
    have hnd' : ((addr, enc) :: seen).Nodup := List.nodup_cons.mpr ⟨hNotMem, hnd⟩
    have hsub' : ∀ e ∈ (addr, enc) :: seen, e ∈ rom.entries := by
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact cell
      · exact hsub e htl
    have hge' : ∀ e ∈ (addr, enc) :: seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
        SRepDepths rom h' s' e.2 p' c' → pSub ≤ p' := by
      intro e he h' s' p' c' hd'
      rcases List.mem_cons.mp he with rfl | htl
      · have heq := SRepDepths.ptr_unique valid contents hd'
        omega
      · have hle := hge e htl h' s' p' c' hd'
        omega
    have hih := ih ((addr, enc) :: seen) hnd' hsub' hge'
    simp only [List.length_cons] at hih
    omega
  | nil =>
    rename_i seen hnd hsub _
    have hlen := nodup_subset_length_le_se hnd hsub
    omega
  | @cons _ _ _ _ p₁ _ p₂ _ _ _ ih1 ih2 =>
    rename_i seen hnd hsub hge
    have h1 := ih1 seen hnd hsub (fun e he h' s' p' c' hd' =>
      Nat.le_trans (Nat.le_max_left _ _) (hge e he h' s' p' c' hd'))
    have h2 := ih2 seen hnd hsub (fun e he h' s' p' c' hd' =>
      Nat.le_trans (Nat.le_max_right _ _) (hge e he h' s' p' c' hd'))
    have hmax : Nat.max p₁ p₂ ≤ rom.entries.length - seen.length :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    have hseen : seen.length ≤ rom.entries.length := by omega
    omega

omit [Field F] [DecidableEq F] in
private theorem SRepDepths.ctor_le_inline_add_ptr {rom : Aiur.ROM F} {heap : Heap F} :
    ∀ {s : SourceValue F} {v : Aiur.Value F} {p c : Nat},
      SRepDepths rom heap s v p c →
      c ≤ aiurValInlineDepth v + p * romMaxInlineDepth rom := by
  intro _ _ _ _ hd
  induction hd using SRepDepths.rec
    (motive_2 := fun _ vs p c _ =>
      c ≤ aiurValListInlineDepth vs + p * romMaxInlineDepth rom) with
  | field => exact Nat.zero_le _
  | tuple _ ih => simpa [aiurValInlineDepth] using ih
  | construct _ ih => simp only [aiurValInlineDepth]; omega
  | ptr _ cell _ ih =>
    have hcellLe := aiurValInlineDepth_le_romMaxInlineDepth cell
    simp only [aiurValInlineDepth, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    omega
  | nil => exact Nat.zero_le _
  | @cons _ v _ vs p₁ _ p₂ _ _ _ ih1 ih2 =>
    simp only [aiurValListInlineDepth]
    have hl1 : aiurValInlineDepth v ≤ Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs) :=
      Nat.le_max_left _ _
    have hl2 : aiurValListInlineDepth vs ≤ Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs) :=
      Nat.le_max_right _ _
    have hm1 : p₁ * romMaxInlineDepth rom ≤ Nat.max p₁ p₂ * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have hm2 : p₂ * romMaxInlineDepth rom ≤ Nat.max p₁ p₂ * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

omit [DecidableEq F] in
private theorem btvr_field_firValCtorDepth_zero {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {H : Heap F}
    {br : BigRep} {v : Fir.Val} {x : F}
    (hb : BTVR P cert plan fast H br v (.field x)) :
    firValCtorDepth v = 0 := by
  generalize hw : (Value.field x : SourceValue F) = w at hb
  cases hb with
  | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ => rfl
  | enumVal _ _ _ _ _ | dataVal _ _ _ _ _ _ _ _ | dataPtrVal _ _ _ _ _ _ _ _ _ => cases hw
  | obj hbvr =>
    cases hbvr <;> cases hw

omit [DecidableEq F] in
private theorem dataByteList_repDepth_le_core {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {d : DataByteListDesc}
    {rom : Aiur.ROM F} {hOpt hSub hOrig : Heap F} (hpref : hSub <+: hOpt) :
    ∀ {bs : List UInt8} {aOpt : Nat} {uOpt wOrig : SourceValue F} {enc : Aiur.Value F}
      {p c : Nat} {br : BigRep} {v : Fir.Val},
      hOpt[aOpt]? = some uOpt →
      ByteStreamRel hOpt bs (.ptr (.enum Blake3Spec.byteStreamEnum) aOpt) →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs wOrig →
      SRepDepths rom hSub uOpt enc p c →
      (BTVR P cert plan fast hOrig br v wOrig ∨
        ∃ addr, hOrig[addr]? = some wOrig ∧
          BTVR P cert plan fast hOrig br v (.ptr (.enum (qualified d.enumName)) addr)) →
      firValCtorDepth v ≤ c := by
  intro bs
  induction bs with
  | nil =>
    intro aOpt uOpt wOrig enc p c br v hO hbs hdl hrep hbtvrOr
    cases hbs with | nil h1 =>
    rw [h1] at hO; injection hO with hu; subst hu
    cases hdl
    generalize hu' : (Value.construct Blake3Spec.byteStreamEnum "Nil" [] : SourceValue F) = u0 at hrep
    cases hrep with
    | construct _ =>
      rcases hbtvrOr with hbtvr | ⟨addr, hget, hbtvr⟩
      · generalize hw' : (Value.construct (qualified d.enumName) d.nilCtor [] : SourceValue F) = w0 at hbtvr
        cases hbtvr with
        | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ => exact Nat.zero_le _
        | enumVal _ _ _ _ _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
        | dataVal _ _ _ _ _ _ _ hfs =>
          obtain ⟨_, _, hws⟩ := Value.construct.inj hw'
          rw [← hws] at hfs; cases hfs
          simp only [firValCtorDepth, firValCtorDepthList]; omega
        | dataPtrVal _ _ _ _ _ _ _ _ _ => cases hw'
        | obj hbvr =>
          cases hbvr with
          | erased | nat _ | natBig _ | str _ => exact Nat.zero_le _
          | ctor _ _ _ hfs =>
            obtain ⟨_, _, hws⟩ := Value.construct.inj hw'
            rw [← hws] at hfs; cases hfs
            simp only [firValCtorDepth, firValCtorDepthList]; omega
      · generalize hp' : (Value.ptr (.enum (qualified d.enumName)) addr : SourceValue F) = p0 at hbtvr
        cases hbtvr with
        | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ => exact Nat.zero_le _
        | enumVal _ _ _ _ _ | dataVal _ _ _ _ _ _ _ _ => cases hp'
        | obj hbvr => cases hbvr <;> cases hp'
        | dataPtrVal _ hat _ _ _ _ _ _ hfs =>
          obtain ⟨_, rfl⟩ := Value.ptr.inj hp'
          rw [hget, Option.some.injEq] at hat
          obtain ⟨_, _, hws⟩ := Value.construct.inj hat
          rw [← hws] at hfs; cases hfs
          simp only [firValCtorDepth, firValCtorDepthList]; omega
    | field | tuple | ptr => cases hu'
  | cons b rest ih =>
    intro aOpt uOpt wOrig enc p c br v hO hbs hdl hrep hbtvrOr
    cases hbs with | @cons _ _ _ _ vRest h1 _ htl =>
    rw [h1] at hO; injection hO with hu; subst hu
    cases hdl with | @cons _ _ tailAddr vTail hgetTail hdlTail =>
    have hRestPtr : ∃ aRest uRest, vRest = .ptr (.enum Blake3Spec.byteStreamEnum) aRest ∧
        hOpt[aRest]? = some uRest := by
      cases htl with
      | nil hr => exact ⟨_, _, rfl, hr⟩
      | cons hr _ _ => exact ⟨_, _, rfl, hr⟩
    obtain ⟨aRest, uRest, rfl, hRestO⟩ := hRestPtr
    generalize hu' :
      (Value.construct Blake3Spec.byteStreamEnum "Cons"
        [_, .ptr (.enum Blake3Spec.byteStreamEnum) aRest] : SourceValue F) = u0 at hrep
    cases hrep with
    | construct items =>
      obtain ⟨_, _, hvsEq⟩ := Value.construct.inj hu'
      rw [← hvsEq] at items
      cases items with | cons _ items1 =>
      cases items1 with | cons hRestRep items2 =>
      cases items2
      generalize hpr' : (Value.ptr (.enum Blake3Spec.byteStreamEnum) aRest : SourceValue F) = p0 at hRestRep
      cases hRestRep with
      | ptr hsrc _ hcontRest =>
        obtain ⟨_, rfl⟩ := Value.ptr.inj hpr'
        have hSt := Aiur.heap_get_of_prefix hpref hsrc
        rw [hRestO, Option.some.injEq] at hSt; subst hSt
        have hFinish : ∀ {dId ci fi : Nat} {shs : List IxCC.Shape.Shape} {fs : List IxCC.Fir.Val}
            {encRest pRest cRest},
            SRepDepths rom hSub uRest encRest pRest cRest →
            BTVRDataFields P cert plan fast hOrig dId ci fi shs fs
              [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr] →
            firValCtorDepthList fs ≤ cRest := by
          intro dId ci fi shs fs encRest pRest cRest hcont0 hfs
          cases hfs with
          | consInline _ hb0 hfs1 =>
            have hd0 : firValCtorDepth _ = 0 := btvr_field_firValCtorDepth_zero hb0
            generalize hwt : (Value.ptr (.enum (qualified d.enumName)) tailAddr : SourceValue F) = wt at hfs1
            cases hfs1 with
            | consPtr _ hat' hb1 hfs2 =>
              cases hfs2
              obtain ⟨_, rfl⟩ := Value.ptr.inj hwt
              rw [hgetTail, Option.some.injEq] at hat'; subst hat'
              have hle := ih hRestO htl hdlTail hcont0 (Or.inl hb1)
              simpa [firValCtorDepthList, hd0] using hle
            | consInline _ hb1 hfs2 =>
              cases hfs2
              rw [← hwt] at hb1
              have hle := ih hRestO htl hdlTail hcont0 (Or.inr ⟨tailAddr, hgetTail, hb1⟩)
              simpa [firValCtorDepthList, hd0] using hle
        rcases hbtvrOr with hbtvr | ⟨addr, hget, hbtvr⟩
        · generalize hw' :
            (Value.construct (qualified d.enumName) d.consCtor
              [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr] : SourceValue F) =
              w0 at hbtvr
          cases hbtvr with
          | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ => exact Nat.zero_le _
          | enumVal _ _ _ _ _ =>
            have hws := (Value.construct.inj hw').2.2; cases hws
          | dataPtrVal _ _ _ _ _ _ _ _ _ => cases hw'
          | obj hbvr =>
            cases hbvr with
            | erased | nat _ | natBig _ | str _ => exact Nat.zero_le _
            | ctor _ _ _ hfs =>
              obtain ⟨_, _, hws⟩ := Value.construct.inj hw'
              rw [← hws] at hfs; cases hfs
          | dataVal _ _ _ _ _ _ _ hfs =>
            obtain ⟨_, _, hws⟩ := Value.construct.inj hw'
            rw [← hws] at hfs
            have hle := hFinish hcontRest hfs
            simp only [firValCtorDepth, Nat.max_zero]
            rw [Nat.add_comm 1]
            exact Nat.add_le_add_right (Nat.le_trans hle (Nat.le_max_right _ _)) 1
        · generalize hp' : (Value.ptr (.enum (qualified d.enumName)) addr : SourceValue F) = p0 at hbtvr
          cases hbtvr with
          | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ => exact Nat.zero_le _
          | enumVal _ _ _ _ _ | dataVal _ _ _ _ _ _ _ _ => cases hp'
          | obj hbvr => cases hbvr <;> cases hp'
          | dataPtrVal _ hat _ _ _ _ _ _ hfs =>
            obtain ⟨_, rfl⟩ := Value.ptr.inj hp'
            rw [hget, Option.some.injEq] at hat
            obtain ⟨_, _, hws⟩ := Value.construct.inj hat
            rw [← hws] at hfs
            have hle := hFinish hcontRest hfs
            simp only [firValCtorDepth, Nat.max_zero]
            rw [Nat.add_comm 1]
            exact Nat.add_le_add_right (Nat.le_trans hle (Nat.le_max_right _ _)) 1
      | field | tuple | construct => cases hpr'
    | field | tuple | ptr => cases hu'

omit [DecidableEq F] in
private theorem BVR_shadow_firValCtorDepth_le_repCtor {P : Program} {e be : String}
    {d : DataByteListDesc} {rom : Aiur.ROM F} {hOpt hSub hOrig : Heap F} (hpref : hSub <+: hOpt) :
    ∀ {v : IxCC.Fir.Val} {wOrig : SourceValue F}, BVR P e be hOrig v wOrig →
      ∀ {wOpt : SourceValue F} {enc : Aiur.Value F} {p c : Nat},
        ShadowValRel d hOpt hOrig wOpt wOrig →
        SRepDepths rom hSub wOpt enc p c →
        firValCtorDepth v ≤ c := by
  intro _ _ hbvr
  induction hbvr using BVR.rec
    (motive_2 := fun vs ps _ =>
      ∀ {psOpt : List (SourceValue F)} {encs : List (Aiur.Value F)} {p c : Nat},
        List.Forall₂ (ShadowValRel d hOpt hOrig) psOpt ps →
        SRepDepthsList rom hSub psOpt encs p c →
        firValCtorDepthList vs ≤ c) with
  | erased | nat _ | natBig _ | str _ =>
    intro _ _ _ _ _ _; exact Nat.zero_le _
  | ctor _ _ _ hfs ih =>
    intro wOpt enc p c hsv hrep
    cases hsv with
    | construct hitems =>
      generalize hw : (Value.construct _ _ _ : SourceValue F) = w0 at hrep
      cases hrep with
      | construct items =>
        obtain ⟨_, _, rfl⟩ := Value.construct.inj hw
        have hle := ih hitems items
        simp only [firValCtorDepth]; omega
      | field | tuple | ptr => cases hw
    | byteList hbs hdl =>
      generalize hwdl : Value.construct _ _ _ = wdl at hdl
      cases hdl with
      | nil =>
        have hps := (Value.construct.inj hwdl).2.2
        rw [hps] at hfs; cases hfs
        cases hbs with | nil h1 =>
        generalize hw : (Value.ptr (.enum Blake3Spec.byteStreamEnum) _ : SourceValue F) = w0 at hrep
        cases hrep with
        | ptr hsrc _ hcont =>
          obtain ⟨_, rfl⟩ := Value.ptr.inj hw
          have hSt := Aiur.heap_get_of_prefix hpref hsrc
          rw [h1, Option.some.injEq] at hSt; subst hSt
          generalize hu : (Value.construct Blake3Spec.byteStreamEnum "Nil" [] : SourceValue F) = u0 at hcont
          cases hcont with
          | construct _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
          | field | tuple | ptr => cases hu
        | field | tuple | construct => cases hw
      | cons _ _ =>
        have hps := (Value.construct.inj hwdl).2.2
        rw [hps] at hfs; cases hfs
  | nil => exact Nat.zero_le _
  | cons atAddr _ _ ihHead ihTail =>
    rename_i hitems hrep
    cases hitems with | cons hHdSh hTlSh =>
    cases hrep with | cons hHdRep hTlRep =>
    cases hHdSh with
    | byteList _ hdl => cases hdl
    | ptr hO hR _ _ hUSh =>
      rw [atAddr, Option.some.injEq] at hR; subst hR
      generalize hw : (Value.ptr _ _ : SourceValue F) = w0 at hHdRep
      cases hHdRep with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [hO, Option.some.injEq] at hH; subst hH
        have h1 := ihHead hUSh contents
        have h2 := ihTail hTlSh hTlRep
        simp only [firValCtorDepthList]
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
          Nat.le_trans h2 (Nat.le_max_right _ _)⟩
      | field | tuple | construct => cases hw

omit [DecidableEq F] in
private theorem BTVR_shadow_firValCtorDepth_le_repCtor {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {d : DataByteListDesc}
    {rom : Aiur.ROM F} {hOpt hSub hOrig : Heap F} (hpref : hSub <+: hOpt) :
    ∀ {br : BigRep} {v : IxCC.Fir.Val} {wOrig : SourceValue F},
      BTVR P cert plan fast hOrig br v wOrig →
      ∀ {wOpt : SourceValue F} {enc : Aiur.Value F} {p c : Nat},
        ShadowValRel d hOpt hOrig wOpt wOrig →
        SRepDepths rom hSub wOpt enc p c →
        firValCtorDepth v ≤ c := by
  intro _ _ _ hbtvr
  induction hbtvr using BTVR.rec
    (motive_2 := fun _ _ _ _ vs ws _ =>
      ∀ {wsOpt : List (SourceValue F)} {encs : List (Aiur.Value F)} {p c : Nat},
        List.Forall₂ (ShadowValRel d hOpt hOrig) wsOpt ws →
        SRepDepthsList rom hSub wsOpt encs p c →
        firValCtorDepthList vs ≤ c) with
  | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ =>
    intro _ _ _ _ _ _; exact Nat.zero_le _
  | enumVal _ _ _ _ _ =>
    intro wOpt enc p c hsv hrep
    cases hsv with
    | construct _ =>
      generalize hw : (Value.construct _ _ _ : SourceValue F) = w0 at hrep
      cases hrep with
      | construct _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
      | field | tuple | ptr => cases hw
    | byteList hbs _ =>
      cases hbs with
      | nil h1 =>
        generalize hw : (Value.ptr _ _ : SourceValue F) = w0 at hrep
        cases hrep with
        | ptr hsrc _ hcont =>
          obtain ⟨_, rfl⟩ := Value.ptr.inj hw
          have hSt := Aiur.heap_get_of_prefix hpref hsrc
          rw [h1, Option.some.injEq] at hSt; subst hSt
          generalize hu : (Value.construct _ _ _ : SourceValue F) = u0 at hcont
          cases hcont with
          | construct _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
          | field | tuple | ptr => cases hu
        | field | tuple | construct => cases hw
      | cons h1 _ _ =>
        generalize hw : (Value.ptr _ _ : SourceValue F) = w0 at hrep
        cases hrep with
        | ptr hsrc _ hcont =>
          obtain ⟨_, rfl⟩ := Value.ptr.inj hw
          have hSt := Aiur.heap_get_of_prefix hpref hsrc
          rw [h1, Option.some.injEq] at hSt; subst hSt
          generalize hu : (Value.construct _ _ _ : SourceValue F) = u0 at hcont
          cases hcont with
          | construct _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
          | field | tuple | ptr => cases hu
        | field | tuple | construct => cases hw
  | dataVal hnp hd hc hat hk har hfl hfs ih =>
    intro wOpt enc p c hsv hrep
    cases hsv with
    | construct hitems =>
      generalize hw : (Value.construct _ _ _ : SourceValue F) = w0 at hrep
      cases hrep with
      | construct items =>
        obtain ⟨_, _, rfl⟩ := Value.construct.inj hw
        have hle := ih hitems items
        simp only [firValCtorDepth]; omega
      | field | tuple | ptr => cases hw
    | byteList hbs hdl =>
      have hPtrOpt : ∃ aOpt uOpt, wOpt = .ptr (.enum Blake3Spec.byteStreamEnum) aOpt ∧
          hOpt[aOpt]? = some uOpt := by
        cases hbs with
        | nil h1 => exact ⟨_, _, rfl, h1⟩
        | cons h1 _ _ => exact ⟨_, _, rfl, h1⟩
      obtain ⟨aOpt, uOpt, rfl, hO⟩ := hPtrOpt
      generalize hw : (Value.ptr (.enum Blake3Spec.byteStreamEnum) aOpt : SourceValue F) = w0 at hrep
      cases hrep with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [hO, Option.some.injEq] at hH; subst hH
        exact dataByteList_repDepth_le_core hpref hO hbs hdl contents
          (Or.inl (.dataVal hnp hd hc hat hk har hfl hfs))
      | field | tuple | construct => cases hw
  | dataPtrVal hp atAddr hd hc hat hk har hfl hfs ih =>
    intro wOpt enc p c hsv hrep
    cases hsv with
    | byteList _ hdl => cases hdl
    | ptr hO hR _ _ hUSh =>
      rw [atAddr, Option.some.injEq] at hR; subst hR
      generalize hw : (Value.ptr _ _ : SourceValue F) = w0 at hrep
      cases hrep with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [hO, Option.some.injEq] at hH; subst hH
        cases hUSh with
        | construct hitems =>
          generalize hw2 : (Value.construct _ _ _ : SourceValue F) = w1 at contents
          cases contents with
          | construct items =>
            obtain ⟨_, _, rfl⟩ := Value.construct.inj hw2
            have hle := ih hitems items
            simp only [firValCtorDepth]; omega
          | field | tuple | ptr => cases hw2
        | byteList hbs hdl =>
          have hEnOf : ∀ {en cn vs bs},
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs
                (.construct en cn vs) →
              en = qualified d.enumName := by
            intro en cn vs bs h
            generalize hwdl : Value.construct en cn vs = wdl at h
            cases h with
            | nil => exact (Value.construct.inj hwdl).1
            | cons _ _ => exact (Value.construct.inj hwdl).1
          have hEnEq := hEnOf hdl
          have hPtrOf : ∀ {u : SourceValue F} {bs},
              ByteStreamRel hOpt bs u →
              ∃ (aOpt' : Nat) (uOpt' : SourceValue F),
                u = .ptr (.enum Blake3Spec.byteStreamEnum) aOpt' ∧
                hOpt[aOpt']? = some uOpt' := by
            intro u bs h
            cases h with
            | nil h1 => exact ⟨_, _, rfl, h1⟩
            | cons h1 _ _ => exact ⟨_, _, rfl, h1⟩
          obtain ⟨aOpt', uOpt', huEq, hO'⟩ := hPtrOf hbs
          rw [huEq] at contents hbs
          generalize hw2 : (Value.ptr (.enum Blake3Spec.byteStreamEnum) aOpt' : SourceValue F) = w1 at contents
          cases contents with
          | ptr source2 _ contents2 =>
            obtain ⟨_, rfl⟩ := Value.ptr.inj hw2
            have hH2 := Aiur.heap_get_of_prefix hpref source2
            rw [hO', Option.some.injEq] at hH2; subst hH2
            have hbtvr' := BTVR.dataPtrVal hp atAddr hd hc hat hk har hfl hfs
            rw [hEnEq] at hbtvr'
            exact dataByteList_repDepth_le_core hpref hO' hbs hdl contents2
              (Or.inr ⟨_, atAddr, hbtvr'⟩)
          | field | tuple | construct => cases hw2
      | field | tuple | construct => cases hw
  | obj hbvr =>
    intro wOpt enc p c hsv hrep
    exact BVR_shadow_firValCtorDepth_le_repCtor hpref hbvr hsv hrep
  | nil => exact Nat.zero_le _
  | consInline _ _ _ ihHead ihTail =>
    rename_i hitems hrep
    cases hitems with | cons hHdSh hTlSh =>
    cases hrep with | cons hHdRep hTlRep =>
    have h1 := ihHead hHdSh hHdRep
    have h2 := ihTail hTlSh hTlRep
    simp only [firValCtorDepthList]
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
      Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  | consPtr _ atAddr _ _ ihHead ihTail =>
    rename_i hitems hrep
    cases hitems with | cons hHdSh hTlSh =>
    cases hrep with | cons hHdRep hTlRep =>
    cases hHdSh with
    | byteList _ hdl => cases hdl
    | ptr hO hR _ _ hUSh =>
      rw [atAddr, Option.some.injEq] at hR; subst hR
      generalize hw : (Value.ptr _ _ : SourceValue F) = w0 at hHdRep
      cases hHdRep with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [hO, Option.some.injEq] at hH; subst hH
        have h1 := ihHead hUSh contents
        have h2 := ihTail hTlSh hTlRep
        simp only [firValCtorDepthList]
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
          Nat.le_trans h2 (Nat.le_max_right _ _)⟩
      | field | tuple | construct => cases hw

omit [DecidableEq F] in
/-- **Zero-Slack Stage-A ROM Pigeonhole Bound (`btvr_firValCtorDepth_le_romValDepthBound_of_shadow`):**
For any pointer-boxed data type `dId` and any `BTVR`-related value `v` on the virtual heap `hOrig`,
whenever `ShadowHeap d hOpt hOrig` holds and `hOpt` is realized in a valid ROM (`Aiur.HeapInROM rom hOpt`),
the Fir constructor depth of `v` is bounded by the **exact** `romValDepthBound rom` (**+0** slack). -/
theorem btvr_firValCtorDepth_le_romValDepthBound_of_shadow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {d : DataByteListDesc}
    {rom : Aiur.ROM F} {hOpt hOrig : Heap F}
    (valid : rom.Valid) (hheap : Aiur.HeapInROM rom hOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    {dId : Nat} {v : IxCC.Fir.Val} {w : SourceValue F}
    (hptr : fast.isPtrData dId = true)
    (hbtvr : BTVR P cert plan fast hOrig (.base (.data dId)) v w) :
    firValCtorDepth v ≤ romValDepthBound rom := by
  generalize hbr : BigRep.base (.data dId) = br at hbtvr
  cases hbtvr with
  | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ | enumVal _ _ _ _ _ | obj _ =>
    cases hbr
  | dataVal hnoPtr =>
    cases hbr; rw [hptr] at hnoPtr; cases hnoPtr
  | dataPtrVal hp atAddr hdata hctor atIdx keyEq arityEq flLen fields =>
    cases hbr
    obtain ⟨aOpt, uOpt, hO, hcase⟩ := hsh _ _ atAddr
    obtain ⟨address, encoded, hcell, hrep⟩ := hheap aOpt uOpt (Nat.zero_le aOpt) hO
    obtain ⟨p, depC, hrd⟩ := SRepDepths.of_represents hrep
    have hatTake : (hOpt.take (aOpt + 1))[aOpt]? = some uOpt := by
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self aOpt)]
      exact hO
    have hrdPtr : SRepDepths rom (hOpt.take (aOpt + 1))
        (.ptr uOpt.type aOpt) (.ptr encoded.type address) (p + 1) depC :=
      .ptr hatTake hcell hrd
    have hptrBound : p + 1 ≤ rom.entries.length := by
      simpa using SRepDepths.ptr_add_seen_le valid hrdPtr [] List.nodup_nil
        (fun _ h => nomatch h) (fun _ h => nomatch h)
    have hctorBound : depC ≤ (p + 1) * romMaxInlineDepth rom := by
      simpa [aiurValInlineDepth] using SRepDepths.ctor_le_inline_add_ptr hrdPtr
    have hpref : hOpt.take (aOpt + 1) <+: hOpt := List.take_prefix (aOpt + 1) hOpt
    refine Nat.le_trans ?_ (Nat.le_trans hctorBound (Nat.mul_le_mul_right _ hptrBound))
    rcases hcase with hsv | ⟨bs, hbs, hdl⟩
    · exact BTVR_shadow_firValCtorDepth_le_repCtor hpref
        (.dataPtrVal hp atAddr hdata hctor atIdx keyEq arityEq flLen fields)
        (.ptr hO atAddr rfl (by simp) hsv) hrdPtr
    · have hEnOf : ∀ {en cn vs bs},
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs
            (.construct en cn vs) →
          en = qualified d.enumName := by
        intro en cn vs bs h
        generalize hwdl : Value.construct en cn vs = wdl at h
        cases h with
        | nil => exact (Value.construct.inj hwdl).1
        | cons _ _ => exact (Value.construct.inj hwdl).1
      have hEnEq := hEnOf hdl
      have hbtvr' := BTVR.dataPtrVal hp atAddr hdata hctor atIdx keyEq arityEq flLen fields
      rw [hEnEq] at hbtvr'
      exact dataByteList_repDepth_le_core hpref hO hbs hdl hrd
        (Or.inr ⟨_, atAddr, hbtvr'⟩)

end ShadowHeapAndROM


/-! ## Section 4: Proof-Only `peelStep 64` (`_virtual_toStream64`), `StreamInBridge.ofToStream64`, & `f13` -/

section VirtualToStream64

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.1 Depth-0 `UInt8::from_field` Map Checker & Contract -/

/-- Decidable check that `"UInt8::from_field"` is a direct precommitted map (not a source
function) mapping every canonical byte `0..255` to itself. -/
def checkU8FromFieldMap (s : Generic.Source F) : Bool :=
  (s.program.sourceFunction? "UInt8::from_field").isNone &&
  (List.range 256).all fun n =>
    match Aiur.lookupMap s.tables "UInt8::from_field" [(.field (n : F) : SourceValue F)] with
    | .ok (.field y) => decide (y = (n : F))
    | _ => false

/-- Both forward (depth-0) and backward (`< 256`) contracts for `"UInt8::from_field"`. -/
structure U8FromFieldSpec (world : World F) : Prop where
  prepare_ok : ∀ b : UInt8,
    world.prepare "UInt8::from_field" [.field (b.toNat : F)] = .ok ([], [], .literal (b.toNat : F))
  backward : ∀ {v r : SourceValue F} {h h' : Heap F},
    EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ x : Nat, x < 256 ∧ v = .field (x : F)

theorem U8FromFieldSpec.eval_depth0 {world : World F} (hu8 : U8FromFieldSpec world)
    (b : UInt8) (h : Heap F) :
    EvalFnN world 0 "UInt8::from_field" [.field (b.toNat : F)] h (.field (b.toNat : F)) h :=
  EvalFnN.intro (hu8.prepare_ok b) .literal

theorem u8FromFieldSpec_of_check {s : Generic.Source F}
    (hchk : checkU8FromFieldMap s = true) (hlib : Blake3Spec.Blake3LibraryWorld s.world) :
    U8FromFieldSpec s.world where
  prepare_ok b := by
    simp only [checkU8FromFieldMap, Bool.and_eq_true, Option.isNone_iff_eq_none,
      List.all_eq_true] at hchk
    have hn := hchk.2 b.toNat (List.mem_range.mpr (UInt8.toNat_lt b))
    cases hlk : Aiur.lookupMap s.tables "UInt8::from_field" [(.field (b.toNat : F) : SourceValue F)] with
    | error _ => rw [hlk] at hn; cases hn
    | ok c =>
      cases c with
      | field y =>
        rw [hlk] at hn; simp only [decide_eq_true_eq] at hn; subst hn
        simp only [Source.world, sourceWorld, hchk.1, hlk, bind, Except.bind, pure, Except.pure]
        rw [constantExpr]
      | tuple _ | construct _ _ _ => rw [hlk] at hn; cases hn
      | ptr _ a => exact Empty.elim a
  backward := fun ev => hlib.maps.from_field _ _ _ _ ev

theorem U8FromFieldSpec.of_prepare_and_lib {w1 w2 : World F} (hu8 : U8FromFieldSpec w1)
    (hprep : ∀ b : UInt8,
      w2.prepare "UInt8::from_field" [.field (b.toNat : F)] =
      w1.prepare "UInt8::from_field" [.field (b.toNat : F)])
    (hlib2 : Blake3Spec.Blake3LibraryWorld w2) :
    U8FromFieldSpec w2 where
  prepare_ok b := by rw [hprep]; exact hu8.prepare_ok b
  backward := fun ev => hlib2.maps.from_field _ _ _ _ ev


end VirtualToStream64

end IxCC.AiurBackend.StreamElimBridge
